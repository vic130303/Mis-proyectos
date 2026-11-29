"""
Interfaz gráfica en tiempo real para el Calculador de Volumen
de un Líquido Variable en un Recipiente en forma de Paraboloide.

Feria de ciencias - ESPOL

Qué hace:
- Se conecta al Arduino por puerto serial y lee la distancia del sensor,
  igual que tu script original (arduino.py).
- Calcula altura de agua (h) y volumen del paraboloide en tiempo real.
- Dibuja el recipiente y una animación de "llenado" de agua que sube
  con cada lectura del sensor.
- Muestra los datos numéricos en grande (altura, volumen, % lleno).
- Grafica el volumen en el tiempo (como un osciloscopio).
- Tiene un MODO DEMOSTRACIÓN que simula datos sin necesitar el Arduino
  conectado, para que puedas ensayar tu presentación cuando quieras.
- Botón para grabar un registro CSV de las lecturas (evidencia de pruebas).

Instalación necesaria (una sola vez):
    pip install pyserial matplotlib numpy

Cómo ejecutar:
    python interfaz_paraboloide.py
"""

import csv
import math
import queue
import random
import statistics
import threading
import time
from collections import deque
from datetime import datetime

import tkinter as tk
from tkinter import ttk, messagebox

import numpy as np
import matplotlib

matplotlib.use("TkAgg")
import matplotlib.pyplot as plt
from matplotlib.backends.backend_tkagg import FigureCanvasTkAgg

try:
    import serial
    import serial.tools.list_ports
    PYSERIAL_DISPONIBLE = True
except ImportError:
    PYSERIAL_DISPONIBLE = False


# ============================================================
# PARÁMETROS FÍSICOS DEL PARABOLOIDE TRUNCADO
# ============================================================
# Medidos y confirmados con la prueba de linealidad h vs r^2
# (R^2 = 0.986, ver conversación) -> el recipiente es un paraboloide
# truncado: el fondo real NO llega al vértice matemático, tiene un
# radio r0 > 0.
H_PARABO = 13.0     # altura útil del recipiente (cm)
RADIO = 13.75        # radio en el BORDE superior (cm)
R0_FONDO = 6.75      # radio en el FONDO real, h=0 (cm) - esto es lo que hace que sea "truncado"
SENSOR_TOPE = True   # True: sensor mide distancia desde la tapa hacia abajo

K_PRIMA = H_PARABO / (RADIO ** 2 - R0_FONDO ** 2)   # curvatura del paraboloide truncado
VOLUMEN_MAX = (math.pi * H_PARABO / 2) * (RADIO ** 2 + R0_FONDO ** 2)  # volumen a recipiente lleno

# --- Montaje del sensor (edita estos dos según tu instalación física) ---
DISTANCIA_SENSOR_BORDE = 0.0
# ^ Distancia fija (cm) entre el sensor y el borde superior del paraboloide.
#   Recalibrado con medición real: con crudo=11cm el sistema mostraba h=4cm
#   pero la regla marcaba h=2cm real -> el offset de 2.0 (valor de ejemplo)
#   era el error exacto. El sensor está montado al ras del borde (offset=0).
#   Si vuelves a mover el sensor, remide con una regla y ajusta este valor.

DISTANCIA_MINIMA_SENSOR = 3.0
# ^ "Zona ciega" del sensor (cm): por debajo de esta distancia entre el
#   sensor y el agua, la lectura del sensor ultrasónico deja de ser
#   confiable (típico en HC-SR04: ~2 cm). Ajusta este valor probando qué
#   tan cerca puede leer bien tu sensor en particular antes de que empiece
#   a fallar (viste que fallaba "al tope tope", cerca del sensor).

MARGEN_LECTURA_MAXIMA = 5.0
DISTANCIA_MAXIMA_VALIDA = H_PARABO + DISTANCIA_SENSOR_BORDE + MARGEN_LECTURA_MAXIMA
# ^ Ninguna lectura real puede ser mayor que la distancia sensor->fondo
#   (recipiente vacío) más un pequeño margen. Lecturas más grandes que esto
#   (ej. 46 cm en un recipiente de 13 cm) son ecos débiles/dispersos y se
#   descartan igual que la zona ciega, pero por el lado opuesto.

BAUDIOS = 9600
MAX_PUNTOS_GRAFICA = 120   # cuántos puntos guarda la gráfica de tendencia


def volumen_desde_altura(h):
    """Fórmula del paraboloide truncado, a partir de la altura de agua."""
    return math.pi * ((R0_FONDO ** 2) * h + (h ** 2) / (2 * K_PRIMA))


def calcular_altura_volumen(lectura_sensor):
    """
    Fórmula del paraboloide TRUNCADO: V(h) = pi * [ r0^2 * h + h^2 / (2*K') ]
    Se reduce a la fórmula del paraboloide completo si algún día r0 = 0.
    """
    if SENSOR_TOPE:
        distancia_total_sensor_fondo = H_PARABO + DISTANCIA_SENSOR_BORDE
        h = distancia_total_sensor_fondo - lectura_sensor
    else:
        h = lectura_sensor
    h = max(0.0, min(h, H_PARABO))
    volumen = volumen_desde_altura(h)
    return h, volumen


# ============================================================
# FILTRO DE RUIDO PARA EL SENSOR ULTRASÓNICO
# ============================================================
class FiltroMediana:
    """
    Suaviza el ruido típico de un sensor ultrasónico sobre una superficie
    líquida: las ondulaciones del agua producen ecos irregulares que se ven
    como picos falsos (ej. sube de 4 a 5 cm y regresa a 4 cm sin razón).

    Estrategia:
    1. Si la lectura nueva es parecida al último valor aceptado, entra
       normalmente a la ventana y se reporta la mediana (un solo valor raro
       dentro de la ventana no la mueve).
    2. Si la lectura se aleja demasiado del último valor aceptado, se guarda
       como "candidata" pero NO se reporta todavía. Si varias lecturas
       seguidas caen cerca de esa misma zona nueva, se confirma que es un
       cambio real (no ruido): la ventana se REINICIA con esas lecturas
       nuevas, para que el número se actualice de inmediato en vez de
       quedarse pegado mezclado con datos viejos.
    """

    def __init__(self, tam_ventana=5, salto_max_cm=2.0, repeticiones_para_aceptar=3):
        self.tam_ventana = tam_ventana
        self.buffer = deque(maxlen=tam_ventana)
        self.salto_max_cm = salto_max_cm
        self.repeticiones_para_aceptar = repeticiones_para_aceptar
        self.ultimo_valor_valido = None
        self._candidatos = []

    def procesar(self, lectura):
        if self.ultimo_valor_valido is None:
            # Todavía no hay un valor de referencia (ej. recién arrancó, o el
            # recipiente está vacío y el eco es débil/disperso). En vez de
            # confiar ciegamente en la primera lectura que llegue, exigimos
            # varias lecturas seguidas que sean CONSISTENTES ENTRE SÍ antes
            # de aceptar un valor inicial. Esto evita reportar un volumen
            # falso a partir de una lectura aleatoria con el recipiente vacío.
            if self._candidatos and abs(lectura - statistics.mean(self._candidatos)) > self.salto_max_cm:
                self._candidatos = [lectura]  # no fueron consistentes: reiniciar
            else:
                self._candidatos.append(lectura)

            if len(self._candidatos) < self.repeticiones_para_aceptar:
                return None  # aún no hay suficiente evidencia de una lectura real

            self.buffer.extend(self._candidatos)
            self._candidatos.clear()
            self.ultimo_valor_valido = statistics.median(self.buffer)
            return self.ultimo_valor_valido

        salto = abs(lectura - self.ultimo_valor_valido)

        if salto <= self.salto_max_cm:
            # Lectura coherente con el valor actual: entra normalmente a la ventana.
            self._candidatos.clear()
            self.buffer.append(lectura)
            self.ultimo_valor_valido = statistics.median(self.buffer)
            return self.ultimo_valor_valido

        # Lectura "sospechosa": se aleja del valor aceptado.
        self._candidatos.append(lectura)
        if len(self._candidatos) < self.repeticiones_para_aceptar:
            # Todavía no hay suficiente evidencia de un cambio real -> se ignora.
            return self.ultimo_valor_valido

        # Varias lecturas seguidas apuntan al mismo nivel nuevo -> es un cambio real.
        # Se reinicia la ventana con esas lecturas para no arrastrar datos viejos.
        self.buffer.clear()
        self.buffer.extend(self._candidatos)
        self._candidatos.clear()
        self.ultimo_valor_valido = statistics.median(self.buffer)
        return self.ultimo_valor_valido


# ============================================================
# HILO DE LECTURA SERIAL (no bloquea la interfaz gráfica)
# ============================================================
class LectorSerial(threading.Thread):
    """Lee el puerto serial en segundo plano y publica los datos en una cola."""

    def __init__(self, puerto_com, cola_salida):
        super().__init__(daemon=True)
        self.puerto_com = puerto_com
        self.cola = cola_salida
        self._detener = threading.Event()
        self.filtro = FiltroMediana()

    def run(self):
        try:
            arduino = serial.Serial(self.puerto_com, BAUDIOS, timeout=2)
            time.sleep(3)  # esperar reinicio de la placa, igual que tu script
            arduino.reset_input_buffer()
            arduino.reset_output_buffer()
            self.cola.put({"tipo": "conectado"})

            while not self._detener.is_set():
                linea_raw = arduino.readline()
                linea = linea_raw.decode("utf-8", errors="ignore").strip()
                if not linea:
                    continue
                if linea == "ARDUINO_LISTO":
                    self.cola.put({"tipo": "info", "msg": "Arduino está respondiendo."})
                    continue
                try:
                    lectura_sensor = float(linea)
                except ValueError:
                    self.cola.put({"tipo": "dato_invalido", "raw": linea})
                    continue

                if lectura_sensor == -1 or lectura_sensor > DISTANCIA_MAXIMA_VALIDA:
                    # -1: el sensor no detectó nada. O una distancia mayor a lo
                    # físicamente posible en este recipiente: eco débil/disperso
                    # (típico con el recipiente vacío, sin superficie de agua
                    # plana que refleje bien el pulso). Se descarta.
                    self.cola.put({"tipo": "fuera_rango"})
                elif lectura_sensor < DISTANCIA_MINIMA_SENSOR:
                    # Zona ciega: el agua está demasiado cerca del sensor para
                    # confiar en la lectura. No se actualiza h/volumen ni se
                    # contamina el filtro; se avisa a la interfaz.
                    self.cola.put({"tipo": "zona_ciega", "raw": lectura_sensor})
                else:
                    lectura_filtrada = self.filtro.procesar(lectura_sensor)
                    if lectura_filtrada is None:
                        # Todavía no hay suficientes lecturas consistentes entre
                        # sí para confiar en un valor inicial (ej. recipiente
                        # vacío con ecos dispersos e inconsistentes).
                        print(f"[DEBUG] crudo={lectura_sensor:.2f} cm | estabilizando...")
                        self.cola.put({"tipo": "estabilizando", "raw": lectura_sensor})
                    else:
                        h, volumen = calcular_altura_volumen(lectura_filtrada)
                        print(f"[DEBUG] crudo={lectura_sensor:.2f} cm | filtrado={lectura_filtrada:.2f} cm | h={h:.2f} cm")
                        self.cola.put({"tipo": "dato", "h": h, "volumen": volumen})

            arduino.close()
            self.cola.put({"tipo": "desconectado"})

        except serial.SerialException as e:
            self.cola.put({"tipo": "error", "msg": str(e)})

    def detener(self):
        self._detener.set()


class SimuladorDemo(threading.Thread):
    """Genera datos falsos de nivel de agua subiendo y bajando (modo demostración)."""

    def __init__(self, cola_salida):
        super().__init__(daemon=True)
        self.cola = cola_salida
        self._detener = threading.Event()

    def run(self):
        self.cola.put({"tipo": "conectado"})
        t = 0.0
        while not self._detener.is_set():
            # Onda suave para simular el agua llenándose y vaciándose
            ciclo = (math.sin(t) + 1) / 2  # 0..1
            h = ciclo * H_PARABO + random.uniform(-0.3, 0.3)
            h = max(0.0, min(h, H_PARABO))
            volumen = volumen_desde_altura(h)
            self.cola.put({"tipo": "dato", "h": h, "volumen": volumen})
            t += 0.12
            time.sleep(0.25)
        self.cola.put({"tipo": "desconectado"})

    def detener(self):
        self._detener.set()


# ============================================================
# INTERFAZ GRÁFICA
# ============================================================
class AppParaboloide(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("Volumen en tiempo real - Recipiente Paraboloide | Feria ESPOL")
        self.geometry("1150x680")
        self.configure(bg="#0b1220")

        self.cola = queue.Queue()
        self.hilo_lectura = None
        self.conectado = False

        self.registrando = False
        self.archivo_csv = None
        self.escritor_csv = None

        self.tiempos = []
        self.volumenes = []
        self.t0 = None

        self._construir_estilos()
        self._construir_panel_superior()
        self._construir_panel_principal()

        self.after(100, self._procesar_cola)

    # ---------------------------------------------------
    # ESTILOS
    # ---------------------------------------------------
    def _construir_estilos(self):
        estilo = ttk.Style(self)
        try:
            estilo.theme_use("clam")
        except tk.TclError:
            pass
        estilo.configure("TFrame", background="#0b1220")
        estilo.configure("TLabel", background="#0b1220", foreground="#e6edf3")
        estilo.configure("TButton", font=("Segoe UI", 10, "bold"), padding=6)
        estilo.configure("TCheckbutton", background="#0b1220", foreground="#e6edf3")

    # ---------------------------------------------------
    # PANEL SUPERIOR: conexión
    # ---------------------------------------------------
    def _construir_panel_superior(self):
        barra = ttk.Frame(self)
        barra.pack(side="top", fill="x", padx=12, pady=8)

        ttk.Label(barra, text="Puerto:", font=("Segoe UI", 10, "bold")).pack(side="left")

        self.combo_puertos = ttk.Combobox(barra, width=14, state="readonly")
        self.combo_puertos.pack(side="left", padx=6)
        self._refrescar_puertos()

        ttk.Button(barra, text="↻", width=3, command=self._refrescar_puertos).pack(side="left")

        self.btn_conectar = ttk.Button(barra, text="Conectar Arduino", command=self._conectar)
        self.btn_conectar.pack(side="left", padx=10)

        self.modo_demo = tk.BooleanVar(value=False)
        chk_demo = ttk.Checkbutton(
            barra, text="Modo demostración (sin Arduino)",
            variable=self.modo_demo, command=self._toggle_modo_demo
        )
        chk_demo.pack(side="left", padx=10)

        self.btn_registro = ttk.Button(barra, text="● Iniciar registro CSV", command=self._toggle_registro)
        self.btn_registro.pack(side="left", padx=10)

        self.lbl_estado = ttk.Label(barra, text="● Desconectado", foreground="#f85149",
                                     font=("Segoe UI", 10, "bold"))
        self.lbl_estado.pack(side="right", padx=6)

    def _refrescar_puertos(self):
        puertos = []
        if PYSERIAL_DISPONIBLE:
            puertos = [p.device for p in serial.tools.list_ports.comports()]
        self.combo_puertos["values"] = puertos
        if puertos:
            self.combo_puertos.current(0)

    # ---------------------------------------------------
    # PANEL PRINCIPAL: dibujo + lecturas
    # ---------------------------------------------------
    def _construir_panel_principal(self):
        # Banner de advertencia (oculto hasta que se detecte zona ciega)
        self.lbl_zona_ciega = tk.Label(
            self,
            text="⚠  Sensor demasiado cerca del agua (zona ciega) — lectura no confiable. Se mantiene el último valor válido.",
            bg="#3b1d06", fg="#ffb454", font=("Segoe UI", 10, "bold"), pady=6
        )
        # No se empaqueta todavía: se muestra/oculta dinámicamente con _mostrar_zona_ciega()

        contenedor = ttk.Frame(self)
        self.contenedor_principal = contenedor
        contenedor.pack(fill="both", expand=True, padx=12, pady=6)

        # --- Izquierda: figura matplotlib (recipiente + gráfica de tendencia) ---
        panel_izq = ttk.Frame(contenedor)
        panel_izq.pack(side="left", fill="both", expand=True)

        self.fig = plt.Figure(figsize=(6.2, 6.2), dpi=100, facecolor="#0b1220")
        self.ax_recipiente = self.fig.add_axes([0.08, 0.32, 0.84, 0.62])
        self.ax_tendencia = self.fig.add_axes([0.12, 0.06, 0.8, 0.18])

        self.canvas = FigureCanvasTkAgg(self.fig, master=panel_izq)
        self.canvas.get_tk_widget().pack(fill="both", expand=True)

        # --- Derecha: lecturas numéricas grandes ---
        panel_der = ttk.Frame(contenedor, width=300)
        panel_der.pack(side="right", fill="y", padx=(16, 0))
        panel_der.pack_propagate(False)

        self._tarjeta(panel_der, "ALTURA DEL AGUA", "lbl_altura", "-- cm", "#58a6ff")
        self._tarjeta(panel_der, "VOLUMEN ACTUAL", "lbl_volumen", "-- cm³", "#3fb950")
        self._tarjeta(panel_der, "% DE LLENADO", "lbl_porcentaje", "-- %", "#d29922")

        ttk.Label(panel_der, text="Capacidad máxima del recipiente:",
                  font=("Segoe UI", 9)).pack(anchor="w", pady=(20, 0))
        ttk.Label(panel_der, text=f"{VOLUMEN_MAX:,.1f} cm³",
                  font=("Segoe UI", 12, "bold")).pack(anchor="w")

        self.barra_progreso = ttk.Progressbar(panel_der, orient="horizontal",
                                               length=260, mode="determinate", maximum=100)
        self.barra_progreso.pack(pady=16)

        self.lbl_mensaje = ttk.Label(panel_der, text="Esperando datos...",
                                      font=("Segoe UI", 9), foreground="#8b949e",
                                      wraplength=260, justify="left")
        self.lbl_mensaje.pack(anchor="w", pady=(10, 0))

        self._dibujar_recipiente_vacio()

    def _mostrar_zona_ciega(self, activar):
        if activar:
            self.lbl_zona_ciega.pack(side="top", fill="x", before=self.contenedor_principal)
        else:
            self.lbl_zona_ciega.pack_forget()

    def _tarjeta(self, padre, titulo, attr_nombre, valor_inicial, color):
        marco = tk.Frame(padre, bg="#161b22", highlightbackground="#30363d",
                          highlightthickness=1)
        marco.pack(fill="x", pady=8)
        tk.Label(marco, text=titulo, bg="#161b22", fg="#8b949e",
                  font=("Segoe UI", 9, "bold")).pack(anchor="w", padx=12, pady=(8, 0))
        lbl_valor = tk.Label(marco, text=valor_inicial, bg="#161b22", fg=color,
                              font=("Segoe UI", 26, "bold"))
        lbl_valor.pack(anchor="w", padx=12, pady=(0, 8))
        setattr(self, attr_nombre, lbl_valor)

    # ---------------------------------------------------
    # DIBUJO DEL PARABOLOIDE
    # ---------------------------------------------------
    def _dibujar_recipiente_vacio(self):
        self._dibujar_recipiente(0.0)

    def _dibujar_recipiente(self, h):
        ax = self.ax_recipiente
        ax.clear()
        ax.set_facecolor("#0b1220")

        # Pared del recipiente (paraboloide truncado):
        # curva y = K'*(x^2 - r0^2) para |x| entre R0_FONDO y RADIO,
        # y fondo plano de radio R0_FONDO en y=0.
        x_curva_der = np.linspace(R0_FONDO, RADIO, 150)
        x_pared = np.concatenate([-x_curva_der[::-1], x_curva_der])
        y_pared = K_PRIMA * (x_pared ** 2 - R0_FONDO ** 2)
        ax.plot(x_pared, y_pared, color="#8b949e", linewidth=2.5)

        # Agua: región entre la pared/fondo (abajo) y el nivel h (arriba)
        if h > 0.01:
            x_h = min(RADIO, math.sqrt(R0_FONDO ** 2 + h / K_PRIMA))
            x_agua = np.linspace(-x_h, x_h, 200)
            y_agua_base = np.where(
                np.abs(x_agua) <= R0_FONDO,
                0.0,
                K_PRIMA * (x_agua ** 2 - R0_FONDO ** 2),
            )
            # Polígono: subiendo por la pared/fondo y regresando en línea recta al nivel h
            xs = np.concatenate([x_agua, x_agua[::-1]])
            ys = np.concatenate([y_agua_base, np.full_like(x_agua, h)[::-1]])
            ax.fill(xs, ys, color="#1f6feb", alpha=0.75, zorder=2)
            # línea de superficie del agua
            ax.plot([-x_h, x_h], [h, h], color="#79c0ff", linewidth=1.5, zorder=3)

        # Línea punteada del borde (capacidad máxima)
        ax.axhline(H_PARABO, color="#30363d", linestyle="--", linewidth=1)

        ax.set_xlim(-RADIO * 1.4, RADIO * 1.4)
        ax.set_ylim(-1, H_PARABO * 1.15)
        ax.set_aspect("auto")
        ax.set_xticks([])
        ax.set_yticks([0, H_PARABO])
        ax.set_yticklabels(["0 cm", f"{H_PARABO:.0f} cm"], color="#8b949e")
        for spine in ax.spines.values():
            spine.set_visible(False)
        ax.set_title("Recipiente (corte transversal)", color="#e6edf3", fontsize=11)

        self._dibujar_tendencia()
        self.canvas.draw_idle()

    def _dibujar_tendencia(self):
        ax = self.ax_tendencia
        ax.clear()
        ax.set_facecolor("#0b1220")
        if self.tiempos:
            ax.plot(self.tiempos, self.volumenes, color="#3fb950", linewidth=1.6)
            ax.fill_between(self.tiempos, self.volumenes, color="#3fb950", alpha=0.15)
        ax.set_ylim(0, VOLUMEN_MAX * 1.05)
        ax.set_xticks([])
        ax.tick_params(colors="#8b949e", labelsize=8)
        for spine in ax.spines.values():
            spine.set_color("#30363d")
        ax.set_title("Volumen en el tiempo (cm³)", color="#8b949e", fontsize=9, loc="left")

    # ---------------------------------------------------
    # CONEXIÓN / DESCONEXIÓN
    # ---------------------------------------------------
    def _conectar(self):
        if self.conectado:
            self._detener_hilo()
            self.btn_conectar.configure(text="Conectar Arduino")
            self.lbl_estado.configure(text="● Desconectado", foreground="#f85149")
            self.conectado = False
            return

        if not PYSERIAL_DISPONIBLE:
            messagebox.showerror("Falta pyserial",
                                  "Instala la librería con:\n\npip install pyserial")
            return

        puerto = self.combo_puertos.get()
        if not puerto:
            messagebox.showwarning("Puerto no seleccionado",
                                    "Selecciona un puerto COM antes de conectar.")
            return

        self.modo_demo.set(False)
        self.hilo_lectura = LectorSerial(puerto, self.cola)
        self.hilo_lectura.start()
        self.btn_conectar.configure(text="Desconectar")
        self.lbl_estado.configure(text="● Conectando...", foreground="#d29922")

    def _toggle_modo_demo(self):
        if self.modo_demo.get():
            self._detener_hilo()
            self.hilo_lectura = SimuladorDemo(self.cola)
            self.hilo_lectura.start()
            self.btn_conectar.configure(text="Conectar Arduino")
            self.lbl_estado.configure(text="● Modo demostración", foreground="#58a6ff")
            self.conectado = True
        else:
            self._detener_hilo()
            self.lbl_estado.configure(text="● Desconectado", foreground="#f85149")
            self.conectado = False

    def _detener_hilo(self):
        if self.hilo_lectura is not None:
            self.hilo_lectura.detener()
            self.hilo_lectura = None

    # ---------------------------------------------------
    # REGISTRO CSV (evidencia de pruebas para la rúbrica)
    # ---------------------------------------------------
    def _toggle_registro(self):
        if not self.registrando:
            nombre = f"registro_paraboloide_{datetime.now():%Y%m%d_%H%M%S}.csv"
            self.archivo_csv = open(nombre, "w", newline="", encoding="utf-8")
            self.escritor_csv = csv.writer(self.archivo_csv)
            self.escritor_csv.writerow(["timestamp", "altura_cm", "volumen_cm3"])
            self.registrando = True
            self.btn_registro.configure(text="■ Detener registro CSV")
            self.lbl_mensaje.configure(text=f"Grabando en {nombre}")
        else:
            self.registrando = False
            self.archivo_csv.close()
            self.btn_registro.configure(text="● Iniciar registro CSV")
            self.lbl_mensaje.configure(text="Registro guardado.")

    # ---------------------------------------------------
    # BUCLE PRINCIPAL: procesa mensajes del hilo serial
    # ---------------------------------------------------
    def _procesar_cola(self):
        try:
            while True:
                msg = self.cola.get_nowait()
                self._manejar_mensaje(msg)
        except queue.Empty:
            pass
        self.after(150, self._procesar_cola)

    def _manejar_mensaje(self, msg):
        tipo = msg["tipo"]

        if tipo == "conectado":
            self.conectado = True
            self.lbl_estado.configure(text="● Conectado", foreground="#3fb950")
            self.btn_conectar.configure(text="Desconectar")
            self.t0 = time.time()

        elif tipo == "desconectado":
            self.conectado = False

        elif tipo == "error":
            self.conectado = False
            self.btn_conectar.configure(text="Conectar Arduino")
            self.lbl_estado.configure(text="● Error de conexión", foreground="#f85149")
            messagebox.showerror(
                "Error de puerto",
                f"No se pudo acceder al puerto.\n\nDetalle: {msg['msg']}\n\n"
                "Revisa que el Monitor Serie de Arduino esté cerrado."
            )

        elif tipo == "fuera_rango":
            self.lbl_mensaje.configure(text="Sensor: fuera de rango o sin lectura.")
            self._mostrar_zona_ciega(False)

        elif tipo == "dato_invalido":
            self.lbl_mensaje.configure(text=f"Dato no numérico recibido: '{msg['raw']}'")

        elif tipo == "zona_ciega":
            self._mostrar_zona_ciega(True)
            self.lbl_mensaje.configure(
                text=f"⚠ Lectura cruda={msg['raw']:.2f} cm, dentro de la zona ciega "
                     f"(< {DISTANCIA_MINIMA_SENSOR:.1f} cm). Se conserva el último valor válido."
            )

        elif tipo == "estabilizando":
            self._mostrar_zona_ciega(False)
            self.lbl_mensaje.configure(
                text="Estabilizando lectura del sensor (normal con el recipiente vacío, "
                     "sin agua que refleje el pulso). Empieza a verter agua..."
            )

        elif tipo == "info":
            self.lbl_mensaje.configure(text=msg["msg"])

        elif tipo == "dato":
            self._mostrar_zona_ciega(False)
            h = msg["h"]
            volumen = msg["volumen"]
            porcentaje = (h / H_PARABO) * 100 if H_PARABO else 0

            self.lbl_altura.configure(text=f"{h:.2f} cm")
            self.lbl_volumen.configure(text=f"{volumen:,.2f} cm³")
            self.lbl_porcentaje.configure(text=f"{porcentaje:.1f} %")
            self.barra_progreso["value"] = porcentaje
            self.lbl_mensaje.configure(text="Recibiendo datos en tiempo real.")

            if self.t0 is None:
                self.t0 = time.time()
            self.tiempos.append(time.time() - self.t0)
            self.volumenes.append(volumen)
            if len(self.tiempos) > MAX_PUNTOS_GRAFICA:
                self.tiempos = self.tiempos[-MAX_PUNTOS_GRAFICA:]
                self.volumenes = self.volumenes[-MAX_PUNTOS_GRAFICA:]

            self._dibujar_recipiente(h)

            if self.registrando and self.escritor_csv:
                self.escritor_csv.writerow([datetime.now().isoformat(), f"{h:.3f}", f"{volumen:.3f}"])
                self.archivo_csv.flush()

    def destroy(self):
        self._detener_hilo()
        if self.archivo_csv:
            self.archivo_csv.close()
        super().destroy()


if __name__ == "__main__":
    app = AppParaboloide()
    app.mainloop()
