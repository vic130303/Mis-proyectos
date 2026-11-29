import tkinter as tk
from tkinter import filedialog, simpledialog, messagebox
from PIL import Image, ImageTk, ImageDraw
from collections import deque
import os
import shutil
import math
import random
import json
import re
import unicodedata

# --- CONFIGURACIÓN DE PERSISTENCIA DE FOTOS DE PERFIL ---
PHOTOS_DIR = "perfil_fotos"
if not os.path.exists(PHOTOS_DIR):
    os.makedirs(PHOTOS_DIR)

# --- CONFIGURACIÓN DE PUBLICACIONES ---
# Fotos "de ejemplo" que TÚ agregas manualmente a esta carpeta, nombradas
# foto1<nombre>, foto2<nombre>, foto3<nombre> (todo en minúsculas, sin
# tildes ni espacios) — por ejemplo: foto1david.png, foto2sofia.jpg.
# Cada vez que se ejecuta el programa se elige al azar, para cada persona,
# entre 2 y 3 de sus fotos disponibles, y el orden del feed se mezcla.
POSTS_DIR = "publicaciones_fotos"
if not os.path.exists(POSTS_DIR):
    os.makedirs(POSTS_DIR)

# Publicaciones que el propio usuario sube con el botón "+ Publicar": estas
# SÍ quedan guardadas entre ejecuciones (a diferencia de las de arriba).
POSTS_UPLOADS_DIR = "publicaciones_subidas"
if not os.path.exists(POSTS_UPLOADS_DIR):
    os.makedirs(POSTS_UPLOADS_DIR)
POSTS_MANIFEST = "publicaciones_subidas.json"

CAPTIONS_POOL = [
    "Un lindo momento 📸",
    "Disfrutando el día ✨",
    "Con los panas de siempre 🎉",
    "Dándole con todo 💪",
    "Momento random del día 😄",
    "Nada como un buen café ☕",
    "De paseo por el campus 🎓",
    "Foto del recuerdo 🥹",
    "Se aceptan comentarios 👇",
    "Otro día más en ESPOL 🌟",
]

# =========================================================================
#  TEMAS DE COLOR
#  Empieza SIEMPRE en modo claro (blanco + verde). Después de iniciar
#  sesión, el botón de la luna en el navbar cambia a un modo oscuro que
#  reutiliza la paleta original del proyecto, pero con verde en vez de
#  morado como color de acento.
# =========================================================================
LIGHT_THEME = {
    "bg_main": "#ffffff",
    "bg_panel": "#f7faf8",
    "bg_hover": "#eaf3ec",
    "text_main": "#0f172a",
    "text_sec": "#64748b",
    "accent": "#16a34a",
    "accent_light": "#22c55e",
    "border": "#dbe6de",
    "gold": "#d97706",
    "green": "#15803d",
    "blue": "#2563eb",
    "red": "#dc2626",
    "banner": "#bbf7d0",
    "btn_text_on_accent": "#ffffff",
}

DARK_THEME = {
    "bg_main": "#0b1120",
    "bg_panel": "#151f32",
    "bg_hover": "#1e293b",
    "text_main": "#ffffff",
    "text_sec": "#94a3b8",
    "accent": "#22c55e",
    "accent_light": "#4ade80",
    "border": "#1e293b",
    "gold": "#fbbf24",
    "green": "#34d399",
    "blue": "#60a5fa",
    "red": "#f87171",
    "banner": "#14532d",
    "btn_text_on_accent": "#052e14",
}

# 25 colores distintos: uno por cada usuario posible (el límite de la app),
# para que en el grafo cada vértice se distinga a simple vista.
AVATAR_COLORS = [
    "#f87171", "#fb923c", "#fbbf24", "#facc15", "#a3e635",
    "#4ade80", "#34d399", "#2dd4bf", "#22d3ee", "#38bdf8",
    "#60a5fa", "#818cf8", "#a78bfa", "#c084fc", "#e879f9",
    "#f472b6", "#fb7185", "#ef4444", "#f97316", "#eab308",
    "#84cc16", "#10b981", "#06b6d4", "#3b82f6", "#8b5cf6",
]
MAX_USUARIOS = 25
BANNER_PALETTE_LIGHT = ["#bbf7d0", "#bfdbfe", "#fde68a", "#fbcfe8", "#ddd6fe"]
BANNER_PALETTE_DARK = ["#14532d", "#1e3a8a", "#78350f", "#831843", "#312e81"]

BOT_POOL = ["Ana", "Carlos", "Sofía", "Mateo", "Lucía", "David",
            "Valentina", "Emilio", "Camila", "Sebastián"]


# --- ESQUINAS REDONDEADAS "ESTILO GLASS" (lo más cercano a glassmorphism
# que se puede lograr con Tkinter puro, sin librerías nuevas: bordes
# suaves + una franja translúcida simulada con "stipple"). ---
def create_rounded_rect(canvas, x1, y1, x2, y2, radius=22, **kwargs):
    points = [
        x1 + radius, y1, x2 - radius, y1, x2, y1, x2, y1 + radius,
        x2, y2 - radius, x2, y2, x2 - radius, y2, x1 + radius, y2,
        x1, y2, x1, y2 - radius, x1, y1 + radius, x1, y1,
    ]
    return canvas.create_polygon(points, smooth=True, **kwargs)


# --- BFS COMPARTIDO: CAMINO MÁS CORTO EN EL DIGRAFO ---
# Recibe la matriz y los índices y devuelve la ruta (lista de nombres)
# siguiendo únicamente el sentido de las flechas ("A sigue a B"), o None
# si no existe camino en ese sentido.
def bfs_shortest_path(adjacency_matrix, user_indices, start, end):
    names = [n for n, _ in sorted(user_indices.items(), key=lambda x: x[1])]
    idx_of = user_indices

    def neighbors(name):
        i = idx_of[name]
        return [names[j] for j in range(len(names)) if adjacency_matrix[i][j] == 1]

    if start == end:
        return [start]

    visited = {start}
    parent = {start: None}
    queue = deque([start])
    while queue:
        current = queue.popleft()
        if current == end:
            break
        for neighbor in neighbors(current):
            if neighbor not in visited:
                visited.add(neighbor)
                parent[neighbor] = current
                queue.append(neighbor)

    if end not in parent:
        return None

    path = []
    node = end
    while node is not None:
        path.append(node)
        node = parent[node]
    path.reverse()
    return path


class EspolConectionApp:
    def __init__(self, root):
        self.root = root
        self.root.title("EspolConection")
        self.root.geometry("1200x860")
        self.root.minsize(900, 650)

        self.theme_name = "light"
        self.C = dict(LIGHT_THEME)
        self.root.configure(bg=self.C["bg_main"])

        # --- ESTADO DE LA RED ---
        self.user_indices = {}          # nombre -> índice (fila/columna de la matriz)
        self.adjacency_matrix = []      # A[i][j] == 1  =>  i SIGUE a j
        self.profiles = {}              # nombre -> {"color", "photo", "banner"}
        self.current_user = None
        self.celebrity = "🌟 Estrella ESPOL"
        self.initial_suggestions = []
        self.suggestions_expanded = False
        self.challenge_pair = None      # (nombre_a, nombre_b) del reto activo, o None

        # --- ESTADO DE PESTAÑAS Y PUBLICACIONES ---
        self.active_tab = "friends"     # "friends" o "posts"
        self.uploaded_posts = self._load_uploaded_posts()  # persistente (JSON)
        self.feed_posts = []            # feed combinado de la sesión actual

        self.show_login()

    # ---------------------------------------------------------------
    # UTILIDADES GENERALES
    # ---------------------------------------------------------------
    def clear_root(self):
        for w in self.root.winfo_children():
            w.destroy()

    def _names_ordered(self):
        return [n for n, _ in sorted(self.user_indices.items(), key=lambda x: x[1])]

    def _slug_name(self, name):
        # Quita tildes, pasa a minúsculas y quita espacios: "Sofía" -> "sofia"
        sin_tildes = "".join(
            c for c in unicodedata.normalize("NFD", name)
            if unicodedata.category(c) != "Mn"
        )
        return sin_tildes.lower().replace(" ", "")

    # --- PERSISTENCIA DE LAS PUBLICACIONES SUBIDAS POR EL USUARIO ---
    def _load_uploaded_posts(self):
        if os.path.exists(POSTS_MANIFEST):
            try:
                with open(POSTS_MANIFEST, "r", encoding="utf-8") as f:
                    return json.load(f)
            except Exception:
                return []
        return []

    def _save_uploaded_posts(self):
        try:
            with open(POSTS_MANIFEST, "w", encoding="utf-8") as f:
                json.dump(self.uploaded_posts, f, ensure_ascii=False, indent=2)
        except Exception:
            pass

    # --- ARMA EL FEED ALEATORIO DE LA SESIÓN (se recalcula cada ejecución) ---
    def generate_random_feed(self):
        session_posts = []
        files_by_slug = {}
        for fname in os.listdir(POSTS_DIR):
            stem, ext = os.path.splitext(fname)
            if ext.lower() not in (".png", ".jpg", ".jpeg", ".gif"):
                continue
            # El número (foto1, foto2...) es opcional: "fotodavid.png" también
            # funciona para una sola foto. Si vas a subir varias fotos de la
            # misma persona SÍ necesitas numerarlas (foto1david, foto2david...)
            # porque si no, no hay forma de diferenciarlas.
            m = re.match(r"^foto(\d*)(.+)$", stem.lower())
            if not m:
                continue
            slug = m.group(2)
            files_by_slug.setdefault(slug, []).append(os.path.join(POSTS_DIR, fname))

        for name in self._names_ordered():
            if name == self.current_user:
                # Tu usuario NUNCA recibe publicaciones aleatorias: solo
                # deben aparecer las que tú subas con "+ Publicar".
                continue

            candidates = files_by_slug.get(self._slug_name(name), [])
            num_posts = random.randint(2, 3)

            # Se usan las fotos reales que sí existan (hasta num_posts); si
            # todavía no has subido ninguna (o subiste menos de las que
            # tocaban), el resto de publicaciones se crea igual, pero con
            # una imagen "placeholder" gris en vez de saltárselas.
            chosen_paths = []
            if candidates:
                k = min(num_posts, len(candidates))
                chosen_paths.extend(random.sample(candidates, k))
            while len(chosen_paths) < num_posts:
                chosen_paths.append(None)

            for path in chosen_paths:
                session_posts.append({
                    "author": name,
                    "path": path,
                    "caption": random.choice(CAPTIONS_POOL),
                })

        # Se mezclan las de ejemplo (aleatorias, no persistentes) con las que
        # el usuario haya publicado antes (persistentes) y se revuelve el orden.
        self.feed_posts = self.uploaded_posts + session_posts
        random.shuffle(self.feed_posts)

    # --- SOLO SE MUESTRAN LAS PUBLICACIONES DE QUIEN SIGUES (o las tuyas) ---
    # Se filtra "en vivo" contra la matriz de adyacencia, así que apenas
    # sigues a alguien, sus publicaciones aparecen sin tener que regenerar
    # el feed ni reiniciar el programa.
    def _visible_feed_posts(self):
        if self.current_user not in self.user_indices:
            return []
        u_idx = self.user_indices[self.current_user]
        visible = []
        for post in self.feed_posts:
            author = post["author"]
            if author not in self.user_indices:
                continue  # autor de una publicación vieja de otra sesión/red
            if author == self.current_user:
                visible.append(post)
                continue
            a_idx = self.user_indices[author]
            if self.adjacency_matrix[u_idx][a_idx] == 1:
                visible.append(post)
        return visible

    def load_and_resize_image(self, path, size):
        try:
            target = size - 6
            if path and os.path.exists(path):
                img = Image.open(path).convert("RGBA")
            else:
                img = Image.new("RGBA", (target, target), color=self.C["bg_panel"])
            img = img.resize((target, target), Image.Resampling.LANCZOS)
            mask = Image.new("L", (target, target), 0)
            draw = ImageDraw.Draw(mask)
            draw.ellipse((0, 0, target, target), fill=255)
            output = Image.new("RGBA", (target, target), (0, 0, 0, 0))
            output.paste(img, (0, 0), mask=mask)
            return output
        except Exception:
            return Image.new("RGBA", (size - 6, size - 6), (148, 163, 184, 255))

    # ---------------------------------------------------------------
    # PANTALLA 1: LOGIN
    # ---------------------------------------------------------------
    def show_login(self):
        self.clear_root()
        C = self.C
        self.root.configure(bg=C["bg_main"])

        wrap = tk.Frame(self.root, bg=C["bg_main"])
        wrap.pack(expand=True, fill="both")

        card = tk.Frame(wrap, bg=C["bg_panel"], padx=55, pady=45,
                         highlightbackground=C["border"], highlightthickness=1)
        card.place(relx=0.5, rely=0.5, anchor="center")

        tk.Label(card, text="🎓 EspolConection", font=("Poppins", 26, "bold"),
                 bg=C["bg_panel"], fg=C["accent"]).pack(pady=(0, 6))
        tk.Label(card, text="Conecta con tu comunidad universitaria",
                 font=("Lato", 11), bg=C["bg_panel"], fg=C["text_sec"]).pack(pady=(0, 25))

        name_var = tk.StringVar()
        entry = tk.Entry(card, textvariable=name_var, font=("Lato", 13), width=26,
                          relief="flat", bg=C["bg_hover"], fg=C["text_main"],
                          insertbackground=C["text_main"])
        entry.pack(ipady=9, pady=(0, 8))
        entry.focus_set()

        error_label = tk.Label(card, text="", font=("Lato", 9), bg=C["bg_panel"], fg=C["red"])
        error_label.pack()

        def do_login(event=None):
            name = name_var.get().strip()
            if not name:
                error_label.config(text="Escribe un nombre para continuar.")
                return
            if name == self.celebrity:
                error_label.config(text="Ese nombre está reservado, prueba otro.")
                return
            self.current_user = name
            self.setup_network(name)
            self.generate_random_feed()
            self.show_main()

        entry.bind("<Return>", do_login)

        tk.Button(card, text="Ingresar", font=("Poppins", 11, "bold"),
                  bg=C["accent"], fg=C["btn_text_on_accent"], relief="flat",
                  padx=22, pady=9, activebackground=C["accent_light"],
                  command=do_login).pack(pady=15)

    # ---------------------------------------------------------------
    # GENERACIÓN DE LA RED INICIAL AL INICIAR SESIÓN
    # ---------------------------------------------------------------
    def setup_network(self, user_name):
        pool = BOT_POOL.copy()
        random.shuffle(pool)
        bots = pool[:7]
        names = [user_name] + bots + [self.celebrity]

        self.user_indices = {name: i for i, name in enumerate(names)}
        n = len(names)
        self.adjacency_matrix = [[0] * n for _ in range(n)]

        self.profiles = {}
        for i, name in enumerate(names):
            self.profiles[name] = {
                "color": AVATAR_COLORS[i % len(AVATAR_COLORS)],
                "photo": None,
                "banner": BANNER_PALETTE_LIGHT[i % len(BANNER_PALETTE_LIGHT)],
            }

        # Todos los bots siguen por defecto a la celebridad (para que sus
        # publicaciones/estadísticas tengan sentido desde el inicio), pero
        # el usuario que inicia sesión NO la sigue automáticamente.
        celeb_idx = self.user_indices[self.celebrity]
        user_idx = self.user_indices[user_name]
        for i in range(n):
            if i not in (celeb_idx, user_idx):
                self.adjacency_matrix[i][celeb_idx] = 1

        # Un poco de red orgánica preexistente entre los bots, para que las
        # sugerencias por "amigos en común" tengan sentido desde el inicio.
        bot_idx = [self.user_indices[b] for b in bots]
        for i in bot_idx:
            for j in bot_idx:
                if i != j and random.random() < 0.3:
                    self.adjacency_matrix[i][j] = 1

        # Nadie sigue todavía al usuario nuevo, y el usuario nuevo tampoco
        # sigue a nadie por defecto (ni siquiera a la celebridad). Se
        # ofrecen 3 personas al azar para empezar a seguir.
        self.initial_suggestions = random.sample(bots, min(3, len(bots)))

    # ---------------------------------------------------------------
    # TEMA CLARO / OSCURO
    # ---------------------------------------------------------------
    def toggle_theme(self):
        self.theme_name = "dark" if self.theme_name == "light" else "light"
        self.C = dict(DARK_THEME if self.theme_name == "dark" else LIGHT_THEME)
        self.show_main()

    # ---------------------------------------------------------------
    # PANTALLA 2: NAVBAR + PERFIL + FEED
    # ---------------------------------------------------------------
    def show_main(self):
        self.clear_root()
        C = self.C
        self.root.configure(bg=C["bg_main"])

        self.build_navbar()
        self.build_tab_bar()

        container = tk.Frame(self.root, bg=C["bg_main"])
        container.pack(expand=True, fill="both")

        scroll_canvas = tk.Canvas(container, bg=C["bg_main"], highlightthickness=0)
        scrollbar = tk.Scrollbar(container, orient="vertical", command=scroll_canvas.yview)
        body = tk.Frame(scroll_canvas, bg=C["bg_main"])

        body_window = scroll_canvas.create_window((0, 0), window=body, anchor="nw")
        body.bind("<Configure>", lambda e: scroll_canvas.configure(scrollregion=scroll_canvas.bbox("all")))
        scroll_canvas.bind("<Configure>", lambda e: scroll_canvas.itemconfig(body_window, width=e.width))
        scroll_canvas.configure(yscrollcommand=scrollbar.set)
        scroll_canvas.pack(side="left", fill="both", expand=True)
        scrollbar.pack(side="right", fill="y")
        scroll_canvas.bind_all("<MouseWheel>", lambda e: scroll_canvas.yview_scroll(int(-1 * (e.delta / 120)), "units"))

        if self.active_tab == "posts":
            self.build_posts_feed(body)
        else:
            self.build_profile_header(body)
            self.build_initial_suggestions(body)

            self.suggestions_container = tk.Frame(body, bg=C["bg_main"])
            self.suggestions_container.pack(fill="x", padx=40, pady=(5, 15))
            self.render_suggestions()

            self.build_all_users_section(body)

    def build_tab_bar(self):
        C = self.C
        bar = tk.Frame(self.root, bg=C["bg_main"])
        bar.pack(fill="x", padx=40, pady=(14, 0))

        def make_tab(text, key):
            active = self.active_tab == key
            tk.Button(
                bar, text=text, font=("Poppins", 11, "bold"),
                bg=(C["accent"] if active else C["bg_hover"]),
                fg=(C["btn_text_on_accent"] if active else C["text_main"]),
                relief="flat", padx=18, pady=9, activebackground=C["accent_light"],
                command=lambda k=key: self.switch_tab(k)
            ).pack(side="left", padx=(0, 8))

        make_tab("👥 Amigos", "friends")
        make_tab("📸 Publicaciones", "posts")

    def switch_tab(self, key):
        self.active_tab = key
        self.show_main()

    # ---------------------------------------------------------------
    # PESTAÑA "PUBLICACIONES"
    # ---------------------------------------------------------------
    def build_posts_feed(self, parent):
        C = self.C
        header = tk.Frame(parent, bg=C["bg_main"])
        header.pack(fill="x", padx=40, pady=(20, 8))
        tk.Label(header, text="📸 Publicaciones", font=("Poppins", 15, "bold"),
                 bg=C["bg_main"], fg=C["text_main"]).pack(side="left")
        tk.Button(header, text="+ Publicar", font=("Poppins", 10, "bold"), bg=C["accent"],
                  fg=C["btn_text_on_accent"], relief="flat", padx=14, pady=7,
                  activebackground=C["accent_light"], command=self.publish_new_post).pack(side="right")

        visible_posts = self._visible_feed_posts()

        if not visible_posts:
            tk.Label(
                parent,
                text="Aquí verás las publicaciones de las personas que sigas (y las tuyas).\n"
                     "Sigue a alguien en la pestaña '👥 Amigos' para que sus publicaciones\n"
                     "aparezcan aquí automáticamente, o usa '+ Publicar' para subir la tuya.",
                font=("Lato", 10), bg=C["bg_main"], fg=C["text_sec"], justify="left", wraplength=800
            ).pack(padx=40, pady=20, anchor="w")
            return

        self._post_images_refs = []  # evita que el garbage collector borre las fotos mostradas
        for post in visible_posts:
            self.build_post_card(parent, post)

    def build_post_card(self, parent, post):
        C = self.C
        card = tk.Frame(parent, bg=C["bg_panel"], highlightbackground=C["border"], highlightthickness=1)
        card.pack(fill="x", padx=40, pady=10)

        head = tk.Frame(card, bg=C["bg_panel"])
        head.pack(fill="x", padx=16, pady=(14, 8))
        avatar = tk.Canvas(head, width=40, height=40, bg=C["bg_panel"], highlightthickness=0)
        avatar.pack(side="left")
        self._draw_avatar(avatar, post["author"], 40)
        tk.Label(head, text=post["author"], font=("Lato", 11, "bold"), bg=C["bg_panel"],
                 fg=C["text_main"]).pack(side="left", padx=10)

        photo_img = self._load_post_photo(post["path"])
        self._post_images_refs.append(photo_img)
        tk.Label(card, image=photo_img, bg=C["bg_panel"]).pack(pady=(0, 10))

        tk.Label(card, text=post["caption"], font=("Lato", 10), bg=C["bg_panel"],
                 fg=C["text_main"], wraplength=900, justify="left"
                 ).pack(anchor="w", padx=16, pady=(0, 14))

    # Si "path" es None (todavía no subiste la foto real) o el archivo no
    # existe, se dibuja un rectángulo gris de "foto pendiente" en su lugar,
    # para que la publicación (con su descripción) se vea igual.
    def _load_post_photo(self, path, max_w=760, max_h=340):
        img = None
        if path and os.path.exists(path):
            try:
                img = Image.open(path).convert("RGB")
            except Exception:
                img = None

        if img is None:
            img = Image.new("RGB", (max_w, max_h), "#94a3b8")
            draw = ImageDraw.Draw(img)
            text = "Foto pendiente"
            try:
                bbox = draw.textbbox((0, 0), text)
                tw, th = bbox[2] - bbox[0], bbox[3] - bbox[1]
            except Exception:
                tw, th = (90, 12)
            draw.text(((max_w - tw) / 2, (max_h - th) / 2), text, fill="#f1f5f9")

        w, h = img.size
        scale = min(max_w / w, max_h / h, 1.0)
        new_size = (max(1, int(w * scale)), max(1, int(h * scale)))
        img = img.resize(new_size, Image.Resampling.LANCZOS)
        return ImageTk.PhotoImage(img)

    def publish_new_post(self):
        file_path = filedialog.askopenfilename(
            title="Selecciona una foto para publicar",
            filetypes=[("Imágenes", "*.png *.jpg *.jpeg *.gif")]
        )
        if not file_path:
            return
        caption = simpledialog.askstring("Publicar", "Escribe una pequeña descripción para tu publicación:")
        if caption is None:
            return
        caption = caption.strip() or "Sin descripción."

        ext = os.path.splitext(file_path)[1].lower() or ".png"
        unique_name = f"post_{len(self.uploaded_posts) + 1}_{self._slug_name(self.current_user)}_{random.randint(1000, 9999)}{ext}"
        dest = os.path.join(POSTS_UPLOADS_DIR, unique_name)
        shutil.copy(file_path, dest)

        new_post = {"author": self.current_user, "path": dest, "caption": caption}
        self.uploaded_posts.append(new_post)
        self._save_uploaded_posts()
        self.feed_posts.insert(0, new_post)  # aparece de primero, como recién publicado

        self.active_tab = "posts"
        self.show_main()

    def build_navbar(self):
        C = self.C
        navbar = tk.Frame(self.root, bg=C["bg_panel"], height=66,
                           highlightbackground=C["border"], highlightthickness=1)
        navbar.pack(side="top", fill="x")
        navbar.pack_propagate(False)

        tk.Label(navbar, text="EspolConection", font=("Poppins", 19, "bold"),
                 bg=C["bg_panel"], fg=C["accent"]).pack(side="left", padx=25)

        right = tk.Frame(navbar, bg=C["bg_panel"])
        right.pack(side="right", padx=20)

        theme_icon = "🌙" if self.theme_name == "light" else "☀️"
        tk.Button(right, text=theme_icon, font=("Poppins", 12), bg=C["bg_hover"],
                  fg=C["text_main"], relief="flat", padx=10, pady=6,
                  activebackground=C["border"], command=self.toggle_theme
                  ).pack(side="left", padx=6)

        tk.Button(right, text="🧮 Análisis Avanzado", font=("Poppins", 10, "bold"),
                  bg=C["bg_hover"], fg=C["text_main"], relief="flat",
                  padx=14, pady=9, highlightbackground=C["border"], highlightthickness=1,
                  command=self.open_advanced_analysis).pack(side="left", padx=6)

        tk.Button(right, text="🎯 Jugar", font=("Poppins", 10, "bold"),
                  bg=C["gold"], fg="#1f2937", relief="flat",
                  padx=14, pady=9, activebackground=C["gold"],
                  command=self.open_erdos_game).pack(side="left", padx=6)

        tk.Button(right, text="⚙️ Administrar App", font=("Poppins", 10, "bold"),
                  bg=C["accent"], fg=C["btn_text_on_accent"], relief="flat",
                  padx=14, pady=9, activebackground=C["accent_light"],
                  command=self.open_admin_panel).pack(side="left", padx=6)

    # ---------------------------------------------------------------
    # TARJETA DE PERFIL ESTILO TWITTER (banner + avatar superpuesto)
    # ---------------------------------------------------------------
    def build_profile_header(self, parent):
        C = self.C
        prof = self.profiles[self.current_user]

        card = tk.Frame(parent, bg=C["bg_panel"], highlightbackground=C["border"], highlightthickness=1)
        card.pack(fill="x", padx=40, pady=(20, 10))

        # --- Banner "glass": esquinas redondeadas + franja translúcida ---
        banner = tk.Canvas(card, height=110, bg=C["bg_panel"], highlightthickness=0, cursor="hand2")
        banner.pack(fill="x")

        def draw_banner(event=None):
            banner.delete("all")
            w = banner.winfo_width() or 1100
            create_rounded_rect(banner, 0, 0, w, 110, radius=24, fill=prof["banner"], outline="")
            # franja translúcida simulada (glassmorphism aproximado en Tkinter)
            banner.create_rectangle(0, 66, w, 110, fill=C["bg_panel"], stipple="gray25", outline="")

        banner.bind("<Configure>", draw_banner)
        banner.bind("<Button-1>", lambda e: self.cycle_banner())
        tk.Label(card, text="🎨 Toca el banner para cambiar de color", font=("Lato", 8),
                 bg=C["bg_panel"], fg=C["text_sec"]).place(relx=1.0, y=112, anchor="ne", x=-15)

        avatar_canvas = tk.Canvas(card, width=100, height=100, bg=C["bg_panel"], highlightthickness=0)
        avatar_canvas.place(x=25, y=62)
        self._draw_avatar(avatar_canvas, self.current_user, 100)
        avatar_canvas.bind("<Double-Button-1>", lambda e: self.change_own_photo())

        info = tk.Frame(card, bg=C["bg_panel"])
        info.pack(fill="x", padx=25, pady=(58, 8))
        tk.Label(info, text=self.current_user, font=("Poppins", 17, "bold"),
                 bg=C["bg_panel"], fg=C["text_main"]).pack(anchor="w")
        tk.Label(info, text="Estudiante ESPOL 🎓  ·  doble clic en la foto para cambiarla",
                 font=("Lato", 9), bg=C["bg_panel"], fg=C["text_sec"]).pack(anchor="w")

        u_idx = self.user_indices[self.current_user]
        n = len(self.adjacency_matrix)
        seguidores = sum(self.adjacency_matrix[i][u_idx] for i in range(n))
        siguiendo = sum(self.adjacency_matrix[u_idx])

        tk.Label(info, text=f"👥  {seguidores} seguidores      ➡️  {siguiendo} seguidos",
                 font=("Lato", 11, "bold"), bg=C["bg_panel"], fg=C["text_main"]
                 ).pack(anchor="w", pady=(10, 12))

    def _draw_avatar(self, canvas, name, size):
        C = self.C
        r = size / 2
        photo_path = self.profiles.get(name, {}).get("photo")
        if photo_path and os.path.exists(photo_path):
            pil_img = self.load_and_resize_image(photo_path, size)
            tk_img = ImageTk.PhotoImage(pil_img)
            canvas.image = tk_img  # evita que el garbage collector la borre
            canvas.create_oval(3, 3, size - 3, size - 3, outline=C["bg_panel"], width=4)
            canvas.create_image(r, r, image=tk_img)
        else:
            color = self.profiles.get(name, {}).get("color", "#94a3b8")
            canvas.create_oval(3, 3, size - 3, size - 3, fill=color, outline=C["bg_panel"], width=4)
            initials = "".join([p[0] for p in name.split() if p.isalnum() or p.isalpha()][:2]).upper()
            if not initials:
                initials = name[:2].upper()
            canvas.create_text(r, r, text=initials, font=("Poppins", int(size / 4), "bold"), fill="#ffffff")

    def cycle_banner(self):
        palette = BANNER_PALETTE_DARK if self.theme_name == "dark" else BANNER_PALETTE_LIGHT
        current = self.profiles[self.current_user]["banner"]
        idx = (palette.index(current) + 1) if current in palette else 0
        idx = idx % len(palette)
        self.profiles[self.current_user]["banner"] = palette[idx]
        self.show_main()

    def change_own_photo(self):
        file_path = filedialog.askopenfilename(
            title="Foto de perfil", filetypes=[("Imágenes", "*.png *.jpg *.jpeg *.gif")]
        )
        if file_path:
            dest = os.path.join(PHOTOS_DIR, f"{self.current_user}.png")
            shutil.copy(file_path, dest)
            self.profiles[self.current_user]["photo"] = dest
            self.show_main()

    # ---------------------------------------------------------------
    # "PERSONAS QUE PODRÍAS CONOCER" — 3 SUGERENCIAS INICIALES
    # ---------------------------------------------------------------
    def build_initial_suggestions(self, parent):
        C = self.C
        if not self.initial_suggestions:
            return
        card = tk.Frame(parent, bg=C["bg_panel"], highlightbackground=C["border"], highlightthickness=1)
        card.pack(fill="x", padx=40, pady=10)

        tk.Label(card, text="✨ Personas que podrías conocer", font=("Poppins", 13, "bold"),
                 bg=C["bg_panel"], fg=C["text_main"]).pack(anchor="w", padx=18, pady=(14, 6))

        row = tk.Frame(card, bg=C["bg_panel"])
        row.pack(fill="x", padx=18, pady=(0, 16))
        for name in self.initial_suggestions:
            self.build_mini_follow_card(row, name)

    def build_mini_follow_card(self, parent, name):
        C = self.C
        u_idx = self.user_indices[self.current_user]
        t_idx = self.user_indices[name]
        following = self.adjacency_matrix[u_idx][t_idx] == 1

        card = tk.Frame(parent, bg=C["bg_hover"], padx=16, pady=14,
                         highlightbackground=C["border"], highlightthickness=1)
        card.pack(side="left", padx=8)

        avatar = tk.Canvas(card, width=64, height=64, bg=C["bg_hover"], highlightthickness=0, cursor="hand2")
        avatar.pack()
        self._draw_avatar(avatar, name, 64)
        avatar.bind("<Double-Button-1>", lambda e, n=name: self.show_mini_profile(e, n))

        tk.Label(card, text=name, font=("Lato", 10, "bold"), bg=C["bg_hover"],
                 fg=C["text_main"]).pack(pady=(8, 6))

        btn_text = "✓ Siguiendo" if following else "+ Seguir"
        btn_bg = C["border"] if following else C["accent"]
        btn_fg = C["text_main"] if following else C["btn_text_on_accent"]
        tk.Button(card, text=btn_text, font=("Lato", 9, "bold"), bg=btn_bg, fg=btn_fg,
                  relief="flat", padx=10, pady=5, command=lambda n=name: self.toggle_follow(n)
                  ).pack()

    # ---------------------------------------------------------------
    # SEGUIR / DEJAR DE SEGUIR
    # ---------------------------------------------------------------
    def toggle_follow(self, name):
        u_idx = self.user_indices[self.current_user]
        t_idx = self.user_indices[name]

        if self.adjacency_matrix[u_idx][t_idx] == 1:
            self.adjacency_matrix[u_idx][t_idx] = 0
        else:
            self.adjacency_matrix[u_idx][t_idx] = 1
            self.adjacency_matrix[t_idx][u_idx] = 1  # ahora todos a quien sigues te siguen de vuelta

        self.show_main()

    # ---------------------------------------------------------------
    # SUGERENCIAS ESTILO INSTAGRAM (amigos de tus amigos, ordenadas)
    # ---------------------------------------------------------------
    def compute_suggestions(self):
        u_idx = self.user_indices[self.current_user]
        A = self.adjacency_matrix
        n = len(A)
        names = self._names_ordered()

        scores = {}
        for k in range(n):
            if A[u_idx][k] == 1:  # alguien a quien sigo
                for v in range(n):
                    if v != u_idx and A[k][v] == 1 and A[u_idx][v] == 0:
                        scores[names[v]] = scores.get(names[v], 0) + 1

        ranked = sorted(scores.items(), key=lambda x: (-x[1], x[0]))
        return ranked

    def render_suggestions(self):
        for w in self.suggestions_container.winfo_children():
            w.destroy()
        C = self.C

        tk.Label(self.suggestions_container, text="🔎 Sugerencias para ti", font=("Poppins", 14, "bold"),
                 bg=C["bg_main"], fg=C["text_main"]).pack(anchor="w", pady=(10, 8))

        ranked = self.compute_suggestions()
        if not ranked:
            tk.Label(self.suggestions_container, text="Sigue a más personas para desbloquear sugerencias.",
                     font=("Lato", 10), bg=C["bg_main"], fg=C["text_sec"]).pack(anchor="w")
            return

        limit = len(ranked) if self.suggestions_expanded else min(5, len(ranked))
        for name, count in ranked[:limit]:
            self.build_suggestion_row(self.suggestions_container, name, count)

        if len(ranked) > 5:
            btn_text = "Ver menos ▲" if self.suggestions_expanded else f"Ver más ({len(ranked) - 5}) ▼"
            tk.Button(self.suggestions_container, text=btn_text, font=("Lato", 9, "bold"),
                      bg=C["bg_hover"], fg=C["accent"], relief="flat", padx=12, pady=7,
                      command=self.toggle_expand_suggestions).pack(pady=10)

    def toggle_expand_suggestions(self):
        self.suggestions_expanded = not self.suggestions_expanded
        self.render_suggestions()

    def build_suggestion_row(self, parent, name, count):
        C = self.C
        row = tk.Frame(parent, bg=C["bg_panel"], highlightbackground=C["border"],
                        highlightthickness=1, padx=14, pady=10)
        row.pack(fill="x", pady=4)
        row.grid_columnconfigure(1, weight=1)

        avatar = tk.Canvas(row, width=50, height=50, bg=C["bg_panel"], highlightthickness=0, cursor="hand2")
        avatar.grid(row=0, column=0, rowspan=2, padx=(0, 14))
        self._draw_avatar(avatar, name, 50)
        avatar.bind("<Double-Button-1>", lambda e, n=name: self.show_mini_profile(e, n))

        name_label = tk.Label(row, text=name, font=("Lato", 11, "bold"), bg=C["bg_panel"], fg=C["text_main"])
        name_label.grid(row=0, column=1, sticky="w")
        name_label.bind("<Double-Button-1>", lambda e, n=name: self.show_mini_profile(e, n))

        mutual_txt = f"{count} amigo(s) en común" if count > 0 else "Sugerido para ti"
        tk.Label(row, text=mutual_txt, font=("Lato", 9), bg=C["bg_panel"], fg=C["text_sec"]
                 ).grid(row=1, column=1, sticky="w")

        tk.Button(row, text="+ Seguir", font=("Lato", 9, "bold"), bg=C["accent"],
                  fg=C["btn_text_on_accent"], relief="flat", padx=12, pady=6,
                  command=lambda n=name: self.toggle_follow(n)
                  ).grid(row=0, column=2, rowspan=2, padx=6)

    # ---------------------------------------------------------------
    # POPUP "MINI PERFIL" AL HACER DOBLE CLIC EN UN USUARIO SUGERIDO
    # ---------------------------------------------------------------
    def show_mini_profile(self, event, name):
        C = self.C
        popup = tk.Toplevel(self.root)
        popup.overrideredirect(True)
        x = min(event.x_root + 15, self.root.winfo_screenwidth() - 280)
        y = min(event.y_root, self.root.winfo_screenheight() - 300)
        popup.geometry(f"260x290+{x}+{y}")
        popup.configure(bg=C["bg_panel"], highlightbackground=C["border"], highlightthickness=2)

        header = tk.Frame(popup, bg=C["bg_panel"])
        header.pack(fill="x", padx=14, pady=(14, 4))
        avatar = tk.Canvas(header, width=44, height=44, bg=C["bg_panel"], highlightthickness=0)
        avatar.pack(side="left")
        self._draw_avatar(avatar, name, 44)
        tk.Label(header, text=name, font=("Poppins", 12, "bold"), bg=C["bg_panel"],
                 fg=C["text_main"]).pack(side="left", padx=10)

        t_idx = self.user_indices[name]
        A = self.adjacency_matrix
        n = len(A)
        seguidores = sum(A[i][t_idx] for i in range(n))
        siguiendo = sum(A[t_idx])
        tk.Label(popup, text=f"👥 {seguidores} seguidores   ➡️ {siguiendo} seguidos",
                 font=("Lato", 9), bg=C["bg_panel"], fg=C["text_sec"]).pack(pady=(0, 8))

        path = bfs_shortest_path(self.adjacency_matrix, self.user_indices, self.current_user, name)
        if path is None:
            grado_txt = "Sin conexión directa por flechas hacia ti"
        elif len(path) == 1:
            grado_txt = "Eres tú"
        else:
            grado_txt = f"Grado de separación contigo: {len(path) - 1} paso(s)"
        tk.Label(popup, text=grado_txt, font=("Lato", 9, "bold"), bg=C["bg_panel"],
                 fg=C["accent"], wraplength=230, justify="left").pack(padx=14, pady=(0, 8), anchor="w")

        tk.Label(popup, text="Sigue a:", font=("Lato", 10, "bold"), bg=C["bg_panel"],
                 fg=C["text_main"]).pack(anchor="w", padx=14)

        names = self._names_ordered()
        following_names = [names[j] for j in range(n) if A[t_idx][j] == 1]
        list_box = tk.Frame(popup, bg=C["bg_panel"])
        list_box.pack(fill="both", expand=True, padx=14, pady=(4, 6))
        if following_names:
            for fname in following_names[:6]:
                tk.Label(list_box, text=f"• {fname}", font=("Lato", 9), bg=C["bg_panel"],
                         fg=C["text_sec"]).pack(anchor="w")
            if len(following_names) > 6:
                tk.Label(list_box, text=f"… y {len(following_names) - 6} más", font=("Lato", 8, "italic"),
                         bg=C["bg_panel"], fg=C["text_sec"]).pack(anchor="w")
        else:
            tk.Label(list_box, text="Aún no sigue a nadie.", font=("Lato", 9), bg=C["bg_panel"],
                     fg=C["text_sec"]).pack(anchor="w")

        tk.Button(popup, text="Cerrar", font=("Lato", 9), bg=C["bg_hover"], fg=C["text_main"],
                  relief="flat", command=popup.destroy).pack(pady=(0, 12))
        popup.bind("<FocusOut>", lambda e: popup.destroy())
        popup.focus_set()

    # ---------------------------------------------------------------
    # LISTA COMPLETA DE USUARIOS (debajo de las sugerencias)
    # ---------------------------------------------------------------
    def build_all_users_section(self, parent):
        C = self.C
        card = tk.Frame(parent, bg=C["bg_panel"], highlightbackground=C["border"], highlightthickness=1)
        card.pack(fill="x", padx=40, pady=(5, 30))

        tk.Label(card, text="👥 Todos los usuarios", font=("Poppins", 14, "bold"),
                 bg=C["bg_panel"], fg=C["text_main"]).pack(anchor="w", padx=18, pady=(14, 8))

        names = [n for n in self._names_ordered() if n != self.current_user]
        for i, name in enumerate(names):
            self.build_user_directory_row(card, name, last=(i == len(names) - 1))

    def build_user_directory_row(self, parent, name, last=False):
        C = self.C
        row = tk.Frame(parent, bg=C["bg_panel"], padx=18, pady=8)
        row.pack(fill="x")
        row.grid_columnconfigure(1, weight=1)

        avatar = tk.Canvas(row, width=42, height=42, bg=C["bg_panel"], highlightthickness=0, cursor="hand2")
        avatar.grid(row=0, column=0, padx=(0, 12))
        self._draw_avatar(avatar, name, 42)
        avatar.bind("<Double-Button-1>", lambda e, n=name: self.show_mini_profile(e, n))

        label_frame = tk.Frame(row, bg=C["bg_panel"])
        label_frame.grid(row=0, column=1, sticky="w")
        display_name = name + ("  ⭐" if name == self.celebrity else "")
        name_lbl = tk.Label(label_frame, text=display_name, font=("Lato", 10, "bold"),
                             bg=C["bg_panel"], fg=C["text_main"])
        name_lbl.pack(anchor="w")
        name_lbl.bind("<Double-Button-1>", lambda e, n=name: self.show_mini_profile(e, n))

        t_idx = self.user_indices[name]
        n = len(self.adjacency_matrix)
        seguidores = sum(self.adjacency_matrix[i][t_idx] for i in range(n))
        siguiendo = sum(self.adjacency_matrix[t_idx])
        tk.Label(label_frame, text=f"👥 {seguidores}   ➡️ {siguiendo}", font=("Lato", 8),
                 bg=C["bg_panel"], fg=C["text_sec"]).pack(anchor="w")

        u_idx = self.user_indices[self.current_user]
        following = self.adjacency_matrix[u_idx][t_idx] == 1
        btn_text = "✓ Siguiendo" if following else "+ Seguir"
        btn_bg = C["border"] if following else C["accent"]
        btn_fg = C["text_main"] if following else C["btn_text_on_accent"]
        tk.Button(row, text=btn_text, font=("Lato", 9, "bold"), bg=btn_bg, fg=btn_fg,
                  relief="flat", padx=10, pady=5, command=lambda n=name: self.toggle_follow(n)
                  ).grid(row=0, column=2, padx=6)

        if not last:
            tk.Frame(parent, height=1, bg=C["border"]).pack(fill="x", padx=18)

    # ---------------------------------------------------------------
    # PANEL "ADMINISTRAR APP": MATRIZ + AGREGAR/ELIMINAR + GRAFO
    # ---------------------------------------------------------------
    def open_admin_panel(self):
        C = self.C
        win = tk.Toplevel(self.root)
        win.title("Administrar App")
        win.geometry("1020x780")
        win.configure(bg=C["bg_main"])

        tk.Label(win, text="⚙️ Administrar App", font=("Poppins", 16, "bold"),
                 bg=C["bg_main"], fg=C["text_main"]).pack(pady=(18, 4))
        tk.Label(win, text="Toca a un usuario abajo para ver sus amigos y sus conexiones de grado 2 y 3.",
                 font=("Lato", 9), bg=C["bg_main"], fg=C["text_sec"]).pack(pady=(0, 10))

        actions = tk.Frame(win, bg=C["bg_main"])
        actions.pack(pady=5)

        tk.Button(actions, text="+ Agregar Persona", font=("Poppins", 10, "bold"),
                  bg=C["accent"], fg=C["btn_text_on_accent"], relief="flat", padx=14, pady=8,
                  activebackground=C["accent_light"],
                  command=lambda: self.admin_add_person(win)).pack(side="left", padx=6)

        tk.Button(actions, text="🗑️ Eliminar Persona", font=("Poppins", 10, "bold"),
                  bg=C["red"], fg="#ffffff", relief="flat", padx=14, pady=8,
                  command=lambda: self.admin_delete_person(win)).pack(side="left", padx=6)

        tk.Button(actions, text="🔗 Ver Grados de Separación", font=("Poppins", 10, "bold"),
                  bg=C["bg_hover"], fg=C["text_main"], relief="flat", padx=14, pady=8,
                  highlightbackground=C["border"], highlightthickness=1,
                  command=self.open_degrees_window).pack(side="left", padx=6)

        tk.Button(actions, text="📋 Mostrar Matriz", font=("Poppins", 10, "bold"),
                  bg=C["bg_hover"], fg=C["text_main"], relief="flat", padx=14, pady=8,
                  highlightbackground=C["border"], highlightthickness=1,
                  command=self.open_matrix_window).pack(side="left", padx=6)

        # --- SECCIÓN "AMIGOS Y CONEXIONES" (burbujas + info debajo) ---
        self.admin_selected_user = None

        tk.Label(win, text="👥 Amigos y Conexiones", font=("Poppins", 13, "bold"),
                 bg=C["bg_main"], fg=C["text_main"]).pack(anchor="w", padx=20, pady=(18, 2))

        bubbles_wrap = tk.Frame(win, bg=C["bg_panel"], highlightbackground=C["border"], highlightthickness=1)
        bubbles_wrap.pack(padx=20, pady=(0, 10), fill="x")

        bscroll = tk.Canvas(bubbles_wrap, bg=C["bg_panel"], highlightthickness=0, height=170)
        bscroll_y = tk.Scrollbar(bubbles_wrap, orient="vertical", command=bscroll.yview)
        self.admin_bubbles_frame = tk.Frame(bscroll, bg=C["bg_panel"])
        bscroll.create_window((0, 0), window=self.admin_bubbles_frame, anchor="nw")
        self.admin_bubbles_frame.bind(
            "<Configure>", lambda e: bscroll.configure(scrollregion=bscroll.bbox("all"))
        )
        bscroll.configure(yscrollcommand=bscroll_y.set)
        bscroll.pack(side="left", fill="both", expand=True, padx=10, pady=10)
        bscroll_y.pack(side="right", fill="y")

        self.admin_info_frame = tk.Frame(win, bg=C["bg_panel"], highlightbackground=C["border"], highlightthickness=1)
        self.admin_info_frame.pack(padx=20, pady=(0, 20), fill="both", expand=True)

        self.render_admin_bubbles()
        self.render_admin_selected_info()

    # --- BURBUJAS: UN CÍRCULO CON FOTO/INICIALES POR CADA USUARIO ---
    def render_admin_bubbles(self):
        C = self.C
        for w in self.admin_bubbles_frame.winfo_children():
            w.destroy()

        names = self._names_ordered()
        per_row = 7
        row = None
        for i, name in enumerate(names):
            if i % per_row == 0:
                row = tk.Frame(self.admin_bubbles_frame, bg=C["bg_panel"])
                row.pack(anchor="w", pady=4)

            col = tk.Frame(row, bg=C["bg_panel"], width=76)
            col.pack(side="left", padx=6)

            selected = (name == self.admin_selected_user)
            avatar = tk.Canvas(col, width=58, height=58, bg=C["bg_panel"], highlightthickness=0, cursor="hand2")
            avatar.pack()
            self._draw_avatar(avatar, name, 58)
            if selected:
                avatar.create_oval(2, 2, 56, 56, outline=C["accent"], width=3)
            avatar.bind("<Button-1>", lambda e, n=name: self.select_admin_user(n))

            display_name = name[:9] + ("⭐" if name == self.celebrity else "")
            lbl = tk.Label(col, text=display_name, font=("Lato", 8, "bold" if selected else "normal"),
                           bg=C["bg_panel"], fg=(C["accent"] if selected else C["text_main"]))
            lbl.pack()
            lbl.bind("<Button-1>", lambda e, n=name: self.select_admin_user(n))

    def select_admin_user(self, name):
        self.admin_selected_user = name
        self.render_admin_bubbles()
        self.render_admin_selected_info()

    # --- CONEXIONES DE GRADO 1 (amigos), 2 (amigos de amigos) Y 3 ---
    # Grado 1: a quién sigue directamente el usuario.
    # Grado 2: a quién siguen sus contactos de grado 1 (quitando al propio
    #          usuario y a quienes ya son grado 1).
    # Grado 3: a quién siguen los de grado 2 (quitando 0/1/2). Todo esto
    # respeta el sentido de las flechas, igual que el resto de la app.
    def _degree_connections(self, name):
        A = self.adjacency_matrix
        idx_of = self.user_indices
        names = self._names_ordered()

        def out_neighbors(n):
            i = idx_of[n]
            return [names[j] for j in range(len(names)) if A[i][j] == 1]

        visited = {name}
        grado1 = sorted(set(out_neighbors(name)) - visited)
        visited |= set(grado1)

        grado2_set = set()
        for amigo in grado1:
            grado2_set.update(out_neighbors(amigo))
        grado2_set -= visited
        grado2 = sorted(grado2_set)
        visited |= grado2_set

        grado3_set = set()
        for amigo2 in grado2:
            grado3_set.update(out_neighbors(amigo2))
        grado3_set -= visited
        grado3 = sorted(grado3_set)

        return grado1, grado2, grado3

    def render_admin_selected_info(self):
        C = self.C
        for w in self.admin_info_frame.winfo_children():
            w.destroy()

        if self.admin_selected_user is None or self.admin_selected_user not in self.user_indices:
            tk.Label(self.admin_info_frame, text="Selecciona un usuario arriba para ver sus conexiones.",
                     font=("Lato", 10), bg=C["bg_panel"], fg=C["text_sec"]).pack(pady=25)
            return

        name = self.admin_selected_user

        header = tk.Frame(self.admin_info_frame, bg=C["bg_panel"])
        header.pack(fill="x", padx=18, pady=(16, 8))
        avatar = tk.Canvas(header, width=54, height=54, bg=C["bg_panel"], highlightthickness=0)
        avatar.pack(side="left")
        self._draw_avatar(avatar, name, 54)
        tk.Label(header, text=name, font=("Poppins", 13, "bold"), bg=C["bg_panel"],
                 fg=C["text_main"]).pack(side="left", padx=12)
        tk.Button(header, text="📷 Cambiar Foto", font=("Lato", 9, "bold"), bg=C["accent"],
                  fg=C["btn_text_on_accent"], relief="flat", padx=10, pady=6,
                  command=lambda n=name: self.change_user_photo(n)).pack(side="right", padx=6)

        grado1, grado2, grado3 = self._degree_connections(name)

        def fmt(lst):
            return ", ".join(lst) if lst else "— ninguno —"

        tk.Label(self.admin_info_frame, text=f"👥 Amigos (grado 1): {fmt(grado1)}",
                 font=("Lato", 10, "bold"), bg=C["bg_panel"], fg=C["text_main"],
                 wraplength=920, justify="left").pack(anchor="w", padx=18, pady=(2, 4))
        tk.Label(self.admin_info_frame, text=f"🔗 Conexión grado 2 (amigos de amigos): {fmt(grado2)}",
                 font=("Lato", 10), bg=C["bg_panel"], fg=C["text_sec"],
                 wraplength=920, justify="left").pack(anchor="w", padx=18, pady=4)
        tk.Label(self.admin_info_frame, text=f"🔗🔗 Conexión grado 3: {fmt(grado3)}",
                 font=("Lato", 10), bg=C["bg_panel"], fg=C["text_sec"],
                 wraplength=920, justify="left").pack(anchor="w", padx=18, pady=(4, 16))

    def change_user_photo(self, name):
        file_path = filedialog.askopenfilename(
            title=f"Foto de perfil de {name}", filetypes=[("Imágenes", "*.png *.jpg *.jpeg *.gif")]
        )
        if not file_path:
            return
        dest = os.path.join(PHOTOS_DIR, f"{name}.png")
        shutil.copy(file_path, dest)
        self.profiles[name]["photo"] = dest
        self.render_admin_bubbles()
        self.render_admin_selected_info()
        if self.root.winfo_exists():
            self.show_main()

    # --- VENTANA APARTE "MOSTRAR MATRIZ" ---
    def open_matrix_window(self):
        C = self.C
        win = tk.Toplevel(self.root)
        win.title("Mostrar Matriz")
        win.geometry("1150x820")
        win.configure(bg=C["bg_main"])

        tk.Label(win, text="📋 Matriz de Adyacencia", font=("Poppins", 15, "bold"),
                 bg=C["bg_main"], fg=C["text_main"]).pack(pady=(18, 2))
        tk.Label(win, text="Fila SIGUE A columna. Un clic invierte solo esa flecha (grafo dirigido).",
                 font=("Lato", 9), bg=C["bg_main"], fg=C["text_sec"]).pack(pady=(0, 10))

        tk.Button(win, text="🔢 Calcular A² y A³ (conexiones grado 2 y 3)", font=("Poppins", 10, "bold"),
                  bg=C["accent"], fg=C["btn_text_on_accent"], relief="flat", padx=14, pady=8,
                  activebackground=C["accent_light"],
                  command=lambda: self.render_power_matrices(win)).pack(pady=(0, 10))

        matrix_wrap = tk.Frame(win, bg=C["bg_panel"], highlightbackground=C["border"], highlightthickness=1)
        matrix_wrap.pack(padx=20, pady=(0, 10))
        self.render_admin_matrix(matrix_wrap)

        self.power_matrices_frame = tk.Frame(win, bg=C["bg_main"])
        self.power_matrices_frame.pack(padx=20, pady=(0, 20), fill="both", expand=True)

    # A² = A x A: cada celda [i][j] cuenta cuántos caminos de EXACTAMENTE 2
    # flechas hay de i a j -> eso es la "conexión de grado 2" (amigos de tus
    # amigos). A³ = A² x A hace lo mismo para caminos de 3 flechas.
    def matrix_multiply(self, m1, m2):
        size = len(m1)
        result = [[0] * size for _ in range(size)]
        for i in range(size):
            for j in range(size):
                total = 0
                for k in range(size):
                    total += m1[i][k] * m2[k][j]
                result[i][j] = total
        return result

    def render_power_matrices(self, win):
        C = self.C
        for w in self.power_matrices_frame.winfo_children():
            w.destroy()

        names = self._names_ordered()
        A = self.adjacency_matrix
        A2 = self.matrix_multiply(A, A)
        A3 = self.matrix_multiply(A2, A)

        # Igual que en la primera versión: una columna para A² y otra para
        # A³, lado a lado, sin scroll interno.
        columns = tk.Frame(self.power_matrices_frame, bg=C["bg_main"])
        columns.pack(fill="both", expand=True)

        col1 = tk.Frame(columns, bg=C["bg_panel"], highlightbackground=C["border"], highlightthickness=1)
        col1.pack(side="left", padx=10, pady=5, fill="both", expand=True)
        col2 = tk.Frame(columns, bg=C["bg_panel"], highlightbackground=C["border"], highlightthickness=1)
        col2.pack(side="left", padx=10, pady=5, fill="both", expand=True)

        tk.Label(col1, text="A² (grado 2 — amigos de tus amigos)", font=("Poppins", 11, "bold"),
                 bg=C["bg_panel"], fg=C["text_main"]).pack(pady=(10, 6))
        self._draw_readonly_matrix(col1, A2, names)

        tk.Label(col2, text="A³ (grado 3)", font=("Poppins", 11, "bold"),
                 bg=C["bg_panel"], fg=C["text_main"]).pack(pady=(10, 6))
        self._draw_readonly_matrix(col2, A3, names)

    def _draw_readonly_matrix(self, parent, matrix, names):
        C = self.C
        grid_frame = tk.Frame(parent, bg=C["bg_panel"])
        grid_frame.pack(padx=8, pady=(0, 12))

        for j, name in enumerate(names):
            tk.Label(grid_frame, text=name[:4], font=("Lato", 7, "bold"), bg=C["bg_hover"],
                     fg=C["text_sec"], width=4).grid(row=0, column=j + 1, padx=1, pady=1)
        for i, name in enumerate(names):
            tk.Label(grid_frame, text=name[:7], font=("Lato", 7, "bold"), bg=C["bg_hover"],
                     fg=C["text_sec"], width=7, anchor="e").grid(row=i + 1, column=0, padx=1, pady=1)
            for j in range(len(names)):
                val = matrix[i][j]
                tk.Label(grid_frame, text=str(val), bg=(C["bg_hover"] if val > 0 else C["bg_main"]),
                         fg=C["text_main"], width=4).grid(row=i + 1, column=j + 1, padx=1, pady=1)

    def render_admin_matrix(self, parent):
        C = self.C
        for w in parent.winfo_children():
            w.destroy()

        names = self._names_ordered()
        grid_frame = tk.Frame(parent, bg=C["bg_panel"])
        grid_frame.pack(padx=10, pady=10)

        tk.Label(grid_frame, text="Fila ↓ / Col →", font=("Lato", 8, "italic"), bg=C["bg_hover"],
                 fg=C["text_sec"], width=12).grid(row=0, column=0, padx=1, pady=1)

        for j, name in enumerate(names):
            tk.Label(grid_frame, text=name[:6], font=("Lato", 8, "bold"), bg=C["bg_hover"],
                     fg=C["text_main"], width=7).grid(row=0, column=j + 1, padx=1, pady=1)

        for i, name in enumerate(names):
            tk.Label(grid_frame, text=name, font=("Lato", 8, "bold"), bg=C["bg_hover"],
                     fg=C["text_main"], width=13, anchor="e").grid(row=i + 1, column=0, padx=1, pady=1)
            for j in range(len(names)):
                if i == j:
                    tk.Button(grid_frame, text="-", state="disabled", bg=C["bg_main"],
                              disabledforeground=C["text_sec"], width=5
                              ).grid(row=i + 1, column=j + 1, padx=1, pady=1)
                else:
                    val = self.adjacency_matrix[i][j]
                    btn = tk.Button(
                        grid_frame, text=str(val), width=5, relief="flat",
                        bg=(C["accent"] if val == 1 else C["bg_hover"]),
                        fg=(C["btn_text_on_accent"] if val == 1 else C["text_main"]),
                        command=lambda r=i, c=j, p=parent: self.toggle_admin_matrix(r, c, p)
                    )
                    btn.grid(row=i + 1, column=j + 1, padx=1, pady=1)

    def toggle_admin_matrix(self, r, c, parent):
        self.adjacency_matrix[r][c] = 0 if self.adjacency_matrix[r][c] == 1 else 1
        self.render_admin_matrix(parent)

    def admin_add_person(self, win):
        if len(self.user_indices) >= MAX_USUARIOS:
            messagebox.showinfo("Límite alcanzado",
                                 f"Ya hay {MAX_USUARIOS} usuarios, que es el máximo permitido.", parent=win)
            return

        name = simpledialog.askstring("Agregar persona", "Nombre del nuevo perfil:", parent=win)
        if not name:
            return
        name = name.strip()
        if not name or name in self.user_indices:
            messagebox.showinfo("Agregar persona", "Ese nombre ya existe o es inválido.", parent=win)
            return

        n = len(self.adjacency_matrix)
        for row in self.adjacency_matrix:
            row.append(0)
        self.adjacency_matrix.append([0] * (n + 1))
        self.user_indices[name] = n

        # Color propio y no repetido (si aún queda alguno libre en la paleta).
        used_colors = {p["color"] for p in self.profiles.values()}
        free_colors = [c for c in AVATAR_COLORS if c not in used_colors]
        color = free_colors[0] if free_colors else random.choice(AVATAR_COLORS)

        self.profiles[name] = {
            "color": color, "photo": None,
            "banner": random.choice(BANNER_PALETTE_LIGHT),
        }
        # Igual que los demás bots (pero no que "nosotros"), esta persona
        # nueva sigue por defecto a la celebridad.
        celeb_idx = self.user_indices[self.celebrity]
        self.adjacency_matrix[n][celeb_idx] = 1

        win.destroy()
        self.show_main()
        self.open_admin_panel()

    def admin_delete_person(self, win):
        C = self.C
        picker = tk.Toplevel(win)
        picker.title("Eliminar persona")
        picker.configure(bg=C["bg_main"])
        picker.geometry("300x400")

        tk.Label(picker, text="Selecciona a quién eliminar:", font=("Lato", 11, "bold"),
                 bg=C["bg_main"], fg=C["text_main"]).pack(pady=12)

        deletable = [n for n in self._names_ordered() if n not in (self.current_user, self.celebrity)]

        list_wrap = tk.Frame(picker, bg=C["bg_main"])
        list_wrap.pack(fill="both", expand=True, padx=15)

        if not deletable:
            tk.Label(list_wrap, text="No hay personas eliminables.", bg=C["bg_main"],
                     fg=C["text_sec"]).pack(pady=10)
        for name in deletable:
            tk.Button(list_wrap, text=name, font=("Lato", 10), bg=C["bg_hover"], fg=C["text_main"],
                       relief="flat", anchor="w", padx=10, pady=6,
                       command=lambda n=name: self.confirm_delete_person(n, picker, win)
                       ).pack(fill="x", pady=3)

    def confirm_delete_person(self, name, picker, win):
        if not messagebox.askyesno("Eliminar persona", f"¿Eliminar a {name}? Esta acción no se puede deshacer.",
                                    parent=picker):
            return

        idx = self.user_indices[name]
        del self.adjacency_matrix[idx]
        for row in self.adjacency_matrix:
            del row[idx]
        del self.user_indices[name]
        self.profiles.pop(name, None)

        remaining_sorted = sorted(self.user_indices.items(), key=lambda x: x[1])
        self.user_indices = {n: i for i, (n, _) in enumerate(remaining_sorted)}

        if name in self.initial_suggestions:
            self.initial_suggestions.remove(name)

        picker.destroy()
        win.destroy()
        self.show_main()
        self.open_admin_panel()

    # ---------------------------------------------------------------
    # VENTANA "GRADOS DE SEPARACIÓN"
    # ---------------------------------------------------------------
    def open_degrees_window(self):
        DegreesWindow(self.root, self)

    # ---------------------------------------------------------------
    # MINI JUEGO: "ADIVINA EL NÚMERO DE ERDŐS"
    # ---------------------------------------------------------------
    def open_erdos_game(self):
        ErdosGameWindow(self.root, self)

    # ---------------------------------------------------------------
    # VENTANA "ANÁLISIS AVANZADO" (SCC, puentes, articulación, centralidad)
    # ---------------------------------------------------------------
    def open_advanced_analysis(self):
        AdvancedGraphWindow(self.root, self)


# =========================================================================
#  VENTANA "GRADOS DE SEPARACIÓN" (mecánica estilo "Número de Erdős")
#  Igual que antes: BFS respetando el sentido de las flechas del digrafo.
# =========================================================================
class DegreesWindow:
    def __init__(self, parent, app: EspolConectionApp):
        self.app = app
        self.C = app.C
        self.node_positions = {}
        self.node_ids = {}
        self.label_ids = {}
        self.edge_ids = []
        self.origin = None
        self.destination = None
        self.highlighted_path = None  # ruta pintada tras la última búsqueda

        self.win = tk.Toplevel(parent)
        self.win.title("Grados de Separación")
        self.win.geometry("980x780")
        self.win.config(bg=self.C["bg_main"])

        tk.Label(self.win, text="🔗 Grados de Separación", font=("Poppins", 18, "bold"),
                 bg=self.C["bg_main"], fg=self.C["text_main"]).pack(pady=(15, 2))

        tk.Label(
            self.win,
            text="Toca un usuario de ORIGEN y luego uno de DESTINO. Se calcula el camino más\n"
                 "corto SIGUIENDO las flechas (igual que el Número de Erdős, pero dirigido).",
            font=("Lato", 11), bg=self.C["bg_main"], fg=self.C["text_sec"], justify="center"
        ).pack(pady=(0, 6))

        # --- Leyenda: esto es un DIGRAFO, las flechas tienen sentido ---
        legend = tk.Frame(self.win, bg=self.C["bg_main"])
        legend.pack(pady=(0, 10))
        tk.Label(legend, text="🔀 Esto es un DIGRAFO (grafo dirigido):", font=("Lato", 9, "bold"),
                 bg=self.C["bg_main"], fg=self.C["text_main"]).pack(side="left", padx=(0, 12))

        one_way = tk.Canvas(legend, width=46, height=16, bg=self.C["bg_main"], highlightthickness=0)
        one_way.pack(side="left")
        one_way.create_line(4, 8, 40, 8, fill=self.C["text_sec"], width=2, arrow=tk.LAST, arrowshape=(8, 10, 3))
        tk.Label(legend, text="A sigue a B, no al revés", font=("Lato", 9),
                 bg=self.C["bg_main"], fg=self.C["text_sec"]).pack(side="left", padx=(4, 16))

        both_way = tk.Canvas(legend, width=46, height=16, bg=self.C["bg_main"], highlightthickness=0)
        both_way.pack(side="left")
        both_way.create_line(4, 8, 40, 8, fill=self.C["accent"], width=2, arrow=tk.BOTH, arrowshape=(8, 10, 3))
        tk.Label(legend, text="se siguen mutuamente", font=("Lato", 9),
                 bg=self.C["bg_main"], fg=self.C["text_sec"]).pack(side="left", padx=(4, 0))

        self.info_panel = tk.Frame(self.win, bg=self.C["bg_panel"], bd=1, relief="solid",
                                    highlightbackground=self.C["border"])
        self.info_panel.pack(fill="x", padx=30, pady=5)
        self.info_label = tk.Label(self.info_panel, text="Selecciona el usuario de ORIGEN.",
                                    font=("Lato", 12, "bold"), bg=self.C["bg_panel"],
                                    fg=self.C["text_sec"], pady=12, justify="center")
        self.info_label.pack()

        self.graph_canvas = tk.Canvas(self.win, bg=self.C["bg_main"], highlightthickness=0)
        self.graph_canvas.pack(fill="both", expand=True, padx=20, pady=10)

        controls = tk.Frame(self.win, bg=self.C["bg_main"])
        controls.pack(pady=10)
        tk.Button(controls, text="↺ Reiniciar selección", font=("Poppins", 10, "bold"),
                  bg=self.C["bg_hover"], fg=self.C["text_main"], relief="flat", padx=14, pady=8,
                  command=self.reset_selection).pack(side="left", padx=6)
        tk.Button(controls, text="📏 Diámetro de la Red", font=("Poppins", 10, "bold"),
                  bg=self.C["accent"], fg=self.C["btn_text_on_accent"], relief="flat", padx=14, pady=8,
                  command=self.show_diameter).pack(side="left", padx=6)
        tk.Button(controls, text="🎲 Nuevo Reto", font=("Poppins", 10, "bold"),
                  bg=self.C["gold"], fg="#1f2937", relief="flat", padx=14, pady=8,
                  command=self.start_challenge).pack(side="left", padx=6)

        self.win.update_idletasks()
        self.graph_canvas.bind("<Configure>", lambda e: self._draw_graph())
        self._draw_graph()

    def _names(self):
        return self.app._names_ordered()

    def _matrix(self):
        return self.app.adjacency_matrix

    def _build_adjacency_list(self):
        names = self._names()
        A = self._matrix()
        adj = {name: set() for name in names}
        for i in range(len(names)):
            for j in range(len(names)):
                if i != j and A[i][j] == 1:
                    adj[names[i]].add(names[j])
        return adj

    def _draw_graph(self):
        C = self.C
        self.graph_canvas.delete("all")
        self.node_ids.clear()
        self.label_ids.clear()
        self.edge_ids.clear()

        names = self._names()
        width = self.graph_canvas.winfo_width()
        height = self.graph_canvas.winfo_height()
        if width < 50 or height < 50:
            width, height = 900, 600

        cx, cy = width / 2, height / 2
        radius = min(width, height) / 2 - 70
        n = len(names)
        node_r = 26

        for idx, name in enumerate(names):
            angle = 2 * math.pi * idx / max(n, 1) - math.pi / 2
            x = cx + radius * math.cos(angle)
            y = cy + radius * math.sin(angle)
            self.node_positions[name] = (x, y)

        adj = self._build_adjacency_list()
        drawn = set()
        for name in names:
            for neighbor in adj[name]:
                pair = (name, neighbor)
                rev_pair = (neighbor, name)
                if pair in drawn or rev_pair in drawn:
                    continue
                mutual = name in adj[neighbor]
                x1, y1 = self.node_positions[name]
                x2, y2 = self.node_positions[neighbor]

                # Recortamos la línea para que termine en el BORDE del
                # círculo (no en su centro) — si no, la cabeza de la flecha
                # queda tapada debajo del vértice destino y no se ve.
                dx, dy = x2 - x1, y2 - y1
                dist = math.hypot(dx, dy) or 1
                ux, uy = dx / dist, dy / dist
                sx1, sy1 = x1 + ux * node_r, y1 + uy * node_r
                sx2, sy2 = x2 - ux * node_r, y2 - uy * node_r

                eid = self.graph_canvas.create_line(
                    sx1, sy1, sx2, sy2, fill=C["border"], width=2,
                    arrow=(tk.BOTH if mutual else tk.LAST), arrowshape=(12, 14, 5)
                )
                drawn.add(pair)
                self.edge_ids.append((pair, eid))
                if mutual:
                    drawn.add(rev_pair)
                    self.edge_ids.append((rev_pair, eid))

        # --- Quién tiene más seguidores (para resaltarlo con una corona) ---
        A = self._matrix()
        idx_of = self.app.user_indices
        in_degrees = {n: sum(A[i][idx_of[n]] for i in range(len(names))) for n in names}
        max_in = max(in_degrees.values()) if in_degrees else 0
        top_followed = {n for n, d in in_degrees.items() if d == max_in and max_in > 0}
        challenge = getattr(self.app, "challenge_pair", None)

        for name in names:
            x, y = self.node_positions[name]
            user_color = self.app.profiles.get(name, {}).get("color", C["bg_panel"])
            fill, outline, width_ = user_color, C["border"], 2
            if name == self.origin:
                fill, outline, width_ = C["accent"], C["accent_light"], 3
            elif name == self.destination:
                fill, outline, width_ = C["gold"], C["gold"], 3
            elif challenge and name in challenge:
                outline, width_ = C["red"], 3

            # Anillo dorado extra para la entidad famosa: siempre visible,
            # incluso si además está seleccionada como origen/destino.
            if name == self.app.celebrity:
                self.graph_canvas.create_oval(
                    x - node_r - 6, y - node_r - 6, x + node_r + 6, y + node_r + 6,
                    outline=C["gold"], width=2, dash=(3, 2)
                )

            node_id = self.graph_canvas.create_oval(
                x - node_r, y - node_r, x + node_r, y + node_r, fill=fill, outline=outline, width=width_
            )
            label_id = self.graph_canvas.create_text(
                x, y, text=name[:8], fill="#ffffff", font=("Lato", 9, "bold")
            )
            self.node_ids[name] = node_id
            self.label_ids[name] = label_id

            # Corona sobre quien tiene más seguidores de toda la red.
            if name in top_followed:
                self.graph_canvas.create_text(x, y - node_r - 14, text="👑", font=("Segoe UI Emoji", 14))

            self.graph_canvas.tag_bind(node_id, "<Button-1>", lambda e, n=name: self.select_node(n))
            self.graph_canvas.tag_bind(label_id, "<Button-1>", lambda e, n=name: self.select_node(n))

        # Si había un camino resaltado de una búsqueda anterior, se vuelve a
        # pintar encima (para que sobreviva a un redibujado por resize,
        # cambio de tema, etc.) hasta que se elija un nuevo usuario.
        if self.highlighted_path:
            self._highlight_path(self.highlighted_path)

    def select_node(self, name):
        if self.origin is None:
            self.highlighted_path = None  # se apaga apenas eliges un usuario nuevo
            self.origin = name
            self.info_label.config(text=f"Origen: {name}   →   Ahora toca el usuario de DESTINO.", fg=self.C["accent"])
            self._draw_graph()
            return

        if self.destination is None and name != self.origin:
            self.destination = name
            self._calculate_and_show_path()
            return

        self.reset_selection()
        self.highlighted_path = None
        self.origin = name
        self.info_label.config(text=f"Origen: {name}   →   Ahora toca el usuario de DESTINO.", fg=self.C["accent"])
        self._draw_graph()

    # --- BFS POR CAPAS (para animar la exploración nivel por nivel) ---
    def _bfs_layers(self, start):
        adj = self._build_adjacency_list()
        visited = {start}
        parent = {start: None}
        layers = [[start]]
        current = [start]
        while current:
            next_layer = []
            for node in current:
                for neighbor in adj[node]:
                    if neighbor not in visited:
                        visited.add(neighbor)
                        parent[neighbor] = node
                        next_layer.append(neighbor)
            if next_layer:
                layers.append(next_layer)
            current = next_layer
        return layers, parent

    def _calculate_and_show_path(self):
        self._draw_graph()
        self.info_label.config(text=f"🔎 Explorando desde {self.origin} (BFS nivel por nivel)...", fg=self.C["blue"])
        layers, parent = self._bfs_layers(self.origin)
        # Repartimos una duración total fija (~3.5s de exploración + una pausa
        # final de 0.6s antes de mostrar el resultado = 3.5-4.1s en total),
        # sin importar cuántos "niveles" tenga el BFS.
        total_exploration_ms = 3500
        steps = max(len(layers) - 1, 1)
        self._layer_delay = max(600, total_exploration_ms // steps)
        self._animate_layer(layers, 1)

    def _animate_layer(self, layers, idx):
        if not self.win.winfo_exists():
            return
        if idx >= len(layers):
            self._finish_bfs_animation()
            return

        layer_nodes = layers[idx]
        found_destination = self.destination in layer_nodes
        for node in layer_nodes:
            if node not in (self.origin, self.destination):
                self.graph_canvas.itemconfig(self.node_ids[node], fill=self.C["bg_hover"],
                                              outline=self.C["blue"], width=3)

        adj = self._build_adjacency_list()
        for node in layer_nodes:
            for prev_layer_node in (layers[idx - 1] if idx > 0 else []):
                if node in adj[prev_layer_node]:
                    key = (prev_layer_node, node)
                    for k, eid in self.edge_ids:
                        if k == key:
                            self.graph_canvas.itemconfig(eid, fill=self.C["blue"], width=3)

        self.info_label.config(text=f"🔎 BFS explorando nivel {idx}...", fg=self.C["blue"])

        if found_destination or idx + 1 >= len(layers):
            self.win.after(600, self._finish_bfs_animation)
        else:
            self.win.after(self._layer_delay, lambda: self._animate_layer(layers, idx + 1))

    def _finish_bfs_animation(self):
        if not self.win.winfo_exists():
            return
        path = bfs_shortest_path(self.app.adjacency_matrix, self.app.user_indices, self.origin, self.destination)
        self._show_final_result(path)

    def _show_final_result(self, path):
        if path is None:
            self.info_label.config(
                text=f"❌ No hay camino de {self.origin} hacia {self.destination} siguiendo las flechas "
                     f"(en un digrafo, el camino no siempre existe en ambos sentidos).",
                fg=self.C["red"]
            )
            return

        steps = len(path) - 1
        ruta_txt = " → ".join(path)

        if steps == 0:
            texto = f"{self.origin} y {self.destination} son la misma persona."
        elif steps == 1:
            texto = f"✅ Grado de separación: {steps} paso.\n{self.origin} sigue directamente a {self.destination}.\nRuta: {ruta_txt}"
        else:
            texto = f"✅ Grado de separación: {steps} pasos.\nRuta más corta: {ruta_txt}"

        self.info_label.config(text=texto, fg=self.C["green"] if steps <= 1 else self.C["blue"])
        self.highlighted_path = path
        self._highlight_path(path)

        challenge = self.app.challenge_pair
        if challenge and {self.origin, self.destination} == set(challenge):
            self.app.challenge_pair = None
            self._play_victory_animation(path, steps)

    # --- RETO: dos usuarios sin ningún camino en ningún sentido ---
    def start_challenge(self):
        names = self._names()
        candidates = []
        for i, a in enumerate(names):
            for b in names[i + 1:]:
                path_ab = bfs_shortest_path(self.app.adjacency_matrix, self.app.user_indices, a, b)
                path_ba = bfs_shortest_path(self.app.adjacency_matrix, self.app.user_indices, b, a)
                if path_ab is None and path_ba is None:
                    candidates.append((a, b))

        if not candidates:
            self.app.challenge_pair = None
            self.reset_selection()
            self.info_label.config(text="🎉 ¡Ya no hay pares sin conectar! Toda la red está unida.",
                                    fg=self.C["green"])
            return

        pair = random.choice(candidates)
        self.app.challenge_pair = pair
        self.reset_selection()
        self.info_label.config(
            text=f"🎯 RETO: conecta a {pair[0]} y {pair[1]} agregando la MENOR cantidad de flechas\n"
                 f"posible desde «Administrar App → Mostrar Matriz». Cuando termines, selecciónalos aquí.",
            fg=self.C["gold"]
        )

    # --- ANIMACIÓN DE VICTORIA AL COMPLETAR EL RETO ---
    def _play_victory_animation(self, path, steps, frame=0):
        if not self.win.winfo_exists():
            return
        colors = [self.C["gold"], self.C["accent_light"], self.C["green"], self.C["blue"]]

        if frame == 0:
            w = self.graph_canvas.winfo_width() or 900
            h = self.graph_canvas.winfo_height() or 600
            self._victory_text_id = self.graph_canvas.create_text(
                w / 2, h / 2, text=f"🎉 ¡RETO COMPLETADO EN {steps} PASO(S)! 🎉",
                font=("Poppins", 20, "bold"), fill=self.C["gold"]
            )

        if frame < 8:
            color = colors[frame % len(colors)]
            for i in range(len(path) - 1):
                key = (path[i], path[i + 1])
                for k, eid in self.edge_ids:
                    if k == key:
                        self.graph_canvas.itemconfig(eid, fill=color, width=5)
            for name in path:
                self.graph_canvas.itemconfig(self.node_ids[name], outline=color, width=4)
            self.win.after(220, lambda: self._play_victory_animation(path, steps, frame + 1))
        else:
            self._highlight_path(path)
            self.win.after(1800, self._clear_victory_text)

    def _clear_victory_text(self):
        if self.win.winfo_exists() and hasattr(self, "_victory_text_id"):
            self.graph_canvas.delete(self._victory_text_id)

    def _highlight_path(self, path):
        for i in range(len(path) - 1):
            key = (path[i], path[i + 1])
            for k, eid in self.edge_ids:
                if k == key:
                    self.graph_canvas.itemconfig(eid, fill=self.C["accent_light"], width=4)
        for name in path:
            if name not in (self.origin, self.destination):
                self.graph_canvas.itemconfig(self.node_ids[name], outline=self.C["green"], width=3)

    # --- DIÁMETRO DE LA RED: la mayor de todas las distancias más cortas ---
    # (el "peor caso" de separación entre dos usuarios que sí están conectados)
    def compute_diameter(self):
        names = self._names()
        best_dist, best_start, best_end = -1, None, None

        for start in names:
            for end in names:
                if end == start:
                    continue
                path = bfs_shortest_path(self.app.adjacency_matrix, self.app.user_indices, start, end)
                if path is not None:
                    dist = len(path) - 1
                    if dist > best_dist:
                        best_dist, best_start, best_end = dist, start, end

        return best_dist, best_start, best_end

    # "Más aislado" = quien tiene MENOS conexiones totales (a quién sigue +
    # quién lo sigue). Antes se calculaba por "alcance" (a cuántos llega
    # siguiendo flechas), pero en una red muy conectada casi todos se
    # alcanzan entre todos y esa métrica deja de servir para distinguir
    # a nadie — por eso se cambió a grado total, que es más intuitivo.
    def _total_degree(self, name):
        A = self.app.adjacency_matrix
        idx = self.app.user_indices[name]
        out_deg = sum(A[idx])
        in_deg = sum(A[i][idx] for i in range(len(A)))
        return out_deg + in_deg

    def show_diameter(self):
        self.reset_selection()
        best_dist, best_start, best_end = self.compute_diameter()

        names = self._names()
        degrees = {n: self._total_degree(n) for n in names}
        min_deg = min(degrees.values())
        most_isolated = sorted(n for n, d in degrees.items() if d == min_deg)

        if best_start is None:
            texto = "Todavía no hay ningún camino dirigido entre usuarios.\n"
        else:
            self.origin, self.destination = best_start, best_end
            self._draw_graph()
            path = bfs_shortest_path(self.app.adjacency_matrix, self.app.user_indices, best_start, best_end)
            self._highlight_path(path)
            texto = f"📏 Diámetro de la red: {best_dist} pasos\nPar más alejado: {best_start} → {best_end}\n"

        texto += (
            f"🏝️ Más aislado(a): {', '.join(most_isolated)} "
            f"({min_deg} conexión(es) en total, sumando a quién sigue y quién lo sigue)"
        )
        self.info_label.config(text=texto, fg=self.C["blue"])

    def reset_selection(self):
        self.origin = None
        self.destination = None
        self.highlighted_path = None
        self.info_label.config(text="Selecciona el usuario de ORIGEN.", fg=self.C["text_sec"])
        self._draw_graph()


# =========================================================================
#  MINI JUEGO: "ADIVINA EL NÚMERO DE ERDŐS"
# =========================================================================
#  Se elige al azar un par de usuarios que SÍ tienen un camino dirigido
#  entre ellos. Se marcan en la red (contorno rojo) para que el jugador
#  sepa quiénes son, pero la ruta en sí NO se resalta todavía: hay que
#  adivinar cuántos pasos separan a uno del otro antes de que el programa
#  revele el camino real (en verde) y diga si acertaste.
# =========================================================================
class ErdosGameWindow:
    def __init__(self, parent, app):
        self.app = app
        self.C = app.C
        self.node_positions = {}
        self.node_ids = {}
        self.edge_ids = []

        self.score = 0
        self.rounds = 0
        self.game_pair = None
        self.correct_answer = None
        self.answered = False

        self.win = tk.Toplevel(parent)
        self.win.title("Adivina el Número de Erdős")
        self.win.geometry("980x780")
        self.win.config(bg=self.C["bg_main"])

        tk.Label(self.win, text="🎯 Adivina el Número de Erdős", font=("Poppins", 18, "bold"),
                 bg=self.C["bg_main"], fg=self.C["text_main"]).pack(pady=(15, 2))
        tk.Label(
            self.win,
            text="Se elige al azar un par de usuarios CONECTADOS, marcados abajo con contorno rojo.\n"
                 "Adivina cuántos pasos (grado de separación) hay ENTRE ELLOS, siguiendo el sentido de\n"
                 "las flechas, antes de que se revele la ruta real.",
            font=("Lato", 10), bg=self.C["bg_main"], fg=self.C["text_sec"], justify="center"
        ).pack(pady=(0, 8))

        self.score_label = tk.Label(self.win, text="Puntaje: 0 aciertos de 0 rondas",
                                     font=("Poppins", 11, "bold"), bg=self.C["bg_main"], fg=self.C["gold"])
        self.score_label.pack(pady=(0, 6))

        self.question_panel = tk.Frame(self.win, bg=self.C["bg_panel"], bd=1, relief="solid",
                                        highlightbackground=self.C["border"])
        self.question_panel.pack(fill="x", padx=30, pady=5)
        self.question_label = tk.Label(self.question_panel, text="Presiona «Nueva Pregunta» para empezar.",
                                        font=("Lato", 13, "bold"), bg=self.C["bg_panel"],
                                        fg=self.C["text_main"], pady=14, justify="center", wraplength=780)
        self.question_label.pack()

        self.guess_frame = tk.Frame(self.win, bg=self.C["bg_main"])
        self.guess_frame.pack(pady=8)

        self.graph_canvas = tk.Canvas(self.win, bg=self.C["bg_main"], highlightthickness=0)
        self.graph_canvas.pack(fill="both", expand=True, padx=20, pady=10)

        bottom = tk.Frame(self.win, bg=self.C["bg_main"])
        bottom.pack(pady=10)
        tk.Button(bottom, text="🎲 Nueva Pregunta", font=("Poppins", 10, "bold"),
                  bg=self.C["accent"], fg=self.C["btn_text_on_accent"], relief="flat", padx=16, pady=9,
                  command=self.new_question).pack(side="left", padx=6)

        self.win.update_idletasks()
        self.graph_canvas.bind("<Configure>", lambda e: self._draw_network())
        self.new_question()

    def _names(self):
        return self.app._names_ordered()

    def _build_adjacency_list(self):
        names = self._names()
        A = self.app.adjacency_matrix
        adj = {name: set() for name in names}
        for i in range(len(names)):
            for j in range(len(names)):
                if i != j and A[i][j] == 1:
                    adj[names[i]].add(names[j])
        return adj

    def new_question(self):
        names = self._names()
        candidates = []
        for a in names:
            for b in names:
                if a == b:
                    continue
                path = bfs_shortest_path(self.app.adjacency_matrix, self.app.user_indices, a, b)
                if path is not None:
                    candidates.append((a, b, len(path) - 1))

        if not candidates:
            self.question_label.config(
                text="Todavía no hay ningún camino dirigido en la red para jugar.\n"
                     "Sigue a alguien primero desde la pestaña 👥 Amigos.",
                fg=self.C["red"]
            )
            self.game_pair = None
            for w in self.guess_frame.winfo_children():
                w.destroy()
            self._draw_network()
            return

        a, b, dist = random.choice(candidates)
        self.game_pair = (a, b)
        self.correct_answer = dist
        self.answered = False
        self.rounds += 1

        self.question_label.config(
            text=f"¿Cuál es el grado de separación de «{a}» hacia «{b}»?\n"
                 f"(en el sentido de las flechas — están marcados en rojo en la red)",
            fg=self.C["text_main"]
        )
        self._build_guess_buttons()
        self._draw_network()

    def _build_guess_buttons(self):
        for w in self.guess_frame.winfo_children():
            w.destroy()
        for n in range(1, 7):
            label = str(n) if n < 6 else "6+"
            tk.Button(
                self.guess_frame, text=label, font=("Poppins", 11, "bold"),
                bg=self.C["bg_hover"], fg=self.C["text_main"], relief="flat", width=4, pady=8,
                highlightbackground=self.C["border"], highlightthickness=1,
                command=lambda v=n: self.submit_guess(v)
            ).pack(side="left", padx=4)

    def submit_guess(self, guess):
        if self.answered or self.correct_answer is None:
            return
        self.answered = True

        correct = (guess == self.correct_answer) or (guess >= 6 and self.correct_answer >= 6)
        if correct:
            self.score += 1
            texto = f"🎉 ¡Correcto! El grado de separación real era {self.correct_answer}."
            color = self.C["green"]
        else:
            texto = f"❌ No exactamente. Tu respuesta: {guess}. La correcta era {self.correct_answer}."
            color = self.C["red"]

        self.question_label.config(text=texto, fg=color)
        self.score_label.config(text=f"Puntaje: {self.score} aciertos de {self.rounds} rondas")
        self._draw_network()

    def _draw_network(self):
        C = self.C
        self.graph_canvas.delete("all")
        self.node_ids.clear()
        self.edge_ids.clear()

        names = self._names()
        width = self.graph_canvas.winfo_width()
        height = self.graph_canvas.winfo_height()
        if width < 50 or height < 50:
            width, height = 900, 500

        cx, cy = width / 2, height / 2
        radius = min(width, height) / 2 - 60
        n = len(names)
        node_r = 24

        for idx, name in enumerate(names):
            angle = 2 * math.pi * idx / max(n, 1) - math.pi / 2
            x = cx + radius * math.cos(angle)
            y = cy + radius * math.sin(angle)
            self.node_positions[name] = (x, y)

        adj = self._build_adjacency_list()
        drawn = set()
        for name in names:
            for neighbor in adj[name]:
                pair = (name, neighbor)
                rev_pair = (neighbor, name)
                if pair in drawn or rev_pair in drawn:
                    continue
                mutual = name in adj[neighbor]
                x1, y1 = self.node_positions[name]
                x2, y2 = self.node_positions[neighbor]

                # Mismo recorte de línea que en "Grados de Separación": que
                # la flecha termine en el borde del círculo, no en su centro.
                dx, dy = x2 - x1, y2 - y1
                dist = math.hypot(dx, dy) or 1
                ux, uy = dx / dist, dy / dist
                sx1, sy1 = x1 + ux * node_r, y1 + uy * node_r
                sx2, sy2 = x2 - ux * node_r, y2 - uy * node_r

                eid = self.graph_canvas.create_line(
                    sx1, sy1, sx2, sy2, fill=C["border"], width=2,
                    arrow=(tk.BOTH if mutual else tk.LAST), arrowshape=(10, 12, 4)
                )
                drawn.add(pair)
                self.edge_ids.append((pair, eid))
                if mutual:
                    drawn.add(rev_pair)
                    self.edge_ids.append((rev_pair, eid))

        a, b = self.game_pair if self.game_pair else (None, None)
        path = None
        if self.answered and self.game_pair:
            path = bfs_shortest_path(self.app.adjacency_matrix, self.app.user_indices, a, b)
            if path:
                for i in range(len(path) - 1):
                    key = (path[i], path[i + 1])
                    for k, eid in self.edge_ids:
                        if k == key:
                            self.graph_canvas.itemconfig(eid, fill=C["accent_light"], width=4)

        for name in names:
            x, y = self.node_positions[name]
            user_color = self.app.profiles.get(name, {}).get("color", C["bg_panel"])
            fill, outline, width_ = user_color, C["border"], 2
            if name in (a, b):
                outline, width_ = C["red"], 3
            if self.answered and path and name in path and name not in (a, b):
                outline, width_ = C["green"], 3

            self.graph_canvas.create_oval(
                x - node_r, y - node_r, x + node_r, y + node_r, fill=fill, outline=outline, width=width_
            )
            self.graph_canvas.create_text(x, y, text=name[:8], fill="#ffffff", font=("Lato", 9, "bold"))


# =========================================================================
#  VENTANA "ANÁLISIS AVANZADO DE GRAFOS"
# =========================================================================
#  Tres algoritmos clásicos de teoría de grafos, aplicados a tu red:
#
#  1) COMPONENTES FUERTEMENTE CONEXAS (SCC) — algoritmo de Kosaraju.
#     Un grupo de usuarios está en la misma SCC si CUALQUIERA puede llegar
#     a CUALQUIER otro del grupo siguiendo el sentido de las flechas (no
#     hace falta que se sigan directo, basta con que exista una cadena en
#     ambos sentidos). Es el concepto que de verdad distingue a un digrafo
#     de un grafo simple.
#
#  2) PUENTES Y PUNTOS DE ARTICULACIÓN — algoritmo de Tarjan (DFS con
#     "low-link"). OJO: estos son conceptos clásicos de grafos NO
#     dirigidos, así que aquí se calculan sobre el grafo subyacente sin
#     dirección (una conexión en cualquier sentido = una arista). Un
#     "puente" es una conexión cuya eliminación parte la red en dos
#     pedazos separados; un "punto de articulación" es un USUARIO cuya
#     eliminación logra lo mismo.
#
#  3) CENTRALIDAD DE INTERMEDIACIÓN (Betweenness Centrality) — algoritmo
#     de Brandes. Mide cuántas veces un usuario aparece en el camino más
#     corto ENTRE OTROS DOS usuarios cualquiera. Un valor alto significa
#     que esa persona es un "puente social": mucha gente depende de ella
#     para llegar a otra parte de la red, aunque no sea la más seguida.
# =========================================================================
class AdvancedGraphWindow:
    PALETTE_SCC = ["#f97316", "#22c55e", "#3b82f6", "#a855f7", "#ec4899",
                   "#14b8a6", "#eab308", "#ef4444", "#6366f1", "#84cc16"]

    def __init__(self, parent, app):
        self.app = app
        self.C = app.C
        self.node_positions = {}
        self.node_ids = {}
        self.edge_ids = []

        self.win = tk.Toplevel(parent)
        self.win.title("Análisis Avanzado de Grafos")
        self.win.geometry("1100x820")
        self.win.config(bg=self.C["bg_main"])

        tk.Label(self.win, text="🧮 Análisis Avanzado de Grafos", font=("Poppins", 18, "bold"),
                 bg=self.C["bg_main"], fg=self.C["text_main"]).pack(pady=(15, 2))
        tk.Label(
            self.win,
            text="Componentes fuertemente conexas (colores) · Puentes y puntos de articulación (naranja)\n"
                 "· Centralidad de intermediación (tamaño del anillo)",
            font=("Lato", 10), bg=self.C["bg_main"], fg=self.C["text_sec"], justify="center"
        ).pack(pady=(0, 8))

        body = tk.Frame(self.win, bg=self.C["bg_main"])
        body.pack(fill="both", expand=True, padx=20, pady=6)

        left = tk.Frame(body, bg=self.C["bg_main"])
        left.pack(side="left", fill="both", expand=True)

        self.graph_canvas = tk.Canvas(left, bg=self.C["bg_main"], highlightthickness=0)
        self.graph_canvas.pack(fill="both", expand=True)

        controls = tk.Frame(left, bg=self.C["bg_main"])
        controls.pack(pady=10)
        tk.Button(controls, text="🔄 Recalcular", font=("Poppins", 10, "bold"),
                  bg=self.C["accent"], fg=self.C["btn_text_on_accent"], relief="flat", padx=16, pady=8,
                  command=self.recalculate).pack(side="left", padx=6)

        right = tk.Frame(body, bg=self.C["bg_panel"], width=340,
                          highlightbackground=self.C["border"], highlightthickness=1)
        right.pack(side="right", fill="y", padx=(14, 0))
        right.pack_propagate(False)

        scroll_canvas = tk.Canvas(right, bg=self.C["bg_panel"], highlightthickness=0)
        scrollbar = tk.Scrollbar(right, orient="vertical", command=scroll_canvas.yview)
        self.info_body = tk.Frame(scroll_canvas, bg=self.C["bg_panel"])
        body_win = scroll_canvas.create_window((0, 0), window=self.info_body, anchor="nw")
        self.info_body.bind("<Configure>", lambda e: scroll_canvas.configure(scrollregion=scroll_canvas.bbox("all")))
        scroll_canvas.bind("<Configure>", lambda e: scroll_canvas.itemconfig(body_win, width=e.width))
        scroll_canvas.configure(yscrollcommand=scrollbar.set)
        scroll_canvas.pack(side="left", fill="both", expand=True)
        scrollbar.pack(side="right", fill="y")

        self.win.update_idletasks()
        self.graph_canvas.bind("<Configure>", lambda e: self._draw_graph())
        self.recalculate()

    def _names(self):
        return self.app._names_ordered()

    def _build_adjacency_list(self):
        names = self._names()
        A = self.app.adjacency_matrix
        adj = {name: set() for name in names}
        for i in range(len(names)):
            for j in range(len(names)):
                if i != j and A[i][j] == 1:
                    adj[names[i]].add(names[j])
        return adj

    def _build_undirected_adjacency(self):
        names = self._names()
        A = self.app.adjacency_matrix
        uadj = {name: set() for name in names}
        n = len(names)
        for i in range(n):
            for j in range(n):
                if i != j and (A[i][j] == 1 or A[j][i] == 1):
                    uadj[names[i]].add(names[j])
                    uadj[names[j]].add(names[i])
        return uadj

    # --- 1) COMPONENTES FUERTEMENTE CONEXAS (Kosaraju) ---
    def compute_scc(self):
        names = self._names()
        adj = self._build_adjacency_list()
        visited = set()
        order = []

        def dfs1(u):
            visited.add(u)
            for v in adj[u]:
                if v not in visited:
                    dfs1(v)
            order.append(u)

        for name in names:
            if name not in visited:
                dfs1(name)

        radj = {name: set() for name in names}
        for u in names:
            for v in adj[u]:
                radj[v].add(u)

        visited2 = set()
        components = []

        def dfs2(u, comp):
            visited2.add(u)
            comp.append(u)
            for v in radj[u]:
                if v not in visited2:
                    dfs2(v, comp)

        for name in reversed(order):
            if name not in visited2:
                comp = []
                dfs2(name, comp)
                components.append(sorted(comp))

        return components

    # --- 2) PUENTES Y PUNTOS DE ARTICULACIÓN (Tarjan, sobre grafo no dirigido) ---
    def compute_bridges_and_articulation(self):
        names = self._names()
        uadj = self._build_undirected_adjacency()
        disc, low = {}, {}
        visited = set()
        parent = {}
        bridges = []
        articulation = set()
        timer = [0]

        def dfs(u, is_root):
            visited.add(u)
            disc[u] = low[u] = timer[0]
            timer[0] += 1
            children = 0
            for v in uadj[u]:
                if v == parent.get(u):
                    continue
                if v in visited:
                    low[u] = min(low[u], disc[v])
                else:
                    parent[v] = u
                    children += 1
                    dfs(v, False)
                    low[u] = min(low[u], low[v])
                    if low[v] > disc[u]:
                        bridges.append(tuple(sorted((u, v))))
                    if not is_root and low[v] >= disc[u]:
                        articulation.add(u)
            if is_root and children > 1:
                articulation.add(u)

        for name in names:
            if name not in visited:
                dfs(name, True)

        return bridges, articulation

    # --- 3) CENTRALIDAD DE INTERMEDIACIÓN (Brandes, dirigido y sin pesos) ---
    def compute_betweenness(self):
        names = self._names()
        adj = self._build_adjacency_list()
        betweenness = {name: 0.0 for name in names}

        for s in names:
            pred = {name: [] for name in names}
            sigma = {name: 0 for name in names}
            sigma[s] = 1
            dist = {name: -1 for name in names}
            dist[s] = 0
            stack = []
            queue = deque([s])

            while queue:
                v = queue.popleft()
                stack.append(v)
                for w in adj[v]:
                    if dist[w] < 0:
                        dist[w] = dist[v] + 1
                        queue.append(w)
                    if dist[w] == dist[v] + 1:
                        sigma[w] += sigma[v]
                        pred[w].append(v)

            delta = {name: 0.0 for name in names}
            while stack:
                w = stack.pop()
                for v in pred[w]:
                    if sigma[w] > 0:
                        delta[v] += (sigma[v] / sigma[w]) * (1 + delta[w])
                if w != s:
                    betweenness[w] += delta[w]

        return betweenness

    # --- RECALCULA TODO Y REDIBUJA ---
    def recalculate(self):
        self.scc_components = self.compute_scc()
        self.bridges, self.articulation = self.compute_bridges_and_articulation()
        self.betweenness = self.compute_betweenness()

        self.scc_of = {}
        for i, comp in enumerate(self.scc_components):
            for name in comp:
                self.scc_of[name] = i

        self._draw_graph()
        self._render_info_panel()

    def _render_info_panel(self):
        C = self.C
        for w in self.info_body.winfo_children():
            w.destroy()

        def section_title(text):
            tk.Label(self.info_body, text=text, font=("Poppins", 11, "bold"),
                      bg=C["bg_panel"], fg=C["text_main"], wraplength=310, justify="left"
                      ).pack(anchor="w", padx=14, pady=(14, 4))

        def section_text(text, color=None):
            tk.Label(self.info_body, text=text, font=("Lato", 9),
                      bg=C["bg_panel"], fg=(color or C["text_sec"]), wraplength=310, justify="left"
                      ).pack(anchor="w", padx=14, pady=2)

        # --- NOTA ACLARATORIA: puentes/articulación NO son lo mismo que
        # centralidad. Una red puede no tener ningún punto "frágil" (0
        # puentes, 0 articulación) y aun así tener a alguien con mucha
        # centralidad, porque miden cosas distintas: fragilidad estructural
        # vs. qué tanto tráfico de caminos más cortos pasa por esa persona.
        note = tk.Label(
            self.info_body,
            text="💡 Puentes/articulación miden si la red se ROMPE al quitar algo "
                 "(fragilidad). Centralidad mide cuánto tráfico de caminos MÁS CORTOS "
                 "pasa por una persona. Una red puede no tener ningún punto frágil y "
                 "aun así tener a alguien con centralidad alta: esa persona sigue siendo "
                 "la ruta más directa entre muchos pares, aunque existan otras rutas más "
                 "largas si se le quita.",
            font=("Lato", 8, "italic"), bg=C["bg_panel"], fg=C["text_sec"],
            wraplength=310, justify="left"
        )
        note.pack(anchor="w", padx=14, pady=(14, 6))
        tk.Frame(self.info_body, bg=C["border"], height=1).pack(fill="x", padx=14, pady=(0, 4))

        # --- SCC ---
        section_title("🧩 Componentes Fuertemente Conexas (SCC)")
        multi = [c for c in self.scc_components if len(c) > 1]
        if not multi:
            section_text("Ningún grupo de 2+ usuarios se sigue mutuamente en cadena todavía "
                          "(cada usuario es su propia componente).")
        else:
            for i, comp in enumerate(multi):
                color = self.PALETTE_SCC[self.scc_components.index(comp) % len(self.PALETTE_SCC)]
                section_text(f"● Grupo {i + 1}: {', '.join(comp)}", color=color)
        singles = [c[0] for c in self.scc_components if len(c) == 1]
        if singles:
            section_text(f"Componentes de un solo usuario (gris): {', '.join(singles)}")

        # --- PUENTES ---
        section_title("🌉 Puentes")
        section_text("(sobre el grafo sin dirección: una conexión en cualquier sentido cuenta)")
        if self.bridges:
            for a, b in self.bridges:
                section_text(f"⚠️ {a} — {b}", color=C["gold"])
        else:
            section_text("No hay puentes: la red no depende de ninguna conexión única para "
                          "mantenerse unida.")

        # --- PUNTOS DE ARTICULACIÓN ---
        section_title("📍 Puntos de Articulación")
        if self.articulation:
            section_text(", ".join(sorted(self.articulation)), color=C["gold"])
            section_text("(si se eliminan, la red se parte en pedazos separados)")
        else:
            section_text("Ningún usuario individual, al ser eliminado, partiría la red.")

        # --- CENTRALIDAD ---
        section_title("⭐ Top 5 en Centralidad de Intermediación")
        ranked = sorted(self.betweenness.items(), key=lambda x: x[1], reverse=True)[:5]
        if ranked and ranked[0][1] > 0:
            for name, score in ranked:
                if score <= 0:
                    continue
                section_text(f"{name}: {score:.2f}")
        else:
            section_text("Todavía no hay suficientes caminos en la red para calcularla.")

    def _draw_graph(self):
        C = self.C
        self.graph_canvas.delete("all")
        self.node_ids.clear()
        self.edge_ids.clear()

        names = self._names()
        width = self.graph_canvas.winfo_width()
        height = self.graph_canvas.winfo_height()
        if width < 50 or height < 50:
            width, height = 720, 560

        cx, cy = width / 2, height / 2
        radius = min(width, height) / 2 - 70
        n = len(names)
        node_r = 24

        for idx, name in enumerate(names):
            angle = 2 * math.pi * idx / max(n, 1) - math.pi / 2
            x = cx + radius * math.cos(angle)
            y = cy + radius * math.sin(angle)
            self.node_positions[name] = (x, y)

        bridge_set = {frozenset(b) for b in self.bridges}

        adj = self._build_adjacency_list()
        drawn = set()
        for name in names:
            for neighbor in adj[name]:
                pair = (name, neighbor)
                rev_pair = (neighbor, name)
                if pair in drawn or rev_pair in drawn:
                    continue
                mutual = name in adj[neighbor]
                x1, y1 = self.node_positions[name]
                x2, y2 = self.node_positions[neighbor]

                dx, dy = x2 - x1, y2 - y1
                dist = math.hypot(dx, dy) or 1
                ux, uy = dx / dist, dy / dist
                sx1, sy1 = x1 + ux * node_r, y1 + uy * node_r
                sx2, sy2 = x2 - ux * node_r, y2 - uy * node_r

                is_bridge = frozenset((name, neighbor)) in bridge_set
                line_color = C["gold"] if is_bridge else C["border"]
                line_width = 4 if is_bridge else 2
                dash = (5, 3) if is_bridge else None

                kwargs = dict(fill=line_color, width=line_width,
                              arrow=(tk.BOTH if mutual else tk.LAST), arrowshape=(10, 12, 4))
                if dash:
                    kwargs["dash"] = dash

                eid = self.graph_canvas.create_line(sx1, sy1, sx2, sy2, **kwargs)
                drawn.add(pair)
                self.edge_ids.append((pair, eid))
                if mutual:
                    drawn.add(rev_pair)
                    self.edge_ids.append((rev_pair, eid))

        max_bet = max(self.betweenness.values()) if self.betweenness else 0

        for name in names:
            x, y = self.node_positions[name]
            comp_idx = self.scc_of.get(name, 0)
            comp = self.scc_components[comp_idx] if comp_idx < len(self.scc_components) else [name]
            if len(comp) > 1:
                fill = self.PALETTE_SCC[comp_idx % len(self.PALETTE_SCC)]
            else:
                fill = C["bg_hover"]

            outline, width_ = C["border"], 2
            if name in self.articulation:
                outline, width_ = C["red"], 3

            # Anillo extra proporcional a la centralidad de intermediación
            bet = self.betweenness.get(name, 0)
            if max_bet > 0 and bet > 0:
                ring_r = node_r + 4 + int(10 * (bet / max_bet))
                self.graph_canvas.create_oval(
                    x - ring_r, y - ring_r, x + ring_r, y + ring_r,
                    outline=C["accent_light"], width=2
                )

            self.graph_canvas.create_oval(
                x - node_r, y - node_r, x + node_r, y + node_r, fill=fill, outline=outline, width=width_
            )
            self.graph_canvas.create_text(x, y, text=name[:8], fill="#ffffff", font=("Lato", 9, "bold"))


if __name__ == "__main__":
    root = tk.Tk()
    app = EspolConectionApp(root)
    root.mainloop()
