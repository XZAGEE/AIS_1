"""Лабораторна робота №1. Сліпий пошук на графах: BFS.
Python 3, стандартна бібліотека tkinter. Граф заданий явно.
"""
from collections import deque
from dataclasses import dataclass
from math import hypot
from time import perf_counter
import tkinter as tk
from tkinter import ttk, messagebox, simpledialog


# Координати у фіксованій системі 1000 × 700.
INITIAL_POSITIONS = {
    1: (55, 350),
    2: (205, 80), 3: (205, 215), 4: (205, 350),
    5: (205, 485), 6: (205, 620),
    7: (370, 45), 8: (370, 115), 9: (370, 180),
    10: (370, 250), 11: (370, 315), 12: (370, 385),
    13: (370, 450), 14: (370, 520), 15: (370, 585), 16: (370, 655),
    17: (550, 45), 18: (550, 115), 19: (550, 180),
    20: (550, 250), 21: (550, 315), 22: (550, 385),
    23: (550, 450), 24: (550, 520), 25: (550, 585), 26: (550, 655),
    27: (750, 80), 28: (750, 215), 29: (750, 385), 30: (750, 600),
    31: (940, 350),
}

# Явне дерево: 31 вершина, 30 ребер, п'ять гілок від вершини 1.
TREE_EDGES = (
    (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
    (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12),
    (5, 13), (5, 14), (6, 15), (6, 16),
    (7, 17), (8, 18), (9, 19), (10, 20), (11, 21), (12, 22),
    (13, 23), (14, 24), (15, 25), (16, 26),
    (17, 27), (19, 28), (21, 29), (25, 30), (28, 31),
)

# Додаткові 10 ребер утворюють звичайний граф із циклами.
INITIAL_EDGES = TREE_EDGES + (
    (18, 27), (20, 28), (22, 29), (23, 29), (24, 30),
    (26, 30), (27, 31), (29, 31), (30, 31), (8, 19),
)

ASCENDING = 'За зростанням'
DESCENDING = 'За спаданням'
UNDIRECTED = 'Ребро (неорієнтоване)'
DIRECTED = 'Дуга (від першої до другої)'


class Graph:
    def __init__(self, tree=False):
        self.positions = dict(INITIAL_POSITIONS)
        self.edges = set(TREE_EDGES if tree else INITIAL_EDGES)
        self.arcs = set()

    def adjacency(self):
        adjacency = {v: set() for v in self.positions}
        for u, v in self.edges:
            adjacency[u].add(v)
            adjacency[v].add(u)
        for u, v in self.arcs:
            adjacency[u].add(v)
        return adjacency

    def kind(self):
        if self.arcs:
            return 'Змішаний граф' if self.edges else 'Орієнтований граф'
        if len(self.edges) == len(self.positions) - 1:
            adjacency = self.adjacency()
            first = next(iter(self.positions))
            seen = {first}
            queue = deque([first])
            while queue:
                for v in adjacency[queue.popleft()]:
                    if v not in seen:
                        seen.add(v)
                        queue.append(v)
            if len(seen) == len(self.positions):
                return 'Дерево'
        return 'Звичайний граф'

    def add_vertex(self, v, x, y):
        if v in self.positions:
            raise ValueError('Вершина з таким номером уже існує.')
        self.positions[v] = (x, y)

    def remove_vertex(self, v):
        if len(self.positions) == 1:
            raise ValueError('У графі повинна залишитися хоча б одна вершина.')
        del self.positions[v]
        self.edges = {e for e in self.edges if v not in e}
        self.arcs = {e for e in self.arcs if v not in e}

    def add_connection(self, u, v, directed):
        if u == v:
            raise ValueError('Петлі не використовуються у цьому графі.')
        edge = tuple(sorted((u, v)))
        if directed:
            if edge in self.edges:
                raise ValueError('Між вершинами є ребро. Спочатку видаліть або замініть його.')
            if (u, v) in self.arcs:
                raise ValueError('Така дуга вже існує.')
            self.arcs.add((u, v))
        else:
            if edge in self.edges:
                raise ValueError('Таке ребро вже існує.')
            if (u, v) in self.arcs or (v, u) in self.arcs:
                raise ValueError('Між вершинами є дуга. Спочатку видаліть її.')
            self.edges.add(edge)

    def remove_connection(self, u, v, directed):
        connection = (u, v) if directed else tuple(sorted((u, v)))
        collection = self.arcs if directed else self.edges
        if connection not in collection:
            raise ValueError('Задане ребро або дуга відсутні.')
        collection.remove(connection)

    def replace_edge(self, u, v):
        edge = tuple(sorted((u, v)))
        if edge not in self.edges:
            raise ValueError('Між вибраними вершинами немає неорієнтованого ребра.')
        self.edges.remove(edge)
        self.arcs.add((u, v))

    def orient(self):
        # Напрям кожного ребра: від меншого номера до більшого.
        self.arcs.update(tuple(sorted(e)) for e in self.edges)
        self.edges.clear()

    def unorient(self):
        self.edges.update(tuple(sorted(a)) for a in self.arcs)
        self.arcs.clear()


@dataclass
class SearchResult:
    path: list
    cycles: int
    expanded: list
    opened: int
    elapsed_ms: float
    steps: list


def bfs(graph, start, goal, descending=False):
    """FIFO-пошук. Відкрита вершина позначається при додаванні в чергу."""
    adjacency = graph.adjacency()
    started = perf_counter()
    queue = deque([start])
    parent = {start: None}
    expanded = []
    steps = []
    cycles = 0
    found = False

    while queue:
        current = queue.popleft()
        cycles += 1
        if current == goal:
            found = True
            steps.append((current, (), True))
            break

        expanded.append(current)
        new_vertices = []
        for neighbor in sorted(adjacency[current], reverse=descending):
            if neighbor not in parent:
                parent[neighbor] = current
                queue.append(neighbor)
                new_vertices.append(neighbor)
        steps.append((current, tuple(new_vertices), False))

    path = []
    if found:
        current = goal
        while current is not None:
            path.append(current)
            current = parent[current]
        path.reverse()

    elapsed_ms = (perf_counter() - started) * 1000
    return SearchResult(path, cycles, expanded, len(parent), elapsed_ms, steps)


class Application:
    def __init__(self, root):
        self.root = root
        self.root.title('Лабораторна робота №1 — Пошук у ширину (BFS)')
        width = min(1400, root.winfo_screenwidth() - 70)
        height = min(850, root.winfo_screenheight() - 100)
        root.geometry(f'{width}x{height}')
        root.minsize(920, 580)
        self.graph = Graph()
        self.running = False
        self.pending_vertex = None
        self.result_window = None
        self.result = None
        self.after_id = None
        self.step_index = 0
        self.opened = set()
        self.expanded = set()
        self.current = None
        self.path = []
        self.visual_queue = deque()
        self.edit_controls = []

        self.start = tk.StringVar(value='1')
        self.goal = tk.StringVar(value='31')
        self.order = tk.StringVar(value=ASCENDING)
        self.first = tk.StringVar(value='1')
        self.second = tk.StringVar(value='31')
        self.connection = tk.StringVar(value=UNDIRECTED)
        self.delay = tk.IntVar(value=130)
        self.graph_info = tk.StringVar()
        self.status = tk.StringVar(value='Задайте умови пошуку та натисніть «Почати BFS».')
        self.queue_info = tk.StringVar(value='Черга: —')
        self.build_interface()
        self.refresh_vertices()
        self.update_graph_info()
        self.root.bind('<Escape>', self.cancel_placement)
        self.root.protocol('WM_DELETE_WINDOW', self.close)

    def combo(self, parent, variable, values=(), width=15):
        widget = ttk.Combobox(parent, textvariable=variable, values=values,
                              state='readonly', width=width)
        self.edit_controls.append((widget, 'readonly'))
        return widget

    def button(self, parent, text, command):
        widget = ttk.Button(parent, text=text, command=command)
        self.edit_controls.append((widget, 'normal'))
        return widget

    def build_interface(self):
        main = ttk.Frame(self.root, padding=8)
        main.pack(fill='both', expand=True)
        main.columnconfigure(1, weight=1)
        main.rowconfigure(0, weight=1)
        sidebar_shell = ttk.Frame(main)
        sidebar_shell.grid(row=0, column=0, sticky='ns', padx=(0, 8))
        sidebar_canvas = tk.Canvas(sidebar_shell, width=290, height=1,
                                   highlightthickness=0, background=ttk.Style().lookup('TFrame', 'background'))
        sidebar_scroll = ttk.Scrollbar(sidebar_shell, orient='vertical', command=sidebar_canvas.yview)
        sidebar_canvas.configure(yscrollcommand=sidebar_scroll.set)
        sidebar_scroll.pack(side='right', fill='y')
        sidebar_canvas.pack(side='left', fill='both', expand=True)
        sidebar = ttk.Frame(sidebar_canvas)
        sidebar_id = sidebar_canvas.create_window((0, 0), window=sidebar, anchor='nw')
        sidebar.bind('<Configure>', lambda event: sidebar_canvas.configure(scrollregion=sidebar_canvas.bbox('all')))
        sidebar_canvas.bind('<Configure>', lambda event: sidebar_canvas.itemconfigure(sidebar_id, width=event.width))
        display = ttk.Frame(main)
        display.grid(row=0, column=1, sticky='nsew')
        display.columnconfigure(0, weight=1)
        display.rowconfigure(2, weight=1)

        search = ttk.LabelFrame(sidebar, text='Умови пошуку', padding=6)
        search.pack(fill='x', pady=(0, 5))
        search.columnconfigure(1, weight=1)
        ttk.Label(search, text='Початкова:').grid(row=0, column=0, sticky='w', pady=2)
        self.start_combo = self.combo(search, self.start, width=11)
        self.start_combo.grid(row=0, column=1, sticky='ew', pady=2)
        ttk.Label(search, text='Цільова:').grid(row=1, column=0, sticky='w', pady=2)
        self.goal_combo = self.combo(search, self.goal, width=11)
        self.goal_combo.grid(row=1, column=1, sticky='ew', pady=2)
        self.button(search, 'Поміняти початок і ціль', self.swap).grid(
            row=2, column=0, columnspan=2, sticky='ew', pady=2)
        ttk.Label(search, text='Порядок обходу:').grid(row=3, column=0, columnspan=2, sticky='w')
        order_combo = self.combo(search, self.order, (ASCENDING, DESCENDING), 24)
        order_combo.grid(row=4, column=0, columnspan=2, sticky='ew', pady=2)
        ttk.Label(search, text='Затримка анімації, мс:').grid(row=5, column=0, columnspan=2, sticky='w')
        ttk.Scale(search, from_=0, to=500, variable=self.delay, orient='horizontal').grid(
            row=6, column=0, sticky='ew')
        ttk.Label(search, textvariable=self.delay, width=5).grid(row=6, column=1, sticky='e')
        self.button(search, 'Почати BFS', self.start_search).grid(
            row=7, column=0, columnspan=2, sticky='ew', pady=(4, 2))
        for widget in (self.start_combo, self.goal_combo, order_combo):
            widget.bind('<<ComboboxSelected>>', self.conditions_changed)

        kinds = ttk.LabelFrame(sidebar, text='Вид графу', padding=6)
        kinds.pack(fill='x', pady=(0, 5))
        kinds.columnconfigure((0, 1), weight=1)
        for i, (label, command) in enumerate((
            ('Звичайний (поч.)', lambda: self.load_graph(False)),
            ('Дерево (поч.)', lambda: self.load_graph(True)),
            ('До оргграфа (u < v)', self.orient),
            ('До звичайного', self.unorient),
        )):
            self.button(kinds, label, command).grid(row=i//2, column=i%2, sticky='ew', padx=1, pady=1)

        editing = ttk.LabelFrame(sidebar, text='Зміна вершин, ребер і дуг', padding=6)
        editing.pack(fill='x')
        editing.columnconfigure(1, weight=1)
        self.button(editing, 'Додати вершину (на графі)', self.begin_placement).grid(
            row=0, column=0, columnspan=2, sticky='ew', pady=1)
        ttk.Label(editing, text='Перша вершина:').grid(row=1, column=0, sticky='w', pady=2)
        self.first_combo = self.combo(editing, self.first, width=9)
        self.first_combo.grid(row=1, column=1, sticky='ew', pady=2)
        self.button(editing, 'Видалити першу вершину', self.remove_vertex).grid(
            row=2, column=0, columnspan=2, sticky='ew', pady=1)
        ttk.Label(editing, text='Друга вершина:').grid(row=3, column=0, sticky='w', pady=2)
        self.second_combo = self.combo(editing, self.second, width=9)
        self.second_combo.grid(row=3, column=1, sticky='ew', pady=2)
        self.combo(editing, self.connection, (UNDIRECTED, DIRECTED), 28).grid(
            row=4, column=0, columnspan=2, sticky='ew', pady=2)
        self.button(editing, 'Додати зв’язок', self.add_connection).grid(
            row=5, column=0, sticky='ew', padx=(0, 2), pady=1)
        self.button(editing, 'Видалити зв’язок', self.remove_connection).grid(
            row=5, column=1, sticky='ew', pady=1)
        self.button(editing, 'Замінити ребро на дугу', self.replace_edge).grid(
            row=6, column=0, columnspan=2, sticky='ew', pady=1)
        ttk.Label(editing, text='Дуга: перша → друга вершина.').grid(
            row=7, column=0, columnspan=2, sticky='w', pady=(3, 0))
        sidebar.update_idletasks()
        sidebar_canvas.configure(width=max(290, sidebar.winfo_reqwidth()))

        ttk.Label(display, textvariable=self.graph_info, font=('TkDefaultFont', 11, 'bold')).grid(
            row=0, column=0, sticky='w', pady=(0, 5))
        legend = ttk.Frame(display)
        legend.grid(row=1, column=0, sticky='w', pady=(0, 4))
        for color, label in (('#ffffff', 'Не відкрита'), ('#fde68a', 'У черзі'),
                             ('#bfdbfe', 'Розкрита'), ('#fb923c', 'Поточна'),
                             ('#86efac', 'Шлях')):
            sample = tk.Canvas(legend, width=15, height=15, highlightthickness=0)
            sample.create_oval(2, 2, 13, 13, fill=color, outline='#475569')
            sample.pack(side='left')
            ttk.Label(legend, text=label).pack(side='left', padx=(1, 8))
        self.canvas = tk.Canvas(display, background='white', highlightthickness=1,
                                highlightbackground='#cbd5e1', width=700, height=480)
        self.canvas.grid(row=2, column=0, sticky='nsew')
        self.canvas.bind('<Configure>', lambda event: self.draw())
        self.canvas.bind('<Button-1>', self.place_vertex)
        ttk.Label(display, text='S — початкова (синя рамка), G — цільова (червона рамка).').grid(
            row=3, column=0, sticky='w', pady=(4, 0))
        ttk.Label(display, textvariable=self.queue_info, wraplength=700, justify='left').grid(
            row=4, column=0, sticky='w', pady=3)
        ttk.Label(main, textvariable=self.status, wraplength=850, justify='left').grid(
            row=1, column=0, columnspan=2, sticky='w', pady=(6, 0))

    def refresh_vertices(self):
        values = tuple(str(v) for v in sorted(self.graph.positions))
        for variable, widget, fallback in (
            (self.start, self.start_combo, values[0]),
            (self.goal, self.goal_combo, values[-1]),
            (self.first, self.first_combo, values[0]),
            (self.second, self.second_combo, values[-1]),
        ):
            widget.configure(values=values)
            if variable.get() not in values:
                variable.set(fallback)

    def update_graph_info(self):
        n = len(self.graph.positions)
        e, a = len(self.graph.edges), len(self.graph.arcs)
        self.graph_info.set(f'{self.graph.kind()} | Порядок: {n} | Розмір: {e+a} | Ребер: {e} | Дуг: {a}')

    def clear_visual(self):
        self.result = None
        self.opened.clear()
        self.expanded.clear()
        self.current = None
        self.path = []
        self.visual_queue.clear()
        self.queue_info.set('Черга: —')

    def conditions_changed(self, event=None):
        if self.running:
            return
        self.cancel_placement()
        self.clear_visual()
        self.status.set('Умови пошуку змінено. Можна починати BFS.')
        self.draw()

    def changed(self, text):
        self.cancel_placement()
        self.clear_visual()
        self.refresh_vertices()
        self.update_graph_info()
        self.status.set(text)
        self.draw()

    def swap(self):
        start, goal = self.start.get(), self.goal.get()
        self.start.set(goal)
        self.goal.set(start)
        self.conditions_changed()

    def load_graph(self, tree):
        self.graph = Graph(tree=tree)
        self.start.set('1')
        self.goal.set('31')
        self.first.set('1')
        self.second.set('31')
        self.changed('Початкове дерево відновлено.' if tree else 'Початковий звичайний граф відновлено.')

    def orient(self):
        self.graph.orient()
        self.changed('Ребра перетворено на дуги від меншого номера до більшого.')

    def unorient(self):
        self.graph.unorient()
        self.changed('Дуги перетворено на неорієнтовані ребра.')

    def begin_placement(self):
        self.cancel_placement()
        number = simpledialog.askinteger('Нова вершина', 'Введіть номер нової вершини:',
                                        initialvalue=max(self.graph.positions)+1,
                                        minvalue=1, parent=self.root)
        if number is None:
            return
        if number in self.graph.positions:
            messagebox.showerror('Помилка', 'Вершина з таким номером уже існує.', parent=self.root)
            return
        self.pending_vertex = number
        self.canvas.configure(cursor='crosshair')
        self.status.set(f'Клацніть у вільному місці графа для вершини {number}. Esc — скасувати.')

    def cancel_placement(self, event=None):
        if self.pending_vertex is not None:
            self.pending_vertex = None
            self.canvas.configure(cursor='')
            self.status.set('Додавання вершини скасовано.')

    def transform(self):
        w = max(self.canvas.winfo_width(), 1)
        h = max(self.canvas.winfo_height(), 1)
        scale = max(0.01, min((w-24)/1000, (h-24)/700))
        return scale, (w-1000*scale)/2, (h-700*scale)/2

    def place_vertex(self, event):
        if self.running or self.pending_vertex is None:
            return
        scale, ox, oy = self.transform()
        x, y = (event.x-ox)/scale, (event.y-oy)/scale
        if not (22 <= x <= 978 and 22 <= y <= 678):
            self.status.set('Виберіть точку всередині області графа, не біля краю.')
            return
        if any(hypot(x-px, y-py) < 45 for px, py in self.graph.positions.values()):
            self.status.set('Місце надто близьке до іншої вершини. Виберіть іншу точку.')
            return
        number = self.pending_vertex
        self.graph.add_vertex(number, round(x, 1), round(y, 1))
        self.changed(f'Додано вершину {number}. Тепер можна додати її ребра або дуги.')
        self.first.set(str(number))

    def remove_vertex(self):
        v = int(self.first.get())
        try:
            self.graph.remove_vertex(v)
        except ValueError as error:
            messagebox.showerror('Помилка', str(error), parent=self.root)
            return
        self.changed(f'Видалено вершину {v} та всі інцидентні ребра і дуги.')

    def edit_connection(self, operation):
        u, v = int(self.first.get()), int(self.second.get())
        directed = self.connection.get() == DIRECTED
        try:
            if operation == 'add':
                self.graph.add_connection(u, v, directed)
                verb = 'Додано'
            elif operation == 'remove':
                self.graph.remove_connection(u, v, directed)
                verb = 'Видалено'
            else:
                self.graph.replace_edge(u, v)
                self.changed(f'Ребро {u}–{v} замінено на дугу {u}→{v}.')
                return
        except ValueError as error:
            messagebox.showerror('Помилка', str(error), parent=self.root)
            return
        label = f'дугу {u}→{v}' if directed else f'ребро {u}–{v}'
        self.changed(f'{verb} {label}.')

    def add_connection(self):
        self.edit_connection('add')

    def remove_connection(self):
        self.edit_connection('remove')

    def replace_edge(self):
        self.edit_connection('replace')

    def draw(self):
        canvas = self.canvas
        canvas.delete('all')
        scale, ox, oy = self.transform()
        radius = max(7, min(17, 16*scale))
        coords = {v: (ox+x*scale, oy+y*scale) for v, (x, y) in self.graph.positions.items()}
        path_pairs = set(zip(self.path, self.path[1:]))
        path_vertices = set(self.path)

        def line(u, v, directed):
            x1, y1 = coords[u]
            x2, y2 = coords[v]
            dx, dy = x2-x1, y2-y1
            distance = hypot(dx, dy)
            if distance == 0:
                return
            highlight = (u, v) in path_pairs or (not directed and (v, u) in path_pairs)
            options = {'fill': '#15803d' if highlight else '#64748b',
                       'width': 3 if highlight else 1.4}
            if directed:
                options.update(arrow=tk.LAST, arrowshape=(10, 12, 4))
            if directed and (v, u) in self.graph.arcs:
                # Дві протилежні дуги малюються окремими кривими.
                bend = max(16, radius*1.5)
                mx = (x1+x2)/2 - dy/distance*bend
                my = (y1+y2)/2 + dx/distance*bend
                d1, d2 = hypot(mx-x1, my-y1), hypot(mx-x2, my-y2)
                a = (x1+(mx-x1)/d1*radius, y1+(my-y1)/d1*radius)
                b = (x2+(mx-x2)/d2*radius, y2+(my-y2)/d2*radius)
                canvas.create_line(*a, mx, my, *b, smooth=True, **options)
            else:
                ux, uy = dx/distance, dy/distance
                canvas.create_line(x1+ux*radius, y1+uy*radius,
                                   x2-ux*radius, y2-uy*radius, **options)

        connections = [(u, v, False) for u, v in sorted(self.graph.edges)]
        connections += [(u, v, True) for u, v in sorted(self.graph.arcs)]
        connections.sort(key=lambda e: (e[:2] in path_pairs or (not e[2] and (e[1], e[0]) in path_pairs)))
        for u, v, directed in connections:
            line(u, v, directed)

        start, goal = int(self.start.get()), int(self.goal.get())
        for v, (x, y) in coords.items():
            fill = '#ffffff'
            if v in path_vertices:
                fill = '#86efac'
            elif v == self.current:
                fill = '#fb923c'
            elif v in self.expanded:
                fill = '#bfdbfe'
            elif v in self.opened:
                fill = '#fde68a'
            outline = '#475569'
            if v == start:
                outline = '#1d4ed8'
            if v == goal:
                outline = '#b91c1c'
            canvas.create_oval(x-radius, y-radius, x+radius, y+radius,
                               fill=fill, outline=outline, width=3 if v in (start, goal) else 1.4)
            canvas.create_text(x, y, text=str(v), fill='#0f172a',
                               font=('TkDefaultFont', max(7, min(11, round(11*scale))), 'bold'))
            if v == start or v == goal:
                mark = 'S/G' if v == start == goal else ('S' if v == start else 'G')
                canvas.create_text(x, y-radius-6, text=mark, fill=outline,
                                   font=('TkDefaultFont', 9, 'bold'))

    def set_running(self, running):
        self.running = running
        for widget, idle_state in self.edit_controls:
            widget.configure(state='disabled' if running else idle_state)

    def start_search(self):
        if self.running:
            return
        self.cancel_placement()
        self.clear_visual()
        self.set_running(True)
        start, goal = int(self.start.get()), int(self.goal.get())
        self.result = bfs(self.graph, start, goal, self.order.get() == DESCENDING)
        self.opened = {start}
        self.visual_queue = deque([start])
        self.step_index = 0
        self.status.set('Пошук розпочато. Час анімації не враховується.')
        self.queue_info.set(f'Черга: {start}')
        self.draw()
        self.after_id = self.root.after(max(1, self.delay.get()), self.animate_step)

    def animate_step(self):
        self.after_id = None
        if self.step_index >= len(self.result.steps):
            self.finish_search()
            return
        current, new_vertices, is_goal = self.result.steps[self.step_index]
        self.current = current
        self.visual_queue.popleft()
        self.opened.update(new_vertices)
        self.visual_queue.extend(new_vertices)
        if not is_goal:
            self.expanded.add(current)
        self.step_index += 1
        self.status.set(f'Цикл: {self.step_index} | Поточна вершина: {current} | Розкрито: {len(self.expanded)}')
        queue_text = ', '.join(map(str, self.visual_queue)) or 'порожня'
        self.queue_info.set(f'Черга: {queue_text}')
        self.draw()
        self.after_id = self.root.after(max(1, self.delay.get()), self.animate_step)

    def finish_search(self):
        result = self.result
        self.path = result.path
        self.current = None
        self.draw()
        self.set_running(False)
        conclusion = 'Шлях знайдено' if result.path else 'Шлях не існує'
        self.status.set(f'{conclusion}. Циклів: {result.cycles}; розкрито: {len(result.expanded)}; '
                        f'час BFS: {result.elapsed_ms:.4f} мс.')
        self.show_results(result)

    def show_results(self, result):
        start, goal = self.start.get(), self.goal.get()
        path = ' → '.join(map(str, result.path)) if result.path else '—'
        length = str(len(result.path)-1) if result.path else '—'
        edges = ', '.join(f'{u}–{v}' for u, v in sorted(self.graph.edges)) or '—'
        arcs = ', '.join(f'{u}→{v}' for u, v in sorted(self.graph.arcs)) or '—'
        lines = [
            'РЕЗУЛЬТАТ ПОШУКУ В ШИРИНУ (BFS)', '',
            f'Вид графу: {self.graph.kind()}',
            f'Порядок графу (кількість вершин): {len(self.graph.positions)}',
            f'Розмір графу (ребра + дуги): {len(self.graph.edges)+len(self.graph.arcs)}',
            f'Кількість ребер: {len(self.graph.edges)}',
            f'Кількість дуг: {len(self.graph.arcs)}',
            f'Початкова вершина: {start}', f'Цільова вершина: {goal}',
            f'Порядок обходу: {self.order.get()}', '',
            f'Результат: {"Шлях знайдено" if result.path else "Шлях не існує"}',
            f'Знайдений шлях: {path}', f'Довжина шляху (переходів): {length}',
            f'Кількість вершин у шляху: {len(result.path)}',
            f'Кількість циклів: {result.cycles}',
            f'Кількість розкритих вершин: {len(result.expanded)}',
            f'Кількість відкритих вершин: {result.opened}',
            f'Час виконання BFS: {result.elapsed_ms:.4f} мс', '',
            'Послідовність розкриття: ' + (', '.join(map(str, result.expanded)) or '—'), '',
            'Вершини: ' + ', '.join(map(str, sorted(self.graph.positions))),
            f'Ребра: {edges}', f'Дуги: {arcs}', '',
        ]
        content = '\n'.join(lines)
        if self.result_window is not None and self.result_window.winfo_exists():
            self.result_window.destroy()
        window = tk.Toplevel(self.root)
        self.result_window = window
        window.title('Результати пошуку BFS')
        window.geometry('740x590')
        window.minsize(450, 300)
        frame = ttk.Frame(window, padding=8)
        frame.pack(fill='both', expand=True)
        frame.columnconfigure(0, weight=1)
        frame.rowconfigure(0, weight=1)
        text = tk.Text(frame, wrap='word', font=('TkDefaultFont', 10), padx=8, pady=8)
        scroll = ttk.Scrollbar(frame, orient='vertical', command=text.yview)
        text.configure(yscrollcommand=scroll.set)
        text.grid(row=0, column=0, sticky='nsew')
        scroll.grid(row=0, column=1, sticky='ns')
        text.insert('1.0', content)
        text.configure(state='disabled')
        copied = tk.StringVar(value='Текст можна виділити та скопіювати (Ctrl+C).')

        def copy_all():
            window.clipboard_clear()
            window.clipboard_append(content)
            copied.set('Усі результати скопійовано в буфер обміну.')

        def copy_selection(event=None):
            try:
                selected = text.get('sel.first', 'sel.last')
            except tk.TclError:
                return 'break'
            window.clipboard_clear()
            window.clipboard_append(selected)
            copied.set('Виділений текст скопійовано.')
            return 'break'

        def select_all(event=None):
            text.tag_add('sel', '1.0', 'end-1c')
            return 'break'

        text.bind('<Control-c>', copy_selection)
        text.bind('<Control-a>', select_all)
        controls = ttk.Frame(frame)
        controls.grid(row=1, column=0, columnspan=2, sticky='ew', pady=(8, 0))
        ttk.Button(controls, text='Копіювати весь результат', command=copy_all).pack(side='left')
        ttk.Button(controls, text='Закрити', command=window.destroy).pack(side='right')
        ttk.Label(frame, textvariable=copied).grid(row=2, column=0, columnspan=2, sticky='w', pady=(5, 0))
        window.lift()
        text.focus_set()

    def close(self):
        if self.after_id is not None:
            self.root.after_cancel(self.after_id)
        self.root.destroy()


if __name__ == '__main__':
    root = tk.Tk()
    Application(root)
    root.mainloop()
