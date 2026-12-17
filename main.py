import os

TRANS = bytes(49 if i in (46, 83, 69) else 48 for i in range(256))


def solve_uni(chunk, w, s, e):
    g0 = bytearray(b'#' * w)
    g0 += chunk
    g0 += b'\n'
    g0 += b'#' * w
    g = list(g0)
    s += w
    g[s] = 1
    frontier = [s]
    d = 0
    while frontier:
        d += 1
        nxt = []
        ap = nxt.append
        for u in frontier:
            v = u - 1
            c = g[v]
            if c == 46:
                g[v] = 1
                ap(v)
            elif c == 69:
                return d
            v = u + 1
            c = g[v]
            if c == 46:
                g[v] = 1
                ap(v)
            elif c == 69:
                return d
            v = u - w
            c = g[v]
            if c == 46:
                g[v] = 1
                ap(v)
            elif c == 69:
                return d
            v = u + w
            c = g[v]
            if c == 46:
                g[v] = 1
                ap(v)
            elif c == 69:
                return d
        frontier = nxt
    return -1


def solve_continue(g, w, frontier, d, target, own, other):
    while frontier:
        d += 1
        nxt = []
        ap = nxt.append
        for u in frontier:
            v = u - 1
            if v == target:
                return d
            c = g[v]
            if c == 46 or c == other:
                g[v] = own
                ap(v)
            v = u + 1
            if v == target:
                return d
            c = g[v]
            if c == 46 or c == other:
                g[v] = own
                ap(v)
            v = u - w
            if v == target:
                return d
            c = g[v]
            if c == 46 or c == other:
                g[v] = own
                ap(v)
            v = u + w
            if v == target:
                return d
            c = g[v]
            if c == 46 or c == other:
                g[v] = own
                ap(v)
        frontier = nxt
    return -1


def solve_bidir(chunk, w, s, e):
    g0 = bytearray(b'#' * w)
    g0 += chunk
    g0 += b'\n'
    g0 += b'#' * w
    g = list(g0)
    s += w
    e += w
    g[s] = 1
    g[e] = 2
    fa = [s]
    fb = [e]
    da = 0
    db = 0
    unbalanced = False
    while fa and fb:
        la = len(fa)
        lb = len(fb)
        if da == 128 and db == 128 and la < 10 and lb < 10:
            if la <= lb:
                return solve_continue(g, w, fa, da, e, 1, 2)
            return solve_continue(g, w, fb, db, s, 2, 1)
        if la * 32 < lb and lb > 128:
            side_a = True
        elif lb * 32 < la and la > 128:
            side_a = False
        else:
            side_a = da <= db
        if side_a:
            if da > db:
                unbalanced = True
            da += 1
            nxt = []
            ap = nxt.append
            for u in fa:
                v = u - 1
                c = g[v]
                if c == 46:
                    g[v] = 1
                    ap(v)
                elif c == 2:
                    if unbalanced:
                        return solve_uni(chunk, w, s - w, e - w)
                    return da + db
                v = u + 1
                c = g[v]
                if c == 46:
                    g[v] = 1
                    ap(v)
                elif c == 2:
                    if unbalanced:
                        return solve_uni(chunk, w, s - w, e - w)
                    return da + db
                v = u - w
                c = g[v]
                if c == 46:
                    g[v] = 1
                    ap(v)
                elif c == 2:
                    if unbalanced:
                        return solve_uni(chunk, w, s - w, e - w)
                    return da + db
                v = u + w
                c = g[v]
                if c == 46:
                    g[v] = 1
                    ap(v)
                elif c == 2:
                    if unbalanced:
                        return solve_uni(chunk, w, s - w, e - w)
                    return da + db
            fa = nxt
        else:
            if db >= da:
                unbalanced = True
            db += 1
            nxt = []
            ap = nxt.append
            for u in fb:
                v = u - 1
                c = g[v]
                if c == 46:
                    g[v] = 2
                    ap(v)
                elif c == 1:
                    if unbalanced:
                        return solve_uni(chunk, w, s - w, e - w)
                    return da + db
                v = u + 1
                c = g[v]
                if c == 46:
                    g[v] = 2
                    ap(v)
                elif c == 1:
                    if unbalanced:
                        return solve_uni(chunk, w, s - w, e - w)
                    return da + db
                v = u - w
                c = g[v]
                if c == 46:
                    g[v] = 2
                    ap(v)
                elif c == 1:
                    if unbalanced:
                        return solve_uni(chunk, w, s - w, e - w)
                    return da + db
                v = u + w
                c = g[v]
                if c == 46:
                    g[v] = 2
                    ap(v)
                elif c == 1:
                    if unbalanced:
                        return solve_uni(chunk, w, s - w, e - w)
                    return da + db
            fb = nxt
    return -1


def solve_bitset(chunk, w, s, e, cap):
    n = len(chunk)
    if s < e:
        unvis = int(chunk.translate(TRANS)[::-1], 2)
        frontier = 1 << s
        target = 1 << e
    else:
        unvis = int(chunk.translate(TRANS), 2)
        frontier = 1 << (n - 1 - s)
        target = 1 << (n - 1 - e)
    unvis &= ~frontier
    d = 0
    while frontier:
        if frontier & target:
            return d
        if d >= cap:
            return None
        frontier = ((frontier << 1) | (frontier >> 1) |
                    (frontier << w) | (frontier >> w)) & unvis
        unvis &= ~frontier
        d += 1
    return -1


def solve_segment(chunk, w, s, e):
    import re
    import heapq
    from bisect import bisect_left, bisect_right, insort
    rows = chunk.split(b'\n')
    sr, sc = divmod(s, w)
    er, ec = divmod(e, w)
    seg_a = []
    seg_b = []
    row_segs = []
    s_seg = e_seg = -1
    finditer = re.compile(rb'[^#]+').finditer
    for r, row in enumerate(rows):
        ids = []
        for m in finditer(row):
            sid = len(seg_a)
            if sid > 3000:
                return None
            a = m.start()
            b = m.end() - 1
            seg_a.append(a)
            seg_b.append(b)
            ids.append(sid)
            if r == sr and a <= sc <= b:
                s_seg = sid
            if r == er and a <= ec <= b:
                e_seg = sid
        row_segs.append(ids)
    crit = [[] for _ in seg_a]
    crit_set = [set() for _ in seg_a]
    crit_total = [0]

    def add_crit(sid, x):
        st = crit_set[sid]
        if x not in st:
            st.add(x)
            insort(crit[sid], x)
            crit_total[0] += 1

    add_crit(s_seg, sc)
    add_crit(e_seg, ec)
    overlaps = []
    for r in range(len(rows) - 1):
        big_a = row_segs[r]
        big_b = row_segs[r + 1]
        i = j = 0
        while i < len(big_a) and j < len(big_b):
            a1 = seg_a[big_a[i]]
            b1 = seg_b[big_a[i]]
            a2 = seg_a[big_b[j]]
            b2 = seg_b[big_b[j]]
            lo = a1 if a1 > a2 else a2
            hi = b1 if b1 < b2 else b2
            if lo <= hi:
                overlaps.append((big_a[i], big_b[j], lo, hi))
                add_crit(big_a[i], lo)
                add_crit(big_a[i], hi)
                add_crit(big_b[j], lo)
                add_crit(big_b[j], hi)
            if b1 < b2:
                i += 1
            else:
                j += 1
    for seq in (overlaps, overlaps[::-1]):
        if crit_total[0] > 40000:
            return None
        for a, b, lo, hi in seq:
            la = crit[a]
            for x in la[bisect_left(la, lo):bisect_right(la, hi)]:
                add_crit(b, x)
            lb = crit[b]
            for x in lb[bisect_left(lb, lo):bisect_right(lb, hi)]:
                add_crit(a, x)
    node_id = {}
    nodes_x = []
    seg_nodes = []
    for sid, xs in enumerate(crit):
        lst = []
        for x in xs:
            nid = len(nodes_x)
            node_id[(sid, x)] = nid
            nodes_x.append(x)
            lst.append(nid)
        seg_nodes.append(lst)
    adj = [[] for _ in nodes_x]
    for lst in seg_nodes:
        for k in range(len(lst) - 1):
            u = lst[k]
            v = lst[k + 1]
            wt = nodes_x[v] - nodes_x[u]
            adj[u].append((v, wt))
            adj[v].append((u, wt))
    for a, b, lo, hi in overlaps:
        la = crit[a]
        for x in la[bisect_left(la, lo):bisect_right(la, hi)]:
            u = node_id[(a, x)]
            v = node_id.get((b, x))
            if v is not None:
                adj[u].append((v, 1))
                adj[v].append((u, 1))
    start = node_id[(s_seg, sc)]
    goal = node_id[(e_seg, ec)]
    dist = [1 << 60] * len(nodes_x)
    dist[start] = 0
    pq = [(0, start)]
    heappop = heapq.heappop
    heappush = heapq.heappush
    while pq:
        d, u = heappop(pq)
        if d != dist[u]:
            continue
        if u == goal:
            return d
        for v, wt in adj[u]:
            nd = d + wt
            if nd < dist[v]:
                dist[v] = nd
                heappush(pq, (nd, v))
    return -1


def solve(chunk):
    nl = chunk.find(b'\n')
    c = nl if nl >= 0 else len(chunk)
    w = c + 1
    s = chunk.find(b'S')
    e = chunk.find(b'E')
    sr, sc = divmod(s, w)
    er, ec = divmod(e, w)
    dman = abs(sr - er) + abs(sc - ec)
    if dman == 1:
        return 1
    if chunk.find(b'#') < 0:
        return dman
    if sr == er:
        lo, hi = (s, e) if s < e else (e, s)
        if b'#' not in chunk[lo:hi]:
            return dman
    elif sc == ec:
        lo, hi = (s, e) if s < e else (e, s)
        if b'#' not in chunk[lo:hi:w]:
            return dman
    n = len(chunk)
    if n >= 8000:
        rows = (n + 1) // w
        seg_sample = 0
        wall_sample = 0
        taken = 0
        for r in (0, rows // 4, rows // 2, rows * 3 // 4, rows - 1):
            row = chunk[r * w:r * w + c]
            seg_sample += row.count(b'#.') + (row[0] != 35)
            wall_sample += row.count(b'#')
            taken += 1
        seg_est = seg_sample * rows // taken
        if seg_est <= 700 or (n >= 30000 and seg_est <= 2200):
            ans = solve_segment(chunk, w, s, e)
            if ans is not None:
                return ans
        if dman <= 650 and wall_sample * 10 <= taken * c * 3:
            cap = dman * 2 + 120
            budget = 60000000 // n
            if cap > budget:
                cap = budget
            if cap > dman:
                ans = solve_bitset(chunk, w, s, e, cap)
                if ans is not None:
                    return ans
    return solve_bidir(chunk, w, s, e)


def main():
    in_dir = os.environ.get('MAKEFUN_INPUT_DIR') or '/input'
    out_dir = os.environ.get('MAKEFUN_OUTPUT_DIR') or '/output'
    name = None
    for fn in os.listdir(in_dir):
        if fn.endswith('.in'):
            name = fn
            break
    if name is None:
        name = os.listdir(in_dir)[0]
    with open(os.path.join(in_dir, name), 'rb') as f:
        data = f.read()
    chunks = data.rstrip(b'\n').split(b'\n\n') if data.strip() else []
    out = '\n'.join(str(solve(chunk)) for chunk in chunks)
    if out:
        out += '\n'
    os.makedirs(out_dir, exist_ok=True)
    with open(os.path.join(out_dir, name[:-3] + '.out' if name.endswith('.in')
                           else name + '.out'), 'w') as f:
        f.write(out)


if __name__ == '__main__':
    main()
