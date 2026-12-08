"""Python mirror of the planned Lean grid model (ConwayDefs/Grid.lean) and of the verified
encoder in ConwayDefs/Enc.lean (AND gates + sequential counters, same variable layout and clause
order).  Used to measure solver time before the Lean side is written, and later to cross-check the
CNF that Lean emits (it must be byte-identical).

Vertices (a, i), a in 0..10, i in 0..8, index 9a + i.  Input atom for a cross pair a < b:
xv(a, b, i, j) = (11a + b) * 81 + 9i + j  (N0 = 9801; atoms with a >= b are unused).
DIMACS variable = atom + 1.
usage: python3 lean_model.py out.cnf {exact|sorted|none}
"""
import sys

N0 = 11 * 11 * 81
def g9(i, j): return i != j and (i // 3 == j // 3 or i % 3 == j % 3)
D = [0, 4, 8, 5, 6, 1, 7, 2, 3]          # the fixed anti-isomorphism (same as anti2.ANTI_REP)
assert all(g9(D[i], D[j]) != g9(i, j) for i in range(9) for j in range(9) if i != j)

def xv(a, b, i, j): return (11 * a + b) * 81 + 9 * i + j

# atoms: ('c', bool) or ('v', var)
def atom(u, v):
    (a, i), (b, j) = divmod(u, 9), divmod(v, 9)
    if a == b: return ('c', g9(i, j))
    return ('v', xv(a, b, i, j)) if a < b else ('v', xv(b, a, j, i))

# terms: ('const', b) | ('lit', (var, True)) | ('and', (v1, True), (v2, True))
def to_term(x): return ('const', x[1]) if x[0] == 'c' else ('lit', (x[1], True))
def and_term(x, y):
    if x[0] == 'c':
        return to_term(y) if x[1] else ('const', False)
    if y[0] == 'c':
        return to_term(x) if y[1] else ('const', False)
    return ('and', (x[1], True), (y[1], True))

def constraints():
    cs = []
    for u in range(99):
        for v in range(u + 1, 99):
            ts = [and_term(atom(u, w), atom(v, w)) for w in range(99)] + [to_term(atom(u, v))]
            cs.append((ts, 2))
    for u in range(99):
        cs.append(([to_term(atom(u, w)) for w in range(99)], 14))
    for a in range(11):
        for b in range(a + 1, 11):
            for i in range(9):
                cs.append(([('lit', (xv(a, b, i, j), True)) for j in range(9)], 1))
            for j in range(9):
                cs.append(([('lit', (xv(a, b, i, j), True)) for i in range(9)], 1))
    return cs

def extra(sb):
    ex = []
    for a in range(11):
        for b in range(a + 1, 11):
            for i in range(9):
                for i2 in range(i + 1, 9):
                    for j in range(9):
                        for j2 in range(9):
                            if j != j2 and g9(i, i2) == g9(j, j2):
                                ex.append([(xv(a, b, i, j), False), (xv(a, b, i2, j2), False)])
    for b in range(1, 11):
        for i in range(9):
            ex.append([(xv(0, b, i, D[i]), True)])
    if sb == 'exact':
        for c in range(2, 11):
            ex.append([(xv(1, c, c - 2, 0), True)])
    elif sb == 'sorted':
        for c in range(2, 10):
            for j in range(9):
                for j2 in range(j):
                    ex.append([(xv(1, c, j, 0), False), (xv(1, c + 1, j2, 0), False)])
    return ex

# ---- mirror of ConwayDefs/Enc.lean --------------------------------------------------------
TT, FF = ('tt',), ('ff',)
def V(l): return ('v', l)
def neg(x):
    if x == TT: return FF
    if x == FF: return TT
    return ('v', (x[1][0], not x[1][1]))

def encodeC(base, terms, k):
    ts = [t for t in terms if t[0] != 'const']
    kp = k - sum(1 for t in terms if t == ('const', True))
    assert kp >= 0
    m, K = len(ts), kp + 1
    def inLit(t):
        x = ts[t]
        if x[0] == 'lit': return V(x[1])
        if x[0] == 'and': return V((base + t, True))
        raise AssertionError
    def sLit(i, j):
        if j == 0: return TT
        if i == 0: return FF
        return V((base + m + (i - 1) * K + (j - 1), True))
    out = []
    for t in range(m):
        if ts[t][0] == 'and':
            g = V((base + t, True))
            out += [[neg(g), V(ts[t][1])], [neg(g), V(ts[t][2])], [g, neg(V(ts[t][1])), neg(V(ts[t][2]))]]
    for i0 in range(m):
        for j0 in range(K):
            s, s1, s2 = sLit(i0 + 1, j0 + 1), sLit(i0, j0 + 1), sLit(i0, j0)
            x = inLit(i0)
            out += [[neg(s), s1, x], [neg(s), s1, s2], [s, neg(s1)], [s, neg(x), neg(s2)]]
    out += [[sLit(m, kp)], [neg(sLit(m, kp + 1))]]
    return out, m + m * K

def simp(c):
    if any(x == TT for x in c): return None
    return [x[1] for x in c if x[0] == 'v']

def encode(cs, ex):
    sizes = []
    for ts, k in cs:
        m = sum(1 for t in ts if t[0] != 'const')
        kp = k - sum(1 for t in ts if t == ('const', True))
        sizes.append(m + m * (kp + 1))
    BS = max([1] + sizes)
    cls = [list(c) for c in ex]
    for ci, (ts, k) in enumerate(cs):
        raw, _ = encodeC(N0 + ci * BS, ts, k)
        for c in raw:
            s = simp(c)
            if s is not None: cls.append(s)
    return cls, N0 + len(cs) * BS

if __name__ == '__main__':
    out, sb = sys.argv[1], sys.argv[2]
    cls, nv = encode(constraints(), extra(sb))
    with open(out, 'w') as f:
        f.write(f"p cnf {nv} {len(cls)}\n")
        for c in cls:
            f.write(" ".join(str(v + 1) if b else str(-(v + 1)) for v, b in c) + " 0\n")
    print(out, nv, len(cls))
