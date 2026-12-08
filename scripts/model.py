"""11 x Gamma9 model for srg(99,14,1,2). Plain Python reference implementation.

Vertices: (a, i) with block a in 0..10 and i = 3r + c in 0..8.
perms: dict {(a, b): tuple} for a < b, perms[(a,b)][i] = sigma_ab(i).
"""
import itertools, random

NB = 11
PAIRS = [(a, b) for a in range(NB) for b in range(a + 1, NB)]
TRIPLES = list(itertools.combinations(range(NB), 3))


def adj9(i, j):
    return i != j and (i // 3 == j // 3 or i % 3 == j % 3)


N9 = [[j for j in range(9) if adj9(i, j)] for i in range(9)]


def aut9():
    """All 72 automorphisms of Gamma9 as tuples g with g[i] = image of i."""
    out = set()
    for pr in itertools.permutations(range(3)):
        for pc in itertools.permutations(range(3)):
            for t in (False, True):
                g = []
                for i in range(9):
                    r, c = divmod(i, 3)
                    r2, c2 = pr[r], pc[c]
                    if t:
                        r2, c2 = c2, r2
                    g.append(3 * r2 + c2)
                out.add(tuple(g))
    return sorted(out)


AUT9 = aut9()


def sig(perms, a, c, i):
    """sigma_ac(i) for a != c."""
    if a < c:
        return perms[(a, c)][i]
    return perms[(c, a)].index(i)


def graph(perms):
    """Adjacency sets of the 99-vertex graph; vertex id = 9a + i."""
    adj = [set() for _ in range(99)]
    for a in range(NB):
        for i in range(9):
            for j in N9[i]:
                adj[9 * a + i].add(9 * a + j)
    for (a, b), p in perms.items():
        for i in range(9):
            u, v = 9 * a + i, 9 * b + p[i]
            adj[u].add(v)
            adj[v].add(u)
    return adj


def is_srg(adj, k, lam, mu):
    n = len(adj)
    for u in range(n):
        if len(adj[u]) != k or u in adj[u]:
            return False
        for v in adj[u]:
            if u not in adj[v]:
                return False
    for u in range(n):
        for v in range(u + 1, n):
            c = len(adj[u] & adj[v])
            if c != (lam if v in adj[u] else mu):
                return False
    return True


def lhs(perms, a, b, i, j):
    """Model value  x_ab(i,j) + sum_{x in N(i)} x_ab(x,j) + sum_{y in N(j)} x_ab(i,y)
    + sum_{c, w} [sigma_ac(i) = w and sigma_bc(j) = w]  for a < b."""
    p = perms[(a, b)]
    s = int(p[i] == j)
    s += sum(1 for x in N9[i] if p[x] == j)
    s += sum(1 for y in N9[j] if p[i] == y)
    for c in range(NB):
        if c in (a, b):
            continue
        s += int(sig(perms, a, c, i) == sig(perms, b, c, j))
    return s


def triangles(perms, a, b, c):
    """Number of rainbow triangles on blocks a < b < c."""
    return sum(1 for i in range(9)
               if sig(perms, b, c, sig(perms, a, b, i)) == sig(perms, a, c, i))


def random_perms(rng):
    return {pr: tuple(rng.sample(range(9), 9)) for pr in PAIRS}


def relabel(perms, b, phi):
    """Relabel block b by phi in Aut(Gamma9): new label of old vertex (b,i) is phi[i]."""
    out = {}
    for (x, y), p in perms.items():
        p = list(p)
        if y == b:
            p = [phi[t] for t in p]
        if x == b:
            q = [None] * 9
            for i in range(9):
                q[phi[i]] = p[i]
            p = q
        out[(x, y)] = tuple(p)
    return out


def permute_blocks(perms, pi):
    """New block pi[a] is old block a."""
    out = {}
    for (a, b), p in perms.items():
        na, nb = pi[a], pi[b]
        if na < nb:
            out[(na, nb)] = tuple(p)
        else:
            q = [None] * 9
            for i in range(9):
                q[p[i]] = i
            out[(nb, na)] = tuple(q)
    return out


def normalize(perms):
    """Apply the symmetry breaking SB1-SB3 of MODEL.md section 6 (block 0 fixed)."""
    for b in range(1, NB):
        s = perms[(0, b)]
        # SB1: some phi with phi[s[0]] = 0; SB2: then phi[s[1]] in {1, 4}
        cands = [g for g in AUT9 if g[s[0]] == 0 and g[s[1]] in (1, 4)]
        assert cands, "normalization impossible"
        perms = relabel(perms, b, cands[0])
    keys = sorted(range(1, NB), key=lambda b: 0 if perms[(0, b)][1] == 1 else 1)
    pi = [0] * NB
    for newpos, b in enumerate(keys, start=1):
        pi[b] = newpos
    return permute_blocks(perms, pi)


def sb_holds(perms):
    ok = all(perms[(0, b)][0] == 0 and perms[(0, b)][1] in (1, 4) for b in range(1, NB))
    ys = [int(perms[(0, b)][1] == 1) for b in range(1, NB)]
    return ok and all(ys[t] >= ys[t + 1] for t in range(len(ys) - 1))


# ------------------------------------------------------------ double-coset cubes on sigma_01
def load_dc(path="dcosets.json"):
    import json
    return [tuple(c["rep"]) for c in json.load(open(path))]


def normalize_dc(perms, reps):
    """Return (perms', K): sigma_01 = reps[K], SB1/SB2 for all b >= 1, SB3 on blocks 2..10."""
    s = perms[(0, 1)]
    for K, D in enumerate(reps):
        for h in AUT9:                      # relabel block 0 by h: sigma_01 -> sigma_01 o h^-1
            hinv = [0] * 9
            for i in range(9):
                hinv[h[i]] = i
            t = [s[hinv[i]] for i in range(9)]
            for g in AUT9:                  # relabel block 1 by g: sigma_01 -> g o sigma_01
                if all(g[t[i]] == D[i] for i in range(9)):
                    P = relabel(relabel(perms, 0, h), 1, g)
                    assert P[(0, 1)] == D
                    for b in range(2, NB):
                        sb = P[(0, b)]
                        cands = [f for f in AUT9 if f[sb[0]] == 0 and f[sb[1]] in (1, 4)]
                        P = relabel(P, b, cands[0])
                    keys = sorted(range(2, NB), key=lambda b: 0 if P[(0, b)][1] == 1 else 1)
                    pi = list(range(NB))
                    for newpos, b in enumerate(keys, start=2):
                        pi[b] = newpos
                    return permute_blocks(P, pi), K
    raise AssertionError("no double coset representative found")


def sbdc_holds(perms, reps, K):
    ok = perms[(0, 1)] == reps[K]
    ok = ok and all(perms[(0, b)][0] == 0 and perms[(0, b)][1] in (1, 4) for b in range(1, NB))
    ys = [int(perms[(0, b)][1] == 1) for b in range(2, NB)]
    return ok and all(ys[t] >= ys[t + 1] for t in range(len(ys) - 1))


# ------------------------------------------------- SB-OTPT (general OTPT, blocks 2..10 ordered)
def tri_vertex(perms, c):
    """i_c: the H_0-vertex of the unique rainbow triangle on blocks (0, 1, c) (assumes it is unique)."""
    ii = [i for i in range(9) if sig(perms, 1, c, sig(perms, 0, 1, i)) == sig(perms, 0, c, i)]
    assert len(ii) == 1, ii
    return ii[0]


def normalize_dc_otpt(perms, reps):
    """Like normalize_dc, but blocks 2..10 are ordered so that i_c = c - 2 (needs: exactly one
    triangle on every triple (0,1,c), and c -> i_c a bijection)."""
    P, K = normalize_dc(perms, reps)            # sigma_01 = reps[K]; SB1/SB2 for b >= 1
    pos = {c: tri_vertex(P, c) for c in range(2, NB)}
    assert sorted(pos.values()) == list(range(9)), "c -> i_c is not a bijection"
    pi = list(range(NB))
    for c in range(2, NB):
        pi[c] = pos[c] + 2
    Q = permute_blocks(P, pi)
    assert Q[(0, 1)] == reps[K] and all(tri_vertex(Q, c) == c - 2 for c in range(2, NB))
    return Q, K
