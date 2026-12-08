"""Independent, step-by-step computer check of every finite claim used in Sections 3-4 of the
anti-case note.  Nothing is imported from model.py / anti2.py / linear_check.py: Gamma_9, its
automorphisms and anti-isomorphisms are rebuilt here by enumerating all 9! permutations.

Vertices of Gamma_9 are vectors (r, c) in F_3^2, indexed i = 3r + c; two distinct vectors are
adjacent iff they differ in exactly one coordinate.  Each check prints one line, labelled as in
the note.  Any failure raises AssertionError.
"""
import itertools

V = [(r, c) for r in range(3) for c in range(3)]
IDX = {v: i for i, v in enumerate(V)}
def adj(i, j): return i != j and (V[i][0] == V[j][0] or V[i][1] == V[j][1])

# --- 2x2 matrices over F_3 -------------------------------------------------------------------
def mmul(A, B): return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(2)) % 3 for j in range(2)) for i in range(2))
def mvec(M, v): return ((M[0][0] * v[0] + M[0][1] * v[1]) % 3, (M[1][0] * v[0] + M[1][1] * v[1]) % 3)
def det(M): return (M[0][0] * M[1][1] - M[0][1] * M[1][0]) % 3
I2 = ((1, 0), (0, 1))
GL = [((a, b), (c, d)) for a, b, c, d in itertools.product(range(3), repeat=4) if (a * d - b * c) % 3]
def inv(M): return next(N for N in GL if mmul(M, N) == I2)
def minus(A, B): return tuple(tuple((A[i][j] - B[i][j]) % 3 for j in range(2)) for i in range(2))
def invertible(M): return det(M) != 0

def ok(label, cond):
    assert cond, label
    print("ok ", label)

# --- automorphisms and anti-isomorphisms, by brute force over S_9 -----------------------------
EDGES = [(i, j) for i in range(9) for j in range(i + 1, 9)]
AUT, ANTI = [], []
for p in itertools.permutations(range(9)):
    if all(adj(p[i], p[j]) == adj(i, j) for i, j in EDGES): AUT.append(p)
    elif all(adj(p[i], p[j]) != adj(i, j) for i, j in EDGES): ANTI.append(p)
ok("|Aut(Gamma9)| = 72 and there are 72 anti-isomorphisms", len(AUT) == 72 and len(ANTI) == 72)

def affine(p):
    t = V[p[0]]
    for M in GL:
        if all(IDX[tuple((mvec(M, v)[k] + t[k]) % 3 for k in range(2))] == p[i] for i, v in enumerate(V)):
            return M, t
    return None
LA = {p: affine(p) for p in AUT + ANTI}
ok("4.1: every automorphism and anti-isomorphism is affine x -> Mx + t", all(LA[p] is not None for p in LA))
D8 = sorted({LA[p][0] for p in AUT}); BB = sorted({LA[p][0] for p in ANTI})
signed_perm = lambda M: sorted(abs(((e + 1) % 3) - 1) for row in M for e in row) == [0, 0, 1, 1]
ok("4.1: linear parts of Aut = 8 signed permutation matrices (D8)", len(D8) == 8 and all(signed_perm(M) for M in D8))
ok("4.1: linear parts of anti-isos = the 8 invertible matrices with all entries +-1 (B)",
   BB == sorted(M for M in GL if all(e != 0 for row in M for e in row)) and len(BB) == 8)
ok("4.1: each (M, t), M in D8, t in F3^2, is an automorphism (72 = 8*9)",
   len({LA[p] for p in AUT}) == 72)

# --- Section 3 ---------------------------------------------------------------------------------
A = [[1 if adj(i, j) else 0 for j in range(9)] for i in range(9)]
def P(p): return [[1 if p[i] == j else 0 for j in range(9)] for i in range(9)]
def matmul(X, Y): return [[sum(X[i][k] * Y[k][j] for k in range(9)) for j in range(9)] for i in range(9)]
def compose(p, q): return tuple(p[q[i]] for i in range(9))          # (p o q)(i) = p(q(i))
def pinv(p):
    r = [0] * 9
    for i, j in enumerate(p): r[j] = i
    return tuple(r)
ok("Lemma 3.1: P + AP + PA = J for every anti-isomorphism",
   all(all(P(p)[i][j] + matmul(A, P(p))[i][j] + matmul(P(p), A)[i][j] == 1 for i in range(9) for j in range(9)) for p in ANTI))
ok("Cor 3.2: sigma_cb o sigma_ac (two anti-isos) is an automorphism",
   all(compose(q, p) in set(AUT) for p in ANTI for q in ANTI))
D = ANTI[0]
ok("Lemma 3.3: phi_b = D o sigma_0b^-1 is an automorphism for every anti sigma_0b",
   all(compose(D, pinv(s)) in set(AUT) for s in ANTI))
ok("Lemma 3.3: phi o sigma o psi^-1 is anti for phi, psi in Aut, sigma anti",
   all(compose(compose(f, s), pinv(g)) in set(ANTI) for f in AUT for g in AUT for s in ANTI))

# --- (F1)-(F4) --------------------------------------------------------------------------------
ok("(F1): no M in B has M^2 = I", all(mmul(M, M) != I2 for M in BB))
REFL = [M for M in D8 if M != I2 and mmul(M, M) == I2 and not invertible(minus(I2, M))]
ok("(F2): D8 has exactly 4 reflections: diag(1,-1), diag(-1,1), [[0,1],[1,0]], [[0,2],[2,0]]",
   sorted(REFL) == sorted([((1, 0), (0, 2)), ((2, 0), (0, 1)), ((0, 1), (1, 0)), ((0, 2), (2, 0))]))
ok("(F2): product of two distinct reflections is R != I with I - R invertible",
   all(mmul(R1, R2) != I2 and invertible(minus(I2, mmul(R1, R2))) for R1 in REFL for R2 in REFL if R1 != R2))
ok("(F3): if I - M invertible then x -> Mx + t has a fixed point (all M in GL, all t)",
   all(any(tuple((mvec(M, v)[k] + t[k]) % 3 for k in range(2)) == v for v in V)
       for M in GL if invertible(minus(I2, M)) for t in V))
ok("(F3): elements of D8 with I - M singular are exactly I and the 4 reflections",
   sorted(M for M in D8 if not invertible(minus(I2, M))) == sorted([I2] + REFL))
ok("(F3): fixed-point-free automorphisms have linear part I or a reflection",
   all(LA[p][0] in [I2] + REFL for p in AUT if all(p[i] != i for i in range(9))))
ok("(F3)/Rem 3.4: I - M invertible for all M in B, and every anti-iso has exactly one fixed point",
   all(invertible(minus(I2, M)) for M in BB) and all(sum(p[i] == i for i in range(9)) == 1 for p in ANTI))
for R in REFL:
    Rp = [I2, R]
    rel = {(M, N) for M in BB for N in BB
           if any(mmul(mmul(M, Rp[u]), N) == Rp[v] for u in (0, 1) for v in (0, 1))}
    sym = all((N, M) in rel for (M, N) in rel)
    loops = any((M, M) in rel for M in BB)
    # complete bipartite K_{4,4}: two sides of size 4, every cross pair related, no inside pair
    side0 = [M for M in BB if (BB[0], M) not in rel]
    side1 = [M for M in BB if (BB[0], M) in rel]
    k44 = (len(side0) == 4 and len(side1) == 4 and BB[0] in side0
           and all((M, N) in rel for M in side0 for N in side1)
           and not any((M, N) in rel for S in (side0, side1) for M in S for N in S))
    ok(f"(F4): R={R}: relation symmetric, loop-free, complete bipartite K4,4", sym and not loops and k44)

# --- Step 1: the 13 sharply transitive 9-subsets of Aut containing id -------------------------
ID = tuple(range(9))
others = [g for g in AUT if g != ID]
def sharp(S): return all(sum(g[i] == j for g in S) == 1 for i in range(9) for j in range(9))
# extend greedily: a sharply transitive set containing id has its other 8 elements fixed-point-free
# and mapping 0 to the 8 different nonzero vertices; enumerate by the image of 0.
fpf = [g for g in others if all(g[i] != i for i in range(9))]
by0 = {j: [g for g in fpf if g[0] == j] for j in range(1, 9)}
ST = []
def extend(chosen, j):
    if j == 9:
        S = [ID] + chosen
        if sharp(S): ST.append(S)
        return
    for g in by0[j]:
        if all(all(g[i] != h[i] for i in range(9)) for h in chosen):
            extend(chosen + [g], j + 1)
extend([], 1)
ok("Step 1 (data): exactly 13 sharply transitive 9-subsets of Aut contain id", len(ST) == 13)
def lin_ok(S):
    L = {LA[g][0] for g in S} - {I2}
    return len(L) <= 1 and L <= set(REFL)
ok("Step 1: in each of them all linear parts lie in {I, R} for one reflection R", all(lin_ok(S) for S in ST))
ok("Step 1 (premise): tau^-1 tau' is fixed-point-free for distinct tau, tau' in such a set",
   all(all(compose(pinv(t), u)[i] != i for i in range(9)) for S in ST for t in S for u in S if t != u))

# --- Step 2 -------------------------------------------------------------------------------------
def quot_ok(M, N): return mmul(inv(N), M) in [I2] + REFL      # N^-1 M is I or a reflection
best = max((S for k in range(1, 9) for S in itertools.combinations(BB, k)
            if all(quot_ok(M, N) for M in S for N in S)), key=len)
ok("Step 2: a set of elements of B whose pairwise quotients are I or reflections has size <= 2",
   len(best) == 2)
ok("Step 2: two values M, N of a column differ by a reflection: N = M R, and N^-1 M = M^-1 N = R",
   all(mmul(inv(N), M) == mmul(inv(M), N) for M in BB for N in BB if M != N and quot_ok(M, N)))
ok("Step 2: no three elements of B are pairwise inverse (so at most two constant columns)",
   not any(inv(X) == Y and inv(X) == Z and inv(Y) == Z
           for X, Y, Z in itertools.permutations(BB, 3)))

# --- Step 3: cuts and counting -----------------------------------------------------------------
def cuts(n):
    for mask in range(1, 2 ** (n - 1)):
        yield {(u, v) for u in range(n) for v in range(u + 1, n) if ((mask >> u) & 1) != ((mask >> v) & 1)}
ok("Step 3: two non-empty cuts of K_n share an edge (n = 2..8)",
   all(c1 & c2 for n in range(2, 9) for c1 in cuts(n) for c2 in cuts(n)))
def partitions(m, maxpart=None):
    if m == 0: yield []; return
    for k in range(min(m, maxpart or m), 0, -1):
        for rest in partitions(m - k, k): yield [k] + rest
def cross(p): return (sum(p) ** 2 - sum(x * x for x in p)) // 2
for m in (8, 9, 10):
    two = [p for p in partitions(m) if len(p) == 2 and min(p) >= 2]
    three = [p for p in partitions(m) if len(p) >= 3]
    ok(f"Step 3: m={m}: two classes, both of size >= 2, give > m cross pairs", all(cross(p) > m for p in two))
    ok(f"Step 3: m={m}: >= 3 classes give >= 2m-3 > m cross pairs", all(cross(p) >= 2 * m - 3 > m for p in three))

# --- Step 4 --------------------------------------------------------------------------------------
for R in REFL:
    Rp = [I2, R]
    rel = lambda M, N: any(mmul(mmul(M, Rp[u]), N) == Rp[v] for u in (0, 1) for v in (0, 1))
    clique = max(k for k in range(1, 9) for S in itertools.combinations(BB, k)
                 if all(rel(M, N) for M, N in itertools.combinations(S, 2)))
    ok(f"Step 4: R={R}: largest set of pairwise related elements of B has size 2 (< 10)", clique == 2)
print("all checks passed")
