"""Computational checks of the linear-part (hand) argument for the anti case.
Vertices i = 3r + c  <->  (r, c) in F3^2.  All checks are exhaustive over finite sets."""
import itertools
from pysat.solvers import Solver
from model import AUT9, adj9
import anti2

def vec(i): return (i // 3, i % 3)
def idx(v): return 3 * (v[0] % 3) + (v[1] % 3)
def mat_mul(A, B): return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(2)) % 3 for j in range(2)) for i in range(2))
def apply(M, v): return ((M[0][0] * v[0] + M[0][1] * v[1]) % 3, (M[1][0] * v[0] + M[1][1] * v[1]) % 3)
I2 = ((1, 0), (0, 1))
ALLM = [((a, b), (c, d)) for a, b, c, d in itertools.product(range(3), repeat=4) if (a * d - b * c) % 3]
def inv2(M): return next(N for N in ALLM if mat_mul(M, N) == I2)

def affine(g):
    """(M, t) with g(x) = Mx + t for all x, or None."""
    t = vec(g[0])
    for M in ALLM:
        if all(idx(tuple((apply(M, vec(i))[k] + t[k]) % 3 for k in range(2))) == g[i] for i in range(9)):
            return M, t
    return None

lin_aut = [affine(g) for g in AUT9]
lin_anti = [affine(g) for g in anti2.ANTI]
assert all(x is not None for x in lin_aut + lin_anti), "not all affine"
L_aut = sorted({x[0] for x in lin_aut}); B = sorted({x[0] for x in lin_anti})
pm = lambda x: x in (1, 2)
assert len(L_aut) == 8 and len(B) == 8
assert all(sum(pm(e) for row in M for e in row) == 2 for M in L_aut)      # signed permutation matrices
assert all(all(pm(e) for row in M for e in row) for M in B)                 # all entries +-1
print("all 72 automorphisms and 72 anti-isomorphisms are affine; |lin Aut| = 8 (D8), |B| = 8")
assert all(mat_mul(M, M) != I2 for M in B); print("no M in B has M^2 = I")
assert all(inv2(M) in B for M in B)
refl = [M for M in L_aut if M != I2 and mat_mul(M, M) == I2 and any(apply(M, v) == v for v in itertools.product(range(3), repeat=2) if v != (0, 0))]
print("reflections in D8:", len(refl))
# fixed-point-free automorphisms have linear part I or a reflection
fpf = [g for g in AUT9 if all(g[i] != i for i in range(9))]
assert all(affine(g)[0] in [I2] + refl for g in fpf); print("fpf automorphisms: linear part in {I} u reflections")
# compatibility relation for each reflection R:  M ~ N  iff  exists u,v: M R^u N = R^v
for R in refl:
    Rp = [I2, R]
    rel = {(M, N) for M in B for N in B if any(mat_mul(mat_mul(M, Rp[u]), N) == Rp[v] for u in (0, 1) for v in (0, 1))}
    loops = sum((M, M) in rel for M in B)
    sym = all((N, M) in rel for (M, N) in rel)
    # bipartite K_{4,4}?
    side = {B[0]: 0}; ok = True
    for _ in range(8):
        for (M, N) in rel:
            if M in side and N not in side: side[N] = 1 - side[M]
    ok = len(side) == 8 and all(side[M] != side[N] for (M, N) in rel)
    deg = sorted(sum((M, N) in rel for N in B) for M in B)
    print(f"R={R}: loops {loops}, symmetric {sym}, bipartite {ok}, degrees {deg}, edges {len(rel)//2}")

# Linear-part relaxation of the whole anti case (with fix0): variables A_ac in B for a<c in 0..10,
# A_0b = lin(D) fixed, A_ca = A_ac^-1; for every pair a<b in 1..10 there is R_ab in {none} u refl with
# A_bc^-1 A_ac in {I, R_ab} for all c not in {a,b}.  UNSAT  =>  the anti case is impossible already
# from linear parts (the conclusion of the hand argument).
LD = affine(anti2.D)[0]
NB = 11
pool = [0]
def new():
    pool[0] += 1; return pool[0]
A = {}
for a in range(NB):
    for c in range(a + 1, NB):
        A[(a, c)] = {M: new() for M in B}
def lit(a, c, M):          # literal "A_ac = M" for any a != c
    return A[(a, c)][M] if a < c else A[(c, a)][inv2(M)]
cl = []
for key, d in A.items():
    vs = list(d.values()); cl.append(vs)
    cl += [[-x, -y] for x, y in itertools.combinations(vs, 2)]
for b in range(1, NB):
    cl.append([lit(0, b, LD)])
RCH = [None] + refl
for a in range(1, NB):
    for b in range(a + 1, NB):
        r = {R: new() for R in RCH}
        cl.append(list(r.values()))
        for c in range(NB):
            if c in (a, b): continue
            for Ma in B:
                for Mb in B:
                    q = mat_mul(inv2(Mb), Ma)
                    for R in RCH:
                        allowed = q == I2 or (R is not None and q == R)
                        if not allowed:
                            cl.append([-lit(a, c, Ma), -lit(b, c, Mb), -r[R]])
with Solver(name="cadical195", bootstrap_with=cl) as s:
    print("linear-part relaxation of the anti case (fix0):", "SAT" if s.solve() else "UNSAT",
          f"({pool[0]} vars, {len(cl)} clauses)")
# control: the same relaxation without fix0 on block 0 being special still has the trivial structure?
