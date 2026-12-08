"""Algebraic encoding of Baker's anti case (arXiv:2610.22299 §3.5.5).

Every matching sigma_ab is an anti-isomorphism of Gamma9 (72 choices). For such P = P(sigma_ab),
P + A P + P A = J (checked in test_anti2.py), so the in-block terms of the srg constraint always
sum to 1 and the constraint becomes

    for every pair a < b and every (i, j):   sum_{c not in {a,b}} [sigma_ac(i) = sigma_bc(j)] = 1,

i.e. the 9 maps sigma_cb o sigma_ac (c != a, b) form a sharply transitive set.

Variables: selectors s_ab(g), g in ANTI (exactly one per pair); x_ab(i,j) = OR of the 8
selectors with g(i) = j (same ids as encode.xvar); y-variables as in encode.ylit.
fix0: sigma_0b = D for all b (sound: the anti-isomorphisms are the coset Aut(Gamma9) o D).

python3 anti2.py OUT.cnf [--fix0] [--ytperm] [--planted SEED] [--free K]
"""
import argparse, itertools, json, random
from pysat.card import CardEnc, EncType
import encode
from encode import Enc, xvar, ylit, NX
from model import *

ANTI = [g for g in itertools.permutations(range(9))
        if all(adj9(g[i], g[j]) != adj9(i, j) for i in range(9) for j in range(9) if i != j)]
D = tuple(encode.ANTI_REP)
assert len(ANTI) == 72 and D in ANTI


def ycount(P, a, b, i, j):
    return sum(1 for c in range(NB) if c not in (a, b) and sig(P, a, c, i) == sig(P, b, c, j))


def random_anti(rng):
    return {pr: rng.choice(ANTI) for pr in PAIRS}


def normalize_fix0(P):
    for b in range(1, NB):
        s = P[(0, b)]
        sinv = [0] * 9
        for i in range(9):
            sinv[s[i]] = i
        phi = tuple(D[sinv[k]] for k in range(9))
        assert phi in AUT9
        P = relabel(P, b, phi)
        assert P[(0, b)] == D
    return P


def normalize_ord(P):
    """Permute blocks 2..10 so that sigma_c1(0) = c - 2 (needs fix0 and distinct values)."""
    v = {c: P[(1, c)].index(0) for c in range(2, NB)}       # sigma_c1(0) = sigma_1c^-1(0)
    assert sorted(v.values()) == list(range(9)), "values not distinct"
    pi = list(range(NB))
    for c in range(2, NB):
        pi[c] = v[c] + 2
    Q = permute_blocks(P, pi)
    assert all(Q[(0, b)] == D for b in range(1, NB))
    return Q


def build(fix0=False, ytperm=False, planted=None, fixed_pairs=(), targets=None, ord_=False):
    """targets: optional dict (a,b,i,j) -> k overriding the y-count target (default 1)."""
    E = Enc("seqcounter")
    sel = {}
    for (a, b) in PAIRS:
        for t, g in enumerate(ANTI):
            E.top += 1
            sel[(a, b, t)] = E.top
        E.exactly([sel[(a, b, t)] for t in range(72)], 1)
        for i in range(9):
            for j in range(9):
                gs = [sel[(a, b, t)] for t, g in enumerate(ANTI) if g[i] == j]
                E.cnf.append([-xvar(a, b, i, j)] + gs)          # x -> some selector
                for s in gs:
                    E.cnf.append([-s, xvar(a, b, i, j)])        # selector -> x
    for (a, b) in PAIRS:
        for i in range(9):
            for j in range(9):
                ys = [ylit(E, a, b, c, i, j) for c in range(NB) if c not in (a, b)]
                k = 1 if targets is None else targets[(a, b, i, j)]
                E.exactly(ys, k)
    if ytperm:          # redundant: each y_{ab,c} is a permutation matrix (tau_c = sigma_cb o sigma_ac)
        for (a, b) in PAIRS:
            for c in range(NB):
                if c in (a, b):
                    continue
                for i in range(9):
                    E.exactly([ylit(E, a, b, c, i, j) for j in range(9)], 1)
                    E.exactly([ylit(E, a, b, c, j, i) for j in range(9)], 1)
    if fix0:
        td = ANTI.index(D)
        for b in range(1, NB):
            E.cnf.append([sel[(0, b, td)]])
    if ord_:
        # SB_ord (needs fix0): the srg constraint of pair (0,1) makes c -> sigma_c1(0) a bijection
        # {2..10} -> {0..8}; permuting blocks 2..10 (which keeps sigma_0b = D) gives sigma_c1(0) = c-2.
        assert fix0
        for c in range(2, NB):
            E.cnf.append([xvar(1, c, c - 2, 0)])
    for (a, b) in fixed_pairs:
        E.cnf.append([sel[(a, b, ANTI.index(planted[(a, b)]))]])
    return E, sel


def decode(model_lits):
    return encode.decode(model_lits)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("out")
    ap.add_argument("--fix0", action="store_true")
    ap.add_argument("--ytperm", action="store_true")
    ap.add_argument("--ord", action="store_true")
    args = ap.parse_args()
    E, sel = build(fix0=args.fix0, ytperm=args.ytperm, ord_=args.ord)
    E.cnf.nv = E.top
    E.cnf.to_file(args.out)
    print(json.dumps({"vars": E.top, "clauses": len(E.cnf.clauses), "fix0": args.fix0,
                      "ytperm": args.ytperm, "ord": args.ord}))
