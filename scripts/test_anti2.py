"""Tests for anti2.py.
T1  P + AP + PA = J for every anti-isomorphism (and for no automorphism).
T2  model count (encode/MODEL.md) = 1 + y-count, on random anti assignments, for every cross pair.
T3  planted: targets = y-counts of a random anti assignment (fix0-normalized); the planted
    assignment extends to a model; models decode to anti matchings with the same y-counts.
T4  verdict cross-check against the v2 encoding (encode.py, anti clauses): most pairs fixed to the
    planted values, one target cell perturbed by +-1 in both encodings; SAT/UNSAT must agree.
"""
import itertools, random, sys
from pysat.solvers import Solver
import anti2, encode
from encode import Enc, xvar, pair_terms2
from model import *

A = [[int(adj9(i, j)) for j in range(9)] for i in range(9)]


def t1():
    def ok(g):
        P = [[int(g[i] == j) for j in range(9)] for i in range(9)]
        AP = [[sum(A[i][k] * P[k][j] for k in range(9)) for j in range(9)] for i in range(9)]
        PA = [[sum(P[i][k] * A[k][j] for k in range(9)) for j in range(9)] for i in range(9)]
        return all(P[i][j] + AP[i][j] + PA[i][j] == 1 for i in range(9) for j in range(9))
    assert all(ok(g) for g in anti2.ANTI) and not any(ok(g) for g in AUT9)
    print("T1 ok")


def t2(rng, n):
    for _ in range(n):
        P = anti2.random_anti(rng)
        for (a, b) in PAIRS:
            for i in range(9):
                for j in range(9):
                    assert lhs(P, a, b, i, j) == 1 + anti2.ycount(P, a, b, i, j)
    print(f"T2 ok on {n} random anti assignments")


def x_assum(P, pairs=PAIRS):
    return [(xvar(a, b, i, j) if P[(a, b)][i] == j else -xvar(a, b, i, j))
            for (a, b) in pairs for i in range(9) for j in range(9)]


def t3(rng, n, fix0):
    for _ in range(n):
        P = anti2.random_anti(rng)
        if fix0:
            P = anti2.normalize_fix0(P)
        tg = {(a, b, i, j): anti2.ycount(P, a, b, i, j) for (a, b) in PAIRS for i in range(9) for j in range(9)}
        E, sel = anti2.build(fix0=fix0, ytperm=False, targets=tg)
        with Solver(name="cadical195", bootstrap_with=E.cnf.clauses) as s:
            assert s.solve(assumptions=x_assum(P)), "planted rejected"
            assert s.solve()
            Q = anti2.decode(s.get_model())
        assert all(Q[pr] in anti2.ANTI for pr in PAIRS)
        assert all(anti2.ycount(Q, *k) == v for k, v in tg.items())
        if fix0:
            assert all(Q[(0, b)] == anti2.D for b in range(1, NB))
    print(f"T3 ok on {n} planted instances (fix0={fix0})")


def v2_anti(P, targets_lhs, fixed):
    E = Enc("seqcounter")
    for (a, b) in PAIRS:
        for i in range(9):
            E.exactly([xvar(a, b, i, j) for j in range(9)], 1)
            E.exactly([xvar(a, b, j, i) for j in range(9)], 1)
            for j in range(9):
                E.exactly(pair_terms2(E, a, b, i, j), targets_lhs[(a, b, i, j)])
        for i, i2 in itertools.combinations(range(9), 2):
            for j in range(9):
                for j2 in range(9):
                    if j != j2 and adj9(i, i2) == adj9(j, j2):
                        E.cnf.append([-xvar(a, b, i, j), -xvar(a, b, i2, j2)])
    for (a, b) in fixed:
        for i in range(9):
            E.cnf.append([xvar(a, b, i, P[(a, b)][i])])
    return E


def t4(rng, n, nfree):
    agree = {True: 0, False: 0}
    for _ in range(n):
        P = anti2.random_anti(rng)
        free = rng.sample(PAIRS, nfree)
        fixed = [pr for pr in PAIRS if pr not in free]
        yc = {(a, b, i, j): anti2.ycount(P, a, b, i, j) for (a, b) in PAIRS for i in range(9) for j in range(9)}
        cell = rng.choice([k for k in yc if (k[0], k[1]) in free])
        delta = rng.choice([-1, 1]) if yc[cell] > 0 else 1
        yc2 = dict(yc); yc2[cell] += delta
        lhs2 = {k: v + 1 for k, v in yc2.items()}
        E1, _ = anti2.build(planted=P, fixed_pairs=fixed, targets=yc2)
        E2 = v2_anti(P, lhs2, fixed)
        with Solver(name="cadical195", bootstrap_with=E1.cnf.clauses) as s1:
            r1 = s1.solve()
        with Solver(name="cadical195", bootstrap_with=E2.cnf.clauses) as s2:
            r2 = s2.solve()
        assert r1 == r2, ("verdict mismatch", cell, delta, r1, r2)
        agree[r1] += 1
    print(f"T4 ok: {n} perturbed instances agree (SAT {agree[True]}, UNSAT {agree[False]})")


def t4b(rng, n, nfree):
    """Same as t4 with more free pairs; also unperturbed controls (must be SAT in both)."""
    res = []
    for k in range(n):
        P = anti2.random_anti(rng)
        free = rng.sample(PAIRS, nfree)
        fixed = [pr for pr in PAIRS if pr not in free]
        yc = {(a, b, i, j): anti2.ycount(P, a, b, i, j) for (a, b) in PAIRS for i in range(9) for j in range(9)}
        yc2 = dict(yc)
        if k % 2:
            cell = rng.choice([c for c in yc if (c[0], c[1]) in free and yc[c] > 0])
            yc2[cell] -= 1
            cell2 = rng.choice([c for c in yc if (c[0], c[1]) in free and c[:2] == cell[:2] and c != cell])
            yc2[cell2] += 1          # keep the total of the pair unchanged
        E1, _ = anti2.build(planted=P, fixed_pairs=fixed, targets=yc2)
        E2 = v2_anti(P, {c: v + 1 for c, v in yc2.items()}, fixed)
        with Solver(name="cadical195", bootstrap_with=E1.cnf.clauses) as s1:
            r1 = s1.solve()
        with Solver(name="cadical195", bootstrap_with=E2.cnf.clauses) as s2:
            r2 = s2.solve()
        assert r1 == r2, ("verdict mismatch", k, r1, r2)
        res.append(("perturbed" if k % 2 else "control", r1))
    print("T4b ok:", res)


def t5(rng, n):
    """Planted test for fix0 + SB_ord: anti assignments built so that c -> sigma_c1(0) is a bijection,
    normalized (fix0 first, then block order), must extend to a model of the encoding with SB_ord."""
    for _ in range(n):
        while True:
            P = anti2.normalize_fix0(anti2.random_anti(rng))
            vals = rng.sample(range(9), 9)
            for k, c in enumerate(range(2, NB)):      # force sigma_1c(vals[k]) = 0
                P[(1, c)] = rng.choice([g for g in anti2.ANTI if g[vals[k]] == 0])
            break
        Q = anti2.normalize_ord(P)
        inv = lambda R: sorted(anti2.ycount(R, a, b, i, j) for (a, b) in PAIRS for i in range(9) for j in range(9))
        assert inv(P) == inv(Q)
        tg = {(a, b, i, j): anti2.ycount(Q, a, b, i, j) for (a, b) in PAIRS for i in range(9) for j in range(9)}
        E, _ = anti2.build(fix0=True, ord_=True, targets=tg)
        with Solver(name="cadical195", bootstrap_with=E.cnf.clauses) as s:
            assert s.solve(assumptions=x_assum(Q)), "normalized planted rejected by SB_ord"
    print(f"T5 ok on {n} planted instances (fix0 + SB_ord)")


if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    t1()
    t2(rng, 5)
    t3(rng, 3, False)
    t3(rng, 3, True)
    t4(rng, 12, 3)
    t4b(rng, 8, 12)
    t5(rng, 4)
