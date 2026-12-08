"""Differential tests: the model formula vs. a direct common-neighbour count."""
import itertools, random, sys
from model import *


def test_srg_checker():
    g9 = [set(N9[i]) for i in range(9)]
    assert is_srg(g9, 4, 1, 2), "Gamma9 should be srg(9,4,1,2)"
    # Petersen graph srg(10,3,0,1): Kneser K(5,2)
    vs = list(itertools.combinations(range(5), 2))
    pet = [set(j for j, w in enumerate(vs) if not set(v) & set(w)) for v in vs]
    assert is_srg(pet, 3, 0, 1)
    assert not is_srg(pet, 3, 1, 1)
    c6 = [{(i - 1) % 6, (i + 1) % 6} for i in range(6)]
    assert not is_srg(c6, 2, 0, 1)   # C6 is not strongly regular
    assert len(AUT9) == 72
    for g in AUT9:
        assert all(adj9(g[i], g[j]) == adj9(i, j) for i in range(9) for j in range(9))
    print("srg checker / Aut(Gamma9): ok")


def test_formula(rng, trials):
    for t in range(trials):
        P = random_perms(rng)
        adj = graph(P)
        assert all(len(s) == 14 for s in adj)
        for u in range(99):
            for v in range(u + 1, 99):
                direct = len(adj[u] & adj[v]) + (1 if v in adj[u] else 0)
                a, i = divmod(u, 9)
                b, j = divmod(v, 9)
                if a == b:
                    assert direct == 2, ("in-block pair not automatic", u, v)
                else:
                    assert lhs(P, a, b, i, j) == direct, ("formula mismatch", u, v)
        # rainbow triangles vs. direct triangle count
        for (a, b, c) in TRIPLES:
            direct = 0
            for i in range(9):
                for j in range(9):
                    for w in range(9):
                        x, y, z = 9 * a + i, 9 * b + j, 9 * c + w
                        if y in adj[x] and z in adj[y] and z in adj[x]:
                            direct += 1
            assert triangles(P, a, b, c) == direct
    print(f"formula vs direct counts: ok on {trials} random assignments")


def test_symmetry(rng, trials):
    for t in range(trials):
        P = random_perms(rng)
        Q = normalize(P)
        assert sb_holds(Q)
        # Q must describe an isomorphic graph: compare invariant multisets
        def inv(R):
            adj = graph(R)
            m = sorted(len(adj[u] & adj[v]) + (v in adj[u]) for u in range(99) for v in range(u + 1, 99))
            tri = sorted(triangles(R, *T) for T in TRIPLES)
            return m, tri
        assert inv(P) == inv(Q)
        # and an explicit isomorphism check via random relabel/permutation round trip
        b = rng.randrange(NB)
        g = rng.choice(AUT9)
        R = relabel(P, b, g)
        assert inv(R) == inv(P)
    print(f"normalization keeps invariants and satisfies SB1-SB3: ok on {trials}")


def test_anti_implies_otpt(rng, trials):
    anti = [g for g in itertools.permutations(range(9))
            if all(adj9(g[i], g[j]) != adj9(i, j) for i in range(9) for j in range(9) if i != j)]
    assert len(anti) == 72, len(anti)
    for t in range(trials):
        P = {pr: rng.choice(anti) for pr in PAIRS}
        assert all(triangles(P, *T) == 1 for T in TRIPLES)
    print(f"anti-isomorphic matchings => one triangle per triple: ok on {trials}")
    return anti


if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    test_srg_checker()
    test_formula(rng, 20)
    test_symmetry(rng, 20)
    test_anti_implies_otpt(rng, 200)
