"""CNF encoder for the 11 x Gamma9 model (see MODEL.md).

python3 encode.py OUT.cnf [--otpt] [--iso | --anti] [--sb] [--card seqcounter|totalizer|sortnetwrk]
                          [--planted SEED] [--cube LITS]
"""
import argparse, itertools, json, random
from pysat.card import CardEnc, EncType
from pysat.formula import CNF
from model import *

PIDX = {pr: t for t, pr in enumerate(PAIRS)}
ANTI_REP = [0, 4, 8, 5, 6, 1, 7, 2, 3]   # dcosets.json class 89 (the anti-isomorphisms)


def xvar(a, b, i, j):
    """Variable for sigma_ab(i) = j, a < b (1-based DIMACS ids 1..4455)."""
    return 1 + 81 * PIDX[(a, b)] + 9 * i + j


def siglit(a, c, i, w):
    """Literal for sigma_ac(i) = w (a != c)."""
    return xvar(a, c, i, w) if a < c else xvar(c, a, w, i)


NX = 81 * len(PAIRS)


class Enc:
    def __init__(self, card):
        self.cnf = CNF()
        self.top = NX
        self.card = {"seqcounter": EncType.seqcounter, "totalizer": EncType.totalizer,
                     "sortnetwrk": EncType.sortnetwrk, "cardnetwrk": EncType.cardnetwrk,
                     "kmtotalizer": EncType.kmtotalizer}[card]
        self.gates = {}

    def AND(self, *lits):
        key = tuple(sorted(lits))
        if key in self.gates:
            return self.gates[key]
        self.top += 1
        g = self.top
        for l in lits:
            self.cnf.append([-g, l])
        self.cnf.append([g] + [-l for l in lits])
        self.gates[key] = g
        return g

    def exactly(self, lits, k):
        assert len(set(abs(l) for l in lits)) == len(lits)
        if k < 0 or k > len(lits):
            self.cnf.append([])          # trivially unsatisfiable
            return
        if k == 0:
            for l in lits:
                self.cnf.append([-l])
            return
        enc = EncType.pairwise if k == 1 and len(lits) <= 12 else self.card
        c = CardEnc.equals(lits=lits, bound=k, top_id=self.top, encoding=enc)
        self.top = max(self.top, c.nv)
        self.cnf.extend(c.clauses)


def pair_terms(E, a, b, i, j):
    terms = [xvar(a, b, i, j)]
    terms += [xvar(a, b, x, j) for x in N9[i]]
    terms += [xvar(a, b, i, y) for y in N9[j]]
    for c in range(NB):
        if c in (a, b):
            continue
        for w in range(9):
            terms.append(E.AND(siglit(a, c, i, w), siglit(b, c, j, w)))
    return terms


def triangle_terms(E, a, b, c):
    out = []
    for i in range(9):
        for j in range(9):
            for w in range(9):
                g = E.AND(siglit(a, c, i, w), siglit(b, c, j, w))
                out.append(E.AND(xvar(a, b, i, j), g))
    return out


# ---------------------------------------------------------------- v2 (compact) encoding
def ylit(E, a, b, c, i, j):
    """y <-> sigma_ac(i) = sigma_bc(j)  (common neighbour of (a,i),(b,j) in block c), a < b."""
    key = ("y", a, b, c, i, j)
    if key in E.gates:
        return E.gates[key]
    E.top += 1
    y = E.top
    for w in range(9):
        s1, s2 = siglit(a, c, i, w), siglit(b, c, j, w)
        E.cnf.append([-s1, -s2, y])      # both map to w  ->  y
        E.cnf.append([-y, -s1, s2])      # y and sigma_ac(i) = w  ->  sigma_bc(j) = w
    E.gates[key] = y
    return y


def pair_terms2(E, a, b, i, j):
    terms = [xvar(a, b, i, j)]
    terms += [xvar(a, b, x, j) for x in N9[i]]
    terms += [xvar(a, b, i, y) for y in N9[j]]
    terms += [ylit(E, a, b, c, i, j) for c in range(NB) if c not in (a, b)]
    return terms


def triangle_terms2(E, a, b, c):
    return [E.AND(xvar(a, b, i, j), ylit(E, a, b, c, i, j)) for i in range(9) for j in range(9)]


# ------------------------------------------------- 1-factorization view of OTPT (redundant constraints)
def zlit(E, a, i, b, c):
    """z <-> there is a rainbow triangle through (a,i) on blocks {a,b,c} (i.e. through the edge
    (a,i)-(b,sigma_ab(i)) with third vertex in H_c).  Symmetric in b, c."""
    b, c = min(b, c), max(b, c)
    key = ("z", a, i, b, c)
    if key in E.gates:
        return E.gates[key]
    terms = []
    for j in range(9):
        Y = ylit(E, a, b, c, i, j) if a < b else ylit(E, b, a, c, j, i)   # sigma_ac(i) = sigma_bc(j)
        terms.append(E.AND(siglit(a, b, i, j), Y))
    E.top += 1
    z = E.top
    for t in terms:
        E.cnf.append([-t, z])
    E.cnf.append([-z] + terms)
    E.gates[key] = z
    return z


def f1_count(P, a, i, b):
    j = sig(P, a, b, i)
    return sum(1 for c in range(NB) if c not in (a, b) and sig(P, b, c, j) == sig(P, a, c, i))


def add_zfac(E, planted):
    """F1: for each (a,i,b): exactly one c with a triangle through (a,i),(b,sigma_ab(i)) in H_c (lambda=1).
    F2: for each a and pair {b,c}: exactly one i in H_a on the triangle of {a,b,c} (OTPT).
    Under OTPT the 9 matchings {b,c} at (a,i) form a 1-factorization of K_10 (one per block a)."""
    for a in range(NB):
        others = [x for x in range(NB) if x != a]
        for i in range(9):
            for b in others:
                lits = [zlit(E, a, i, b, c) for c in others if c != b]
                E.exactly(lits, 1 if planted is None else f1_count(planted, a, i, b))
        for b, c in itertools.combinations(others, 2):
            lits = [zlit(E, a, i, b, c) for i in range(9)]
            E.exactly(lits, 1 if planted is None else triangles(planted, *sorted((a, b, c))))


def otpt_planted(rng):
    """Random assignment with exactly one triangle on each triple (0,1,c), c -> i_c a bijection."""
    P = random_perms(rng)
    ic = rng.sample(range(9), 9)
    for k, c in enumerate(range(2, NB)):
        i0 = ic[k]
        while True:                                   # kappa: exactly one fixed point, at i0
            kap = rng.sample(range(9), 9)
            if all((kap[i] == i) == (i == i0) for i in range(9)):
                break
        s01, s0c = P[(0, 1)], P[(0, c)]
        s01inv = [0] * 9
        for i in range(9):
            s01inv[s01[i]] = i
        # sigma_1c = sigma_0c o kappa o sigma_01^-1
        P[(1, c)] = tuple(s0c[kap[s01inv[m]]] for m in range(9))
        assert tri_vertex(P, c) == i0
    return P


def build(args):
    E = Enc(args.card)
    planted = None
    if args.planted is not None:
        planted = random_perms(random.Random(args.planted))
        if getattr(args, "dc", None) is not None and getattr(args, "sbotpt", False):
            planted = otpt_planted(random.Random(args.planted))
            planted, K = normalize_dc_otpt(planted, load_dc())
            args.dc = K
        elif getattr(args, "dc", None) is not None:
            planted, K = normalize_dc(planted, load_dc())
            args.dc = K
        elif getattr(args, "fix0", False):
            raise SystemExit("planted with --fix0: use test_fix0.py")
        elif args.sb:
            planted = normalize(planted)
    # permutations
    for (a, b) in PAIRS:
        for i in range(9):
            E.exactly([xvar(a, b, i, j) for j in range(9)], 1)
            E.exactly([xvar(a, b, j, i) for j in range(9)], 1)
    # srg conditions: one exact constraint per cross pair
    for (a, b) in PAIRS:
        for i in range(9):
            for j in range(9):
                k = 2 if planted is None else lhs(planted, a, b, i, j)
                pt = pair_terms2 if args.enc == 'v2' else pair_terms
                E.exactly(pt(E, a, b, i, j), k)
    if args.otpt:
        for (a, b, c) in TRIPLES:
            k = 1 if planted is None else triangles(planted, a, b, c)
            tt = triangle_terms2 if args.enc == 'v2' else triangle_terms
            E.exactly(tt(E, a, b, c), k)
    if getattr(args, "zfac", False):
        assert args.otpt and args.enc == "v2"
        add_zfac(E, planted)
    if getattr(args, "fac0", None):
        # Factorization split (OTPT). Under OTPT the rainbow triangles through the 9 vertices of
        # H_0 give a 1-factorization of K10 on the blocks 1..10, labelled by the vertices of H_0.
        # Blocks 1..10 may be permuted freely, so the *unlabelled* factorization can be assumed to
        # be the given one (one cube per isomorphism class). Labels are vertices of H_0: only
        # Aut(Gamma9) may act on them (phi_0). phi_0 is vertex-transitive and the stabilizer of 0
        # is transitive on N(0) and on the non-neighbours of 0, so WLOG factor 0 has label 0 and
        # factor 1 has label 1 or 4. Then phi_b (b >= 1) gives SB1/SB2 for every b >= 1.
        # Not combinable with SB3, SB-OTPT or --dc (those use block permutations / phi_0, phi_1).
        assert args.otpt and getattr(args, "zfac", False) and not args.sb
        assert getattr(args, "dc", None) is None and not getattr(args, "fix0", False)
        F = json.loads(open(args.fac0).read()) if not args.fac0.startswith("[") else json.loads(args.fac0)
        if isinstance(F, dict):
            F = F["factors"]
        assert len(F) == 9 and len({tuple(sorted(e)) for f in F for e in f}) == 45
        for f in F:
            p0 = f[0]
            for q in f[1:]:
                for i in range(9):
                    z1, z2 = zlit(E, 0, i, *p0), zlit(E, 0, i, *q)
                    E.cnf.append([-z1, z2]); E.cnf.append([z1, -z2])
        E.cnf.append([zlit(E, 0, 0, *F[0][0])])
        E.cnf.append([zlit(E, 0, 1, *F[1][0]), zlit(E, 0, 4, *F[1][0])])
        for b in range(1, NB):
            E.cnf.append([xvar(0, b, 0, 0)])
            E.cnf.append([xvar(0, b, 1, 1), xvar(0, b, 1, 4)])
    if args.iso or args.anti:
        for (a, b) in PAIRS:
            for i, i2 in itertools.combinations(range(9), 2):
                for j in range(9):
                    for j2 in range(9):
                        if j == j2:
                            continue
                        same = adj9(i, i2) == adj9(j, j2)
                        if (args.iso and not same) or (args.anti and same):
                            E.cnf.append([-xvar(a, b, i, j), -xvar(a, b, i2, j2)])
    if getattr(args, "fix0", False):
        # iso: every sigma_0b in Aut = Aut o id;  anti: every sigma_0b in Aut o D (D = anti class rep).
        # Relabelling block b by phi_b = F o sigma_0b^-1 in Aut makes sigma_0b = F for all b >= 1.
        assert args.iso or args.anti
        F = list(range(9)) if args.iso else ANTI_REP
        for b in range(1, NB):
            for i in range(9):
                E.cnf.append([xvar(0, b, i, F[i])])
    elif getattr(args, "dc", None) is not None:
        D = load_dc()[args.dc]
        for i in range(9):
            E.cnf.append([xvar(0, 1, i, D[i])])
        for b in range(2, NB):
            E.cnf.append([xvar(0, b, 0, 0)])
            E.cnf.append([xvar(0, b, 1, 1), xvar(0, b, 1, 4)])
        if getattr(args, "sbotpt", False):
            # SB-OTPT (replaces SB3): with OTPT, the 9 edges (0,i)-(1,D(i)) each lie in exactly one
            # triangle, whose third block c is unique, and each triple (0,1,c) has one triangle, so
            # c -> i_c is a bijection; ordering blocks 2..10 gives i_c = c - 2, i.e.
            # sigma_0c(c-2) = sigma_1c(D(c-2)).
            assert args.otpt
            for c in range(2, NB):
                E.cnf.append([ylit(E, 0, 1, c, c - 2, D[c - 2])])
        else:
            for b in range(2, NB - 1):
                E.cnf.append([-xvar(0, b + 1, 1, 1), xvar(0, b, 1, 1)])
    elif args.sb:
        for b in range(1, NB):
            E.cnf.append([xvar(0, b, 0, 0)])                      # SB1
            E.cnf.append([xvar(0, b, 1, 1), xvar(0, b, 1, 4)])    # SB2
        for b in range(1, NB - 1):
            E.cnf.append([-xvar(0, b + 1, 1, 1), xvar(0, b, 1, 1)])  # SB3
    if args.cube:
        for l in args.cube.split(","):
            if l:
                E.cnf.append([int(l)])
    return E, planted


def decode(model_lits):
    s = set(l for l in model_lits if l > 0)
    P = {}
    for (a, b) in PAIRS:
        p = []
        for i in range(9):
            js = [j for j in range(9) if xvar(a, b, i, j) in s]
            assert len(js) == 1
            p.append(js[0])
        P[(a, b)] = tuple(p)
    return P


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("out")
    ap.add_argument("--otpt", action="store_true")
    ap.add_argument("--iso", action="store_true")
    ap.add_argument("--anti", action="store_true")
    ap.add_argument("--sb", action="store_true")
    ap.add_argument("--card", default="seqcounter")
    ap.add_argument("--planted", type=int)
    ap.add_argument("--cube", default="")
    ap.add_argument("--enc", default="v2", choices=["v1", "v2"])
    ap.add_argument("--fix0", action="store_true")
    ap.add_argument("--zfac", action="store_true", help="with --otpt: 1-factorization constraints F1/F2")
    ap.add_argument("--sbotpt", action="store_true", help="with --otpt --dc: order blocks 2..10 by i_c")
    ap.add_argument("--dc", type=int, help="double-coset cube index for sigma_01 (0..89)")
    ap.add_argument("--fac0", help="with --otpt --zfac: unlabelled 1-factorization of block 0 (JSON file or list)")
    args = ap.parse_args()
    E, planted = build(args)
    E.cnf.nv = E.top
    E.cnf.to_file(args.out)
    meta = {"vars": E.cnf.nv, "clauses": len(E.cnf.clauses), "args": vars(args)}
    if planted is not None:
        meta["planted"] = {f"{a},{b}": list(p) for (a, b), p in planted.items()}
    json.dump(meta, open(args.out + ".json", "w"))
    print(json.dumps({k: v for k, v in meta.items() if k != "planted"}))
