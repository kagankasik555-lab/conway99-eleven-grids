"""Sharply transitive 9-subsets of Aut(Gamma9) containing id (independent check of a claim)."""
import itertools
from collections import Counter
from model import AUT9, adj9

def comp(p, q): return tuple(p[q[i]] for i in range(9))
def inv(p):
    r = [0]*9
    for i, x in enumerate(p): r[x] = i
    return tuple(r)
def order(g):
    k, x = 1, g
    while x != tuple(range(9)): x, k = comp(g, x), k + 1
    return k
I = tuple(range(9))
fpf = [g for g in AUT9 if all(g[i] != i for i in range(9))]
# 8 fpf elements, pairwise everywhere different (g^-1 h fpf), covering all off-diagonal cells once
sets = []
def rec(chosen, start, covered):
    if len(chosen) == 8:
        sets.append(tuple(sorted(chosen))); return
    # smallest uncovered cell (i, j), i != j, must be covered by the next element
    cell = next((i, j) for i in range(9) for j in range(9) if i != j and (i, j) not in covered)
    for g in fpf:
        if g[cell[0]] != cell[1] or g in chosen: continue
        cells = {(i, g[i]) for i in range(9)}
        if cells & covered: continue
        rec(chosen + [g], 0, covered | cells)
rec([], 0, set())
sets = sorted(set(sets))
print("sharply transitive 9-sets containing id:", len(sets))
print("types (orders of the 8 non-identity elements):",
      Counter(tuple(sorted(Counter(order(g) for g in s).items())) for s in sets))
# conjugation orbits
def conj(s, x): return tuple(sorted(comp(comp(x, g), inv(x)) for g in s))
seen, orbs = set(), []
for s in sets:
    if s in seen: continue
    o = {conj(s, x) for x in AUT9}
    seen |= o; orbs.append(len(o))
print("conjugation orbit sizes:", sorted(orbs))
subgroups = [s for s in sets if all(comp(g, h) in set(s) | {I} for g in s for h in s)]
print("of which subgroups (with id):", len(subgroups))
