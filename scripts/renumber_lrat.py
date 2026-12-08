#!/usr/bin/env python3
"""Renumber an LRAT proof (e.g. from `drat-trim -L`) to the contiguous clause-id convention
used by Lean core's checker `Std.Tactic.BVDecide.LRAT.check`, which stores the i-th added
clause at id n+i (n = number of CNF clauses) regardless of the id written in the file.

Only ids are rewritten; literals and hint order are untouched. This step is not trusted:
a wrong renumbering can only make the verified checker reject, never accept a false claim,
because `check_sound` holds for every hint list.
Usage: renumber_lrat.py <num_cnf_clauses> <in.lrat> <out.lrat>
"""
import sys

def main():
    n = int(sys.argv[1])
    src, dst = sys.argv[2], sys.argv[3]
    remap = {}
    nxt = n
    def m(i):
        if i <= n:
            return i
        return remap[i]          # KeyError = hint to a clause never added: fail loudly
    with open(src) as f, open(dst, "w") as g:
        for line in f:
            t = line.split()
            if not t or t[0] == "c":
                continue
            if t[1] == "d":
                ids = [int(x) for x in t[2:]]
                assert ids[-1] == 0
                if len(ids) > 1:               # an empty deletion is a no-op: skip it
                    g.write(" ".join([str(nxt), "d"] + [str(m(i)) for i in ids[:-1]] + ["0"]) + "\n")
                for i in ids[:-1]:             # deleted clauses are never used again: free memory
                    if i > n:
                        remap.pop(i, None)
                continue
            old = int(t[0])
            vals = [int(x) for x in t[1:]]
            z = vals.index(0)
            lits, rest = vals[:z], vals[z + 1:]
            assert rest and rest[-1] == 0
            hints = [(-m(-h) if h < 0 else m(h)) for h in rest[:-1]]
            nxt += 1
            remap[old] = nxt
            g.write(" ".join(map(str, [nxt] + lits + [0] + hints + [0])) + "\n")
    print(f"renumbered: {nxt - n} added clauses, last id {nxt}")

if __name__ == "__main__":
    main()
