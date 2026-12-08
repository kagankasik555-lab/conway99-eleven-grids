# Eleven 3×3 grids in a Conway 99-graph: a short proof and a formal proof

Code and certificates for the preprint

> Kağan Aşık, *Eleven 3×3 grids with anti-isomorphic matchings: a short proof and a formal proof
> for srg(99,14,1,2)*, 2026 (arXiv link to be added).

Section and lemma numbers below refer to that preprint.

Conway's 99-graph problem asks whether a strongly regular graph srg(99,14,1,2) exists. It is
open. Baker's eleven-grid ansatz partitions such a graph into eleven induced 3×3 rook graphs
Γ₉ joined by perfect matchings, and Baker excluded several patterns of matchings by computer.
This repository treats two of them:

* **Anti case** (Baker §3.5.5): every matching is an anti-isomorphism Γ₉ → complement(Γ₉).
* **Iso case** (Baker §3.5.4): every matching is an automorphism of Γ₉.

Both exclusions are Baker's. The preprint gives a short computer-free proof of the anti case
(Section 4); this repository contains, for both cases, a computer proof that is formal from end
to end, together with everything needed to check it.

| Result | Lean theorem | Status |
|---|---|---|
| No srg(99,14,1,2) is a union of eleven Γ₉ with anti-isomorphic matchings | `ConwayLean.Grid.no_anti_grid_of_check` | UNSAT (Lean-checked); graph-to-CNF step proved in Lean |
| No srg(99,14,1,2) is a union of eleven Γ₉ with automorphic matchings | `ConwayLean.Grid.no_iso_grid_of_check` | UNSAT (Lean-checked); graph-to-CNF step proved in Lean |

Both theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`; there is
no `sorry` and no `native_decide`. Each has one hypothesis, `∃ p, LRAT.check p cnf = true`,
which is discharged by running Lean core's verified LRAT checker (`gridcheck`) on the
certificate in `certificates/`. For that step the Lean compiler and runtime are trusted.

This is a restricted nonexistence result. It does **not** solve Conway's 99-graph problem.

## Layout

```
lean/           Lean 4 project (Lean v4.37.0-rc1, Mathlib pinned in lake-manifest.json)
  defs/         Lean-core-only package: the model, the CNFs, the executable gridcheck
  ConwayLean/   the proofs (encoder correctness, block lemma, normalization, main theorems)
tools/lratcheck generic DIMACS + LRAT checker on Lean core's verified checker (cross-checks)
scripts/        Python: reference model, the two cross-check encodings, tests, step-by-step
                checks of the hand proof, LRAT renumbering
certificates/   LRAT certificates (gzipped) and SHA256SUMS
```

## Quick check of the two certificates (Lean core only, no Mathlib)

Requirements: [elan](https://github.com/leanprover/elan) (installs the toolchain in
`lean-toolchain`), about 5 GB of memory.

```sh
cd lean/defs && lake build && cd ../..          # builds gridcheck
GC=lean/defs/.lake/build/bin/gridcheck
cd certificates && sha256sum -c SHA256SUMS && gunzip -k grid.lrat.gz grid_iso.lrat.gz && cd ..
$GC emit grid.cnf                                # CNF of the anti case, produced by Lean
$GC emit-iso grid_iso.cnf                        # CNF of the iso case
sha256sum grid.cnf grid_iso.cnf                  # compare with the table below
$GC check certificates/grid.lrat                 # s VERIFIED (5307486 proof steps)
$GC check-iso certificates/grid_iso.lrat         # s VERIFIED (2548098 proof steps)
```

`gridcheck check` reads only the proof file: the CNF it checks against is the Lean term
`Grid.cnf`, not a file on disk.

## The theorems (Mathlib)

```sh
cd lean
lake exe cache get        # Mathlib build cache for the pinned commit
lake build                # builds ConwayLean, including Grid.Final and Grid.Iso
```

To print the axioms, put the following in a file such as `lean/Ax.lean` and run
`lake env lean Ax.lean`:

```lean
import ConwayLean
#print axioms ConwayLean.Grid.no_anti_grid_of_check
#print axioms ConwayLean.Grid.no_iso_grid_of_check
```

Files: `defs/ConwayDefs/Grid.lean` (the model and both CNFs), `defs/ConwayDefs/Enc.lean` and
`ConwayLean/Encode.lean` (the encoder and its correctness), `ConwayLean/Grid/Block.lean` (block
lemma), `Normalize.lean` (normalization and block sorting), `Final.lean` (anti case),
`Iso.lean` (iso case).

## Regenerating the certificates

The certificates were produced by CaDiCaL 3.1.0 and renumbered to consecutive clause ids:

```sh
cadical -q --lrat=true --binary=false grid.cnf raw.lrat
python3 scripts/renumber_lrat.py 6207777 raw.lrat grid.lrat
```

CaDiCaL took 217 s (anti) and 9 s (iso) on one core; times are indicative only.

## Cross-checks and the hand proof (Python)

Requirements: Python 3 and `python-sat` (`pip install python-sat`).

```sh
cd scripts
python3 anti2.py anti2.cnf --fix0 --ord                        # anti2 encoding (Corollary 3.2)
python3 encode.py v2.cnf --anti --fix0 \
    --cube 811,901,991,1081,1171,1261,1351,1441,1531           # v2 encoding (Lemma 2.2)
python3 proof_steps_check.py   # every finite claim of Sections 3-4, step by step
python3 linear_check.py        # (F1)-(F4) and the linear-part relaxation: UNSAT
python3 sharp.py               # the 13 sharply transitive 9-subsets of Aut(Γ₉) containing id
python3 test_model.py && python3 test_anti2.py 7               # model and encoding tests
python3 lean_model.py lm.cnf sorted   # Python mirror of the Lean model
```

The anti2 and v2 certificates are checked with `tools/lratcheck`
(`cd tools/lratcheck && lake build`, then `lratcheck anti2.cnf anti2.lrat`).
`lean_model.py` writes the same clause lines as `gridcheck emit`; only the variable count
declared in the DIMACS header differs (6,425,001 against 6,423,948).

## Hashes (SHA-256)

| File | SHA-256 |
|---|---|
| `grid.cnf` (Lean, anti) | `74e81be1db58d4a46980ef8071edfef8f4cca0dec70a79fa164ec67fb5b07bee` |
| `grid.lrat` | `cc2a6323c2d684f131481d14ae30612c5880fd6062dbd8dc33caa56850e78ea3` |
| `grid_iso.cnf` (Lean, iso) | `c260ec791498d28040e2170af1ec6d0d596dabfb27018f84db2fcd9f5542c34d` |
| `grid_iso.lrat` | `7fea7d340203d6f2fe9e47959d8a0282c2afb36a4929aac65db4141326293774` |
| `anti2.cnf` | `02995f2ed114f55140a772d1c57041ed17b624a448a54a598f5a57e668580c13` |
| `anti2.lrat` | `b783ee87a8481e76ca212e9f695b3060460440ca345c836c21d7920bf51ffdc1` |
| `v2.cnf` | `123243092d7bfc5ca267e685a92a713ec9fc6e3766b617d9995e995f90af37cc` |
| `v2.lrat` | `0114592fe40e85a1a0574d9b1e02166af248804f07af88c9dab68387a891a5fb` |

The gzipped files are listed in `certificates/SHA256SUMS`.

## Use of AI tools

This work was prepared with substantial help from AI systems. Claude (Anthropic) wrote the
encodings, the tests and the Lean formalization, ran the solvers and checks, and drafted the
preprint. The linear-part argument of Section 4 was first proposed by an AI system. See the
acknowledgements in the preprint.

## Licence

Code: MIT (see `LICENSE`). Certificates: CC BY 4.0
(<https://creativecommons.org/licenses/by/4.0/>).

## References

* B. Baker, *An induced subgraph paradigm for strongly regular graph constructions*,
  arXiv:2610.22299, 2026.
* L. Cruz-Filipe, M. J. H. Heule, W. A. Hunt Jr., M. Kaufmann, P. Schneider-Kamp,
  *Efficient certified RAT verification*, CADE 26, LNCS 10395 (2017), 220–236.
