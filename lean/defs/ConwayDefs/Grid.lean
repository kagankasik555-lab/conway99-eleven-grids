import ConwayDefs.Model

/-!
# Eleven 3×3 grids with anti-isomorphic matchings: computational definitions (Lean core only)

Standard vertices `(a, i)`: block `a : Fin 11`, position `i : Fin 9` (row `i / 3`, column
`i % 3` of the 3×3 rook graph Γ₉). Adjacency inside a block is the constant `g9 i j`; between
blocks `a < b` it is the input atom `xv a b i j` (`N0 = 9801` atoms; those with `a ≥ b` are unused).

The CNF `cnf` asks for
* every pair of standard vertices: #common neighbours + [adjacent] = 2 (`λ = 1`, `μ = 2`);
* every vertex: degree 14;
* every pair of blocks `a < b`: each vertex of one block has exactly one neighbour in the other;
* `antiClauses`: the matching between two blocks maps adjacent pairs to non-adjacent ones and
  non-adjacent pairs to adjacent ones;
* `fixClauses`: the matching from block 0 to every other block is the fixed map `D`;
* `sortClauses`: the position of the neighbour of `(1, 0)` in block `c` is non-decreasing in
  `c = 2, …, 10` (in the variable layout: `xv 1 c j 0`).

The theorems about these definitions are in `ConwayLean/Grid*.lean` (main package).
-/

namespace ConwayLean.Grid

open Enc Model

def g9 (i j : Fin 9) : Bool := i != j && (i.val / 3 == j.val / 3 || i.val % 3 == j.val % 3)

/-- Input atom for the cross pair `a < b`. -/
def xv (a b : Fin 11) (i j : Fin 9) : Nat := (11 * a.val + b.val) * 81 + 9 * i.val + j.val

def N0 : Nat := 9801

abbrev GV := Fin 11 × Fin 9

def allV : List GV := (List.finRange 11).flatMap fun a => (List.finRange 9).map fun i => (a, i)

def sadj (x z : GV) : Atom :=
  if x.1 = z.1 then .const (g9 x.2 z.2)
  else if x.1 < z.1 then .lit (xv x.1 z.1 x.2 z.2, true)
  else .lit (xv z.1 x.1 z.2 x.2, true)

def pairC (x z : GV) : Constraint :=
  ⟨allV.map (fun y => andA (sadj x y) (sadj z y)) ++ [(sadj x z).toTerm], 2⟩

def degC (x : GV) : Constraint := ⟨allV.map (fun y => (sadj x y).toTerm), 14⟩

def blockPairs : List (Fin 11 × Fin 11) := pairsOf (List.finRange 11)

def permCs : List Constraint :=
  blockPairs.flatMap fun p =>
    ((List.finRange 9).map fun i => (⟨(List.finRange 9).map fun j => .lit (xv p.1 p.2 i j, true), 1⟩ : Constraint)) ++
    ((List.finRange 9).map fun j => (⟨(List.finRange 9).map fun i => .lit (xv p.1 p.2 i j, true), 1⟩ : Constraint))

def gridCs : List Constraint :=
  (pairsOf allV).map (fun p => pairC p.1 p.2) ++ allV.map degC ++ permCs

/-- The fixed anti-isomorphism `D` of Γ₉. -/
def Dl : List (Fin 9) := [0, 4, 8, 5, 6, 1, 7, 2, 3]
def D (i : Fin 9) : Fin 9 := Dl.getD i.val 0

def antiClauses : List (List Lit) :=
  blockPairs.flatMap fun p => (pairsOf (List.finRange 9)).flatMap fun ii =>
    (List.finRange 9).flatMap fun j => ((List.finRange 9).filter fun j' =>
      j != j' && g9 ii.1 ii.2 == g9 j j').map fun j' =>
        [(xv p.1 p.2 ii.1 j, false), (xv p.1 p.2 ii.2 j', false)]

def fixClauses : List (List Lit) :=
  ((List.finRange 11).filter (· ≠ 0)).flatMap fun b =>
    (List.finRange 9).map fun i => [(xv 0 b i (D i), true)]

/-- `c` and `c + 1` for `c = 2, …, 9`. -/
def sortPairs : List (Fin 11 × Fin 11) :=
  ((List.finRange 11).filter fun c => 2 ≤ c.val ∧ c.val ≤ 9).map fun c =>
    (c, ⟨(c.val + 1) % 11, Nat.mod_lt _ (by decide)⟩)

def sortClauses : List (List Lit) :=
  sortPairs.flatMap fun p => (List.finRange 9).flatMap fun j =>
    ((List.finRange 9).filter fun j' => j'.val < j.val).map fun j' =>
      [(xv 1 p.1 j 0, false), (xv 1 p.2 j' 0, false)]

def extra : List (List Lit) := antiClauses ++ fixClauses ++ sortClauses

def cnf : Std.Sat.CNF Nat := toStd (encode N0 gridCs extra)

/-! ## Baker's case §3.5.4: every matching is an automorphism of Γ₉ -/

/-- The matching between two blocks preserves adjacency and non-adjacency. -/
def isoClauses : List (List Lit) :=
  blockPairs.flatMap fun p => (pairsOf (List.finRange 9)).flatMap fun ii =>
    (List.finRange 9).flatMap fun j => ((List.finRange 9).filter fun j' =>
      j != j' && g9 ii.1 ii.2 != g9 j j').map fun j' =>
        [(xv p.1 p.2 ii.1 j, false), (xv p.1 p.2 ii.2 j', false)]

/-- The matching from block 0 to every other block is the identity. -/
def fixIdClauses : List (List Lit) :=
  ((List.finRange 11).filter (· ≠ 0)).flatMap fun b =>
    (List.finRange 9).map fun i => [(xv 0 b i i, true)]

def extraIso : List (List Lit) := isoClauses ++ fixIdClauses ++ sortClauses

def cnfIso : Std.Sat.CNF Nat := toStd (encode N0 gridCs extraIso)

end ConwayLean.Grid
