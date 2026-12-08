import ConwayDefs.Enc

/-!
# Point-local model: computational definitions (Lean core only)

No Mathlib, so the checker executable `gridcheck` builds quickly anywhere. The theorems about
these definitions are in `ConwayLean/Model.lean` (main package).
-/

namespace ConwayLean.Model

open Enc

def mate (i : Fin 14) : Fin 14 :=
  ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by split <;> omega⟩

/-- The 84 non-matched pairs `(a, b)` with `a < b`. -/
def pairList : List (Fin 14 × Fin 14) :=
  (List.finRange 14).flatMap fun a => (List.finRange 14).filterMap fun b =>
    if a < b ∧ b ≠ mate a then some (a, b) else none

theorem pairList_length : pairList.length = 84 := by decide

def pr (k : Fin 84) : Fin 14 × Fin 14 := pairList.get ⟨k.val, by rw [pairList_length]; exact k.isLt⟩

/-- Index of the pair `{a, b}` (any order). -/
def pidx (a b : Fin 14) : Fin 84 :=
  ⟨(pairList.idxOf (min a b, max a b)) % 84, Nat.mod_lt _ (by decide)⟩

inductive Vtx where
  | root
  | inner (i : Fin 14)
  | outer (k : Fin 84)
  deriving DecidableEq

def allV : List Vtx := [Vtx.root] ++ (List.finRange 14).map Vtx.inner ++ (List.finRange 84).map Vtx.outer

inductive Atom where
  | const (b : Bool)
  | lit (l : Lit)

def Atom.eval (a : Nat → Bool) : Atom → Bool
  | .const b => b
  | .lit l => evalLit a l

def Atom.toTerm : Atom → Term
  | .const b => .const b
  | .lit l => .lit l

def andA : Atom → Atom → Term
  | .const b, .const c => .const (b && c)
  | .const b, .lit l => if b then .lit l else .const false
  | .lit l, .const c => if c then .lit l else .const false
  | .lit l₁, .lit l₂ => .and l₁ l₂

/-- Input variable for the outer pair `{k, k'}`. -/
def yv (k k' : Fin 84) : Nat := (min k k').val * 84 + (max k k').val

def inPair (i : Fin 14) (k : Fin 84) : Bool := decide (i = (pr k).1 ∨ i = (pr k).2)

def sadj : Vtx → Vtx → Atom
  | .root, .inner _ => .const true
  | .inner _, .root => .const true
  | .inner i, .inner j => .const (decide (j = mate i))
  | .inner i, .outer k => .const (inPair i k)
  | .outer k, .inner i => .const (inPair i k)
  | .outer k, .outer k' => if k = k' then .const false else .lit (yv k k', true)
  | _, _ => .const false

/-- Unordered pairs of distinct entries of a list. -/
def pairsOf {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ pairsOf xs

def pairC (x z : Vtx) : Constraint :=
  ⟨allV.map (fun y => andA (sadj x y) (sadj z y)) ++ [(sadj x z).toTerm], 2⟩

def degC (x : Vtx) : Constraint := ⟨allV.map (fun y => (sadj x y).toTerm), 14⟩

def srgCs : List Constraint := (pairsOf allV).map (fun p => pairC p.1 p.2) ++ allV.map degC

/-- Outer adjacency invariant under the label permutation `πo`. -/
def invClauses (πo : Fin 84 → Fin 84) : List (List Lit) :=
  (pairsOf (List.finRange 84)).flatMap fun p =>
    [[(yv p.1 p.2, false), (yv (πo p.1) (πo p.2), true)],
     [(yv p.1 p.2, true), (yv (πo p.1) (πo p.2), false)]]

/-- Action of an inner permutation on outer labels. -/
def outerPerm (π : Fin 14 → Fin 14) (k : Fin 84) : Fin 84 := pidx (π (pr k).1) (π (pr k).2)

/-- The CNF for "srg(99,14,1,2) whose outer adjacency is invariant under `outerPerm π`". -/
def cnf (π : Fin 14 → Fin 14) : Std.Sat.CNF Nat := toStd (encode 7056 srgCs (invClauses (outerPerm π)))

/-- An inner permutation given by its list of images. -/
def permOf (l : List Nat) (i : Fin 14) : Fin 14 := ⟨(l.getD i.val 0) % 14, Nat.mod_lt _ (by decide)⟩

end ConwayLean.Model
