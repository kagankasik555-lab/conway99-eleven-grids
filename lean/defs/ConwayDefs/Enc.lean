import Std.Sat.CNF

/-!
# Encoder: computational definitions (Lean core only)

No Mathlib, so the checker executable `gridcheck` builds quickly anywhere. The theorems about
these definitions are in `ConwayLean/Encode.lean` (main package).
-/

namespace ConwayLean.Enc

abbrev Lit := Nat × Bool

def evalLit (a : Nat → Bool) (l : Lit) : Bool := a l.1 == l.2

/-- Literals that may also be the constants true / false. -/
inductive L where
  | tt
  | ff
  | v (l : Lit)

def L.eval (a : Nat → Bool) : L → Bool
  | .tt => true
  | .ff => false
  | .v l => evalLit a l

def L.neg : L → L
  | .tt => .ff
  | .ff => .tt
  | .v (i, b) => .v (i, !b)

def evalC (a : Nat → Bool) (c : List Lit) : Bool := c.any (evalLit a)

def evalLC (a : Nat → Bool) (c : List L) : Bool := c.any (L.eval a)

def L.isTT : L → Bool
  | .tt => true
  | _ => false

def L.toLit? : L → Option Lit
  | .v l => some l
  | _ => none

/-- Drop clauses containing `tt`, drop `ff` literals. -/
def simpClause (c : List L) : Option (List Lit) :=
  if c.any L.isTT then none else some (c.filterMap L.toLit?)

inductive Term where
  | const (b : Bool)
  | lit (l : Lit)
  | and (l₁ l₂ : Lit)

def Term.eval (a : Nat → Bool) : Term → Bool
  | .const b => b
  | .lit l => evalLit a l
  | .and l₁ l₂ => evalLit a l₁ && evalLit a l₂

def Term.isConst : Term → Bool
  | .const _ => true
  | _ => false

def Term.constTrue : Term → Bool
  | .const true => true
  | _ => false

/-- All variables of the term are inputs (`< N0`). -/
def Term.VarsLt (N0 : Nat) : Term → Prop
  | .const _ => True
  | .lit l => l.1 < N0
  | .and l₁ l₂ => l₁.1 < N0 ∧ l₂.1 < N0

structure Constraint where
  terms : List Term
  k : Nat

def Constraint.holds (a : Nat → Bool) (c : Constraint) : Prop :=
  c.terms.countP (fun t => t.eval a) = c.k

/-- Non-constant terms. -/
def Constraint.ts (c : Constraint) : List Term := c.terms.filter (fun t => !t.isConst)
def Constraint.k' (c : Constraint) : Nat := c.k - c.terms.countP Term.constTrue
def Constraint.m (c : Constraint) : Nat := c.ts.length
def Constraint.K (c : Constraint) : Nat := c.k' + 1
def Constraint.size (c : Constraint) : Nat := c.m + c.m * c.K

/-- Input literal of the counter for term number `t`. -/
def inLit (base : Nat) (ts : List Term) (t : Nat) : L :=
  match ts[t]? with
  | some (.lit l) => .v l
  | some (.and _ _) => .v (base + t, true)
  | some (.const b) => if b then .tt else .ff
  | none => .ff

/-- Counter literal `s(i,j)`: "at least `j` of the first `i` terms are true". -/
def sLit (base m K i j : Nat) : L :=
  if j = 0 then .tt else if i = 0 then .ff else .v (base + m + (i - 1) * K + (j - 1), true)

def gateClauses (base : Nat) (ts : List Term) : List (List L) :=
  (List.range ts.length).flatMap fun (t : Nat) =>
    match (ts[t]? : Option Term) with
    | some (Term.and l₁ l₂) =>
      let g : L := .v (base + t, true)
      [[g.neg, .v l₁], [g.neg, .v l₂], [g, (L.v l₁).neg, (L.v l₂).neg]]
    | _ => []

def counterClauses (base m K : Nat) (x : Nat → L) : List (List L) :=
  (List.range m).flatMap fun i0 => (List.range K).flatMap fun j0 =>
    let s := sLit base m K (i0 + 1) (j0 + 1)
    let s1 := sLit base m K i0 (j0 + 1)
    let s2 := sLit base m K i0 j0
    [[s.neg, s1, x i0], [s.neg, s1, s2], [s, s1.neg], [s, (x i0).neg, s2.neg]]

def outClauses (base m K k' : Nat) : List (List L) :=
  [[sLit base m K m k'], [(sLit base m K m (k' + 1)).neg]]

def encodeC (base : Nat) (c : Constraint) : List (List L) :=
  gateClauses base c.ts ++ counterClauses base c.m c.K (inLit base c.ts) ++
    outClauses base c.m c.K c.k'

def encodeAll (N0 BS : Nat) (cs : List Constraint) : List (List L) :=
  (List.range cs.length).flatMap fun ci =>
    match cs[ci]? with
    | some c => encodeC (N0 + ci * BS) c
    | none => []

def blockSize (cs : List Constraint) : Nat := cs.foldl (fun acc c => max acc c.size) 1

def encode (N0 : Nat) (cs : List Constraint) (extra : List (List Lit)) : List (List Lit) :=
  extra ++ (encodeAll N0 (blockSize cs) cs).filterMap simpClause

def toStd (cls : List (List Lit)) : Std.Sat.CNF Nat :=
  ⟨(cls.map Std.Sat.CNF.Clause.ofLiterals).toArray⟩

def cnt (a : Nat → Bool) (ts : List Term) (i : Nat) : Nat := (ts.take i).countP (fun t => t.eval a)

def locW (a : Nat → Bool) (ts : List Term) (K loc : Nat) : Bool :=
  if loc < ts.length then
    match ts[loc]? with
    | some t => t.eval a
    | none => false
  else
    decide ((loc - ts.length) % K + 1 ≤ cnt a ts ((loc - ts.length) / K + 1))

def witness (N0 BS : Nat) (cs : List Constraint) (a : Nat → Bool) (n : Nat) : Bool :=
  if n < N0 then a n
  else
    match cs[(n - N0) / BS]? with
    | some c => locW a c.ts c.K ((n - N0) % BS)
    | none => false

end ConwayLean.Enc
