import Std.Sat.CNF
import Mathlib.Data.List.Basic
import ConwayDefs.Enc

/-!
# A verified CNF encoding of exact-count constraints

A `Constraint` asks that exactly `k` of a list of `Term`s be true, where a term is a constant,
a literal, or the conjunction of two literals over *input variables* (atoms `< N0`).
`encode` lowers a list of constraints (plus extra clauses over the inputs) to a CNF:

* each conjunction gets a gate variable `g ↔ l₁ ∧ l₂` (three clauses);
* each constraint gets a sequential counter with full equivalence,
  `s(i,j) ↔ s(i-1,j) ∨ (xᵢ ∧ s(i-1,j-1))` for `1 ≤ i ≤ m`, `1 ≤ j ≤ k'+1`,
  and the outputs `s(m,k')`, `¬ s(m,k'+1)`.

Auxiliary variables of constraint number `ci` live in the block `[N0 + ci·BS, N0 + (ci+1)·BS)`.

Main result, `encode_sat`: if an assignment `a` of the inputs satisfies all constraints and extra
clauses, then the explicit extension `witness a` satisfies the CNF. Hence, if the CNF is
unsatisfiable, no such `a` exists (`no_solution_of_unsat`).
-/

namespace ConwayLean.Enc

theorem L.eval_neg (a : Nat → Bool) (x : L) : x.neg.eval a = !x.eval a := by
  rcases x with _ | _ | ⟨i, b⟩
  · rfl
  · rfl
  · simp only [L.neg, L.eval, evalLit]
    generalize a i = y
    cases y <;> cases b <;> rfl

theorem simpClause_sound (a : Nat → Bool) (c : List L) (h : evalLC a c = true)
    (c' : List Lit) (hc : simpClause c = some c') : evalC a c' = true := by
  unfold simpClause at hc
  split at hc
  · cases hc
  · rename_i hnt
    cases hc
    unfold evalLC at h
    rw [List.any_eq_true] at h
    obtain ⟨x, hx, hxe⟩ := h
    rcases x with _ | _ | l
    · exact absurd (List.any_eq_true.2 ⟨_, hx, rfl⟩) hnt
    · cases hxe
    · unfold evalC
      rw [List.any_eq_true]
      exact ⟨l, List.mem_filterMap.2 ⟨_, hx, rfl⟩, hxe⟩

/-! ## Terms and constraints -/

@[simp] theorem Term.eval_const (a : Nat → Bool) (b : Bool) : (Term.const b).eval a = b := rfl

/-! ## The encoding -/

/-! ## The witness -/

/-! ## Correctness -/

theorem eval_toStd (β : Nat → Bool) (cls : List (List Lit)) :
    (toStd cls).eval β = cls.all (evalC β) := by
  simp only [toStd, Std.Sat.CNF.eval, List.all_toArray, List.all_map]
  congr 1
  funext c
  simp only [Function.comp, Std.Sat.CNF.Clause.eval, Std.Sat.CNF.Clause.literals_ofLiterals,
    evalC]
  rfl

theorem blockSize_ge_aux (cs : List Constraint) (init : Nat) :
    init ≤ cs.foldl (fun acc c => max acc c.size) init ∧
      ∀ c ∈ cs, c.size ≤ cs.foldl (fun acc c => max acc c.size) init := by
  induction cs generalizing init with
  | nil => simp
  | cons d cs ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (max init d.size)
    exact ⟨Nat.le_trans (Nat.le_max_left _ _) h1, Nat.le_trans (Nat.le_max_right _ _) h1, h2⟩

theorem size_le_blockSize {cs : List Constraint} {c : Constraint} (hc : c ∈ cs) :
    c.size ≤ blockSize cs := (blockSize_ge_aux cs 1).2 c hc

theorem blockSize_pos (cs : List Constraint) : 0 < blockSize cs :=
  Nat.lt_of_lt_of_le Nat.one_pos (blockSize_ge_aux cs 1).1

theorem countP_split (a : Nat → Bool) (l : List Term) :
    l.countP (fun t => t.eval a) =
      (l.filter (fun t => !t.isConst)).countP (fun t => t.eval a) + l.countP Term.constTrue := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rcases t with b | l' | ⟨l₁, l₂⟩
    · cases b <;> simp [List.countP_cons, Term.eval_const, Term.isConst, Term.constTrue, ih] <;> omega
    · simp [List.countP_cons, Term.isConst, Term.constTrue, ih]
      split <;> omega
    · simp [List.countP_cons, Term.isConst, Term.constTrue, ih]
      split <;> omega

theorem cnt_zero (a : Nat → Bool) (ts : List Term) : cnt a ts 0 = 0 := by simp [cnt]

theorem cnt_succ (a : Nat → Bool) (ts : List Term) (i : Nat) (t : Term) (ht : ts[i]? = some t) :
    cnt a ts (i + 1) = cnt a ts i + if t.eval a then 1 else 0 := by
  unfold cnt
  rw [List.take_add_one, ht, List.countP_append]
  simp [List.countP_cons]

theorem cnt_length (a : Nat → Bool) (ts : List Term) :
    cnt a ts ts.length = ts.countP (fun t => t.eval a) := by
  simp [cnt]

section block

variable (N0 BS : Nat) (cs : List Constraint) (a : Nat → Bool)

theorem witness_input {n : Nat} (hn : n < N0) : witness N0 BS cs a n = a n := by
  simp [witness, hn]

theorem witness_block {ci : Nat} {c : Constraint} (hci : cs[ci]? = some c) (hBS : 0 < BS)
    {loc : Nat} (hloc : loc < BS) :
    witness N0 BS cs a (N0 + ci * BS + loc) = locW a c.ts c.K loc := by
  have h1 : ¬ (N0 + ci * BS + loc < N0) := by omega
  have h2 : N0 + ci * BS + loc - N0 = loc + BS * ci := by rw [Nat.mul_comm]; omega
  have hd : (loc + BS * ci) / BS = ci := by
    rw [Nat.add_mul_div_left _ _ hBS, Nat.div_eq_of_lt hloc, Nat.zero_add]
  have hm : (loc + BS * ci) % BS = loc := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hloc]
  simp only [witness, h1, ite_false, h2, hd, hm, hci]

end block

/-- Value of a counter literal under the witness. -/
theorem sLit_eval {N0 BS : Nat} {cs : List Constraint} {a : Nat → Bool} {ci : Nat} {c : Constraint}
    (hci : cs[ci]? = some c) (hBS : 0 < BS) (hsize : c.size ≤ BS)
    {i j : Nat} (hi : i ≤ c.m) (hj : j ≤ c.K) :
    (sLit (N0 + ci * BS) c.m c.K i j).eval (witness N0 BS cs a) =
      decide (j ≤ cnt a c.ts i) := by
  unfold sLit
  by_cases hj0 : j = 0
  · simp [hj0, L.eval]
  · by_cases hi0 : i = 0
    · simp [hj0, hi0, L.eval, cnt_zero]
    · simp only [hj0, hi0, ite_false, L.eval, evalLit]
      have hK : 0 < c.K := by unfold Constraint.K; omega
      have hloc : c.m + (i - 1) * c.K + (j - 1) < BS := by
        have : (i - 1) * c.K + (j - 1) < c.m * c.K := by
          have h3 : (i - 1) * c.K + c.K ≤ c.m * c.K := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
          omega
        unfold Constraint.size at hsize
        omega
      have hassoc : N0 + ci * BS + c.m + (i - 1) * c.K + (j - 1) =
          N0 + ci * BS + (c.m + (i - 1) * c.K + (j - 1)) := by omega
      rw [hassoc, witness_block N0 BS cs a hci hBS hloc]
      have hlt : ¬ (c.m + (i - 1) * c.K + (j - 1) < c.ts.length) := by
        unfold Constraint.m; omega
      unfold locW
      rw [if_neg hlt]
      have e1 : c.m + (i - 1) * c.K + (j - 1) - c.ts.length = (j - 1) + c.K * (i - 1) := by
        unfold Constraint.m; rw [Nat.mul_comm]; omega
      have e2 : ((j - 1) + c.K * (i - 1)) % c.K = j - 1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have e3 : ((j - 1) + c.K * (i - 1)) / c.K = i - 1 := by
        rw [Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      rw [e1, e2, e3]
      have e4 : j - 1 + 1 = j := by omega
      have e5 : i - 1 + 1 = i := by omega
      rw [e4, e5]
      cases decide (j ≤ cnt a c.ts i) <;> rfl

/-- Value of the counter's input literal for term `i0` under the witness. -/
theorem inLit_eval {N0 BS : Nat} {cs : List Constraint} {a : Nat → Bool} {ci : Nat} {c : Constraint}
    (hci : cs[ci]? = some c) (hBS : 0 < BS) (hsize : c.size ≤ BS)
    (hwf : ∀ t ∈ c.terms, t.VarsLt N0) {i0 : Nat} {t : Term} (ht : c.ts[i0]? = some t) :
    (inLit (N0 + ci * BS) c.ts i0).eval (witness N0 BS cs a) = t.eval a := by
  have htmem : t ∈ c.terms := by
    have : t ∈ c.ts := List.mem_of_getElem? ht
    exact (List.mem_filter.1 this).1
  have hwt := hwf t htmem
  unfold inLit
  rw [ht]
  rcases t with b | l | ⟨l₁, l₂⟩
  · cases b <;> rfl
  · simp only [L.eval, evalLit, Term.eval]
    rw [witness_input N0 BS cs a hwt]
  · simp only [L.eval, evalLit, Term.eval]
    have hi0 : i0 < c.ts.length := by
      rcases Nat.lt_or_ge i0 c.ts.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at ht; cases ht
    have hloc : i0 < BS := by unfold Constraint.size Constraint.m at hsize; omega
    rw [witness_block N0 BS cs a hci hBS hloc]
    unfold locW
    rw [if_pos hi0, ht]
    simp only [Term.eval, evalLit]
    cases (a l₁.1 == l₁.2 && a l₂.1 == l₂.2) <;> rfl

theorem encodeC_sound {N0 BS : Nat} {cs : List Constraint} {a : Nat → Bool} {ci : Nat}
    {c : Constraint} (hci : cs[ci]? = some c) (hBS : 0 < BS) (hsize : c.size ≤ BS)
    (hwf : ∀ t ∈ c.terms, t.VarsLt N0) (hc : c.holds a) :
    ∀ cl ∈ encodeC (N0 + ci * BS) c, evalLC (witness N0 BS cs a) cl = true := by
  intro cl hcl
  unfold encodeC at hcl
  simp only [List.mem_append] at hcl
  rcases hcl with (hcl | hcl) | hcl
  · -- gate clauses
    unfold gateClauses at hcl
    rw [List.mem_flatMap] at hcl
    obtain ⟨t, htr, hcl⟩ := hcl
    have ht : t < c.ts.length := List.mem_range.1 htr
    cases hts : c.ts[t]? with
    | none => rw [List.getElem?_eq_none_iff] at hts; omega
    | some term =>
      rw [hts] at hcl
      rcases term with b | l | ⟨l₁, l₂⟩
      · cases hcl
      · cases hcl
      · have hmem : Term.and l₁ l₂ ∈ c.terms := (List.mem_filter.1 (List.mem_of_getElem? hts)).1
        obtain ⟨h1, h2⟩ := hwf _ hmem
        have hloc : t < BS := by unfold Constraint.size Constraint.m at hsize; omega
        have hg : witness N0 BS cs a (N0 + ci * BS + t) = (evalLit a l₁ && evalLit a l₂) := by
          rw [witness_block N0 BS cs a hci hBS hloc]
          unfold locW
          rw [if_pos ht, hts]
          rfl
        have e1 : evalLit (witness N0 BS cs a) l₁ = evalLit a l₁ := by
          simp only [evalLit, witness_input N0 BS cs a h1]
        have e2 : evalLit (witness N0 BS cs a) l₂ = evalLit a l₂ := by
          simp only [evalLit, witness_input N0 BS cs a h2]
        have hgv : (L.v (N0 + ci * BS + t, true)).eval (witness N0 BS cs a) =
            (evalLit a l₁ && evalLit a l₂) := by
          simp only [L.eval, evalLit, hg]
          cases (evalLit a l₁ && evalLit a l₂) <;> rfl
        have hgn : (L.v (N0 + ci * BS + t, true)).neg.eval (witness N0 BS cs a) =
            !(evalLit a l₁ && evalLit a l₂) := by rw [L.eval_neg, hgv]
        have f1 : (L.v l₁).eval (witness N0 BS cs a) = evalLit a l₁ := e1
        have f2 : (L.v l₂).eval (witness N0 BS cs a) = evalLit a l₂ := e2
        have f1n : (L.v l₁).neg.eval (witness N0 BS cs a) = !evalLit a l₁ := by rw [L.eval_neg, f1]
        have f2n : (L.v l₂).neg.eval (witness N0 BS cs a) = !evalLit a l₂ := by rw [L.eval_neg, f2]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
        rcases hcl with rfl | rfl | rfl <;>
          simp only [evalLC, List.any_cons, List.any_nil, hgv, hgn, f1, f2, f1n, f2n] <;>
          cases evalLit a l₁ <;> cases evalLit a l₂ <;> rfl
  · -- counter clauses
    unfold counterClauses at hcl
    rw [List.mem_flatMap] at hcl
    obtain ⟨i0, hi0r, hcl⟩ := hcl
    rw [List.mem_flatMap] at hcl
    obtain ⟨j0, hj0r, hcl⟩ := hcl
    have hi0 : i0 < c.m := List.mem_range.1 hi0r
    have hj0 : j0 < c.K := List.mem_range.1 hj0r
    obtain ⟨t, ht⟩ : ∃ t, c.ts[i0]? = some t := by
      cases h : c.ts[i0]? with
      | none => rw [List.getElem?_eq_none_iff] at h; unfold Constraint.m at hi0; omega
      | some t => exact ⟨t, rfl⟩
    have ex := inLit_eval (N0 := N0) (a := a) hci hBS hsize hwf ht
    have es := sLit_eval (N0 := N0) (a := a) hci hBS hsize (i := i0 + 1) (j := j0 + 1) (by omega) (by omega)
    have es1 := sLit_eval (N0 := N0) (a := a) hci hBS hsize (i := i0) (j := j0 + 1) (by omega) (by omega)
    have es2 := sLit_eval (N0 := N0) (a := a) hci hBS hsize (i := i0) (j := j0) (by omega) (by omega)
    have hcs := cnt_succ a c.ts i0 t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl <;>
      simp only [evalLC, List.any_cons, List.any_nil, L.eval_neg, es, es1, es2, ex, hcs] <;>
      cases t.eval a <;> simp <;> omega
  · -- output clauses
    have hcount : cnt a c.ts c.m = c.k' := by
      unfold Constraint.m
      rw [cnt_length]
      unfold Constraint.k' Constraint.ts
      unfold Constraint.holds at hc
      rw [countP_split a c.terms] at hc
      omega
    have es := sLit_eval (N0 := N0) (a := a) hci hBS hsize (i := c.m) (j := c.k') (Nat.le_refl _)
      (by unfold Constraint.K; omega)
    have es' := sLit_eval (N0 := N0) (a := a) hci hBS hsize (i := c.m) (j := c.k' + 1) (Nat.le_refl _)
      (by unfold Constraint.K; omega)
    unfold outClauses at hcl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl
    · simp [evalLC, es, hcount]
    · simp [evalLC, L.eval_neg, es', hcount]

/-- **Soundness of the encoding.** -/
theorem encode_sat (N0 : Nat) (cs : List Constraint) (extra : List (List Lit)) (a : Nat → Bool)
    (hwf : ∀ c ∈ cs, ∀ t ∈ c.terms, t.VarsLt N0) (hex : ∀ cl ∈ extra, ∀ l ∈ cl, l.1 < N0)
    (hc : ∀ c ∈ cs, c.holds a) (he : ∀ cl ∈ extra, evalC a cl = true) :
    (toStd (encode N0 cs extra)).eval (witness N0 (blockSize cs) cs a) = true := by
  rw [eval_toStd, List.all_eq_true]
  intro cl hcl
  unfold encode at hcl
  rcases List.mem_append.1 hcl with hcl | hcl
  · -- extra clauses only use inputs
    have h := he cl hcl
    unfold evalC at h ⊢
    rw [List.any_eq_true] at h ⊢
    obtain ⟨l, hl, hle⟩ := h
    refine ⟨l, hl, ?_⟩
    simp only [evalLit] at hle ⊢
    rw [witness_input _ _ _ _ (hex cl hcl l hl)]
    exact hle
  · rw [List.mem_filterMap] at hcl
    obtain ⟨raw, hraw, hs⟩ := hcl
    apply simpClause_sound _ raw _ cl hs
    unfold encodeAll at hraw
    rw [List.mem_flatMap] at hraw
    obtain ⟨ci, _, hraw⟩ := hraw
    cases hci : cs[ci]? with
    | none => rw [hci] at hraw; cases hraw
    | some c =>
      rw [hci] at hraw
      have hmem : c ∈ cs := List.mem_of_getElem? hci
      exact encodeC_sound hci (blockSize_pos cs) (size_le_blockSize hmem) (hwf c hmem)
        (hc c hmem) raw hraw

/-- If the encoded CNF is unsatisfiable, no assignment of the inputs satisfies the constraints. -/
theorem no_solution_of_unsat (N0 : Nat) (cs : List Constraint) (extra : List (List Lit))
    (hunsat : (toStd (encode N0 cs extra)).Unsat)
    (hwf : ∀ c ∈ cs, ∀ t ∈ c.terms, t.VarsLt N0) (hex : ∀ cl ∈ extra, ∀ l ∈ cl, l.1 < N0)
    (a : Nat → Bool) (hc : ∀ c ∈ cs, c.holds a) (he : ∀ cl ∈ extra, evalC a cl = true) :
    False := by
  have h1 := encode_sat N0 cs extra a hwf hex hc he
  have h2 := hunsat (witness N0 (blockSize cs) cs a)
  rw [h1] at h2
  cases h2

end ConwayLean.Enc
