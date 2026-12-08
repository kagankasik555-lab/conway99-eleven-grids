import ConwayLean.Grid.Block

/-!
# From a normalized grid srg to a solution of the grid model

`grid_sat`: if `H` is an srg(99,14,1,2) on the standard vertices whose blocks induce Γ₉, whose
inter-block matchings are anti-isomorphisms, and which is normalized (`hfix`, `hsort`), then the
assignment `alpha H` satisfies every constraint of `gridCs` and every clause of `extra`.
-/

namespace ConwayLean.Grid

open Enc Model SimpleGraph Finset

/-! ## Well-formedness -/

theorem sadj_vars (x z : GV) : (sadj x z).toTerm.VarsLt N0 ∧ ∀ l, sadj x z = .lit l → l.1 < N0 := by
  unfold sadj
  split
  · simp [Atom.toTerm, Term.VarsLt]
  · split <;> simp [Atom.toTerm, Term.VarsLt, xv_lt]

theorem andA_vars' (x y : Atom) (hx : ∀ l, x = .lit l → l.1 < N0)
    (hy : ∀ l, y = .lit l → l.1 < N0) : (andA x y).VarsLt N0 := by
  rcases x with b | l <;> rcases y with c | l' <;> simp only [andA] <;> (try split) <;>
    simp_all [Term.VarsLt]

theorem gridCs_wf : ∀ c ∈ gridCs, ∀ t ∈ c.terms, t.VarsLt N0 := by
  intro c hc t ht
  simp only [gridCs, List.mem_append, List.mem_map] at hc
  rcases hc with (⟨p, _, rfl⟩ | ⟨x, _, rfl⟩) | hc
  · simp only [pairC, List.mem_append, List.mem_map, List.mem_singleton] at ht
    rcases ht with ⟨y, _, rfl⟩ | rfl
    · exact andA_vars' _ _ (sadj_vars _ _).2 (sadj_vars _ _).2
    · exact (sadj_vars _ _).1
  · simp only [degC, List.mem_map] at ht
    obtain ⟨y, _, rfl⟩ := ht
    exact (sadj_vars _ _).1
  · simp only [permCs, List.mem_flatMap, List.mem_append, List.mem_map] at hc
    obtain ⟨p, _, ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩⟩ := hc <;>
      simp only [List.mem_map] at ht <;> obtain ⟨_, _, rfl⟩ := ht <;> exact xv_lt _ _ _ _

theorem extra_wf : ∀ cl ∈ extra, ∀ l ∈ cl, l.1 < N0 := by
  intro cl hcl l hl
  simp only [extra, antiClauses, fixClauses, sortClauses, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_filter] at hcl
  rcases hcl with (⟨_, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
    (try rcases hl with rfl | rfl) <;> (try subst hl) <;> exact xv_lt _ _ _ _

/-! ## Counting over `Fin 9` -/

theorem countP_fin9 (p : Fin 9 → Prop) [DecidablePred p] :
    (List.finRange 9).countP (fun y => decide (p y)) = (univ.filter p).card := by
  have hset : (List.finRange 9).toFinset = univ :=
    Finset.eq_univ_iff_forall.2 fun x => List.mem_toFinset.2 (List.mem_finRange x)
  have hf := List.toFinset_filter (List.finRange 9) (fun y => decide (p y))
  simp only [decide_eq_true_eq, hset] at hf
  rw [← hf, List.toFinset_card_of_nodup ((List.nodup_finRange 9).filter _),
    List.countP_eq_length_filter]

/-! ## The constraints hold -/

variable {H : SimpleGraph GV} [DecidableRel H.Adj]
  (h : H.IsSRGWith 99 14 1 2) (hblk : ∀ a i j, H.Adj (a, i) (a, j) ↔ g9 i j = true)

include h hblk in
theorem gridCs_hold : ∀ c ∈ gridCs, c.holds (alpha H) := by
  have hse := sadj_eval hblk
  intro c hc
  simp only [gridCs, List.mem_append, List.mem_map] at hc
  rcases hc with (⟨⟨x, z⟩, hp, rfl⟩ | ⟨x, _, rfl⟩) | hc
  · have hxz : x ≠ z := ne_of_mem_pairsOf allV_nodup hp
    simp only [Constraint.holds, pairC, List.countP_append, List.countP_map]
    have hcount : allV.countP ((fun t => t.eval (alpha H)) ∘
        fun y => andA (sadj x y) (sadj z y)) = Fintype.card (H.commonNeighbors x z) := by
      have : ((fun t => t.eval (alpha H)) ∘ fun y => andA (sadj x y) (sadj z y)) =
          fun y => decide (H.Adj x y ∧ H.Adj z y) := by
        funext y
        simp only [Function.comp, eval_andA, hse, Bool.decide_and]
      rw [this, countP_allV, Reduction.card_commonNeighbors_eq_filter]
    rw [hcount]
    simp only [List.countP_singleton, Atom.eval_toTerm, hse]
    by_cases hadj : H.Adj x z
    · rw [h.of_adj _ _ hadj]; simp [hadj]
    · rw [h.of_not_adj hxz hadj]; simp [hadj]
  · simp only [Constraint.holds, degC, List.countP_map]
    have : ((fun t => t.eval (alpha H)) ∘ fun y => (sadj x y).toTerm) =
        fun y => decide (H.Adj x y) := by
      funext y; simp only [Function.comp, Atom.eval_toTerm, hse]
    rw [this, countP_allV, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree,
      h.regular x]
  · simp only [permCs, List.mem_flatMap, List.mem_append, List.mem_map] at hc
    obtain ⟨⟨a, b⟩, hp, ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩⟩ := hc
    · have hab : a ≠ b := ne_of_mem_pairsOf (List.nodup_finRange 11) hp
      simp only [Constraint.holds, List.countP_map]
      have : ((fun t => t.eval (alpha H)) ∘ fun j => Term.lit (xv a b i j, true)) =
          fun j => decide (H.Adj (a, i) (b, j)) := by
        funext j; simp [Function.comp, Term.eval, evalLit, alpha_xv]
      rw [this, countP_fin9, card_nbr_eq_one h hblk hab i]
    · have hab : a ≠ b := ne_of_mem_pairsOf (List.nodup_finRange 11) hp
      simp only [Constraint.holds, List.countP_map]
      have : ((fun t => t.eval (alpha H)) ∘ fun i => Term.lit (xv a b i j, true)) =
          fun i => decide (H.Adj (b, j) (a, i)) := by
        funext i; simp [Function.comp, Term.eval, evalLit, alpha_xv, H.adj_comm]
      rw [this, countP_fin9, card_nbr_eq_one h hblk (Ne.symm hab) j]

/-! ## The extra clauses hold -/

theorem evalC_pair (a : Nat → Bool) (m n : Nat) :
    evalC a [(m, false), (n, false)] = (!a m || !a n) := by
  simp only [evalC, List.any_cons, List.any_nil, evalLit, Bool.or_false]
  cases a m <;> cases a n <;> rfl

variable (hanti : ∀ a b, a ≠ b → ∀ i i' j j', i ≠ i' → j ≠ j' →
    H.Adj (a, i) (b, j) → H.Adj (a, i') (b, j') → g9 i i' = !g9 j j')
  (hfix : ∀ b : Fin 11, b ≠ 0 → ∀ i, H.Adj (0, i) (b, D i))
  (hsort : ∀ c : Fin 11, 2 ≤ c.val → c.val ≤ 9 → ∀ j j' : Fin 9, H.Adj (1, j) (c, 0) →
    H.Adj (1, j') (⟨(c.val + 1) % 11, Nat.mod_lt _ (by decide)⟩, 0) → j.val ≤ j'.val)

include hanti hfix hsort in
theorem extra_hold : ∀ cl ∈ extra, evalC (alpha H) cl = true := by
  intro cl hcl
  simp only [extra, List.mem_append] at hcl
  rcases hcl with (hcl | hcl) | hcl
  · simp only [antiClauses, List.mem_flatMap, List.mem_map, List.mem_filter] at hcl
    obtain ⟨⟨a, b⟩, hp, ⟨i, i'⟩, hii, j, _, j', ⟨_, hjj⟩, rfl⟩ := hcl
    have hab : a ≠ b := ne_of_mem_pairsOf (List.nodup_finRange 11) hp
    have hii' : i ≠ i' := ne_of_mem_pairsOf (List.nodup_finRange 9) hii
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hjj
    rw [evalC_pair, alpha_xv, alpha_xv]
    by_cases h1 : H.Adj (a, i) (b, j) <;> by_cases h2 : H.Adj (a, i') (b, j') <;> simp [h1, h2]
    have := hanti a b hab i i' j j' hii' hjj.1 h1 h2
    rw [hjj.2] at this
    cases g9 j j' <;> simp at this
  · simp only [fixClauses, List.mem_flatMap, List.mem_map, List.mem_filter] at hcl
    obtain ⟨b, ⟨_, hb⟩, i, _, rfl⟩ := hcl
    simp only [evalC, List.any_cons, List.any_nil, evalLit, alpha_xv, Bool.or_false]
    simp only [decide_eq_true_eq] at hb
    simp [hfix b hb i]
  · simp only [sortClauses, sortPairs, List.mem_flatMap, List.mem_map, List.mem_filter] at hcl
    obtain ⟨_, ⟨c, ⟨_, hc⟩, rfl⟩, j, _, j', ⟨_, hjj⟩, rfl⟩ := hcl
    simp only [decide_eq_true_eq] at hc hjj
    rw [evalC_pair, alpha_xv, alpha_xv]
    by_cases h1 : H.Adj (1, j) (c, 0) <;>
      by_cases h2 : H.Adj (1, j') (⟨(c.val + 1) % 11, Nat.mod_lt _ (by decide)⟩, 0) <;> simp [h1, h2]
    have := hsort c hc.1 hc.2 j j' h1 h2
    omega

include h hblk hanti hfix hsort in
/-- **Reduction.** A normalized grid srg gives a solution of the grid model. -/
theorem grid_sat : (∀ c ∈ gridCs, c.holds (alpha H)) ∧ ∀ cl ∈ extra, evalC (alpha H) cl = true :=
  ⟨gridCs_hold h hblk, extra_hold hanti hfix hsort⟩

include h hblk hanti hfix hsort in
/-- If the grid CNF is unsatisfiable, there is no normalized grid srg. -/
theorem no_normalized_of_unsat (hunsat : cnf.Unsat) : False :=
  no_solution_of_unsat N0 gridCs extra hunsat gridCs_wf extra_wf (alpha H)
    (grid_sat h hblk hanti hfix hsort).1 (grid_sat h hblk hanti hfix hsort).2

end ConwayLean.Grid
