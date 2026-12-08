import ConwayLean.Grid.Final

/-!
# No srg(99,14,1,2) is a union of eleven 3×3 grids whose matchings are automorphisms

This is the second computer case of Baker's thesis (§3.5.4): every inter-block matching is an
automorphism of Γ₉. The model is the grid model of `Grid.cnf` with two changes:
the anti-isomorphism clauses are replaced by `isoClauses` (every matching preserves adjacency),
and the matching from block 0 to every other block is fixed to the identity (`fixIdClauses`).
The block-order symmetry breaking (`sortClauses`) is unchanged.

Normalization: relabel block `b ≠ 0` by the automorphism `σ_{0b}` itself (stage 1), then sort
blocks `2, …, 10` exactly as in the anti case (stage 2, `H2_sorted`).
-/

namespace ConwayLean.Grid

open Enc Model SimpleGraph Finset Std.Tactic.BVDecide

/-- Inter-block matchings are automorphisms of Γ₉. -/
def IsoM (H : SimpleGraph GV) : Prop := ∀ a b, a ≠ b → ∀ i i' j j', i ≠ i' → j ≠ j' →
  H.Adj (a, i) (b, j) → H.Adj (a, i') (b, j') → g9 i i' = g9 j j'

/-- The matching from block 0 to every other block is the identity. -/
def FixId (H : SimpleGraph GV) : Prop := ∀ b : Fin 11, b ≠ 0 → ∀ i, H.Adj (0, i) (b, i)

/-! ## Reduction to the iso CNF -/

theorem extraIso_wf : ∀ cl ∈ extraIso, ∀ l ∈ cl, l.1 < N0 := by
  intro cl hcl l hl
  simp only [extraIso, isoClauses, fixIdClauses, sortClauses, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_filter] at hcl
  rcases hcl with (⟨_, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
    (try rcases hl with rfl | rfl) <;> (try subst hl) <;> exact xv_lt _ _ _ _

section reduction

variable {H : SimpleGraph GV} [DecidableRel H.Adj]

theorem extraIso_hold (hiso : IsoM H) (hfix : FixId H) (hsort : Sorted H) :
    ∀ cl ∈ extraIso, evalC (alpha H) cl = true := by
  intro cl hcl
  simp only [extraIso, List.mem_append] at hcl
  rcases hcl with (hcl | hcl) | hcl
  · simp only [isoClauses, List.mem_flatMap, List.mem_map, List.mem_filter] at hcl
    obtain ⟨⟨a, b⟩, hp, ⟨i, i'⟩, hii, j, _, j', ⟨_, hjj⟩, rfl⟩ := hcl
    have hab : a ≠ b := ne_of_mem_pairsOf (List.nodup_finRange 11) hp
    have hii' : i ≠ i' := ne_of_mem_pairsOf (List.nodup_finRange 9) hii
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hjj
    rw [evalC_pair, alpha_xv, alpha_xv]
    by_cases h1 : H.Adj (a, i) (b, j) <;> by_cases h2 : H.Adj (a, i') (b, j') <;> simp [h1, h2]
    exact hjj.2 (hiso a b hab i i' j j' hii' hjj.1 h1 h2)
  · simp only [fixIdClauses, List.mem_flatMap, List.mem_map, List.mem_filter] at hcl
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

/-- If the iso CNF is unsatisfiable, there is no normalized grid srg with automorphic matchings. -/
theorem no_normalized_iso_of_unsat (h : H.IsSRGWith 99 14 1 2) (hblk : Blk H) (hiso : IsoM H)
    (hfix : FixId H) (hsort : Sorted H) (hunsat : cnfIso.Unsat) : False :=
  no_solution_of_unsat N0 gridCs extraIso hunsat gridCs_wf extraIso_wf (alpha H)
    (gridCs_hold h hblk) (extraIso_hold hiso hfix hsort)

end reduction

/-! ## Normalization -/

section stage1

variable {H : SimpleGraph GV} [DecidableRel H.Adj] (h : H.IsSRGWith 99 14 1 2) (hblk : Blk H)

theorem s0_zero (i : Fin 9) : s0 h hblk 0 i = i := by
  unfold s0; simp

theorem s0_inj' (b : Fin 11) {i i' : Fin 9} (he : s0 h hblk b i = s0 h hblk b i') : i = i' := by
  by_cases hb : b = 0
  · subst hb; rwa [s0_zero, s0_zero] at he
  · exact s0_inj h hblk hb he

theorem s0_aut (hiso : IsoM H) (b : Fin 11) (k k' : Fin 9) :
    g9 (s0 h hblk b k) (s0 h hblk b k') = g9 k k' := by
  by_cases hkk : k = k'
  · subst hkk; rw [g9_irrefl, g9_irrefl]
  by_cases hb : b = 0
  · subst hb; rw [s0_zero, s0_zero]
  · have hne : s0 h hblk b k ≠ s0 h hblk b k' := fun e => hkk (s0_inj h hblk hb e)
    exact (hiso 0 b (Ne.symm hb) k k' _ _ hkk hne (s0_adj h hblk hb k) (s0_adj h hblk hb k')).symm

/-- New coordinate `k` in block `b` is old coordinate `σ_{0b}(k)`. -/
noncomputable def ψI (x : GV) : GV := (x.1, s0 h hblk x.1 x.2)

theorem ψI_bij : Function.Bijective (ψI h hblk) := by
  apply Finite.injective_iff_bijective.1
  intro x y he
  obtain ⟨a, i⟩ := x; obtain ⟨b, j⟩ := y
  simp only [ψI, Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  rw [s0_inj' h hblk a he]

noncomputable abbrev H1I : SimpleGraph GV := relab H (ψI h hblk)

theorem stage1Iso (hiso : IsoM H) : (H1I h hblk).IsSRGWith 99 14 1 2 ∧ Blk (H1I h hblk) ∧
    IsoM (H1I h hblk) ∧ FixId (H1I h hblk) := by
  refine ⟨relab_srg (ψI_bij h hblk) h, ?_, ?_, ?_⟩
  · intro a i j
    rw [relab_adj]; simp only [ψI]
    rw [hblk, s0_aut h hblk hiso]
  · intro a b hab i i' j j' hii hjj h1 h2
    rw [relab_adj] at h1 h2; simp only [ψI] at h1 h2
    have := hiso a b hab _ _ _ _ (fun e => hii (s0_inj' h hblk a e))
      (fun e => hjj (s0_inj' h hblk b e)) h1 h2
    rwa [s0_aut h hblk hiso, s0_aut h hblk hiso] at this
  · intro b hb i
    rw [relab_adj]; simp only [ψI, s0_zero]
    exact s0_adj h hblk hb i

end stage1

section stage2

variable {H : SimpleGraph GV} [DecidableRel H.Adj] (h : H.IsSRGWith 99 14 1 2) (hblk : Blk H)

theorem stage2Iso (hiso : IsoM H) (hfix : FixId H) :
    (H2 h hblk).IsSRGWith 99 14 1 2 ∧ Blk (H2 h hblk) ∧ IsoM (H2 h hblk) ∧ FixId (H2 h hblk) ∧
      Sorted (H2 h hblk) := by
  have h0 : π h hblk 0 = 0 := π_small h hblk (by decide)
  refine ⟨relab_srg (ψ2_bij h hblk) h, ?_, ?_, ?_, H2_sorted h hblk⟩
  · intro a i j; rw [relab_adj]; exact hblk _ _ _
  · intro a b hab i i' j j' hii hjj ha hb
    rw [relab_adj] at ha hb
    exact hiso _ _ (fun e => hab (π_inj h hblk e)) _ _ _ _ hii hjj ha hb
  · intro b hb i
    rw [relab_adj]; simp only [ψ2, h0]
    exact hfix _ (π_ne_zero h hblk hb) i

end stage2

/-! ## The theorem -/

/-- The statement on the standard vertices. -/
theorem no_iso_grid_std (hunsat : cnfIso.Unsat) (H : SimpleGraph GV) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) (hblk : Blk H) (hiso : IsoM H) : False := by
  obtain ⟨h1, b1, i1, f1⟩ := stage1Iso h hblk hiso
  obtain ⟨h2, b2, i2, f2, s2⟩ := stage2Iso h1 b1 i1 f1
  exact no_normalized_iso_of_unsat h2 b2 i2 f2 s2 hunsat

/-- **Baker's case §3.5.4, from the unsatisfiability of the iso CNF.** -/
theorem no_iso_grid_of_unsat (hunsat : cnfIso.Unsat) {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.IsSRGWith 99 14 1 2) (lab : Fin 11 × Fin 9 → V)
    (hlab : Function.Bijective lab)
    (hblk : ∀ a i j, G.Adj (lab (a, i)) (lab (a, j)) ↔ g9 i j = true)
    (hiso : ∀ a b, a ≠ b → ∀ i i' j j', i ≠ i' → j ≠ j' → G.Adj (lab (a, i)) (lab (b, j)) →
      G.Adj (lab (a, i')) (lab (b, j')) → g9 i i' = g9 j j') : False := by
  classical
  exact no_iso_grid_std hunsat (G.comap lab) (comap_srg hlab h)
    (fun a i j => by simpa using hblk a i j)
    (fun a b hab i i' j j' hii hjj h1 h2 => hiso a b hab i i' j j' hii hjj h1 h2)

/-- **Baker's case §3.5.4, from a passing run of Lean core's verified LRAT checker.** -/
theorem no_iso_grid_of_check (hcheck : ∃ p, LRAT.check p cnfIso = true) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.IsSRGWith 99 14 1 2)
    (lab : Fin 11 × Fin 9 → V) (hlab : Function.Bijective lab)
    (hblk : ∀ a i j, G.Adj (lab (a, i)) (lab (a, j)) ↔ g9 i j = true)
    (hiso : ∀ a b, a ≠ b → ∀ i i' j j', i ≠ i' → j ≠ j' → G.Adj (lab (a, i)) (lab (b, j)) →
      G.Adj (lab (a, i')) (lab (b, j')) → g9 i i' = g9 j j') : False := by
  obtain ⟨p, hp⟩ := hcheck
  exact no_iso_grid_of_unsat (LRAT.check_sound _ _ hp) G h lab hlab hblk hiso

end ConwayLean.Grid
