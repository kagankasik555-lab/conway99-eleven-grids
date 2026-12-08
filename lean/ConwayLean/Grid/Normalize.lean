import ConwayLean.Grid.Reduction
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Normalization (Lemma 3.3 and the block-order symmetry breaking)

Starting from any srg(99,14,1,2) `H` on the standard vertices whose blocks induce Γ₉ and whose
inter-block matchings are anti-isomorphisms, we relabel twice:

1. (`stage1`) inside each block `b ≠ 0`, by the automorphism `φ_b = σ_{0b} ∘ D⁻¹` of Γ₉, so that the
   matching from block 0 to block `b` becomes `D`;
2. (`stage2`) the blocks `2, …, 10`, by a permutation that sorts them by the position of the
   neighbour of `(c, 0)` in block 1.

The result satisfies the hypotheses of `no_normalized_of_unsat`.
-/

namespace ConwayLean.Grid

open SimpleGraph Finset

/-! ## Relabelling by a bijection -/

/-- The graph `H` pulled back along `f`. -/
def relab (H : SimpleGraph GV) (f : GV → GV) : SimpleGraph GV := H.comap f

instance (H : SimpleGraph GV) [DecidableRel H.Adj] (f : GV → GV) : DecidableRel (relab H f).Adj :=
  fun x y => (inferInstance : Decidable (H.Adj (f x) (f y)))

theorem relab_adj (H : SimpleGraph GV) (f : GV → GV) (x y : GV) :
    (relab H f).Adj x y ↔ H.Adj (f x) (f y) := Iff.rfl

theorem card_filter_bij {f : GV → GV} (hf : Function.Bijective f) (q : GV → Prop)
    [DecidablePred q] :
    (univ.filter (fun y => q (f y))).card = (univ.filter q).card := by
  apply Finset.card_bij (fun y _ => f y)
  · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy
  · intro y₁ _ y₂ _ h; exact hf.1 h
  · intro u hu
    obtain ⟨y, rfl⟩ := hf.2 u
    exact ⟨y, by simpa using hu, rfl⟩

theorem relab_srg {H : SimpleGraph GV} [DecidableRel H.Adj] {f : GV → GV}
    (hf : Function.Bijective f) (h : H.IsSRGWith 99 14 1 2) : (relab H f).IsSRGWith 99 14 1 2 where
  card := h.card
  regular := by
    intro v
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    have : (univ.filter ((relab H f).Adj v)) = univ.filter (fun y => H.Adj (f v) (f y)) := rfl
    rw [this, card_filter_bij hf (H.Adj (f v)), ← neighborFinset_eq_filter,
      card_neighborFinset_eq_degree, h.regular]
  of_adj := by
    intro v w hvw
    rw [Reduction.card_commonNeighbors_eq_filter]
    have : (univ.filter fun u => (relab H f).Adj v u ∧ (relab H f).Adj w u) =
        univ.filter (fun y => H.Adj (f v) (f y) ∧ H.Adj (f w) (f y)) := rfl
    rw [this, card_filter_bij hf (fun u => H.Adj (f v) u ∧ H.Adj (f w) u),
      ← Reduction.card_commonNeighbors_eq_filter, h.of_adj _ _ hvw]
  of_not_adj := by
    intro v w hne hvw
    rw [Reduction.card_commonNeighbors_eq_filter]
    have : (univ.filter fun u => (relab H f).Adj v u ∧ (relab H f).Adj w u) =
        univ.filter (fun y => H.Adj (f v) (f y) ∧ H.Adj (f w) (f y)) := rfl
    rw [this, card_filter_bij hf (fun u => H.Adj (f v) u ∧ H.Adj (f w) u),
      ← Reduction.card_commonNeighbors_eq_filter,
      h.of_not_adj (fun e => hne (hf.1 e)) hvw]

/-! ## Finite facts about `D` -/

def Dinv (k : Fin 9) : Fin 9 := [0, 5, 7, 8, 1, 3, 4, 6, 2].getD k.val 0

theorem Dinv_D : ∀ i : Fin 9, Dinv (D i) = i := by decide
theorem Dinv_inj : ∀ k k' : Fin 9, Dinv k = Dinv k' → k = k' := by decide
theorem Dinv_anti : ∀ k k' : Fin 9, k ≠ k' → g9 (Dinv k) (Dinv k') = !g9 k k' := by decide

/-! ## Hypotheses -/

/-- Blocks induce Γ₉. -/
def Blk (H : SimpleGraph GV) : Prop := ∀ a i j, H.Adj (a, i) (a, j) ↔ g9 i j = true

/-- Inter-block matchings are anti-isomorphisms. -/
def Anti (H : SimpleGraph GV) : Prop := ∀ a b, a ≠ b → ∀ i i' j j', i ≠ i' → j ≠ j' →
  H.Adj (a, i) (b, j) → H.Adj (a, i') (b, j') → g9 i i' = !g9 j j'

/-- The matching from block 0 to every other block is `D`. -/
def Fix (H : SimpleGraph GV) : Prop := ∀ b : Fin 11, b ≠ 0 → ∀ i, H.Adj (0, i) (b, D i)

/-- Blocks `2, …, 10` are sorted by the neighbour of `(c, 0)` in block 1. -/
def Sorted (H : SimpleGraph GV) : Prop :=
  ∀ c : Fin 11, 2 ≤ c.val → c.val ≤ 9 → ∀ j j' : Fin 9, H.Adj (1, j) (c, 0) →
    H.Adj (1, j') (⟨(c.val + 1) % 11, Nat.mod_lt _ (by decide)⟩, 0) → j.val ≤ j'.val

/-! ## Stage 1: the matchings from block 0 become `D` -/

section stage1

variable {H : SimpleGraph GV} [DecidableRel H.Adj] (h : H.IsSRGWith 99 14 1 2) (hblk : Blk H)
  (hanti : Anti H)

/-- The neighbour of `(0, i)` in block `b ≠ 0` (for `b = 0`: `i`). -/
noncomputable def s0 (b : Fin 11) (i : Fin 9) : Fin 9 :=
  if hb : b = 0 then i else Classical.choose (exists_nbr h hblk (a := 0) (Ne.symm hb) i)

include hblk in
theorem s0_adj {b : Fin 11} (hb : b ≠ 0) (i : Fin 9) : H.Adj (0, i) (b, s0 h hblk b i) := by
  unfold s0; simp only [hb, dite_false]
  exact Classical.choose_spec (exists_nbr h hblk (a := 0) (Ne.symm hb) i)

theorem s0_inj {b : Fin 11} (hb : b ≠ 0) {i i' : Fin 9} (he : s0 h hblk b i = s0 h hblk b i') :
    i = i' := by
  have h1 := s0_adj h hblk hb i
  have h2 := s0_adj h hblk hb i'
  rw [he] at h1
  exact nbr_unique h hblk hb (H.adj_symm h1) (H.adj_symm h2)

include hanti in
theorem s0_anti {b : Fin 11} (hb : b ≠ 0) {i i' : Fin 9} (hii : i ≠ i') :
    g9 (s0 h hblk b i) (s0 h hblk b i') = !g9 i i' := by
  have hne : s0 h hblk b i ≠ s0 h hblk b i' := fun e => hii (s0_inj h hblk hb e)
  have := hanti 0 b (Ne.symm hb) i i' _ _ hii hne (s0_adj h hblk hb i) (s0_adj h hblk hb i')
  rw [this, Bool.not_not]

/-- New coordinate `k` in block `b` is old coordinate `φ b k`. -/
noncomputable def φ (b : Fin 11) (k : Fin 9) : Fin 9 := if b = 0 then k else s0 h hblk b (Dinv k)

theorem φ_inj (b : Fin 11) {k k' : Fin 9} (he : φ h hblk b k = φ h hblk b k') : k = k' := by
  unfold φ at he
  split at he
  · exact he
  · rename_i hb; exact Dinv_inj _ _ (s0_inj h hblk hb he)

include hanti in
theorem φ_aut (b : Fin 11) (k k' : Fin 9) : g9 (φ h hblk b k) (φ h hblk b k') = g9 k k' := by
  by_cases hkk : k = k'
  · subst hkk; rw [g9_irrefl, g9_irrefl]
  · unfold φ
    split
    · rfl
    · rename_i hb
      rw [s0_anti h hblk hanti hb (fun e => hkk (Dinv_inj _ _ e)), Dinv_anti _ _ hkk, Bool.not_not]

noncomputable def ψ1 (x : GV) : GV := (x.1, φ h hblk x.1 x.2)

theorem ψ1_bij : Function.Bijective (ψ1 h hblk) := by
  apply Finite.injective_iff_bijective.1
  intro x y he
  obtain ⟨a, i⟩ := x; obtain ⟨b, j⟩ := y
  simp only [ψ1, Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  rw [φ_inj h hblk a he]

noncomputable abbrev H1 : SimpleGraph GV := relab H (ψ1 h hblk)

include hanti in
theorem stage1 : (H1 h hblk).IsSRGWith 99 14 1 2 ∧ Blk (H1 h hblk) ∧ Anti (H1 h hblk) ∧
    Fix (H1 h hblk) := by
  refine ⟨relab_srg (ψ1_bij h hblk) h, ?_, ?_, ?_⟩
  · intro a i j
    rw [relab_adj]; simp only [ψ1]
    rw [hblk, φ_aut h hblk hanti]
  · intro a b hab i i' j j' hii hjj h1 h2
    rw [relab_adj] at h1 h2; simp only [ψ1] at h1 h2
    have := hanti a b hab _ _ _ _ (fun e => hii (φ_inj h hblk a e)) (fun e => hjj (φ_inj h hblk b e)) h1 h2
    rwa [φ_aut h hblk hanti, φ_aut h hblk hanti] at this
  · intro b hb i
    rw [relab_adj]; simp only [ψ1, φ, hb, ite_false, Dinv_D]
    exact s0_adj h hblk hb i

end stage1

/-! ## Stage 2: sort blocks `2, …, 10` -/

section stage2

variable {H : SimpleGraph GV} [DecidableRel H.Adj] (h : H.IsSRGWith 99 14 1 2) (hblk : Blk H)

/-- The position of the neighbour of `(c, 0)` in block 1 (for `c = 1`: `0`). -/
noncomputable def key (c : Fin 11) : Fin 9 :=
  if hc : c = 1 then 0 else Classical.choose (exists_nbr h hblk (b := 1) hc 0)

theorem key_adj {c : Fin 11} (hc : c ≠ 1) : H.Adj (c, 0) (1, key h hblk c) := by
  unfold key; simp only [hc, dite_false]
  exact Classical.choose_spec (exists_nbr h hblk (b := 1) hc 0)

theorem key_unique {c : Fin 11} (hc : c ≠ 1) {j : Fin 9} (hj : H.Adj (1, j) (c, 0)) :
    j = key h hblk c :=
  nbr_unique h hblk hc (H.adj_symm hj) (key_adj h hblk hc)

noncomputable def keyF (t : Fin 9) : Fin 9 := key h hblk ⟨t.val + 2, by omega⟩

noncomputable def srt : Equiv.Perm (Fin 9) := Tuple.sort (keyF h hblk)

/-- The block permutation: fixes 0 and 1, sorts `2, …, 10`. -/
noncomputable def π (c : Fin 11) : Fin 11 :=
  if hc : c.val < 2 then c else ⟨(srt h hblk ⟨c.val - 2, by omega⟩).val + 2, by omega⟩

theorem π_small {c : Fin 11} (hc : c.val < 2) : π h hblk c = c := by
  unfold π; simp only [hc, dite_true]

theorem π_big {c : Fin 11} (hc : ¬ c.val < 2) :
    π h hblk c = ⟨(srt h hblk ⟨c.val - 2, by omega⟩).val + 2, by omega⟩ := by
  unfold π; simp only [hc, dite_false]

theorem π_inj : Function.Injective (π h hblk) := by
  intro c c' he
  by_cases hc : c.val < 2 <;> by_cases hc' : c'.val < 2
  · rwa [π_small h hblk hc, π_small h hblk hc'] at he
  · rw [π_small h hblk hc, π_big h hblk hc'] at he
    have := congrArg Fin.val he; simp only at this; omega
  · rw [π_big h hblk hc, π_small h hblk hc'] at he
    have := congrArg Fin.val he; simp only at this; omega
  · rw [π_big h hblk hc, π_big h hblk hc'] at he
    have h1 := congrArg Fin.val he; simp only at h1
    have h2 : srt h hblk ⟨c.val - 2, by omega⟩ = srt h hblk ⟨c'.val - 2, by omega⟩ :=
      Fin.ext (by omega)
    have h3 := congrArg Fin.val ((srt h hblk).injective h2); simp only at h3
    exact Fin.ext (by omega)

noncomputable def ψ2 (x : GV) : GV := (π h hblk x.1, x.2)

theorem ψ2_bij : Function.Bijective (ψ2 h hblk) := by
  apply Finite.injective_iff_bijective.1
  intro x y he
  obtain ⟨a, i⟩ := x; obtain ⟨b, j⟩ := y
  simp only [ψ2, Prod.mk.injEq] at he
  rw [π_inj h hblk he.1, he.2]

noncomputable abbrev H2 : SimpleGraph GV := relab H (ψ2 h hblk)

theorem π_ne_zero {b : Fin 11} (hb : b ≠ 0) : π h hblk b ≠ 0 := by
  intro e
  by_cases hc : b.val < 2
  · rw [π_small h hblk hc] at e; exact hb e
  · rw [π_big h hblk hc] at e; have := congrArg Fin.val e; simp only at this; omega

/-- After stage 2, blocks `2, …, 10` are sorted. Uses only `h` and `hblk`. -/
theorem H2_sorted : Sorted (H2 h hblk) := by
  have h1 : π h hblk 1 = 1 := π_small h hblk (by decide)
  intro c hc2 hc9 j j' ha hb
  rw [relab_adj] at ha hb; simp only [ψ2, h1] at ha hb
  have hc : ¬ c.val < 2 := by omega
  have hc' : ¬ ((c.val + 1) % 11) < 2 := by omega
  rw [π_big h hblk hc] at ha
  rw [π_big h hblk (c := ⟨(c.val + 1) % 11, Nat.mod_lt _ (by decide)⟩) hc'] at hb
  have ne1 : ∀ t : Fin 9, (⟨t.val + 2, by omega⟩ : Fin 11) ≠ 1 := by
    intro t e; have := congrArg Fin.val e; simp only at this; omega
  have hj := key_unique h hblk (ne1 _) ha
  have hj' := key_unique h hblk (ne1 _) hb
  have hmono := Tuple.monotone_sort (keyF h hblk)
    (show (⟨c.val - 2, by omega⟩ : Fin 9) ≤ ⟨(c.val + 1) % 11 - 2, by omega⟩ from by
      show c.val - 2 ≤ (c.val + 1) % 11 - 2; omega)
  simp only [Function.comp, keyF] at hmono
  rw [hj, hj']
  exact hmono

theorem stage2 (hanti : Anti H) (hfix : Fix H) :
    (H2 h hblk).IsSRGWith 99 14 1 2 ∧ Blk (H2 h hblk) ∧ Anti (H2 h hblk) ∧ Fix (H2 h hblk) ∧
      Sorted (H2 h hblk) := by
  have h0 : π h hblk 0 = 0 := π_small h hblk (by decide)
  refine ⟨relab_srg (ψ2_bij h hblk) h, ?_, ?_, ?_, H2_sorted h hblk⟩
  · intro a i j; rw [relab_adj]; exact hblk _ _ _
  · intro a b hab i i' j j' hii hjj ha hb
    rw [relab_adj] at ha hb
    exact hanti _ _ (fun e => hab (π_inj h hblk e)) _ _ _ _ hii hjj ha hb
  · intro b hb i
    rw [relab_adj]; simp only [ψ2, h0]
    exact hfix _ (π_ne_zero h hblk hb) i

end stage2

/-- **Normalization.** Every grid srg with anti-isomorphic matchings has a normalized relabelling. -/
theorem exists_normalized {H : SimpleGraph GV} [DecidableRel H.Adj] (h : H.IsSRGWith 99 14 1 2)
    (hblk : Blk H) (hanti : Anti H) :
    ∃ (H' : SimpleGraph GV) (_ : DecidableRel H'.Adj), H'.IsSRGWith 99 14 1 2 ∧ Blk H' ∧
      Anti H' ∧ Fix H' ∧ Sorted H' := by
  obtain ⟨h1, b1, a1, f1⟩ := stage1 h hblk hanti
  exact ⟨H2 h1 b1, inferInstance, stage2 h1 b1 a1 f1⟩

end ConwayLean.Grid
