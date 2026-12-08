import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

/-!
# Point-local structure of a putative srg(99,14,1,2)

Fix a vertex `v` of a graph `G` with `G.IsSRGWith 99 14 1 2`. This file proves the facts that the
SAT models in the `conway99` package take as their starting point:

* `unique_mate`: every neighbour `u` of `v` has exactly one neighbour inside `N(v)`, so `G`
  restricted to `N(v)` is a perfect matching (the "inner matching").
* `outer_pair`: every vertex `w ≠ v` not adjacent to `v` has exactly two neighbours `a ≠ b`
  in `N(v)`, and `a, b` are not adjacent (so `{a, b}` is not a matching edge).
* `outer_injective`, `outer_surjective`: the map `w ↦ N(v) ∩ N(w)` is a bijection from the
  non-neighbours of `v` onto the non-adjacent pairs of `N(v)`. This is why the 84 outer vertices
  can be *labelled* by the 84 non-matched pairs without loss of generality.

Only the parameters `λ = 1` and `μ = 2` are used.
-/

open SimpleGraph Finset

namespace ConwayLean

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- A finset of common neighbours of `a` and `b` is at most as large as the set of all
common neighbours. -/
lemma card_le_commonNeighbors {a b : V} (s : Finset V) (hs : ∀ x ∈ s, G.Adj a x ∧ G.Adj b x) :
    s.card ≤ Fintype.card (G.commonNeighbors a b) := by
  rw [← Set.toFinset_card]
  apply Finset.card_le_card
  intro x hx
  rw [Set.mem_toFinset, mem_commonNeighbors]
  exact hs x hx

/-- The common neighbours of `v` and `w`, described by a two-element finset. -/
lemma commonNeighbors_eq_pair {v w : V} (h2 : Fintype.card (G.commonNeighbors v w) = 2) :
    ∃ a b, a ≠ b ∧ ∀ x, (G.Adj v x ∧ G.Adj w x) ↔ (x = a ∨ x = b) := by
  rw [← Set.toFinset_card, Finset.card_eq_two] at h2
  obtain ⟨a, b, hab, hs⟩ := h2
  refine ⟨a, b, hab, fun x => ?_⟩
  have hx : x ∈ (G.commonNeighbors v w).toFinset ↔ x ∈ ({a, b} : Finset V) := by rw [hs]
  simpa [Set.mem_toFinset, mem_commonNeighbors] using hx

variable (h : G.IsSRGWith 99 14 1 2)
include h

omit [DecidableEq V] in
/-- **Inner matching.** Each neighbour `u` of `v` has a unique neighbour `w` that is also a
neighbour of `v` (from `λ = 1`). -/
theorem unique_mate {v u : V} (hvu : G.Adj v u) : ∃! w, G.Adj v w ∧ G.Adj u w := by
  have h1 := h.of_adj v u hvu
  rw [Fintype.card_eq_one_iff] at h1
  obtain ⟨⟨x, hx⟩, hall⟩ := h1
  refine ⟨x, (G.mem_commonNeighbors).1 hx, fun y hy => ?_⟩
  exact congrArg Subtype.val (hall ⟨y, (G.mem_commonNeighbors).2 hy⟩)

/-- Two distinct common neighbours of distinct `v, w` are never adjacent: otherwise the edge
`ab` would have the two common neighbours `v, w`, contradicting `λ = 1`. -/
theorem common_not_adj {v w a b : V} (hvw : v ≠ w)
    (ha : G.Adj v a ∧ G.Adj w a) (hb : G.Adj v b ∧ G.Adj w b) : ¬ G.Adj a b := by
  intro hab
  have h1 := h.of_adj a b hab
  have hle : ({v, w} : Finset V).card ≤ Fintype.card (G.commonNeighbors a b) := by
    apply card_le_commonNeighbors
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨ha.1.symm, hb.1.symm⟩
    · exact ⟨ha.2.symm, hb.2.symm⟩
  rw [Finset.card_pair hvw, h1] at hle
  omega

/-- **Outer label.** A vertex `w ≠ v` not adjacent to `v` has exactly two neighbours `a ≠ b`
in `N(v)`, and they are not adjacent. -/
theorem outer_pair {v w : V} (hvw : v ≠ w) (hn : ¬ G.Adj v w) :
    ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ ¬ G.Adj a b ∧
      ∀ x, (G.Adj v x ∧ G.Adj w x) ↔ (x = a ∨ x = b) := by
  obtain ⟨a, b, hab, mem⟩ := commonNeighbors_eq_pair (h.of_not_adj hvw hn)
  have ha := (mem a).2 (Or.inl rfl)
  have hb := (mem b).2 (Or.inr rfl)
  exact ⟨a, b, hab, ha.1, hb.1, common_not_adj h hvw ha hb, mem⟩

/-- **Labels are injective.** Two non-neighbours of `v` with the same two neighbours in `N(v)`
are equal: otherwise the non-adjacent pair `a, b` would have the three common neighbours
`v, w, w'`, contradicting `μ = 2`. -/
theorem outer_injective {v w w' : V} (hw : v ≠ w) (hw' : v ≠ w')
    (hn : ¬ G.Adj v w) (heq : ∀ x, (G.Adj v x ∧ G.Adj w x) ↔ (G.Adj v x ∧ G.Adj w' x)) :
    w = w' := by
  by_contra hne
  obtain ⟨a, b, hab, hva, hvb, hnab, mem⟩ := outer_pair h hw hn
  have ha := (mem a).2 (Or.inl rfl)
  have hb := (mem b).2 (Or.inr rfl)
  have ha' := (heq a).1 ha
  have hb' := (heq b).1 hb
  have h2 := h.of_not_adj hab hnab
  have hle : ({v, w, w'} : Finset V).card ≤ Fintype.card (G.commonNeighbors a b) := by
    apply card_le_commonNeighbors
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨hva.symm, hvb.symm⟩
    · exact ⟨ha.2.symm, hb.2.symm⟩
    · exact ⟨ha'.2.symm, hb'.2.symm⟩
  have hv : v ∉ ({w, w'} : Finset V) := by simp [hw, hw']
  rw [Finset.card_insert_of_notMem hv, Finset.card_pair hne, h2] at hle
  omega

/-- **Labels are surjective.** Every non-adjacent pair `a ≠ b` in `N(v)` is the label of some
non-neighbour `w` of `v`: the second common neighbour of `a, b` (besides `v`). -/
theorem outer_surjective {v a b : V} (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b)
    (hn : ¬ G.Adj a b) :
    ∃ w, v ≠ w ∧ ¬ G.Adj v w ∧ ∀ x, (G.Adj v x ∧ G.Adj w x) ↔ (x = a ∨ x = b) := by
  obtain ⟨p, q, hpq, mem⟩ := commonNeighbors_eq_pair (h.of_not_adj hab hn)
  have hv : v = p ∨ v = q := (mem v).1 ⟨ha.symm, hb.symm⟩
  obtain ⟨w, hvw, hw⟩ : ∃ w, v ≠ w ∧ G.Adj a w ∧ G.Adj b w := by
    rcases hv with rfl | rfl
    · exact ⟨q, hpq, (mem q).2 (Or.inr rfl)⟩
    · exact ⟨p, hpq.symm, (mem p).2 (Or.inl rfl)⟩
  have hnvw : ¬ G.Adj v w := by
    intro hadj
    have h1 := h.of_adj v w hadj
    have hle : ({a, b} : Finset V).card ≤ Fintype.card (G.commonNeighbors v w) := by
      apply card_le_commonNeighbors
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨ha, hw.1.symm⟩
      · exact ⟨hb, hw.2.symm⟩
    rw [Finset.card_pair hab, h1] at hle
    omega
  refine ⟨w, hvw, hnvw, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · by_contra hne0
    have hne := not_or.1 hne0
    have h2 := h.of_not_adj hvw hnvw
    have hle : ({a, b, x} : Finset V).card ≤ Fintype.card (G.commonNeighbors v w) := by
      apply card_le_commonNeighbors
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨ha, hw.1.symm⟩
      · exact ⟨hb, hw.2.symm⟩
      · exact hx
    have ha_notin : a ∉ ({b, x} : Finset V) := by simp [hab, Ne.symm hne.1]
    rw [Finset.card_insert_of_notMem ha_notin, Finset.card_pair (Ne.symm hne.2), h2] at hle
    omega
  · rintro (rfl | rfl)
    · exact ⟨ha, hw.1.symm⟩
    · exact ⟨hb, hw.2.symm⟩

end ConwayLean
