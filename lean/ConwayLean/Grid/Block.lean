import ConwayLean.Grid.Basic

/-!
# The block lemma

If `H` is an srg(99,14,1,2) on the standard vertices whose blocks induce Γ₉ (`hblk`), then every
vertex outside a block has exactly one neighbour in it (Lemma 2.1 of the note).
-/

namespace ConwayLean.Grid

open SimpleGraph Finset

variable {H : SimpleGraph GV} [DecidableRel H.Adj]
  (h : H.IsSRGWith 99 14 1 2) (hblk : ∀ a i j, H.Adj (a, i) (a, j) ↔ g9 i j = true)

include h hblk in
/-- A vertex outside block `b` has at most one neighbour in it. -/
theorem at_most_one {w : GV} {b : Fin 11} (hw : w.1 ≠ b) {j j' : Fin 9} (hjj : j ≠ j')
    (h1 : H.Adj w (b, j)) (h2 : H.Adj w (b, j')) : False := by
  have hc := Reduction.card_commonNeighbors_eq_filter (G := H) (b, j) (b, j')
  have hwk : ∀ k, w ≠ (b, k) := fun k e => hw (by rw [e])
  by_cases hg : g9 j j' = true
  · obtain ⟨k, hk1, hk2⟩ := g9_third j j' hg
    rw [h.of_adj _ _ ((hblk b j j').2 hg)] at hc
    have hsub : ({w, (b, k)} : Finset GV) ⊆
        univ.filter (fun u => H.Adj (b, j) u ∧ H.Adj (b, j') u) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hu with rfl | rfl
      · exact ⟨h1.symm, h2.symm⟩
      · exact ⟨(hblk _ _ _).2 hk1, (hblk _ _ _).2 hk2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (hwk k)] at this
    omega
  · have hg' : g9 j j' = false := by simpa using hg
    have hnadj : ¬ H.Adj (b, j) (b, j') := fun e => hg ((hblk _ _ _).1 e)
    have hne : (b, j) ≠ (b, j') := fun e => hjj (congrArg Prod.snd e)
    rw [h.of_not_adj hne hnadj] at hc
    obtain ⟨k, k', hkk, hk1, hk2, hk1', hk2'⟩ := g9_two j j' hjj hg'
    have hsub : ({w, (b, k), (b, k')} : Finset GV) ⊆
        univ.filter (fun u => H.Adj (b, j) u ∧ H.Adj (b, j') u) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hu with rfl | rfl | rfl
      · exact ⟨h1.symm, h2.symm⟩
      · exact ⟨(hblk _ _ _).2 hk1, (hblk _ _ _).2 hk2⟩
      · exact ⟨(hblk _ _ _).2 hk1', (hblk _ _ _).2 hk2'⟩
    have hkk' : (b, k) ≠ (b, k') := fun e => hkk (congrArg Prod.snd e)
    have h3 : ({w, (b, k), (b, k')} : Finset GV).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hkk']
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hwk k, hwk k'⟩
    have := Finset.card_le_card hsub
    omega

include hblk in
theorem card_nbr_in_block (b : Fin 11) (j : Fin 9) :
    (univ.filter fun w : GV => H.Adj (b, j) w ∧ w.1 = b).card = 4 := by
  rw [← g9_deg j]
  apply Finset.card_bij (fun w _ => w.2)
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    obtain ⟨hadj, hb⟩ := hw
    obtain ⟨c, k⟩ := w
    simp only at hb; subst hb
    exact (hblk _ _ _).1 hadj
  · intro w1 hw1 w2 hw2 he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
    exact Prod.ext (hw1.2.trans hw2.2.symm) he
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact ⟨(b, k), by simpa using (hblk b j k).2 hk, rfl⟩

include h hblk in
theorem card_nbr_out_block (b : Fin 11) (j : Fin 9) :
    (univ.filter fun w : GV => H.Adj (b, j) w ∧ ¬ w.1 = b).card = 10 := by
  have hdeg : (univ.filter fun w : GV => H.Adj (b, j) w).card = 14 := by
    rw [← neighborFinset_eq_filter, card_neighborFinset_eq_degree, h.regular]
  have := Finset.card_filter_add_card_filter_not
    (s := univ.filter fun w : GV => H.Adj (b, j) w) (fun w : GV => w.1 = b)
  rw [Finset.filter_filter, Finset.filter_filter, card_nbr_in_block hblk b j, hdeg] at this
  omega

theorem card_out (b : Fin 11) : (univ.filter fun w : GV => ¬ w.1 = b).card = 90 := by
  revert b; decide

include h hblk in
/-- A vertex outside block `b` has a neighbour in it. -/
theorem exists_nbr {a b : Fin 11} (hab : a ≠ b) (i : Fin 9) : ∃ j, H.Adj (a, i) (b, j) := by
  by_contra hno
  push Not at hno
  set S := univ.filter fun w : GV => ¬ w.1 = b with hSdef
  set f : GV → Nat := fun w => (univ.filter fun j => H.Adj w (b, j)).card with hfdef
  have hle : ∀ w ∈ S, f w ≤ 1 := by
    intro w hw
    simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    apply Finset.card_le_one.2
    intro j1 hj1 j2 hj2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    by_contra hne
    exact at_most_one h hblk hw hne hj1 hj2
  have hsum : ∑ w ∈ S, f w = 90 := by
    simp only [hfdef, Finset.card_filter]
    rw [Finset.sum_comm]
    have hj : ∀ j : Fin 9, ∑ w ∈ S, (if H.Adj w (b, j) then 1 else 0) = 10 := by
      intro j
      rw [← Finset.card_filter, hSdef, Finset.filter_filter, ← card_nbr_out_block h hblk b j]
      congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [H.adj_comm]; exact and_comm
    simp [hj]
  have hmem : (a, i) ∈ S := by simp [hSdef, hab]
  have h0 : f (a, i) = 0 := by
    simp only [hfdef, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
    exact hno
  have hrest : ∑ w ∈ S.erase (a, i), f w ≤ 89 := by
    calc ∑ w ∈ S.erase (a, i), f w ≤ ∑ w ∈ S.erase (a, i), 1 :=
          Finset.sum_le_sum fun w hw => hle w (Finset.mem_of_mem_erase hw)
      _ = 89 := by rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hmem, hSdef, card_out]
  have := Finset.add_sum_erase S f hmem
  omega

include h hblk in
/-- **Block lemma.** A vertex outside block `b` has exactly one neighbour in it. -/
theorem card_nbr_eq_one {a b : Fin 11} (hab : a ≠ b) (i : Fin 9) :
    (univ.filter fun j => H.Adj (a, i) (b, j)).card = 1 := by
  apply le_antisymm
  · apply Finset.card_le_one.2
    intro j1 hj1 j2 hj2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    by_contra hne
    exact at_most_one h hblk (w := (a, i)) hab hne hj1 hj2
  · obtain ⟨j, hj⟩ := exists_nbr h hblk hab i
    exact Finset.card_pos.2 ⟨j, by simpa using hj⟩

include h hblk in
theorem nbr_unique {a b : Fin 11} (hab : a ≠ b) {i j j' : Fin 9}
    (h1 : H.Adj (a, i) (b, j)) (h2 : H.Adj (a, i) (b, j')) : j = j' := by
  by_contra hne
  exact at_most_one h hblk (w := (a, i)) hab hne h1 h2

end ConwayLean.Grid
