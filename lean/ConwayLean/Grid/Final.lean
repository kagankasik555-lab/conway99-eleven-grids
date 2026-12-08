import ConwayLean.Grid.Normalize
import Std.Tactic.BVDecide.LRAT.Checker

/-!
# No srg(99,14,1,2) is a union of eleven 3×3 grids with anti-isomorphic matchings

`Γ₉` (the 3×3 rook graph) has vertex set `Fin 9`, position `i` in row `i / 3` and column `i % 3`;
`g9 i j = true` iff `i ≠ j` and `i, j` share a row or a column (`g9_iff`).

Hypotheses on a graph `G` on a vertex type `V`:
* `G` is an srg(99,14,1,2);
* `lab : Fin 11 × Fin 9 → V` is a bijection such that each block `{lab (a, i) | i}` induces `Γ₉`
  through `i ↦ lab (a, i)` (`hblk`), so `V` is partitioned into eleven induced copies of `Γ₉`;
* every inter-block matching is an anti-isomorphism (`hanti`): if `lab (a, i) ~ lab (b, j)` and
  `lab (a, i') ~ lab (b, j')` with `a ≠ b`, `i ≠ i'`, `j ≠ j'`, then `i, i'` are adjacent in `Γ₉`
  iff `j, j'` are not. (By the block lemma the edges between two blocks form a perfect matching;
  this says that the matching maps adjacent pairs to non-adjacent pairs and vice versa.)

`no_anti_grid_of_unsat`: if the grid CNF `Grid.cnf` is unsatisfiable, no such `G` exists.
`no_anti_grid_of_check`: the same, assuming that Lean core's verified LRAT checker accepts some
proof for `Grid.cnf`. The executable `gridcheck check <proof>` evaluates exactly that check.
-/

namespace ConwayLean.Grid

open SimpleGraph Finset Std.Tactic.BVDecide

theorem g9_iff (i j : Fin 9) :
    g9 i j = true ↔ i ≠ j ∧ (i.val / 3 = j.val / 3 ∨ i.val % 3 = j.val % 3) := by
  revert i j; decide

/-- Transport along a bijection from the standard vertices. -/
theorem comap_srg {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : GV → V} (hf : Function.Bijective f) (h : G.IsSRGWith 99 14 1 2) :
    (G.comap f).IsSRGWith 99 14 1 2 := by
  have cfb : ∀ (q : V → Prop) [DecidablePred q],
      (univ.filter (fun y => q (f y))).card = (univ.filter q).card := by
    intro q _
    apply Finset.card_bij (fun y _ => f y)
    · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy
    · intro y₁ _ y₂ _ e; exact hf.1 e
    · intro u hu
      obtain ⟨y, rfl⟩ := hf.2 u
      exact ⟨y, by simpa using hu, rfl⟩
  classical
  exact {
    card := card_GV
    regular := by
      intro v
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
      have : (univ.filter ((G.comap f).Adj v)) = univ.filter (fun y => G.Adj (f v) (f y)) := by
        ext y; simp
      rw [this, cfb (G.Adj (f v)), ← neighborFinset_eq_filter, card_neighborFinset_eq_degree,
        h.regular]
    of_adj := by
      intro v w hvw
      rw [Reduction.card_commonNeighbors_eq_filter]
      have : (univ.filter fun u => (G.comap f).Adj v u ∧ (G.comap f).Adj w u) =
          univ.filter (fun y => G.Adj (f v) (f y) ∧ G.Adj (f w) (f y)) := by ext y; simp
      rw [this, cfb (fun u => G.Adj (f v) u ∧ G.Adj (f w) u),
        ← Reduction.card_commonNeighbors_eq_filter, h.of_adj _ _ hvw]
    of_not_adj := by
      intro v w hne hvw
      rw [Reduction.card_commonNeighbors_eq_filter]
      have : (univ.filter fun u => (G.comap f).Adj v u ∧ (G.comap f).Adj w u) =
          univ.filter (fun y => G.Adj (f v) (f y) ∧ G.Adj (f w) (f y)) := by ext y; simp
      rw [this, cfb (fun u => G.Adj (f v) u ∧ G.Adj (f w) u),
        ← Reduction.card_commonNeighbors_eq_filter, h.of_not_adj (fun e => hne (hf.1 e)) hvw] }

/-- The statement on the standard vertices. -/
theorem no_anti_grid_std (hunsat : cnf.Unsat) (H : SimpleGraph GV) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) (hblk : Blk H) (hanti : Anti H) : False := by
  obtain ⟨H', _, h', b', a', f', s'⟩ := exists_normalized h hblk hanti
  exact no_normalized_of_unsat h' b' a' f' s' hunsat

/-- **Theorem 4.1 of the note, from the unsatisfiability of the grid CNF.** -/
theorem no_anti_grid_of_unsat (hunsat : cnf.Unsat) {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.IsSRGWith 99 14 1 2) (lab : Fin 11 × Fin 9 → V)
    (hlab : Function.Bijective lab)
    (hblk : ∀ a i j, G.Adj (lab (a, i)) (lab (a, j)) ↔ g9 i j = true)
    (hanti : ∀ a b, a ≠ b → ∀ i i' j j', i ≠ i' → j ≠ j' → G.Adj (lab (a, i)) (lab (b, j)) →
      G.Adj (lab (a, i')) (lab (b, j')) → g9 i i' = !g9 j j') : False := by
  classical
  exact no_anti_grid_std hunsat (G.comap lab) (comap_srg hlab h)
    (fun a i j => by simpa using hblk a i j)
    (fun a b hab i i' j j' hii hjj h1 h2 => hanti a b hab i i' j j' hii hjj h1 h2)

/-- **Theorem 4.1 of the note, from a passing run of Lean core's verified LRAT checker.** -/
theorem no_anti_grid_of_check (hcheck : ∃ p, LRAT.check p cnf = true) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.IsSRGWith 99 14 1 2)
    (lab : Fin 11 × Fin 9 → V) (hlab : Function.Bijective lab)
    (hblk : ∀ a i j, G.Adj (lab (a, i)) (lab (a, j)) ↔ g9 i j = true)
    (hanti : ∀ a b, a ≠ b → ∀ i i' j j', i ≠ i' → j ≠ j' → G.Adj (lab (a, i)) (lab (b, j)) →
      G.Adj (lab (a, i')) (lab (b, j')) → g9 i i' = !g9 j j') : False := by
  obtain ⟨p, hp⟩ := hcheck
  exact no_anti_grid_of_unsat (LRAT.check_sound _ _ hp) G h lab hlab hblk hanti

end ConwayLean.Grid
