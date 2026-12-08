import ConwayLean.Reduction
import ConwayDefs.Grid

/-!
# The grid model: basic facts

`allV` lists every standard vertex once; `alpha H` reads an assignment of the input atoms off a
graph `H` on the standard vertices; under the block hypothesis, the symbolic adjacency `sadj`
evaluates to the adjacency of `H` (`sadj_eval`).
-/

namespace ConwayLean.Grid

open Enc Model SimpleGraph Finset

/-! ## Γ₉ -/

theorem g9_symm (i j : Fin 9) : g9 i j = g9 j i := by revert i j; decide
theorem g9_irrefl (i : Fin 9) : g9 i i = false := by revert i; decide
theorem g9_deg (i : Fin 9) : (univ.filter fun j => g9 i j = true).card = 4 := by revert i; decide
theorem g9_third : ∀ i j : Fin 9, g9 i j = true → ∃ k, g9 i k = true ∧ g9 j k = true := by decide
theorem g9_two : ∀ i j : Fin 9, i ≠ j → g9 i j = false →
    ∃ k k', k ≠ k' ∧ g9 i k = true ∧ g9 j k = true ∧ g9 i k' = true ∧ g9 j k' = true := by decide
theorem g9_ne {i j : Fin 9} (h : g9 i j = true) : i ≠ j := by
  rintro rfl; rw [g9_irrefl] at h; cases h

/-! ## Standard vertices -/

theorem mem_allV (x : GV) : x ∈ allV := by
  obtain ⟨a, i⟩ := x
  simp [allV, List.mem_flatMap, List.mem_finRange]

theorem allV_nodup : allV.Nodup := by decide

theorem countP_allV (p : GV → Prop) [DecidablePred p] :
    allV.countP (fun y => decide (p y)) = (univ.filter p).card := by
  have hset : allV.toFinset = univ := Finset.eq_univ_iff_forall.2 fun x => List.mem_toFinset.2 (mem_allV x)
  have hf := List.toFinset_filter allV (fun y => decide (p y))
  simp only [decide_eq_true_eq, hset] at hf
  rw [← hf, List.toFinset_card_of_nodup (allV_nodup.filter _), List.countP_eq_length_filter]

theorem card_GV : Fintype.card GV = 99 := by simp

/-! ## The assignment read off a graph -/

theorem xv_lt (a b : Fin 11) (i j : Fin 9) : xv a b i j < N0 := by
  unfold xv N0; have := a.isLt; have := b.isLt; have := i.isLt; have := j.isLt; omega

/-- Decoding an input atom `n < N0` as the pair of standard vertices of `xv`. -/
def dec (n : Nat) : GV × GV :=
  ((⟨n / 81 / 11 % 11, Nat.mod_lt _ (by decide)⟩, ⟨n % 81 / 9 % 9, Nat.mod_lt _ (by decide)⟩),
   (⟨n / 81 % 11, Nat.mod_lt _ (by decide)⟩, ⟨n % 9, Nat.mod_lt _ (by decide)⟩))

theorem dec_xv (a b : Fin 11) (i j : Fin 9) : dec (xv a b i j) = ((a, i), (b, j)) := by
  have ha := a.isLt; have hb := b.isLt; have hi := i.isLt; have hj := j.isLt
  simp only [dec, xv, Prod.mk.injEq]
  refine ⟨⟨Fin.ext ?_, Fin.ext ?_⟩, Fin.ext ?_, Fin.ext ?_⟩ <;> simp only <;> omega

variable (H : SimpleGraph GV) [DecidableRel H.Adj]

def alpha (n : Nat) : Bool := decide (H.Adj (dec n).1 (dec n).2)

theorem alpha_xv (a b : Fin 11) (i j : Fin 9) :
    alpha H (xv a b i j) = decide (H.Adj (a, i) (b, j)) := by
  simp only [alpha, dec_xv]

variable {H}

theorem sadj_eval (hblk : ∀ a i j, H.Adj (a, i) (a, j) ↔ g9 i j = true) (x z : GV) :
    (sadj x z).eval (alpha H) = decide (H.Adj x z) := by
  obtain ⟨a, i⟩ := x; obtain ⟨b, j⟩ := z
  unfold sadj
  by_cases hab : a = b
  · subst hab; simp only [ite_true, Atom.eval]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hblk]
  · simp only [hab, ite_false]
    by_cases hlt : a < b
    · simp only [hlt, ite_true, Atom.eval, evalLit, alpha_xv]; simp
    · simp only [hlt, ite_false, Atom.eval, evalLit, alpha_xv]
      rw [beq_true]; exact decide_eq_decide.2 (H.adj_comm _ _)

end ConwayLean.Grid
