import ConwayLean.Encode
import Mathlib.Data.Fintype.Card
import ConwayDefs.Model

/-!
# The point-local model of srg(99,14,1,2) as exact-count constraints

Standard vertex set `Vtx`: the root, 14 inner vertices `inner i` (matching `i ↔ mate i`), and
84 outer vertices `outer k` labelled by the non-matched pairs `pr k = (a, b)`, `a < b`.
`sadj x z` is the adjacency between standard vertices: a constant, except between two
distinct outer vertices, where it is the input variable `yv k k'` (symmetric in `k, k'`).

`srgCs` lists, for every pair `x ≠ z`, "#common neighbours + [x ~ z] = 2" (that is,
`λ = 1`, `μ = 2`), and for every `x`, "degree = 14".
`invClauses πo` says that the outer adjacency is invariant under a permutation `πo` of labels.
-/

namespace ConwayLean.Model

open Enc

theorem pr_spec : ∀ k : Fin 84, (pr k).1 < (pr k).2 ∧ (pr k).2 ≠ mate (pr k).1 := by decide

theorem pidx_pr : ∀ k : Fin 84, pidx (pr k).1 (pr k).2 = k := by decide

theorem pr_pidx : ∀ a b : Fin 14, a < b → b ≠ mate a → pr (pidx a b) = (a, b) := by decide

theorem mate_ne (i : Fin 14) : mate i ≠ i := by
  intro h; have := congrArg Fin.val h; simp [mate] at this; split at this <;> omega

theorem mate_mate (i : Fin 14) : mate (mate i) = i := by
  apply Fin.ext; simp only [mate]; split <;> split <;> omega

/-! ## Standard vertices -/

theorem mem_allV (x : Vtx) : x ∈ allV := by
  cases x <;> simp [allV, List.mem_finRange]

theorem allV_nodup : allV.Nodup := by
  unfold allV
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨List.nodup_singleton _, (List.nodup_finRange 14).map (fun _ _ h => by cases h; rfl),
    ?_⟩, (List.nodup_finRange 84).map (fun _ _ h => by cases h; rfl), ?_⟩
  · intro x hx y hy; simp at hx hy; subst hx; obtain ⟨_, rfl⟩ := hy; simp
  · intro x hx y hy
    simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_finRange, true_and] at hx hy
    obtain ⟨_, rfl⟩ := hy
    rcases hx with rfl | ⟨_, rfl⟩ <;> simp

theorem allV_length : allV.length = 99 := by simp [allV]

instance : Fintype Vtx := ⟨allV.toFinset, fun x => List.mem_toFinset.2 (mem_allV x)⟩

theorem card_Vtx : Fintype.card Vtx = 99 := by
  show allV.toFinset.card = 99
  rw [List.toFinset_card_of_nodup allV_nodup, allV_length]

/-! ## Symbolic adjacency -/

theorem Atom.eval_toTerm (a : Nat → Bool) (x : Atom) : x.toTerm.eval a = x.eval a := by
  cases x <;> rfl

theorem eval_andA (a : Nat → Bool) (x y : Atom) : (andA x y).eval a = (x.eval a && y.eval a) := by
  rcases x with b | l <;> rcases y with c | l'
  · rfl
  · cases b <;> simp [andA, Atom.eval, Term.eval]
  · cases c <;> simp [andA, Atom.eval, Term.eval]
  · rfl

theorem yv_lt (k k' : Fin 84) : yv k k' < 7056 := by
  unfold yv
  have h1 := (min k k').isLt
  have h2 := (max k k').isLt
  omega

/-! ## Constraints -/

theorem ne_of_mem_pairsOf {α : Type} {l : List α} (hl : l.Nodup) {x y : α}
    (h : (x, y) ∈ pairsOf l) : x ≠ y := by
  induction l with
  | nil => cases h
  | cons z zs ih =>
    rw [List.nodup_cons] at hl
    simp only [pairsOf, List.mem_append, List.mem_map] at h
    rcases h with ⟨w, hw, he⟩ | h
    · cases he; intro hxy; subst hxy; exact hl.1 hw
    · exact ih hl.2 h

/-! ## Well-formedness -/

theorem sadj_vars (x z : Vtx) : (sadj x z).toTerm.VarsLt 7056 ∧
    ∀ l, sadj x z = .lit l → l.1 < 7056 := by
  cases x <;> cases z <;> simp only [sadj] <;> (try split) <;>
    simp [Atom.toTerm, Term.VarsLt, yv_lt]

theorem andA_vars (x y : Atom) (hx : ∀ l, x = .lit l → l.1 < 7056)
    (hy : ∀ l, y = .lit l → l.1 < 7056) : (andA x y).VarsLt 7056 := by
  rcases x with b | l <;> rcases y with c | l' <;> simp only [andA] <;> (try split) <;>
    simp_all [Term.VarsLt]

theorem srgCs_wf : ∀ c ∈ srgCs, ∀ t ∈ c.terms, t.VarsLt 7056 := by
  intro c hc t ht
  simp only [srgCs, List.mem_append, List.mem_map] at hc
  rcases hc with ⟨p, _, rfl⟩ | ⟨x, _, rfl⟩
  · simp only [pairC, List.mem_append, List.mem_map, List.mem_singleton] at ht
    rcases ht with ⟨y, _, rfl⟩ | rfl
    · exact andA_vars _ _ (sadj_vars _ _).2 (sadj_vars _ _).2
    · exact (sadj_vars _ _).1
  · simp only [degC, List.mem_map] at ht
    obtain ⟨y, _, rfl⟩ := ht
    exact (sadj_vars _ _).1

theorem invClauses_wf (πo : Fin 84 → Fin 84) : ∀ cl ∈ invClauses πo, ∀ l ∈ cl, l.1 < 7056 := by
  intro cl hcl l hl
  simp only [invClauses, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hcl
  obtain ⟨p, _, rfl | rfl⟩ := hcl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
    rcases hl with rfl | rfl <;> exact yv_lt _ _

end ConwayLean.Model

namespace ConwayLean.Model

end ConwayLean.Model
