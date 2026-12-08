import ConwayLean.Local
import ConwayLean.Model

/-!
# From a putative srg(99,14,1,2) to a solution of the model constraints

Hypotheses: `G` is an srg(99,14,1,2), `v` a vertex, `σ` an automorphism with `σ v = v`, and
`e : Fin 14 → V` an injective labelling of neighbours of `v` with `e i ~ e (mate i)` such that
`σ (e i) = e (π i)`.

Conclusion (`model_sat`): the assignment `a (yv k k') := [w k ~ w k']`, where `w k` is the outer
vertex labelled by the pair `pr k`, satisfies every constraint in `srgCs` and every clause in
`invClauses (outerPerm π)`, provided `π` maps each label pair to the pair `outerPerm π` names
(`PairImage π`, a finite check).
-/

namespace ConwayLean.Reduction

open SimpleGraph Finset ConwayLean.Model ConwayLean.Enc

/-- `outerPerm π k` is the label of the image pair `{π a, π b}` of `pr k = (a, b)`. -/
def PairImage (π : Fin 14 → Fin 14) : Prop :=
  ∀ k : Fin 84, pr (outerPerm π k) = (π (pr k).1, π (pr k).2) ∨
    pr (outerPerm π k) = (π (pr k).2, π (pr k).1)

instance (π : Fin 14 → Fin 14) : Decidable (PairImage π) := by unfold PairImage; infer_instance

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ## Counting over the standard vertices -/

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem countP_allV (p : Vtx → Prop) [DecidablePred p] :
    allV.countP (fun y => decide (p y)) = (Finset.univ.filter p).card := by
  show allV.countP (fun y => decide (p y)) = (allV.toFinset.filter p).card
  have hf := List.toFinset_filter allV (fun y => decide (p y))
  simp only [decide_eq_true_eq] at hf
  rw [← hf, List.toFinset_card_of_nodup (allV_nodup.filter _), List.countP_eq_length_filter]

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem card_filter_comp {f : Vtx → V} (hf : Function.Bijective f) (q : V → Prop)
    [DecidablePred q] :
    (Finset.univ.filter (fun y => q (f y))).card = (Finset.univ.filter q).card := by
  apply Finset.card_bij (fun y _ => f y)
  · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy
  · intro y₁ _ y₂ _ h; exact hf.1 h
  · intro u hu
    obtain ⟨y, rfl⟩ := hf.2 u
    exact ⟨y, by simpa using hu, rfl⟩

omit [DecidableEq V] in
theorem card_commonNeighbors_eq_filter (x z : V) :
    Fintype.card (G.commonNeighbors x z) =
      (Finset.univ.filter (fun u => G.Adj x u ∧ G.Adj z u)).card := by
  rw [← Set.toFinset_card]
  congr 1
  ext u
  simp [mem_commonNeighbors]

/-- The map from standard vertices to `V`. -/
def toV (v : V) (e : Fin 14 → V) (w : Fin 84 → V) : Vtx → V
  | .root => v
  | .inner i => e i
  | .outer k => w k

section hyp

variable (h : G.IsSRGWith 99 14 1 2) (v : V) (e : Fin 14 → V) (he : Function.Injective e)
  (hadj : ∀ i, G.Adj v (e i)) (hmate : ∀ i, G.Adj (e i) (e (mate i)))

include h hadj hmate he in
theorem e_adj_iff (i j : Fin 14) : G.Adj (e i) (e j) ↔ j = mate i := by
  constructor
  · intro hij
    obtain ⟨u, _, huniq⟩ := unique_mate h (hadj i)
    have h1 := huniq (e j) ⟨hadj j, hij⟩
    have h2 := huniq (e (mate i)) ⟨hadj (mate i), hmate i⟩
    exact he (h1.trans h2.symm)
  · rintro rfl; exact hmate i

include he in
theorem e_ne_pr (k : Fin 84) : e (pr k).1 ≠ e (pr k).2 := by
  intro hk
  have := he hk
  have := (pr_spec k).1
  omega

include h hadj hmate he in
theorem e_nonadj_pr (k : Fin 84) : ¬ G.Adj (e (pr k).1) (e (pr k).2) := by
  rw [e_adj_iff h v e he hadj hmate]
  exact (pr_spec k).2

/-- Specification of the outer vertex with label `k`. -/
def OuterSpec (w : Fin 84 → V) : Prop :=
  ∀ k, v ≠ w k ∧ ¬ G.Adj v (w k) ∧
    ∀ y, (G.Adj v y ∧ G.Adj (w k) y) ↔ (y = e (pr k).1 ∨ y = e (pr k).2)

include h hadj hmate he in
theorem exists_outer : ∃ w : Fin 84 → V, OuterSpec (G := G) v e w := by
  have hex : ∀ k : Fin 84, ∃ x, v ≠ x ∧ ¬ G.Adj v x ∧
      ∀ y, (G.Adj v y ∧ G.Adj x y) ↔ (y = e (pr k).1 ∨ y = e (pr k).2) := fun k =>
    outer_surjective h (hadj _) (hadj _) (e_ne_pr e he k) (e_nonadj_pr h v e he hadj hmate k)
  choose w hw using hex
  exact ⟨w, hw⟩

variable {w : Fin 84 → V} (hw : OuterSpec (G := G) v e w)

include he hadj hw in
theorem w_adj_e (i : Fin 14) (k : Fin 84) : G.Adj (w k) (e i) ↔ inPair i k = true := by
  have := ((hw k).2.2 (e i))
  simp only [hadj i, true_and] at this
  rw [this, inPair, decide_eq_true_iff]
  constructor
  · rintro (h1 | h1)
    · exact Or.inl (he h1)
    · exact Or.inr (he h1)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

include he hw in
theorem w_inj {k k' : Fin 84} (hkk : w k = w k') : k = k' := by
  have hlab : ∀ y, (y = e (pr k).1 ∨ y = e (pr k).2) ↔ (y = e (pr k').1 ∨ y = e (pr k').2) := by
    intro y; rw [← (hw k).2.2 y, ← (hw k').2.2 y, hkk]
  have h1 := (hlab (e (pr k).1)).1 (Or.inl rfl)
  have h2 := (hlab (e (pr k).2)).1 (Or.inr rfl)
  have h3 := (hlab (e (pr k').1)).2 (Or.inl rfl)
  have h4 := (hlab (e (pr k').2)).2 (Or.inr rfl)
  have s1 := (pr_spec k).1
  have s2 := (pr_spec k').1
  have hp : pr k = pr k' := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      rcases h4 with h4 | h4 <;>
      (have h1 := he h1; have h2 := he h2; have h3 := he h3; have h4 := he h4) <;>
      (apply Prod.ext <;> omega)
  rw [← pidx_pr k, ← pidx_pr k', hp]

include hadj he hw in
theorem toV_injective : Function.Injective (toV v e w) := by
  have hev : ∀ i, v ≠ e i := fun i => G.ne_of_adj (hadj i)
  have hew : ∀ i k, e i ≠ w k := fun i k hik => (hw k).2.1 (hik ▸ hadj i)
  intro x y hxy
  cases x <;> cases y <;> simp only [toV] at hxy
  · rfl
  · exact absurd hxy (hev _)
  · exact absurd hxy (hw _).1
  · exact absurd hxy.symm (hev _)
  · rw [he hxy]
  · exact absurd hxy (hew _ _)
  · exact absurd hxy.symm (hw _).1
  · exact absurd hxy.symm (hew _ _)
  · rw [w_inj v e he hw hxy]

include h hadj he hw in
theorem toV_bijective : Function.Bijective (toV v e w) :=
  (Fintype.bijective_iff_injective_and_card _).2
    ⟨toV_injective v e he hadj hw, by rw [card_Vtx, h.card]⟩

/-- The assignment of the input variables read off from `G`. -/
noncomputable def alpha (w : Fin 84 → V) : Nat → Bool := fun n =>
  if hn : n < 7056 then decide (G.Adj (w ⟨n / 84, by omega⟩) (w ⟨n % 84, by omega⟩)) else false

omit [Fintype V] [DecidableEq V] in
theorem alpha_yv (k k' : Fin 84) : alpha (G := G) w (yv k k') = decide (G.Adj (w k) (w k')) := by
  unfold alpha
  rw [dif_pos (yv_lt k k')]
  have h1 := (min k k').isLt
  have h2 := (max k k').isLt
  have hd : yv k k' / 84 = (min k k').val := by unfold yv; omega
  have hm : yv k k' % 84 = (max k k').val := by unfold yv; omega
  have e1 : (⟨yv k k' / 84, by omega⟩ : Fin 84) = min k k' := Fin.ext hd
  have e2 : (⟨yv k k' % 84, by omega⟩ : Fin 84) = max k k' := Fin.ext hm
  simp only [e1, e2]
  rcases le_total k k' with hk | hk
  · rw [min_eq_left hk, max_eq_right hk]
  · rw [min_eq_right hk, max_eq_left hk]
    exact decide_eq_decide.2 (G.adj_comm _ _)

include h hadj hmate he hw in
theorem sadj_eval (x z : Vtx) :
    (sadj x z).eval (alpha (G := G) w) = decide (G.Adj (toV v e w x) (toV v e w z)) := by
  have hea := e_adj_iff h v e he hadj hmate
  have hwe := w_adj_e v e he hadj hw
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  cases x <;> cases z <;> simp only [sadj, toV, Atom.eval]
  · simp
  · simp [hadj]
  · simp [(hw _).2.1]
  · simp [(hadj _).symm]
  · simp [hea]
  · rw [G.adj_comm, hwe]
  · simp only [G.adj_comm (w _) v]; simp [(hw _).2.1]
  · rw [hwe]
  · rename_i k k'
    by_cases hk : k = k'
    · subst hk; simp [Atom.eval]
    · simp only [hk, if_false, Atom.eval, evalLit, alpha_yv]; simp

include h hadj hmate he hw in
theorem srgCs_hold : ∀ c ∈ srgCs, c.holds (alpha (G := G) w) := by
  have hf := toV_bijective h v e he hadj hw
  have hse := sadj_eval h v e he hadj hmate hw
  intro c hc
  simp only [srgCs, List.mem_append, List.mem_map] at hc
  rcases hc with ⟨⟨x, z⟩, hp, rfl⟩ | ⟨x, _, rfl⟩
  · have hxz : x ≠ z := ne_of_mem_pairsOf allV_nodup hp
    have hfxz : toV v e w x ≠ toV v e w z := fun h' => hxz (hf.1 h')
    simp only [Constraint.holds, pairC, List.countP_append, List.countP_map]
    have hcount : allV.countP ((fun t => t.eval (alpha (G := G) w)) ∘
        fun y => andA (sadj x y) (sadj z y)) =
        Fintype.card (G.commonNeighbors (toV v e w x) (toV v e w z)) := by
      have : ((fun t => t.eval (alpha (G := G) w)) ∘ fun y => andA (sadj x y) (sadj z y)) =
          fun y => decide (G.Adj (toV v e w x) (toV v e w y) ∧ G.Adj (toV v e w z) (toV v e w y)) := by
        funext y
        simp only [Function.comp, eval_andA, hse, Bool.decide_and]
      rw [this, countP_allV, card_commonNeighbors_eq_filter,
        card_filter_comp hf (fun u => G.Adj (toV v e w x) u ∧ G.Adj (toV v e w z) u)]
    rw [hcount]
    simp only [List.countP_singleton, Atom.eval_toTerm, hse]
    by_cases hadjxz : G.Adj (toV v e w x) (toV v e w z)
    · rw [h.of_adj _ _ hadjxz]; simp [hadjxz]
    · rw [h.of_not_adj hfxz hadjxz]; simp [hadjxz]
  · simp only [Constraint.holds, degC, List.countP_map]
    have : ((fun t => t.eval (alpha (G := G) w)) ∘ fun y => (sadj x y).toTerm) =
        fun y => decide (G.Adj (toV v e w x) (toV v e w y)) := by
      funext y; simp only [Function.comp, Atom.eval_toTerm, hse]
    rw [this, countP_allV, card_filter_comp hf (fun u => G.Adj (toV v e w x) u),
      ← neighborFinset_eq_filter, card_neighborFinset_eq_degree, h.regular (toV v e w x)]

/-! ## Invariance -/

variable (σ : G ≃g G) (hσv : σ v = v) (π : Fin 14 → Fin 14) (hσ : ∀ i, σ (e i) = e (π i))
  (hπ : PairImage π)

include h hadj hmate he hw hσv hσ hπ in
theorem sigma_w (k : Fin 84) : σ (w k) = w (outerPerm π k) := by
  have hne : v ≠ σ (w k) := by
    intro hvw
    apply (hw k).1
    apply σ.injective
    rw [hσv, hvw]
  have hn : ¬ G.Adj v (σ (w k)) := by
    intro ha
    rw [← hσv, σ.map_rel_iff] at ha
    exact (hw k).2.1 ha
  apply outer_injective h hne (hw _).1 hn
  intro x
  rw [(hw _).2.2 x]
  obtain ⟨y, rfl⟩ := σ.surjective x
  have e1 : G.Adj v (σ y) ↔ G.Adj v y := by rw [← hσv, σ.map_rel_iff, hσv]
  rw [e1, σ.map_rel_iff, (hw k).2.2 y]
  rcases hπ k with hp | hp <;> rw [hp] <;> simp only [← hσ, σ.injective.eq_iff] <;> tauto

include h hadj hmate he hw hσv hσ hπ in
theorem invClauses_hold :
    ∀ cl ∈ invClauses (outerPerm π), evalC (alpha (G := G) w) cl = true := by
  intro cl hcl
  simp only [invClauses, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hcl
  obtain ⟨⟨k, k'⟩, _, hcl⟩ := hcl
  have heq : alpha (G := G) w (yv (outerPerm π k) (outerPerm π k')) =
      alpha (G := G) w (yv k k') := by
    rw [alpha_yv, alpha_yv]
    apply decide_eq_decide.2
    rw [← sigma_w h v e he hadj hmate hw σ hσv π hσ hπ,
      ← sigma_w h v e he hadj hmate hw σ hσv π hσ hπ, σ.map_rel_iff]
  rcases hcl with rfl | rfl <;>
    simp only [evalC, List.any_cons, List.any_nil, evalLit, heq] <;>
    cases alpha (G := G) w (yv k k') <;> rfl

end hyp

/-- **Reduction.** An srg(99,14,1,2) with an automorphism fixing `v` that acts on a
matching-adapted labelling of `N(v)` as `π` gives a solution of the model constraints. -/
theorem model_sat (h : G.IsSRGWith 99 14 1 2) (v : V) (σ : G ≃g G) (hσv : σ v = v)
    (e : Fin 14 → V) (he : Function.Injective e) (hadj : ∀ i, G.Adj v (e i))
    (hmate : ∀ i, G.Adj (e i) (e (mate i))) (π : Fin 14 → Fin 14)
    (hσ : ∀ i, σ (e i) = e (π i)) (hπ : PairImage π) :
    ∃ a : Nat → Bool, (∀ c ∈ srgCs, c.holds a) ∧
      ∀ cl ∈ invClauses (outerPerm π), evalC a cl = true := by
  obtain ⟨w, hw⟩ := exists_outer h v e he hadj hmate
  exact ⟨alpha (G := G) w, srgCs_hold h v e he hadj hmate hw,
    invClauses_hold h v e he hadj hmate hw σ hσv π hσ hπ⟩

omit [Fintype V] [DecidableEq V] in
theorem alpha_decode (w : Fin 84 → V) (n : Nat) (hn : n < 7056) :
    alpha (G := G) w n =
      alpha (G := G) w (yv ⟨n / 84 % 84, Nat.mod_lt _ (by decide)⟩ ⟨n % 84, Nat.mod_lt _ (by decide)⟩) := by
  rw [alpha_yv]
  unfold alpha
  rw [dif_pos hn]
  have e1 : (⟨n / 84, by omega⟩ : Fin 84) = ⟨n / 84 % 84, Nat.mod_lt _ (by decide)⟩ :=
    Fin.ext (by simp only; omega)
  rw [e1]

/-- **Reduction, with invariance.** As `model_sat`, but also returns that the assignment is
invariant under `outerPerm π` and depends only on the decoded pair. -/
theorem model_sat_inv (h : G.IsSRGWith 99 14 1 2) (v : V) (σ : G ≃g G) (hσv : σ v = v)
    (e : Fin 14 → V) (he : Function.Injective e) (hadj : ∀ i, G.Adj v (e i))
    (hmate : ∀ i, G.Adj (e i) (e (mate i))) (π : Fin 14 → Fin 14)
    (hσ : ∀ i, σ (e i) = e (π i)) (hπ : PairImage π) :
    ∃ a : Nat → Bool, (∀ c ∈ srgCs, c.holds a) ∧
      (∀ k k' : Fin 84, a (yv (outerPerm π k) (outerPerm π k')) = a (yv k k')) ∧
      (∀ n, n < 7056 → a n =
        a (yv ⟨n / 84 % 84, Nat.mod_lt _ (by decide)⟩ ⟨n % 84, Nat.mod_lt _ (by decide)⟩)) := by
  obtain ⟨w, hw⟩ := exists_outer h v e he hadj hmate
  refine ⟨alpha (G := G) w, srgCs_hold h v e he hadj hmate hw, fun k k' => ?_,
    fun n hn => alpha_decode w n hn⟩
  rw [alpha_yv, alpha_yv]
  apply decide_eq_decide.2
  rw [← sigma_w h v e he hadj hmate hw σ hσv π hσ hπ,
    ← sigma_w h v e he hadj hmate hw σ hσv π hσ hπ, σ.map_rel_iff]

end ConwayLean.Reduction
