module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damilola Fasiku, Wentao Tang, "A
   Decomposition-Based Data-Driven Branch-and-Bound Approach for Black-Box Global Optimization",
   arXiv:2610.20539, https://arxiv.org/abs/2610.20539. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Set.ProjIcc
public import Papers.arxiv_2610_20539.Defs

import Mathlib.Topology.Order.Compact

/-!
# Lower-Bounding Reduction, Proposition 2, and Appendix A Pruning

Formalizes Section 3.2, Proposition 2, and Appendix A of `arXiv:2610.20539`.

## Main declarations

* `quad1D`, `quad1DMinimizer`, `quad1DMinVal`: closed-form 1D convex quadratic box minimization.
* `separableQuadBoxMin`, `reducedModel`, `reducedPartitionFn`, `aggregateCouplingModel`:
  separable box quadratic minimization, private-variable elimination, and coupling aggregation.
* `blockEnvelope`, `globalReducedFn`, `nodeLowerBound`, `nodeLowerBound_eq_partition_combination`:
  block envelopes, node lower bound, and partition-combination equivalence.
* `blockEnvelope_le_blockFun`, `reduced_lb_validity`: validity of the reduced node lower bound.
* `partitionDiff`, `dominance_of_min_nonneg`, `nodeLowerBound_erase_of_dominated`, `auxBBBound`,
  `auxBBBound_le_completion`, `auxBB_prune`, `auxBB_prune_of_best_evaluated`,
  `auxBB_prune_of_best_evaluated_quad`: Appendix A dominance pruning and auxiliary B&B.

## Source correspondence

* Section 3.2 (Eq. `(23)–(29)`): `quad1DMinimizer`, `reducedPartitionFn`, `reducedModel`,
  `blockEnvelope`, `globalReducedFn`, `nodeLowerBound`, `nodeLowerBound_eq_partition_combination`.
* Section 4.2, Proposition 2 (Eq. `(53)–(54)`): `blockEnvelope_le_blockFun`,
  `reduced_lb_validity`.
* Appendix A (Eq. `(83)–(89)`): `aggregateCouplingModel`, `dominance_of_min_nonneg`,
  `nodeLowerBound_erase_of_dominated`, `auxBBBound`, `auxBBBound_le_completion`, `auxBB_prune`,
  `auxBB_prune_of_best_evaluated`, `auxBB_prune_of_best_evaluated_quad`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set
open scoped BigOperators

namespace Papers.arxiv_2610_20539

/-! ### Helper Lemmas -/

private theorem isMinOn_sInf_image {E : Type*} {f : E → ℝ} {S : Set E} {x₀ : E}
    (hx₀ : x₀ ∈ S) (hmin : IsMinOn f S x₀) : sInf (f '' S) = f x₀ :=
  le_antisymm (csInf_le ⟨f x₀, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩ (mem_image_of_mem f hx₀))
    (le_csInf ⟨f x₀, mem_image_of_mem f hx₀⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hmin hy))
private theorem bddBelow_of_continuousOn_boxSet {ι : Type*} {l u : ι → ℝ}
    (hne : (boxSet l u).Nonempty) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContinuousOn f (boxSet l u)) : BddBelow (f '' boxSet l u) :=
  let ⟨x₀, _, hmin⟩ := (isCompact_boxSet l u).exists_isMinOn hne hf
  ⟨f x₀, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
private theorem isCompact_blockCouplingBox {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (k : Fin K) (ls us : Fin ds → ℝ) : IsCompact (P.blockCouplingBox k ls us) := by
  rw [PartiallySeparableObj.blockCouplingBox_def]; exact isCompact_boxSet _ _
private theorem continuousOn_finset_sum {E α : Type*} [TopologicalSpace E] (I : Finset α)
    {f : α → E → ℝ} {S : Set E} (hf : ∀ i ∈ I, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ I, f i x) S := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun x ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private theorem continuousOn_finset_inf' {E ρ : Type*} [TopologicalSpace E] {A : Finset ρ}
    (hA : A.Nonempty) {g : ρ → E → ℝ} {S : Set E} (hg : ∀ r ∈ A, ContinuousOn (g r) S) :
    ContinuousOn (fun x ↦ A.inf' hA (fun r ↦ g r x)) S := by
  classical
  induction hA using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    rw [show (fun x ↦ (Finset.cons a s ha).inf' ⟨a, Finset.mem_cons_self a s⟩
        (fun r ↦ g r x)) = fun x ↦ g a x ⊓ s.inf' hs (fun r ↦ g r x) from
      funext fun x ↦ Finset.inf'_cons hs (f := fun r ↦ g r x)]
    exact (hg a (Finset.mem_cons_self a s)).inf (ih fun r hr ↦ hg r (Finset.mem_cons_of_mem hr))
private theorem sum_inf'_eq_inf'_piFinset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Part : ι → Type*} (A : (i : ι) → Finset (Part i)) (hA : ∀ i, (A i).Nonempty)
    (w : (i : ι) → Part i → ℝ) : ∑ i : ι, (A i).inf' (hA i) (w i) =
      (Fintype.piFinset A).inf' (Fintype.piFinset_nonempty.mpr hA)
        (fun combo ↦ ∑ i : ι, w i (combo i)) := by
  classical
  have hpi := Fintype.piFinset_nonempty.mpr hA
  refine le_antisymm (Finset.le_inf' hpi _ fun c hc ↦ Finset.sum_le_sum fun i _ ↦
      Finset.inf'_le (w i) (Fintype.mem_piFinset.mp hc i)) ?_
  choose combo hmem heq using fun i : ι ↦ Finset.exists_mem_eq_inf' (hA i) (w i)
  exact (Finset.inf'_le _ (Fintype.mem_piFinset.mpr hmem)).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ (heq i).symm)
private theorem sInf_inf'_comm {E γ : Type*} {T : Finset γ} (hT : T.Nonempty) {S : Set E}
    (hS : S.Nonempty) {F : γ → E → ℝ} (hbdd : ∀ c ∈ T, BddBelow ((F c) '' S)) :
    sInf ((fun s ↦ T.inf' hT (fun c ↦ F c s)) '' S) = T.inf' hT (fun c ↦ sInf ((F c) '' S)) := by
  classical
  choose lb hlb using fun c (hc : c ∈ T) ↦ hbdd c hc
  have hbdd_inf : BddBelow ((fun s ↦ T.inf' hT (fun c ↦ F c s)) '' S) := by
    refine ⟨T.inf' hT (fun c ↦ if hc : c ∈ T then lb c hc else 0), fun _ ⟨s, hs, h⟩ ↦ ?_⟩
    obtain ⟨c₀, hc₀, hmin⟩ := Finset.exists_mem_eq_inf' hT (fun c ↦ F c s)
    rw [← h]; dsimp only; rw [hmin]
    have hle : (if hc : c₀ ∈ T then lb c₀ hc else 0) = lb c₀ hc₀ := dite_eq_left hc₀
    exact (Finset.inf'_le _ hc₀).trans (hle.symm ▸ hlb c₀ hc₀ (mem_image_of_mem _ hs))
  refine le_antisymm (Finset.le_inf' hT _ fun c hc ↦ le_csInf (hS.image _)
    fun _ ⟨s, hs, h⟩ ↦ h ▸ (csInf_le hbdd_inf (mem_image_of_mem _ hs)).trans
      (Finset.inf'_le (fun c' ↦ F c' s) hc)) (le_csInf (hS.image _) fun _ ⟨s, hs, h⟩ ↦ ?_)
  obtain ⟨c₀, hc₀, hmin⟩ := Finset.exists_mem_eq_inf' hT (fun c ↦ F c s)
  rw [← h]; dsimp only; rw [hmin]
  exact (Finset.inf'_le (fun c ↦ sInf ((F c) '' S)) hc₀).trans
    (csInf_le (hbdd c₀ hc₀) (mem_image_of_mem _ hs))
private theorem continuous_pairSum {ι κ : Type*} :
    Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ pairSum p.1 p.2) := by
  let e₁ := PiLp.homeomorph 2 (fun _ : ι ↦ ℝ)
  let e₂ := PiLp.homeomorph 2 (fun _ : κ ↦ ℝ)
  let e₁₂ := PiLp.homeomorph 2 (fun _ : ι ⊕ κ ↦ ℝ)
  rw [show (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ pairSum p.1 p.2) =
      fun p ↦ e₁₂.symm (Sum.elim (e₁ p.1) (e₂ p.2)) from funext fun p ↦ by
        ext c; cases c with | inl i => rw [pairSum_inl]; rfl | inr j => rw [pairSum_inr]; rfl]
  exact e₁₂.symm.continuous.comp (continuous_pi fun c ↦ match c with
    | .inl i => (continuous_apply i).comp (e₁.continuous.comp continuous_fst)
    | .inr j => (continuous_apply j).comp (e₂.continuous.comp continuous_snd))
private theorem isCompact_boxProd {ι κ : Type*} {S : Set (EuclideanSpace ℝ ι)}
    {X : Set (EuclideanSpace ℝ κ)} (hS : IsCompact S) (hX : IsCompact X) :
    IsCompact (boxProd S X) := by
  rw [show boxProd S X =
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ pairSum p.1 p.2) '' (S ×ˢ X) by
    ext z; simp only [mem_boxProd, mem_image, mem_prod]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(fstSum z, sndSum z), ⟨h1, h2⟩, pairSum_fst_snd z⟩,
      fun ⟨⟨s, x⟩, ⟨hs, hx⟩, hz⟩ ↦ by subst hz; simp [hs, hx]⟩]
  exact (hS.prod hX).image continuous_pairSum

/-! ### 1. One-Dimensional Convex Quadratic Box Minimization -/

section OneDimMinimization

/-- One-dimensional quadratic objective `a * x^2 + b * x`. -/
def quad1D (a b x : ℝ) : ℝ := a * x ^ 2 + b * x
theorem quad1D_def (a b : ℝ) : quad1D a b = fun x ↦ a * x ^ 2 + b * x := by rfl
@[simp] theorem quad1D_apply (a b x : ℝ) : quad1D a b x = a * x ^ 2 + b * x := by rfl
theorem continuous_quad1D (a b : ℝ) : Continuous (quad1D a b) := by
  rw [quad1D_def]
  exact (continuous_const.mul (continuous_id.pow 2)).add (continuous_const.mul continuous_id)

/-- Closed-form minimizer of `a * x^2 + b * x` over `[l, u]` for `a ≥ 0` and `l ≤ u`. -/
def quad1DMinimizer {l u : ℝ} (hlu : l ≤ u) (a b : ℝ) : ℝ :=
  if 0 < a then (Set.projIcc l u hlu (-b / (2 * a)) : ℝ) else if 0 ≤ b then l else u
theorem quad1DMinimizer_def {l u : ℝ} (hlu : l ≤ u) (a b : ℝ) : quad1DMinimizer hlu a b =
    if 0 < a then (Set.projIcc l u hlu (-b / (2 * a)) : ℝ) else if 0 ≤ b then l else u := by rfl
theorem quad1DMinimizer_of_pos {l u : ℝ} (hlu : l ≤ u) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    quad1DMinimizer hlu a b = (Set.projIcc l u hlu (-b / (2 * a)) : ℝ) :=
  by rw [quad1DMinimizer_def, ite_eq_left ha]
theorem quad1DMinimizer_of_zero {l u : ℝ} (hlu : l ≤ u) (b : ℝ) :
    quad1DMinimizer hlu 0 b = if 0 ≤ b then l else u :=
  by rw [quad1DMinimizer_def, ite_eq_right (lt_irrefl 0)]
theorem quad1DMinimizer_mem_Icc {l u : ℝ} (hlu : l ≤ u) (a b : ℝ) :
    quad1DMinimizer hlu a b ∈ Icc l u := by
  rw [quad1DMinimizer_def]; split_ifs
  · exact (Set.projIcc l u hlu (-b / (2 * a))).2
  · exact left_mem_Icc.mpr hlu
  · exact right_mem_Icc.mpr hlu
theorem isMinOn_quad1DMinimizer {l u : ℝ} (hlu : l ≤ u) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    IsMinOn (quad1D a b) (Icc l u) (quad1DMinimizer hlu a b) := fun x hx ↦ by
  change quad1D a b (quad1DMinimizer hlu a b) ≤ quad1D a b x
  rw [quad1DMinimizer_def]; split_ifs with ha_pos hb
  · set x₀ := -b / (2 * a); set xs := (Set.projIcc l u hlu x₀ : ℝ)
    have h2a : 2 * a ≠ 0 := by linarith
    have hb_eq : b = -2 * a * x₀ := by dsimp [x₀]; field_simp
    have hdiff : quad1D a b x - quad1D a b xs = a * ((x - x₀) ^ 2 - (xs - x₀) ^ 2) := by
      simp only [quad1D_apply, hb_eq]; ring
    have hxs : xs = max l (min u x₀) := Set.coe_projIcc l u hlu x₀
    have hsq : (xs - x₀) ^ 2 ≤ (x - x₀) ^ 2 := by
      rcases le_total x₀ l with hl | hl
      · rw [hxs, min_eq_right (hl.trans hlu), max_eq_left hl]; nlinarith [hx.1]
      · rcases le_total u x₀ with hu | hu
        · rw [hxs, min_eq_left hu, max_eq_right hlu]; nlinarith [hx.2]
        · rw [hxs, min_eq_right hu, max_eq_right hl]; nlinarith [sq_nonneg (x - x₀)]
    linarith [mul_nonneg ha (sub_nonneg.mpr hsq)]
  · simp only [quad1D_apply, le_antisymm (not_lt.mp ha_pos) ha, zero_mul, zero_add]
    exact mul_le_mul_of_nonneg_left hx.1 hb
  · simp only [quad1D_apply, le_antisymm (not_lt.mp ha_pos) ha, zero_mul, zero_add]
    exact mul_le_mul_of_nonpos_left hx.2 (le_of_not_ge hb)
theorem sInf_quad1D_eq {l u : ℝ} (hlu : l ≤ u) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    sInf (quad1D a b '' Icc l u) = quad1D a b (quad1DMinimizer hlu a b) :=
  isMinOn_sInf_image (quad1DMinimizer_mem_Icc hlu a b) (isMinOn_quad1DMinimizer hlu ha b)

/-- Minimum value of `a * x^2 + b * x` over `[l, u]` (equal to `0` if `u < l`). -/
def quad1DMinVal (a b l u : ℝ) : ℝ :=
  if hlu : l ≤ u then quad1D a b (quad1DMinimizer hlu a b) else 0
theorem quad1DMinVal_def (a b l u : ℝ) : quad1DMinVal a b l u =
    if hlu : l ≤ u then quad1D a b (quad1DMinimizer hlu a b) else 0 := by rfl
theorem quad1DMinVal_eq_of_le {l u : ℝ} (hlu : l ≤ u) (a b : ℝ) :
    quad1DMinVal a b l u = quad1D a b (quad1DMinimizer hlu a b) := by
  rw [quad1DMinVal_def, dite_eq_left hlu]
theorem quad1DMinVal_le {l u : ℝ} (hlu : l ≤ u) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    {x : ℝ} (hx : x ∈ Icc l u) : quad1DMinVal a b l u ≤ quad1D a b x :=
  (quad1DMinVal_eq_of_le hlu a b).trans_le (isMinOn_quad1DMinimizer hlu ha b hx)
theorem sInf_quad1D_eq_quad1DMinVal {l u : ℝ} (hlu : l ≤ u) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    sInf (quad1D a b '' Icc l u) = quad1DMinVal a b l u :=
  (sInf_quad1D_eq hlu ha b).trans (quad1DMinVal_eq_of_le hlu a b).symm

end OneDimMinimization

/-! ### 2. Separable Box Quadratic Minimization and Private-Variable Reduction -/

section SeparableMinimization

theorem SeparableQuadModel.continuous_eval {σ : Type*} [Fintype σ]
    (m : SeparableQuadModel σ) : Continuous m.eval := by
  rw [show m.eval = fun z ↦ (∑ i : σ, (m.a i * (z i) ^ 2 + m.b i * z i)) + m.c from
    funext fun z ↦ SeparableQuadModel.eval_def m z, ← continuousOn_univ]
  refine ContinuousOn.add (continuousOn_finset_sum Finset.univ fun i _ ↦ ?_) continuousOn_const
  have hc : Continuous (fun z : EuclideanSpace ℝ σ ↦ z i) := PiLp.continuous_apply 2 _ i
  exact ((continuous_const.mul (hc.pow 2)).add (continuous_const.mul hc)).continuousOn

section
variable {ι : Type*} (m : SeparableQuadModel ι)
/-- Coordinatewise closed-form minimizer of a separable convex quadratic over a box. -/
def separableQuadBoxMin {l u : ι → ℝ} (hlu : ∀ i, l i ≤ u i) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ quad1DMinimizer (hlu i) (m.a i) (m.b i))
theorem separableQuadBoxMin_def {l u : ι → ℝ} (hlu : ∀ i, l i ≤ u i) :
    separableQuadBoxMin m hlu =
      WithLp.toLp 2 (fun i ↦ quad1DMinimizer (hlu i) (m.a i) (m.b i)) := by rfl
@[simp] theorem separableQuadBoxMin_apply {l u : ι → ℝ} (hlu : ∀ i, l i ≤ u i) (i : ι) :
    separableQuadBoxMin m hlu i = quad1DMinimizer (hlu i) (m.a i) (m.b i) := by rfl
theorem separableQuadBoxMin_mem_boxSet {l u : ι → ℝ} (hlu : ∀ i, l i ≤ u i) :
    separableQuadBoxMin m hlu ∈ boxSet l u :=
  mem_boxSet.mpr fun i ↦ by
    rw [separableQuadBoxMin_apply]; exact quad1DMinimizer_mem_Icc (hlu i) (m.a i) (m.b i)
theorem isMinOn_separableQuadBoxMin [Fintype ι] {l u : ι → ℝ} (hlu : ∀ i, l i ≤ u i) :
    IsMinOn m.eval (boxSet l u) (separableQuadBoxMin m hlu) := fun x hx ↦ by
  change m.eval (separableQuadBoxMin m hlu) ≤ m.eval x
  rw [SeparableQuadModel.eval_def, SeparableQuadModel.eval_def]
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) le_rfl
  rw [separableQuadBoxMin_apply]
  exact isMinOn_quad1DMinimizer (hlu i) (m.ha i) (m.b i) (mem_boxSet.mp hx i)
theorem sInf_separableQuadBoxMin_eq [Fintype ι] {l u : ι → ℝ} (hlu : ∀ i, l i ≤ u i) :
    sInf (m.eval '' boxSet l u) = m.eval (separableQuadBoxMin m hlu) :=
  isMinOn_sInf_image (separableQuadBoxMin_mem_boxSet m hlu) (isMinOn_separableQuadBoxMin m hlu)
theorem eval_separableQuadBoxMin [Fintype ι] {l u : ι → ℝ} (hlu : ∀ i, l i ≤ u i) :
    m.eval (separableQuadBoxMin m hlu) =
      (∑ i : ι, quad1DMinVal (m.a i) (m.b i) (l i) (u i)) + m.c := by
  rw [SeparableQuadModel.eval_def]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [separableQuadBoxMin_apply, quad1DMinVal_eq_of_le (hlu i), quad1D_apply]
theorem sInf_separableQuadBoxMin_eq_sum [Fintype ι] {l u : ι → ℝ} (hlu : ∀ i, l i ≤ u i) :
    sInf (m.eval '' boxSet l u) =
      (∑ i : ι, quad1DMinVal (m.a i) (m.b i) (l i) (u i)) + m.c := by
  rw [sInf_separableQuadBoxMin_eq m hlu, eval_separableQuadBoxMin m hlu]
end

section
variable {ι κ : Type*} [Fintype κ] (m : SeparableQuadModel (ι ⊕ κ)) (lx ux : κ → ℝ) (corr : ℝ)
/-- Coupling-variable quadratic model obtained after minimizing out private variables over
`boxSet lx ux` and subtracting a constant residual correction `corr`. -/
def reducedModel : SeparableQuadModel ι where
  a l := m.a (Sum.inl l)
  b l := m.b (Sum.inl l)
  c := m.c - corr + ∑ j : κ, quad1DMinVal (m.a (Sum.inr j)) (m.b (Sum.inr j)) (lx j) (ux j)
  ha l := m.ha (Sum.inl l)
@[simp] theorem reducedModel_a (l : ι) :
    (reducedModel m lx ux corr).a l = m.a (Sum.inl l) := by rfl
@[simp] theorem reducedModel_b (l : ι) :
    (reducedModel m lx ux corr).b l = m.b (Sum.inl l) := by rfl
@[simp] theorem reducedModel_c : (reducedModel m lx ux corr).c = m.c - corr +
    ∑ j : κ, quad1DMinVal (m.a (Sum.inr j)) (m.b (Sum.inr j)) (lx j) (ux j) := by rfl
end

section
variable {ι κ : Type*} (flb : EuclideanSpace ℝ (ι ⊕ κ) → ℝ) (X : Set (EuclideanSpace ℝ κ))
/-- Partitionwise reduced function obtained by infimizing `flb (pairSum s x)` over `x ∈ X`. -/
def reducedPartitionFn (s : EuclideanSpace ℝ ι) : ℝ := sInf ((fun x ↦ flb (pairSum s x)) '' X)
theorem reducedPartitionFn_def :
    reducedPartitionFn flb X = fun s ↦ sInf ((fun x ↦ flb (pairSum s x)) '' X) := by rfl
@[simp] theorem reducedPartitionFn_apply (s : EuclideanSpace ℝ ι) :
    reducedPartitionFn flb X s = sInf ((fun x ↦ flb (pairSum s x)) '' X) := by rfl
end

theorem reducedPartitionFn_eq_reducedModel {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : SeparableQuadModel (ι ⊕ κ)) {lx ux : κ → ℝ} (hlx : ∀ j, lx j ≤ ux j)
    (corr : ℝ) (s : EuclideanSpace ℝ ι) :
    reducedPartitionFn (fun z ↦ m.eval z - corr) (boxSet lx ux) s =
      (reducedModel m lx ux corr).eval s := by
  let mx : SeparableQuadModel κ :=
    ⟨fun j ↦ m.a (Sum.inr j), fun j ↦ m.b (Sum.inr j), m.c - corr, fun j ↦ m.ha (Sum.inr j)⟩
  let xs := separableQuadBoxMin mx hlx
  have hmin : IsMinOn (fun x ↦ m.eval (pairSum s x) - corr) (boxSet lx ux) xs := fun x hx ↦ by
    change m.eval (pairSum s xs) - corr ≤ m.eval (pairSum s x) - corr
    rw [SeparableQuadModel.eval_pairSum, SeparableQuadModel.eval_pairSum]
    have hmx : mx.eval xs ≤ mx.eval x := isMinOn_separableQuadBoxMin mx hlx hx
    rw [SeparableQuadModel.eval_def, SeparableQuadModel.eval_def] at hmx; dsimp [mx] at hmx
    linarith
  have hsInf := isMinOn_sInf_image (separableQuadBoxMin_mem_boxSet mx hlx) hmin
  change reducedPartitionFn (fun z ↦ m.eval z - corr) (boxSet lx ux) s = _
  rw [reducedPartitionFn_apply, hsInf, SeparableQuadModel.eval_pairSum, SeparableQuadModel.eval_def,
    show (∑ j : κ, (m.a (Sum.inr j) * (xs j) ^ 2 + m.b (Sum.inr j) * xs j)) =
      ∑ j : κ, quad1DMinVal (m.a (Sum.inr j)) (m.b (Sum.inr j)) (lx j) (ux j) from
      Finset.sum_congr rfl fun j _ ↦ by
        rw [separableQuadBoxMin_apply mx hlx j, quad1DMinVal_eq_of_le (hlx j)]; rfl]
  simp only [reducedModel_a, reducedModel_b, reducedModel_c]; ring
theorem reducedPartitionFn_formulationOneLB {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : SeparableQuadModel (ι ⊕ κ)) {lx ux : κ → ℝ} (hlx : ∀ j, lx j ≤ ux j)
    (s : EuclideanSpace ℝ ι) :
    reducedPartitionFn (formulationOneLB m) (boxSet lx ux) s = (reducedModel m lx ux 0).eval s :=
  (show formulationOneLB m = fun z ↦ m.eval z - 0 from funext fun z ↦ by simp) ▸
    reducedPartitionFn_eq_reducedModel m hlx 0 s
theorem reducedPartitionFn_formulationTwoLB {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : SeparableQuadModel (ι ⊕ κ)) (B : ℝ) (Zfit Z : Set (EuclideanSpace ℝ (ι ⊕ κ)))
    {lx ux : κ → ℝ} (hlx : ∀ j, lx j ≤ ux j) (s : EuclideanSpace ℝ ι) :
    reducedPartitionFn (formulationTwoLB m B Zfit Z) (boxSet lx ux) s =
      (reducedModel m lx ux (B * Metric.fillDistance Zfit Z)).eval s :=
  (show formulationTwoLB m B Zfit Z = fun z ↦ m.eval z - B * Metric.fillDistance Zfit Z from
    funext fun z ↦ by simp) ▸ reducedPartitionFn_eq_reducedModel m hlx _ s

/-- Separable quadratic model on the global coupling variables obtained by aggregating a choice
of reduced block models across all blocks. -/
def aggregateCouplingModel {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (models : (k : Fin K) → SeparableQuadModel (Fin (P.dsk k))) : SeparableQuadModel (Fin ds) where
  a i := ∑ k : Fin K, ∑ l : Fin (P.dsk k), if P.couplingIdx k l = i then (models k).a l else 0
  b i := ∑ k : Fin K, ∑ l : Fin (P.dsk k), if P.couplingIdx k l = i then (models k).b l else 0
  c := ∑ k : Fin K, (models k).c
  ha i := Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ by
    split_ifs <;> [exact (models k).ha l; exact le_rfl]
theorem aggregateCouplingModel_eval {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (models : (k : Fin K) → SeparableQuadModel (Fin (P.dsk k))) (s : EuclideanSpace ℝ (Fin ds)) :
    (aggregateCouplingModel P models).eval s =
      ∑ k : Fin K, (models k).eval (P.couplingProj k s) := by
  classical
  rw [SeparableQuadModel.eval_def]
  have hsplit : ∀ i : Fin ds, (aggregateCouplingModel P models).a i * (s i) ^ 2 +
        (aggregateCouplingModel P models).b i * s i =
        ∑ k : Fin K, ∑ l : Fin (P.dsk k), if P.couplingIdx k l = i then
          (models k).a l * (s i) ^ 2 + (models k).b l * s i else 0 := fun i ↦ by
    dsimp only [aggregateCouplingModel]; simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> ring
  simp_rw [hsplit]; rw [Finset.sum_comm]
  have hsum_k : ∑ k : Fin K, ∑ i : Fin ds, ∑ l : Fin (P.dsk k), (if P.couplingIdx k l = i then
        (models k).a l * (s i) ^ 2 + (models k).b l * s i else 0) =
      ∑ k : Fin K, ∑ l : Fin (P.dsk k),
        ((models k).a l * (P.couplingProj k s l) ^ 2 + (models k).b l * P.couplingProj k s l) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ ↦ by
        rw [Finset.sum_ite_eq Finset.univ (P.couplingIdx k l)]; simp
  rw [hsum_k]; change _ + ∑ k : Fin K, (models k).c = _; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ (SeparableQuadModel.eval_def (models k) _).symm
theorem sInf_aggregateCouplingModel_eq {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (models : (k : Fin K) → SeparableQuadModel (Fin (P.dsk k)))
    {ls us : Fin ds → ℝ} (hls : ∀ i, ls i ≤ us i) :
    sInf ((fun s ↦ ∑ k : Fin K, (models k).eval (P.couplingProj k s)) '' boxSet ls us) =
      (aggregateCouplingModel P models).eval
        (separableQuadBoxMin (aggregateCouplingModel P models) hls) := by
  rw [show (fun s ↦ ∑ k : Fin K, (models k).eval (P.couplingProj k s)) =
      (aggregateCouplingModel P models).eval from
    funext fun s ↦ (aggregateCouplingModel_eval P models s).symm]
  exact sInf_separableQuadBoxMin_eq (aggregateCouplingModel P models) hls

end SeparableMinimization

/-! ### 3. Block Envelopes, Node Lower Bound, and Partition-Combination Equivalence -/

section BlockEnvelopeAndCombination

section
variable {ι ρ : Type*} (g : ρ → EuclideanSpace ℝ ι → ℝ)
/-- Block-level lower envelope `g_k(s_k) = min_{r ∈ A} g_{k,r}(s_k)`. -/
def blockEnvelope (A : Finset ρ) (s : EuclideanSpace ℝ ι) : ℝ :=
  if hA : A.Nonempty then A.inf' hA (fun r ↦ g r s) else 0
theorem blockEnvelope_def (A : Finset ρ) :
    blockEnvelope g A = fun s ↦ if hA : A.Nonempty then A.inf' hA (fun r ↦ g r s) else 0 := by rfl
@[simp] theorem blockEnvelope_apply (A : Finset ρ) (s : EuclideanSpace ℝ ι) :
    blockEnvelope g A s = if hA : A.Nonempty then A.inf' hA (fun r ↦ g r s) else 0 := by rfl
theorem blockEnvelope_eq_inf' {A : Finset ρ} (hA : A.Nonempty) (s : EuclideanSpace ℝ ι) :
    blockEnvelope g A s = A.inf' hA (fun r ↦ g r s) := by rw [blockEnvelope_apply, dite_eq_left hA]
theorem blockEnvelope_le {A : Finset ρ} {r : ρ} (hr : r ∈ A) (s : EuclideanSpace ℝ ι) :
    blockEnvelope g A s ≤ g r s :=
  (blockEnvelope_eq_inf' g ⟨r, hr⟩ s).trans_le (Finset.inf'_le (fun r' ↦ g r' s) hr)
theorem le_blockEnvelope {A : Finset ρ} (hA : A.Nonempty) {s : EuclideanSpace ℝ ι} {c : ℝ}
    (hc : ∀ r ∈ A, c ≤ g r s) : c ≤ blockEnvelope g A s :=
  (Finset.le_inf' hA (fun r ↦ g r s) hc).trans_eq (blockEnvelope_eq_inf' g hA s).symm
theorem exists_mem_eq_blockEnvelope {A : Finset ρ} (hA : A.Nonempty) (s : EuclideanSpace ℝ ι) :
    ∃ r ∈ A, blockEnvelope g A s = g r s := by
  rw [blockEnvelope_eq_inf' g hA]; exact Finset.exists_mem_eq_inf' hA (fun r ↦ g r s)
theorem continuousOn_blockEnvelope {A : Finset ρ} {S : Set (EuclideanSpace ℝ ι)}
    (hg : ∀ r ∈ A, ContinuousOn (g r) S) : ContinuousOn (blockEnvelope g A) S := by
  by_cases hA : A.Nonempty
  · exact (show blockEnvelope g A = fun s ↦ A.inf' hA (fun r ↦ g r s) from
      funext fun s ↦ blockEnvelope_eq_inf' g hA s) ▸ continuousOn_finset_inf' hA hg
  · exact (show blockEnvelope g A = fun _ ↦ 0 from
      funext fun s ↦ by rw [blockEnvelope_apply, dite_eq_right hA]) ▸ continuousOn_const
end

section
variable {ds K : ℕ} {Part : Fin K → Type*} (P : PartiallySeparableObj ds K)
  (g : (k : Fin K) → Part k → EuclideanSpace ℝ (Fin (P.dsk k)) → ℝ)
/-- Global reduced lower-bounding function `g(s) = ∑ k, g_k(s_k)`. -/
def globalReducedFn (A : (k : Fin K) → Finset (Part k)) (s : EuclideanSpace ℝ (Fin ds)) : ℝ :=
  ∑ k : Fin K, blockEnvelope (g k) (A k) (P.couplingProj k s)
theorem globalReducedFn_def (A : (k : Fin K) → Finset (Part k)) : globalReducedFn P g A =
    fun s ↦ ∑ k : Fin K, blockEnvelope (g k) (A k) (P.couplingProj k s) := by rfl
@[simp] theorem globalReducedFn_apply (A : (k : Fin K) → Finset (Part k))
    (s : EuclideanSpace ℝ (Fin ds)) : globalReducedFn P g A s =
      ∑ k : Fin K, blockEnvelope (g k) (A k) (P.couplingProj k s) := by rfl
theorem globalReducedFn_le_sum {A : (k : Fin K) → Finset (Part k)}
    {combo : (k : Fin K) → Part k} (hcombo : ∀ k, combo k ∈ A k)
    (s : EuclideanSpace ℝ (Fin ds)) :
    globalReducedFn P g A s ≤ ∑ k : Fin K, g k (combo k) (P.couplingProj k s) :=
  (globalReducedFn_apply P g A s).trans_le <|
    Finset.sum_le_sum fun k _ ↦ blockEnvelope_le (g k) (hcombo k) (P.couplingProj k s)
theorem globalReducedFn_eq_inf' {A : (k : Fin K) → Finset (Part k)} (hA : ∀ k, (A k).Nonempty)
    (s : EuclideanSpace ℝ (Fin ds)) :
    globalReducedFn P g A s = (Fintype.piFinset A).inf' (Fintype.piFinset_nonempty.mpr hA)
      (fun combo ↦ ∑ k : Fin K, g k (combo k) (P.couplingProj k s)) := by
  rw [globalReducedFn_apply,
    Finset.sum_congr rfl fun k _ ↦ blockEnvelope_eq_inf' (g k) (hA k) (P.couplingProj k s)]
  exact sum_inf'_eq_inf'_piFinset A hA (fun k r ↦ g k r (P.couplingProj k s))
theorem continuousOn_globalReducedFn {A : (k : Fin K) → Finset (Part k)} (ls us : Fin ds → ℝ)
    (hg : ∀ k, ∀ r ∈ A k, ContinuousOn (g k r) (P.blockCouplingBox k ls us)) :
    ContinuousOn (globalReducedFn P g A) (boxSet ls us) :=
  (globalReducedFn_def P g A).symm ▸ continuousOn_finset_sum Finset.univ fun k _ ↦
    (continuousOn_blockEnvelope (g k) (hg k)).comp (P.continuous_couplingProj k).continuousOn
      fun _ hs ↦ P.couplingProj_mem_blockCouplingBox k hs

/-- Node lower bound `LB^{(q)} = inf_{s ∈ S^{(q)}} g(s)` over `boxSet ls us`. -/
def nodeLowerBound (A : (k : Fin K) → Finset (Part k)) (ls us : Fin ds → ℝ) : ℝ :=
  sInf (globalReducedFn P g A '' boxSet ls us)
theorem nodeLowerBound_def (A : (k : Fin K) → Finset (Part k)) (ls us : Fin ds → ℝ) :
    nodeLowerBound P g A ls us = sInf (globalReducedFn P g A '' boxSet ls us) := by rfl

/-- Equivalence between `nodeLowerBound` and minimization over all partition combinations. -/
theorem nodeLowerBound_eq_partition_combination {A : (k : Fin K) → Finset (Part k)}
    (hA : ∀ k, (A k).Nonempty) {ls us : Fin ds → ℝ} (hS : (boxSet ls us).Nonempty)
    (hbdd : ∀ combo ∈ Fintype.piFinset A,
      BddBelow ((fun s ↦ ∑ k : Fin K, g k (combo k) (P.couplingProj k s)) '' boxSet ls us)) :
    nodeLowerBound P g A ls us = (Fintype.piFinset A).inf' (Fintype.piFinset_nonempty.mpr hA)
      (fun combo ↦ sInf ((fun s ↦ ∑ k : Fin K, g k (combo k) (P.couplingProj k s)) ''
        boxSet ls us)) := by
  rw [nodeLowerBound_def, show globalReducedFn P g A = fun s ↦ (Fintype.piFinset A).inf'
      (Fintype.piFinset_nonempty.mpr hA) (fun combo ↦ ∑ k : Fin K, g k (combo k)
        (P.couplingProj k s)) from funext fun s ↦ globalReducedFn_eq_inf' P g hA s]
  exact sInf_inf'_comm (Fintype.piFinset_nonempty.mpr hA) hS hbdd
theorem nodeLowerBound_eq_partition_combination_continuous {A : (k : Fin K) → Finset (Part k)}
    (hA : ∀ k, (A k).Nonempty) {ls us : Fin ds → ℝ} (hS : (boxSet ls us).Nonempty)
    (hg : ∀ k, ∀ r ∈ A k, ContinuousOn (g k r) (P.blockCouplingBox k ls us)) :
    nodeLowerBound P g A ls us = (Fintype.piFinset A).inf' (Fintype.piFinset_nonempty.mpr hA)
      (fun combo ↦ sInf ((fun s ↦ ∑ k : Fin K, g k (combo k) (P.couplingProj k s)) ''
        boxSet ls us)) :=
  nodeLowerBound_eq_partition_combination P g hA hS fun combo hcombo ↦
    bddBelow_of_continuousOn_boxSet hS <| continuousOn_finset_sum Finset.univ fun k _ ↦
      (hg k (combo k) (Fintype.mem_piFinset.mp hcombo k)).comp
        (P.continuous_couplingProj k).continuousOn fun _ hs ↦
          P.couplingProj_mem_blockCouplingBox k hs
end

private theorem nodeLowerBound_congr {ds K : ℕ} {Part : Fin K → Type*}
    (P : PartiallySeparableObj ds K)
    {g₁ g₂ : (k : Fin K) → Part k → EuclideanSpace ℝ (Fin (P.dsk k)) → ℝ}
    (A : (k : Fin K) → Finset (Part k)) (ls us : Fin ds → ℝ)
    (h : ∀ k, ∀ r ∈ A k, ∀ s_k ∈ P.blockCouplingBox k ls us, g₁ k r s_k = g₂ k r s_k) :
    nodeLowerBound P g₁ A ls us = nodeLowerBound P g₂ A ls us := by
  rw [nodeLowerBound_def, nodeLowerBound_def]; congr 1; ext v; simp only [mem_image]
  refine exists_congr fun s ↦ and_congr_right fun hs ↦ ?_
  rw [globalReducedFn_apply, globalReducedFn_apply, Finset.sum_congr rfl fun k _ ↦ ?_]
  by_cases hA : (A k).Nonempty
  · rw [blockEnvelope_eq_inf' _ hA, blockEnvelope_eq_inf' _ hA]
    exact Finset.inf'_congr hA rfl fun r hr ↦ h k r hr _ (P.couplingProj_mem_blockCouplingBox k hs)
  · simp [blockEnvelope_apply, hA]

theorem nodeLowerBound_eq_partition_combination_quad {ds K : ℕ} {Part : Fin K → Type*}
    (P : PartiallySeparableObj ds K)
    (m : (k : Fin K) → Part k → SeparableQuadModel (Fin (P.dsk k) ⊕ Fin (P.dk k)))
    (lx ux : (k : Fin K) → Part k → Fin (P.dk k) → ℝ) (corr : (k : Fin K) → Part k → ℝ)
    {A : (k : Fin K) → Finset (Part k)} (hA : ∀ k, (A k).Nonempty)
    (hlx : ∀ k, ∀ r ∈ A k, ∀ j, lx k r j ≤ ux k r j)
    {ls us : Fin ds → ℝ} (hls : ∀ i, ls i ≤ us i) :
    nodeLowerBound P (fun k r ↦ reducedPartitionFn (fun z ↦ (m k r).eval z - corr k r)
          (boxSet (lx k r) (ux k r))) A ls us =
      (Fintype.piFinset A).inf' (Fintype.piFinset_nonempty.mpr hA) (fun combo ↦
        let M := aggregateCouplingModel P (fun k ↦ reducedModel (m k (combo k))
          (lx k (combo k)) (ux k (combo k)) (corr k (combo k)))
        M.eval (separableQuadBoxMin M hls)) := by
  let g : (k : Fin K) → Part k → EuclideanSpace ℝ (Fin (P.dsk k)) → ℝ :=
    fun k r ↦ reducedPartitionFn (fun z ↦ (m k r).eval z - corr k r) (boxSet (lx k r) (ux k r))
  have heq : ∀ k, ∀ r ∈ A k, g k r = (reducedModel (m k r) (lx k r) (ux k r) (corr k r)).eval :=
    fun k r hr ↦ funext fun s ↦ reducedPartitionFn_eq_reducedModel (m k r) (hlx k r hr) (corr k r) s
  rw [nodeLowerBound_eq_partition_combination_continuous P g hA
    ((boxSet_nonempty_iff ls us).mpr hls) fun k r hr ↦ by
      rw [heq k r hr]
      exact (reducedModel (m k r) (lx k r) (ux k r) (corr k r)).continuous_eval.continuousOn]
  refine Finset.inf'_congr (Fintype.piFinset_nonempty.mpr hA) rfl fun combo hcombo ↦ ?_
  rw [show (fun s ↦ ∑ k : Fin K, g k (combo k) (P.couplingProj k s)) = fun s ↦ ∑ k : Fin K,
      (reducedModel (m k (combo k)) (lx k (combo k)) (ux k (combo k))
        (corr k (combo k))).eval (P.couplingProj k s) from funext fun s ↦ Finset.sum_congr rfl
      fun k _ ↦ congrFun (heq k (combo k) (Fintype.mem_piFinset.mp hcombo k)) _]
  exact sInf_aggregateCouplingModel_eq P _ hls

end BlockEnvelopeAndCombination

/-! ### 4. Validity of the Reduced Lower Bound (Proposition 2) -/

section ReducedLBValidity

section
variable {ds K : ℕ} {Part : Fin K → Type*} (P : PartiallySeparableObj ds K)
  (flb : (k : Fin K) → Part k → EuclideanSpace ℝ (Fin (P.dsk k) ⊕ Fin (P.dk k)) → ℝ)
  (A : (k : Fin K) → Finset (Part k))
  (Xpart : (k : Fin K) → Part k → Set (EuclideanSpace ℝ (Fin (P.dk k))))
  (ls us : Fin ds → ℝ) (lx ux : (k : Fin K) → Fin (P.dk k) → ℝ)

theorem blockEnvelope_le_blockFun (k : Fin K)
    {s : EuclideanSpace ℝ (Fin ds)} {x_k : EuclideanSpace ℝ (Fin (P.dk k))}
    (hs : s ∈ boxSet ls us) (hx_k : x_k ∈ boxSet (lx k) (ux k))
    (hcov : boxSet (lx k) (ux k) ⊆ ⋃ r ∈ A k, Xpart k r)
    (hvalid : ∀ r ∈ A k,
      ∀ z ∈ boxProd (P.blockCouplingBox k ls us) (Xpart k r), flb k r z ≤ P.blockFun k z)
    (hbdd : ∀ r ∈ A k,
      BddBelow ((fun y ↦ flb k r (pairSum (P.couplingProj k s) y)) '' Xpart k r)) :
    blockEnvelope (fun r ↦ reducedPartitionFn (flb k r) (Xpart k r)) (A k)
        (P.couplingProj k s) ≤ P.blockFun k (pairSum (P.couplingProj k s) x_k) := by
  obtain ⟨r, hrA, hxr⟩ := mem_iUnion₂.mp (hcov hx_k)
  refine (blockEnvelope_le (fun r' ↦ reducedPartitionFn (flb k r') (Xpart k r')) hrA _).trans ?_
  exact (csInf_le (hbdd r hrA) (mem_image_of_mem _ hxr)).trans
    (hvalid r hrA _ (pairSum_mem_boxProd.mpr ⟨P.couplingProj_mem_blockCouplingBox k hs, hxr⟩))

/-- Proposition 2 (`prop:reduced_lb_validity`): `nodeLowerBound` is a valid lower bound on
`P.eval` over a node box whenever each partition model is valid on `S_k^{(q)} × X_{k,r}`. -/
theorem reduced_lb_validity
    {s : EuclideanSpace ℝ (Fin ds)} {x : (k : Fin K) → EuclideanSpace ℝ (Fin (P.dk k))}
    (hs : s ∈ boxSet ls us) (hx : ∀ k, x k ∈ boxSet (lx k) (ux k))
    (hcov : ∀ k, boxSet (lx k) (ux k) ⊆ ⋃ r ∈ A k, Xpart k r)
    (hvalid : ∀ k, ∀ r ∈ A k,
      ∀ z ∈ boxProd (P.blockCouplingBox k ls us) (Xpart k r), flb k r z ≤ P.blockFun k z)
    (hbdd_part : ∀ k, ∀ r ∈ A k, ∀ s_k ∈ P.blockCouplingBox k ls us,
      BddBelow ((fun y ↦ flb k r (pairSum s_k y)) '' Xpart k r))
    (hbdd_node : BddBelow (globalReducedFn P
      (fun k r ↦ reducedPartitionFn (flb k r) (Xpart k r)) A '' boxSet ls us)) :
    nodeLowerBound P (fun k r ↦ reducedPartitionFn (flb k r) (Xpart k r)) A ls us ≤ P.eval s x :=
  (csInf_le hbdd_node (mem_image_of_mem _ hs)).trans <| by
    rw [globalReducedFn_apply, PartiallySeparableObj.eval_def]
    exact Finset.sum_le_sum fun k _ ↦ blockEnvelope_le_blockFun P flb A Xpart ls us lx ux k
      hs (hx k) (hcov k) (hvalid k) fun r hr ↦
        hbdd_part k r hr (P.couplingProj k s) (P.couplingProj_mem_blockCouplingBox k hs)

theorem reduced_lb_validity_sInf
    (hS : (boxSet ls us).Nonempty) (hX : ∀ k, (boxSet (lx k) (ux k)).Nonempty)
    (hcov : ∀ k, boxSet (lx k) (ux k) ⊆ ⋃ r ∈ A k, Xpart k r)
    (hvalid : ∀ k, ∀ r ∈ A k,
      ∀ z ∈ boxProd (P.blockCouplingBox k ls us) (Xpart k r), flb k r z ≤ P.blockFun k z)
    (hbdd_part : ∀ k, ∀ r ∈ A k, ∀ s_k ∈ P.blockCouplingBox k ls us,
      BddBelow ((fun y ↦ flb k r (pairSum s_k y)) '' Xpart k r))
    (hbdd_node : BddBelow (globalReducedFn P
      (fun k r ↦ reducedPartitionFn (flb k r) (Xpart k r)) A '' boxSet ls us)) :
    nodeLowerBound P (fun k r ↦ reducedPartitionFn (flb k r) (Xpart k r)) A ls us ≤
      sInf ((fun p : EuclideanSpace ℝ (Fin ds) ×
        ((k : Fin K) → EuclideanSpace ℝ (Fin (P.dk k))) ↦ P.eval p.1 p.2) ''
        {p | p.1 ∈ boxSet ls us ∧ ∀ k, p.2 k ∈ boxSet (lx k) (ux k)}) := by
  obtain ⟨s₀, hs₀⟩ := hS; choose x₀ hx₀ using hX
  refine le_csInf ⟨P.eval s₀ x₀, ⟨(s₀, x₀), ⟨hs₀, hx₀⟩, rfl⟩⟩ ?_
  rintro _ ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩
  exact reduced_lb_validity P flb A Xpart ls us lx ux hs hx hcov hvalid hbdd_part hbdd_node

theorem reduced_lb_validity_of_continuousOn
    {s : EuclideanSpace ℝ (Fin ds)} {x : (k : Fin K) → EuclideanSpace ℝ (Fin (P.dk k))}
    (hs : s ∈ boxSet ls us) (hx : ∀ k, x k ∈ boxSet (lx k) (ux k))
    (hcov : ∀ k, boxSet (lx k) (ux k) ⊆ ⋃ r ∈ A k, Xpart k r)
    (hX_ne : ∀ k, ∀ r ∈ A k, (Xpart k r).Nonempty)
    (hX_compact : ∀ k, ∀ r ∈ A k, IsCompact (Xpart k r))
    (hcont : ∀ k, ∀ r ∈ A k,
      ContinuousOn (flb k r) (boxProd (P.blockCouplingBox k ls us) (Xpart k r)))
    (hvalid : ∀ k, ∀ r ∈ A k,
      ∀ z ∈ boxProd (P.blockCouplingBox k ls us) (Xpart k r), flb k r z ≤ P.blockFun k z) :
    nodeLowerBound P (fun k r ↦ reducedPartitionFn (flb k r) (Xpart k r)) A ls us ≤ P.eval s x := by
  classical
  choose z₀ _ hz₀_min using fun k r (hr : r ∈ A k) ↦
    let ⟨xk₀, hxk₀⟩ := hX_ne k r hr
    (isCompact_boxProd (isCompact_blockCouplingBox P k ls us) (hX_compact k r hr)).exists_isMinOn
      ⟨pairSum (P.couplingProj k s) xk₀,
        pairSum_mem_boxProd.mpr ⟨P.couplingProj_mem_blockCouplingBox k hs, hxk₀⟩⟩ (hcont k r hr)
  refine reduced_lb_validity P flb A Xpart ls us lx ux hs hx hcov hvalid
    (fun k r hr s_k hs_k ↦ ⟨flb k r (z₀ k r hr), ?_⟩) ?_
  · rintro _ ⟨y, hy, rfl⟩; exact hz₀_min k r hr (pairSum_mem_boxProd.mpr ⟨hs_k, hy⟩)
  · have hA_ne : ∀ k, (A k).Nonempty := fun k ↦
      let ⟨r, hr, _⟩ := mem_iUnion₂.mp (hcov k (hx k)); ⟨r, hr⟩
    refine ⟨∑ k : Fin K, (A k).inf' (hA_ne k)
      (fun r ↦ if hr : r ∈ A k then flb k r (z₀ k r hr) else 0), ?_⟩
    rintro _ ⟨s', hs', rfl⟩; rw [globalReducedFn_apply]
    refine Finset.sum_le_sum fun k _ ↦ le_blockEnvelope _ (hA_ne k) fun r hr ↦ ?_
    refine ((Finset.inf'_le (fun r' ↦ if hr' : r' ∈ A k then flb k r' (z₀ k r' hr') else 0)
      hr).trans_eq (dite_eq_left hr)).trans (le_csInf ((hX_ne k r hr).image _) ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact hz₀_min k r hr (pairSum_mem_boxProd.mpr ⟨P.couplingProj_mem_blockCouplingBox k hs', hy⟩)
end

theorem reduced_lb_validity_quad {ds K : ℕ} {Part : Fin K → Type*} (P : PartiallySeparableObj ds K)
    (m : (k : Fin K) → Part k → SeparableQuadModel (Fin (P.dsk k) ⊕ Fin (P.dk k)))
    (A : (k : Fin K) → Finset (Part k)) (lxpart uxpart : (k : Fin K) → Part k → Fin (P.dk k) → ℝ)
    (corr : (k : Fin K) → Part k → ℝ) (ls us : Fin ds → ℝ) (lx ux : (k : Fin K) → Fin (P.dk k) → ℝ)
    {s : EuclideanSpace ℝ (Fin ds)} {x : (k : Fin K) → EuclideanSpace ℝ (Fin (P.dk k))}
    (hs : s ∈ boxSet ls us) (hx : ∀ k, x k ∈ boxSet (lx k) (ux k))
    (hlx : ∀ k, ∀ r ∈ A k, ∀ j, lxpart k r j ≤ uxpart k r j)
    (hcov : ∀ k, boxSet (lx k) (ux k) ⊆ ⋃ r ∈ A k, boxSet (lxpart k r) (uxpart k r))
    (hvalid : ∀ k, ∀ r ∈ A k,
      ∀ z ∈ boxProd (P.blockCouplingBox k ls us) (boxSet (lxpart k r) (uxpart k r)),
        (m k r).eval z - corr k r ≤ P.blockFun k z) :
    nodeLowerBound P (fun k r ↦ (reducedModel (m k r) (lxpart k r) (uxpart k r) (corr k r)).eval)
        A ls us ≤ P.eval s x := by
  have hbound := reduced_lb_validity_of_continuousOn P (fun k r z ↦ (m k r).eval z - corr k r) A
    (fun k r ↦ boxSet (lxpart k r) (uxpart k r)) ls us lx ux hs hx hcov
    (fun k r hr ↦ (boxSet_nonempty_iff _ _).mpr (hlx k r hr)) (fun _ _ _ ↦ isCompact_boxSet _ _)
    (fun k r _ ↦ ((m k r).continuous_eval.sub continuous_const).continuousOn) hvalid
  exact (nodeLowerBound_congr P A ls us fun k r hr s_k _ ↦
    (reducedPartitionFn_eq_reducedModel (m k r) (hlx k r hr) (corr k r) s_k).symm).trans_le
      hbound

end ReducedLBValidity

/-! ### 5. Appendix A: Dominance Pruning and Auxiliary Branch-and-Bound -/

section AppendixAPruning

section
variable {ι ρ : Type*} (g : ρ → EuclideanSpace ℝ ι → ℝ)
/-- Pairwise difference `Δ_{r,r'}(s_k) = g_{k,r}(s_k) - g_{k,r'}(s_k)` of reduced models. -/
def partitionDiff (r r' : ρ) (s : EuclideanSpace ℝ ι) : ℝ := g r s - g r' s
theorem partitionDiff_def (r r' : ρ) : partitionDiff g r r' = fun s ↦ g r s - g r' s := by rfl
@[simp] theorem partitionDiff_apply (r r' : ρ) (s : EuclideanSpace ℝ ι) :
    partitionDiff g r r' s = g r s - g r' s := by rfl
theorem dominance_of_min_nonneg {S_k : Set (EuclideanSpace ℝ ι)} {r r' : ρ}
    (hbdd : BddBelow (partitionDiff g r r' '' S_k))
    (hmin : 0 ≤ sInf (partitionDiff g r r' '' S_k)) : ∀ s_k ∈ S_k, g r' s_k ≤ g r s_k :=
  fun s_k hs_k ↦ by
    have hle := hmin.trans (csInf_le hbdd (mem_image_of_mem _ hs_k))
    rw [partitionDiff_apply] at hle; linarith
theorem blockEnvelope_erase_of_dominated [DecidableEq ρ] {A : Finset ρ}
    {S_k : Set (EuclideanSpace ℝ ι)} {r r' : ρ} (hr' : r' ∈ A) (hne : r' ≠ r)
    (hdom : ∀ s_k ∈ S_k, g r' s_k ≤ g r s_k) {s_k : EuclideanSpace ℝ ι} (hs_k : s_k ∈ S_k) :
    blockEnvelope g (A.erase r) s_k = blockEnvelope g A s_k := by
  have hr'_erase : r' ∈ A.erase r := Finset.mem_erase.mpr ⟨hne, hr'⟩
  refine le_antisymm (le_blockEnvelope g ⟨r', hr'⟩ fun p hp ↦ ?_)
    (le_blockEnvelope g ⟨r', hr'_erase⟩ fun p hp ↦
      blockEnvelope_le g (Finset.erase_subset r A hp) _)
  by_cases hpr : p = r
  · subst hpr; exact (blockEnvelope_le g hr'_erase s_k).trans (hdom s_k hs_k)
  · exact blockEnvelope_le g (Finset.mem_erase.mpr ⟨hpr, hp⟩) s_k
end

section
variable {ds K : ℕ} {Part : Fin K → Type*} (P : PartiallySeparableObj ds K)
  (g : (k : Fin K) → Part k → EuclideanSpace ℝ (Fin (P.dsk k)) → ℝ)
  (A : (k : Fin K) → Finset (Part k)) (ls us : Fin ds → ℝ)

theorem nodeLowerBound_erase_of_dominated (k₀ : Fin K) [DecidableEq (Part k₀)] {r r' : Part k₀}
    (hr' : r' ∈ A k₀) (hne : r' ≠ r)
    (hdom : ∀ s_k ∈ P.blockCouplingBox k₀ ls us, g k₀ r' s_k ≤ g k₀ r s_k) :
    nodeLowerBound P g (Function.update A k₀ ((A k₀).erase r)) ls us =
      nodeLowerBound P g A ls us := by
  rw [nodeLowerBound_def, nodeLowerBound_def]; congr 1; ext v; simp only [mem_image]
  refine exists_congr fun s ↦ and_congr_right fun hs ↦ ?_
  rw [globalReducedFn_apply, globalReducedFn_apply, Finset.sum_congr rfl fun k _ ↦ ?_]
  by_cases hk : k = k₀
  · subst hk; rw [Function.update_self]
    exact blockEnvelope_erase_of_dominated (g k) hr' hne hdom
      (P.couplingProj_mem_blockCouplingBox k hs)
  · rw [Function.update_of_ne hk]
/-- Erasing a partition `r` dominated by `r'` (`0 ≤ min Δ_{r,r'}`) leaves `nodeLowerBound`
unchanged. -/
theorem nodeLowerBound_erase_of_min_nonneg (k₀ : Fin K) [DecidableEq (Part k₀)] {r r' : Part k₀}
    (hr' : r' ∈ A k₀) (hne : r' ≠ r)
    (hbdd : BddBelow (partitionDiff (g k₀) r r' '' P.blockCouplingBox k₀ ls us))
    (hmin : 0 ≤ sInf (partitionDiff (g k₀) r r' '' P.blockCouplingBox k₀ ls us)) :
    nodeLowerBound P g (Function.update A k₀ ((A k₀).erase r)) ls us =
      nodeLowerBound P g A ls us :=
  nodeLowerBound_erase_of_dominated P g A ls us k₀ hr' hne
    (dominance_of_min_nonneg (g k₀) hbdd hmin)
/-- Partial-selection objective `ϕ_p(s) = ∑_{k < p} g_{k, r_k}(s_k)`. -/
def auxPartialObj (p : Fin (K + 1)) (rPrefix : (k : Fin K) → k.val < p.val → Part k)
    (s : EuclideanSpace ℝ (Fin ds)) : ℝ :=
  ∑ k : Fin K, if hk : k.val < p.val then g k (rPrefix k hk) (P.couplingProj k s) else 0
theorem auxPartialObj_def (p : Fin (K + 1)) (rPrefix : (k : Fin K) → k.val < p.val → Part k) :
    auxPartialObj P g p rPrefix = fun s ↦ ∑ k : Fin K,
      if hk : k.val < p.val then g k (rPrefix k hk) (P.couplingProj k s) else 0 := by rfl
@[simp] theorem auxPartialObj_apply (p : Fin (K + 1))
    (rPrefix : (k : Fin K) → k.val < p.val → Part k) (s : EuclideanSpace ℝ (Fin ds)) :
    auxPartialObj P g p rPrefix s = ∑ k : Fin K,
      if hk : k.val < p.val then g k (rPrefix k hk) (P.couplingProj k s) else 0 := by rfl
/-- Unfixed-block lower bound `min_{r ∈ A_k} inf_{s_k ∈ S_k^{(q)}} g_{k,r}(s_k)`. -/
def auxBlockMin (k : Fin K) : ℝ :=
  if hA : (A k).Nonempty then
    (A k).inf' hA (fun r ↦ sInf (g k r '' P.blockCouplingBox k ls us)) else 0
theorem auxBlockMin_def (k : Fin K) : auxBlockMin P g A ls us k = if hA : (A k).Nonempty then
    (A k).inf' hA (fun r ↦ sInf (g k r '' P.blockCouplingBox k ls us)) else 0 := by rfl
/-- Auxiliary branch-and-bound lower bound `underline{ϕ}_p` for partial selections. -/
def auxBBBound (p : Fin (K + 1)) (rPrefix : (k : Fin K) → k.val < p.val → Part k) : ℝ :=
  sInf (auxPartialObj P g p rPrefix '' boxSet ls us) +
    ∑ k : Fin K, if p.val ≤ k.val then auxBlockMin P g A ls us k else 0
theorem auxBBBound_def (p : Fin (K + 1)) (rPrefix : (k : Fin K) → k.val < p.val → Part k) :
    auxBBBound P g A ls us p rPrefix = sInf (auxPartialObj P g p rPrefix '' boxSet ls us) +
      ∑ k : Fin K, if p.val ≤ k.val then auxBlockMin P g A ls us k else 0 := by rfl
/-- Valid lower bound for any full partition completion extending a partial selection. -/
theorem auxBBBound_le_completion (hS : (boxSet ls us).Nonempty)
    (p : Fin (K + 1)) (rPrefix : (k : Fin K) → k.val < p.val → Part k)
    {rFull : (k : Fin K) → Part k} (hr_mem : ∀ k, rFull k ∈ A k)
    (hext : ∀ (k : Fin K) (hk : k.val < p.val), rFull k = rPrefix k hk)
    (hbdd_prefix : BddBelow (auxPartialObj P g p rPrefix '' boxSet ls us))
    (hbdd_unfixed : ∀ k : Fin K, p.val ≤ k.val →
      BddBelow (g k (rFull k) '' P.blockCouplingBox k ls us)) :
    auxBBBound P g A ls us p rPrefix ≤
      sInf ((fun s ↦ ∑ k : Fin K, g k (rFull k) (P.couplingProj k s)) '' boxSet ls us) := by
  refine le_csInf (hS.image _) ?_; rintro _ ⟨s, hs, rfl⟩; rw [auxBBBound_def]
  have hpref := csInf_le hbdd_prefix (mem_image_of_mem (auxPartialObj P g p rPrefix) hs)
  have hsplit : ∑ k : Fin K, g k (rFull k) (P.couplingProj k s) = auxPartialObj P g p rPrefix s +
      ∑ k : Fin K, if p.val ≤ k.val then g k (rFull k) (P.couplingProj k s) else 0 := by
    rw [auxPartialObj_apply, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.val < p.val
    · rw [dite_eq_left hk, ite_eq_right (not_le.mpr hk), hext k hk, add_zero]
    · rw [dite_eq_right hk, ite_eq_left (not_lt.mp hk), zero_add]
  have hunfix : (∑ k : Fin K, if p.val ≤ k.val then auxBlockMin P g A ls us k else 0) ≤
      ∑ k : Fin K, if p.val ≤ k.val then g k (rFull k) (P.couplingProj k s) else 0 := by
    refine Finset.sum_le_sum fun k _ ↦ ?_; split_ifs with hk
    · rw [auxBlockMin_def, dite_eq_left ⟨rFull k, hr_mem k⟩]
      exact (Finset.inf'_le (fun r ↦ sInf (g k r '' P.blockCouplingBox k ls us)) (hr_mem k)).trans
        (csInf_le (hbdd_unfixed k hk)
          (mem_image_of_mem _ (P.couplingProj_mem_blockCouplingBox k hs)))
    · exact le_rfl
  linarith
theorem auxBBBound_le_completion_of_continuousOn (hS : (boxSet ls us).Nonempty)
    (p : Fin (K + 1)) (rPrefix : (k : Fin K) → k.val < p.val → Part k)
    {rFull : (k : Fin K) → Part k} (hr_mem : ∀ k, rFull k ∈ A k)
    (hext : ∀ (k : Fin K) (hk : k.val < p.val), rFull k = rPrefix k hk)
    (hg : ∀ k, ∀ r ∈ A k, ContinuousOn (g k r) (P.blockCouplingBox k ls us)) :
    auxBBBound P g A ls us p rPrefix ≤
      sInf ((fun s ↦ ∑ k : Fin K, g k (rFull k) (P.couplingProj k s)) '' boxSet ls us) := by
  refine auxBBBound_le_completion P g A ls us hS p rPrefix hr_mem hext
    (bddBelow_of_continuousOn_boxSet hS ?_) fun k _ ↦ ?_
  · rw [auxPartialObj_def]; refine continuousOn_finset_sum Finset.univ fun k _ ↦ ?_
    split_ifs with hk
    · exact (hg k (rPrefix k hk) (hext k hk ▸ hr_mem k)).comp
        (P.continuous_couplingProj k).continuousOn fun _ hs ↦
          P.couplingProj_mem_blockCouplingBox k hs
    · exact continuousOn_const
  · obtain ⟨s₀, hs₀⟩ := hS
    obtain ⟨_, _, hmin⟩ := (isCompact_blockCouplingBox P k ls us).exists_isMinOn
      ⟨P.couplingProj k s₀, P.couplingProj_mem_blockCouplingBox k hs₀⟩ (hg k (rFull k) (hr_mem k))
    exact ⟨_, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
/-- Auxiliary B&B pruning rule: `Vstar ≤ auxBBBound` allows safely pruning all completions. -/
theorem auxBB_prune (hS : (boxSet ls us).Nonempty)
    (p : Fin (K + 1)) (rPrefix : (k : Fin K) → k.val < p.val → Part k) {Vstar : ℝ}
    (hprune : Vstar ≤ auxBBBound P g A ls us p rPrefix) {rFull : (k : Fin K) → Part k}
    (hr_mem : ∀ k, rFull k ∈ A k)
    (hext : ∀ (k : Fin K) (hk : k.val < p.val), rFull k = rPrefix k hk)
    (hbdd_prefix : BddBelow (auxPartialObj P g p rPrefix '' boxSet ls us))
    (hbdd_unfixed : ∀ k : Fin K, p.val ≤ k.val →
      BddBelow (g k (rFull k) '' P.blockCouplingBox k ls us)) :
    Vstar ≤ sInf ((fun s ↦ ∑ k : Fin K, g k (rFull k) (P.couplingProj k s)) '' boxSet ls us) :=
  hprune.trans
    (auxBBBound_le_completion P g A ls us hS p rPrefix hr_mem hext hbdd_prefix hbdd_unfixed)

/-- Auxiliary B&B pruning rule instantiated with the incumbent `Vstar` over a nonempty set `C`
of already-evaluated valid partition combinations: if `Vstar ≤ auxBBBound`, then `Vstar` bounds
every completion `rFull` below and is attained by a valid combination `rBest ∈ C`. -/
theorem auxBB_prune_of_best_evaluated (hS : (boxSet ls us).Nonempty)
    (p : Fin (K + 1)) (rPrefix : (k : Fin K) → k.val < p.val → Part k)
    {C : Finset ((k : Fin K) → Part k)} (hC : C.Nonempty)
    (hC_mem : ∀ r ∈ C, ∀ k, r k ∈ A k)
    (hprune : C.inf' hC (fun r ↦
        sInf ((fun s ↦ ∑ k : Fin K, g k (r k) (P.couplingProj k s)) '' boxSet ls us)) ≤
      auxBBBound P g A ls us p rPrefix)
    {rFull : (k : Fin K) → Part k} (hr_mem : ∀ k, rFull k ∈ A k)
    (hext : ∀ (k : Fin K) (hk : k.val < p.val), rFull k = rPrefix k hk)
    (hbdd_prefix : BddBelow (auxPartialObj P g p rPrefix '' boxSet ls us))
    (hbdd_unfixed : ∀ k : Fin K, p.val ≤ k.val →
      BddBelow (g k (rFull k) '' P.blockCouplingBox k ls us)) :
    let Vstar := C.inf' hC (fun r ↦
      sInf ((fun s ↦ ∑ k : Fin K, g k (r k) (P.couplingProj k s)) '' boxSet ls us))
    Vstar ≤ sInf ((fun s ↦ ∑ k : Fin K, g k (rFull k) (P.couplingProj k s)) '' boxSet ls us) ∧
      ∃ rBest ∈ C, (∀ k, rBest k ∈ A k) ∧
        sInf ((fun s ↦ ∑ k : Fin K, g k (rBest k) (P.couplingProj k s)) '' boxSet ls us) =
          Vstar := by
  refine ⟨auxBB_prune P g A ls us hS p rPrefix hprune hr_mem hext hbdd_prefix hbdd_unfixed, ?_⟩
  obtain ⟨rBest, hrBest, hrBest_eq⟩ := Finset.exists_mem_eq_inf' hC (fun r ↦
    sInf ((fun s ↦ ∑ k : Fin K, g k (r k) (P.couplingProj k s)) '' boxSet ls us))
  exact ⟨rBest, hrBest, hC_mem rBest hrBest, hrBest_eq.symm⟩
end

theorem auxBBBound_le_completion_quad {ds K : ℕ} {Part : Fin K → Type*}
    (P : PartiallySeparableObj ds K)
    (m : (k : Fin K) → Part k → SeparableQuadModel (Fin (P.dsk k) ⊕ Fin (P.dk k)))
    (lx ux : (k : Fin K) → Part k → Fin (P.dk k) → ℝ) (corr : (k : Fin K) → Part k → ℝ)
    (A : (k : Fin K) → Finset (Part k)) {ls us : Fin ds → ℝ} (hls : ∀ i, ls i ≤ us i)
    (p : Fin (K + 1)) (rPrefix : (k : Fin K) → k.val < p.val → Part k)
    {rFull : (k : Fin K) → Part k} (hr_mem : ∀ k, rFull k ∈ A k)
    (hext : ∀ (k : Fin K) (hk : k.val < p.val), rFull k = rPrefix k hk) :
    auxBBBound P (fun k r ↦ (reducedModel (m k r) (lx k r) (ux k r) (corr k r)).eval)
        A ls us p rPrefix ≤
      sInf ((fun s ↦ ∑ k : Fin K, (reducedModel (m k (rFull k)) (lx k (rFull k))
        (ux k (rFull k)) (corr k (rFull k))).eval (P.couplingProj k s)) '' boxSet ls us) :=
  auxBBBound_le_completion_of_continuousOn P
    (fun k r ↦ (reducedModel (m k r) (lx k r) (ux k r) (corr k r)).eval) A ls us
    ((boxSet_nonempty_iff ls us).mpr hls) p rPrefix hr_mem hext
    fun k r _ ↦ (reducedModel (m k r) (lx k r) (ux k r) (corr k r)).continuous_eval.continuousOn

/-- Quadratic specialization of `auxBB_prune_of_best_evaluated` for `reducedModel`:
`nodeLowerBound ≤ Vstar`, every completion `rFull` has value at least `Vstar`, and `Vstar` is
attained by a valid evaluated combination `rBest ∈ C`. -/
theorem auxBB_prune_of_best_evaluated_quad {ds K : ℕ} {Part : Fin K → Type*}
    (P : PartiallySeparableObj ds K)
    (m : (k : Fin K) → Part k → SeparableQuadModel (Fin (P.dsk k) ⊕ Fin (P.dk k)))
    (lx ux : (k : Fin K) → Part k → Fin (P.dk k) → ℝ) (corr : (k : Fin K) → Part k → ℝ)
    (A : (k : Fin K) → Finset (Part k)) {ls us : Fin ds → ℝ} (hls : ∀ i, ls i ≤ us i)
    (p : Fin (K + 1)) (rPrefix : (k : Fin K) → k.val < p.val → Part k)
    {C : Finset ((k : Fin K) → Part k)} (hC : C.Nonempty)
    (hC_mem : ∀ r ∈ C, ∀ k, r k ∈ A k)
    (hprune : C.inf' hC (fun r ↦ sInf ((fun s ↦ ∑ k : Fin K,
        (reducedModel (m k (r k)) (lx k (r k)) (ux k (r k)) (corr k (r k))).eval
          (P.couplingProj k s)) '' boxSet ls us)) ≤
      auxBBBound P (fun k r ↦ (reducedModel (m k r) (lx k r) (ux k r) (corr k r)).eval)
        A ls us p rPrefix)
    {rFull : (k : Fin K) → Part k} (hr_mem : ∀ k, rFull k ∈ A k)
    (hext : ∀ (k : Fin K) (hk : k.val < p.val), rFull k = rPrefix k hk) :
    let g : (k : Fin K) → Part k → EuclideanSpace ℝ (Fin (P.dsk k)) → ℝ :=
      fun k r ↦ (reducedModel (m k r) (lx k r) (ux k r) (corr k r)).eval
    let Vstar := C.inf' hC (fun r ↦
      sInf ((fun s ↦ ∑ k : Fin K, g k (r k) (P.couplingProj k s)) '' boxSet ls us))
    nodeLowerBound P g A ls us ≤ Vstar ∧
      Vstar ≤ sInf ((fun s ↦ ∑ k : Fin K, g k (rFull k) (P.couplingProj k s)) '' boxSet ls us) ∧
      ∃ rBest ∈ C, (∀ k, rBest k ∈ A k) ∧
        sInf ((fun s ↦ ∑ k : Fin K, g k (rBest k) (P.couplingProj k s)) '' boxSet ls us) =
          Vstar := by
  intro g Vstar
  have hS : (boxSet ls us).Nonempty := (boxSet_nonempty_iff ls us).mpr hls
  have hcont : ∀ k, ∀ r ∈ A k, ContinuousOn (g k r) (P.blockCouplingBox k ls us) :=
    fun k r _ ↦ (reducedModel (m k r) (lx k r) (ux k r) (corr k r)).continuous_eval.continuousOn
  have hbdd_node : BddBelow (globalReducedFn P g A '' boxSet ls us) :=
    bddBelow_of_continuousOn_boxSet hS (continuousOn_globalReducedFn P g ls us hcont)
  obtain ⟨rBest, hrBest, hrBest_eq⟩ := Finset.exists_mem_eq_inf' hC (fun r ↦
    sInf ((fun s ↦ ∑ k : Fin K, g k (r k) (P.couplingProj k s)) '' boxSet ls us))
  have hlb_le : nodeLowerBound P g A ls us ≤ Vstar := by
    rw [nodeLowerBound_def, show Vstar = sInf ((fun s ↦
      ∑ k : Fin K, g k (rBest k) (P.couplingProj k s)) '' boxSet ls us) from hrBest_eq]
    refine le_csInf (hS.image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact (csInf_le hbdd_node (mem_image_of_mem _ hs)).trans
      (globalReducedFn_le_sum P g (hC_mem rBest hrBest) s)
  exact ⟨hlb_le,
    hprune.trans (auxBBBound_le_completion_quad P m lx ux corr A hls p rPrefix hr_mem hext),
    rBest, hrBest, hC_mem rBest hrBest, hrBest_eq.symm⟩

end AppendixAPruning

end Papers.arxiv_2610_20539

end
