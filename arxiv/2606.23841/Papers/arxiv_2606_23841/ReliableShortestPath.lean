module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Esteban Leiva, Andrés L. Medaglia, and
Luis F. Zuluaga, "Computational Framework for Bézier Distributions", arXiv:2606.23841 (v1),
https://arxiv.org/abs/2606.23841v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2606_23841.BezierConvolution

/-!
# Data-Driven Shortest $\alpha$-Reliable Paths with Bézier Travel Times

Formalization of the shortest $\alpha$-reliable path (S-$\alpha$RP) formulation on networks with
independent Bézier edge travel times and the optimistic infeasibility pruning criterion of the
pulse algorithm from Section 8 of Leiva, Medaglia, and Zuluaga
(`arXiv:2606.23841v1`).

## Main declarations

- `pathCost`, `pathCost_nil`, `pathCost_cons`, `pathCost_append`, `pathCost_nonneg`.
- `pathTravelTime`, `pathTravelTime_nil`, `pathTravelTime_cons`, `pathTravelTime_append`.
- `IsIndepBezierTravelTime`, `ae_mem_Icc_of_map_eq_bezierMeasure`,
  `ae_le_pathTravelTime_of_isIndepBezierTravelTime`.
- `IsAlphaReliablePath`, `isAlphaReliablePath_def`, `isAlphaReliablePath_iff`,
  `IsShortestAlphaReliablePath`.
- `prob_pathTravelTime_le_mono`, `not_isAlphaReliablePath_append_of_optimistic_lt`,
  `not_isAlphaReliablePath_append_of_support_lower_bound`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2606.23841v1`, Section 8):
- Section 8 (`main.tex:839-846`): `pathCost`, `pathTravelTime`, `IsIndepBezierTravelTime`,
  `IsAlphaReliablePath`, `IsShortestAlphaReliablePath`,
  `not_isAlphaReliablePath_append_of_optimistic_lt`,
  `not_isAlphaReliablePath_append_of_support_lower_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23841

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### Path costs, random travel times, and $\alpha$-reliability -/

section ShortestAlphaReliablePath

/-- Deterministic total cost $c(\mathcal{P}) = \sum_{e \in \mathcal{P}} c_e$ of an edge sequence
`p : List E`. -/
@[expose]
def pathCost {E : Type*} (cost : E → ℝ) (p : List E) : ℝ :=
  (p.map cost).sum

/-- Definitional unfolding of `pathCost`. -/
theorem pathCost_def {E : Type*} (cost : E → ℝ) (p : List E) :
    pathCost cost p = (p.map cost).sum := rfl

@[simp, grind =]
theorem pathCost_nil {E : Type*} (cost : E → ℝ) : pathCost cost [] = 0 := rfl

@[simp, grind =]
theorem pathCost_cons {E : Type*} (cost : E → ℝ) (e : E) (p : List E) :
    pathCost cost (e :: p) = cost e + pathCost cost p := by
  simp [pathCost_def]

@[simp, grind =]
theorem pathCost_append {E : Type*} (cost : E → ℝ) (p₁ p₂ : List E) :
    pathCost cost (p₁ ++ p₂) = pathCost cost p₁ + pathCost cost p₂ := by
  simp [pathCost_def]

/-- Nonnegativity of `pathCost cost p` when all edge costs are nonnegative. -/
theorem pathCost_nonneg {E : Type*} {cost : E → ℝ} (hcost : ∀ e : E, 0 ≤ cost e) (p : List E) :
    0 ≤ pathCost cost p := by
  induction p with
  | nil => simp
  | cons e p ih => rw [pathCost_cons]; exact add_nonneg (hcost e) ih

/-- Random total travel time $\tilde{t}(\mathcal{P}) = \sum_{e \in \mathcal{P}} \tilde{t}_e$ of a
path `p : List E` under edge travel times `τ : E → Ω → ℝ`. -/
@[expose]
def pathTravelTime {E Ω : Type*} (τ : E → Ω → ℝ) (p : List E) (ω : Ω) : ℝ :=
  (p.map (fun e ↦ τ e ω)).sum

/-- Definitional unfolding of `pathTravelTime`. -/
theorem pathTravelTime_def {E Ω : Type*} (τ : E → Ω → ℝ) (p : List E) (ω : Ω) :
    pathTravelTime τ p ω = (p.map (fun e ↦ τ e ω)).sum := rfl

@[simp, grind =]
theorem pathTravelTime_nil {E Ω : Type*} (τ : E → Ω → ℝ) (ω : Ω) :
    pathTravelTime τ [] ω = 0 := rfl

@[simp, grind =]
theorem pathTravelTime_cons {E Ω : Type*} (τ : E → Ω → ℝ) (e : E) (p : List E) (ω : Ω) :
    pathTravelTime τ (e :: p) ω = τ e ω + pathTravelTime τ p ω := by
  simp [pathTravelTime_def]

@[simp, grind =]
theorem pathTravelTime_append {E Ω : Type*} (τ : E → Ω → ℝ) (p₁ p₂ : List E) (ω : Ω) :
    pathTravelTime τ (p₁ ++ p₂) ω = pathTravelTime τ p₁ ω + pathTravelTime τ p₂ ω := by
  simp [pathTravelTime_def]

/-- Independent Bézier travel-time model on a network with edge set `E`: the edge travel times
`τ e` are mutually independent random variables (`iIndepFun τ P`), each distributed according to
`bezierMeasure (n e) (ctrl e).1 (ctrl e).2` for a valid Bézier parameter pair
`ctrl e ∈ bezierValidSet (n e) (a e) (b e)`. -/
@[expose]
def IsIndepBezierTravelTime {E Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : E → Ω → ℝ) (n : E → ℕ) (a b : E → ℝ)
    (ctrl : ∀ e : E, EuclideanSpace ℝ (Fin (n e + 1)) × EuclideanSpace ℝ (Fin (n e + 1))) :
    Prop :=
  iIndepFun τ P ∧
    ∀ e : E, AEMeasurable (τ e) P ∧
      ctrl e ∈ bezierValidSet (n e) (a e) (b e) ∧
      P.map (τ e) = bezierMeasure (n e) (ctrl e).1 (ctrl e).2

/-- Almost-sure support containment: any random variable `X` whose law is
`bezierMeasure n p.1 p.2` for `p ∈ bezierValidSet n a b` lies in `[a, b]` almost surely. -/
theorem ae_mem_Icc_of_map_eq_bezierMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_meas : AEMeasurable X P) {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) (hX : P.map X = bezierMeasure n p.1 p.2) :
    ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b := by
  have hprob_b : IsProbabilityMeasure (bezierMeasure n p.1 p.2) :=
    isProbabilityMeasure_bezierMeasure hp
  have hnull_left : P {ω | X ω < a} = 0 := by
    have hle_set : {ω | X ω < a} ⊆ X ⁻¹' Set.Iic a := fun _ h ↦ le_of_lt h
    have h0 : P (X ⁻¹' Set.Iic a) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hX_meas measurableSet_Iic, hX]
      have hcdf := bezierCdf_eq_zero_of_le hp (le_refl a)
      rw [bezierCdf_def, ProbabilityTheory.cdf_eq_real, measureReal_def,
        ENNReal.toReal_eq_zero_iff] at hcdf
      exact hcdf.resolve_right (measure_ne_top _ _)
    exact measure_mono_null hle_set h0
  have hnull_right : P {ω | b < X ω} = 0 := by
    have h1 : P (X ⁻¹' Set.Iic b) = 1 := by
      rw [← Measure.map_apply_of_aemeasurable hX_meas measurableSet_Iic, hX]
      have hcdf := bezierCdf_eq_one_of_le hp (le_refl b)
      rw [bezierCdf_def, ProbabilityTheory.cdf_eq_real, measureReal_def,
        ENNReal.toReal_eq_one_iff] at hcdf
      exact hcdf
    have h1' : P (hX_meas.mk X ⁻¹' Set.Iic b) = 1 := by
      rw [← h1]
      exact measure_congr (hX_meas.ae_eq_mk.symm.preimage _)
    have h0' : P (hX_meas.mk X ⁻¹' Set.Iic b)ᶜ = 0 :=
      (prob_compl_eq_zero_iff (hX_meas.measurable_mk measurableSet_Iic)).mpr h1'
    have hsub : {ω | b < X ω} ⊆ (hX_meas.mk X ⁻¹' Set.Iic b)ᶜ ∪ {ω | X ω ≠ hX_meas.mk X ω} := by
      intro ω hω
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_preimage, Set.mem_Iic,
        Set.mem_ofPred_eq, not_le] at hω ⊢
      by_cases heq : X ω = hX_meas.mk X ω
      · exact Or.inl (heq ▸ hω)
      · exact Or.inr heq
    exact measure_mono_null hsub (measure_union_null h0' (ae_iff.mp hX_meas.ae_eq_mk))
  have hcompl_icc : {ω | X ω ∉ Set.Icc a b} = {ω | X ω < a} ∪ {ω | b < X ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_union, not_and_or, not_le]
  rw [ae_iff, hcompl_icc]
  exact measure_union_null hnull_left hnull_right

/-- Almost-sure lower bound on the cumulative Bézier travel time of any path `p` by the sum
`pathCost a p` of the left support endpoints. -/
theorem ae_le_pathTravelTime_of_isIndepBezierTravelTime {E Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : E → Ω → ℝ} {n : E → ℕ} {a b : E → ℝ}
    {ctrl : ∀ e : E, EuclideanSpace ℝ (Fin (n e + 1)) × EuclideanSpace ℝ (Fin (n e + 1))}
    (hmodel : IsIndepBezierTravelTime P τ n a b ctrl) (p : List E) :
    ∀ᵐ ω ∂P, pathCost a p ≤ pathTravelTime τ p ω := by
  induction p with
  | nil =>
    exact Filter.Eventually.of_forall fun _ ↦ by simp
  | cons e p ih =>
    have he := ae_mem_Icc_of_map_eq_bezierMeasure (hmodel.2 e).1 (hmodel.2 e).2.1
      (hmodel.2 e).2.2
    filter_upwards [he, ih] with ω heω hpω
    rw [pathCost_cons, pathTravelTime_cons]
    exact add_le_add heω.1 hpω

/-- Chance constraint $\mathbb{P}[\tilde{t}(\mathcal{P}) \le T] \ge \alpha$ defining an
$\alpha$-reliable path with time budget $T$. -/
@[expose]
def IsAlphaReliablePath {E Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : E → Ω → ℝ) (T α : ℝ) (p : List E) : Prop :=
  α ≤ P.real {ω | pathTravelTime τ p ω ≤ T}

/-- Definitional unfolding of `IsAlphaReliablePath`. -/
theorem isAlphaReliablePath_def {E Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : E → Ω → ℝ) (T α : ℝ) (p : List E) :
    IsAlphaReliablePath P τ T α p = (α ≤ P.real {ω | pathTravelTime τ p ω ≤ T}) := rfl

@[simp, grind =]
theorem isAlphaReliablePath_iff {E Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : E → Ω → ℝ) (T α : ℝ) (p : List E) :
    IsAlphaReliablePath P τ T α p ↔ α ≤ P.real {ω | pathTravelTime τ p ω ≤ T} := Iff.rfl

/-- Shortest $\alpha$-reliable path (S-$\alpha$RP) optimality: `pStar` is a valid $\alpha$-reliable
path minimizing deterministic cost `pathCost cost p` among all valid $\alpha$-reliable paths. -/
@[expose]
def IsShortestAlphaReliablePath {E Ω : Type*} [MeasurableSpace Ω] (cost : E → ℝ)
    (P : Measure Ω) (τ : E → Ω → ℝ) (isValidPath : List E → Prop) (T α : ℝ)
    (pStar : List E) : Prop :=
  isValidPath pStar ∧ IsAlphaReliablePath P τ T α pStar ∧
    ∀ p : List E, isValidPath p → IsAlphaReliablePath P τ T α p →
      pathCost cost pStar ≤ pathCost cost p

/-- Monotonicity of on-time arrival probability under almost-sure travel-time lower bounds. -/
theorem prob_pathTravelTime_le_mono {E Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : E → Ω → ℝ} {p₁ p₂ : List E} {L T : ℝ}
    (hL : ∀ᵐ ω ∂P, L ≤ pathTravelTime τ p₂ ω) :
    P.real {ω | pathTravelTime τ (p₁ ++ p₂) ω ≤ T} ≤
      P.real {ω | pathTravelTime τ p₁ ω + L ≤ T} := by
  have hsub : {ω | pathTravelTime τ (p₁ ++ p₂) ω ≤ T} ⊆
      {ω | pathTravelTime τ p₁ ω + L ≤ T} ∪ {ω | ¬ L ≤ pathTravelTime τ p₂ ω} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, pathTravelTime_append] at hω ⊢
    by_cases hLω : L ≤ pathTravelTime τ p₂ ω
    · exact Or.inl (by linarith)
    · exact Or.inr hLω
  have hle : P {ω | pathTravelTime τ (p₁ ++ p₂) ω ≤ T} ≤
      P {ω | pathTravelTime τ p₁ ω + L ≤ T} := by
    calc P {ω | pathTravelTime τ (p₁ ++ p₂) ω ≤ T}
        ≤ P ({ω | pathTravelTime τ p₁ ω + L ≤ T} ∪ {ω | ¬ L ≤ pathTravelTime τ p₂ ω}) :=
          measure_mono hsub
      _ ≤ P {ω | pathTravelTime τ p₁ ω + L ≤ T} + P {ω | ¬ L ≤ pathTravelTime τ p₂ ω} :=
          measure_union_le _ _
      _ = P {ω | pathTravelTime τ p₁ ω + L ≤ T} := by
          rw [ae_iff.mp hL, add_zero]
  exact ENNReal.toReal_mono (measure_ne_top P _) hle

/-- **Optimistic infeasibility pruning soundness** (Section 8, pulse algorithm): if any completion
`p₂` of a partial path `p₁` has best-case travel-time lower bound `L` almost surely and the
optimistic arrival probability `P.real {ω | pathTravelTime τ p₁ ω + L ≤ T}` is strictly below `α`,
then `p₁ ++ p₂` is not $\alpha$-reliable and can be safely pruned. -/
theorem not_isAlphaReliablePath_append_of_optimistic_lt {E Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : E → Ω → ℝ} {p₁ p₂ : List E} {L T α : ℝ}
    (hL : ∀ᵐ ω ∂P, L ≤ pathTravelTime τ p₂ ω)
    (hopt : P.real {ω | pathTravelTime τ p₁ ω + L ≤ T} < α) :
    ¬ IsAlphaReliablePath P τ T α (p₁ ++ p₂) := by
  rw [isAlphaReliablePath_iff, not_le]
  exact (prob_pathTravelTime_le_mono hL).trans_lt hopt

/-- Specialization of optimistic infeasibility pruning to independent Bézier edge travel times: if
`P.real {ω | pathTravelTime τ p₁ ω + pathCost a p₂ ≤ T} < α`, then `p₁ ++ p₂` cannot be
$\alpha$-reliable. -/
theorem not_isAlphaReliablePath_append_of_support_lower_bound {E Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : E → Ω → ℝ} {n : E → ℕ} {a b : E → ℝ}
    {ctrl : ∀ e : E, EuclideanSpace ℝ (Fin (n e + 1)) × EuclideanSpace ℝ (Fin (n e + 1))}
    (hmodel : IsIndepBezierTravelTime P τ n a b ctrl) {p₁ p₂ : List E} {T α : ℝ}
    (hopt : P.real {ω | pathTravelTime τ p₁ ω + pathCost a p₂ ≤ T} < α) :
    ¬ IsAlphaReliablePath P τ T α (p₁ ++ p₂) :=
  not_isAlphaReliablePath_append_of_optimistic_lt
    (ae_le_pathTravelTime_of_isIndepBezierTravelTime hmodel p₂) hopt

end ShortestAlphaReliablePath

end Papers.arxiv_2606_23841
