module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swati Gupta, Tianjiao Li, "When is a better
   LLM worth paying for? Stochastic Optimization with Switching Mixed-Fidelity Oracles",
   arXiv:2610.21139v1, https://arxiv.org/abs/2610.21139. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2610_21139.SmoothConvex

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Mixed-Fidelity Stochastic First-Order Oracles and Mini-Batch Averaging

Mixed-fidelity stochastic first-order oracle model on `EuclideanSpace ℝ (Fin d)` with systematic
gradient bias, state-dependent variance, mini-batch variance reduction, and concrete non-degenerate
exact and biased state-dependent quadratic witnesses.

## Main declarations

- `StochasticOracle`, `StochasticOracle.meanGrad`, `StochasticOracle.meanGrad_def`,
  `StochasticOracle.integral_query_sub_meanGrad`.
- `IsMixedFidelityOracle`, `isMixedFidelityOracle_def`, `isMixedFidelityOracle_iff`,
  and parameter / integrability / bias / variance projections.
- `minibatchOracle`, `minibatchOracle_def`, `minibatchOracle_meanGrad`,
  `minibatchOracle_variance_le`, `isMixedFidelityOracle_minibatchOracle`.
- `exactGradientOracle`, `exactGradientOracle_meanGrad`,
  `isMixedFidelityOracle_exactGradientOracle`, `quadratic_exactGradientOracle_witness`,
  `stateDepQuadraticOracle`, `isMixedFidelityOracle_stateDepQuadraticOracle`.

## Source correspondence

Anchored to Swati Gupta and Tianjiao Li, *When is a better LLM worth paying for? Stochastic
Optimization with Switching Mixed-Fidelity Oracles*, `arXiv:2610.21139v1`
(`main_arXiv.tex`):

- Section 1 (`Eq. (1.2)`, `Eq. (1.3)`): `StochasticOracle`,
  `StochasticOracle.meanGrad`, `IsMixedFidelityOracle`, `exactGradientOracle`,
  `stateDepQuadraticOracle`.
- Section 3.1 (Algorithm 2 Step 5) and Appendix A.1 (mini-batch variance reduction):
  `minibatchOracle`, `minibatchOracle_meanGrad`, `minibatchOracle_variance_le`,
  `isMixedFidelityOracle_minibatchOracle`.
-/

public section

namespace Papers.arxiv_2610_21139

open MeasureTheory Set
open scoped ENNReal

section MixedFidelityOracle

/-- Pure-data bundle for a stochastic first-order oracle on `EuclideanSpace ℝ (Fin d)` driven by
randomness `Ξ`: records the stochastic gradient map `query`, per-query scalar `cost`, systematic
`bias` bound, state-dependent variance modulus `stateModulus`, and residual variance
`residualVarSq`. -/
@[ext]
structure StochasticOracle (d : ℕ) (Ξ : Type*) where
  /-- Stochastic gradient returned at point `x` and random seed `ξ`. -/
  query : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)
  /-- Known scalar cost of a single query to this oracle. -/
  cost : ℝ
  /-- Upper bound on the Euclidean norm of the systematic gradient bias. -/
  bias : ℝ
  /-- State-dependent variance modulus multiplying the optimality gap `f x - fStar`. -/
  stateModulus : ℝ
  /-- Residual variance bound near the optimum. -/
  residualVarSq : ℝ

/-- Mean stochastic gradient `g(x) = ∫ ξ, so.query x ξ ∂ν` of `so` under measure `ν`. -/
@[expose]
noncomputable def StochasticOracle.meanGrad {d : ℕ} {Ξ : Type*}
    (so : StochasticOracle d Ξ) [MeasurableSpace Ξ] (ν : Measure Ξ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ ξ, so.query x ξ ∂ν

/-- Definitional unfolding of `StochasticOracle.meanGrad`. -/
theorem StochasticOracle.meanGrad_def {d : ℕ} {Ξ : Type*}
    (so : StochasticOracle d Ξ) [MeasurableSpace Ξ] (ν : Measure Ξ)
    (x : EuclideanSpace ℝ (Fin d)) :
    so.meanGrad ν x = ∫ ξ, so.query x ξ ∂ν :=
  by rfl

/-- Under a probability measure `ν`, the centered stochastic gradient noise
`ξ ↦ so.query x ξ - so.meanGrad ν x` has zero expectation whenever `so.query x` is integrable. -/
theorem StochasticOracle.integral_query_sub_meanGrad {d : ℕ} {Ξ : Type*}
    (so : StochasticOracle d Ξ) [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    {x : EuclideanSpace ℝ (Fin d)} (hint : Integrable (so.query x) ν) :
    ∫ ξ, (so.query x ξ - so.meanGrad ν x) ∂ν = 0 := by
  rw [integral_sub hint (integrable_const (so.meanGrad ν x)), integral_const, probReal_univ,
    one_smul, ← StochasticOracle.meanGrad_def, sub_self]

/-- Mixed-fidelity stochastic first-order oracle condition over `X` with respect to measure `ν`,
objective `f`, and reference value `fStar`: nonnegativity of the four scalar parameters, joint
measurability of `Function.uncurry so.query`, `L²(ν)` integrability over `X`, uniform bias bound
`‖so.meanGrad ν x - gradient f x‖ ≤ so.bias`, and state-dependent variance bound
`∫ ξ, ‖so.query x ξ - so.meanGrad ν x‖ ^ 2 ∂ν ≤ so.stateModulus * (f x - fStar) + so.residualVarSq`.
-/
@[expose]
def IsMixedFidelityOracle {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (fStar : ℝ) (so : StochasticOracle d Ξ) : Prop :=
  0 ≤ so.cost ∧ 0 ≤ so.bias ∧ 0 ≤ so.stateModulus ∧ 0 ≤ so.residualVarSq ∧
    Measurable (Function.uncurry so.query) ∧
    (∀ x ∈ X, MemLp (so.query x) 2 ν) ∧
    (∀ x ∈ X, ‖so.meanGrad ν x - gradient f x‖ ≤ so.bias) ∧
    (∀ x ∈ X, ∫ ξ, ‖so.query x ξ - so.meanGrad ν x‖ ^ 2 ∂ν ≤
      so.stateModulus * (f x - fStar) + so.residualVarSq)

/-- Definitional equality for `IsMixedFidelityOracle`. -/
theorem isMixedFidelityOracle_def {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (fStar : ℝ) (so : StochasticOracle d Ξ) :
    IsMixedFidelityOracle ν X f fStar so =
      (0 ≤ so.cost ∧ 0 ≤ so.bias ∧ 0 ≤ so.stateModulus ∧ 0 ≤ so.residualVarSq ∧
        Measurable (Function.uncurry so.query) ∧
        (∀ x ∈ X, MemLp (so.query x) 2 ν) ∧
        (∀ x ∈ X, ‖so.meanGrad ν x - gradient f x‖ ≤ so.bias) ∧
        (∀ x ∈ X, ∫ ξ, ‖so.query x ξ - so.meanGrad ν x‖ ^ 2 ∂ν ≤
          so.stateModulus * (f x - fStar) + so.residualVarSq)) :=
  by rfl

/-- Logical equivalence unfolding `IsMixedFidelityOracle`. -/
@[grind =]
theorem isMixedFidelityOracle_iff {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar : ℝ} {so : StochasticOracle d Ξ} :
    IsMixedFidelityOracle ν X f fStar so ↔
      0 ≤ so.cost ∧ 0 ≤ so.bias ∧ 0 ≤ so.stateModulus ∧ 0 ≤ so.residualVarSq ∧
        Measurable (Function.uncurry so.query) ∧
        (∀ x ∈ X, MemLp (so.query x) 2 ν) ∧
        (∀ x ∈ X, ‖so.meanGrad ν x - gradient f x‖ ≤ so.bias) ∧
        (∀ x ∈ X, ∫ ξ, ‖so.query x ξ - so.meanGrad ν x‖ ^ 2 ∂ν ≤
          so.stateModulus * (f x - fStar) + so.residualVarSq) :=
  by rfl

section MixedFidelityOracleProjections

variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
  {X : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar : ℝ}
  {so : StochasticOracle d Ξ}

/-- Query cost nonnegativity for a mixed-fidelity oracle. -/
theorem IsMixedFidelityOracle.cost_nonneg (h : IsMixedFidelityOracle ν X f fStar so) :
    0 ≤ so.cost := h.1

/-- Systematic bias bound nonnegativity for a mixed-fidelity oracle. -/
theorem IsMixedFidelityOracle.bias_nonneg (h : IsMixedFidelityOracle ν X f fStar so) :
    0 ≤ so.bias := h.2.1

/-- State-dependent variance modulus nonnegativity for a mixed-fidelity oracle. -/
theorem IsMixedFidelityOracle.stateModulus_nonneg (h : IsMixedFidelityOracle ν X f fStar so) :
    0 ≤ so.stateModulus := h.2.2.1

/-- Residual variance nonnegativity for a mixed-fidelity oracle. -/
theorem IsMixedFidelityOracle.residualVarSq_nonneg (h : IsMixedFidelityOracle ν X f fStar so) :
    0 ≤ so.residualVarSq := h.2.2.2.1

/-- Joint measurability of the stochastic gradient kernel `Function.uncurry so.query`. -/
theorem IsMixedFidelityOracle.measurable_uncurry_query (h : IsMixedFidelityOracle ν X f fStar so) :
    Measurable (Function.uncurry so.query) :=
  h.2.2.2.2.1

/-- `L²(ν)` membership of `so.query x` at every feasible point `x ∈ X`. -/
theorem IsMixedFidelityOracle.memLp_query (h : IsMixedFidelityOracle ν X f fStar so)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) : MemLp (so.query x) 2 ν :=
  h.2.2.2.2.2.1 x hx

/-- Bochner integrability of `so.query x` under probability measure `ν` at any `x ∈ X`. -/
theorem IsMixedFidelityOracle.integrable_query [IsProbabilityMeasure ν]
    (h : IsMixedFidelityOracle ν X f fStar so) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    Integrable (so.query x) ν :=
  (h.memLp_query hx).integrable one_le_two

/-- Integrability of the squared centered stochastic gradient deviation
`ξ ↦ ‖so.query x ξ - so.meanGrad ν x‖ ^ 2` under probability measure `ν` at any `x ∈ X`. -/
theorem IsMixedFidelityOracle.integrable_norm_sub_meanGrad_sq [IsProbabilityMeasure ν]
    (h : IsMixedFidelityOracle ν X f fStar so) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    Integrable (fun ξ ↦ ‖so.query x ξ - so.meanGrad ν x‖ ^ 2) ν := by
  have hsub : MemLp (so.query x - fun _ ↦ so.meanGrad ν x) (2 : ℕ) ν :=
    (h.memLp_query hx).sub (memLp_const (so.meanGrad ν x))
  exact hsub.integrable_norm_pow (by decide)

/-- Zero-mean property of `ξ ↦ so.query x ξ - so.meanGrad ν x` under probability measure `ν`
for any `x ∈ X`. -/
theorem IsMixedFidelityOracle.integral_query_sub_meanGrad [IsProbabilityMeasure ν]
    (h : IsMixedFidelityOracle ν X f fStar so) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    ∫ ξ, (so.query x ξ - so.meanGrad ν x) ∂ν = 0 :=
  so.integral_query_sub_meanGrad ν (h.integrable_query hx)

/-- Systematic bias bound `‖so.meanGrad ν x - gradient f x‖ ≤ so.bias` at any `x ∈ X`. -/
theorem IsMixedFidelityOracle.norm_meanGrad_sub_gradient_le
    (h : IsMixedFidelityOracle ν X f fStar so) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    ‖so.meanGrad ν x - gradient f x‖ ≤ so.bias :=
  h.2.2.2.2.2.2.1 x hx

/-- State-dependent variance bound at any `x ∈ X`. -/
theorem IsMixedFidelityOracle.variance_le (h : IsMixedFidelityOracle ν X f fStar so)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    ∫ ξ, ‖so.query x ξ - so.meanGrad ν x‖ ^ 2 ∂ν ≤
      so.stateModulus * (f x - fStar) + so.residualVarSq :=
  h.2.2.2.2.2.2.2 x hx

end MixedFidelityOracleProjections

/-! ### Mini-batch averaging and `1 / m` variance reduction -/

section Minibatch

/-- Size-`m` i.i.d. mini-batch stochastic oracle formed from `so`, averaging `m` independent
queries `G(x, ξ) = (1 / m) • ∑ i : Fin m, so.query x (ξ i)` with scaled cost `m * so.cost` and
scaled variance parameters `so.stateModulus / m`, `so.residualVarSq / m`. -/
noncomputable def minibatchOracle {d : ℕ} {Ξ : Type*} (so : StochasticOracle d Ξ) (m : ℕ) :
    StochasticOracle d (Fin m → Ξ) where
  query := fun x ξ ↦ (1 / (m : ℝ)) • ∑ i : Fin m, so.query x (ξ i)
  cost := (m : ℝ) * so.cost
  bias := so.bias
  stateModulus := so.stateModulus / (m : ℝ)
  residualVarSq := so.residualVarSq / (m : ℝ)

/-- Definitional unfolding of `minibatchOracle`. -/
theorem minibatchOracle_def {d : ℕ} {Ξ : Type*} (so : StochasticOracle d Ξ) (m : ℕ) :
    minibatchOracle so m =
      { query := fun x ξ ↦ (1 / (m : ℝ)) • ∑ i : Fin m, so.query x (ξ i)
        cost := (m : ℝ) * so.cost
        bias := so.bias
        stateModulus := so.stateModulus / (m : ℝ)
        residualVarSq := so.residualVarSq / (m : ℝ) } :=
  by rfl

private lemma integrable_finset_sum_vec {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : Integrable (fun x ↦ f a x + ∑ i ∈ s, f i x) μ := hfa.add (ih hfs)
    simpa only [Finset.sum_insert ha] using hadd

private lemma integral_finset_sum_vec {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa (integrable_finset_sum_vec s hfs), ih hfs]

private lemma memLp_finset_sum_vec {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun a ↦ ∑ i ∈ s, f i a) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : MemLp (f a) p μ := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, MemLp (f i) p μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : MemLp (fun x ↦ f a x + ∑ i ∈ s, f i x) p μ := hfa.add (ih hfs)
    simpa only [Finset.sum_insert ha] using hadd

/-- For `0 < m`, the mean gradient of `minibatchOracle so m` under the i.i.d. product probability
measure `Measure.pi (fun _ : Fin m ↦ ν)` coincides with `so.meanGrad ν`. -/
theorem minibatchOracle_meanGrad {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] {X : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar : ℝ} {so : StochasticOracle d Ξ}
    (hso : IsMixedFidelityOracle ν X f fStar so) {m : ℕ} (hm : 0 < m)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    (minibatchOracle so m).meanGrad (Measure.pi fun _ : Fin m ↦ ν) x = so.meanGrad ν x := by
  set μ := Measure.pi fun _ : Fin m ↦ ν
  have hterm : ∀ i : Fin m, Integrable (fun ξ : Fin m → Ξ ↦ so.query x (ξ i)) μ := fun i ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ ν) i
    exact ((hso.memLp_query hx).comp_measurePreserving hmp).integrable one_le_two
  have heval : ∀ i : Fin m, ∫ ξ, so.query x (ξ i) ∂μ = so.meanGrad ν x := fun i ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ ν) i
    have hmap := hmp.map_eq
    have hsm : AEStronglyMeasurable (so.query x) (μ.map (Function.eval i)) := by
      rw [hmap]; exact (hso.integrable_query hx).aestronglyMeasurable
    rw [StochasticOracle.meanGrad_def, ← hmap,
      integral_map (measurable_pi_apply i).aemeasurable hsm]
  rw [StochasticOracle.meanGrad_def]
  change ∫ ξ, ((1 / (m : ℝ)) • ∑ i : Fin m, so.query x (ξ i)) ∂μ = so.meanGrad ν x
  rw [integral_smul, integral_finset_sum_vec _ fun i _ ↦ hterm i]
  simp only [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div_mul_cancel (Nat.cast_ne_zero.mpr hm.ne'),
    one_smul]

/-- For `0 < m`, the centered mini-batch variance under `Measure.pi (fun _ : Fin m ↦ ν)` equals
`(1 / m)` times the single-query variance, and hence satisfies the `(1 / m)`-scaled state-dependent
variance bound. -/
theorem minibatchOracle_variance_le {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] {X : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar : ℝ} {so : StochasticOracle d Ξ}
    (hso : IsMixedFidelityOracle ν X f fStar so) {m : ℕ} (hm : 0 < m)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    ∫ ξ, ‖(minibatchOracle so m).query x ξ -
        (minibatchOracle so m).meanGrad (Measure.pi fun _ : Fin m ↦ ν) x‖ ^ 2
        ∂(Measure.pi fun _ : Fin m ↦ ν) ≤
      (1 / (m : ℝ)) * (so.stateModulus * (f x - fStar) + so.residualVarSq) := by
  set μ := Measure.pi fun _ : Fin m ↦ ν
  set Z : Ξ → EuclideanSpace ℝ (Fin d) := fun s ↦ so.query x s - so.meanGrad ν x
  have hZ_lp : MemLp Z 2 ν := (hso.memLp_query hx).sub (memLp_const _)
  have hZ_int : Integrable Z ν := hZ_lp.integrable one_le_two
  have hZ_zero : ∫ s, Z s ∂ν = 0 := hso.integral_query_sub_meanGrad hx
  have hZ_sq_int : Integrable (fun s ↦ ‖Z s‖ ^ 2) ν := hso.integrable_norm_sub_meanGrad_sq hx
  have hmean := minibatchOracle_meanGrad ν hso hm hx
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hpt : ∀ ξ : Fin m → Ξ,
      ‖(minibatchOracle so m).query x ξ - (minibatchOracle so m).meanGrad μ x‖ ^ 2 =
        (1 / (m : ℝ) ^ 2) *
          ∑ i : Fin m, ∑ j : Fin m, inner ℝ (Z (ξ i)) (Z (ξ j)) := by
    intro ξ
    have hdiff : (minibatchOracle so m).query x ξ - (minibatchOracle so m).meanGrad μ x =
        (1 / (m : ℝ)) • ∑ i : Fin m, Z (ξ i) := by
      rw [hmean]
      change (1 / (m : ℝ)) • (∑ i : Fin m, so.query x (ξ i)) - so.meanGrad ν x = _
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div_mul_cancel hm0, one_smul]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, one_div_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
  have hpair_int : ∀ i j : Fin m,
      Integrable (fun ξ : Fin m → Ξ ↦ inner ℝ (Z (ξ i)) (Z (ξ j))) μ := fun i j ↦ by
    have hZi : MemLp (fun ξ : Fin m → Ξ ↦ Z (ξ i)) 2 μ :=
      hZ_lp.comp_measurePreserving (MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ ν) i)
    have hZj : MemLp (fun ξ : Fin m → Ξ ↦ Z (ξ j)) 2 μ :=
      hZ_lp.comp_measurePreserving (MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ ν) j)
    have hmeas : AEStronglyMeasurable (fun ξ : Fin m → Ξ ↦ inner ℝ (Z (ξ i)) (Z (ξ j))) μ :=
      continuous_inner.comp_aestronglyMeasurable
        (hZi.aestronglyMeasurable.prodMk hZj.aestronglyMeasurable)
    have hdom : Integrable (fun ξ : Fin m → Ξ ↦ ‖Z (ξ i)‖ * ‖Z (ξ j)‖) μ :=
      hZi.norm.integrable_mul hZj.norm
    exact hdom.mono' hmeas (Filter.Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hoff : ∀ i j : Fin m, i ≠ j →
      ∫ ξ, inner ℝ (Z (ξ i)) (Z (ξ j)) ∂μ = 0 := fun i j hij ↦ by
    have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin m ↦ ν) hij
    have hg_int : Integrable (fun p : Ξ × Ξ ↦ inner ℝ (Z p.1) (Z p.2)) (ν.prod ν) := by
      have hdom : Integrable (fun p : Ξ × Ξ ↦ ‖Z p.1‖ * ‖Z p.2‖) (ν.prod ν) :=
        hZ_int.norm.mul_prod hZ_int.norm
      have hm1 : AEStronglyMeasurable (fun p : Ξ × Ξ ↦ Z p.1) (ν.prod ν) :=
        hZ_int.aestronglyMeasurable.comp_fst
      have hm2 : AEStronglyMeasurable (fun p : Ξ × Ξ ↦ Z p.2) (ν.prod ν) :=
        hZ_int.aestronglyMeasurable.comp_snd
      exact hdom.mono' (continuous_inner.comp_aestronglyMeasurable (hm1.prodMk hm2))
        (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
    have hmap_eq := hmp.map_eq
    have hsm : AEStronglyMeasurable (fun p : Ξ × Ξ ↦ inner ℝ (Z p.1) (Z p.2))
        (μ.map fun a ↦ (a i, a j)) := by
      rw [hmap_eq]; exact hg_int.aestronglyMeasurable
    have hmap : ∫ ξ, inner ℝ (Z (ξ i)) (Z (ξ j)) ∂μ =
        ∫ p, inner ℝ (Z p.1) (Z p.2) ∂(ν.prod ν) := by
      rw [← hmap_eq, integral_map ((measurable_pi_apply i).prodMk
        (measurable_pi_apply j)).aemeasurable hsm]
    rw [hmap, MeasureTheory.integral_prod _ hg_int]
    have hinner : ∀ s : Ξ, ∫ t, inner ℝ (Z s) (Z t) ∂ν = 0 := fun s ↦ by
      have hcomm := (innerSL ℝ (Z s)).integral_comp_comm hZ_int
      change ∫ t, (innerSL ℝ (Z s)) (Z t) ∂ν = 0
      rw [hcomm, hZ_zero, map_zero]
    simp [hinner]
  have hdiag : ∀ i : Fin m, ∫ ξ, inner ℝ (Z (ξ i)) (Z (ξ i)) ∂μ = ∫ s, ‖Z s‖ ^ 2 ∂ν := fun i ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ ν) i
    have hmap_eq := hmp.map_eq
    have hsm : AEStronglyMeasurable (fun s ↦ ‖Z s‖ ^ 2) (μ.map (Function.eval i)) := by
      rw [hmap_eq]; exact hZ_sq_int.aestronglyMeasurable
    simp_rw [real_inner_self_eq_norm_sq]
    rw [← hmap_eq, integral_map (measurable_pi_apply i).aemeasurable hsm]
  simp_rw [hpt]
  have houter_int : ∀ i : Fin m,
      Integrable (fun ξ : Fin m → Ξ ↦ ∑ j : Fin m, inner ℝ (Z (ξ i)) (Z (ξ j))) μ := fun i ↦
    integrable_finset_sum_vec Finset.univ fun j _ ↦ hpair_int i j
  rw [integral_const_mul, integral_finset_sum_vec _ fun i _ ↦ houter_int i]
  have hsum_eq : ∑ i : Fin m, ∫ ξ, (∑ j : Fin m, inner ℝ (Z (ξ i)) (Z (ξ j))) ∂μ =
      (m : ℝ) * ∫ s, ‖Z s‖ ^ 2 ∂ν := by
    have hinner_sum : ∀ i : Fin m,
        ∫ ξ, (∑ j : Fin m, inner ℝ (Z (ξ i)) (Z (ξ j))) ∂μ = ∫ s, ‖Z s‖ ^ 2 ∂ν := fun i ↦ by
      rw [integral_finset_sum_vec _ fun j _ ↦ hpair_int i j,
        Finset.sum_eq_single i (fun j _ hji ↦ hoff i j hji.symm)
          (fun hi ↦ absurd (Finset.mem_univ i) hi), hdiag i]
    simp only [hinner_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_eq, show (1 / (m : ℝ) ^ 2) * ((m : ℝ) * ∫ s, ‖Z s‖ ^ 2 ∂ν) =
      (1 / (m : ℝ)) * ∫ s, ‖Z s‖ ^ 2 ∂ν by field_simp]
  exact mul_le_mul_of_nonneg_left (hso.variance_le hx) (by positivity)

/-- For `0 < m`, `minibatchOracle so m` satisfies `IsMixedFidelityOracle` under the i.i.d. product
probability measure `Measure.pi (fun _ : Fin m ↦ ν)`. -/
theorem isMixedFidelityOracle_minibatchOracle {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] {X : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar : ℝ} {so : StochasticOracle d Ξ}
    (hso : IsMixedFidelityOracle ν X f fStar so) {m : ℕ} (hm : 0 < m) :
    IsMixedFidelityOracle (Measure.pi fun _ : Fin m ↦ ν) X f fStar (minibatchOracle so m) := by
  set μ := Measure.pi fun _ : Fin m ↦ ν
  refine ⟨mul_nonneg (Nat.cast_nonneg m) hso.cost_nonneg, hso.bias_nonneg,
    div_nonneg hso.stateModulus_nonneg (Nat.cast_nonneg m),
    div_nonneg hso.residualVarSq_nonneg (Nat.cast_nonneg m), ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · change Measurable fun p : EuclideanSpace ℝ (Fin d) × (Fin m → Ξ) ↦
      (1 / (m : ℝ)) • ∑ i : Fin m, so.query p.1 (p.2 i)
    refine (Finset.measurable_sum _ fun i _ ↦ ?_).const_smul (1 / (m : ℝ))
    exact hso.measurable_uncurry_query.comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  · change MemLp (fun ξ : Fin m → Ξ ↦ (1 / (m : ℝ)) • ∑ i : Fin m, so.query x (ξ i)) 2 μ
    refine (memLp_finset_sum_vec _ fun i _ ↦ ?_).const_smul (1 / (m : ℝ))
    exact (hso.memLp_query hx).comp_measurePreserving
      (MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ ν) i)
  · rw [minibatchOracle_meanGrad ν hso hm hx]
    exact hso.norm_meanGrad_sub_gradient_le hx
  · have hv := minibatchOracle_variance_le ν hso hm hx
    dsimp only [minibatchOracle] at hv ⊢
    convert hv using 1
    ring

end Minibatch

/-! ### Concrete exact and state-dependent quadratic oracle witnesses -/

section ConcreteWitnesses

/-- Deterministic exact-gradient oracle returning `gradient f x` with cost `cost` and zero bias,
state-dependent variance modulus, and residual variance. -/
noncomputable def exactGradientOracle {d : ℕ} (Ξ : Type*)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (cost : ℝ) : StochasticOracle d Ξ where
  query := fun x _ ↦ gradient f x
  cost := cost
  bias := 0
  stateModulus := 0
  residualVarSq := 0

/-- Definitional unfolding of `exactGradientOracle`. -/
theorem exactGradientOracle_def {d : ℕ} (Ξ : Type*)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (cost : ℝ) :
    exactGradientOracle Ξ f cost =
      { query := fun x _ ↦ gradient f x
        cost := cost
        bias := 0
        stateModulus := 0
        residualVarSq := 0 } :=
  by rfl

/-- Under any probability measure `ν`, the mean gradient of `exactGradientOracle` equals
`gradient f x`. -/
@[simp]
theorem exactGradientOracle_meanGrad {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (cost : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (exactGradientOracle Ξ f cost).meanGrad ν x = gradient f x := by
  rw [StochasticOracle.meanGrad_def, exactGradientOracle_def, integral_const, probReal_univ,
    one_smul]

/-- For any `0 ≤ cost` and measurable `gradient f`, `exactGradientOracle Ξ f cost` satisfies
`IsMixedFidelityOracle` on every constraint set `X`. -/
theorem isMixedFidelityOracle_exactGradientOracle {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (X : Set (EuclideanSpace ℝ (Fin d)))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable (gradient f)) (fStar : ℝ) {cost : ℝ}
    (hcost : 0 ≤ cost) :
    IsMixedFidelityOracle ν X f fStar (exactGradientOracle Ξ f cost) := by
  refine ⟨hcost, le_rfl, le_rfl, le_rfl, hg.comp measurable_fst,
    fun x _ ↦ memLp_const (gradient f x), fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · rw [exactGradientOracle_meanGrad, sub_self, norm_zero]
    exact le_rfl
  · rw [exactGradientOracle_meanGrad]
    simp [exactGradientOracle_def]

/-- Joint non-degenerate witness on `EuclideanSpace ℝ (Fin d)` (`0 < μ`, `xStar ∈ X`):
`x ↦ μ / 2 * ‖x - xStar‖ ^ 2` satisfies `IsSmoothStronglyConvex μ μ`, attains its unique
constrained minimum `optVal X _ = 0` at `optPoint = xStar`, and `exactGradientOracle` satisfies
`IsMixedFidelityOracle`. -/
theorem quadratic_exactGradientOracle_witness {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXclosed : IsClosed X) (hXconv : Convex ℝ X) {μ cost : ℝ} (hμ : 0 < μ) (hcost : 0 ≤ cost)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ X) :
    IsSmoothStronglyConvex μ μ (fun x ↦ μ / 2 * ‖x - xStar‖ ^ 2) ∧
      optPoint X ⟨xStar, hxStar⟩ hXclosed hXconv
          (isSmoothStronglyConvex_half_mul_norm_sub_sq hμ xStar) = xStar ∧
      optVal X (fun x ↦ μ / 2 * ‖x - xStar‖ ^ 2) = 0 ∧
      IsMixedFidelityOracle ν X (fun x ↦ μ / 2 * ‖x - xStar‖ ^ 2)
        (optVal X (fun x ↦ μ / 2 * ‖x - xStar‖ ^ 2))
        (exactGradientOracle Ξ (fun x ↦ μ / 2 * ‖x - xStar‖ ^ 2) cost) := by
  have hf := isSmoothStronglyConvex_half_mul_norm_sub_sq hμ xStar
  have hmin : IsMinOn (fun x ↦ μ / 2 * ‖x - xStar‖ ^ 2) X xStar := fun y _ ↦ by
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    exact mul_nonneg (div_nonneg hμ.le zero_le_two) (sq_nonneg _)
  have hopt_eq : xStar = optPoint X ⟨xStar, hxStar⟩ hXclosed hXconv hf :=
    eq_optPoint_of_isMinOn ⟨xStar, hxStar⟩ hXclosed hXconv hf hxStar hmin
  have hval : optVal X (fun x ↦ μ / 2 * ‖x - xStar‖ ^ 2) = 0 := by
    rw [optVal_eq_of_isMinOn hxStar hmin]; simp
  exact ⟨hf, hopt_eq.symm, hval,
    isMixedFidelityOracle_exactGradientOracle ν X hf.hasLipschitzGrad.continuous_grad.measurable
      _ hcost⟩

/-- Non-degenerate biased state-dependent stochastic oracle on `EuclideanSpace ℝ (Fin d)` for the
quadratic objective `x ↦ μ / 2 * ‖x - xStar‖ ^ 2`: queries return
`(1 + ζ ξ) • (μ • (x - xStar)) + b`, exhibiting systematic bias `‖b‖` and state-dependent variance
modulus `2 * μ * (∫ ξ, (ζ ξ) ^ 2 ∂ν)`. -/
noncomputable def stateDepQuadraticOracle {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) (μ : ℝ) (xStar b : EuclideanSpace ℝ (Fin d)) (ζ : Ξ → ℝ) (cost : ℝ) :
    StochasticOracle d Ξ where
  query := fun x ξ ↦ (1 + ζ ξ) • (μ • (x - xStar)) + b
  cost := cost
  bias := ‖b‖
  stateModulus := 2 * μ * ∫ ξ, (ζ ξ) ^ 2 ∂ν
  residualVarSq := 0

/-- Definitional unfolding of `stateDepQuadraticOracle`. -/
theorem stateDepQuadraticOracle_def {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) (μ : ℝ) (xStar b : EuclideanSpace ℝ (Fin d)) (ζ : Ξ → ℝ) (cost : ℝ) :
    stateDepQuadraticOracle ν μ xStar b ζ cost =
      { query := fun x ξ ↦ (1 + ζ ξ) • (μ • (x - xStar)) + b
        cost := cost
        bias := ‖b‖
        stateModulus := 2 * μ * ∫ ξ, (ζ ξ) ^ 2 ∂ν
        residualVarSq := 0 } :=
  by rfl

/-- For any measurable centered `L²(ν)` scalar multiplier `ζ`, `0 < μ`, and `0 ≤ cost`,
`stateDepQuadraticOracle ν μ xStar b ζ cost` satisfies `IsMixedFidelityOracle` for
`x ↦ μ / 2 * ‖x - xStar‖ ^ 2` with nonzero bias `‖b‖` and state-dependent variance modulus
`2 * μ * ∫ ξ, (ζ ξ) ^ 2 ∂ν`. -/
theorem isMixedFidelityOracle_stateDepQuadraticOracle {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (X : Set (EuclideanSpace ℝ (Fin d)))
    {μ cost : ℝ} (hμ : 0 < μ) (hcost : 0 ≤ cost) (xStar b : EuclideanSpace ℝ (Fin d))
    {ζ : Ξ → ℝ} (hζ_meas : Measurable ζ) (hζ_lp : MemLp ζ 2 ν) (hζ_zero : ∫ ξ, ζ ξ ∂ν = 0) :
    IsMixedFidelityOracle ν X (fun x ↦ μ / 2 * ‖x - xStar‖ ^ 2) 0
      (stateDepQuadraticOracle ν μ xStar b ζ cost) := by
  have hζ_int : Integrable ζ ν := hζ_lp.integrable one_le_two
  have hζ_sq_nn : 0 ≤ ∫ ξ, (ζ ξ) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  have hmean : ∀ x : EuclideanSpace ℝ (Fin d),
      (stateDepQuadraticOracle ν μ xStar b ζ cost).meanGrad ν x = μ • (x - xStar) + b := by
    intro x
    have h1 : Integrable (fun ξ ↦ (1 + ζ ξ) • (μ • (x - xStar))) ν :=
      ((integrable_const (1 : ℝ)).add hζ_int).smul_const (μ • (x - xStar))
    rw [StochasticOracle.meanGrad_def, stateDepQuadraticOracle_def,
      integral_add h1 (integrable_const b), integral_smul_const,
      integral_add (integrable_const (1 : ℝ)) hζ_int, integral_const, hζ_zero, probReal_univ,
      smul_eq_mul, mul_one, add_zero, one_smul, integral_const, probReal_univ, one_smul]
  have hmeas_q : Measurable (Function.uncurry
      (stateDepQuadraticOracle ν μ xStar b ζ cost).query) := by
    change Measurable fun p : EuclideanSpace ℝ (Fin d) × Ξ ↦
      (1 + ζ p.2) • (μ • (p.1 - xStar)) + b
    exact (((measurable_const.add (hζ_meas.comp measurable_snd)).smul
      ((measurable_fst.sub measurable_const).const_smul μ)).add measurable_const)
  refine ⟨hcost, norm_nonneg b, mul_nonneg (by positivity) hζ_sq_nn, le_rfl, hmeas_q,
    fun x _ ↦ ?_, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · exact (((memLp_const (1 : ℝ)).add hζ_lp).smul
      (memLp_top_const (μ • (x - xStar))) (p := 2) (q := ∞)).add (memLp_const b)
  · rw [hmean x, gradient_half_mul_norm_sub_sq μ xStar x, add_sub_cancel_left]
    exact le_rfl
  · rw [hmean x]
    have hdiff : (fun ξ ↦
        ‖(stateDepQuadraticOracle ν μ xStar b ζ cost).query x ξ - (μ • (x - xStar) + b)‖ ^ 2) =
        fun ξ ↦ (ζ ξ) ^ 2 * (μ ^ 2 * ‖x - xStar‖ ^ 2) := by
      ext ξ
      have hsub : (1 + ζ ξ) • (μ • (x - xStar)) + b - (μ • (x - xStar) + b) =
          ζ ξ • (μ • (x - xStar)) := by
        rw [add_smul, one_smul]; abel
      change ‖(1 + ζ ξ) • (μ • (x - xStar)) + b - (μ • (x - xStar) + b)‖ ^ 2 = _
      rw [hsub, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
        sq_abs, sq_abs]
    rw [hdiff, integral_mul_const]
    dsimp only [stateDepQuadraticOracle]
    exact le_of_eq (by ring)

end ConcreteWitnesses

end MixedFidelityOracle

end Papers.arxiv_2610_21139
