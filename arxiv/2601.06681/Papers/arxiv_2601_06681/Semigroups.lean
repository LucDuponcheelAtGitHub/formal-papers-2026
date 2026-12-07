module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Tadej, Ricardo Martinez-Garcia,
   Michael Hecht, "Extinction and persistence criteria in non-local Klausmeier model of
   vegetation dynamics on flat landscapes", arXiv:2601.06681 (v2),
   https://arxiv.org/abs/2601.06681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.DirichletSemigroup.BoundarySemigroup
public import PaperLib.Analysis.Semigroups.Constructions
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Papers.arxiv_2601_06681.DispersalOperator
public import Papers.arxiv_2601_06681.FunctionSpaces
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
public import TauCeti.Analysis.Semigroups.ExponentialShift

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Semigroups.Resolvent.Basic

/-!
# Semigroup Generators for the Non-Local Klausmeier Model (arXiv:2601.06681v2)

This module formalizes the linear semigroup generators from Section 2.1 of Tadej,
Martinez-Garcia, and Hecht (`arXiv:2601.06681v2`), proved under standard Lean axioms:

- **Vegetation dispersal semigroup**: $\mathcal{A} v = d_v \mathcal{L} v - B v$ is a bounded
  linear operator on $C_{0,\Omega}(\mathbb{R}^n)$ generating the uniformly continuous contraction
  semigroup $\mathcal{T}_{\mathcal{A}}(t) = e^{t \mathcal{A}}$ with operator-norm continuity,
  exponential decay bound $\|\mathcal{T}_{\mathcal{A}}(t)\| \le e^{-Bt}$, positivity preservation,
  constant-bound preservation, and exact $C^1$ differentiation for Duhamel curves.
- **Water diffusion semigroup**: $\mathcal{B} w = d_w \Delta w - w$ on
  `TauCeti.PDE.DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))` ($C_0(\Omega)$) generates
  a strongly continuous contraction semigroup $\mathcal{T}_{\mathcal{B}}(t)$ with
  $\|\mathcal{T}_{\mathcal{B}}(t)\| \le e^{-t}$, whose generator domain contains smooth
  compactly supported test functions.

## Main declarations

- `dispersalSemigroupGen`, `dispersalSemigroupGen_apply`, `dispersalSemigroupGen_eq_kernel_sub`
- `dispersalSemigroup`, `dispersalSemigroup_apply`, `continuous_dispersalSemigroup`,
  `dispersalSemigroup_realOperator_of_nonneg`, `norm_dispersalSemigroup_le`,
  `norm_dispersalSemigroup_realOperator_le`, `dispersalSemigroup_generator`,
  `isClassicalSolution_dispersalSemigroup`, `dispersalSemigroup_nonneg`,
  `dispersalSemigroup_le_const`, `hasDerivWithinAt_dispersalDuhamel`
- `waterSemigroup`, `waterSemigroup_apply`, `norm_waterSemigroup_le`,
  `norm_waterSemigroup_realOperator_le`, `ofTestFunctionC0_mem_waterSemigroup_domain`,
  `waterSemigroup_generator_ofTestFunction`

## Source correspondence

- `main.tex` Section 2.1:
  - Lemma `\label{lem:A_SEMIGROUP_GENERATOR}`: `dispersalSemigroup`,
    `continuous_dispersalSemigroup`, `norm_dispersalSemigroup_le`,
    `isClassicalSolution_dispersalSemigroup`.
  - Lemma `\label{lem:B_SEMIGROUP_GENERATOR}`: `waterSemigroup`, `norm_waterSemigroup_le`,
    `ofTestFunctionC0_mem_waterSemigroup_domain`, `waterSemigroup_generator_ofTestFunction`.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal NNReal Real Topology

namespace Papers.arxiv_2601_06681

open TauCeti.Semigroups
open TauCeti.PDE

/-! ### Section 1: Vegetation dispersal semigroup `𝒜 = dᵥ ℒ - B I` on `C_{0,Ω}(ℝⁿ)` -/

section VegetationSemigroup

variable {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}

/-- The bounded linear generator $\mathcal{A} v = d_v \mathcal{L} v - B v$ on
$C_{0,\Omega}(\mathbb{R}^n)$. -/
def dispersalSemigroupGen (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (d_v B : ℝ) : CZeroOmega Ω →L[ℝ] CZeroOmega Ω :=
  d_v • dispersalOp hJ Ω hΩb - B • ContinuousLinearMap.id ℝ (CZeroOmega Ω)

/-- Pointwise evaluation of the vegetation dispersal generator `dispersalSemigroupGen`. -/
theorem dispersalSemigroupGen_apply (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (d_v B : ℝ) (v : CZeroOmega Ω) :
    dispersalSemigroupGen hJ Ω hΩb d_v B v = d_v • dispersalOp hJ Ω hΩb v - B • v :=
  rfl

/-- Splitting `dispersalSemigroupGen` into the convolution kernel operator and a scalar multiple of
the identity operator. -/
theorem dispersalSemigroupGen_eq_kernel_sub (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (d_v B : ℝ) :
    dispersalSemigroupGen hJ Ω hΩb d_v B =
      d_v • dispersalKernelOp hJ Ω hΩb - (d_v + B) • ContinuousLinearMap.id ℝ (CZeroOmega Ω) := by
  ext v x
  simp only [dispersalSemigroupGen, dispersalOp_def, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, CZeroOmega.sub_apply, CZeroOmega.smul_apply]
  ring

private theorem exp_smul_id_cZeroOmega (Ω : Opens (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    NormedSpace.exp (r • ContinuousLinearMap.id ℝ (CZeroOmega Ω)) =
      Real.exp r • ContinuousLinearMap.id ℝ (CZeroOmega Ω) := by
  let +nondep : NormedAlgebra ℚ (CZeroOmega Ω →L[ℝ] CZeroOmega Ω) := .restrictScalars ℚ ℝ _
  let I := ContinuousLinearMap.id ℝ (CZeroOmega Ω)
  have hpow : ∀ k : ℕ, ((k.factorial : ℚ)⁻¹ • (r • I) ^ k) =
      (r ^ k / (k.factorial : ℝ)) • I := by
    intro k
    have hIk : I ^ k = I := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', ih]; ext v x; rfl
    rw [smul_pow, hIk, ← IsScalarTower.algebraMap_smul ℝ ((k.factorial : ℚ)⁻¹), map_inv₀,
      map_natCast, smul_smul, div_eq_inv_mul]
  have hsum1 : HasSum (fun k : ℕ ↦ (r ^ k / (k.factorial : ℝ)) • I)
      (NormedSpace.exp (r • I)) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (r • I)).congr_fun fun k ↦ (hpow k).symm
  have hsum2 : HasSum (fun k : ℕ ↦ (r ^ k / (k.factorial : ℝ)) • I) (Real.exp r • I) := by
    have hR : HasSum (fun k : ℕ ↦ r ^ k / (k.factorial : ℝ)) (Real.exp r) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp r
    exact hR.smul_const I
  exact hsum1.unique hsum2

private theorem exp_dispersalKernelOp_split (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (d_v B t : ℝ) :
    NormedSpace.exp (t • dispersalSemigroupGen hJ Ω hΩb d_v B) =
      Real.exp (-(t * (d_v + B))) •
        NormedSpace.exp ((t * d_v) • dispersalKernelOp hJ Ω hΩb) := by
  let +nondep : NormedAlgebra ℚ (CZeroOmega Ω →L[ℝ] CZeroOmega Ω) := .restrictScalars ℚ ℝ _
  let K := dispersalKernelOp hJ Ω hΩb
  let I : CZeroOmega Ω →L[ℝ] CZeroOmega Ω := ContinuousLinearMap.id ℝ (CZeroOmega Ω)
  have hsplit : t • dispersalSemigroupGen hJ Ω hΩb d_v B =
      (-(t * (d_v + B))) • I + (t * d_v) • K := by
    rw [dispersalSemigroupGen_eq_kernel_sub]
    ext v x
    simp only [K, I, smul_apply, sub_apply, add_apply, ContinuousLinearMap.id_apply,
      CZeroOmega.smul_apply, CZeroOmega.sub_apply, CZeroOmega.add_apply]
    ring
  have hcomm : Commute ((-(t * (d_v + B))) • I) ((t * d_v) • K) :=
    ((Commute.one_left K).smul_left (-(t * (d_v + B)))).smul_right (t * d_v)
  rw [hsplit, NormedSpace.exp_add_of_commute hcomm, exp_smul_id_cZeroOmega Ω (-(t * (d_v + B)))]
  ext v x; rfl

private theorem norm_exp_dispersalSemigroupGen_le (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_v B t : ℝ} (hd_v : 0 ≤ d_v) (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • dispersalSemigroupGen hJ Ω hΩb d_v B)‖ ≤ Real.exp (-B * t) := by
  let +nondep : NormedAlgebra ℚ (CZeroOmega Ω →L[ℝ] CZeroOmega Ω) := .restrictScalars ℚ ℝ _
  let K := dispersalKernelOp hJ Ω hΩb
  rw [exp_dispersalKernelOp_split, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hK_norm : ‖NormedSpace.exp ((t * d_v) • K)‖ ≤ Real.exp (t * d_v) := by
    calc ‖NormedSpace.exp ((t * d_v) • K)‖
        ≤ Real.exp (‖(t * d_v) • K‖) :=
          TauCeti.norm_exp_le_exp_norm ContinuousLinearMap.norm_id_le _
      _ ≤ Real.exp (t * d_v) := by
          refine Real.exp_le_exp.mpr ?_
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg ht hd_v)]
          exact mul_le_of_le_one_right (mul_nonneg ht hd_v) (norm_dispersalKernelOp_le hJ Ω hΩb)
  calc Real.exp (-(t * (d_v + B))) * ‖NormedSpace.exp ((t * d_v) • K)‖
      ≤ Real.exp (-(t * (d_v + B))) * Real.exp (t * d_v) :=
        mul_le_mul_of_nonneg_left hK_norm (Real.exp_nonneg _)
    _ = Real.exp (-B * t) := by
        rw [← Real.exp_add]; congr 1; ring

/-- The uniformly continuous contraction semigroup $\mathcal{T}_{\mathcal{A}}(t) =
e^{t \mathcal{A}}$ generated by $\mathcal{A} = d_v \mathcal{L} - B I$ on
$C_{0,\Omega}(\mathbb{R}^n)$ for $d_v, B \ge 0$. -/
def dispersalSemigroup (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_v B : ℝ} (hd_v : 0 ≤ d_v) (hB : 0 ≤ B) : ContractionSemigroup (CZeroOmega Ω) where
  toStronglyContinuousSemigroup :=
    StronglyContinuousSemigroup.ofBounded (dispersalSemigroupGen hJ Ω hΩb d_v B)
  contracting t := by
    change ‖(StronglyContinuousSemigroup.ofBounded
      (dispersalSemigroupGen hJ Ω hΩb d_v B)) t‖ ≤ 1
    rw [StronglyContinuousSemigroup.ofBounded_apply]
    refine (norm_exp_dispersalSemigroupGen_le hJ Ω hΩb hd_v t.2).trans ?_
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB) t.2)

/-- Explicit exponential representation of the vegetation dispersal semigroup at `t : ℝ≥0`. -/
@[simp]
theorem dispersalSemigroup_apply (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_v B : ℝ} (hd_v : 0 ≤ d_v) (hB : 0 ≤ B) (t : ℝ≥0) :
    dispersalSemigroup hJ Ω hΩb hd_v hB t =
      NormedSpace.exp ((t : ℝ) • dispersalSemigroupGen hJ Ω hΩb d_v B) :=
  StronglyContinuousSemigroup.ofBounded_apply _ t

/-- Operator-norm continuity (uniform continuity) of the vegetation dispersal semigroup on
$[0, \infty)$. -/
theorem continuous_dispersalSemigroup (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_v B : ℝ} (hd_v : 0 ≤ d_v) (hB : 0 ≤ B) :
    Continuous (fun t : ℝ≥0 ↦
      (dispersalSemigroup hJ Ω hΩb hd_v hB t : CZeroOmega Ω →L[ℝ] CZeroOmega Ω)) :=
  StronglyContinuousSemigroup.ofBounded_continuous (dispersalSemigroupGen hJ Ω hΩb d_v B)

/-- Exponential representation of the real-time operator of `dispersalSemigroup` for `0 ≤ t`. -/
theorem dispersalSemigroup_realOperator_of_nonneg (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_v B : ℝ} (hd_v : 0 ≤ d_v) (hB : 0 ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    (dispersalSemigroup hJ Ω hΩb hd_v hB).realOperator t =
      NormedSpace.exp (t • dispersalSemigroupGen hJ Ω hΩb d_v B) :=
  StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg _ ht

/-- Exponential decay estimate $\|\mathcal{T}_{\mathcal{A}}(t)\| \le e^{-Bt}$ for `t : ℝ≥0`. -/
theorem norm_dispersalSemigroup_le (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_v B : ℝ} (hd_v : 0 ≤ d_v) (hB : 0 ≤ B) (t : ℝ≥0) :
    ‖dispersalSemigroup hJ Ω hΩb hd_v hB t‖ ≤ Real.exp (-B * (t : ℝ)) := by
  rw [dispersalSemigroup_apply]
  exact norm_exp_dispersalSemigroupGen_le hJ Ω hΩb hd_v t.2

/-- Exponential decay estimate for the real-time operator of `dispersalSemigroup` when `0 ≤ t`. -/
theorem norm_dispersalSemigroup_realOperator_le (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_v B : ℝ} (hd_v : 0 ≤ d_v) (hB : 0 ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    ‖(dispersalSemigroup hJ Ω hΩb hd_v hB).realOperator t‖ ≤ Real.exp (-B * t) := by
  rw [dispersalSemigroup_realOperator_of_nonneg hJ Ω hΩb hd_v hB ht]
  exact norm_exp_dispersalSemigroupGen_le hJ Ω hΩb hd_v ht

/-- The generator of `dispersalSemigroup` equals `dispersalSemigroupGen` with domain `⊤`. -/
theorem dispersalSemigroup_generator (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_v B : ℝ} (hd_v : 0 ≤ d_v) (hB : 0 ≤ B) :
    (dispersalSemigroup hJ Ω hΩb hd_v hB).generator =
      (dispersalSemigroupGen hJ Ω hΩb d_v B : CZeroOmega Ω →ₗ[ℝ] CZeroOmega Ω).toPMap ⊤ :=
  StronglyContinuousSemigroup.ofBounded_generator _

/-- Every initial datum $v_0 \in C_{0,\Omega}(\mathbb{R}^n)$ yields a classical Cauchy-problem
solution for the vegetation dispersal semigroup. -/
theorem isClassicalSolution_dispersalSemigroup (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_v B : ℝ} (hd_v : 0 ≤ d_v) (hB : 0 ≤ B) (v₀ : CZeroOmega Ω) :
    IsClassicalSolution (dispersalSemigroup hJ Ω hΩb hd_v hB).generator v₀
      (fun t ↦ (dispersalSemigroup hJ Ω hΩb hd_v hB).realOperator t v₀) := by
  let S := (dispersalSemigroup hJ Ω hΩb hd_v hB).toStronglyContinuousSemigroup
  exact S.isClassicalSolution_realOperator ⟨v₀, by
    change v₀ ∈ (StronglyContinuousSemigroup.ofBounded _).domain
    rw [StronglyContinuousSemigroup.ofBounded_domain_eq_top]
    trivial⟩

private theorem continuousLinearMap_pow_apply_nonneg {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {K : CZeroOmega Ω →L[ℝ] CZeroOmega Ω}
    (hK : ∀ {v : CZeroOmega Ω}, (∀ x, 0 ≤ v x) → ∀ x, 0 ≤ K v x)
    {v : CZeroOmega Ω} (hv : ∀ x, 0 ≤ v x) :
    ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)), 0 ≤ ((K ^ k) v) x
  | 0, x => by simpa [ContinuousLinearMap.one_def] using hv x
  | k + 1, x => by
    rw [pow_succ']
    exact hK (continuousLinearMap_pow_apply_nonneg hK hv k) x

private theorem continuousLinearMap_pow_apply_le_const {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {K : CZeroOmega Ω →L[ℝ] CZeroOmega Ω}
    (hK1 : ∀ {c : ℝ}, 0 ≤ c → ∀ {v : CZeroOmega Ω}, (∀ x, v x ≤ c) → ∀ x, K v x ≤ c)
    {c : ℝ} (hc : 0 ≤ c) {v : CZeroOmega Ω} (hvc : ∀ x, v x ≤ c) :
    ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)), ((K ^ k) v) x ≤ c
  | 0, x => by simpa [ContinuousLinearMap.one_def] using hvc x
  | k + 1, x => by
    rw [pow_succ']
    exact hK1 hc (continuousLinearMap_pow_apply_le_const hK1 hc hvc k) x

private theorem dispersalKernelOp_le_const (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {c : ℝ} (hc : 0 ≤ c) {v : CZeroOmega Ω} (hv : ∀ x, v x ≤ c)
    (x : EuclideanSpace ℝ (Fin n)) :
    dispersalKernelOp hJ Ω hΩb v x ≤ c := by
  by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
  · rw [dispersalKernelOp_apply_mem hJ Ω hΩb v hx]
    have hint1 : Integrable (fun y ↦ J (x - y) * v y) (volume.restrict (Ω : Set _)) := by
      refine (hJ.integrable.comp_sub_left x |>.mono_measure Measure.restrict_le_self).norm.const_mul
        ‖v‖ |>.mono' ?_ ?_
      · exact (hJ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          (v.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet)
      · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg _), mul_comm]
        calc |v y| * J (x - y) ≤ ‖v‖ * J (x - y) :=
              mul_le_mul_of_nonneg_right (v.norm_apply_le y) (hJ.nonneg _)
          _ = ‖v‖ * ‖J (x - y)‖ := by rw [Real.norm_of_nonneg (hJ.nonneg _)]
    have hint2 : Integrable (fun y ↦ J (x - y) * c) (volume.restrict (Ω : Set _)) :=
      (hJ.integrable.comp_sub_left x).restrict.mul_const c
    calc ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))), J (x - y) * v y
        ≤ ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))), J (x - y) * c :=
          setIntegral_mono_on hint1 hint2 Ω.isOpen.measurableSet fun y _ ↦
            mul_le_mul_of_nonneg_left (hv y) (hJ.nonneg _)
      _ = c * ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))), J (x - y) := by
          rw [integral_mul_const, mul_comm]
      _ ≤ c * ∫ y, J (x - y) := by
          refine mul_le_mul_of_nonneg_left ?_ hc
          exact setIntegral_le_integral (hJ.integrable.comp_sub_left x)
            (Eventually.of_forall fun y ↦ hJ.nonneg _)
      _ = c * 1 := by
          congr 1
          have hsub : (fun y ↦ J (x - y)) = fun y ↦ J (y - x) := funext fun y ↦ by
            rw [← hJ.symm (y - x), neg_sub]
          rw [hsub, integral_sub_right_eq_self, hJ.integral_eq_one]
      _ = c := mul_one c
  · rw [dispersalKernelOp_apply_notMem hJ Ω hΩb v hx]
    exact hc

private def evalCLM_cZeroOmega (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : CZeroOmega Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun (v : CZeroOmega Ω) ↦ v x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun (v : CZeroOmega Ω) ↦ by
      change |v x| ≤ 1 * ‖v‖
      simpa only [one_mul] using v.norm_apply_le x

private theorem tendsto_eval_exp_smul {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (K : CZeroOmega Ω →L[ℝ] CZeroOmega Ω)
    (r : ℝ) (v : CZeroOmega Ω) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (r ^ k / (k.factorial : ℝ)) * ((K ^ k) v x))
      atTop (𝓝 (NormedSpace.exp (r • K) v x)) := by
  let +nondep : NormedAlgebra ℚ (CZeroOmega Ω →L[ℝ] CZeroOmega Ω) := .restrictScalars ℚ ℝ _
  have hsum : HasSum (fun k : ℕ ↦ (r ^ k / (k.factorial : ℝ)) • (K ^ k))
      (NormedSpace.exp (r • K)) := by
    refine (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (r • K)).congr_fun fun k ↦ ?_
    rw [smul_pow, ← IsScalarTower.algebraMap_smul ℝ ((k.factorial : ℚ)⁻¹), map_inv₀, map_natCast,
      smul_smul, div_eq_inv_mul]
  let ev : (CZeroOmega Ω →L[ℝ] CZeroOmega Ω) →L[ℝ] ℝ :=
    (evalCLM_cZeroOmega Ω x).comp (ContinuousLinearMap.apply ℝ (CZeroOmega Ω) v)
  have hev : HasSum (fun k : ℕ ↦ ev ((r ^ k / (k.factorial : ℝ)) • (K ^ k)))
      (ev (NormedSpace.exp (r • K))) :=
    hsum.map ev ev.continuous
  have hcongr : (fun k : ℕ ↦ ev ((r ^ k / (k.factorial : ℝ)) • (K ^ k))) =
      fun k : ℕ ↦ (r ^ k / (k.factorial : ℝ)) * ((K ^ k) v x) := by
    ext k
    change ((r ^ k / (k.factorial : ℝ)) • (K ^ k)) v x = _
    rw [smul_apply, CZeroOmega.smul_apply]
  rw [hcongr] at hev
  exact hev.tendsto_sum_nat

/-- Nonnegativity preservation for the vegetation dispersal semigroup: $v_0 \ge 0$ implies
$\mathcal{T}_{\mathcal{A}}(t) v_0 \ge 0$ for all $t \ge 0$. -/
theorem dispersalSemigroup_nonneg (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_v B : ℝ} (hd_v : 0 ≤ d_v) (hB : 0 ≤ B) {t : ℝ} (ht : 0 ≤ t)
    {v₀ : CZeroOmega Ω} (hv₀ : ∀ x, 0 ≤ v₀ x) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ (dispersalSemigroup hJ Ω hΩb hd_v hB).realOperator t v₀ x := by
  rw [dispersalSemigroup_realOperator_of_nonneg hJ Ω hΩb hd_v hB ht,
    exp_dispersalKernelOp_split, smul_apply, CZeroOmega.smul_apply]
  refine mul_nonneg (Real.exp_nonneg _) ?_
  have htend := tendsto_eval_exp_smul (dispersalKernelOp hJ Ω hΩb) (t * d_v) v₀ x
  refine ge_of_tendsto htend (Eventually.of_forall fun N ↦ Finset.sum_nonneg fun k _ ↦ ?_)
  refine mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg ht hd_v) k) (Nat.cast_nonneg _)) ?_
  exact continuousLinearMap_pow_apply_nonneg (fun {u} hu y ↦ dispersalKernelOp_nonneg hJ Ω hΩb hu y)
    hv₀ k x

/-- Exponentially damped upper-bound preservation for the vegetation dispersal semigroup: if
$v_0 \le c$ with $c \ge 0$, then $\mathcal{T}_{\mathcal{A}}(t) v_0 \le e^{-Bt} c$ for all
$t \ge 0$. -/
theorem dispersalSemigroup_le_const (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_v B : ℝ} (hd_v : 0 ≤ d_v) (hB : 0 ≤ B) {t : ℝ} (ht : 0 ≤ t)
    {c : ℝ} (hc : 0 ≤ c) {v₀ : CZeroOmega Ω} (hv₀_le : ∀ x, v₀ x ≤ c)
    (x : EuclideanSpace ℝ (Fin n)) :
    (dispersalSemigroup hJ Ω hΩb hd_v hB).realOperator t v₀ x ≤ Real.exp (-B * t) * c := by
  let K := dispersalKernelOp hJ Ω hΩb
  rw [dispersalSemigroup_realOperator_of_nonneg hJ Ω hΩb hd_v hB ht,
    exp_dispersalKernelOp_split, smul_apply, CZeroOmega.smul_apply]
  have hle_exp : NormedSpace.exp ((t * d_v) • K) v₀ x ≤ Real.exp (t * d_v) * c := by
    have htend := tendsto_eval_exp_smul K (t * d_v) v₀ x
    have hR : HasSum (fun k : ℕ ↦ (t * d_v) ^ k / (k.factorial : ℝ)) (Real.exp (t * d_v)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (t * d_v)
    have hexp_sum : Tendsto
        (fun N : ℕ ↦ (∑ k ∈ Finset.range N, (t * d_v) ^ k / (k.factorial : ℝ)) * c)
        atTop (𝓝 (Real.exp (t * d_v) * c)) :=
      hR.tendsto_sum_nat.mul_const c
    refine le_of_tendsto_of_tendsto htend hexp_sum (Eventually.of_forall fun N ↦ ?_)
    change ∑ k ∈ Finset.range N, (t * d_v) ^ k / (k.factorial : ℝ) * ((K ^ k) v₀ x) ≤
      (∑ k ∈ Finset.range N, (t * d_v) ^ k / (k.factorial : ℝ)) * c
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_
      (div_nonneg (pow_nonneg (mul_nonneg ht hd_v) k) (Nat.cast_nonneg _))
    exact continuousLinearMap_pow_apply_le_const
      (fun {r} hr {u} hu y ↦ dispersalKernelOp_le_const hJ Ω hΩb hr hu y) hc hv₀_le k x
  calc Real.exp (-(t * (d_v + B))) * NormedSpace.exp ((t * d_v) • K) v₀ x
      ≤ Real.exp (-(t * (d_v + B))) * (Real.exp (t * d_v) * c) :=
        mul_le_mul_of_nonneg_left hle_exp (Real.exp_nonneg _)
    _ = Real.exp (-B * t) * c := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Exact Fréchet time-differentiability of the Duhamel integral curve for `dispersalSemigroup`
on $[0, T)$ with continuous forcing $g$. -/
theorem hasDerivWithinAt_dispersalDuhamel (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_v B : ℝ} (hd_v : 0 ≤ d_v) (hB : 0 ≤ B) {T : ℝ} (hT : 0 < T)
    (v₀ : CZeroOmega Ω) {g : ℝ → CZeroOmega Ω} (hg : ContinuousOn g (Set.Icc 0 T)) :
    let A := dispersalSemigroupGen hJ Ω hΩb d_v B
    let v : ℝ → CZeroOmega Ω := fun t ↦
      (dispersalSemigroup hJ Ω hΩb hd_v hB).realOperator t v₀ +
        ∫ s in (0 : ℝ)..t,
          (dispersalSemigroup hJ Ω hΩb hd_v hB).realOperator (t - s) (g s)
    ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt v (A (v t) + g t) (Set.Ico 0 T) t := by
  intro A v t ht
  have hS_cont : Continuous (fun r : ℝ ↦ NormedSpace.exp (r • A)) :=
    (differentiable_exp_smul_const ℝ A).continuous
  have hS_deriv : ∀ r : ℝ,
      HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A)) (A.comp (NormedSpace.exp (r • A))) r :=
    fun r ↦ by
      have h1 := hasDerivAt_exp_smul_const A r
      have hcomm1 : NormedSpace.exp (r • A) * A = A * NormedSpace.exp (r • A) :=
        (((Commute.refl A).smul_left r).exp_left).eq
      have hcomm2 : A * NormedSpace.exp (r • A) = A.comp (NormedSpace.exp (r • A)) := rfl
      rwa [hcomm1, hcomm2] at h1
  let h_ext : ℝ → CZeroOmega Ω := fun s ↦ NormedSpace.exp ((-s) • A) (g (max 0 (min s T)))
  have hclamp_maps : ∀ s : ℝ, max 0 (min s T) ∈ Set.Icc 0 T := fun s ↦
    ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
  have hclamp_eq : ∀ s ∈ Set.Icc 0 T, max 0 (min s T) = s := fun s hs ↦ by
    rw [min_eq_left hs.2, max_eq_right hs.1]
  have hh_ext_cont : Continuous h_ext := by
    refine Continuous.clm_apply (hS_cont.comp continuous_neg) ?_
    exact hg.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hclamp_maps
  have hv_eq : Set.EqOn v
      (fun r ↦ NormedSpace.exp (r • A) (v₀ + ∫ s in (0 : ℝ)..r, h_ext s)) (Set.Icc 0 T) := by
    intro r hr
    dsimp only [v]
    rw [dispersalSemigroup_realOperator_of_nonneg hJ Ω hΩb hd_v hB hr.1]
    have hint_r : IntervalIntegrable h_ext volume 0 r := hh_ext_cont.intervalIntegrable 0 r
    rw [map_add, ← (NormedSpace.exp (r • A)).intervalIntegral_comp_comm hint_r]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hr.1] at hs
    have hs_Icc : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans hr.2⟩
    rw [dispersalSemigroup_realOperator_of_nonneg hJ Ω hΩb hd_v hB (sub_nonneg.mpr hs.2)]
    dsimp only [h_ext]
    rw [hclamp_eq s hs_Icc]
    symm
    exact (ContinuousLinearMap.exp_add_smul_apply A r (-s) (g s)).symm.trans (by
      rw [← sub_eq_add_neg])
  let I : ℝ → CZeroOmega Ω := fun r ↦ v₀ + ∫ s in (0 : ℝ)..r, h_ext s
  have hI_deriv : HasDerivAt I (h_ext t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hh_ext_cont.intervalIntegrable 0 t)
      (hh_ext_cont.stronglyMeasurableAtFilter _ _) hh_ext_cont.continuousAt).const_add v₀
  have hprod :
      HasDerivWithinAt (fun r ↦ NormedSpace.exp (r • A) (I r))
        ((A.comp (NormedSpace.exp (t • A))) (I t) + NormedSpace.exp (t • A) (h_ext t))
        (Set.Ico 0 T) t :=
    ((hS_deriv t).hasDerivWithinAt).clm_apply hI_deriv.hasDerivWithinAt
  have hval_eq :
      (A.comp (NormedSpace.exp (t • A))) (I t) + NormedSpace.exp (t • A) (h_ext t) =
        A (v t) + g t := by
    have hvt : v t = NormedSpace.exp (t • A) (I t) := hv_eq ⟨ht.1, ht.2.le⟩
    rw [ContinuousLinearMap.comp_apply, ← hvt]
    congr 1
    dsimp only [h_ext]
    rw [hclamp_eq t ⟨ht.1, ht.2.le⟩, ← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel,
      zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  rw [hval_eq] at hprod
  exact hprod.congr_of_eventuallyEq_of_mem
    (eventually_nhdsWithin_of_forall fun r hr ↦ hv_eq ⟨hr.1, hr.2.le⟩) ht

end VegetationSemigroup

/-! ### Section 2: Water diffusion semigroup `ℬ = d_w Δ - I` on `C₀(Ω)` -/

section WaterSemigroup

variable {n : ℕ} {hn : 0 < n} {α : ℝ≥0}

/-- The strongly continuous contraction semigroup generated by $\mathcal{B} = d_w \Delta - I$ on
$C_0(\Omega)$ (`TauCeti.PDE.DirichletC0Space`) for a bounded $C^{2,\alpha}$ domain
$\Omega \subset \mathbb{R}^n$ and $d_w \ge 0$. -/
def waterSemigroup (hα : 0 < α) (hα1 : α < 1) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w : ℝ} (hd_w : 0 ≤ d_w) :
    ContractionSemigroup (DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  let Sscaled := (dirichletSemigroupC0 hα hα1 hΩ).rescale (NNReal.mk d_w hd_w)
  Sscaled.toStronglyContinuousSemigroup.expShiftContraction 1
    (Sscaled.hasGrowthBound_of_nonneg_omega zero_le_one)

/-- Pointwise evaluation of the water diffusion semigroup `waterSemigroup` on
`DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))`. -/
theorem waterSemigroup_apply (hα : 0 < α) (hα1 : α < 1) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w : ℝ} (hd_w : 0 ≤ d_w) (t : ℝ≥0)
    (w : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    waterSemigroup hα hα1 hΩ hd_w t w =
      Real.exp (-(t : ℝ)) •
        dirichletSemigroupC0 hα hα1 hΩ (NNReal.mk d_w hd_w * t) w := by
  dsimp only [waterSemigroup]
  rw [StronglyContinuousSemigroup.expShiftContraction_apply, smul_apply, one_mul,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply, ContractionSemigroup.rescale_apply]

/-- Exponential decay estimate $\|\mathcal{T}_{\mathcal{B}}(t)\| \le e^{-t}$ for `t : ℝ≥0`. -/
theorem norm_waterSemigroup_le (hα : 0 < α) (hα1 : α < 1) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w : ℝ} (hd_w : 0 ≤ d_w) (t : ℝ≥0) :
    ‖waterSemigroup hα hα1 hΩ hd_w t‖ ≤ Real.exp (-(t : ℝ)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun w ↦ ?_
  rw [waterSemigroup_apply, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
  let S0 := dirichletSemigroupC0 hα hα1 hΩ
  let dw : ℝ≥0 := NNReal.mk d_w hd_w
  calc ‖S0 (dw * t) w‖
      ≤ ‖S0 (dw * t)‖ * ‖w‖ := (S0 (dw * t)).le_opNorm _
    _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (S0.contracting _) (norm_nonneg w)
    _ = ‖w‖ := one_mul _

/-- Exponential decay estimate for the real-time operator of `waterSemigroup` when `0 ≤ t`. -/
theorem norm_waterSemigroup_realOperator_le (hα : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w : ℝ} (hd_w : 0 ≤ d_w) {t : ℝ} (ht : 0 ≤ t) :
    ‖(waterSemigroup hα hα1 hΩ hd_w).realOperator t‖ ≤ Real.exp (-t) := by
  let W := waterSemigroup hα hα1 hΩ hd_w
  change ‖W.toStronglyContinuousSemigroup.realOperator t‖ ≤ Real.exp (-t)
  rw [W.toStronglyContinuousSemigroup.realOperator_def]
  have h1 := norm_waterSemigroup_le hα hα1 hΩ hd_w t.toNNReal
  rw [Real.coe_toNNReal t ht] at h1
  exact h1

private theorem waterSemigroup_ofTestFunction_tendsto (hα : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w : ℝ} (hd_w : 0 < d_w) (φ : 𝓓(Ω, ℝ)) :
    let ψ₀ := ofTestFunctionC0 Ω φ
    let Δψ₀ := ofTestFunctionC0 Ω (laplacianTestFunction φ)
    Tendsto (fun t : ℝ ↦
        (1 / t) • ((waterSemigroup hα hα1 hΩ hd_w.le).realOperator t ψ₀ - ψ₀))
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (d_w • Δψ₀ - ψ₀)) := by
  rcases Ω with ⟨Ωs, hΩs⟩
  let S₀ := (dirichletSemigroupC0 hα hα1 hΩ).toStronglyContinuousSemigroup
  let S₂ := dirichletSemigroupL2 ⟨Ωs, hΩs⟩
  let ι := dirichletC0ToL2 hΩ.isBounded
  let ψ₀ := ofTestFunctionC0 ⟨Ωs, hΩs⟩ φ
  let Δψ₀ := ofTestFunctionC0 ⟨Ωs, hΩs⟩ (laplacianTestFunction φ)
  have hψ₀_eq : dirichletResolventC0 hα hα1 hΩ one_pos (ψ₀ - Δψ₀) = ψ₀ := by
    simpa only [one_smul, Opens.coe_mk] using
      dirichletResolventC0_smul_sub_laplacian hα hα1 hΩ one_pos φ
  have hι_res : ι ψ₀ = S₂.resolvent 1 one_pos (ι (ψ₀ - Δψ₀)) := by
    have h2 := dirichletC0ToL2_dirichletResolventC0 hα hα1 hΩ one_pos (ψ₀ - Δψ₀)
    dsimp only [Opens.coe_mk] at h2
    rw [hψ₀_eq] at h2
    rw [dirichletSemigroupL2_resolvent ⟨Ωs, hΩs⟩ one_pos]
    exact h2
  have hι_dom : ι ψ₀ ∈ S₂.toStronglyContinuousSemigroup.domain := by
    rw [hι_res]
    exact S₂.resolvent_mem_domain 1 one_pos (ι (ψ₀ - Δψ₀))
  have hι_gen : S₂.toStronglyContinuousSemigroup.generator
      ⟨ι ψ₀, by rw [S₂.toStronglyContinuousSemigroup.generator_domain]; exact hι_dom⟩ =
      ι Δψ₀ := by
    have hinv := S₂.resolventRightInv 1 one_pos (ι (ψ₀ - Δψ₀))
    rw [one_smul] at hinv
    have hsub : (⟨S₂.resolvent 1 one_pos (ι (ψ₀ - Δψ₀)), by
        rw [S₂.toStronglyContinuousSemigroup.generator_domain]
        exact S₂.resolvent_mem_domain 1 one_pos (ι (ψ₀ - Δψ₀))⟩ :
        S₂.toStronglyContinuousSemigroup.generator.domain) =
        ⟨ι ψ₀, by rw [S₂.toStronglyContinuousSemigroup.generator_domain]; exact hι_dom⟩ :=
      Subtype.ext hι_res.symm
    rw [hsub, ← hι_res, map_sub] at hinv
    exact sub_right_inj.mp hinv
  have hS₀_int : ∀ t : ℝ, 0 ≤ t →
      S₀.realOperator t ψ₀ - ψ₀ = ∫ s in (0 : ℝ)..t, S₀.realOperator s Δψ₀ := fun t ht ↦ by
    apply dirichletC0ToL2_injective hΩ.isOpen hΩ.isBounded
    rw [map_sub]
    have hcont : ContinuousOn (fun s ↦ S₀.realOperator s Δψ₀) (Set.Icc 0 t) :=
      (S₀.continuous_realOperator_apply Δψ₀).continuousOn
    have hint : IntervalIntegrable (fun s ↦ S₀.realOperator s Δψ₀) volume 0 t :=
      hcont.intervalIntegrable_of_Icc ht
    change ι (S₀.realOperator t ψ₀) - ι ψ₀ = ι (∫ s in (0 : ℝ)..t, S₀.realOperator s Δψ₀)
    rw [← ι.intervalIntegral_comp_comm hint]
    have hL2_eq : ∀ r : ℝ, 0 ≤ r → ∀ f : DirichletC0Space Ωs,
        ι (S₀.realOperator r f) = S₂.toStronglyContinuousSemigroup.realOperator r (ι f) := by
      intro r hr f
      rw [S₀.realOperator_def, S₂.toStronglyContinuousSemigroup.realOperator_def]
      exact dirichletC0ToL2_dirichletSemigroupC0 hα hα1 hΩ r.toNNReal f
    rw [hL2_eq t ht ψ₀]
    have hcongr : ∫ s in (0 : ℝ)..t, ι (S₀.realOperator s Δψ₀) =
        ∫ s in (0 : ℝ)..t, S₂.toStronglyContinuousSemigroup.realOperator s (ι Δψ₀) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht] at hs
      exact hL2_eq s hs.1 Δψ₀
    rw [hcongr]
    have hcont2 : Continuous (fun s ↦ S₂.toStronglyContinuousSemigroup.realOperator s (ι ψ₀)) :=
      S₂.toStronglyContinuousSemigroup.continuous_realOperator_apply (ι ψ₀)
    have hderiv : ∀ s ∈ Set.Ioo 0 t,
        HasDerivWithinAt (fun r ↦ S₂.toStronglyContinuousSemigroup.realOperator r (ι ψ₀))
          (S₂.toStronglyContinuousSemigroup.realOperator s (ι Δψ₀)) (Set.Ioi s) s := fun s hs ↦ by
      have hd := S₂.toStronglyContinuousSemigroup.realOperator_hasDerivWithinAt_map_generator
        ⟨ι ψ₀, hι_dom⟩ hs.1.le
      rw [hι_gen] at hd
      exact hd.mono Set.Ioi_subset_Ici_self
    have hint2 : IntervalIntegrable
        (fun s ↦ S₂.toStronglyContinuousSemigroup.realOperator s (ι Δψ₀)) volume 0 t :=
      (S₂.toStronglyContinuousSemigroup.continuous_realOperator_apply
        (ι Δψ₀)).intervalIntegrable 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
      hcont2.continuousOn hderiv hint2
    rw [hftc, S₂.toStronglyContinuousSemigroup.realOperator_zero_apply]
  have hslope : Tendsto (fun t : ℝ ↦ (1 / t) • (S₀.realOperator t ψ₀ - ψ₀))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 Δψ₀) := by
    refine (S₀.tendsto_average_orbit_zero Δψ₀).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hS₀_int t ht.le, one_div, intervalIntegral.integral_of_le ht.le]
  have ht_mul : Tendsto (fun t : ℝ ↦ d_w * t) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    have hc : ContinuousAt (fun x : ℝ ↦ d_w * x) 0 :=
      (continuous_const.mul continuous_id).continuousAt
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [mul_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact mul_pos hd_w ht
  have h1 : Tendsto (fun t : ℝ ↦ d_w • ((1 / (d_w * t)) • (S₀.realOperator (d_w * t) ψ₀ - ψ₀)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (d_w • Δψ₀)) :=
    (tendsto_const_nhds (x := d_w)).smul (hslope.comp ht_mul)
  have h2 : Tendsto (fun t : ℝ ↦ ((Real.exp (-t) - 1) / t) • S₀.realOperator (d_w * t) ψ₀)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((-1 : ℝ) • ψ₀)) := by
    have hexp_d : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-1) 0 := by
      simpa using (hasDerivAt_neg (0 : ℝ)).exp
    have hexp_s : Tendsto (fun t : ℝ ↦ (Real.exp (-t) - 1) / t) (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (-1)) := by
      have h0 := (hasDerivAt_iff_tendsto_slope.mp hexp_d).mono_left
        (nhdsWithin_mono _ fun y (hy : y ∈ Set.Ioi 0) ↦ (Set.mem_Ioi.mp hy).ne')
      refine h0.congr (fun y ↦ ?_)
      simp [slope_def_field]
    have horb : Tendsto (fun t : ℝ ↦ S₀.realOperator (d_w * t) ψ₀)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ψ₀) := by
      have h0 := ((S₀.continuous_realOperator_apply ψ₀).continuousAt (x := 0)).tendsto
      rw [S₀.realOperator_zero_apply] at h0
      exact h0.comp (ht_mul.mono_right nhdsWithin_le_nhds)
    exact hexp_s.smul horb
  have hsum := h1.add h2
  rw [neg_smul, one_smul, ← sub_eq_add_neg] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hwt : (waterSemigroup hα hα1 hΩ hd_w.le).realOperator t ψ₀ =
      Real.exp (-t) • S₀.realOperator (d_w * t) ψ₀ := by
    rw [StronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply, waterSemigroup_apply]
    have hnn : NNReal.mk d_w hd_w.le * t.toNNReal = (d_w * t).toNNReal := by
      ext
      rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal t ht.le,
        Real.coe_toNNReal (d_w * t) (mul_nonneg hd_w.le ht.le)]
    rw [hnn, Real.coe_toNNReal t ht.le, S₀.realOperator_def (d_w * t)]
    rfl
  rw [hwt]
  rw [smul_smul, show d_w * (1 / (d_w * t)) = 1 / t by field_simp [hd_w.ne', ht.ne'],
    show (Real.exp (-t) - 1) / t = (1 / t) * (Real.exp (-t) - 1) by ring,
    ← smul_smul, ← smul_add, sub_smul, one_smul]
  congr 1; abel

/-- Smooth compactly supported test functions on $\Omega$ lie in the generator domain of
`waterSemigroup`. -/
theorem ofTestFunctionC0_mem_waterSemigroup_domain (hα : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w : ℝ} (hd_w : 0 < d_w) (φ : 𝓓(Ω, ℝ)) :
    ofTestFunctionC0 Ω φ ∈ (waterSemigroup hα hα1 hΩ hd_w.le).domain :=
  ((waterSemigroup hα hα1 hΩ hd_w.le).toStronglyContinuousSemigroup.mem_domain_iff_tendsto
    _).2 ⟨_, waterSemigroup_ofTestFunction_tendsto hα hα1 hΩ hd_w φ⟩

/-- Action of the `waterSemigroup` generator on smooth compactly supported test functions:
$\mathcal{B}\varphi = d_w \Delta \varphi - \varphi$. -/
theorem waterSemigroup_generator_ofTestFunction (hα : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w : ℝ} (hd_w : 0 < d_w) (φ : 𝓓(Ω, ℝ)) :
    (waterSemigroup hα hα1 hΩ hd_w.le).generator
        ⟨ofTestFunctionC0 Ω φ, by
          rw [(waterSemigroup hα hα1 hΩ hd_w.le).toStronglyContinuousSemigroup.generator_domain]
          exact ofTestFunctionC0_mem_waterSemigroup_domain hα hα1 hΩ hd_w φ⟩ =
      d_w • ofTestFunctionC0 Ω (laplacianTestFunction φ) - ofTestFunctionC0 Ω φ := by
  let S := (waterSemigroup hα hα1 hΩ hd_w.le).toStronglyContinuousSemigroup
  have hmem := ofTestFunctionC0_mem_waterSemigroup_domain hα hα1 hΩ hd_w φ
  have hslope := S.generator_tendsto ⟨ofTestFunctionC0 Ω φ, hmem⟩
  exact tendsto_nhds_unique hslope (waterSemigroup_ofTestFunction_tendsto hα hα1 hΩ hd_w φ)

end WaterSemigroup

end Papers.arxiv_2601_06681
