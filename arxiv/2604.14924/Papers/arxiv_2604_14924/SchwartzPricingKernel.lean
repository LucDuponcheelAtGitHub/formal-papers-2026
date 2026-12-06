module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Liu, Alexander Schied, Zhenyu Shen,
   "Dynamic Lagrange Multipliers in a Non-concave Utility Framework", arXiv:2604.14924,
   https://arxiv.org/abs/2604.14924. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Distribution.SchwartzSpace.FlatSubmodule
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Papers.arxiv_2604_14924.PricingKernel

import Mathlib.Analysis.Asymptotics.TVS
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Half-Line Schwartz Space, Tempered Distributions, and Lognormal Schwartz Membership

Formalization of the half-line Schwartz space $\mathcal{S}_0(0,\infty)$, tempered distributions
on $(0,\infty)$ with scaling differentiation (Eq. (5.2)), and Schwartz
membership of the pricing kernel ratio density $f_{Z_{t,T}}$ and $\psi(z) = z f_{Z_{t,T}}(z)$
from `main.tex` (Section 5.1).

## Main declarations

* `Papers.arxiv_2604_14924.schwartzHalfLine`,
  `Papers.arxiv_2604_14924.mem_schwartzHalfLine_iff_source`,
  `Papers.arxiv_2604_14924.scaleHalfLine`,
  `Papers.arxiv_2604_14924.scaleHalfLineDeriv`,
  `Papers.arxiv_2604_14924.hasDerivAt_scaleHalfLine`.
* `Papers.arxiv_2604_14924.HasHalfLineTemperedGrowth`,
  `Papers.arxiv_2604_14924.halfLineDistribution`,
  `Papers.arxiv_2604_14924.hasDerivAt_integral_halfLine_mul_scale`,
  `Papers.arxiv_2604_14924.contDiffOn_integral_halfLine_mul_scale`.
* `Papers.arxiv_2604_14924.pricingRatioSchwartz`,
  `Papers.arxiv_2604_14924.weightedPricingRatioSchwartz`,
  `Papers.arxiv_2604_14924.benchmark_pricingRatioSchwartz_ne_zero`,
  `Papers.arxiv_2604_14924.hasHalfLineTemperedGrowth_inv`.

## Source correspondence

* Section 5.1 (lines 1032–1066) and Eq. (5.2)
  (lines 1125–1153): `S₀(0, ∞)`, tempered distribution pairing on `(0, ∞)` under the
  polynomial-growth condition `|z^{α₀} H(z)| → 0` as `z ↓ 0` and `|z^{-α₀} H(z)| → 0` as
  `z ↑ ∞`, scaling differentiation, and membership of `f_{Z_{t,T}}` and `ψ` in `S₀(0, ∞)`.

## Formalization notes

None (see `Papers/arxiv_2604_14924/README.md` (`## Formalization Notes`) for paper-level
formalization notes).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_14924

open Asymptotics Filter MeasureTheory Metric Polynomial ProbabilityTheory Real Set
open scoped ENNReal LineDeriv NNReal SchwartzMap Topology

/-! ### Section 5.1: Half-Line Schwartz Space `S₀(0, ∞)` and Tempered Pairing -/

section HalfLineSchwartz

/-- The half-line Schwartz space `S₀(0, ∞)` of test functions in `𝓢(ℝ, ℝ)` flat on `(-∞, 0]`. -/
def schwartzHalfLine : Submodule ℝ 𝓢(ℝ, ℝ) :=
  SchwartzMap.flatSubmodule ℝ (Set.Iic (0 : ℝ))

theorem schwartzHalfLine_def :
    schwartzHalfLine = SchwartzMap.flatSubmodule ℝ (Set.Iic (0 : ℝ)) := by rfl

theorem isClosed_schwartzHalfLine : IsClosed (schwartzHalfLine : Set 𝓢(ℝ, ℝ)) :=
  SchwartzMap.isClosed_flatSubmodule _

@[simp, grind =]
theorem mem_schwartzHalfLine_iff {φ : 𝓢(ℝ, ℝ)} :
    φ ∈ schwartzHalfLine ↔ ∀ (n : ℕ) (x : ℝ), x ≤ 0 → iteratedFDeriv ℝ n φ x = 0 :=
  Iff.rfl

theorem apply_eq_zero_of_mem_schwartzHalfLine {φ : 𝓢(ℝ, ℝ)} (hφ : φ ∈ schwartzHalfLine)
    {x : ℝ} (hx : x ≤ 0) : φ x = 0 :=
  SchwartzMap.apply_eq_zero_of_mem_flatSubmodule hφ hx

theorem mem_schwartzHalfLine_of_eq_zero_on_nonpos {φ : 𝓢(ℝ, ℝ)}
    (hφ : ∀ z ≤ 0, φ z = 0) : φ ∈ schwartzHalfLine :=
  SchwartzMap.mem_flatSubmodule_of_eq_zero_on_open isOpen_Iio
    (by rw [closure_Iio]) fun y hy ↦ hφ y hy.le

private lemma norm_iteratedFDeriv_le_seminorm_mul_pow_zero {φ : 𝓢(ℝ, ℝ)}
    (hφ : φ ∈ schwartzHalfLine) (j r : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ j φ x‖ ≤ SchwartzMap.seminorm ℝ 0 (j + r) φ * ‖x‖ ^ r := by
  induction r generalizing j x with
  | zero => simpa using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ φ j x
  | succ r ih =>
    have hmvt := (convex_closedBall (0 : ℝ) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
      (C := SchwartzMap.seminorm ℝ 0 (j + (r + 1)) φ * ‖x‖ ^ r)
      (fun z _ ↦ (φ.smooth ⊤).differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top j) z)
      (fun z hz ↦ by
        rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
        have hz0 : ‖z‖ ≤ ‖x‖ := by simpa [dist_eq_norm] using mem_closedBall.mp hz
        exact (ih (j + 1) z).trans (by rw [Nat.add_assoc, Nat.add_comm 1 r]; gcongr))
      (mem_closedBall_self (norm_nonneg x)) (mem_closedBall.mpr (by rw [dist_zero_right]))
    rw [hφ j 0 le_rfl, sub_zero, sub_zero, mul_assoc, ← pow_succ] at hmvt
    exact hmvt

theorem abs_iteratedDeriv_le_seminorm_mul_pow {φ : 𝓢(ℝ, ℝ)} (hφ : φ ∈ schwartzHalfLine)
    (β r : ℕ) (z : ℝ) :
    |iteratedDeriv β φ z| ≤ SchwartzMap.seminorm ℝ 0 (β + r) φ * |z| ^ r := by
  simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using
    norm_iteratedFDeriv_le_seminorm_mul_pow_zero hφ β r z

/-- Exact equivalence between `schwartzHalfLine` and the vanishing/decay definition at `0⁺`:
`φ(z) = 0` for `z ≤ 0` and `lim_{z ↓ 0} |z^{-α} φ^{(β)}(z)| = 0` for all `α > 0`, `β : ℕ`. -/
theorem mem_schwartzHalfLine_iff_source {φ : 𝓢(ℝ, ℝ)} :
    φ ∈ schwartzHalfLine ↔
      (∀ z ≤ 0, φ z = 0) ∧
        ∀ α β : ℕ, 0 < α →
          Tendsto (fun z : ℝ ↦ |z ^ (-(α : ℤ)) * iteratedDeriv β φ z|) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun hφ ↦ ⟨fun z hz ↦ apply_eq_zero_of_mem_schwartzHalfLine hφ hz,
    fun α β _ ↦ ?_⟩, fun ⟨h0, _⟩ ↦ mem_schwartzHalfLine_of_eq_zero_on_nonpos h0⟩
  have hlim : Tendsto (fun z : ℝ ↦ SchwartzMap.seminorm ℝ 0 (β + (α + 1)) φ * z)
      (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun z : ℝ ↦ z) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using tendsto_const_nhds.mul hid
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
  have hbd := abs_iteratedDeriv_le_seminorm_mul_pow hφ β (α + 1) z
  rw [abs_of_pos hz] at hbd
  rw [abs_mul, abs_of_pos (zpow_pos hz _)]
  calc z ^ (-(α : ℤ)) * |iteratedDeriv β φ z|
      ≤ z ^ (-(α : ℤ)) * (SchwartzMap.seminorm ℝ 0 (β + (α + 1)) φ * z ^ (α + 1)) := by gcongr
    _ = SchwartzMap.seminorm ℝ 0 (β + (α + 1)) φ * (z ^ (-(α : ℤ)) * z ^ ((α : ℤ) + 1)) := by
          rw [← zpow_natCast z (α + 1), Nat.cast_add, Nat.cast_one]; ring
    _ = SchwartzMap.seminorm ℝ 0 (β + (α + 1)) φ * z := by
          rw [← zpow_add₀ hz.ne', show -(α : ℤ) + ((α : ℤ) + 1) = 1 by omega, zpow_one]

theorem deriv_mem_schwartzHalfLine {φ : 𝓢(ℝ, ℝ)} (hφ : φ ∈ schwartzHalfLine) :
    SchwartzMap.derivCLM ℝ ℝ φ ∈ schwartzHalfLine := by
  have heq : SchwartzMap.derivCLM ℝ ℝ φ = ∂_{(1 : ℝ)} φ := by
    ext x; simp [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [heq]; exact SchwartzMap.lineDerivOp_mem_flatSubmodule hφ 1

theorem smulLeftCLM_mem_schwartzHalfLine (g : ℝ → ℝ) {φ : 𝓢(ℝ, ℝ)}
    (hφ : φ ∈ schwartzHalfLine) :
    SchwartzMap.smulLeftCLM ℝ g φ ∈ schwartzHalfLine :=
  SchwartzMap.smulLeftCLM_mem_flatSubmodule g hφ

theorem mulId_mem_schwartzHalfLine {φ : 𝓢(ℝ, ℝ)} (hφ : φ ∈ schwartzHalfLine) :
    SchwartzMap.smulLeftCLM ℝ id φ ∈ schwartzHalfLine :=
  smulLeftCLM_mem_schwartzHalfLine id hφ

/-- Positive dilation operator `φ ↦ (z ↦ φ(z / y))` on `𝓢(ℝ, ℝ)`. -/
def scaleSchwartz (y : ℝ) (hy : 0 < y) : 𝓢(ℝ, ℝ) →L[ℝ] 𝓢(ℝ, ℝ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    { toFun := fun z ↦ z / y
      invFun := fun z ↦ y * z
      left_inv := fun z ↦ mul_div_cancel₀ z hy.ne'
      right_inv := fun z ↦ mul_div_cancel_left₀ z hy.ne'
      map_add' := fun z₁ z₂ ↦ add_div z₁ z₂ y
      map_smul' := fun c z ↦ by simp [mul_div_assoc]
      continuous_toFun := continuous_id.div_const y
      continuous_invFun := continuous_const.mul continuous_id }

@[simp]
theorem scaleSchwartz_apply (y : ℝ) (hy : 0 < y) (φ : 𝓢(ℝ, ℝ)) (z : ℝ) :
    scaleSchwartz y hy φ z = φ (z / y) := by
  simp [scaleSchwartz]

theorem scaleSchwartz_mem_schwartzHalfLine (y : ℝ) (hy : 0 < y) {φ : 𝓢(ℝ, ℝ)}
    (hφ : φ ∈ schwartzHalfLine) : scaleSchwartz y hy φ ∈ schwartzHalfLine :=
  mem_schwartzHalfLine_of_eq_zero_on_nonpos fun x hx ↦ by
    change φ (x / y) = 0
    exact apply_eq_zero_of_mem_schwartzHalfLine hφ (div_nonpos_of_nonpos_of_nonneg hx hy.le)

/-- Positive dilation operator `φ ↦ (z ↦ φ(z / y))` restricted to `schwartzHalfLine`. -/
def scaleHalfLine (y : ℝ) (hy : 0 < y) : schwartzHalfLine →L[ℝ] schwartzHalfLine :=
  ContinuousLinearMap.codRestrict
    ((scaleSchwartz y hy).comp schwartzHalfLine.subtypeL)
    schwartzHalfLine (fun φ ↦ scaleSchwartz_mem_schwartzHalfLine y hy φ.2)

@[simp]
theorem scaleHalfLine_apply_coe (y : ℝ) (hy : 0 < y) (φ : schwartzHalfLine) (z : ℝ) :
    ((scaleHalfLine y hy φ : schwartzHalfLine) : 𝓢(ℝ, ℝ)) z = (φ : 𝓢(ℝ, ℝ)) (z / y) := by rfl

/-- The `y`-derivative test function `z ↦ -(z / y²) φ'(z / y)` in `𝓢(ℝ, ℝ)`. -/
def scaleSchwartzDeriv (y : ℝ) (hy : 0 < y) (φ : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℝ) :=
  -(y ^ 2)⁻¹ • SchwartzMap.smulLeftCLM ℝ id (scaleSchwartz y hy (SchwartzMap.derivCLM ℝ ℝ φ))

@[simp]
theorem scaleSchwartzDeriv_apply (y : ℝ) (hy : 0 < y) (φ : 𝓢(ℝ, ℝ)) (z : ℝ) :
    scaleSchwartzDeriv y hy φ z = -(z / y ^ 2) * deriv φ (z / y) := by
  have hid : (id : ℝ → ℝ).HasTemperateGrowth := (ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth
  simp only [scaleSchwartzDeriv, smul_apply, smul_eq_mul,
    SchwartzMap.smulLeftCLM_apply_apply hid, id_eq, scaleSchwartz_apply,
    SchwartzMap.derivCLM_apply]
  ring

theorem scaleSchwartzDeriv_mem_schwartzHalfLine (y : ℝ) (hy : 0 < y) {φ : 𝓢(ℝ, ℝ)}
    (hφ : φ ∈ schwartzHalfLine) : scaleSchwartzDeriv y hy φ ∈ schwartzHalfLine :=
  Submodule.smul_mem _ _ (mulId_mem_schwartzHalfLine
    (scaleSchwartz_mem_schwartzHalfLine y hy (deriv_mem_schwartzHalfLine hφ)))

/-- The `y`-derivative test function inside `schwartzHalfLine`. -/
def scaleHalfLineDeriv (y : ℝ) (hy : 0 < y) (φ : schwartzHalfLine) : schwartzHalfLine :=
  ⟨scaleSchwartzDeriv y hy φ, scaleSchwartzDeriv_mem_schwartzHalfLine y hy φ.2⟩

@[simp]
theorem scaleHalfLineDeriv_apply_coe (y : ℝ) (hy : 0 < y) (φ : schwartzHalfLine) (z : ℝ) :
    ((scaleHalfLineDeriv y hy φ : schwartzHalfLine) : 𝓢(ℝ, ℝ)) z =
      -(z / y ^ 2) * deriv (φ : 𝓢(ℝ, ℝ)) (z / y) :=
  scaleSchwartzDeriv_apply y hy φ z

private lemma iteratedDeriv_scaleSchwartz (y : ℝ) (hy : 0 < y) (φ : 𝓢(ℝ, ℝ))
    (n : ℕ) (z : ℝ) :
    iteratedDeriv n (scaleSchwartz y hy φ : ℝ → ℝ) z =
      y ^ (-(n : ℤ)) * iteratedDeriv n φ (z / y) := by
  have hcomp : (scaleSchwartz y hy φ : ℝ → ℝ) = fun x ↦ φ (y⁻¹ * x) := by
    ext x; simp [div_eq_inv_mul]
  rw [hcomp, congrFun (iteratedDeriv_comp_const_mul ((φ.smooth ⊤).of_le (mod_cast le_top)) y⁻¹) z]
  simp [div_eq_inv_mul, zpow_neg, zpow_natCast]

private lemma iteratedDeriv_scaleSchwartzDeriv (y : ℝ) (hy : 0 < y) (φ : 𝓢(ℝ, ℝ))
    (n : ℕ) (z : ℝ) :
    iteratedDeriv n (scaleSchwartzDeriv y hy φ : ℝ → ℝ) z =
      -(n : ℝ) * y ^ (-((n + 1 : ℕ) : ℤ)) * iteratedDeriv n φ (z / y) -
        z * y ^ (-((n + 2 : ℕ) : ℤ)) * iteratedDeriv (n + 1) φ (z / y) := by
  let g : ℝ → ℝ := fun x ↦ -(y ^ 2)⁻¹ * deriv φ (x / y)
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := by
    have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv (φ : ℝ → ℝ)) :=
      (contDiff_infty_iff_deriv.mp (φ.smooth ⊤)).2
    have hcomp : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ deriv (φ : ℝ → ℝ) (x / y)) :=
      hd.comp (contDiff_id.div_const y)
    exact contDiff_const.mul hcomp
  have hg_deriv : ∀ m : ℕ, ∀ x : ℝ,
      iteratedDeriv m g x = -(y ^ 2)⁻¹ * y ^ (-(m : ℤ)) * iteratedDeriv (m + 1) φ (x / y) := by
    intro m x
    have hgm : g = fun w ↦ -(y ^ 2)⁻¹ * (scaleSchwartz y hy (SchwartzMap.derivCLM ℝ ℝ φ)) w := by
      ext w; simp [g]
    have hcdm : ContDiffAt ℝ m (scaleSchwartz y hy (SchwartzMap.derivCLM ℝ ℝ φ) : ℝ → ℝ) x :=
      ((scaleSchwartz y hy _).smooth ⊤).contDiffAt.of_le (mod_cast le_top)
    rw [hgm, iteratedDeriv_const_mul (-(y ^ 2)⁻¹) hcdm, iteratedDeriv_scaleSchwartz y hy]
    have hdrv : iteratedDeriv m (SchwartzMap.derivCLM ℝ ℝ φ : ℝ → ℝ) (x / y) =
        iteratedDeriv (m + 1) φ (x / y) := by
      change iteratedDeriv m (deriv (φ : ℝ → ℝ)) (x / y) = _
      rw [← iteratedDeriv_succ']
    rw [hdrv]; ring
  have hprod : (scaleSchwartzDeriv y hy φ : ℝ → ℝ) = fun x ↦ id x * g x := by
    ext x; simp only [scaleSchwartzDeriv_apply, g, id_eq]; ring
  rw [hprod, iteratedDeriv_fun_mul (x := z) (n := n) (contDiff_id.contDiffAt)
    ((hg_smooth.of_le (mod_cast le_top)).contDiffAt)]
  cases n with
  | zero => simp [hg_deriv 0 z]; ring
  | succ n =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hhigher : ∑ k ∈ Finset.range n,
        (((n + 1).choose (k + 2) : ℕ) : ℝ) * iteratedDeriv (k + 2) (id : ℝ → ℝ) z *
          iteratedDeriv (n + 1 - (k + 2)) g z = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [iteratedDeriv_succ', iteratedDeriv_succ']; simp
    have hid1 : iteratedDeriv (0 + 1) (id : ℝ → ℝ) z = 1 := by simp
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, tsub_zero, iteratedDeriv_zero, id_eq,
      hid1, mul_one]
    rw [hhigher, zero_add, hg_deriv (n + 1) z]
    have hdn : iteratedDeriv (n + 1 - (0 + 1)) g z =
        -(y ^ 2)⁻¹ * y ^ (-(n : ℤ)) * iteratedDeriv (n + 1) φ (z / y) := by
      rw [show n + 1 - (0 + 1) = n by omega, hg_deriv n z]
    rw [hdn]
    have hch : (((n + 1).choose (0 + 1) : ℕ) : ℝ) = (n : ℝ) + 1 := by simp
    rw [hch]
    simp only [zpow_neg, zpow_natCast, Nat.cast_add, Nat.cast_one]
    have e2 : (y ^ (n + 2))⁻¹ = (y ^ n)⁻¹ * (y ^ 2)⁻¹ := by rw [pow_add, mul_inv]
    have e3 : (y ^ (n + 3))⁻¹ = (y ^ (n + 1))⁻¹ * (y ^ 2)⁻¹ := by
      rw [show n + 3 = (n + 1) + 2 by omega, pow_add, mul_inv]
    change ((n : ℝ) + 1) * (-(y ^ 2)⁻¹ * (y ^ n)⁻¹ * iteratedDeriv (n + 1) φ (z / y)) +
        z * (-(y ^ 2)⁻¹ * (y ^ (n + 1))⁻¹ * iteratedDeriv (n + 1 + 1) φ (z / y)) =
      -((n : ℝ) + 1) * (y ^ (n + 1 + 1))⁻¹ * iteratedDeriv (n + 1) φ (z / y) -
        z * (y ^ (n + 1 + 2))⁻¹ * iteratedDeriv (n + 1 + 1) φ (z / y)
    rw [show n + 1 + 1 = n + 2 by omega, show n + 2 + 1 = n + 3 by omega, e2, e3]; ring

private lemma hasDerivAt_iteratedDeriv_comp_div (φ : 𝓢(ℝ, ℝ)) (m : ℕ) (z : ℝ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun w : ℝ ↦ iteratedDeriv m φ (z / w))
      (-(z / t ^ 2) * iteratedDeriv (m + 1) φ (z / t)) t := by
  have h1 : HasDerivAt (fun w : ℝ ↦ z / w) (-(z / t ^ 2)) t := by
    simpa [div_eq_mul_inv, neg_div] using ((hasDerivAt_inv ht.ne').const_mul z)
  have hdiff : DifferentiableAt ℝ (iteratedDeriv m (φ : ℝ → ℝ)) (z / t) :=
    (((φ.smooth ⊤).of_le (mod_cast le_top) : ContDiff ℝ (m + 1) _).differentiable_iteratedDeriv'
      m) (z / t)
  have hhd : HasDerivAt (iteratedDeriv m (φ : ℝ → ℝ))
      (iteratedDeriv (m + 1) φ (z / t)) (z / t) := by
    rw [iteratedDeriv_succ]; exact hdiff.hasDerivAt
  exact (hhd.comp t h1).congr_deriv (mul_comm _ _)

private lemma seminorm_scale_second_deriv_bound (φ : 𝓢(ℝ, ℝ)) (k n : ℕ) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℝ, ∀ t ∈ Icc (y₀ / 2) (3 * y₀ / 2),
      |z| ^ k * |((n : ℝ) * (n + 1 : ℝ) * t ^ (-((n + 2 : ℕ) : ℤ)) * iteratedDeriv n φ (z / t) +
        (2 * (n : ℝ) + 2) * z * t ^ (-((n + 3 : ℕ) : ℤ)) * iteratedDeriv (n + 1) φ (z / t) +
        z ^ 2 * t ^ (-((n + 4 : ℕ) : ℤ)) * iteratedDeriv (n + 2) φ (z / t))| ≤ M := by
  set a : ℝ := y₀ / 2
  set b : ℝ := 3 * y₀ / 2
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  refine ⟨(n : ℝ) * (n + 1 : ℝ) * a ^ (-((n + 2 : ℕ) : ℤ)) * b ^ k * SchwartzMap.seminorm ℝ k n φ +
    (2 * (n : ℝ) + 2) * a ^ (-((n + 3 : ℕ) : ℤ)) * b ^ (k + 1) *
      SchwartzMap.seminorm ℝ (k + 1) (n + 1) φ +
    a ^ (-((n + 4 : ℕ) : ℤ)) * b ^ (k + 2) * SchwartzMap.seminorm ℝ (k + 2) (n + 2) φ,
    by positivity, fun z t ⟨hat, htb⟩ ↦ ?_⟩
  have ht : 0 < t := ha.trans_le hat
  have hpow : ∀ (j m : ℕ), |z| ^ j * |iteratedDeriv m φ (z / t)| ≤
      b ^ j * SchwartzMap.seminorm ℝ j m φ := fun j m ↦ by
    have h1 : |z| = t * |z / t| := by rw [abs_div, abs_of_pos ht, mul_div_cancel₀ _ ht.ne']
    rw [h1, mul_pow]
    have h3 : |z / t| ^ j * |iteratedDeriv m φ (z / t)| ≤ SchwartzMap.seminorm ℝ j m φ := by
      have hs := φ.le_seminorm ℝ j m (z / t)
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, Real.norm_eq_abs] at hs
      exact hs
    calc (t ^ j * |z / t| ^ j) * |iteratedDeriv m φ (z / t)|
        = t ^ j * (|z / t| ^ j * |iteratedDeriv m φ (z / t)|) := by ring
      _ ≤ b ^ j * SchwartzMap.seminorm ℝ j m φ :=
          mul_le_mul (pow_le_pow_left₀ ht.le htb j) h3 (by positivity) (by positivity)
  have hinv : ∀ m : ℕ, t ^ (-(m : ℤ)) ≤ a ^ (-(m : ℤ)) := fun m ↦ by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos ha m) (pow_le_pow_left₀ ha.le hat m)
  have htri : |((n : ℝ) * (n + 1 : ℝ) * t ^ (-((n + 2 : ℕ) : ℤ)) * iteratedDeriv n φ (z / t) +
      (2 * (n : ℝ) + 2) * z * t ^ (-((n + 3 : ℕ) : ℤ)) * iteratedDeriv (n + 1) φ (z / t) +
      z ^ 2 * t ^ (-((n + 4 : ℕ) : ℤ)) * iteratedDeriv (n + 2) φ (z / t))| ≤
      |(n : ℝ) * (n + 1 : ℝ) * t ^ (-((n + 2 : ℕ) : ℤ)) * iteratedDeriv n φ (z / t)| +
      |(2 * (n : ℝ) + 2) * z * t ^ (-((n + 3 : ℕ) : ℤ)) * iteratedDeriv (n + 1) φ (z / t)| +
      |z ^ 2 * t ^ (-((n + 4 : ℕ) : ℤ)) * iteratedDeriv (n + 2) φ (z / t)| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  refine (mul_le_mul_of_nonneg_left htri (by positivity)).trans ?_
  rw [mul_add, mul_add]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · have hab : |(n : ℝ) * (n + 1 : ℝ) * t ^ (-((n + 2 : ℕ) : ℤ)) * iteratedDeriv n φ (z / t)| =
        (n : ℝ) * (n + 1 : ℝ) * t ^ (-((n + 2 : ℕ) : ℤ)) * |iteratedDeriv n φ (z / t)| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
    rw [hab]
    have hb1 : (n : ℝ) * (n + 1 : ℝ) * t ^ (-((n + 2 : ℕ) : ℤ)) *
        (|z| ^ k * |iteratedDeriv n φ (z / t)|) ≤
        (n : ℝ) * (n + 1 : ℝ) * a ^ (-((n + 2 : ℕ) : ℤ)) *
          (b ^ k * SchwartzMap.seminorm ℝ k n φ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hinv (n + 2)) (by positivity)) (hpow k n)
        (by positivity) (by positivity)
    linarith [show |z| ^ k * ((n : ℝ) * (n + 1 : ℝ) * t ^ (-((n + 2 : ℕ) : ℤ)) *
        |iteratedDeriv n φ (z / t)|) = (n : ℝ) * (n + 1 : ℝ) * t ^ (-((n + 2 : ℕ) : ℤ)) *
        (|z| ^ k * |iteratedDeriv n φ (z / t)|) by ring,
      show (n : ℝ) * (n + 1 : ℝ) * a ^ (-((n + 2 : ℕ) : ℤ)) *
        (b ^ k * SchwartzMap.seminorm ℝ k n φ) =
        (n : ℝ) * (n + 1 : ℝ) * a ^ (-((n + 2 : ℕ) : ℤ)) * b ^ k *
          SchwartzMap.seminorm ℝ k n φ by ring]
  · have hab : |(2 * (n : ℝ) + 2) * z * t ^ (-((n + 3 : ℕ) : ℤ)) *
        iteratedDeriv (n + 1) φ (z / t)| = (2 * (n : ℝ) + 2) * |z| *
        t ^ (-((n + 3 : ℕ) : ℤ)) * |iteratedDeriv (n + 1) φ (z / t)| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (n : ℝ) + 2),
        abs_of_pos (zpow_pos ht _)]
    rw [hab]
    have hb2 : (2 * (n : ℝ) + 2) * t ^ (-((n + 3 : ℕ) : ℤ)) *
        (|z| ^ (k + 1) * |iteratedDeriv (n + 1) φ (z / t)|) ≤
        (2 * (n : ℝ) + 2) * a ^ (-((n + 3 : ℕ) : ℤ)) *
          (b ^ (k + 1) * SchwartzMap.seminorm ℝ (k + 1) (n + 1) φ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hinv (n + 3)) (by positivity))
        (hpow (k + 1) (n + 1)) (by positivity) (by positivity)
    linarith [show |z| ^ k * ((2 * (n : ℝ) + 2) * |z| * t ^ (-((n + 3 : ℕ) : ℤ)) *
        |iteratedDeriv (n + 1) φ (z / t)|) = (2 * (n : ℝ) + 2) * t ^ (-((n + 3 : ℕ) : ℤ)) *
        (|z| ^ (k + 1) * |iteratedDeriv (n + 1) φ (z / t)|) by rw [pow_succ]; ring,
      show (2 * (n : ℝ) + 2) * a ^ (-((n + 3 : ℕ) : ℤ)) *
        (b ^ (k + 1) * SchwartzMap.seminorm ℝ (k + 1) (n + 1) φ) =
        (2 * (n : ℝ) + 2) * a ^ (-((n + 3 : ℕ) : ℤ)) * b ^ (k + 1) *
          SchwartzMap.seminorm ℝ (k + 1) (n + 1) φ by ring]
  · have hab : |z ^ 2 * t ^ (-((n + 4 : ℕ) : ℤ)) * iteratedDeriv (n + 2) φ (z / t)| =
        z ^ 2 * t ^ (-((n + 4 : ℕ) : ℤ)) * |iteratedDeriv (n + 2) φ (z / t)| := by
      rw [abs_mul, abs_mul, abs_sq, abs_of_pos (zpow_pos ht _)]
    rw [hab]
    have hb3 : t ^ (-((n + 4 : ℕ) : ℤ)) * (|z| ^ (k + 2) * |iteratedDeriv (n + 2) φ (z / t)|) ≤
        a ^ (-((n + 4 : ℕ) : ℤ)) * (b ^ (k + 2) * SchwartzMap.seminorm ℝ (k + 2) (n + 2) φ) :=
      mul_le_mul (hinv (n + 4)) (hpow (k + 2) (n + 2)) (by positivity) (by positivity)
    linarith [show |z| ^ k * (z ^ 2 * t ^ (-((n + 4 : ℕ) : ℤ)) *
        |iteratedDeriv (n + 2) φ (z / t)|) = t ^ (-((n + 4 : ℕ) : ℤ)) *
        (|z| ^ (k + 2) * |iteratedDeriv (n + 2) φ (z / t)|) by rw [← sq_abs z, pow_add]; ring,
      show a ^ (-((n + 4 : ℕ) : ℤ)) * (b ^ (k + 2) * SchwartzMap.seminorm ℝ (k + 2) (n + 2) φ) =
        a ^ (-((n + 4 : ℕ) : ℤ)) * b ^ (k + 2) * SchwartzMap.seminorm ℝ (k + 2) (n + 2) φ by ring]

private lemma tendsto_slope_scaleSchwartz (φ : 𝓢(ℝ, ℝ)) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    Tendsto (fun y : ℝ ↦
      if hy : 0 < y then (y - y₀)⁻¹ • (scaleSchwartz y hy φ - scaleSchwartz y₀ hy₀ φ) else 0)
      (𝓝[≠] y₀) (𝓝 (scaleSchwartzDeriv y₀ hy₀ φ)) := by
  rw [(schwartz_withSeminorms ℝ ℝ ℝ).tendsto_nhds]
  rintro ⟨k, n⟩ ε hε
  obtain ⟨M, hM0, hM⟩ := seminorm_scale_second_deriv_bound φ k n hy₀
  have hIoo : Ioo (y₀ / 2) (3 * y₀ / 2) ∈ 𝓝 y₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hball : Metric.ball y₀ (ε / (M + 1)) ∈ 𝓝 y₀ :=
    Metric.ball_mem_nhds y₀ (div_pos hε (by linarith))
  filter_upwards [nhdsWithin_le_nhds (Filter.inter_mem hIoo hball), self_mem_nhdsWithin] with
    y ⟨⟨hy_lo, hy_hi⟩, hy_ball⟩ hy_ne
  have hy : 0 < y := by linarith
  simp only [hy, ↓reduceDIte]
  change SchwartzMap.seminorm ℝ k n
      ((y - y₀)⁻¹ • (scaleSchwartz y hy φ - scaleSchwartz y₀ hy₀ φ) -
        scaleSchwartzDeriv y₀ hy₀ φ) < ε
  refine (SchwartzMap.seminorm_le_bound ℝ k n _ (mul_nonneg hM0 (abs_nonneg _)) fun z ↦ ?_).trans_lt
    (by
      have hdist : |y - y₀| < ε / (M + 1) := by simpa [Real.dist_eq] using mem_ball.mp hy_ball
      calc M * |y - y₀| ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hdist.le hM0
        _ < (M + 1) * (ε / (M + 1)) := by
            have := div_pos hε (by linarith : 0 < M + 1); nlinarith
        _ = ε := mul_div_cancel₀ _ (by linarith))
  have hslope_eq : iteratedDeriv n
      (⇑((y - y₀)⁻¹ • (scaleSchwartz y hy φ - scaleSchwartz y₀ hy₀ φ) -
        scaleSchwartzDeriv y₀ hy₀ φ)) z =
      (y - y₀)⁻¹ * (y ^ (-(n : ℤ)) * iteratedDeriv n φ (z / y) -
        y₀ ^ (-(n : ℤ)) * iteratedDeriv n φ (z / y₀)) -
      (-(n : ℝ) * y₀ ^ (-((n + 1 : ℕ) : ℤ)) * iteratedDeriv n φ (z / y₀) -
        z * y₀ ^ (-((n + 2 : ℕ) : ℤ)) * iteratedDeriv (n + 1) φ (z / y₀)) := by
    have hs1 : ContDiff ℝ n ((scaleSchwartz y hy φ - scaleSchwartz y₀ hy₀ φ : 𝓢(ℝ, ℝ)) :
        ℝ → ℝ) := ((scaleSchwartz y hy φ - scaleSchwartz y₀ hy₀ φ).smooth ⊤).of_le
          (mod_cast le_top)
    have hs2 : ContDiff ℝ n (scaleSchwartzDeriv y₀ hy₀ φ : ℝ → ℝ) :=
      ((scaleSchwartzDeriv y₀ hy₀ φ).smooth ⊤).of_le (mod_cast le_top)
    have h1 : iteratedDeriv n (fun x ↦
        (y - y₀)⁻¹ * ((scaleSchwartz y hy φ - scaleSchwartz y₀ hy₀ φ) x) -
          scaleSchwartzDeriv y₀ hy₀ φ x) z =
        iteratedDeriv n (fun x ↦
          (y - y₀)⁻¹ * ((scaleSchwartz y hy φ - scaleSchwartz y₀ hy₀ φ) x)) z -
          iteratedDeriv n (scaleSchwartzDeriv y₀ hy₀ φ : ℝ → ℝ) z :=
      iteratedDeriv_sub ((hs1.const_smul (y - y₀)⁻¹).contDiffAt) hs2.contDiffAt
    have h2 : iteratedDeriv n (fun x ↦
        (y - y₀)⁻¹ * ((scaleSchwartz y hy φ - scaleSchwartz y₀ hy₀ φ) x)) z =
        (y - y₀)⁻¹ * iteratedDeriv n
          ((scaleSchwartz y hy φ - scaleSchwartz y₀ hy₀ φ : 𝓢(ℝ, ℝ)) : ℝ → ℝ) z :=
      iteratedDeriv_const_mul _ hs1.contDiffAt
    have h3 : iteratedDeriv n ((scaleSchwartz y hy φ - scaleSchwartz y₀ hy₀ φ : 𝓢(ℝ, ℝ)) :
        ℝ → ℝ) z =
        iteratedDeriv n (scaleSchwartz y hy φ : ℝ → ℝ) z -
          iteratedDeriv n (scaleSchwartz y₀ hy₀ φ : ℝ → ℝ) z :=
      iteratedDeriv_sub
        (((scaleSchwartz y hy φ).smooth ⊤).of_le (mod_cast le_top)).contDiffAt
        (((scaleSchwartz y₀ hy₀ φ).smooth ⊤).of_le (mod_cast le_top)).contDiffAt
    change iteratedDeriv n (fun x ↦
      (y - y₀)⁻¹ * ((scaleSchwartz y hy φ - scaleSchwartz y₀ hy₀ φ) x) -
        scaleSchwartzDeriv y₀ hy₀ φ x) z = _
    rw [h1, h2, h3, iteratedDeriv_scaleSchwartz y hy, iteratedDeriv_scaleSchwartz y₀ hy₀,
      iteratedDeriv_scaleSchwartzDeriv y₀ hy₀]
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, Real.norm_eq_abs, hslope_eq]
  let G : ℝ → ℝ := fun w ↦ w ^ (-(n : ℤ)) * iteratedDeriv n φ (z / w)
  let H : ℝ → ℝ := fun w ↦ -(n : ℝ) * w ^ (-((n + 1 : ℕ) : ℤ)) * iteratedDeriv n φ (z / w) -
    z * w ^ (-((n + 2 : ℕ) : ℤ)) * iteratedDeriv (n + 1) φ (z / w)
  let K : ℝ → ℝ := fun w ↦
    (n : ℝ) * (n + 1 : ℝ) * w ^ (-((n + 2 : ℕ) : ℤ)) * iteratedDeriv n φ (z / w) +
      (2 * (n : ℝ) + 2) * z * w ^ (-((n + 3 : ℕ) : ℤ)) * iteratedDeriv (n + 1) φ (z / w) +
      z ^ 2 * w ^ (-((n + 4 : ℕ) : ℤ)) * iteratedDeriv (n + 2) φ (z / w)
  have hGH : ∀ w ∈ Icc (y₀ / 2) (3 * y₀ / 2), HasDerivAt G (H w) w := fun w hw ↦ by
    have hwpos : 0 < w := lt_of_lt_of_le (by positivity) hw.1
    convert (hasDerivAt_zpow (-(n : ℤ)) w (Or.inl hwpos.ne')).mul
      (hasDerivAt_iteratedDeriv_comp_div φ n z hwpos) using 1
    have h1 : -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) := by omega
    have h2 : w ^ (-(n : ℤ)) * -(z / w ^ 2) = -(z * w ^ (-((n + 2 : ℕ) : ℤ))) := by
      have hp : w ^ (-(n : ℤ)) * (w ^ 2)⁻¹ = w ^ (-((n + 2 : ℕ) : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← mul_inv, pow_add]
      calc w ^ (-(n : ℤ)) * -(z / w ^ 2)
          = -(z * (w ^ (-(n : ℤ)) * (w ^ 2)⁻¹)) := by ring
        _ = -(z * w ^ (-((n + 2 : ℕ) : ℤ))) := by rw [hp]
    have hH_eq : H w = (-(n : ℤ) : ℝ) * w ^ (-(n : ℤ) - 1) * iteratedDeriv n φ (z / w) +
        w ^ (-(n : ℤ)) * (-(z / w ^ 2) * iteratedDeriv (n + 1) φ (z / w)) := by
      rw [h1, show w ^ (-(n : ℤ)) * (-(z / w ^ 2) * iteratedDeriv (n + 1) φ (z / w)) =
          (w ^ (-(n : ℤ)) * -(z / w ^ 2)) * iteratedDeriv (n + 1) φ (z / w) by ring, h2]
      simp only [H]; push_cast; ring
    simpa [Int.cast_neg, Int.cast_natCast] using hH_eq
  have hHK : ∀ w ∈ Icc (y₀ / 2) (3 * y₀ / 2), HasDerivAt H (K w) w := fun w hw ↦ by
    have hwpos : 0 < w := lt_of_lt_of_le (by positivity) hw.1
    have hd1 := (hasDerivAt_zpow (-((n + 1 : ℕ) : ℤ)) w (Or.inl hwpos.ne')).const_mul (-(n : ℝ))
    have hd2 := (hasDerivAt_zpow (-((n + 2 : ℕ) : ℤ)) w (Or.inl hwpos.ne')).const_mul z
    have hfull := (hd1.mul (hasDerivAt_iteratedDeriv_comp_div φ n z hwpos)).sub
      (hd2.mul (hasDerivAt_iteratedDeriv_comp_div φ (n + 1) z hwpos))
    refine hfull.congr_deriv ?_
    have hz1 : -((n + 1 : ℕ) : ℤ) - 1 = -((n + 2 : ℕ) : ℤ) := by omega
    have hz3 : -((n + 2 : ℕ) : ℤ) - 1 = -((n + 3 : ℕ) : ℤ) := by omega
    have e1 : w ^ (-((n + 1 : ℕ) : ℤ) - 1) = w ^ (-((n + 2 : ℕ) : ℤ)) := by rw [hz1]
    have e2 : w ^ (-((n + 1 : ℕ) : ℤ)) * -(z / w ^ 2) = -(z * w ^ (-((n + 3 : ℕ) : ℤ))) := by
      have hp : w ^ (-((n + 1 : ℕ) : ℤ)) * (w ^ 2)⁻¹ = w ^ (-((n + 3 : ℕ) : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← mul_inv, pow_add]
        congr 1; ring_nf
      calc w ^ (-((n + 1 : ℕ) : ℤ)) * -(z / w ^ 2)
          = -(z * (w ^ (-((n + 1 : ℕ) : ℤ)) * (w ^ 2)⁻¹)) := by ring
        _ = -(z * w ^ (-((n + 3 : ℕ) : ℤ))) := by rw [hp]
    have e3 : w ^ (-((n + 2 : ℕ) : ℤ) - 1) = w ^ (-((n + 3 : ℕ) : ℤ)) := by rw [hz3]
    have e4 : w ^ (-((n + 2 : ℕ) : ℤ)) * -(z / w ^ 2) = -(z * w ^ (-((n + 4 : ℕ) : ℤ))) := by
      have hp : w ^ (-((n + 2 : ℕ) : ℤ)) * (w ^ 2)⁻¹ = w ^ (-((n + 4 : ℕ) : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← mul_inv, pow_add]
        congr 1; ring_nf
      calc w ^ (-((n + 2 : ℕ) : ℤ)) * -(z / w ^ 2)
          = -(z * (w ^ (-((n + 2 : ℕ) : ℤ)) * (w ^ 2)⁻¹)) := by ring
        _ = -(z * w ^ (-((n + 4 : ℕ) : ℤ))) := by rw [hp]
    have hK_eq : K w = -(n : ℝ) * ((-((n + 1 : ℕ) : ℤ) : ℝ) * w ^ (-((n + 1 : ℕ) : ℤ) - 1)) *
        iteratedDeriv n φ (z / w) +
        -(n : ℝ) * w ^ (-((n + 1 : ℕ) : ℤ)) * (-(z / w ^ 2) * iteratedDeriv (n + 1) φ (z / w)) -
        (z * ((-((n + 2 : ℕ) : ℤ) : ℝ) * w ^ (-((n + 2 : ℕ) : ℤ) - 1)) *
          iteratedDeriv (n + 1) φ (z / w) +
          z * w ^ (-((n + 2 : ℕ) : ℤ)) * (-(z / w ^ 2) * iteratedDeriv (n + 2) φ (z / w))) := by
      have h5 : z * w ^ (-((n + 2 : ℕ) : ℤ)) *
          (-(z / w ^ 2) * iteratedDeriv (n + 1 + 1) φ (z / w)) =
          -(z ^ 2 * w ^ (-((n + 4 : ℕ) : ℤ)) * iteratedDeriv (n + 2) φ (z / w)) := by
        rw [show z * w ^ (-((n + 2 : ℕ) : ℤ)) *
            (-(z / w ^ 2) * iteratedDeriv (n + 1 + 1) φ (z / w)) =
            z * (w ^ (-((n + 2 : ℕ) : ℤ)) * -(z / w ^ 2)) *
              iteratedDeriv (n + 2) φ (z / w) by ring, e4]
        ring
      rw [e1, e3, show -(n : ℝ) * w ^ (-((n + 1 : ℕ) : ℤ)) * (-(z / w ^ 2) *
          iteratedDeriv (n + 1) φ (z / w)) = -(n : ℝ) * (w ^ (-((n + 1 : ℕ) : ℤ)) *
            -(z / w ^ 2)) * iteratedDeriv (n + 1) φ (z / w) by ring, e2, h5]
      simp only [K, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; push_cast; ring
    simpa only [Int.cast_neg, Int.cast_natCast, show n + 1 + 1 = n + 2 by omega] using hK_eq.symm
  have hIcc_sub : Icc (min y₀ y) (max y₀ y) ⊆ Icc (y₀ / 2) (3 * y₀ / 2) := fun w ⟨hw1, hw2⟩ ↦
    ⟨le_trans (le_min (by linarith) hy_lo.le) hw1, le_trans hw2 (max_le (by linarith) hy_hi.le)⟩
  have hH_lip : ∀ w ∈ Icc (min y₀ y) (max y₀ y), |z| ^ k * |H w - H y₀| ≤ M * |y - y₀| := by
    intro w hw
    have hmvt := (convex_Icc (min y₀ y) (max y₀ y)).norm_image_sub_le_of_norm_deriv_le
      (f := fun u ↦ |z| ^ k * H u)
      (fun u hu ↦ ((hHK u (hIcc_sub hu)).const_mul (|z| ^ k)).differentiableAt)
      (fun u hu ↦ by
        rw [((hHK u (hIcc_sub hu)).const_mul (|z| ^ k)).deriv, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity)]
        exact hM z u (hIcc_sub hu))
      ⟨min_le_left _ _, le_max_left _ _⟩ hw
    have hwy : ‖w - y₀‖ ≤ |y - y₀| := by
      rw [Real.norm_eq_abs, abs_le]
      rcases le_total y₀ y with hle | hle
      · have h1 : y₀ ≤ w := by simpa [min_eq_left hle] using hw.1
        have h2 : w ≤ y := by simpa [max_eq_right hle] using hw.2
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact ⟨by linarith, by linarith⟩
      · have h1 : y ≤ w := by simpa [min_eq_right hle] using hw.1
        have h2 : w ≤ y₀ := by simpa [max_eq_left hle] using hw.2
        rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        exact ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left hwy hM0)
  have hG_mvt := (convex_Icc (min y₀ y) (max y₀ y)).norm_image_sub_le_of_norm_deriv_le
    (f := fun u ↦ |z| ^ k * (G u - u * H y₀))
    (fun u hu ↦ (((hGH u (hIcc_sub hu)).sub
      ((hasDerivAt_id u).mul_const (H y₀))).const_mul (|z| ^ k)).differentiableAt)
    (fun u hu ↦ by
      have hdu : HasDerivAt (fun u : ℝ ↦ |z| ^ k * (G u - u * H y₀))
          (|z| ^ k * (H u - H y₀)) u := by
        simpa using ((hGH u (hIcc_sub hu)).sub
          ((hasDerivAt_id u).mul_const (H y₀))).const_mul (|z| ^ k)
      rw [hdu.deriv, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact hH_lip u hu)
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  have hsub_ne : y - y₀ ≠ 0 := sub_ne_zero.mpr hy_ne
  have hG_eq : |z| ^ k * ((G y - y * H y₀) - (G y₀ - y₀ * H y₀)) =
      (y - y₀) * (|z| ^ k * ((y - y₀)⁻¹ * (G y - G y₀) - H y₀)) := by
    field_simp [hsub_ne]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, hG_eq, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ |z| ^ k)] at hG_mvt
  exact le_of_mul_le_mul_left (hG_mvt.trans (by ring_nf; rfl)) (abs_pos.mpr hsub_ne)

/-- Positive scaling `y ↦ (z ↦ φ(z / y))` is Fréchet differentiable at every `y₀ > 0` in the
locally convex topology of `𝓢(ℝ, ℝ)`. -/
theorem hasDerivAt_scaleSchwartz (φ : 𝓢(ℝ, ℝ)) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    HasDerivAt (fun y : ℝ ↦ if hy : 0 < y then scaleSchwartz y hy φ else 0)
      (scaleSchwartzDeriv y₀ hy₀ φ) y₀ := by
  rw [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS]
  have h0 : ∀ᶠ p : ℝ × ℝ in 𝓝 y₀ ×ˢ pure y₀, p.1 - p.2 = 0 →
      (if hy : 0 < p.1 then scaleSchwartz p.1 hy φ else 0) -
        (if hy : 0 < p.2 then scaleSchwartz p.2 hy φ else 0) -
        (ContinuousLinearMap.toSpanSingleton ℝ (scaleSchwartzDeriv y₀ hy₀ φ)) (p.1 - p.2) = 0 :=
    Eventually.of_forall fun p hp ↦ by simp [sub_eq_zero.mp hp]
  rw [isLittleOTVS_iff_tendsto_inv_smul h0]
  have hten : Tendsto (fun y : ℝ ↦
      (y - y₀)⁻¹ • ((if hy : 0 < y then scaleSchwartz y hy φ else 0) - scaleSchwartz y₀ hy₀ φ -
        (y - y₀) • scaleSchwartzDeriv y₀ hy₀ φ)) (𝓝 y₀) (𝓝 0) := by
    rw [← pure_sup_nhdsNE y₀, tendsto_sup]
    refine ⟨tendsto_pure_left.mpr fun s hs ↦ ?_, ?_⟩
    · simp [mem_of_mem_nhds hs]
    have hcongr : (fun y : ℝ ↦
        (y - y₀)⁻¹ • ((if hy : 0 < y then scaleSchwartz y hy φ else 0) - scaleSchwartz y₀ hy₀ φ -
          (y - y₀) • scaleSchwartzDeriv y₀ hy₀ φ)) =ᶠ[𝓝[≠] y₀]
        fun y : ℝ ↦
          (if hy : 0 < y then (y - y₀)⁻¹ • (scaleSchwartz y hy φ - scaleSchwartz y₀ hy₀ φ) else 0) -
            scaleSchwartzDeriv y₀ hy₀ φ := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hy₀), self_mem_nhdsWithin] with
        y (hy : 0 < y) (hy_ne : y ≠ y₀)
      simp only [hy, ↓reduceDIte]
      rw [smul_sub, inv_smul_smul₀ (sub_ne_zero.mpr hy_ne)]
    rw [tendsto_congr' hcongr]
    have hsub : Tendsto (fun y ↦
        (if hy : 0 < y then (y - y₀)⁻¹ • (scaleSchwartz y hy φ - scaleSchwartz y₀ hy₀ φ) else 0) -
          scaleSchwartzDeriv y₀ hy₀ φ)
        (𝓝[≠] y₀) (𝓝 (scaleSchwartzDeriv y₀ hy₀ φ - scaleSchwartzDeriv y₀ hy₀ φ)) :=
      (tendsto_slope_scaleSchwartz φ hy₀).sub tendsto_const_nhds
    rwa [sub_self] at hsub
  rw [Filter.tendsto_iff_forall_eventually_mem]
  intro s hs
  rw [Filter.eventually_prod_iff]
  refine ⟨_, hten hs, fun y ↦ y = y₀, mem_pure.mpr rfl, ?_⟩
  intro x hx y (hy : y = y₀)
  subst hy
  simpa [hy₀, ContinuousLinearMap.toSpanSingleton_apply] using hx

/-- Positive scaling `y ↦ scaleHalfLine y hy φ` is differentiable at every `y₀ > 0` in the
subspace topology of `schwartzHalfLine`. -/
theorem hasDerivAt_scaleHalfLine (φ : schwartzHalfLine) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    HasDerivAt (fun y : ℝ ↦ if hy : 0 < y then scaleHalfLine y hy φ else 0)
      (scaleHalfLineDeriv y₀ hy₀ φ) y₀ := by
  have h := hasDerivAt_scaleSchwartz (φ : 𝓢(ℝ, ℝ)) hy₀
  rw [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS] at h ⊢
  have h0 : ∀ᶠ p : ℝ × ℝ in 𝓝 y₀ ×ˢ pure y₀, p.1 - p.2 = 0 →
      (if hy : 0 < p.1 then scaleHalfLine p.1 hy φ else 0) -
        (if hy : 0 < p.2 then scaleHalfLine p.2 hy φ else 0) -
        (ContinuousLinearMap.toSpanSingleton ℝ (scaleHalfLineDeriv y₀ hy₀ φ)) (p.1 - p.2) = 0 :=
    Eventually.of_forall fun p hp ↦ by simp [sub_eq_zero.mp hp]
  have h0' : ∀ᶠ p : ℝ × ℝ in 𝓝 y₀ ×ˢ pure y₀, p.1 - p.2 = 0 →
      (if hy : 0 < p.1 then scaleSchwartz p.1 hy (φ : 𝓢(ℝ, ℝ)) else 0) -
        (if hy : 0 < p.2 then scaleSchwartz p.2 hy (φ : 𝓢(ℝ, ℝ)) else 0) -
        (ContinuousLinearMap.toSpanSingleton ℝ (scaleSchwartzDeriv y₀ hy₀ φ)) (p.1 - p.2) = 0 :=
    Eventually.of_forall fun p hp ↦ by simp [sub_eq_zero.mp hp]
  rw [isLittleOTVS_iff_tendsto_inv_smul h0]
  rw [isLittleOTVS_iff_tendsto_inv_smul h0'] at h
  rw [(Topology.IsInducing.subtypeVal : Topology.IsInducing
    (Subtype.val : schwartzHalfLine → 𝓢(ℝ, ℝ))).tendsto_nhds_iff]
  refine h.congr fun p ↦ ?_
  dsimp only [Function.comp_apply]
  rw [ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.toSpanSingleton_apply]
  have hsub : (Subtype.val : schwartzHalfLine → 𝓢(ℝ, ℝ))
      ((p.1 - p.2)⁻¹ • ((if hy : 0 < p.1 then scaleHalfLine p.1 hy φ else 0) -
        (if hy : 0 < p.2 then scaleHalfLine p.2 hy φ else 0) -
        (p.1 - p.2) • scaleHalfLineDeriv y₀ hy₀ φ)) =
      (p.1 - p.2)⁻¹ • (((if hy : 0 < p.1 then scaleSchwartz p.1 hy (φ : 𝓢(ℝ, ℝ)) else 0) -
        if hy : 0 < p.2 then scaleSchwartz p.2 hy (φ : 𝓢(ℝ, ℝ)) else 0) -
        (p.1 - p.2) • scaleSchwartzDeriv y₀ hy₀ (φ : 𝓢(ℝ, ℝ))) := by
    rw [Submodule.coe_smul, Submodule.coe_sub, Submodule.coe_sub, Submodule.coe_smul]
    congr 2
    · congr 1
      · by_cases hp1 : 0 < p.1
        · simp only [hp1, ↓reduceDIte]; rfl
        · simp only [hp1, ↓reduceDIte, Submodule.coe_zero]
      · by_cases hp2 : 0 < p.2
        · simp only [hp2, ↓reduceDIte]; rfl
        · simp only [hp2, ↓reduceDIte, Submodule.coe_zero]
  exact hsub.symm

/-- Polynomial growth condition on `(0, ∞)` for tempered distributions on `S₀(0, ∞)`:
`H` is locally integrable on `(0, ∞)` and there exists `α₀ ≥ 1` such that
`|z^{α₀} H(z)| → 0` as `z ↓ 0` and `|z^{-α₀} H(z)| → 0` as `z ↑ ∞`. -/
def HasHalfLineTemperedGrowth (H : ℝ → ℝ) : Prop :=
  LocallyIntegrableOn H (Set.Ioi 0) volume ∧
    ∃ α₀ : ℕ, 0 < α₀ ∧
      Tendsto (fun z : ℝ ↦ |z ^ α₀ * H z|) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun z : ℝ ↦ |z ^ (-(α₀ : ℤ)) * H z|) atTop (𝓝 0)

/-- Definitional unfolding of `HasHalfLineTemperedGrowth`. -/
theorem hasHalfLineTemperedGrowth_def (H : ℝ → ℝ) :
    HasHalfLineTemperedGrowth H ↔
      LocallyIntegrableOn H (Set.Ioi 0) volume ∧
        ∃ α₀ : ℕ, 0 < α₀ ∧
          Tendsto (fun z : ℝ ↦ |z ^ α₀ * H z|) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun z : ℝ ↦ |z ^ (-(α₀ : ℤ)) * H z|) atTop (𝓝 0) :=
  Iff.rfl

theorem HasHalfLineTemperedGrowth.integrableOn_mul_and_bound {H : ℝ → ℝ}
    (hH : HasHalfLineTemperedGrowth H) :
    ∃ (α₀ : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ φ : schwartzHalfLine,
        IntegrableOn (fun z : ℝ ↦ H z * (φ : 𝓢(ℝ, ℝ)) z) (Set.Ioi 0) ∧
        ∫ z in Set.Ioi 0, |H z * (φ : 𝓢(ℝ, ℝ)) z| ≤
          C * (({(0, 0), (0, α₀ + 1), (α₀ + 2, 0)} : Finset (ℕ × ℕ)).sup
            (schwartzSeminormFamily ℝ ℝ ℝ) (φ : 𝓢(ℝ, ℝ))) := by
  rcases hH with ⟨hloc, α₀, _, h0, htop⟩
  obtain ⟨δ', hδ', hδ'_bd⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mp (h0.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨R', hR'_bd⟩ := eventually_atTop.mp (htop.eventually (gt_mem_nhds zero_lt_one))
  set δ : ℝ := min δ' 1
  set R : ℝ := max R' 1
  have hδ : 0 < δ := lt_min hδ' zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hR1 : 1 ≤ R := le_max_right _ _
  have hδR : δ ≤ R := hδ1.trans hR1
  have hIcc_loc : IntegrableOn H (Icc δ R) :=
    (hloc.mono_set (fun z (hz : z ∈ Icc δ R) ↦ hδ.trans_le hz.1)).integrableOn_isCompact
      isCompact_Icc
  have hIoi_rpow : IntegrableOn (fun z : ℝ ↦ z ^ (-2 : ℝ)) (Ioi R) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (zero_lt_one.trans_le hR1)
  have hmeas_H : AEStronglyMeasurable H (volume.restrict (Ioi 0)) := hloc.aestronglyMeasurable
  let C : ℝ := δ + (∫ z in Icc δ R, |H z|) + (∫ z in Ioi R, z ^ (-2 : ℝ))
  have hC0 : 0 ≤ C := add_nonneg
    (add_nonneg hδ.le (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _))
    (setIntegral_nonneg measurableSet_Ioi fun z hz ↦
      Real.rpow_nonneg (hδ.le.trans (hδR.trans hz.le)) _)
  refine ⟨α₀, C, hC0, fun φ ↦ ?_⟩
  let s_idx : Finset (ℕ × ℕ) := {(0, 0), (0, α₀ + 1), (α₀ + 2, 0)}
  let S := s_idx.sup (schwartzSeminormFamily ℝ ℝ ℝ) (φ : 𝓢(ℝ, ℝ))
  have hS00 : SchwartzMap.seminorm ℝ 0 0 (φ : 𝓢(ℝ, ℝ)) ≤ S := by
    have hmem : (0, 0) ∈ s_idx := by simp [s_idx]
    exact Seminorm.le_def.mpr
      (Finset.le_sup (f := fun i ↦ schwartzSeminormFamily ℝ ℝ ℝ i) hmem) (φ : 𝓢(ℝ, ℝ))
  have hS0a : SchwartzMap.seminorm ℝ 0 (α₀ + 1) (φ : 𝓢(ℝ, ℝ)) ≤ S := by
    have hmem : (0, α₀ + 1) ∈ s_idx := by simp [s_idx]
    exact Seminorm.le_def.mpr
      (Finset.le_sup (f := fun i ↦ schwartzSeminormFamily ℝ ℝ ℝ i) hmem) (φ : 𝓢(ℝ, ℝ))
  have hSa2 : SchwartzMap.seminorm ℝ (α₀ + 2) 0 (φ : 𝓢(ℝ, ℝ)) ≤ S := by
    have hmem : (α₀ + 2, 0) ∈ s_idx := by simp [s_idx]
    exact Seminorm.le_def.mpr
      (Finset.le_sup (f := fun i ↦ schwartzSeminormFamily ℝ ℝ ℝ i) hmem) (φ : 𝓢(ℝ, ℝ))
  have hS_nn : 0 ≤ S := apply_nonneg _ _
  have hpt1 : ∀ z ∈ Ioo 0 δ, |H z * (φ : 𝓢(ℝ, ℝ)) z| ≤ S := fun z hz ↦ by
    have h1 := (hδ'_bd ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩).le
    rw [abs_mul, abs_of_pos (pow_pos hz.1 α₀)] at h1
    have h2 := abs_iteratedDeriv_le_seminorm_mul_pow φ.2 0 (α₀ + 1) z
    rw [iteratedDeriv_zero, zero_add, abs_of_pos hz.1] at h2
    rw [abs_mul]
    calc |H z| * |(φ : 𝓢(ℝ, ℝ)) z|
        ≤ |H z| * (SchwartzMap.seminorm ℝ 0 (α₀ + 1) (φ : 𝓢(ℝ, ℝ)) * (z ^ α₀ * z)) := by
          gcongr; rwa [← pow_succ z α₀]
      _ = (z ^ α₀ * |H z|) * (SchwartzMap.seminorm ℝ 0 (α₀ + 1) (φ : 𝓢(ℝ, ℝ)) * z) := by ring
      _ ≤ 1 * (S * 1) := by
          refine mul_le_mul h1 (mul_le_mul hS0a (hz.2.le.trans hδ1) hz.1.le hS_nn)
            (mul_nonneg (apply_nonneg _ _) hz.1.le) zero_le_one
      _ = S := by ring
  have hpt2 : ∀ z, |(φ : 𝓢(ℝ, ℝ)) z| ≤ S := fun z ↦ by
    have := (φ : 𝓢(ℝ, ℝ)).le_seminorm ℝ 0 0 z
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact this.trans hS00
  have hpt3 : ∀ z ∈ Ioi R, |H z * (φ : 𝓢(ℝ, ℝ)) z| ≤ S * z ^ (-2 : ℝ) := fun z (hz : R < z) ↦ by
    have hz0 : 0 < z := zero_lt_one.trans_le (hR1.trans hz.le)
    have h1 := (hR'_bd z ((le_max_left _ _).trans hz.le)).le
    rw [abs_mul, abs_of_pos (zpow_pos hz0 _)] at h1
    have h2 : z ^ (α₀ + 2) * |(φ : 𝓢(ℝ, ℝ)) z| ≤ S := by
      have := (φ : 𝓢(ℝ, ℝ)).le_seminorm ℝ (α₀ + 2) 0 z
      simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos hz0] at this
      exact this.trans hSa2
    have h1' : |H z| ≤ z ^ α₀ := by
      have hmul := mul_le_mul_of_nonneg_left h1 (zpow_pos hz0 (α₀ : ℤ)).le
      rw [← mul_assoc, ← zpow_add₀ hz0.ne', add_neg_cancel, zpow_zero, one_mul, mul_one,
        zpow_natCast] at hmul
      exact hmul
    have hrp : z ^ (-2 : ℝ) = (z ^ (2 : ℕ))⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hz0.le, Real.rpow_natCast]
    rw [abs_mul, hrp]
    calc |H z| * |(φ : 𝓢(ℝ, ℝ)) z|
        ≤ z ^ α₀ * |(φ : 𝓢(ℝ, ℝ)) z| := mul_le_mul_of_nonneg_right h1' (abs_nonneg _)
      _ = (z ^ (α₀ + 2) * |(φ : 𝓢(ℝ, ℝ)) z|) * (z ^ 2)⁻¹ := by rw [pow_add]; field_simp [hz0.ne']
      _ ≤ S * (z ^ 2)⁻¹ := by gcongr
  have hmeas_mul : AEStronglyMeasurable (fun z : ℝ ↦ H z * (φ : 𝓢(ℝ, ℝ)) z)
      (volume.restrict (Ioi 0)) := hmeas_H.mul (φ : 𝓢(ℝ, ℝ)).continuous.aestronglyMeasurable
  have hint1 : IntegrableOn (fun z : ℝ ↦ H z * (φ : 𝓢(ℝ, ℝ)) z) (Ioo 0 δ) :=
    (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := S)).mono'
      (hmeas_mul.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
          rw [Real.norm_eq_abs]; exact hpt1 z hz)
  have hint2 : IntegrableOn (fun z : ℝ ↦ H z * (φ : 𝓢(ℝ, ℝ)) z) (Icc δ R) :=
    (hIcc_loc.norm.const_mul S).mono'
      (hmeas_mul.mono_measure (Measure.restrict_mono (fun z (hz : z ∈ Icc δ R) ↦
        hδ.trans_le hz.1) le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with z _
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm S]
          exact mul_le_mul_of_nonneg_left (hpt2 z) (abs_nonneg _))
  have hint3 : IntegrableOn (fun z : ℝ ↦ H z * (φ : 𝓢(ℝ, ℝ)) z) (Ioi R) :=
    (hIoi_rpow.const_mul S).mono'
      (hmeas_mul.mono_measure
        (Measure.restrict_mono (fun z hz ↦ hδ.trans (hδR.trans_lt hz)) le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
          rw [Real.norm_eq_abs]; exact hpt3 z hz)
  have hunion : Ioi (0 : ℝ) = Ioo 0 δ ∪ (Icc δ R ∪ Ioi R) := by
    ext z; refine ⟨fun hz ↦ ?_, ?_⟩
    · rcases lt_or_ge z δ with h1 | h1
      · exact Or.inl ⟨hz, h1⟩
      · rcases le_or_gt z R with h2 | h2
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr h2)
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩ | hz)
      · exact hz
      · exact hδ.trans_le hz
      · exact hδ.trans (hδR.trans_lt hz)
  refine ⟨by rw [hunion]; exact hint1.union (hint2.union hint3), ?_⟩
  have hb1 : ∫ z in Ioo 0 δ, |H z * (φ : 𝓢(ℝ, ℝ)) z| ≤ δ * S := by
    have hle := setIntegral_mono_on hint1.norm (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      measurableSet_Ioo hpt1
    simpa [Real.volume_real_Ioo_of_le hδ.le, smul_eq_mul] using hle
  have hb2 : ∫ z in Icc δ R, |H z * (φ : 𝓢(ℝ, ℝ)) z| ≤ (∫ z in Icc δ R, |H z|) * S := by
    rw [← smul_eq_mul, ← integral_smul_const]
    exact setIntegral_mono_on hint2.norm (hIcc_loc.norm.mul_const S) measurableSet_Icc
      fun z _ ↦ by
        rw [abs_mul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hpt2 z) (abs_nonneg _)
  have hb3 : ∫ z in Ioi R, |H z * (φ : 𝓢(ℝ, ℝ)) z| ≤ (∫ z in Ioi R, z ^ (-2 : ℝ)) * S := by
    rw [← smul_eq_mul, ← integral_smul_const]
    exact setIntegral_mono_on hint3.norm (hIoi_rpow.mul_const S) measurableSet_Ioi
      fun z hz ↦ by
        rw [smul_eq_mul, mul_comm (z ^ (-2 : ℝ)) S]; exact hpt3 z hz
  have hunion1 : Disjoint (Ioo 0 δ) (Icc δ R ∪ Ioi R) :=
    Set.disjoint_left.mpr fun z ⟨_, hz2⟩ h ↦ h.elim (fun ⟨hz3, _⟩ ↦ by linarith)
      (fun (hz3 : R < z) ↦ by linarith)
  have hunion2 : Disjoint (Icc δ R) (Ioi R) :=
    Set.disjoint_left.mpr fun z ⟨_, hz2⟩ (hz3 : R < z) ↦ by linarith
  have hsu1 : ∫ z in Ioo 0 δ ∪ (Icc δ R ∪ Ioi R), |H z * (φ : 𝓢(ℝ, ℝ)) z| =
      (∫ z in Ioo 0 δ, |H z * (φ : 𝓢(ℝ, ℝ)) z|) +
        ∫ z in Icc δ R ∪ Ioi R, |H z * (φ : 𝓢(ℝ, ℝ)) z| := by
    simpa only [Real.norm_eq_abs] using setIntegral_union hunion1
      (measurableSet_Icc.union measurableSet_Ioi) hint1.norm (hint2.union hint3).norm
  have hsu2 : ∫ z in Icc δ R ∪ Ioi R, |H z * (φ : 𝓢(ℝ, ℝ)) z| =
      (∫ z in Icc δ R, |H z * (φ : 𝓢(ℝ, ℝ)) z|) + ∫ z in Ioi R, |H z * (φ : 𝓢(ℝ, ℝ)) z| := by
    simpa only [Real.norm_eq_abs] using setIntegral_union hunion2 measurableSet_Ioi
      hint2.norm hint3.norm
  calc ∫ z in Ioi 0, |H z * (φ : 𝓢(ℝ, ℝ)) z|
      = ∫ z in Ioo 0 δ ∪ (Icc δ R ∪ Ioi R), |H z * (φ : 𝓢(ℝ, ℝ)) z| := by rw [← hunion]
    _ = (∫ z in Ioo 0 δ, |H z * (φ : 𝓢(ℝ, ℝ)) z|) +
          ((∫ z in Icc δ R, |H z * (φ : 𝓢(ℝ, ℝ)) z|) +
            ∫ z in Ioi R, |H z * (φ : 𝓢(ℝ, ℝ)) z|) := by rw [hsu1, hsu2]
    _ ≤ δ * S + ((∫ z in Icc δ R, |H z|) * S + (∫ z in Ioi R, z ^ (-2 : ℝ)) * S) :=
        add_le_add hb1 (add_le_add hb2 hb3)
    _ = C * S := by simp only [C]; ring

theorem HasHalfLineTemperedGrowth.integrableOn_mul {H : ℝ → ℝ}
    (hH : HasHalfLineTemperedGrowth H) (φ : schwartzHalfLine) :
    IntegrableOn (fun z : ℝ ↦ H z * (φ : 𝓢(ℝ, ℝ)) z) (Set.Ioi 0) :=
  (hH.integrableOn_mul_and_bound.choose_spec.choose_spec.2 φ).1

/-- Every `H` satisfying `HasHalfLineTemperedGrowth` defines a continuous linear functional
`φ ↦ ∫ z in Ioi 0, H z * φ z` on `schwartzHalfLine` (`S₀'(0, ∞)`). -/
def halfLineDistribution (H : ℝ → ℝ) (hH : HasHalfLineTemperedGrowth H) :
    schwartzHalfLine →L[ℝ] ℝ := by
  let α₀ := hH.integrableOn_mul_and_bound.choose
  let C := hH.integrableOn_mul_and_bound.choose_spec.choose
  have hC := hH.integrableOn_mul_and_bound.choose_spec.choose_spec.1
  have hbd := hH.integrableOn_mul_and_bound.choose_spec.choose_spec.2
  let L : schwartzHalfLine →ₗ[ℝ] ℝ :=
    { toFun := fun φ ↦ ∫ z in Set.Ioi 0, H z * (φ : 𝓢(ℝ, ℝ)) z
      map_add' := fun φ ψ ↦ by
        simp only [Submodule.coe_add, add_apply, mul_add]
        exact integral_add (hbd φ).1 (hbd ψ).1
      map_smul' := fun c φ ↦ by
        simp only [SetLike.val_smul, smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← smul_eq_mul, ← integral_smul]
        exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by simp only [smul_eq_mul]; ring }
  refine ⟨L, WithSeminorms.continuous_of_isBounded
    (Topology.IsInducing.withSeminorms (schwartz_withSeminorms ℝ ℝ ℝ)
      (f := schwartzHalfLine.subtype) .subtypeVal)
    (norm_withSeminorms ℝ ℝ) L fun _ ↦
      ⟨{(0, 0), (0, α₀ + 1), (α₀ + 2, 0)}, ⟨C, hC⟩, fun φ ↦ ?_⟩⟩
  change |∫ z in Set.Ioi 0, H z * (φ : 𝓢(ℝ, ℝ)) z| ≤ _
  exact abs_integral_le_integral_abs.trans (hbd φ).2

@[simp]
theorem halfLineDistribution_apply {H : ℝ → ℝ} (hH : HasHalfLineTemperedGrowth H)
    (φ : schwartzHalfLine) :
    halfLineDistribution H hH φ = ∫ z in Set.Ioi 0, H z * (φ : 𝓢(ℝ, ℝ)) z := by rfl

private def halfLineScaleGen (φ : schwartzHalfLine) : schwartzHalfLine :=
  φ + ⟨SchwartzMap.smulLeftCLM ℝ id (SchwartzMap.derivCLM ℝ ℝ (φ : 𝓢(ℝ, ℝ))),
    mulId_mem_schwartzHalfLine (deriv_mem_schwartzHalfLine φ.2)⟩

@[simp]
private lemma halfLineScaleGen_apply_coe (φ : schwartzHalfLine) (z : ℝ) :
    ((halfLineScaleGen φ : schwartzHalfLine) : 𝓢(ℝ, ℝ)) z =
      (φ : 𝓢(ℝ, ℝ)) z + z * deriv (φ : 𝓢(ℝ, ℝ)) z := by
  have hid : (id : ℝ → ℝ).HasTemperateGrowth := (ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth
  simp [halfLineScaleGen, SchwartzMap.smulLeftCLM_apply_apply hid]

/-- Exchange of differentiation and integration under scaling:
`∂_y ∫_0^∞ H(y z) φ(z) dz = -(1 / y²) ∫_0^∞ H(u) (φ(u / y) + (u / y) φ'(u / y)) du`
for all `y > 0` and `φ ∈ schwartzHalfLine`. -/
theorem hasDerivAt_integral_halfLine_mul_scale {H : ℝ → ℝ}
    (hH : HasHalfLineTemperedGrowth H) (φ : schwartzHalfLine) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun w : ℝ ↦ ∫ z in Set.Ioi 0, H (w * z) * (φ : 𝓢(ℝ, ℝ)) z)
      (-(1 / y ^ 2) * ∫ u in Set.Ioi 0, H u * ((φ : 𝓢(ℝ, ℝ)) (u / y) +
        (u / y) * deriv (φ : 𝓢(ℝ, ℝ)) (u / y))) y := by
  let T := halfLineDistribution H hH
  let F : ℝ → schwartzHalfLine := fun w ↦ if hw : 0 < w then scaleHalfLine w hw φ else 0
  have hF : HasDerivAt F (scaleHalfLineDeriv y hy φ) y := hasDerivAt_scaleHalfLine φ hy
  have hTF : HasDerivAt (fun w ↦ T (F w)) (T (scaleHalfLineDeriv y hy φ)) y := by
    rw [hasDerivAt_iff_tendsto_slope]
    have h1 : Tendsto (slope F y) (𝓝[≠] y) (𝓝 (scaleHalfLineDeriv y hy φ)) := by
      rw [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS] at hF
      have hten := (isLittleOTVS_iff_tendsto_inv_smul (Eventually.of_forall fun p hp ↦ by
        simp [sub_eq_zero.mp hp])).mp hF
      have hten' : Tendsto (fun w ↦ slope F y w - scaleHalfLineDeriv y hy φ) (𝓝[≠] y) (𝓝 0) := by
        rw [Filter.tendsto_iff_forall_eventually_mem]
        intro U hU
        have hprod := (Filter.tendsto_iff_forall_eventually_mem.mp hten) U hU
        rw [Filter.eventually_prod_iff] at hprod
        rcases hprod with ⟨A, hA, B, hB, hAB⟩
        filter_upwards [nhdsWithin_le_nhds hA, self_mem_nhdsWithin] with w hwA hw_ne
        have hmem := hAB hwA (mem_pure.mp hB)
        have heq : (w - y)⁻¹ • (F w - F y -
            (ContinuousLinearMap.toSpanSingleton ℝ (scaleHalfLineDeriv y hy φ)) (w - y)) =
            slope F y w - scaleHalfLineDeriv y hy φ := by
          rw [ContinuousLinearMap.toSpanSingleton_apply, smul_sub, slope_def_module,
            inv_smul_smul₀ (sub_ne_zero.mpr hw_ne)]
        rwa [← heq]
      have hadd := hten'.add_const (scaleHalfLineDeriv y hy φ)
      rw [zero_add] at hadd
      exact hadd.congr fun w ↦ sub_add_cancel _ _
    refine (T.continuous.continuousAt.tendsto.comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w _
    simp [slope_def_module]
  have hprod := (hasDerivAt_inv hy.ne').mul hTF
  have hcongr : (fun w : ℝ ↦ w⁻¹ * T (F w)) =ᶠ[𝓝 y]
      fun w : ℝ ↦ ∫ z in Set.Ioi 0, H (w * z) * (φ : 𝓢(ℝ, ℝ)) z := by
    filter_upwards [Ioi_mem_nhds hy] with w (hw : 0 < w)
    simp only [F, hw, ↓reduceDIte, T, halfLineDistribution_apply, scaleHalfLine_apply_coe]
    have hcov := integral_comp_mul_left_Ioi (fun u ↦ H u * (φ : 𝓢(ℝ, ℝ)) (u / w)) 0 hw
    simp only [mul_zero, smul_eq_mul] at hcov
    rw [← hcov]
    exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by rw [mul_div_cancel_left₀ z hw.ne']
  refine (hprod.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
  have hcomb : -(y ^ 2)⁻¹ * T (F y) + y⁻¹ * T (scaleHalfLineDeriv y hy φ) =
      -(1 / y ^ 2) * ∫ u in Set.Ioi 0, H u * ((φ : 𝓢(ℝ, ℝ)) (u / y) +
        (u / y) * deriv (φ : 𝓢(ℝ, ℝ)) (u / y)) := by
    simp only [F, hy, ↓reduceDIte, T, halfLineDistribution_apply]
    have h1 := (hH.integrableOn_mul (scaleHalfLine y hy φ)).const_mul (-(y ^ 2)⁻¹)
    have h2 := (hH.integrableOn_mul (scaleHalfLineDeriv y hy φ)).const_mul (y⁻¹)
    simp_rw [scaleHalfLine_apply_coe] at h1
    simp_rw [scaleHalfLineDeriv_apply_coe] at h2
    simp_rw [scaleHalfLine_apply_coe, scaleHalfLineDeriv_apply_coe]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add h1 h2, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by field_simp [hy.ne']; ring
  exact hcomb

private lemma contDiffOn_nat_integral_halfLine_mul_scale {H : ℝ → ℝ}
    (hH : HasHalfLineTemperedGrowth H) (n : ℕ) (φ : schwartzHalfLine) :
    ContDiffOn ℝ n (fun w : ℝ ↦ ∫ z in Set.Ioi 0, H (w * z) * (φ : 𝓢(ℝ, ℝ)) z) (Set.Ioi 0) := by
  induction n generalizing φ with
  | zero =>
    change ContDiffOn ℝ 0
      (fun w : ℝ ↦ ∫ z in Set.Ioi 0, H (w * z) * (φ : 𝓢(ℝ, ℝ)) z) (Set.Ioi 0)
    rw [contDiffOn_zero]
    exact fun y hy ↦
      (hasDerivAt_integral_halfLine_mul_scale hH φ hy).continuousAt.continuousWithinAt
  | succ n ih =>
    change ContDiffOn ℝ (n + 1 : WithTop ℕ∞)
      (fun w : ℝ ↦ ∫ z in Set.Ioi 0, H (w * z) * (φ : 𝓢(ℝ, ℝ)) z) (Set.Ioi 0)
    rw [contDiffOn_succ_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
    refine ⟨fun y hy ↦
        (hasDerivAt_integral_halfLine_mul_scale hH φ hy).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have hderiv_eq : EqOn
        (derivWithin (fun w : ℝ ↦ ∫ z in Set.Ioi 0, H (w * z) * (φ : 𝓢(ℝ, ℝ)) z) (Set.Ioi 0))
        (fun w : ℝ ↦ -(w⁻¹) * ∫ z in Set.Ioi 0, H (w * z) * (halfLineScaleGen φ : 𝓢(ℝ, ℝ)) z)
        (Set.Ioi 0) := by
      intro w (hw : 0 < w)
      rw [derivWithin_of_isOpen isOpen_Ioi hw,
        (hasDerivAt_integral_halfLine_mul_scale hH φ hw).deriv]
      have hcov := integral_comp_mul_left_Ioi
        (fun u ↦ H u * (halfLineScaleGen φ : 𝓢(ℝ, ℝ)) (u / w)) 0 hw
      simp only [mul_zero, smul_eq_mul, halfLineScaleGen_apply_coe] at hcov
      have hcov' : ∫ u in Set.Ioi 0, H u * ((φ : 𝓢(ℝ, ℝ)) (u / w) +
          (u / w) * deriv (φ : 𝓢(ℝ, ℝ)) (u / w)) =
          w * ∫ z in Set.Ioi 0, H (w * z) * (halfLineScaleGen φ : 𝓢(ℝ, ℝ)) z := by
        have heq : (fun z ↦ H (w * z) * ((φ : 𝓢(ℝ, ℝ)) (w * z / w) +
            w * z / w * deriv (φ : 𝓢(ℝ, ℝ)) (w * z / w))) =
            fun z ↦ H (w * z) * (halfLineScaleGen φ : 𝓢(ℝ, ℝ)) z := by
          ext z; simp [mul_div_cancel_left₀ z hw.ne']
        have hcov2 : ∫ z in Set.Ioi 0, H (w * z) * (halfLineScaleGen φ : 𝓢(ℝ, ℝ)) z =
            w⁻¹ * ∫ u in Set.Ioi 0, H u * ((φ : 𝓢(ℝ, ℝ)) (u / w) +
              (u / w) * deriv (φ : 𝓢(ℝ, ℝ)) (u / w)) := by
          rw [← heq]; exact hcov
        rw [hcov2, ← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]
      rw [hcov']; field_simp [hw.ne']
    exact (((contDiffOn_inv ℝ (n := (n : ℕ∞))).mono
      (fun w (hw : w ∈ Set.Ioi (0 : ℝ)) ↦ hw.ne')).neg.mul (ih (halfLineScaleGen φ))).congr
        hderiv_eq

/-- Smoothness (`C^∞`) of the scaling integral `w ↦ ∫_0^∞ H(w z) φ(z) dz` on `(0, ∞)`. -/
theorem contDiffOn_integral_halfLine_mul_scale {H : ℝ → ℝ}
    (hH : HasHalfLineTemperedGrowth H) (φ : schwartzHalfLine) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : ℝ ↦ ∫ z in Set.Ioi 0, H (w * z) * (φ : 𝓢(ℝ, ℝ)) z) (Set.Ioi 0) :=
  (contDiffOn_infty (𝕜 := ℝ)).mpr fun n ↦
    contDiffOn_nat_integral_halfLine_mul_scale hH n φ

end HalfLineSchwartz

/-! ### Schwartz Membership of Lognormal Kernels `f_{Z_{t,T}}` and `ψ` -/

section LognormalSchwartz

variable {d : ℕ}

/-- Lognormal polynomial-exponential kernel on `(0, ∞)` used to prove Schwartz membership of
`f_{Z_{t,T}}` and all its derivatives. -/
def lognormalKernel (a c : ℝ) (k : ℕ) (P : ℝ[X]) (z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else
    P.eval (Real.log z) * z ^ (-(k : ℤ)) * Real.exp (-c * (Real.log z + a) ^ 2)

lemma lognormalKernel_nonpos (a c : ℝ) (k : ℕ) (P : ℝ[X]) {z : ℝ} (hz : z ≤ 0) :
    lognormalKernel a c k P z = 0 := by simp [lognormalKernel, hz]

lemma lognormalKernel_pos (a c : ℝ) (k : ℕ) (P : ℝ[X]) {z : ℝ} (hz : 0 < z) :
    lognormalKernel a c k P z =
      P.eval (Real.log z) * z ^ (-(k : ℤ)) * Real.exp (-c * (Real.log z + a) ^ 2) := by
  simp [lognormalKernel, hz.not_ge]

private lemma tendsto_poly_exp_quad_cocompact (P : ℝ[X]) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u : ℝ ↦ P.eval u * Real.exp (b * u - c * u ^ 2)) (cocompact ℝ) (𝓝 0) := by
  have hpoly : Tendsto (fun u : ℝ ↦ |P.eval u| * Real.exp (-(c / 2) * u ^ 2))
      (cocompact ℝ) (𝓝 0) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hp.add hq)
        (fun u ↦ by positivity) (fun u ↦ ?_)
      simp only [eval_add]
      calc |p.eval u + q.eval u| * Real.exp (-(c / 2) * u ^ 2)
          ≤ (|p.eval u| + |q.eval u|) * Real.exp (-(c / 2) * u ^ 2) := by
            gcongr; exact abs_add_le _ _
        _ = |p.eval u| * Real.exp (-(c / 2) * u ^ 2) +
              |q.eval u| * Real.exp (-(c / 2) * u ^ 2) := add_mul _ _ _
        _ = |p.eval u| * Real.exp (-(c / 2 * u ^ 2)) +
              |q.eval u| * Real.exp (-(c / 2 * u ^ 2)) := by ring_nf
    | monomial n a =>
      have ht := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (half_pos hc) (n : ℝ)).const_mul |a|
      rw [mul_zero] at ht
      refine ht.congr fun u ↦ ?_
      simp only [eval_monomial, abs_mul, abs_pow, Real.rpow_natCast]; ring_nf
  have hle : ∀ u : ℝ, |P.eval u * Real.exp (b * u - c * u ^ 2)| ≤
      Real.exp (b ^ 2 / (2 * c)) * (|P.eval u| * Real.exp (-(c / 2) * u ^ 2)) := fun u ↦ by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsq : b * u - c * u ^ 2 = -(c / 2) * u ^ 2 + (b ^ 2 / (2 * c) -
        (c / 2) * (u - b / c) ^ 2) := by field_simp [hc.ne']; ring
    rw [hsq, Real.exp_add]
    have hbd : Real.exp (b ^ 2 / (2 * c) - (c / 2) * (u - b / c) ^ 2) ≤
        Real.exp (b ^ 2 / (2 * c)) := by
      gcongr; linarith [mul_nonneg (half_pos hc).le (sq_nonneg (u - b / c))]
    calc |P.eval u| * (Real.exp (-(c / 2) * u ^ 2) *
            Real.exp (b ^ 2 / (2 * c) - (c / 2) * (u - b / c) ^ 2))
        ≤ |P.eval u| * (Real.exp (-(c / 2) * u ^ 2) * Real.exp (b ^ 2 / (2 * c))) := by gcongr
      _ = _ := by ring
  have hlim := hpoly.const_mul (Real.exp (b ^ 2 / (2 * c)))
  rw [mul_zero] at hlim
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun u ↦ norm_nonneg _) (fun u ↦ by simpa [Real.norm_eq_abs] using hle u))

private lemma tendsto_zpow_mul_lognormalKernel_nhds_zero (a : ℝ) {c : ℝ} (hc : 0 < c)
    (k : ℕ) (P : ℝ[X]) (m : ℤ) :
    Tendsto (fun z : ℝ ↦ z ^ m * lognormalKernel a c k P z) (𝓝[≠] 0) (𝓝 0) := by
  rw [← nhdsLT_sup_nhdsGT 0]
  refine tendsto_sup.mpr ⟨tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with z (hz : z < 0)
    simp [lognormalKernel_nonpos a c k P hz.le]), ?_⟩
  have ht := ((tendsto_poly_exp_quad_cocompact P (m - (k : ℝ) - 2 * c * a) hc).comp
    (Real.tendsto_log_nhdsGT_zero.mono_right atBot_le_cocompact)).const_mul (Real.exp (-c * a ^ 2))
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
  rw [Function.comp_apply, lognormalKernel_pos a c k P hz]
  have hz_eq : z ^ (m - (k : ℤ)) = Real.exp ((m - (k : ℝ)) * Real.log z) := by
    rw [← Real.rpow_intCast z (m - k), Real.rpow_def_of_pos hz, Int.cast_sub, Int.cast_natCast,
      mul_comm]
  calc Real.exp (-c * a ^ 2) *
        (P.eval (Real.log z) * Real.exp ((m - ↑k - 2 * c * a) * Real.log z - c * Real.log z ^ 2))
      = P.eval (Real.log z) * (Real.exp (-c * a ^ 2) *
          Real.exp ((m - ↑k - 2 * c * a) * Real.log z - c * Real.log z ^ 2)) := by ring
    _ = P.eval (Real.log z) * Real.exp ((m - ↑k) * Real.log z - c * (Real.log z + a) ^ 2) := by
        rw [← Real.exp_add]; congr 2; ring
    _ = P.eval (Real.log z) * Real.exp ((m - ↑k) * Real.log z) *
          Real.exp (-c * (Real.log z + a) ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ = z ^ m * (P.eval (Real.log z) * z ^ (-(k : ℤ)) * Real.exp (-c * (Real.log z + a) ^ 2)) := by
        rw [← hz_eq, zpow_sub₀ hz.ne', zpow_neg]; ring

private lemma tendsto_pow_mul_lognormalKernel_cocompact (a : ℝ) {c : ℝ} (hc : 0 < c)
    (k j : ℕ) (P : ℝ[X]) :
    Tendsto (fun z : ℝ ↦ z ^ j * lognormalKernel a c k P z) (cocompact ℝ) (𝓝 0) := by
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  refine ⟨tendsto_const_nhds.congr' (by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with z hz
    simp [lognormalKernel_nonpos a c k P hz]), ?_⟩
  have ht := ((tendsto_poly_exp_quad_cocompact P ((j : ℝ) - (k : ℝ) - 2 * c * a) hc).comp
    (Real.tendsto_log_atTop.mono_right atTop_le_cocompact)).const_mul (Real.exp (-c * a ^ 2))
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  rw [Function.comp_apply, lognormalKernel_pos a c k P hz]
  have hz_eq : z ^ ((j : ℤ) - (k : ℤ)) = Real.exp (((j : ℝ) - (k : ℝ)) * Real.log z) := by
    rw [← Real.rpow_intCast z ((j : ℤ) - k), Real.rpow_def_of_pos hz, Int.cast_sub,
      Int.cast_natCast, Int.cast_natCast, mul_comm]
  calc Real.exp (-c * a ^ 2) *
        (P.eval (Real.log z) * Real.exp (((j : ℝ) - ↑k - 2 * c * a) * Real.log z -
          c * Real.log z ^ 2))
      = P.eval (Real.log z) * (Real.exp (-c * a ^ 2) *
          Real.exp (((j : ℝ) - ↑k - 2 * c * a) * Real.log z - c * Real.log z ^ 2)) := by ring
    _ = P.eval (Real.log z) * Real.exp (((j : ℝ) - ↑k) * Real.log z - c * (Real.log z + a) ^ 2) :=
        by rw [← Real.exp_add]; congr 2; ring
    _ = P.eval (Real.log z) * Real.exp (((j : ℝ) - ↑k) * Real.log z) *
          Real.exp (-c * (Real.log z + a) ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ = z ^ j *
          (P.eval (Real.log z) * z ^ (-(k : ℤ)) * Real.exp (-c * (Real.log z + a) ^ 2)) := by
        rw [← hz_eq, zpow_sub₀ hz.ne', zpow_neg, zpow_natCast]; ring

private def lognormalDerivPoly (a c : ℝ) (k : ℕ) (P : ℝ[X]) : ℝ[X] :=
  Polynomial.derivative P - Polynomial.C (k : ℝ) * P -
    Polynomial.C (2 * c) * (Polynomial.X + Polynomial.C a) * P

private lemma hasDerivAt_lognormalKernel (a : ℝ) {c : ℝ} (hc : 0 < c)
    (k : ℕ) (P : ℝ[X]) (z : ℝ) :
    HasDerivAt (lognormalKernel a c k P)
      (lognormalKernel a c (k + 1) (lognormalDerivPoly a c k P) z) z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [lognormalKernel_nonpos a c (k + 1) _ hz.le]
    exact (hasDerivAt_const z 0).congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds hz] with w (hw : w < 0)
      exact lognormalKernel_nonpos a c k P hw.le)
  · rw [lognormalKernel_nonpos a c (k + 1) _ le_rfl, hasDerivAt_iff_tendsto_slope]
    refine (tendsto_zpow_mul_lognormalKernel_nhds_zero a hc k P (-1)).congr fun w ↦ by
      simp [slope_def_field, lognormalKernel_nonpos a c k P le_rfl, div_eq_inv_mul]
  · have hP := (P.hasDerivAt (Real.log z)).comp z (Real.hasDerivAt_log hz.ne')
    have hk : HasDerivAt (fun w : ℝ ↦ w ^ (-(k : ℤ)))
        ((-(k : ℝ)) * z ^ (-((k + 1 : ℕ) : ℤ))) z := by
      convert hasDerivAt_zpow (-(k : ℤ)) z (Or.inl hz.ne') using 2
      · simp
      · congr 1; omega
    have hexp : HasDerivAt (fun w ↦ Real.exp (-c * (Real.log w + a) ^ 2))
        (-2 * c * (Real.log z + a) * z⁻¹ * Real.exp (-c * (Real.log z + a) ^ 2)) z := by
      have h1 := (((Real.hasDerivAt_log hz.ne').add_const a).pow 2 |>.const_mul (-c)).exp
      refine h1.congr_deriv ?_
      change Real.exp (-c * (Real.log z + a) ^ 2) *
          (-c * (↑(2 : ℕ) * (Real.log z + a) ^ (2 - 1) * z⁻¹)) =
        -2 * c * (Real.log z + a) * z⁻¹ * Real.exp (-c * (Real.log z + a) ^ 2)
      norm_num; ring
    have hcongr : lognormalKernel a c k P =ᶠ[𝓝 z]
        fun w ↦ P.eval (Real.log w) * w ^ (-(k : ℤ)) * Real.exp (-c * (Real.log w + a) ^ 2) := by
      filter_upwards [Ioi_mem_nhds hz] with w (hw : 0 < w); exact lognormalKernel_pos a c k P hw
    refine (((hP.mul hk).mul hexp).congr_of_eventuallyEq hcongr).congr_deriv ?_
    rw [lognormalKernel_pos a c (k + 1) _ hz]
    simp only [lognormalDerivPoly, eval_sub, eval_mul, eval_C, eval_add, eval_X,
      Nat.cast_add, Nat.cast_one]
    have hz1 : z ^ (-((k + 1 : ℕ) : ℤ)) = z⁻¹ * z ^ (-(k : ℤ)) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_succ']; ring
    have hz1' : z ^ (-((k : ℤ) + 1)) = z⁻¹ * z ^ (-(k : ℤ)) := by
      simpa [Nat.cast_add, Nat.cast_one] using hz1
    change (P.derivative.eval (Real.log z) * z⁻¹ * z ^ (-(k : ℤ)) +
        P.eval (Real.log z) * (-(k : ℝ) * z ^ (-((k + 1 : ℕ) : ℤ)))) *
          Real.exp (-c * (Real.log z + a) ^ 2) +
        (P.eval (Real.log z) * z ^ (-(k : ℤ))) *
          (-2 * c * (Real.log z + a) * z⁻¹ * Real.exp (-c * (Real.log z + a) ^ 2)) =
      (P.derivative.eval (Real.log z) - (k : ℝ) * P.eval (Real.log z) -
        2 * c * (Real.log z + a) * P.eval (Real.log z)) * z ^ (-((k : ℤ) + 1)) *
          Real.exp (-c * (Real.log z + a) ^ 2)
    rw [hz1, hz1']; ring

lemma contDiff_and_iteratedDeriv_lognormalKernel (a : ℝ) {c : ℝ} (hc : 0 < c)
    (n k : ℕ) (P : ℝ[X]) :
    ContDiff ℝ n (lognormalKernel a c k P) ∧
      ∃ Q : ℝ[X], iteratedDeriv n (lognormalKernel a c k P) = lognormalKernel a c (k + n) Q := by
  induction n generalizing k P with
  | zero =>
    refine ⟨contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun z ↦
      (hasDerivAt_lognormalKernel a hc k P z).continuousAt), P, by simp⟩
  | succ n ih =>
    have hdiff : Differentiable ℝ (lognormalKernel a c k P) := fun z ↦
      (hasDerivAt_lognormalKernel a hc k P z).differentiableAt
    have hderiv_eq : deriv (lognormalKernel a c k P) =
        lognormalKernel a c (k + 1) (lognormalDerivPoly a c k P) :=
      funext fun z ↦ (hasDerivAt_lognormalKernel a hc k P z).deriv
    obtain ⟨hcd, Q, hQ⟩ := ih (k + 1) (lognormalDerivPoly a c k P)
    refine ⟨contDiff_succ_iff_deriv.mpr ⟨hdiff, by simp, hderiv_eq ▸ hcd⟩, Q, ?_⟩
    rw [iteratedDeriv_succ', hderiv_eq, hQ, Nat.add_assoc, Nat.add_comm 1 n]

lemma decay_lognormalKernel (a : ℝ) {c : ℝ} (hc : 0 < c) (k j n : ℕ) (P : ℝ[X]) :
    ∃ C : ℝ, ∀ z : ℝ, ‖z‖ ^ j * ‖iteratedFDeriv ℝ n (lognormalKernel a c k P) z‖ ≤ C := by
  obtain ⟨Q, hQ⟩ := (contDiff_and_iteratedDeriv_lognormalKernel a hc n k P).2
  have hcont : Continuous
      (fun z : ℝ ↦ ‖z‖ ^ j * ‖iteratedFDeriv ℝ n (lognormalKernel a c k P) z‖) :=
    (continuous_norm.pow j).mul
      (((contDiff_and_iteratedDeriv_lognormalKernel a hc n k P).1.continuous_iteratedFDeriv
        (le_rfl)).norm)
  have htend : Tendsto
      (fun z : ℝ ↦ ‖z‖ ^ j * ‖iteratedFDeriv ℝ n (lognormalKernel a c k P) z‖)
      (cocompact ℝ) (𝓝 0) := by
    have h0 : Tendsto (fun z : ℝ ↦ |z ^ j * lognormalKernel a c (k + n) Q z|)
        (cocompact ℝ) (𝓝 0) := by
      simpa using (tendsto_pow_mul_lognormalKernel_cocompact a hc (k + n) j Q).norm
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (h0.congr fun z ↦ by
      simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hQ, Real.norm_eq_abs, abs_mul,
        abs_pow, abs_abs])
  rw [cocompact_eq_atBot_atTop, tendsto_sup] at htend
  obtain ⟨R, hR⟩ := eventually_atTop.mp (htend.2.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨R', hR'⟩ := eventually_atBot.mp (htend.1.eventually (gt_mem_nhds zero_lt_one))
  let B := max R (-R')
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -B) (b := B)).bddAbove_image hcont.continuousOn
  refine ⟨max M 1, fun z ↦ ?_⟩
  rcases le_or_gt z B with hzB | hzB
  · rcases le_or_gt (-B) z with hzB' | hzB'
    · exact (hM (mem_image_of_mem _ ⟨hzB', hzB⟩)).trans (le_max_left _ _)
    · exact (hR' z (by linarith [le_max_right R (-R')])).le.trans (le_max_right _ _)
  · exact (hR z (le_trans (le_max_left R (-R')) hzB.le)).le.trans (le_max_right _ _)

/-- Under `θ ≠ 0` and `t < M.horizon`, the pricing kernel ratio density `f_{Z_{t,T}}` belongs to
`schwartzHalfLine` (`S₀(0, ∞)`). -/
def pricingRatioSchwartz (M : BlackScholesMarket d) {t : ℝ}
    (hθ : M.marketPriceOfRisk ≠ 0) (ht : t < M.horizon) : schwartzHalfLine :=
  let σ : ℝ := ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t)
  let a : ℝ := (M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t)
  let c : ℝ := 1 / (2 * σ ^ 2)
  have hc : 0 < c := by
    have hσ : 0 < σ := mul_pos (norm_pos_iff.mpr hθ) (Real.sqrt_pos.mpr (sub_pos.mpr ht))
    positivity
  ⟨{ toFun := lognormalKernel a c 1 (Polynomial.C ((σ * Real.sqrt (2 * π))⁻¹))
     smooth' := contDiff_infty.mpr fun n ↦
       (contDiff_and_iteratedDeriv_lognormalKernel a hc n 1 _).1
     decay' := fun j n ↦ decay_lognormalKernel a hc 1 j n _ },
   mem_schwartzHalfLine_of_eq_zero_on_nonpos fun z hz ↦
     lognormalKernel_nonpos a c 1 (Polynomial.C ((σ * Real.sqrt (2 * π))⁻¹)) hz⟩

@[simp]
theorem pricingRatioSchwartz_apply (M : BlackScholesMarket d) {t : ℝ}
    (hθ : M.marketPriceOfRisk ≠ 0) (ht : t < M.horizon) (z : ℝ) :
    ((pricingRatioSchwartz M hθ ht : schwartzHalfLine) : 𝓢(ℝ, ℝ)) z = pricingRatioPDF M t z := by
  dsimp only [pricingRatioSchwartz]
  by_cases hz : 0 < z
  · set σ : ℝ := ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t)
    change lognormalKernel _ _ _ _ z = _
    rw [lognormalKernel_pos _ _ _ _ hz, pricingRatioPDF_def, stdNormalPDF_def, dHat_def]
    simp only [hz, ↓reduceIte, eval_C, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    have hsqrt : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hσ : σ ≠ 0 := (mul_pos (norm_pos_iff.mpr hθ) (Real.sqrt_pos.mpr (sub_pos.mpr ht))).ne'
    have hexp_eq : -(1 / (2 * σ ^ 2)) *
        (Real.log z + (M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t)) ^ 2 =
        -(-(1 / σ) * (Real.log z + (M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) *
          (M.horizon - t))) ^ 2 / 2 := by field_simp [hσ]
    rw [show z ^ (-(1 : ℕ) : ℤ) = z⁻¹ by simp, hexp_eq]
    change (σ * Real.sqrt (2 * π))⁻¹ * z⁻¹ * _ =
      1 / (z * ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t)) *
        ((Real.sqrt (2 * π))⁻¹ *
          Real.exp (-(-(1 / σ) * (Real.log z + (M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) *
            (M.horizon - t))) ^ 2 / 2))
    simp only [σ]; field_simp [hσ, hsqrt, hz.ne']
  · change lognormalKernel _ _ _ _ z = _
    rw [lognormalKernel_nonpos _ _ _ _ (not_lt.mp hz), pricingRatioPDF_nonpos M t (not_lt.mp hz)]

/-- Under `θ ≠ 0` and `t < M.horizon`, `ψ(z) := z f_{Z_{t,T}}(z)` belongs to
`schwartzHalfLine` (`S₀(0, ∞)`). -/
def weightedPricingRatioSchwartz (M : BlackScholesMarket d) {t : ℝ}
    (hθ : M.marketPriceOfRisk ≠ 0) (ht : t < M.horizon) : schwartzHalfLine :=
  ⟨SchwartzMap.smulLeftCLM ℝ id (pricingRatioSchwartz M hθ ht : 𝓢(ℝ, ℝ)),
    mulId_mem_schwartzHalfLine (pricingRatioSchwartz M hθ ht).2⟩

@[simp]
theorem weightedPricingRatioSchwartz_apply (M : BlackScholesMarket d) {t : ℝ}
    (hθ : M.marketPriceOfRisk ≠ 0) (ht : t < M.horizon) (z : ℝ) :
    ((weightedPricingRatioSchwartz M hθ ht : schwartzHalfLine) : 𝓢(ℝ, ℝ)) z =
      weightedPricingRatioPDF M t z := by
  have hid : (id : ℝ → ℝ).HasTemperateGrowth := (ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth
  rw [weightedPricingRatioPDF_def]
  simp [weightedPricingRatioSchwartz, SchwartzMap.smulLeftCLM_apply_apply hid]

end LognormalSchwartz

/-! ### Non-Vacuity Witnesses -/

section Witnesses

theorem benchmark_pricingRatioSchwartz_ne_zero :
    pricingRatioSchwartz benchmarkMarket benchmarkMarket_marketPriceOfRisk_ne_zero
      (t := 0) (by rw [benchmarkMarket_horizon]; norm_num) ≠ 0 := by
  intro h
  have h1 := congrArg (fun φ : schwartzHalfLine ↦ ((φ : 𝓢(ℝ, ℝ)) 1)) h
  simp only [pricingRatioSchwartz_apply, Submodule.coe_zero, zero_apply] at h1
  exact (pricingRatioPDF_pos benchmarkMarket benchmarkMarket_marketPriceOfRisk_ne_zero
    (by rw [benchmarkMarket_horizon]; norm_num) one_pos).ne' h1

theorem hasHalfLineTemperedGrowth_inv : HasHalfLineTemperedGrowth (fun z : ℝ ↦ z⁻¹) := by
  refine ⟨(continuousOn_inv₀.locallyIntegrableOn isOpen_compl_singleton.measurableSet).mono_set
    fun z (hz : 0 < z) ↦ hz.ne', 2, by norm_num, ?_, ?_⟩
  · refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
    change z = |z ^ 2 * z⁻¹|
    rw [show z ^ 2 * z⁻¹ = z by field_simp [hz.ne'], abs_of_pos hz]
  · have ht : Tendsto (fun z : ℝ ↦ (z ^ 3)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 3 ≠ 0))
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z (hz : 0 < z)
    change (z ^ 3)⁻¹ = |z ^ (-(2 : ℤ)) * z⁻¹|
    have hpow : z ^ (-(2 : ℤ)) * z⁻¹ = (z ^ 3)⁻¹ := by
      have hzpow : z ^ (-(2 : ℤ)) = (z ^ 2)⁻¹ := by simp [zpow_neg]
      rw [hzpow]; field_simp [hz.ne']
    rw [hpow, abs_of_pos (inv_pos.mpr (pow_pos hz 3))]

end Witnesses

attribute [nolint defsWithUnderscore]
  schwartzHalfLine scaleSchwartz scaleHalfLine scaleSchwartzDeriv scaleHalfLineDeriv
  HasHalfLineTemperedGrowth halfLineDistribution lognormalKernel pricingRatioSchwartz
  weightedPricingRatioSchwartz

end Papers.arxiv_2604_14924
