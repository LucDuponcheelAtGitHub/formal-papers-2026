module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Bansal, Yunbum Kook, "A simpler
   proof of the Matrix Spencer Theorem", arXiv:2609.16100, https://arxiv.org/abs/2609.16100.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Real-Analytic Logistic Ramp, Softplus Convex Ramp, and Cutoff Functions

Real-analytic (`ContDiff ℝ ⊤`) logistic ramp, softplus convex ramp, and cutoff primitives,
together with derivative, second-derivative, Hessian comparison, and exponential tail decay bounds
for the Matrix Spencer proof (`arXiv:2609.16100`).

## Main declarations

- `analyticRamp`, `analyticConvexRamp`, `analyticCutoff`: real-analytic ramp, softplus convex ramp,
  and logistic cutoff functions (`contDiff_analyticRamp`, `contDiff_analyticConvexRamp`,
  `contDiff_analyticCutoff`).
- `hasDerivAt_analyticConvexRamp`, `secondPartial_comp_analyticConvexRamp_ge`: first-derivative
  identity and Hessian comparison for compositions with `analyticConvexRamp`.
- `hasDerivAt_analyticCutoff`, `hasDerivAt_deriv_analyticCutoff`, `abs_deriv_analyticCutoff_le*`,
  `abs_deriv_deriv_analyticCutoff_le*`: derivative identities and uniform/multiplicative bounds.
- `pow_mul_exp_neg_le_factorial`, `exp_neg_mul_sqrt_div_le`, `tendsto_sq_mul_exp_neg`:
  polynomial-exponential decay bounds and `γ ^ 2 * Real.exp (-γ) → 0` limit.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16100

/-! ### Logistic Ramp `analyticRamp` -/

/-- Real-analytic logistic ramp function increasing from `0` to `1` around `a` with slope `β`. -/
def analyticRamp (a β u : ℝ) : ℝ := (1 + Real.exp (-(β * (u - a))))⁻¹

/-- Definitional equation for `Papers.«arxiv-2609.16100».analyticRamp`. -/
theorem analyticRamp_def (a β u : ℝ) :
    analyticRamp a β u = (1 + Real.exp (-(β * (u - a))))⁻¹ := by rw [analyticRamp]

/-- Real-analyticity (`ContDiff ℝ ⊤`) of `analyticRamp a β`. -/
theorem contDiff_analyticRamp (a β : ℝ) : ContDiff ℝ ⊤ (analyticRamp a β) := by
  rw [show analyticRamp a β = fun u ↦ (1 + Real.exp (-(β * (u - a))))⁻¹ from
    funext (analyticRamp_def a β)]
  exact (contDiff_const.add ((contDiff_const.mul (contDiff_id.sub contDiff_const)).neg.exp)).inv
    fun _ ↦ (add_pos one_pos (Real.exp_pos _)).ne'

/-- Positivity of `analyticRamp`. -/
theorem analyticRamp_pos (a β u : ℝ) : 0 < analyticRamp a β u := by
  rw [analyticRamp_def]; exact inv_pos.mpr (add_pos one_pos (Real.exp_pos _))

/-- Strict upper bound `analyticRamp a β u < 1`. -/
theorem analyticRamp_lt_one (a β u : ℝ) : analyticRamp a β u < 1 := by
  rw [analyticRamp_def]; exact inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (Real.exp_pos _))

/-- Nonnegativity of `analyticRamp`. -/
theorem analyticRamp_nonneg (a β u : ℝ) : 0 ≤ analyticRamp a β u := (analyticRamp_pos a β u).le

/-- Upper bound `analyticRamp a β u ≤ 1`. -/
theorem analyticRamp_le_one (a β u : ℝ) : analyticRamp a β u ≤ 1 := (analyticRamp_lt_one a β u).le

/-- Lower bound `1 / 2 ≤ analyticRamp a β u` for `0 ≤ β` and `a ≤ u`. -/
theorem half_le_analyticRamp {a β u : ℝ} (hβ : 0 ≤ β) (hu : a ≤ u) :
    (1 / 2 : ℝ) ≤ analyticRamp a β u := by
  rw [analyticRamp_def, one_div]
  have hexp : Real.exp (-(β * (u - a))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hβ (sub_nonneg.mpr hu)))
  exact inv_anti₀ (add_pos one_pos (Real.exp_pos _)) (by linarith)

/-- Derivative of `analyticRamp a β` at `u`. -/
theorem hasDerivAt_analyticRamp (a β u : ℝ) :
    HasDerivAt (analyticRamp a β) (β * analyticRamp a β u * (1 - analyticRamp a β u)) u := by
  have harg : HasDerivAt (fun y ↦ -(β * (y - a))) (-β) u :=
    ((((hasDerivAt_id u).sub_const a).const_mul β).neg).congr_deriv (by ring)
  have hdenom : HasDerivAt (fun y ↦ 1 + Real.exp (-(β * (y - a))))
      (Real.exp (-(β * (u - a))) * (-β)) u :=
    (((hasDerivAt_const u (1 : ℝ)).add harg.exp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (zero_add _)
  have hinv := hdenom.inv (add_pos one_pos (Real.exp_pos _)).ne'
  refine (hinv.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ analyticRamp_def a β y)).congr_deriv ?_
  rw [analyticRamp_def]
  have hd : 1 + Real.exp (-(β * (u - a))) ≠ 0 := (add_pos one_pos (Real.exp_pos _)).ne'
  field_simp; ring

/-- Nonnegativity of `deriv (analyticRamp a β) u` for `0 ≤ β`. -/
theorem deriv_analyticRamp_nonneg {β : ℝ} (hβ : 0 ≤ β) (a u : ℝ) :
    0 ≤ deriv (analyticRamp a β) u := by
  rw [(hasDerivAt_analyticRamp a β u).deriv]
  exact mul_nonneg (mul_nonneg hβ (analyticRamp_nonneg a β u))
    (sub_nonneg.mpr (analyticRamp_le_one a β u))

/-! ### Softplus Convex Ramp `analyticConvexRamp` -/

/-- Real-analytic softplus convex ramp approximating `(u - a)_+` with sharpness `β`. -/
def analyticConvexRamp (a β u : ℝ) : ℝ :=
  (1 / β) * Real.log (1 + Real.exp (β * (u - a)))

/-- Definitional equation for `Papers.«arxiv-2609.16100».analyticConvexRamp`. -/
theorem analyticConvexRamp_def (a β u : ℝ) :
    analyticConvexRamp a β u = (1 / β) * Real.log (1 + Real.exp (β * (u - a))) := by
  rw [analyticConvexRamp]

/-- Real-analyticity (`ContDiff ℝ ⊤`) of `analyticConvexRamp a β`. -/
theorem contDiff_analyticConvexRamp (a β : ℝ) : ContDiff ℝ ⊤ (analyticConvexRamp a β) := by
  rw [show analyticConvexRamp a β =
      fun u ↦ (1 / β) * Real.log (1 + Real.exp (β * (u - a))) from
    funext (analyticConvexRamp_def a β)]
  exact contDiff_const.mul ((contDiff_const.add
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).exp)).log fun _ ↦
      (add_pos one_pos (Real.exp_pos _)).ne')

/-- Nonnegativity of `analyticConvexRamp a β u` for `0 < β`. -/
theorem analyticConvexRamp_nonneg {β : ℝ} (hβ : 0 < β) (a u : ℝ) :
    0 ≤ analyticConvexRamp a β u := by
  rw [analyticConvexRamp_def]
  exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith [Real.exp_pos (β * (u - a))]))

/-- Upper bound `analyticConvexRamp a β u ≤ Real.log 2 / β` when `u ≤ a` and `0 < β`. -/
theorem analyticConvexRamp_le_of_le {a β u : ℝ} (hβ : 0 < β) (hu : u ≤ a) :
    analyticConvexRamp a β u ≤ Real.log 2 / β := by
  rw [analyticConvexRamp_def, one_div_mul_eq_div]
  have hexp : Real.exp (β * (u - a)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ.le (sub_nonpos.mpr hu))
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (add_pos one_pos (Real.exp_pos _)) (by linarith)) hβ.le

/-- Linear growth lower bound `u - a ≤ analyticConvexRamp a β u` when `0 < β`. -/
theorem sub_le_analyticConvexRamp {a β u : ℝ} (hβ : 0 < β) :
    u - a ≤ analyticConvexRamp a β u := by
  rw [analyticConvexRamp_def]
  have hlog : β * (u - a) ≤ Real.log (1 + Real.exp (β * (u - a))) := by
    conv_lhs => rw [← Real.log_exp (β * (u - a))]
    exact Real.log_le_log (Real.exp_pos _) (by linarith)
  calc u - a = (1 / β) * (β * (u - a)) := by field_simp
    _ ≤ (1 / β) * Real.log (1 + Real.exp (β * (u - a))) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)

/-- Derivative of `analyticConvexRamp a β` is `analyticRamp a β` when `β ≠ 0`. -/
theorem hasDerivAt_analyticConvexRamp {a β : ℝ} (hβ : β ≠ 0) (u : ℝ) :
    HasDerivAt (analyticConvexRamp a β) (analyticRamp a β u) u := by
  have harg : HasDerivAt (fun y ↦ β * (y - a)) β u :=
    (((hasDerivAt_id u).sub_const a).const_mul β).congr_deriv (mul_one _)
  have hdenom : HasDerivAt (fun y ↦ 1 + Real.exp (β * (y - a))) (Real.exp (β * (u - a)) * β) u :=
    (((hasDerivAt_const u (1 : ℝ)).add harg.exp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (zero_add _)
  have hlog := (hdenom.log (add_pos one_pos (Real.exp_pos _)).ne').const_mul (1 / β)
  refine (hlog.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ analyticConvexRamp_def a β y)).congr_deriv ?_
  rw [analyticRamp_def, Real.exp_neg]
  have he : Real.exp (β * (u - a)) ≠ 0 := (Real.exp_pos _).ne'
  have hd : 1 + Real.exp (β * (u - a)) ≠ 0 := (add_pos one_pos (Real.exp_pos _)).ne'
  have hd' : 1 + (Real.exp (β * (u - a)))⁻¹ ≠ 0 :=
    (add_pos one_pos (inv_pos.mpr (Real.exp_pos _))).ne'
  field_simp; ring

private lemma snd_fderiv_apply {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}
    (hf : ContDiff ℝ ⊤ f) (g u v : X) :
    fderiv ℝ (fderiv ℝ f) g u v = fderiv ℝ (fun y ↦ fderiv ℝ f y v) g u := by
  have hd := ((hf.contDiffAt (x := g)).fderiv_right (m := (1 : ℕ))
    (by simp)).differentiableAt (by decide)
  exact congr_arg (· u)
    ((ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp g hd.hasFDerivAt).fderiv.symm

/-- Second-partial Hessian comparison for `y ↦ analyticConvexRamp a β (q y)`. -/
theorem secondPartial_comp_analyticConvexRamp_ge {n : ℕ}
    {q : EuclideanSpace ℝ (Fin n) → ℝ} (hq : ContDiff ℝ ⊤ q)
    {a β : ℝ} (hβ : 0 < β) (g : EuclideanSpace ℝ (Fin n)) (u : Fin n → ℝ) :
    analyticRamp a β (q g) *
      (∑ i : Fin n, ∑ j : Fin n, u i * u j *
        fderiv ℝ (fderiv ℝ q) g (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ≤
    ∑ i : Fin n, ∑ j : Fin n, u i * u j *
      fderiv ℝ (fderiv ℝ (fun y ↦ analyticConvexRamp a β (q y))) g
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  let φ := analyticConvexRamp a β
  let φ' := analyticRamp a β
  have hcomp_cd : ContDiff ℝ ⊤ (fun y ↦ φ (q y)) := (contDiff_analyticConvexRamp a β).comp hq
  have hq_diff : ∀ y, DifferentiableAt ℝ q y := fun y ↦ hq.differentiable (by simp) y
  have hφ'_diff : DifferentiableAt ℝ φ' (q g) :=
    (contDiff_analyticRamp a β).differentiable (by simp) (q g)
  have hf1 : ∀ y v, fderiv ℝ (fun z ↦ φ (q z)) y v = φ' (q y) * fderiv ℝ q y v := fun y v ↦ by
    have hd : HasFDerivAt (fun z ↦ φ (q z)) (φ' (q y) • fderiv ℝ q y) y :=
      (hasDerivAt_analyticConvexRamp hβ.ne' (q y)).comp_hasFDerivAt y (hq_diff y).hasFDerivAt
    rw [hd.fderiv]; simp [smul_eq_mul]
  have hf2 : ∀ i j : Fin n,
      fderiv ℝ (fderiv ℝ (fun y ↦ φ (q y))) g
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      deriv φ' (q g) *
        (fderiv ℝ q g (EuclideanSpace.single i 1) * fderiv ℝ q g (EuclideanSpace.single j 1)) +
      φ' (q g) *
        fderiv ℝ (fderiv ℝ q) g (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro i j
    let ei := EuclideanSpace.single i (1 : ℝ); let ej := EuclideanSpace.single j (1 : ℝ)
    rw [snd_fderiv_apply hcomp_cd g ei ej]
    have hd_φ'q := hφ'_diff.hasDerivAt.comp_hasFDerivAt g (hq_diff g).hasFDerivAt
    have hd_qej := (ContinuousLinearMap.apply ℝ ℝ ej).hasFDerivAt.comp g
      (((hq.contDiffAt (x := g)).fderiv_right (m := (1 : ℕ)) (by simp)).differentiableAt
        (by decide)).hasFDerivAt
    rw [((hd_φ'q.mul hd_qej).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ hf1 y ej)).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, Function.comp_apply, smul_eq_mul, ei, ej]
    ring
  dsimp only [φ] at hf2
  simp_rw [hf2, mul_add, Finset.sum_add_distrib]
  rw [show (∑ i : Fin n, ∑ j : Fin n, u i * u j *
      (deriv φ' (q g) *
        (fderiv ℝ q g (EuclideanSpace.single i 1) * fderiv ℝ q g (EuclideanSpace.single j 1)))) =
      deriv φ' (q g) * (∑ i : Fin n, u i * fderiv ℝ q g (EuclideanSpace.single i 1)) ^ 2 from by
      rw [sq, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
    show (∑ i : Fin n, ∑ j : Fin n, u i * u j *
      (φ' (q g) * fderiv ℝ (fderiv ℝ q) g (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1))) =
      φ' (q g) * (∑ i : Fin n, ∑ j : Fin n, u i * u j *
        fderiv ℝ (fderiv ℝ q) g (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
  exact le_add_of_nonneg_left (mul_nonneg (deriv_analyticRamp_nonneg hβ.le a (q g)) (sq_nonneg _))

/-! ### Logistic Cutoff `analyticCutoff` -/

/-- Real-analytic logistic cutoff function decreasing from `1` to `0` around `b₁` with slope
parameter `γ`. -/
def analyticCutoff (b₁ γ u : ℝ) : ℝ := (1 + Real.exp (γ * (u - b₁)))⁻¹

/-- Definitional equation for `Papers.«arxiv-2609.16100».analyticCutoff`. -/
theorem analyticCutoff_def (b₁ γ u : ℝ) :
    analyticCutoff b₁ γ u = (1 + Real.exp (γ * (u - b₁)))⁻¹ := by rw [analyticCutoff]

private lemma analyticCutoff_eq_analyticRamp (b₁ γ : ℝ) :
    analyticCutoff b₁ γ = analyticRamp b₁ (-γ) := by
  ext u; rw [analyticCutoff_def, analyticRamp_def]; ring_nf

/-- Real-analyticity (`ContDiff ℝ ⊤`) of `analyticCutoff b₁ γ`. -/
theorem contDiff_analyticCutoff (b₁ γ : ℝ) : ContDiff ℝ ⊤ (analyticCutoff b₁ γ) := by
  rw [analyticCutoff_eq_analyticRamp]; exact contDiff_analyticRamp b₁ (-γ)

/-- Positivity of `analyticCutoff`. -/
theorem analyticCutoff_pos (b₁ γ u : ℝ) : 0 < analyticCutoff b₁ γ u := by
  rw [analyticCutoff_eq_analyticRamp]; exact analyticRamp_pos b₁ (-γ) u

/-- Strict upper bound `analyticCutoff b₁ γ u < 1`. -/
theorem analyticCutoff_lt_one (b₁ γ u : ℝ) : analyticCutoff b₁ γ u < 1 := by
  rw [analyticCutoff_eq_analyticRamp]; exact analyticRamp_lt_one b₁ (-γ) u

/-- Nonnegativity of `analyticCutoff`. -/
theorem analyticCutoff_nonneg (b₁ γ u : ℝ) : 0 ≤ analyticCutoff b₁ γ u :=
  (analyticCutoff_pos b₁ γ u).le

/-- Upper bound `analyticCutoff b₁ γ u ≤ 1`. -/
theorem analyticCutoff_le_one (b₁ γ u : ℝ) : analyticCutoff b₁ γ u ≤ 1 :=
  (analyticCutoff_lt_one b₁ γ u).le

/-- Exponential upper bound for `analyticCutoff b₁ γ u`. -/
theorem analyticCutoff_le_exp (b₁ γ u : ℝ) :
    analyticCutoff b₁ γ u ≤ Real.exp (-(γ * (u - b₁))) := by
  rw [analyticCutoff_def, Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) (le_add_of_nonneg_left zero_le_one)

/-- Exponential upper bound for `1 - analyticCutoff b₁ γ u`. -/
theorem one_sub_analyticCutoff_le_exp (b₁ γ u : ℝ) :
    1 - analyticCutoff b₁ γ u ≤ Real.exp (-(γ * (b₁ - u))) := by
  rw [analyticCutoff_def]
  have hd : 1 + Real.exp (γ * (u - b₁)) ≠ 0 := (add_pos one_pos (Real.exp_pos _)).ne'
  rw [show 1 - (1 + Real.exp (γ * (u - b₁)))⁻¹ =
      Real.exp (γ * (u - b₁)) / (1 + Real.exp (γ * (u - b₁))) by field_simp; ring]
  refine (div_le_self (Real.exp_pos _).le (le_add_of_nonneg_right (Real.exp_pos _).le)).trans_eq ?_
  congr 1; ring

/-- First derivative of `analyticCutoff b₁ γ` at `u`. -/
theorem hasDerivAt_analyticCutoff (b₁ γ u : ℝ) :
    HasDerivAt (analyticCutoff b₁ γ)
      (-γ * analyticCutoff b₁ γ u * (1 - analyticCutoff b₁ γ u)) u := by
  simpa only [analyticCutoff_eq_analyticRamp] using hasDerivAt_analyticRamp b₁ (-γ) u

/-- Second derivative of `analyticCutoff b₁ γ` at `u`. -/
theorem hasDerivAt_deriv_analyticCutoff (b₁ γ u : ℝ) :
    HasDerivAt (deriv (analyticCutoff b₁ γ))
      (γ ^ 2 * analyticCutoff b₁ γ u * (1 - analyticCutoff b₁ γ u) *
        (1 - 2 * analyticCutoff b₁ γ u)) u := by
  have hc := hasDerivAt_analyticCutoff b₁ γ u
  have hmul := (hc.const_mul (-γ)).mul ((hasDerivAt_const u (1 : ℝ)).sub hc)
  refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
    simp only [Pi.mul_apply, Pi.sub_apply]
    exact (hasDerivAt_analyticCutoff b₁ γ y).deriv)).congr_deriv ?_
  dsimp only [Pi.sub_apply]; ring

/-- Derivative magnitude bound `|deriv (analyticCutoff b₁ γ) u| ≤ γ * analyticCutoff b₁ γ u`. -/
theorem abs_deriv_analyticCutoff_le_mul {γ : ℝ} (hγ : 0 ≤ γ) (b₁ u : ℝ) :
    |deriv (analyticCutoff b₁ γ) u| ≤ γ * analyticCutoff b₁ γ u := by
  rw [(hasDerivAt_analyticCutoff b₁ γ u).deriv]
  have hc0 := analyticCutoff_nonneg b₁ γ u; have hc1 := analyticCutoff_le_one b₁ γ u
  rw [show -γ * analyticCutoff b₁ γ u * (1 - analyticCutoff b₁ γ u) =
      -(γ * analyticCutoff b₁ γ u * (1 - analyticCutoff b₁ γ u)) by ring,
    abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg hγ hc0) (sub_nonneg.mpr hc1))]
  exact mul_le_of_le_one_right (mul_nonneg hγ hc0) (sub_le_self 1 hc0)

/-- Derivative magnitude bound
`|deriv (analyticCutoff b₁ γ) u| ≤ γ * (1 - analyticCutoff b₁ γ u)`. -/
theorem abs_deriv_analyticCutoff_le_one_sub {γ : ℝ} (hγ : 0 ≤ γ) (b₁ u : ℝ) :
    |deriv (analyticCutoff b₁ γ) u| ≤ γ * (1 - analyticCutoff b₁ γ u) := by
  rw [(hasDerivAt_analyticCutoff b₁ γ u).deriv]
  have hc0 := analyticCutoff_nonneg b₁ γ u; have hc1 := analyticCutoff_le_one b₁ γ u
  rw [show -γ * analyticCutoff b₁ γ u * (1 - analyticCutoff b₁ γ u) =
      -(γ * (1 - analyticCutoff b₁ γ u) * analyticCutoff b₁ γ u) by ring,
    abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg hγ (sub_nonneg.mpr hc1)) hc0)]
  exact mul_le_of_le_one_right (mul_nonneg hγ (sub_nonneg.mpr hc1)) hc1

/-- Uniform derivative bound `|deriv (analyticCutoff b₁ γ) u| ≤ γ`. -/
theorem abs_deriv_analyticCutoff_le {γ : ℝ} (hγ : 0 ≤ γ) (b₁ u : ℝ) :
    |deriv (analyticCutoff b₁ γ) u| ≤ γ :=
  (abs_deriv_analyticCutoff_le_mul hγ b₁ u).trans
    (mul_le_of_le_one_right hγ (analyticCutoff_le_one b₁ γ u))

private lemma abs_deriv_deriv_analyticCutoff_le_prod {γ : ℝ} (hγ : 0 ≤ γ) (b₁ u : ℝ) :
    |deriv (deriv (analyticCutoff b₁ γ)) u| ≤
      γ ^ 2 * analyticCutoff b₁ γ u * (1 - analyticCutoff b₁ γ u) := by
  rw [(hasDerivAt_deriv_analyticCutoff b₁ γ u).deriv]
  have hc0 := analyticCutoff_nonneg b₁ γ u; have hc1 := analyticCutoff_le_one b₁ γ u
  have hbase : 0 ≤ γ ^ 2 * analyticCutoff b₁ γ u * (1 - analyticCutoff b₁ γ u) :=
    mul_nonneg (mul_nonneg (pow_nonneg hγ 2) hc0) (sub_nonneg.mpr hc1)
  rw [abs_mul, abs_of_nonneg hbase]
  exact mul_le_of_le_one_right hbase (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Second-derivative magnitude bound
`|deriv (deriv (analyticCutoff b₁ γ)) u| ≤ γ ^ 2 * analyticCutoff b₁ γ u`. -/
theorem abs_deriv_deriv_analyticCutoff_le_mul {γ : ℝ} (hγ : 0 ≤ γ) (b₁ u : ℝ) :
    |deriv (deriv (analyticCutoff b₁ γ)) u| ≤ γ ^ 2 * analyticCutoff b₁ γ u :=
  (abs_deriv_deriv_analyticCutoff_le_prod hγ b₁ u).trans (mul_le_of_le_one_right
    (mul_nonneg (pow_nonneg hγ 2) (analyticCutoff_nonneg b₁ γ u))
    (sub_le_self 1 (analyticCutoff_nonneg b₁ γ u)))

/-- Second-derivative magnitude bound
`|deriv (deriv (analyticCutoff b₁ γ)) u| ≤ γ ^ 2 * (1 - analyticCutoff b₁ γ u)`. -/
theorem abs_deriv_deriv_analyticCutoff_le_one_sub {γ : ℝ} (hγ : 0 ≤ γ) (b₁ u : ℝ) :
    |deriv (deriv (analyticCutoff b₁ γ)) u| ≤ γ ^ 2 * (1 - analyticCutoff b₁ γ u) := by
  have h1 := abs_deriv_deriv_analyticCutoff_le_prod hγ b₁ u
  rw [mul_right_comm] at h1
  exact h1.trans (mul_le_of_le_one_right
    (mul_nonneg (pow_nonneg hγ 2) (sub_nonneg.mpr (analyticCutoff_le_one b₁ γ u)))
    (analyticCutoff_le_one b₁ γ u))

/-- Uniform second-derivative bound `|deriv (deriv (analyticCutoff b₁ γ)) u| ≤ γ ^ 2`. -/
theorem abs_deriv_deriv_analyticCutoff_le {γ : ℝ} (hγ : 0 ≤ γ) (b₁ u : ℝ) :
    |deriv (deriv (analyticCutoff b₁ γ)) u| ≤ γ ^ 2 :=
  (abs_deriv_deriv_analyticCutoff_le_mul hγ b₁ u).trans
    (mul_le_of_le_one_right (pow_nonneg hγ 2) (analyticCutoff_le_one b₁ γ u))

/-! ### Exponential Tail and Decay Helpers -/

open scoped Nat in
/-- Factorial upper bound `t ^ m * Real.exp (-t) ≤ m !` for `0 ≤ t`. -/
theorem pow_mul_exp_neg_le_factorial {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    t ^ m * Real.exp (-t) ≤ (m ! : ℝ) := by
  have hterm : t ^ m / (m ! : ℝ) ≤ Real.exp t :=
    (Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg ht i) (Nat.cast_nonneg (i !)))
      (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans (Real.sum_le_exp_of_nonneg ht (m + 1))
  have hpow : t ^ m ≤ (m ! : ℝ) * Real.exp t :=
    ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp hterm).trans_eq (mul_comm _ _)
  calc t ^ m * Real.exp (-t)
      ≤ ((m ! : ℝ) * Real.exp t) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (m ! : ℝ) := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Tail exponential-times-root bound for `b₁ + 1 ≤ u` when `0 ≤ b₁`, `0 < b`, and `2 ≤ γ`. -/
theorem exp_neg_mul_sqrt_div_le {b₁ b γ u : ℝ} (hb₁ : 0 ≤ b₁) (hb : 0 < b) (hγ : 2 ≤ γ)
    (hu : b₁ + 1 ≤ u) :
    Real.exp (-(γ * (u - b₁))) * √(u / b) ≤ Real.exp (-(γ / 2)) * √((b₁ + 1) / b) := by
  set δ : ℝ := u - (b₁ + 1)
  have hδ : 0 ≤ δ := sub_nonneg.mpr hu
  have hu_le : u ≤ (b₁ + 1) * Real.exp (2 * δ) :=
    (show u ≤ (b₁ + 1) * (1 + δ) by nlinarith).trans (mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (2 * δ)]) (by linarith))
  have hdiv : u / b ≤ Real.exp δ ^ 2 * ((b₁ + 1) / b) := by
    rw [sq, ← Real.exp_add, ← two_mul]
    calc u / b ≤ ((b₁ + 1) * Real.exp (2 * δ)) / b := div_le_div_of_nonneg_right hu_le hb.le
      _ = Real.exp (2 * δ) * ((b₁ + 1) / b) := by ring
  have hsqrt : √(u / b) ≤ Real.exp δ * √((b₁ + 1) / b) := by
    calc √(u / b) ≤ √(Real.exp δ ^ 2 * ((b₁ + 1) / b)) := Real.sqrt_le_sqrt hdiv
      _ = √(Real.exp δ ^ 2) * √((b₁ + 1) / b) := Real.sqrt_mul (sq_nonneg _) _
      _ = Real.exp δ * √((b₁ + 1) / b) := by rw [Real.sqrt_sq (Real.exp_pos _).le]
  have hexp : Real.exp (-(γ * (u - b₁))) ≤ Real.exp (-(γ / 2)) * Real.exp (-δ) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  calc Real.exp (-(γ * (u - b₁))) * √(u / b)
      ≤ (Real.exp (-(γ / 2)) * Real.exp (-δ)) * (Real.exp δ * √((b₁ + 1) / b)) :=
        mul_le_mul hexp hsqrt (Real.sqrt_nonneg _) (by positivity)
    _ = Real.exp (-(γ / 2)) * √((b₁ + 1) / b) := by
        rw [mul_assoc, ← mul_assoc (Real.exp (-δ)), ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, one_mul]

/-- Limit `γ ^ 2 * Real.exp (-γ) → 0` as `γ → ∞`. -/
theorem tendsto_sq_mul_exp_neg :
    Filter.Tendsto (fun γ : ℝ ↦ γ ^ 2 * Real.exp (-γ)) Filter.atTop (nhds 0) :=
  Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2

end Papers.arxiv_2609_16100
