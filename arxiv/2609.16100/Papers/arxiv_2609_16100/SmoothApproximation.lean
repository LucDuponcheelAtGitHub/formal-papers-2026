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

public import PaperLib.Probability.Concentration.MatrixBrascampLieb.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2609_16100.Barrier

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Smooth Global Convex-Barrier Approximation and Exponential-Tilt Curvature

Global $C^\infty$ transition, cutoff, and convex-ramp primitives, matrix power trace Hessian
identities and nonnegativity, the degree-$2N$ Taylor barrier potential with uniform value and
Hessian approximation bounds on $\{\|Y\| \le q\}$ ($q < 1$), the exponential-tilt Bakry--Émery
curvature block split, and Gaussian polynomial integrability.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Topology
open scoped ContDiff Matrix Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2609_16100

private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Section 1: Smooth 1D Transition & Convex Ramp Functions -/

/-- Smooth $C^\infty$ transition function increasing from `0` on `(-∞, a]` to `1` on `[b, ∞)`. -/
def smoothRamp (a b u : ℝ) : ℝ :=
  expNegInvGlue (u - a) / (expNegInvGlue (u - a) + expNegInvGlue (b - u))

/-- Definitional equation for `Papers.«arxiv-2609.16100».smoothRamp`. -/
theorem smoothRamp_def (a b u : ℝ) :
    smoothRamp a b u =
      expNegInvGlue (u - a) / (expNegInvGlue (u - a) + expNegInvGlue (b - u)) := by
  rw [smoothRamp]

private lemma smoothRamp_denom_pos {a b : ℝ} (hab : a < b) (u : ℝ) :
    0 < expNegInvGlue (u - a) + expNegInvGlue (b - u) := by
  rcases lt_or_ge a u with hau | _
  · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos (sub_pos.mpr hau))
      (expNegInvGlue.nonneg _)
  · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _)
      (expNegInvGlue.pos_of_pos (by linarith))

/-- Smoothness (`ContDiff ℝ ∞`) of `smoothRamp a b` when `a < b`. -/
theorem contDiff_smoothRamp {a b : ℝ} (hab : a < b) : ContDiff ℝ ∞ (smoothRamp a b) := by
  rw [show smoothRamp a b = (fun u ↦ expNegInvGlue (u - a)) /
      (fun u ↦ expNegInvGlue (u - a) + expNegInvGlue (b - u)) from funext (smoothRamp_def a b)]
  have h1 : ContDiff ℝ ∞ (fun u ↦ expNegInvGlue (u - a)) :=
    expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun u ↦ expNegInvGlue (b - u)) :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
  exact h1.div (h1.add h2) fun u ↦ (smoothRamp_denom_pos hab u).ne'

/-- Nonnegativity of `smoothRamp`. -/
theorem smoothRamp_nonneg (a b u : ℝ) : 0 ≤ smoothRamp a b u := by
  rw [smoothRamp_def]
  exact div_nonneg (expNegInvGlue.nonneg _)
    (add_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))

/-- Upper bound `smoothRamp a b u ≤ 1`. -/
theorem smoothRamp_le_one (a b u : ℝ) : smoothRamp a b u ≤ 1 := by
  rw [smoothRamp_def]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (expNegInvGlue.nonneg _))
    (add_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))

/-- Vanishing of `smoothRamp a b u` for `u ≤ a`. -/
theorem smoothRamp_eq_zero {a b u : ℝ} (hu : u ≤ a) : smoothRamp a b u = 0 := by
  rw [smoothRamp_def, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hu), zero_div]

/-- Value `smoothRamp a b u = 1` for `b ≤ u` when `a < b`. -/
theorem smoothRamp_eq_one {a b u : ℝ} (hab : a < b) (hu : b ≤ u) : smoothRamp a b u = 1 := by
  rw [smoothRamp_def, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hu), add_zero]
  exact div_self (expNegInvGlue.pos_of_pos (by linarith)).ne'

/-- Monotonicity (nonnegative derivative) of `smoothRamp a b` when `a < b`. -/
theorem deriv_smoothRamp_nonneg {a b : ℝ} (hab : a < b) (u : ℝ) :
    0 ≤ deriv (smoothRamp a b) u := by
  let f : ℝ → ℝ := fun y ↦ expNegInvGlue (y - a)
  let g : ℝ → ℝ := fun y ↦ expNegInvGlue (b - y)
  have hglue : ∀ x, HasDerivAt expNegInvGlue ((x⁻¹) ^ 2 * expNegInvGlue x) x :=
    fun x ↦ by simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
  have hf : HasDerivAt f (((u - a)⁻¹) ^ 2 * f u) u := by
    have h1 := ((hglue (u - a)).comp u ((hasDerivAt_id u).sub_const a)).congr_deriv (mul_one _)
    simpa [f, Function.comp_def] using h1
  have hg : HasDerivAt g (-(((b - u)⁻¹) ^ 2 * g u)) u := by
    have h2 := ((hglue (b - u)).comp u ((hasDerivAt_const u b).sub (hasDerivAt_id u))).congr_deriv
      (show ((b - u)⁻¹) ^ 2 * expNegInvGlue (b - u) * (0 - 1) =
        -(((b - u)⁻¹) ^ 2 * expNegInvGlue (b - u)) by ring)
    simpa [g, Function.comp_def] using h2
  have hhd := (hf.div (hf.add hg) (smoothRamp_denom_pos hab u).ne').congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ smoothRamp_def a b y)
  rw [hhd.deriv]
  dsimp only [Pi.add_apply]
  rw [show ((u - a)⁻¹) ^ 2 * f u * (f u + g u) -
      f u * (((u - a)⁻¹) ^ 2 * f u + -(((b - u)⁻¹) ^ 2 * g u)) =
      ((u - a)⁻¹) ^ 2 * f u * g u + f u * (((b - u)⁻¹) ^ 2 * g u) by ring]
  have hf0 : 0 ≤ f u := expNegInvGlue.nonneg _
  have hg0 : 0 ≤ g u := expNegInvGlue.nonneg _
  positivity

/-- Smooth $C^\infty$ cutoff function decreasing from `1` on `(-∞, a]` to `0` on `[b, ∞)`. -/
def smoothCutoff (a b u : ℝ) : ℝ := 1 - smoothRamp a b u

/-- Definitional equation for `Papers.«arxiv-2609.16100».smoothCutoff`. -/
theorem smoothCutoff_def (a b u : ℝ) : smoothCutoff a b u = 1 - smoothRamp a b u := by
  rw [smoothCutoff]

/-- Smoothness (`ContDiff ℝ ∞`) of `smoothCutoff a b` when `a < b`. -/
theorem contDiff_smoothCutoff {a b : ℝ} (hab : a < b) : ContDiff ℝ ∞ (smoothCutoff a b) := by
  rw [show smoothCutoff a b = fun u ↦ 1 - smoothRamp a b u from funext (smoothCutoff_def a b)]
  exact contDiff_const.sub (contDiff_smoothRamp hab)

/-- Nonnegativity of `smoothCutoff`. -/
theorem smoothCutoff_nonneg (a b u : ℝ) : 0 ≤ smoothCutoff a b u := by
  rw [smoothCutoff_def]; exact sub_nonneg.mpr (smoothRamp_le_one a b u)

/-- Upper bound `smoothCutoff a b u ≤ 1`. -/
theorem smoothCutoff_le_one (a b u : ℝ) : smoothCutoff a b u ≤ 1 := by
  rw [smoothCutoff_def]; exact sub_le_self 1 (smoothRamp_nonneg a b u)

/-- Value `smoothCutoff a b u = 1` for `u ≤ a`. -/
theorem smoothCutoff_eq_one {a b u : ℝ} (hu : u ≤ a) : smoothCutoff a b u = 1 := by
  rw [smoothCutoff_def, smoothRamp_eq_zero hu, sub_zero]

/-- Vanishing of `smoothCutoff a b u` for `b ≤ u` when `a < b`. -/
theorem smoothCutoff_eq_zero {a b u : ℝ} (hab : a < b) (hu : b ≤ u) : smoothCutoff a b u = 0 := by
  rw [smoothCutoff_def, smoothRamp_eq_one hab hu, sub_self]

/-- Smooth $C^\infty$ convex ramp `∫ t in a..u, smoothRamp a b t`. -/
def smoothConvexRamp (a b u : ℝ) : ℝ := ∫ t in a..u, smoothRamp a b t

/-- Definitional equation for `Papers.«arxiv-2609.16100».smoothConvexRamp`. -/
theorem smoothConvexRamp_def (a b u : ℝ) :
    smoothConvexRamp a b u = ∫ t in a..u, smoothRamp a b t := by
  rw [smoothConvexRamp]

/-- Fundamental theorem of calculus for `smoothConvexRamp`. -/
theorem hasDerivAt_smoothConvexRamp {a b : ℝ} (hab : a < b) (u : ℝ) :
    HasDerivAt (smoothConvexRamp a b) (smoothRamp a b u) u := by
  have hc : Continuous (smoothRamp a b) := (contDiff_smoothRamp hab).continuous
  rw [show smoothConvexRamp a b = fun v ↦ ∫ t in a..v, smoothRamp a b t from
    funext (smoothConvexRamp_def a b)]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a u)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-- Smoothness (`ContDiff ℝ ∞`) of `smoothConvexRamp a b` when `a < b`. -/
theorem contDiff_smoothConvexRamp {a b : ℝ} (hab : a < b) :
    ContDiff ℝ ∞ (smoothConvexRamp a b) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_smoothConvexRamp hab u).differentiableAt, ?_⟩
  rw [show deriv (smoothConvexRamp a b) = smoothRamp a b from
    funext fun u ↦ (hasDerivAt_smoothConvexRamp hab u).deriv]
  exact contDiff_smoothRamp hab

/-- Vanishing of `smoothConvexRamp a b u` for `u ≤ a`. -/
theorem smoothConvexRamp_eq_zero {a b u : ℝ} (hu : u ≤ a) : smoothConvexRamp a b u = 0 := by
  have h0 : ∫ t in u..a, smoothRamp a b t = ∫ _t in u..a, (0 : ℝ) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hu] at ht
      exact smoothRamp_eq_zero ht.2
  rw [smoothConvexRamp_def, intervalIntegral.integral_symm, h0,
    intervalIntegral.integral_zero, neg_zero]

/-- Nonnegativity of `smoothConvexRamp`. -/
theorem smoothConvexRamp_nonneg {a b : ℝ} (u : ℝ) : 0 ≤ smoothConvexRamp a b u := by
  rcases le_or_gt u a with hua | hau
  · exact (smoothConvexRamp_eq_zero hua).ge
  · rw [smoothConvexRamp_def]
    exact intervalIntegral.integral_nonneg hau.le fun t _ ↦ smoothRamp_nonneg a b t

/-- Linear growth lower bound `u - b ≤ smoothConvexRamp a b u` for `b ≤ u` when `a < b`. -/
theorem sub_le_smoothConvexRamp {a b u : ℝ} (hab : a < b) (hu : b ≤ u) :
    u - b ≤ smoothConvexRamp a b u := by
  have hc : Continuous (smoothRamp a b) := (contDiff_smoothRamp hab).continuous
  rw [smoothConvexRamp_def, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a b) (hc.intervalIntegrable b u)]
  have h1 : 0 ≤ ∫ t in a..b, smoothRamp a b t :=
    intervalIntegral.integral_nonneg hab.le fun t _ ↦ smoothRamp_nonneg a b t
  have h2 : ∫ t in b..u, smoothRamp a b t = u - b := by
    have h1' : ∫ t in b..u, smoothRamp a b t = ∫ _t in b..u, (1 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le hu] at ht
        exact smoothRamp_eq_one hab ht.1
    rw [h1', intervalIntegral.integral_const, smul_eq_mul, mul_one]
  linarith

/-- Nonnegativity of the second derivative of `smoothConvexRamp a b` when `a < b`. -/
theorem deriv_deriv_smoothConvexRamp_nonneg {a b : ℝ} (hab : a < b) (u : ℝ) :
    0 ≤ deriv (deriv (smoothConvexRamp a b)) u := by
  rw [show deriv (smoothConvexRamp a b) = smoothRamp a b from
    funext fun y ↦ (hasDerivAt_smoothConvexRamp hab y).deriv]
  exact deriv_smoothRamp_nonneg hab u

private lemma snd_fderiv_apply {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ∞ω} {f : X → E}
    (hf : ContDiff ℝ m f) (g u v : X) (hm : 2 ≤ m := by simp) :
    fderiv ℝ (fderiv ℝ f) g u v = fderiv ℝ (fun y ↦ fderiv ℝ f y v) g u := by
  have hd := ((hf.contDiffAt (x := g)).fderiv_right (m := (1 : ℕ))
    (by simpa [one_add_one_eq_two] using hm)).differentiableAt (by decide)
  exact congr_arg (· u)
    ((ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp g hd.hasFDerivAt).fderiv.symm

/-- Second-partial Hessian comparison for `y ↦ smoothConvexRamp a b (q y)`. -/
theorem secondPartial_comp_smoothConvexRamp_ge {n : ℕ}
    {q : EuclideanSpace ℝ (Fin n) → ℝ} (hq : ContDiff ℝ ⊤ q)
    {a b : ℝ} (hab : a < b) (g : EuclideanSpace ℝ (Fin n)) (u : Fin n → ℝ) :
    smoothRamp a b (q g) *
      (∑ i : Fin n, ∑ j : Fin n, u i * u j *
        fderiv ℝ (fderiv ℝ q) g (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ≤
    ∑ i : Fin n, ∑ j : Fin n, u i * u j *
      fderiv ℝ (fderiv ℝ (fun y ↦ smoothConvexRamp a b (q y))) g
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  let φ := smoothConvexRamp a b
  let φ' := smoothRamp a b
  have hcomp_cd : ContDiff ℝ ∞ (fun y ↦ φ (q y)) :=
    (contDiff_smoothConvexRamp hab).comp (hq.of_le le_top)
  have hq_diff : ∀ y, DifferentiableAt ℝ q y := fun y ↦ hq.differentiable (by simp) y
  have hφ'_diff : DifferentiableAt ℝ φ' (q g) :=
    (contDiff_smoothRamp hab).differentiable (by simp) (q g)
  have hf1 : ∀ y v, fderiv ℝ (fun z ↦ φ (q z)) y v = φ' (q y) * fderiv ℝ q y v := fun y v ↦ by
    have hd : HasFDerivAt (fun z ↦ φ (q z)) (φ' (q y) • fderiv ℝ q y) y :=
      (hasDerivAt_smoothConvexRamp hab (q y)).comp_hasFDerivAt y (hq_diff y).hasFDerivAt
    rw [hd.fderiv]
    simp [smul_eq_mul]
  have hf2 : ∀ i j : Fin n,
      fderiv ℝ (fderiv ℝ (fun y ↦ φ (q y))) g
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      deriv φ' (q g) *
        (fderiv ℝ q g (EuclideanSpace.single i 1) * fderiv ℝ q g (EuclideanSpace.single j 1)) +
      φ' (q g) *
        fderiv ℝ (fderiv ℝ q) g (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro i j
    let ei := EuclideanSpace.single i (1 : ℝ)
    let ej := EuclideanSpace.single j (1 : ℝ)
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
  exact le_add_of_nonneg_left (mul_nonneg (deriv_smoothRamp_nonneg hab (q g)) (sq_nonneg _))

/-! ### Section 2: Matrix Power Trace Hessians and Taylor Barrier Potential -/

private def traceCLM (d : ℕ) : Mat d →L[ℝ] ℝ :=
  { toLinearMap := Matrix.traceLinearMap (Fin d) ℝ ℝ,
    cont := LinearMap.continuous_of_finiteDimensional _ }

@[simp]
private lemma traceCLM_apply {d : ℕ} (M : Mat d) : traceCLM d M = M.trace := rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `g ↦ (L g ^ m).trace` for any continuous linear matrix `L`. -/
theorem contDiff_trace_pow_comp {n d : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] Matrix (Fin d) (Fin d) ℝ) (m : ℕ) :
    ContDiff ℝ ⊤ (fun g ↦ (L g ^ m).trace) :=
  (traceCLM d).contDiff.comp (L.contDiff.pow m)

private lemma hasFDerivAt_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {d : ℕ}
    {f₁ f₂ : X → Mat d} {f₁' f₂' : X →L[ℝ] Mat d} {x : X}
    (h₁ : HasFDerivAt f₁ f₁' x) (h₂ : HasFDerivAt f₂ f₂' x) :
    HasFDerivAt (fun y ↦ f₁ y * f₂ y)
      (((ContinuousLinearMap.mul ℝ (Mat d) (f₁ x)).comp f₂') +
        (((ContinuousLinearMap.mul ℝ (Mat d)).flip (f₂ x)).comp f₁')) x := by
  have hb := (ContinuousLinearMap.mul ℝ (Mat d)).isBoundedBilinearMap.hasFDerivAt (f₁ x, f₂ x)
  have hc : HasFDerivAt (fun y ↦ (f₁ y, f₂ y)) (f₁'.prod f₂') x := h₁.prodMk h₂
  refine (hb.comp x hc).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp

private def mulSandCLM {d : ℕ} (A B : Mat d) : Mat d →L[ℝ] Mat d :=
  ((ContinuousLinearMap.mul ℝ (Mat d)).flip B).comp (ContinuousLinearMap.mul ℝ (Mat d) A)

@[simp]
private lemma mulSandCLM_apply {d : ℕ} (A B X : Mat d) : mulSandCLM A B X = A * X * B := rfl

private lemma hasFDerivAt_pow_comp {n d : ℕ} (L : Euc n →L[ℝ] Mat d) (m : ℕ) (y : Euc n) :
    HasFDerivAt (fun z ↦ L z ^ m)
      (∑ p ∈ Finset.range m, (mulSandCLM (L y ^ p) (L y ^ (m - 1 - p))).comp L) y := by
  induction m with
  | zero => simpa using (hasFDerivAt_const (1 : Mat d) y)
  | succ m ihm =>
    have hm := hasFDerivAt_mul ihm L.hasFDerivAt
    simp_rw [← pow_succ] at hm
    refine hm.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.flip_apply, sum_apply, mulSandCLM_apply]
    rw [Finset.sum_mul, Finset.sum_range_succ, add_comm (L y ^ m * L v)]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.mul_one]
    congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_lt : p < m := Finset.mem_range.mp hp
    rw [Matrix.mul_assoc, ← pow_succ, show m - 1 - p + 1 = m - p by omega]

private lemma fderiv_trace_pow_apply {n d : ℕ} (L : Euc n →L[ℝ] Mat d) (m : ℕ) (y v : Euc n) :
    fderiv ℝ (fun z ↦ (L z ^ m).trace) y v = (m : ℝ) * (L y ^ (m - 1) * L v).trace := by
  have hd : HasFDerivAt (fun z ↦ (L z ^ m).trace) _ y :=
    (traceCLM d).hasFDerivAt.comp y (hasFDerivAt_pow_comp L m y)
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, sum_apply, mulSandCLM_apply, traceCLM_apply, map_sum]
  have hterm : ∀ p ∈ Finset.range m, (L y ^ p * L v * L y ^ (m - 1 - p)).trace =
      (L y ^ (m - 1) * L v).trace := fun p hp ↦ by
    have hpm : p ≤ m - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hp)
    rw [Matrix.trace_mul_comm (L y ^ p * L v) (L y ^ (m - 1 - p)),
      ← Matrix.mul_assoc (L y ^ (m - 1 - p)) (L y ^ p) (L v), ← pow_add, Nat.sub_add_cancel hpm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Second partial derivative of `y ↦ (L y ^ (2 * k)).trace` for `1 ≤ k`. -/
theorem secondPartial_trace_pow_eq {n d : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] Matrix (Fin d) (Fin d) ℝ)
    {k : ℕ} (hk : 1 ≤ k) (g : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    fderiv ℝ (fderiv ℝ (fun y ↦ (L y ^ (2 * k)).trace)) g
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
    (2 * k : ℝ) * ∑ r ∈ Finset.range (2 * k - 1),
      (L g ^ r * L (EuclideanSpace.single j 1) * L g ^ (2 * k - 2 - r) *
        L (EuclideanSpace.single i 1)).trace := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let f : Euc n → ℝ := fun y ↦ (L y ^ (2 * (m + 1))).trace
  let ei := EuclideanSpace.single i (1 : ℝ)
  let ej := EuclideanSpace.single j (1 : ℝ)
  have hcd : ContDiff ℝ ⊤ f := contDiff_trace_pow_comp L (2 * (m + 1))
  rw [(hcd.contDiffAt.isSymmSndFDerivAt (by simp)).eq ei ej, snd_fderiv_apply hcd g ej ei]
  have hfirst : ∀ y, fderiv ℝ f y ei = (2 * (m + 1) : ℝ) * (L y ^ (2 * (m + 1) - 1) * L ei).trace :=
    fun y ↦ by simpa [f, ei] using fderiv_trace_pow_apply L (2 * (m + 1)) y ei
  have hd_inner : HasFDerivAt (fun y ↦ (L y ^ (2 * (m + 1) - 1) * L ei).trace)
      ((traceCLM d).comp (((ContinuousLinearMap.mul ℝ (Mat d)).flip (L ei)).comp
        (∑ r ∈ Finset.range (2 * (m + 1) - 1),
          (mulSandCLM (L g ^ r) (L g ^ (2 * (m + 1) - 1 - 1 - r))).comp L))) g :=
    (traceCLM d).hasFDerivAt.comp g
      (((ContinuousLinearMap.mul ℝ (Mat d)).flip (L ei)).hasFDerivAt.comp g
        (hasFDerivAt_pow_comp L (2 * (m + 1) - 1) g))
  rw [((hd_inner.const_mul (2 * (m + 1) : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hfirst)).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    sum_apply, mulSandCLM_apply, traceCLM_apply, smul_eq_mul, map_sum]
  push_cast
  congr 1

/-- Second partial derivative of `y ↦ (L y ^ 2).trace`. -/
theorem secondPartial_trace_sq_eq {n d : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    fderiv ℝ (fderiv ℝ (fun y ↦ (L y ^ 2).trace)) g
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
    2 * (L (EuclideanSpace.single i 1) * L (EuclideanSpace.single j 1)).trace := by
  have h := secondPartial_trace_pow_eq L (k := 1) le_rfl g i j
  norm_num at h
  rw [h, Matrix.trace_mul_comm]

private def doubleGeomH (k : ℕ) (x y : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (2 * k + 1), x ^ r * y ^ (2 * k - r)

private lemma doubleGeomH_succ (k : ℕ) (x y : ℝ) :
    doubleGeomH (k + 1) x y =
      y ^ (2 * k + 2) + x * y ^ (2 * k + 1) + x ^ 2 * doubleGeomH k x y := by
  have hlen : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by ring
  conv_lhs => rw [doubleGeomH, hlen, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, show 2 * (k + 1) = 2 * k + 2 by omega,
    show 2 * k + 2 - 1 = 2 * k + 1 by omega]
  rw [doubleGeomH, Finset.mul_sum, show (∑ r ∈ Finset.range (2 * k + 1),
      x ^ (r + 1 + 1) * y ^ (2 * k + 2 - (r + 1 + 1))) =
      ∑ r ∈ Finset.range (2 * k + 1), x ^ 2 * (x ^ r * y ^ (2 * k - r)) from
      Finset.sum_congr rfl fun r _ ↦ by
        rw [show 2 * k + 2 - (r + 1 + 1) = 2 * k - r by omega]; ring]
  ring

private lemma odd_pow_geom_sum_nonneg (m : ℕ) (x y : ℝ) :
    0 ≤ doubleGeomH m x y := by
  have hmul : (x - y) * doubleGeomH m x y = x ^ (2 * m + 1) - y ^ (2 * m + 1) := by
    induction m with
    | zero => simp [doubleGeomH]
    | succ m ih =>
      rw [doubleGeomH_succ, mul_add, mul_add, mul_left_comm (x - y) (x ^ 2), ih]
      ring
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact nonneg_of_mul_nonpos_right
      (hmul ▸ sub_nonpos.mpr (Odd.strictMono_pow ⟨m, rfl⟩ hxy).le) (sub_neg.mpr hxy)
  · refine Finset.sum_nonneg fun r hr ↦ ?_
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
    exact Even.pow_nonneg ⟨m, two_mul m⟩ x
  · exact nonneg_of_mul_nonneg_right
      (hmul ▸ sub_nonneg.mpr (Odd.strictMono_pow ⟨m, rfl⟩ hyx).le) (sub_pos.mpr hyx)

private lemma isHermitian_linearComb {n d : ℕ}
    {D : Fin n → Mat d} (hD : ∀ i, (D i).IsHermitian) (c : Fin n → ℝ) :
    (∑ i : Fin n, c i • D i).IsHermitian := by
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    star_trivial, (hD _).eq]

private lemma isHermitian_clm_apply {n d : ℕ}
    (L : Euc n →L[ℝ] Mat d) (hD : ∀ i, (L (EuclideanSpace.single i 1)).IsHermitian)
    (g : Euc n) : (L g).IsHermitian := by
  have hg : g = ∑ i : Fin n, g i • EuclideanSpace.single i (1 : ℝ) := by
    have h := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.sum_repr g
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using h.symm
  rw [hg, map_sum]; simp_rw [map_smul]; exact isHermitian_linearComb hD g

private lemma conj_diagonal_pow {d : ℕ} (U : Mat d) (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1)
    (s : Fin d → ℝ) :
    ∀ r : ℕ, (U * Matrix.diagonal s * Uᴴ) ^ r = U * Matrix.diagonal (fun a ↦ s a ^ r) * Uᴴ
  | 0 => by simpa using hU₁.symm
  | r + 1 => by
    rw [pow_succ, conj_diagonal_pow U hU₁ hU₂ s r]
    calc (U * Matrix.diagonal (fun a ↦ s a ^ r) * Uᴴ) * (U * Matrix.diagonal s * Uᴴ)
        = U * Matrix.diagonal (fun a ↦ s a ^ r) * (Uᴴ * U) * Matrix.diagonal s * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun a ↦ s a ^ r) * Matrix.diagonal s) * Uᴴ := by
          rw [hU₂, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun a ↦ s a ^ (r + 1)) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]; congr 2

private lemma sum_quad_trace_mul {n d : ℕ} (D : Fin n → Mat d) (u : Fin n → ℝ) (A B : Mat d) :
    (∑ i : Fin n, ∑ j : Fin n, u i * u j * (A * D i * B * D j).trace) =
      (A * (∑ i : Fin n, u i • D i) * B * (∑ i : Fin n, u i • D i)).trace := by
  rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_sum, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
    Matrix.trace_smul, smul_eq_mul, mul_comm (u j) (u i)]

private lemma sum_quad_trace_mul_swap {n d : ℕ} (D : Fin n → Mat d) (u : Fin n → ℝ) (A B : Mat d) :
    (∑ i : Fin n, ∑ j : Fin n, u i * u j * (A * D j * B * D i).trace) =
      (A * (∑ i : Fin n, u i • D i) * B * (∑ i : Fin n, u i • D i)).trace := by
  rw [Finset.sum_comm, ← sum_quad_trace_mul]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm (u i) (u j)]

private lemma trace_diag_mul_diag_mul {d : ℕ} {U W : Mat d}
    (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1) (hW : W.IsHermitian) (s₁ s₂ : Fin d → ℝ) :
    ((U * Matrix.diagonal s₁ * Uᴴ) * W * (U * Matrix.diagonal s₂ * Uᴴ) * W).trace =
      ∑ a : Fin d, ∑ b : Fin d, s₁ a * s₂ b * (Uᴴ * W * U) a b ^ 2 := by
  set M := Uᴴ * W * U
  have hM_sym : ∀ a b : Fin d, M b a = M a b := fun a b ↦ by
    have hMh : Mᴴ = M := by
      simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hW.eq, Matrix.mul_assoc]
    simpa [Matrix.conjTranspose_apply] using congr_fun₂ hMh a b
  have hWM : Uᴴ * W = M * Uᴴ := by simp only [M, Matrix.mul_assoc, hU₁, Matrix.mul_one]
  have hprod : (U * Matrix.diagonal s₁ * Uᴴ) * W * (U * Matrix.diagonal s₂ * Uᴴ) * W =
      U * ((Matrix.diagonal s₁ * M) * (Matrix.diagonal s₂ * M)) * Uᴴ := by
    calc (U * Matrix.diagonal s₁ * Uᴴ) * W * (U * Matrix.diagonal s₂ * Uᴴ) * W
        = U * Matrix.diagonal s₁ * (Uᴴ * W * U) * Matrix.diagonal s₂ * (Uᴴ * W) := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal s₁ * M * Matrix.diagonal s₂ * (Uᴴ * W) := rfl
      _ = U * Matrix.diagonal s₁ * M * Matrix.diagonal s₂ * (M * Uᴴ) := by rw [hWM]
      _ = U * ((Matrix.diagonal s₁ * M) * (Matrix.diagonal s₂ * M)) * Uᴴ := by
          simp only [Matrix.mul_assoc]
  rw [hprod, Matrix.mul_assoc U, Matrix.trace_mul_comm U,
    Matrix.mul_assoc ((Matrix.diagonal _ * M) * (Matrix.diagonal _ * M)), hU₂, Matrix.mul_one]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    show ∀ i j, (Matrix.diagonal s₁ * M) i j = s₁ i * M i j from fun i j ↦ by
      simp [Matrix.mul_apply, Matrix.diagonal_apply],
    show ∀ i j, (Matrix.diagonal s₂ * M) i j = s₂ i * M i j from fun i j ↦ by
      simp [Matrix.mul_apply, Matrix.diagonal_apply]]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [hM_sym a b]; ring

private lemma sum_quad_range_trace {n d : ℕ} (D : Fin n → Mat d) (u : Fin n → ℝ)
    (m : ℕ) (A B : ℕ → Mat d) :
    (∑ i : Fin n, ∑ j : Fin n, u i * u j *
      ∑ r ∈ Finset.range m, (A r * D j * B r * D i).trace) =
    ∑ r ∈ Finset.range m,
      (A r * (∑ i : Fin n, u i • D i) * B r * (∑ i : Fin n, u i • D i)).trace := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ, mul_add, Finset.sum_add_distrib, ih, sum_quad_trace_mul_swap]

/-- Quadratic-form nonnegativity of the Hessian of `y ↦ (L y ^ (2 * k)).trace` for `1 ≤ k` when
each coordinate direction `L (EuclideanSpace.single i 1)` is Hermitian. -/
theorem secondPartial_trace_pow_quad_nonneg {n d : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] Matrix (Fin d) (Fin d) ℝ)
    (hD : ∀ i, (L (EuclideanSpace.single i 1)).IsHermitian)
    {k : ℕ} (hk : 1 ≤ k) (g : EuclideanSpace ℝ (Fin n)) (u : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, u i * u j *
      fderiv ℝ (fderiv ℝ (fun y ↦ (L y ^ (2 * k)).trace)) g
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  let D : Fin n → Mat d := fun i ↦ L (EuclideanSpace.single i 1)
  let Y : Mat d := L g
  let W : Mat d := ∑ i : Fin n, u i • D i
  have hY : Y.IsHermitian := isHermitian_clm_apply L hD g
  have hW : W.IsHermitian := isHermitian_linearComb hD u
  have hsum_eq :
      (∑ i : Fin n, ∑ j : Fin n, u i * u j *
        fderiv ℝ (fderiv ℝ (fun y ↦ (L y ^ (2 * k)).trace)) g
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      (2 * k : ℝ) * ∑ r ∈ Finset.range (2 * k - 1),
        (Y ^ r * W * Y ^ (2 * k - 2 - r) * W).trace := by
    simp_rw [secondPartial_trace_pow_eq L hk g, mul_left_comm _ (2 * k : ℝ), ← Finset.mul_sum]
    congr 1
    exact sum_quad_range_trace D u (2 * k - 1) (fun r ↦ Y ^ r) (fun r ↦ Y ^ (2 * k - 2 - r))
  rw [hsum_eq]
  refine mul_nonneg (by positivity) ?_
  let Uv := hY.eigenvectorUnitary
  let U : Mat d := Uv
  let x := hY.eigenvalues
  set M := Uᴴ * W * U
  have hU₁ : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp Uv.prop
  have hU₂ : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Uv.prop
  have hY_spec : Y = U * Matrix.diagonal x * Uᴴ := by
    simpa [U, x, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose] using hY.spectral_theorem
  have hterm : ∀ r : ℕ, (Y ^ r * W * Y ^ (2 * k - 2 - r) * W).trace =
      ∑ a : Fin d, ∑ b : Fin d, x a ^ r * x b ^ (2 * k - 2 - r) * M a b ^ 2 := fun r ↦ by
    conv_lhs =>
      rw [hY_spec, conj_diagonal_pow U hU₁ hU₂ x r,
        conj_diagonal_pow U hU₁ hU₂ x (2 * k - 2 - r)]
    exact trace_diag_mul_diag_mul hU₁ hU₂ hW (fun a ↦ x a ^ r) (fun a ↦ x a ^ (2 * k - 2 - r))
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_comm]
  have hswap : (∑ a : Fin d, ∑ r ∈ Finset.range (2 * k - 1), ∑ b : Fin d,
      x a ^ r * x b ^ (2 * k - 2 - r) * M a b ^ 2) =
      ∑ a : Fin d, ∑ b : Fin d,
        (∑ r ∈ Finset.range (2 * k - 1), x a ^ r * x b ^ (2 * k - 2 - r)) * M a b ^ 2 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hswap]
  refine Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_nonneg ?_ (sq_nonneg _)
  rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega]
  simp_rw [show ∀ r, 2 * k - 2 - r = 2 * (k - 1) - r from fun r ↦ by omega]
  exact odd_pow_geom_sum_nonneg (k - 1) (x a) (x b)

/-- Truncated Taylor barrier potential
$V_N(Y) = b\,\mathrm{Tr}(Y^2) + \alpha \sum_{k=2}^N \frac{1}{k}\mathrm{Tr}(Y^{2k})$. -/
def taylorBarrierPotential (N : ℕ) (b α : ℝ) {d : ℕ} (Y : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  b * (Y * Y).trace + α * ∑ k ∈ Finset.Icc 2 N, (1 / (k : ℝ)) * (Y ^ (2 * k)).trace

/-- Definitional equation for `Papers.«arxiv-2609.16100».taylorBarrierPotential`. -/
theorem taylorBarrierPotential_def (N : ℕ) (b α : ℝ) {d : ℕ}
    (Y : Matrix (Fin d) (Fin d) ℝ) :
    taylorBarrierPotential N b α Y =
      b * (Y * Y).trace + α * ∑ k ∈ Finset.Icc 2 N, (1 / (k : ℝ)) * (Y ^ (2 * k)).trace := by
  rw [taylorBarrierPotential]

/-- Smoothness (`ContDiff ℝ ⊤`) of `g ↦ taylorBarrierPotential N b α (L g)`. -/
theorem contDiff_taylorBarrierPotential_comp (N : ℕ) (b α : ℝ) {n d : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] Matrix (Fin d) (Fin d) ℝ) :
    ContDiff ℝ ⊤ (fun g ↦ taylorBarrierPotential N b α (L g)) := by
  have heq : (fun g ↦ taylorBarrierPotential N b α (L g)) = fun g ↦
      b * (L g ^ 2).trace + α * ∑ k ∈ Finset.Icc 2 N, (1 / (k : ℝ)) * (L g ^ (2 * k)).trace := by
    ext g; simp only [taylorBarrierPotential_def, sq]
  rw [heq]
  exact (contDiff_const.mul (contDiff_trace_pow_comp L 2)).add
    (contDiff_const.mul
      (ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_trace_pow_comp L (2 * k))))

/-- Nonnegativity of `taylorBarrierPotential N b α Y` for symmetric `Y` when `0 ≤ b, α`. -/
theorem taylorBarrierPotential_nonneg {N : ℕ} {b α : ℝ} (hb : 0 ≤ b) (hα : 0 ≤ α)
    {d : ℕ} {Y : Matrix (Fin d) (Fin d) ℝ} (hY : Y.IsHermitian) :
    0 ≤ taylorBarrierPotential N b α Y := by
  have htr_even : ∀ m : ℕ, 0 ≤ (Y ^ (2 * m)).trace := fun m ↦ by
    simpa using Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow hY (2 * m) ▸
      Finset.sum_nonneg fun a _ ↦ by
        rw [show 2 * m = m + m by ring]; exact Even.pow_nonneg ⟨m, rfl⟩ (hY.eigenvalues a)
  rw [taylorBarrierPotential_def, ← sq]
  exact add_nonneg (mul_nonneg hb (htr_even 1))
    (mul_nonneg hα (Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (htr_even k)))

private lemma secondPartial_add {n : ℕ} {f₁ f₂ : Euc n → ℝ}
    (hf₁ : ContDiff ℝ ⊤ f₁) (hf₂ : ContDiff ℝ ⊤ f₂) (g ei ej : Euc n) :
    fderiv ℝ (fderiv ℝ (fun y ↦ f₁ y + f₂ y)) g ei ej =
      fderiv ℝ (fderiv ℝ f₁) g ei ej + fderiv ℝ (fderiv ℝ f₂) g ei ej := by
  have hd1 := ((hf₁.contDiffAt (x := g)).fderiv_right (m := (1 : ℕ)) (by simp)).differentiableAt
    (by decide)
  have hd2 := ((hf₂.contDiffAt (x := g)).fderiv_right (m := (1 : ℕ)) (by simp)).differentiableAt
    (by decide)
  have hsum := (hd1.hasFDerivAt.add hd2.hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦
      ((hf₁.differentiable (by simp) y).hasFDerivAt.add
        (hf₂.differentiable (by simp) y).hasFDerivAt).fderiv)
  exact congr_arg (fun φ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ ↦ φ ei ej) hsum.fderiv

private lemma secondPartial_const_mul {n : ℕ} (c : ℝ) {f : Euc n → ℝ}
    (hf : ContDiff ℝ ⊤ f) (g ei ej : Euc n) :
    fderiv ℝ (fderiv ℝ (fun y ↦ c * f y)) g ei ej = c * fderiv ℝ (fderiv ℝ f) g ei ej := by
  have hd := ((hf.contDiffAt (x := g)).fderiv_right (m := (1 : ℕ)) (by simp)).differentiableAt
    (by decide)
  have hmul := (hd.hasFDerivAt.const_smul c).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦
      ((hf.differentiable (by simp) y).hasFDerivAt.const_mul c).fderiv)
  exact congr_arg (fun φ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ ↦ φ ei ej) hmul.fderiv

private lemma secondPartial_finset_sum {n : ℕ} (s : Finset ℕ) (c : ℕ → ℝ)
    (F : ℕ → Euc n → ℝ) (hF : ∀ k, ContDiff ℝ ⊤ (F k)) (g ei ej : Euc n) :
    fderiv ℝ (fderiv ℝ (fun y ↦ ∑ k ∈ s, c k * F k y)) g ei ej =
      ∑ k ∈ s, c k * fderiv ℝ (fderiv ℝ (F k)) g ei ej := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    rw [show (fun y ↦ ∑ m ∈ insert k s, c m * F m y) =
        fun y ↦ c k * F k y + ∑ m ∈ s, c m * F m y from funext fun y ↦ Finset.sum_insert hks,
      secondPartial_add (contDiff_const.mul (hF k))
        (ContDiff.sum fun m _ ↦ contDiff_const.mul (hF m)),
      secondPartial_const_mul (c k) (hF k), ih, Finset.sum_insert hks]

private lemma quadForm_sum_nonneg {n : ℕ} (s : Finset ℕ) (c : ℕ → ℝ) (hc : ∀ k ∈ s, 0 ≤ c k)
    (H : ℕ → Fin n → Fin n → ℝ)
    (hH : ∀ k ∈ s, ∀ u : Fin n → ℝ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, u i * u j * H k i j)
    (u : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, u i * u j * ∑ k ∈ s, c k * H k i j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    simp_rw [Finset.sum_insert hks, mul_add, Finset.sum_add_distrib]
    refine add_nonneg ?_ (ih (fun m hm ↦ hc m (Finset.mem_insert_of_mem hm))
      (fun m hm ↦ hH m (Finset.mem_insert_of_mem hm)))
    have hk_eq : (∑ i : Fin n, ∑ j : Fin n, u i * u j * (c k * H k i j)) =
        c k * ∑ i : Fin n, ∑ j : Fin n, u i * u j * H k i j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hk_eq]
    exact mul_nonneg (hc k (Finset.mem_insert_self k s)) (hH k (Finset.mem_insert_self k s) u)

/-- Quadratic-form nonnegativity of the Hessian of `y ↦ taylorBarrierPotential N b α (L y)`. -/
theorem secondPartial_taylorBarrierPotential_quad_nonneg {N : ℕ} {b α : ℝ}
    (hb : 0 ≤ b) (hα : 0 ≤ α) {n d : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] Matrix (Fin d) (Fin d) ℝ)
    (hD : ∀ i, (L (EuclideanSpace.single i 1)).IsHermitian)
    (g : EuclideanSpace ℝ (Fin n)) (u : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, u i * u j *
      fderiv ℝ (fderiv ℝ (fun y ↦ taylorBarrierPotential N b α (L y))) g
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  let H : ℕ → Fin n → Fin n → ℝ := fun k i j ↦
    fderiv ℝ (fderiv ℝ (fun y ↦ (L y ^ (2 * k)).trace)) g
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hhess : ∀ i j : Fin n,
      fderiv ℝ (fderiv ℝ (fun y ↦ taylorBarrierPotential N b α (L y))) g
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      b * H 1 i j + α * ∑ k ∈ Finset.Icc 2 N, (1 / (k : ℝ)) * H k i j := fun i j ↦ by
    rw [show (fun y ↦ taylorBarrierPotential N b α (L y)) =
        fun y ↦ b * (L y ^ 2).trace +
          α * ∑ k ∈ Finset.Icc 2 N, (1 / (k : ℝ)) * (L y ^ (2 * k)).trace from
        funext fun y ↦ by simp only [taylorBarrierPotential_def, sq],
      secondPartial_add (contDiff_const.mul (contDiff_trace_pow_comp L 2))
        (contDiff_const.mul
          (ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_trace_pow_comp L (2 * k)))),
      secondPartial_const_mul b (contDiff_trace_pow_comp L 2),
      secondPartial_const_mul α
        (ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_trace_pow_comp L (2 * k))),
      secondPartial_finset_sum (Finset.Icc 2 N) (fun k ↦ 1 / (k : ℝ))
        (fun k y ↦ (L y ^ (2 * k)).trace) (fun k ↦ contDiff_trace_pow_comp L (2 * k))]
  simp_rw [hhess, mul_add, Finset.sum_add_distrib]
  have hb_term : (∑ i : Fin n, ∑ j : Fin n, u i * u j * (b * H 1 i j)) =
      b * ∑ i : Fin n, ∑ j : Fin n, u i * u j * H 1 i j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hα_term : (∑ i : Fin n, ∑ j : Fin n, u i * u j *
      (α * ∑ k ∈ Finset.Icc 2 N, (1 / (k : ℝ)) * H k i j)) =
      α * ∑ i : Fin n, ∑ j : Fin n, u i * u j *
        ∑ k ∈ Finset.Icc 2 N, (1 / (k : ℝ)) * H k i j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hb_term, hα_term]
  exact add_nonneg (mul_nonneg hb (secondPartial_trace_pow_quad_nonneg L hD (k := 1) le_rfl g u))
    (mul_nonneg hα (quadForm_sum_nonneg (Finset.Icc 2 N) (fun k ↦ 1 / (k : ℝ))
      (fun _ _ ↦ by positivity) H
      (fun k hk v ↦ secondPartial_trace_pow_quad_nonneg L hD
        (le_trans (by decide) (Finset.mem_Icc.mp hk).1) g v) u))

private lemma scalar_log_taylor_rem_bounds (N : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    0 ≤ -Real.log (1 - u) - ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) * u ^ k ∧
      -Real.log (1 - u) - ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) * u ^ k ≤
        u ^ (N + 1) / (1 - u) := by
  let f : ℝ → ℝ := fun t ↦ -Real.log (1 - t) - ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) * t ^ k
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt f (t ^ N / (1 - t)) t := by
    intro t ht
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hu1
    have h1mt : 0 < 1 - t := sub_pos.mpr ht1
    have hlog := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1mt.ne').neg.congr_deriv
      (show -((0 - 1) / (1 - t)) = 1 / (1 - t) by ring)
    have hpoly : HasDerivAt (fun s ↦ ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) * s ^ k)
        (∑ k ∈ Finset.Icc 1 N, t ^ (k - 1)) t := by
      have hsum : HasDerivAt (∑ k ∈ Finset.Icc 1 N, fun s : ℝ ↦ (1 / (k : ℝ)) * s ^ k)
          (∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) * ((k : ℝ) * t ^ (k - 1))) t :=
        HasDerivAt.sum fun k _ ↦ (hasDerivAt_pow k t).const_mul (1 / (k : ℝ))
      refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        simp)).congr_deriv (Finset.sum_congr rfl fun k hk ↦ ?_)
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
      field_simp
    have hgeom : (∑ k ∈ Finset.Icc 1 N, t ^ (k - 1)) = (1 - t ^ N) / (1 - t) := by
      have hshift : (∑ k ∈ Finset.Icc 1 N, t ^ (k - 1)) = ∑ m ∈ Finset.range N, t ^ m :=
        Finset.sum_bij (fun k _ ↦ k - 1)
          (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
          (fun k₁ hk₁ k₂ hk₂ h ↦ by
            have := (Finset.mem_Icc.mp hk₁).1; have := (Finset.mem_Icc.mp hk₂).1; omega)
          (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hm⟩,
            Nat.add_sub_cancel m 1⟩)
          (fun _ _ ↦ rfl)
      rw [hshift, geom_sum_eq ht1.ne, ← neg_sub 1 (t ^ N), ← neg_sub 1 t, neg_div_neg_eq]
    refine (hlog.sub hpoly).congr_deriv ?_
    rw [hgeom]; field_simp; ring
  have hf0 : f 0 = 0 := by
    simp only [f, sub_zero, Real.log_one, neg_zero, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun k hk ↦ by
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      simp [hk0]
  have hmono : MonotoneOn f (Set.Icc 0 u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (continuousOn_of_forall_continuousAt fun t ht ↦ (hf_deriv t ht).continuousAt)
      (fun t ht ↦ (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht' := interior_subset ht
        rw [(hf_deriv t ht').deriv]
        exact div_nonneg (pow_nonneg ht'.1 N) (sub_pos.mpr (lt_of_le_of_lt ht'.2 hu1)).le
  let g : ℝ → ℝ := fun t ↦ t ^ (N + 1) / (((N : ℝ) + 1) * (1 - u))
  have hg_deriv : ∀ t, HasDerivAt g (t ^ N / (1 - u)) t := fun t ↦
    ((hasDerivAt_pow (N + 1) t).div_const (((N : ℝ) + 1) * (1 - u))).congr_deriv (by
      have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
      have h1mu : 1 - u ≠ 0 := (sub_pos.mpr hu1).ne'
      push_cast; field_simp)
  have hdiff_mono : MonotoneOn (fun t ↦ g t - f t) (Set.Icc 0 u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (continuousOn_of_forall_continuousAt fun t ht ↦
        ((hg_deriv t).sub (hf_deriv t ht)).continuousAt)
      (fun t ht ↦ ((hg_deriv t).sub
        (hf_deriv t (interior_subset ht))).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht' := interior_subset ht
        have hd : HasDerivAt (fun s ↦ g s - f s) (t ^ N / (1 - u) - t ^ N / (1 - t)) t :=
          (hg_deriv t).sub (hf_deriv t ht')
        rw [hd.deriv]
        exact sub_nonneg.mpr (div_le_div_of_nonneg_left (pow_nonneg ht'.1 N) (sub_pos.mpr hu1)
          (sub_le_sub_left ht'.2 1))
  have h0_diff := hdiff_mono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  have hg0 : g 0 = 0 := by simp [g]
  dsimp only at h0_diff
  rw [hf0, hg0, sub_zero] at h0_diff
  have hgu : g u ≤ u ^ (N + 1) / (1 - u) := by
    dsimp only [g]; rw [div_mul_eq_div_div, div_right_comm]
    exact div_le_self (div_nonneg (pow_nonneg hu0 (N + 1)) (sub_pos.mpr hu1).le)
      (le_add_of_nonneg_left (Nat.cast_nonneg N))
  have hlow : 0 ≤ f u := by simpa [hf0] using hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  have hdiff_le : f u ≤ g u := sub_nonneg.mp h0_diff
  exact ⟨hlow, hdiff_le.trans hgu⟩

/-- Value error bounds between `barrierPotential b α Y` and `taylorBarrierPotential N b α Y` on
`{‖Y‖ ≤ q}` (`q < 1`) for symmetric `Y` and `1 ≤ N`. -/
theorem barrierPotential_sub_taylorBarrierPotential_bounds {N : ℕ} (hN : 1 ≤ N)
    {b α q : ℝ} (hα : 0 ≤ α) (hq0 : 0 ≤ q) (hq1 : q < 1)
    {d : ℕ} {Y : Matrix (Fin d) (Fin d) ℝ} (hY : Y.IsHermitian) (hYq : ‖Y‖ ≤ q) :
    0 ≤ barrierPotential b α Y - taylorBarrierPotential N b α Y ∧
      barrierPotential b α Y - taylorBarrierPotential N b α Y ≤
        α * (d : ℝ) * q ^ (2 * N + 2) / (1 - q ^ 2) := by
  have heig : ∀ a : Fin d, |hY.eigenvalues a| ≤ q := fun a ↦
    (abs_eigenvalue_le_l2_opNorm hY a).trans hYq
  have htr2 : (Y * Y).trace = ∑ a : Fin d, hY.eigenvalues a ^ 2 := by
    rw [← sq]; simpa using Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow hY 2
  have hdet : Real.log (1 - Y * Y).det = ∑ a : Fin d, Real.log (1 - hY.eigenvalues a ^ 2) := by
    rw [det_one_sub_sq_eq_prod hY, Real.log_prod fun a _ ↦ by
      have ha := abs_lt.mp ((heig a).trans_lt hq1); nlinarith [ha.1, ha.2]]
  have htr_pow : ∀ k : ℕ, (Y ^ (2 * k)).trace = ∑ a : Fin d, (hY.eigenvalues a ^ 2) ^ k :=
    fun k ↦ by simpa [pow_mul] using Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow hY (2 * k)
  have hdiff_eq : barrierPotential b α Y - taylorBarrierPotential N b α Y =
      α * ∑ a : Fin d, (-Real.log (1 - hY.eigenvalues a ^ 2) -
        ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) * (hY.eigenvalues a ^ 2) ^ k) := by
    rw [barrierPotential_def, taylorBarrierPotential_def, htr2, hdet]
    simp_rw [htr_pow, Finset.mul_sum]; rw [Finset.sum_comm]
    have hsplit : ∀ a : Fin d,
        (∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) * (hY.eigenvalues a ^ 2) ^ k) =
        hY.eigenvalues a ^ 2 +
          ∑ k ∈ Finset.Icc 2 N, (1 / (k : ℝ)) * (hY.eigenvalues a ^ 2) ^ k := fun a ↦ by
      rw [show Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) from by ext k; simp; omega,
        Finset.sum_insert (by simp)]
      simp
    simp only [hsplit]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.mul_sum]
    ring
  rw [hdiff_eq]
  have hq2_lt : q ^ 2 < 1 := by nlinarith
  have hterm : ∀ a : Fin d,
      0 ≤ -Real.log (1 - hY.eigenvalues a ^ 2) -
        ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) * (hY.eigenvalues a ^ 2) ^ k ∧
      -Real.log (1 - hY.eigenvalues a ^ 2) -
        ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) * (hY.eigenvalues a ^ 2) ^ k ≤
        q ^ (2 * N + 2) / (1 - q ^ 2) := fun a ↦ by
    have ha_sq : hY.eigenvalues a ^ 2 ≤ q ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (heig a) 2
    obtain ⟨hl, hu⟩ := scalar_log_taylor_rem_bounds N (sq_nonneg _) (ha_sq.trans_lt hq2_lt)
    refine ⟨hl, hu.trans ?_⟩
    have hpow : (hY.eigenvalues a ^ 2) ^ (N + 1) ≤ q ^ (2 * N + 2) := by
      rw [show q ^ (2 * N + 2) = (q ^ 2) ^ (N + 1) by
        rw [← pow_mul, show 2 * (N + 1) = 2 * N + 2 by ring]]
      exact pow_le_pow_left₀ (sq_nonneg _) ha_sq (N + 1)
    exact div_le_div₀ (pow_nonneg hq0 _) hpow (sub_pos.mpr hq2_lt) (sub_le_sub_left ha_sq 1)
  refine ⟨mul_nonneg hα (Finset.sum_nonneg fun a _ ↦ (hterm a).1), ?_⟩
  calc α * ∑ a : Fin d, (-Real.log (1 - hY.eigenvalues a ^ 2) -
          ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) * (hY.eigenvalues a ^ 2) ^ k)
      ≤ α * ∑ _a : Fin d, q ^ (2 * N + 2) / (1 - q ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ (hterm a).2) hα
    _ = α * (d : ℝ) * q ^ (2 * N + 2) / (1 - q ^ 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma doubleGeomH_abs_le (k : ℕ) {x y q : ℝ} (hx : |x| ≤ q) (hy : |y| ≤ q) :
    |doubleGeomH k x y| ≤ (2 * k + 1 : ℝ) * q ^ (2 * k) := by
  calc |doubleGeomH k x y|
      ≤ ∑ r ∈ Finset.range (2 * k + 1), |x ^ r * y ^ (2 * k - r)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.range (2 * k + 1), q ^ (2 * k) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hr' : r ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [abs_mul, abs_pow, abs_pow]
        have hmul := mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) hx r)
          (pow_le_pow_left₀ (abs_nonneg y) hy (2 * k - r)) (pow_nonneg (abs_nonneg y) _)
          (pow_nonneg ((abs_nonneg x).trans hx) _)
        rwa [← pow_add, Nat.add_sub_cancel' hr'] at hmul
    _ = (2 * k + 1 : ℝ) * q ^ (2 * k) := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma double_geom_rem_id (m : ℕ) (x y : ℝ) :
    (1 + x * y) - (1 - x ^ 2) * (1 - y ^ 2) * ∑ k ∈ Finset.range (m + 1), doubleGeomH k x y =
      doubleGeomH (m + 1) x y - x ^ 2 * y ^ 2 * doubleGeomH m x y := by
  induction m with
  | zero =>
    have h0 : doubleGeomH 0 x y = 1 := by simp [doubleGeomH]
    have h1 : doubleGeomH 1 x y = y ^ 2 + x * y + x ^ 2 := by
      simpa [h0] using doubleGeomH_succ 0 x y
    simp [h0, h1]; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ← sub_sub, ih]
    have h1 := doubleGeomH_succ (m + 1) x y
    have h2 := doubleGeomH_succ m x y
    rw [show y ^ (2 * (m + 1) + 2) = y ^ 2 * y ^ (2 * m + 2) by ring,
      show x * y ^ (2 * (m + 1) + 1) = y ^ 2 * (x * y ^ (2 * m + 1)) by ring] at h1
    linear_combination -h1 + y ^ 2 * h2

private lemma double_geom_rem_le {x y q : ℝ} (hx : |x| ≤ q) (hy : |y| ≤ q)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) (hN : 1 ≤ N) :
    (1 - x)⁻¹ * (1 - y)⁻¹ + (1 + x)⁻¹ * (1 + y)⁻¹ -
      (2 + ∑ k ∈ Finset.Icc 2 N, 2 * ∑ r ∈ Finset.range (2 * k - 1),
        x ^ r * y ^ (2 * k - 2 - r)) ≤
      4 * ((N : ℝ) + 1) * q ^ (2 * N) / (1 - q ^ 2) ^ 2 := by
  have hx1 : |x| < 1 := hx.trans_lt hq1
  have hy1 : |y| < 1 := hy.trans_lt hq1
  have h1mx : 1 - x ≠ 0 := by linarith [(abs_lt.mp hx1).2]
  have h1px : 1 + x ≠ 0 := by linarith [(abs_lt.mp hx1).1]
  have h1my : 1 - y ≠ 0 := by linarith [(abs_lt.mp hy1).2]
  have h1py : 1 + y ≠ 0 := by linarith [(abs_lt.mp hy1).1]
  have hsum_inv : (1 - x)⁻¹ * (1 - y)⁻¹ + (1 + x)⁻¹ * (1 + y)⁻¹ =
      2 * (1 + x * y) / ((1 - x ^ 2) * (1 - y ^ 2)) := by
    rw [← mul_inv, ← mul_inv, inv_eq_one_div, inv_eq_one_div,
      div_add_div _ _ (mul_ne_zero h1mx h1my) (mul_ne_zero h1px h1py)]
    congr 1 <;> ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hT : 2 + ∑ k ∈ Finset.Icc 2 (m + 1), 2 * ∑ r ∈ Finset.range (2 * k - 1),
      x ^ r * y ^ (2 * k - 2 - r) = 2 * ∑ k ∈ Finset.range (m + 1), doubleGeomH k x y := by
    have hsum_shift : (∑ k ∈ Finset.range (m + 1), doubleGeomH k x y) = 1 +
        ∑ k ∈ Finset.Icc 2 (m +
          1), ∑ r ∈ Finset.range (2 * k - 1), x ^ r * y ^ (2 * k - 2 - r) := by
      rw [Finset.sum_range_succ', show doubleGeomH 0 x y = 1 by simp [doubleGeomH], add_comm]
      congr 1
      refine Finset.sum_bij (fun j _ ↦ j + 2)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - 2, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
          by have := (Finset.mem_Icc.mp hk).1; omega⟩)
        (fun j _ ↦ by
          simp only [doubleGeomH, show 2 * (j + 1) + 1 = 2 * (j + 2) - 1 by omega]
          exact Finset.sum_congr rfl fun r _ ↦ by
            rw [show 2 * (j + 1) - r = 2 * (j + 2) - 2 - r by omega])
    rw [hsum_shift, mul_add, mul_one, Finset.mul_sum]
  have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.mp hx1]
  have h1my2 : 0 < 1 - y ^ 2 := by nlinarith [abs_lt.mp hy1]
  have hdenom_pos : 0 < (1 - x ^ 2) * (1 - y ^ 2) := mul_pos h1mx2 h1my2
  have hlhs : (1 - x)⁻¹ * (1 - y)⁻¹ + (1 + x)⁻¹ * (1 + y)⁻¹ -
      (2 + ∑ k ∈ Finset.Icc 2 (m + 1), 2 * ∑ r ∈ Finset.range (2 * k - 1),
        x ^ r * y ^ (2 * k - 2 - r)) =
      2 * (doubleGeomH (m + 1) x y - x ^ 2 * y ^ 2 * doubleGeomH m x y) /
        ((1 - x ^ 2) * (1 - y ^ 2)) := by
    rw [hsum_inv, hT, ← double_geom_rem_id m x y]; field_simp
  have hrem_split : doubleGeomH (m + 1) x y - x ^ 2 * y ^ 2 * doubleGeomH m x y =
      y ^ (2 * m + 2) + x * y ^ (2 * m + 1) + x ^ 2 * (1 - y ^ 2) * doubleGeomH m x y := by
    rw [doubleGeomH_succ]; ring
  have h1 : y ^ (2 * m + 2) ≤ q ^ (2 * m + 2) :=
    (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg y) hy _)
  have h2 : x * y ^ (2 * m + 1) ≤ q ^ (2 * m + 2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_pow]
    calc |x| * |y| ^ (2 * m + 1)
        ≤ q * q ^ (2 * m + 1) :=
          mul_le_mul hx (pow_le_pow_left₀ (abs_nonneg y) hy _) (by positivity) hq0
      _ = q ^ (2 * m + 2) := by rw [← pow_succ']
  have h3 : x ^ 2 * (1 - y ^ 2) * doubleGeomH m x y ≤ (2 * m + 1 : ℝ) * q ^ (2 * m + 2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos h1my2]
    calc |x| ^ 2 * (1 - y ^ 2) * |doubleGeomH m x y|
        ≤ q ^ 2 * 1 * ((2 * m + 1 : ℝ) * q ^ (2 * m)) :=
          mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) hx 2)
            (sub_le_self 1 (sq_nonneg y)) h1my2.le (by positivity))
            (doubleGeomH_abs_le m hx hy) (abs_nonneg _) (by positivity)
      _ = (2 * m + 1 : ℝ) * q ^ (2 * m + 2) := by rw [mul_one, mul_left_comm, ← pow_add, add_comm 2]
  have hq_nonneg : 0 ≤ q ^ (2 * m + 2) := pow_nonneg hq0 _
  have hnum_le : 2 * (doubleGeomH (m + 1) x y - x ^ 2 * y ^ 2 * doubleGeomH m x y) ≤
      4 * (((m + 1 : ℕ) : ℝ) + 1) * q ^ (2 * (m + 1)) := by
    rw [hrem_split, show 2 * (m + 1) = 2 * m + 2 by ring]
    push_cast
    nlinarith
  have h1mq2 : 0 < 1 - q ^ 2 := by nlinarith
  have hdenom_ge : (1 - q ^ 2) ^ 2 ≤ (1 - x ^ 2) * (1 - y ^ 2) := by
    rw [sq]
    exact mul_le_mul (by rw [← sq_abs x]; nlinarith [abs_nonneg x])
      (by rw [← sq_abs y]; nlinarith [abs_nonneg y]) h1mq2.le h1mx2.le
  rw [hlhs]
  exact div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos h1mq2) hdenom_ge

private lemma rescaledCLM_eq_smul (r : ℝ) {n d : ℕ} (A : Fin n → Mat d) (t : ℝ) :
    let L : Euc n →L[ℝ] Mat d := ∑ k : Fin n, (EuclideanSpace.proj k).smulRight ((t / r) • A k)
    ∀ y, t • rescaledMatrix r A y = L y := by
  intro L y
  rw [rescaledMatrix_def, smul_smul, mul_one_div, Finset.smul_sum]
  simp only [L, sum_apply, ContinuousLinearMap.smulRight_apply]
  exact Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _

private def entryProjCLM {d : ℕ} (i j : Fin d) : Mat d →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact Matrix.norm_apply_le_l2_opNorm M i j

private lemma contDiff_det_matrix (d : ℕ) : ContDiff ℝ ⊤ (Matrix.det : Mat d → ℝ) := by
  have hdet : (Matrix.det : Mat d → ℝ) = fun M ↦ ∑ σ : Equiv.Perm (Fin d),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, entryProjCLM (σ i) i M := by
    ext M; simp only [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      rw [Units.smul_def, zsmul_eq_mul]; rfl
  rw [hdet]; fun_prop

private lemma hasFDerivAt_one_sub_inv_clm {n d : ℕ} (L : Euc n →L[ℝ] Mat d)
    (hL_herm : ∀ y, (L y).IsHermitian) {g : Euc n} (hg : ‖L g‖ < 1) :
    HasFDerivAt (fun y ↦ (1 - L y)⁻¹) ((mulSandCLM (1 - L g)⁻¹ (1 - L g)⁻¹).comp L) g := by
  let Ω : Set (Euc n) := {y | ‖L y‖ < 1}
  have hΩ : IsOpen Ω := isOpen_lt L.continuous.norm continuous_const
  have hunit_det : ∀ y ∈ Ω, IsUnit (1 - L y).det := fun y hy ↦
    isUnit_iff_ne_zero.mpr (posDef_one_sub_of_norm_lt_one (hL_herm y) hy).1.det_pos.ne'
  have hunit : ∀ y ∈ Ω, IsUnit (1 - L y) := fun y hy ↦
    (Matrix.isUnit_iff_isUnit_det (1 - L y)).mpr (hunit_det y hy)
  have h1mL : ∀ y, HasFDerivAt (fun z ↦ (1 : Mat d) - L z) (-L) y := fun y ↦
    ((hasFDerivAt_const (1 : Mat d) y).sub L.hasFDerivAt).congr_fderiv (by ext; simp)
  have hdiff : DifferentiableAt ℝ (fun y ↦ (1 - L y)⁻¹) g := by
    have hi := (h1mL g).differentiableAt.inverse (hunit g hg)
    simpa only [← Matrix.nonsing_inv_eq_ringInverse] using hi
  have hev : (fun y ↦ (1 - L y) * (1 - L y)⁻¹) =ᶠ[𝓝 g] fun _ ↦ (1 : Mat d) :=
    Filter.Eventually.mono (hΩ.mem_nhds hg) fun y hy ↦ Matrix.mul_nonsing_inv _ (hunit_det y hy)
  have h0 := ((hasFDerivAt_mul (h1mL g) hdiff.hasFDerivAt).congr_of_eventuallyEq
    hev.symm).unique (hasFDerivAt_const (1 : Mat d) g)
  refine hdiff.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have h0v := congr_arg (fun φ : Euc n →L[ℝ] Mat d ↦ φ v) h0
  simp only [add_apply, neg_apply, zero_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply, Matrix.neg_mul] at h0v
  have heq : (1 - L g) * fderiv ℝ (fun y ↦ (1 - L y)⁻¹) g v = L v * (1 - L g)⁻¹ :=
    eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0v)
  simp only [ContinuousLinearMap.comp_apply, mulSandCLM_apply]
  calc fderiv ℝ (fun y ↦ (1 - L y)⁻¹) g v
      = ((1 - L g)⁻¹ * (1 - L g)) * fderiv ℝ (fun y ↦ (1 - L y)⁻¹) g v := by
        rw [Matrix.nonsing_inv_mul _ (hunit_det g hg), Matrix.one_mul]
    _ = (1 - L g)⁻¹ * ((1 - L g) * fderiv ℝ (fun y ↦ (1 - L y)⁻¹) g v) := Matrix.mul_assoc _ _ _
    _ = (1 - L g)⁻¹ * L v * (1 - L g)⁻¹ := by rw [heq, Matrix.mul_assoc]

private lemma pot_partials_clm (b α : ℝ) {n d : ℕ} (L : Euc n →L[ℝ] Mat d)
    (hL_herm : ∀ y, (L y).IsHermitian) {g : Euc n} (hg : ‖L g‖ < 1) (i j : Fin n) :
    let ei := EuclideanSpace.single i (1 : ℝ)
    let ej := EuclideanSpace.single j (1 : ℝ)
    let Y := L g
    fderiv ℝ (fderiv ℝ (fun y ↦ barrierPotential b α (L y))) g ei ej =
      2 * b * (L ei * L ej).trace +
        α * (((1 - Y)⁻¹ * L ei * (1 - Y)⁻¹ * L ej).trace +
          ((1 + Y)⁻¹ * L ei * (1 + Y)⁻¹ * L ej).trace - 2 * (L ei * L ej).trace) := by
  intro ei ej Y
  let Ω : Set (Euc n) := {y | ‖L y‖ < 1}
  have hΩ : IsOpen Ω := isOpen_lt L.continuous.norm continuous_const
  have hdet_cd : ContDiff ℝ ⊤ (fun z : Euc n ↦ (1 - L z * L z).det) :=
    (contDiff_det_matrix d).comp (contDiff_const.sub (by simpa [sq] using L.contDiff.pow 2))
  have hpot_cd : ContDiffOn ℝ ⊤ (fun z ↦ barrierPotential b α (L z)) Ω := by
    have heq : (fun z ↦ barrierPotential b α (L z)) =
        fun z ↦ (b - α) * (L z ^ 2).trace - α * Real.log (1 - L z * L z).det := by
      ext z; simp only [barrierPotential_def, sq]
    rw [heq]
    exact (contDiffOn_const.mul (contDiff_trace_pow_comp L 2).contDiffOn).sub
      (contDiffOn_const.mul (hdet_cd.contDiffOn.log fun z hz ↦
        (posDef_one_sub_of_norm_lt_one (hL_herm z) hz).2.2.2.ne'))
  have hf1 : ∀ y ∈ Ω, fderiv ℝ (fun z ↦ barrierPotential b α (L z)) y ej =
      (b - α) * (2 * (L y * L ej).trace) +
        α * ((1 - L y)⁻¹ * L ej).trace - α * ((1 + L y)⁻¹ * L ej).trace := by
    intro y hy
    have hpath : HasDerivAt (fun s : ℝ ↦ y + s • ej) ej 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const ej |>.const_add y
    obtain ⟨hm, hp, _, _⟩ := posDef_one_sub_of_norm_lt_one (hL_herm y) hy
    have hdiff_pot : DifferentiableAt ℝ (fun z ↦ barrierPotential b α (L z)) y :=
      (hpot_cd.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by decide)
    have hd1 : HasDerivAt (fun s : ℝ ↦ barrierPotential b α (L (y + s • ej)))
        (fderiv ℝ (fun z ↦ barrierPotential b α (L z)) y ej) 0 := by
      have hf : HasFDerivAt (fun z ↦ barrierPotential b α (L z))
          (fderiv ℝ (fun z ↦ barrierPotential b α (L z)) y) (y + (0 : ℝ) • ej) := by
        simpa using hdiff_pot.hasFDerivAt
      exact (hf.comp_hasDerivAt 0 hpath).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hsq_d : HasDerivAt (fun s : ℝ ↦ ((L y + s • L ej) * (L y + s • L ej)).trace)
        (2 * (L y * L ej).trace) 0 := by
      rw [show (fun s : ℝ ↦ ((L y + s • L ej) * (L y + s • L ej)).trace) = fun s ↦
          (L y * L y).trace + s * (2 * (L y * L ej).trace) + s ^ 2 * (L ej * L ej).trace from
          funext fun s ↦ by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.trace_add, Matrix.trace_smul, Matrix.trace_mul_comm (L ej) (L y), smul_eq_mul]
            ring]
      exact ((((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _).add
        (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const _)).congr_deriv (by norm_num)
    have hd2 : HasDerivAt (fun s : ℝ ↦ barrierPotential b α (L (y + s • ej))) _ 0 :=
      (((hsq_d.const_mul (b - α)).sub
        ((Matrix.hasDerivAt_log_det_add_smul hm (-L ej)).const_mul α)).sub
        ((Matrix.hasDerivAt_log_det_add_smul hp (L ej)).const_mul α)).congr_of_eventuallyEq (by
          filter_upwards [(hΩ.preimage (by fun_prop : Continuous fun s : ℝ ↦ y + s • ej)).mem_nhds
            (by simpa using hy)] with s hs
          obtain ⟨h1m, h1p, _, _⟩ := posDef_one_sub_of_norm_lt_one (hL_herm (y + s • ej)) hs
          dsimp only [Pi.sub_apply]
          rw [barrierPotential_def, show 1 - L (y + s • ej) * L (y + s • ej) =
              (1 - L (y + s • ej)) * (1 + L (y + s • ej)) by noncomm_ring,
            Matrix.det_mul, Real.log_mul h1m.det_pos.ne' h1p.det_pos.ne', map_add, map_smul,
            show 1 - (L y + s • L ej) = (1 - L y) + s • (-L ej) by module,
            show 1 + (L y + s • L ej) = (1 + L y) + s • L ej by module]
          ring)
    rw [hd1.unique hd2, Matrix.mul_neg, Matrix.trace_neg]; ring
  have hd_sub := hasFDerivAt_one_sub_inv_clm L hL_herm hg
  have hd_add : HasFDerivAt (fun y ↦ (1 + L y)⁻¹)
      ((mulSandCLM (1 + Y)⁻¹ (1 + Y)⁻¹).comp (-L)) g := by
    have h1 := hasFDerivAt_one_sub_inv_clm (-L) (fun y ↦ by
      simp only [neg_apply, Matrix.IsHermitian, Matrix.conjTranspose_neg, (hL_herm y).eq])
      (by simpa using hg)
    convert h1 using 2
    · ext y; simp [sub_neg_eq_add]
    · ext v; simp [Y, mulSandCLM_apply, sub_neg_eq_add]
  have hd_full : HasFDerivAt (fun y ↦ fderiv ℝ (fun z ↦ barrierPotential b α (L z)) y ej) _ g :=
    (((((traceCLM d).hasFDerivAt.comp g
      (((ContinuousLinearMap.mul ℝ (Mat d)).flip (L ej)).hasFDerivAt.comp g
        L.hasFDerivAt)).const_mul 2).const_mul (b - α)).add
      (((traceCLM d).hasFDerivAt.comp g
        (((ContinuousLinearMap.mul ℝ (Mat d)).flip (L ej)).hasFDerivAt.comp g hd_sub)).const_mul
          α)).sub
      (((traceCLM d).hasFDerivAt.comp g
        (((ContinuousLinearMap.mul ℝ (Mat d)).flip (L ej)).hasFDerivAt.comp g hd_add)).const_mul α)
      |>.congr_of_eventuallyEq (Filter.Eventually.mono (hΩ.mem_nhds hg) fun y hy ↦ hf1 y hy)
  have hsnd : fderiv ℝ (fderiv ℝ (fun z ↦ barrierPotential b α (L z))) g ei ej =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ barrierPotential b α (L z)) y ej) g ei := by
    have hd := ((hpot_cd.contDiffAt (hΩ.mem_nhds hg)).fderiv_right (m := (1 : ℕ))
      (by simp)).differentiableAt (by decide)
    exact congr_arg (· ei)
      ((ContinuousLinearMap.apply ℝ ℝ ej).hasFDerivAt.comp g hd.hasFDerivAt).fderiv.symm
  rw [hsnd, hd_full.fderiv]
  simp only [sub_apply, add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', mulSandCLM_apply,
    traceCLM_apply, smul_eq_mul, Y, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg]
  ring

private lemma secondPartial_taylorBarrierPotential_eq {N : ℕ} (b α : ℝ) {n d : ℕ}
    (L : Euc n →L[ℝ] Mat d) (g : Euc n) (i j : Fin n) :
    let ei := EuclideanSpace.single i (1 : ℝ)
    let ej := EuclideanSpace.single j (1 : ℝ)
    fderiv ℝ (fderiv ℝ (fun y ↦ taylorBarrierPotential N b α (L y))) g ei ej =
      2 * b * (L ei * L ej).trace +
        α * ∑ k ∈ Finset.Icc 2 N, 2 * ∑ r ∈ Finset.range (2 * k - 1),
          (L g ^ r * L ej * L g ^ (2 * k - 2 - r) * L ei).trace := by
  intro ei ej
  rw [show (fun y ↦ taylorBarrierPotential N b α (L y)) =
      fun y ↦ b * (L y ^ 2).trace +
        α * ∑ k ∈ Finset.Icc 2 N, (1 / (k : ℝ)) * (L y ^ (2 * k)).trace from
      funext fun y ↦ by simp only [taylorBarrierPotential_def, sq],
    secondPartial_add (contDiff_const.mul (contDiff_trace_pow_comp L 2))
      (contDiff_const.mul
        (ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_trace_pow_comp L (2 * k)))),
    secondPartial_const_mul b (contDiff_trace_pow_comp L 2),
    secondPartial_const_mul α
      (ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_trace_pow_comp L (2 * k))),
    secondPartial_trace_sq_eq L g i j,
    secondPartial_finset_sum (Finset.Icc 2 N) (fun k ↦ 1 / (k : ℝ))
      (fun k y ↦ (L y ^ (2 * k)).trace) (fun k ↦ contDiff_trace_pow_comp L (2 * k)) g ei ej]
  congr 1
  · ring
  · congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := le_trans (by decide) (Finset.mem_Icc.mp hk).1
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [ei, ej]
    rw [secondPartial_trace_pow_eq L hk1 g i j]; field_simp

private lemma sum_quad_finset_trace {n d : ℕ} (D : Fin n → Mat d) (u : Fin n → ℝ)
    (s : Finset ℕ) (Y : Mat d) :
    (∑ i : Fin n, ∑ j : Fin n, u i * u j * ∑ k ∈ s, 2 *
      ∑ r ∈ Finset.range (2 * k - 1), (Y ^ r * D j * Y ^ (2 * k - 2 - r) * D i).trace) =
    ∑ k ∈ s, 2 * ∑ r ∈ Finset.range (2 * k - 1),
      (Y ^ r * (∑ i : Fin n, u i • D i) * Y ^ (2 * k - 2 -
        r) * (∑ i : Fin n, u i • D i)).trace := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    simp_rw [Finset.sum_insert hks, mul_add, Finset.sum_add_distrib, ih]
    congr 1
    have h2 : (∑ i : Fin n, ∑ j : Fin n, u i * u j * (2 *
        ∑ r ∈ Finset.range (2 * k - 1), (Y ^ r * D j * Y ^ (2 * k - 2 - r) * D i).trace)) =
        2 * ∑ i : Fin n, ∑ j : Fin n, u i * u j *
          ∑ r ∈ Finset.range (2 * k - 1), (Y ^ r * D j * Y ^ (2 * k - 2 - r) * D i).trace := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h2, sum_quad_range_trace]

private lemma conj_diagonal_inv {d : ℕ} (U : Mat d) (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1)
    (c : Fin d → ℝ) (hc : ∀ a, c a ≠ 0) :
    (U * Matrix.diagonal c * Uᴴ)⁻¹ = U * Matrix.diagonal (fun a ↦ (c a)⁻¹) * Uᴴ := by
  refine Matrix.inv_eq_right_inv ?_
  calc (U * Matrix.diagonal c * Uᴴ) * (U * Matrix.diagonal (fun a ↦ (c a)⁻¹) * Uᴴ)
      = U * Matrix.diagonal c * (Uᴴ * U) * Matrix.diagonal (fun a ↦ (c a)⁻¹) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal c * Matrix.diagonal (fun a ↦ (c a)⁻¹)) * Uᴴ := by
        rw [hU₂, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        have hd1 : Matrix.diagonal (fun a ↦ c a * (c a)⁻¹) = (1 : Mat d) := by
          convert Matrix.diagonal_one using 2; ext a; exact mul_inv_cancel₀ (hc a)
        rw [hd1, Matrix.mul_one, hU₁]

private lemma sum_finset_sum_sq {d : ℕ} (s : Finset ℕ) (f : ℕ → Fin d → Fin d → ℝ) (M : Mat d) :
    (∑ k ∈ s, ∑ a : Fin d, ∑ b : Fin d, f k a b * M a b ^ 2) =
      ∑ a : Fin d, ∑ b : Fin d, (∑ k ∈ s, f k a b) * M a b ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih => simp_rw [Finset.sum_insert hks, add_mul, Finset.sum_add_distrib, ih]

/-- Hessian approximation bound between `barrierPotential` and `taylorBarrierPotential N` along
`y ↦ t • rescaledMatrix r A y` on `{‖t • rescaledMatrix r A g‖ ≤ q}` (`q < 1`) for `1 ≤ N`. -/
theorem barrierPotential_sub_taylorBarrierPotential_hessian_le {N : ℕ} (hN : 1 ≤ N)
    {b α r t q : ℝ} (hα : 0 ≤ α) (hq0 : 0 ≤ q) (hq1 : q < 1)
    {n d : ℕ} {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i, (A i).IsHermitian)
    {g : EuclideanSpace ℝ (Fin n)} (hg : ‖t • rescaledMatrix r A g‖ ≤ q) (u : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, u i * u j *
      (fderiv ℝ (fderiv ℝ (fun y ↦ barrierPotential b α (t • rescaledMatrix r A y))) g
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
       fderiv ℝ (fderiv ℝ (fun y ↦ taylorBarrierPotential N b α (t • rescaledMatrix r A y))) g
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ≤
    α * (4 * ((N : ℝ) + 1) * q ^ (2 * N) / (1 - q ^ 2) ^ 2) *
      (∑ i : Fin n, ∑ j : Fin n, u i * u j * (((t / r) • A i) * ((t / r) • A j)).trace) := by
  let L : Euc n →L[ℝ] Mat d := ∑ k : Fin n, (EuclideanSpace.proj k).smulRight ((t / r) • A k)
  let D : Fin n → Mat d := fun k ↦ (t / r) • A k
  have hL_eq : ∀ y, t • rescaledMatrix r A y = L y := rescaledCLM_eq_smul r A t
  have hL_single : ∀ k : Fin n, L (EuclideanSpace.single k 1) = D k := fun k ↦ by
    simp [L, D, ContinuousLinearMap.smulRight_apply]
  have hD_herm : ∀ k, (D k).IsHermitian := fun k ↦ by
    simp only [D, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, (hA k).eq]
  have hL_herm : ∀ y, (L y).IsHermitian := fun y ↦
    isHermitian_clm_apply L (fun k ↦ by rw [hL_single]; exact hD_herm k) y
  let Y : Mat d := L g
  have hY : Y.IsHermitian := hL_herm g
  have hYq : ‖Y‖ ≤ q := by simpa [Y, hL_eq] using hg
  have hY1 : ‖Y‖ < 1 := hYq.trans_lt hq1
  simp_rw [hL_eq, pot_partials_clm b α L hL_herm hY1,
    secondPartial_taylorBarrierPotential_eq b α L g, hL_single]
  let W : Mat d := ∑ i : Fin n, u i • D i
  have hW : W.IsHermitian := isHermitian_linearComb hD_herm u
  have hdiff_ij : ∀ i j : Fin n,
      u i * u j *
        ((2 * b * (D i * D j).trace + α * (((1 - Y)⁻¹ * D i * (1 - Y)⁻¹ * D j).trace +
          ((1 + Y)⁻¹ * D i * (1 + Y)⁻¹ * D j).trace - 2 * (D i * D j).trace)) -
         (2 * b * (D i * D j).trace + α * ∑ k ∈ Finset.Icc 2 N, 2 *
          ∑ r ∈ Finset.range (2 * k - 1), (Y ^ r * D j * Y ^ (2 * k - 2 - r) * D i).trace)) =
      α * (u i * u j * ((1 - Y)⁻¹ * D i * (1 - Y)⁻¹ * D j).trace +
        u i * u j * ((1 + Y)⁻¹ * D i * (1 + Y)⁻¹ * D j).trace -
        2 * (u i * u j * (D i * D j).trace) -
        u i * u j * ∑ k ∈ Finset.Icc 2 N, 2 * ∑ r ∈ Finset.range (2 * k - 1),
          (Y ^ r * D j * Y ^ (2 * k - 2 - r) * D i).trace) := fun i j ↦ by ring
  dsimp only [Y] at hdiff_ij
  have hfactor : ∀ (f : Fin n → Fin n → ℝ),
      (∑ i : Fin n, ∑ j : Fin n, α * f i j) = α * ∑ i : Fin n, ∑ j : Fin n, f i j :=
    fun f ↦ by simp only [← Finset.mul_sum]
  simp_rw [hdiff_ij]
  rw [hfactor]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1_sum : (∑ i : Fin n, ∑ j : Fin n, u i * u j * (D i * D j).trace) = (W * W).trace := by
    simpa using sum_quad_trace_mul D u 1 1
  have h2_sum : (∑ i : Fin n, ∑ j : Fin n, 2 * (u i * u j * (D i * D j).trace)) =
      2 * (W * W).trace := by
    rw [← h1_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  rw [sum_quad_trace_mul D u (1 - Y)⁻¹ (1 - Y)⁻¹, sum_quad_trace_mul D u (1 + Y)⁻¹ (1 + Y)⁻¹,
    h2_sum, sum_quad_finset_trace D u (Finset.Icc 2 N) Y]
  let Uv := hY.eigenvectorUnitary
  let U : Mat d := Uv
  let x := hY.eigenvalues
  set M := Uᴴ * W * U
  have hU₁ : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp Uv.prop
  have hU₂ : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Uv.prop
  have hY_spec : Y = U * Matrix.diagonal x * Uᴴ := by
    simpa [U, x, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose] using hY.spectral_theorem
  have hx_le : ∀ a : Fin d, |x a| ≤ q := fun a ↦ (abs_eigenvalue_le_l2_opNorm hY a).trans hYq
  have h1mY : (1 - Y)⁻¹ = U * Matrix.diagonal (fun a ↦ (1 - x a)⁻¹) * Uᴴ := by
    have hsub : 1 - Y = U * Matrix.diagonal (fun a ↦ 1 - x a) * Uᴴ := by
      simpa [U, x, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        Matrix.IsHermitian.one_sub_smul_eq_conjStarAlgAut_diagonal hY 1
    rw [hsub]
    exact conj_diagonal_inv U hU₁ hU₂ _ fun a ↦ by
      have ha := abs_lt.mp ((hx_le a).trans_lt hq1); linarith
  have h1pY : (1 + Y)⁻¹ = U * Matrix.diagonal (fun a ↦ (1 + x a)⁻¹) * Uᴴ := by
    have hadd : 1 + Y = U * Matrix.diagonal (fun a ↦ 1 + x a) * Uᴴ := by
      simpa [U, x, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, neg_smul,
        sub_neg_eq_add] using Matrix.IsHermitian.one_sub_smul_eq_conjStarAlgAut_diagonal hY (-1)
    rw [hadd]
    exact conj_diagonal_inv U hU₁ hU₂ _ fun a ↦ by
      have ha := abs_lt.mp ((hx_le a).trans_lt hq1); linarith
  have hR_tr : ((1 - Y)⁻¹ * W * (1 - Y)⁻¹ * W).trace =
      ∑ a : Fin d, ∑ b : Fin d, (1 - x a)⁻¹ * (1 - x b)⁻¹ * M a b ^ 2 := by
    rw [h1mY]
    exact trace_diag_mul_diag_mul hU₁ hU₂ hW (fun a ↦ (1 - x a)⁻¹) (fun a ↦ (1 - x a)⁻¹)
  have hP_tr : ((1 + Y)⁻¹ * W * (1 + Y)⁻¹ * W).trace =
      ∑ a : Fin d, ∑ b : Fin d, (1 + x a)⁻¹ * (1 + x b)⁻¹ * M a b ^ 2 := by
    rw [h1pY]
    exact trace_diag_mul_diag_mul hU₁ hU₂ hW (fun a ↦ (1 + x a)⁻¹) (fun a ↦ (1 + x a)⁻¹)
  have hW_tr : (W * W).trace = ∑ a : Fin d, ∑ b : Fin d, M a b ^ 2 := by
    have h := trace_diag_mul_diag_mul hU₁ hU₂ hW (fun _ ↦ 1) (fun _ ↦ 1)
    simpa only [Matrix.diagonal_one, Matrix.mul_one, hU₁, Matrix.one_mul, one_mul] using h
  have hpow_tr : ∀ r s : ℕ, (Y ^ r * W * Y ^ s * W).trace =
      ∑ a : Fin d, ∑ b : Fin d, x a ^ r * x b ^ s * M a b ^ 2 := fun r s ↦ by
    rw [hY_spec, conj_diagonal_pow U hU₁ hU₂ x r, conj_diagonal_pow U hU₁ hU₂ x s]
    exact trace_diag_mul_diag_mul hU₁ hU₂ hW (fun a ↦ x a ^ r) (fun a ↦ x a ^ s)
  have hIcc_tr :
      (∑ k ∈ Finset.Icc 2 N, 2 * ∑ r ∈ Finset.range (2 * k - 1),
        (Y ^ r * W * Y ^ (2 * k - 2 - r) * W).trace) =
      ∑ a : Fin d, ∑ b : Fin d,
        (∑ k ∈ Finset.Icc 2 N, 2 * ∑ r ∈ Finset.range (2 * k - 1),
          x a ^ r * x b ^ (2 * k - 2 - r)) * M a b ^ 2 := by
    have hinner : ∀ k,
        (2 * ∑ r ∈ Finset.range (2 * k - 1),
          (Y ^ r * W * Y ^ (2 * k - 2 - r) * W).trace) =
        ∑ a : Fin d, ∑ b : Fin d,
          (2 * ∑ r ∈ Finset.range (2 * k - 1),
            x a ^ r * x b ^ (2 * k - 2 - r)) * M a b ^ 2 := fun k ↦ by
      simp_rw [hpow_tr, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [Finset.sum_congr rfl fun k _ ↦ hinner k, sum_finset_sum_sq]
  have h2W_tr : 2 * (W * W).trace = ∑ a : Fin d, ∑ b : Fin d, 2 * M a b ^ 2 := by
    rw [hW_tr]; simp_rw [Finset.mul_sum]
  rw [hR_tr, hP_tr, h2W_tr, hIcc_tr]
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  let C : ℝ := 4 * ((N : ℝ) + 1) * q ^ (2 * N) / (1 - q ^ 2) ^ 2
  have hle_sum : (∑ a : Fin d, ∑ b : Fin d,
      ((1 - x a)⁻¹ * (1 - x b)⁻¹ * M a b ^ 2 + (1 + x a)⁻¹ * (1 + x b)⁻¹ * M a b ^ 2 -
        2 * M a b ^ 2 - (∑ k ∈ Finset.Icc 2 N, 2 * ∑ r ∈ Finset.range (2 * k - 1),
          x a ^ r * x b ^ (2 * k - 2 - r)) * M a b ^ 2)) ≤
      C * ∑ a : Fin d, ∑ b : Fin d, M a b ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    rw [show (1 - x a)⁻¹ * (1 - x b)⁻¹ * M a b ^ 2 + (1 + x a)⁻¹ * (1 + x b)⁻¹ * M a b ^ 2 -
        2 * M a b ^ 2 - (∑ k ∈ Finset.Icc 2 N, 2 * ∑ r ∈ Finset.range (2 * k - 1),
          x a ^ r * x b ^ (2 * k - 2 - r)) * M a b ^ 2 =
        ((1 - x a)⁻¹ * (1 - x b)⁻¹ + (1 + x a)⁻¹ * (1 + x b)⁻¹ -
          (2 + ∑ k ∈ Finset.Icc 2 N, 2 * ∑ r ∈ Finset.range (2 * k - 1),
            x a ^ r * x b ^ (2 * k - 2 - r))) * M a b ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right
      (double_geom_rem_le (hx_le a) (hx_le b) hq0 hq1 N hN) (sq_nonneg _)
  calc α * _ ≤ α * (C * ∑ a : Fin d, ∑ b : Fin d, M a b ^ 2) :=
        mul_le_mul_of_nonneg_left hle_sum hα
    _ = α * C * (∑ i : Fin n, ∑ j : Fin n, u i * u j * (D i * D j).trace) := by
        rw [← hW_tr, ← h1_sum, mul_assoc]

/-! ### Section 3: General Exponential-Tilt Curvature Split & Gaussian Integrability -/

/-- Bakry--Émery curvature block decomposition for `y ↦ Real.exp (-ψ y) • R y`. -/
theorem matrixCurvatureBlock_exp_neg_smul {n d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ⊤ ψ)
    {R : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ} (hR : ContDiff ℝ ⊤ R)
    {g : EuclideanSpace ℝ (Fin n)} (hg : (R g).PosDef) (i j : Fin n) :
    ProbabilityTheory.matrixCurvatureBlock (fun y ↦ Real.exp (-ψ y) • R y) g i j =
      Real.exp (-ψ g) • ProbabilityTheory.matrixCurvatureBlock R g i j +
        (fderiv ℝ (fderiv ℝ ψ) g (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) •
          (Real.exp (-ψ g) • R g) := by
  let ρ : Euc n → ℝ := fun y ↦ Real.exp (-ψ y)
  let M : Euc n → Mat d := fun y ↦ ρ y • R y
  let ei := EuclideanSpace.single i (1 : ℝ)
  let ej := EuclideanSpace.single j (1 : ℝ)
  have hρcd : ContDiff ℝ ⊤ ρ := hψ.neg.exp
  have hMcd : ContDiff ℝ ⊤ M := hρcd.smul hR
  have hψ_diff : ∀ y, DifferentiableAt ℝ ψ y := fun y ↦ hψ.differentiable (by simp) y
  have hR_diff : ∀ y, DifferentiableAt ℝ R y := fun y ↦ hR.differentiable (by simp) y
  have hρ_diff : ∀ y, DifferentiableAt ℝ ρ y := fun y ↦ hρcd.differentiable (by simp) y
  have hρ1 : ∀ y v, fderiv ℝ ρ y v = -ρ y * fderiv ℝ ψ y v := fun y v ↦ by
    have hd : HasFDerivAt ρ (Real.exp (-ψ y) • -fderiv ℝ ψ y) y :=
      (hψ_diff y).hasFDerivAt.neg.exp
    rw [hd.fderiv]
    simp [ρ]
  have hM1 : ∀ y v, fderiv ℝ M y v = ρ y • (fderiv ℝ R y v - fderiv ℝ ψ y v • R y) := fun y v ↦ by
    have hm : fderiv ℝ M y v = ρ y • fderiv ℝ R y v + fderiv ℝ ρ y v • R y :=
      congr_arg (· v) ((hρ_diff y).hasFDerivAt.smul (hR_diff y).hasFDerivAt).fderiv
    rw [hm, hρ1 y v]
    ext a c; simp [Matrix.smul_apply, smul_eq_mul]; ring
  let Ri := partialDerivMatrix R i g
  let Rj := partialDerivMatrix R j g
  let hij := fderiv ℝ (fderiv ℝ ψ) g ei ej
  have hd_fdR : DifferentiableAt ℝ (fun y ↦ fderiv ℝ R y ej) g :=
    (((hR.contDiffAt (x := g)).fderiv_right (m := (1 : ℕ)) (by simp)).differentiableAt
      (by decide)).clm_apply (differentiableAt_const ej)
  have hd_fdψ : DifferentiableAt ℝ (fun y ↦ fderiv ℝ ψ y ej) g :=
    (((hψ.contDiffAt (x := g)).fderiv_right (m := (1 : ℕ)) (by simp)).differentiableAt
      (by decide)).clm_apply (differentiableAt_const ej)
  have hM2 : secondPartialDerivMatrix M i j g =
      (-ρ g * fderiv ℝ ψ g ei) • (Rj - fderiv ℝ ψ g ej • R g) +
        ρ g • (secondPartialDerivMatrix R i j g - (fderiv ℝ ψ g ej • Ri + hij • R g)) := by
    have hdG := hd_fdR.hasFDerivAt.sub (hd_fdψ.hasFDerivAt.smul (hR_diff g).hasFDerivAt)
    have hdf := ((hρ_diff g).hasFDerivAt.smul hdG).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ hM1 y ej)
    rw [secondPartialDerivMatrix_def, snd_fderiv_apply hMcd g ei ej, hdf.fderiv]
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Pi.sub_apply,
      ← snd_fderiv_apply hR g ei ej, ← snd_fderiv_apply hψ g ei ej,
      hρ1 g ei, secondPartialDerivMatrix_def, partialDerivMatrix_def, Ri, Rj, hij, ei, ej]
    abel
  have hρ_pos : 0 < ρ g := Real.exp_pos _
  have hRg_u := isUnit_iff_ne_zero.mpr hg.det_pos.ne'
  have hR_l := Matrix.nonsing_inv_mul (R g) hRg_u
  have hR_r := Matrix.mul_nonsing_inv (R g) hRg_u
  have hMg_inv : (M g)⁻¹ = (ρ g)⁻¹ • (R g)⁻¹ := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul, hR_r])
  have hquad : partialDerivMatrix M i g * (M g)⁻¹ * partialDerivMatrix M j g =
      ρ g • (Ri * (R g)⁻¹ * Rj - fderiv ℝ ψ g ej • Ri - fderiv ℝ ψ g ei • Rj +
        (fderiv ℝ ψ g ei * fderiv ℝ ψ g ej) • R g) := by
    rw [partialDerivMatrix_def, hM1 g ei, partialDerivMatrix_def, hM1 g ej, hMg_inv]
    change (ρ g • (Ri - fderiv ℝ ψ g ei • R g)) * ((ρ g)⁻¹ • (R g)⁻¹) *
      (ρ g • (Rj - fderiv ℝ ψ g ej • R g)) = _
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ hρ_pos.ne', one_smul]
    congr 1
    have hcr : Ri * (R g)⁻¹ * R g = Ri := by rw [Matrix.mul_assoc, hR_l, Matrix.mul_one]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, hR_r,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, hcr, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul]
    ext a c; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [matrixCurvatureBlock_def, hquad, hM2, matrixCurvatureBlock_def]
  ext a c
  simp only [Ri, Rj, hij, ρ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Lebesgue integrability of `g ↦ (1 + ‖g‖ ^ 4) * Real.exp (-‖g‖ ^ 2 / 2)` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem integrable_poly_mul_exp_neg_half_norm_sq (n : ℕ) :
    Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖g‖ ^ 4) * Real.exp (-‖g‖ ^ 2 / 2))
      volume := by
  have hexp : Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-(1 * ‖g‖))) volume :=
    TauCeti.integrable_exp_neg_mul_norm volume one_pos
  have hdom : Integrable
      (fun g : EuclideanSpace ℝ (Fin n) ↦ (32 * Real.exp 1) * Real.exp (-(1 * ‖g‖))) volume :=
    hexp.const_mul (32 * Real.exp 1)
  have hmeas : AEStronglyMeasurable
      (fun g : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖g‖ ^ 4) * Real.exp (-‖g‖ ^ 2 / 2)) volume :=
    Continuous.aestronglyMeasurable (by fun_prop)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun g ↦ ?_)
  set r : ℝ := ‖g‖
  have hnonneg : 0 ≤ (1 + r ^ 4) * Real.exp (-r ^ 2 / 2) := by positivity
  rw [Real.norm_of_nonneg hnonneg]
  have hsum3 := Real.sum_le_exp_of_nonneg (show 0 ≤ r ^ 2 / 4 by positivity) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, Nat.factorial_one, pow_one,
    Nat.factorial_two, Nat.cast_ofNat] at hsum3
  have hpoly : 1 + r ^ 4 ≤ 32 * Real.exp (r ^ 2 / 4) := by
    have hx_nonneg : 0 ≤ r ^ 2 / 4 := by positivity
    have hx_sq : (r ^ 2 / 4) ^ 2 / 2 = r ^ 4 / 32 := by ring
    linarith
  have hquad : Real.exp (1 - (r - 2) ^ 2 / 4) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (sub_le_self 1 (by positivity))
  have hexp_split : Real.exp (r ^ 2 / 4) * Real.exp (-r ^ 2 / 2) =
      Real.exp (1 - (r - 2) ^ 2 / 4) * Real.exp (-(1 * r)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc (1 + r ^ 4) * Real.exp (-r ^ 2 / 2)
      ≤ (32 * Real.exp (r ^ 2 / 4)) * Real.exp (-r ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ = 32 * (Real.exp (r ^ 2 / 4) * Real.exp (-r ^ 2 / 2)) := by ring
    _ = 32 * (Real.exp (1 - (r - 2) ^ 2 / 4) * Real.exp (-(1 * r))) := by rw [hexp_split]
    _ ≤ 32 * (Real.exp 1 * Real.exp (-(1 * r))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hquad (Real.exp_pos _).le) (by norm_num)
    _ = (32 * Real.exp 1) * Real.exp (-(1 * r)) := by ring

end Papers.arxiv_2609_16100
