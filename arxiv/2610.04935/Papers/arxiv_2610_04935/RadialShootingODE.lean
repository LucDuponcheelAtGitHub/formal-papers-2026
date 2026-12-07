module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Wang, Zhaoyang Yin, "Normalized
   solutions to critical and supercritical Schrödinger equations in a ball", arXiv:2610.04935,
   https://arxiv.org/abs/2610.04935v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_04935.Defs
import PaperLib.Analysis.ODE.CompactExit
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Regular Singular Radial Shooting ODE: Global Existence, Integral Formula, and Uniqueness

This module constructs the global even `C²(ℝ)` solution of the regular singular radial shooting
initial-value problem (`N ≥ 3`, `p > 1`, `γ > 0`, `κ ≥ 0`, `y₀ ∈ ℝ`)
`y''(r) + ((N - 1) / r) y'(r) + γ y(r) + κ |y(r)|^(p - 1) y(r) = 0` for `r > 0`
with initial values `y(0) = y₀` and `y'(0) = 0`, establishes its divergence-form integral
representation and Gronwall parameter stability on `[0, L]`, and proves uniqueness across the
singular origin `r = 0`. Every radial shooting equation in the critical and supercritical
arguments (`v_γ`, `z_γ`, `z_A`, `y_A`, and the linear Bessel limit `J`) is a specialization of
`radialShootSol`.

## Main declarations

* `Papers.arxiv_2610_04935.IsGlobalRadialShootSol`: predicate characterizing global even `C²(ℝ)`
  solutions of the radial shooting ODE with `y(0) = y₀`.
* `Papers.arxiv_2610_04935.radialShootSol`: global even `C²(ℝ)` solution of the radial shooting
  initial-value problem, constructed via contraction near `r = 0` and Lyapunov compact-exit
  continuation on `(0, ∞)`.
* `Papers.arxiv_2610_04935.isGlobalRadialShootSol_radialShootSol`,
  `Papers.arxiv_2610_04935.deriv_two_radialShootSol_zero`: `C²(ℝ)` regularity, evenness, ODE
  satisfaction on `(0, ∞)`, and exact second derivative `-N y''(0) = γ y₀ + κ |y₀|^(p - 1) y₀`.
* `Papers.arxiv_2610_04935.deriv_radialShootSol_eq_integral`: divergence-form integral formula
  for `y'(s)` for `s > 0`.
* `Papers.arxiv_2610_04935.radialShootSol_stability_on_Icc`: quantitative Gronwall `C¹`
  perturbation bound on `[0, L]` in terms of `(γ, κ, y₀)` differences.
* `Papers.arxiv_2610_04935.eqOn_radialShootSol_of_ode`,
  `Papers.arxiv_2610_04935.eq_radialShootSol_of_isGlobalRadialShootSol`: uniqueness on `[0, R]`
  and on `ℝ` across the singular origin `r = 0`.

## Source correspondence

* Source: `arXiv:2610.04935v2` (`arXiv:2610.04935`,
  `nlsballradopen20261003.tex`, lines 318–345 `\label{eq:shoot}`,
  lines 587–592, lines 601–658 `\label{eq:besselperturbation}`, lines 750–764
  `\label{eq:helmholtzA}`,
  lines 1036–1070).
* Built under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04935

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ContDiff NNReal

/-! ### 1. Global Radial Shooting Predicate and Nonlinearity Estimates -/

/-- Global even `C²(ℝ)` solution predicate for the regular singular radial shooting initial-value
problem `y''(r) + ((N - 1) / r) y'(r) + γ y(r) + κ |y(r)|^(p - 1) y(r) = 0` (`r > 0`) with
`y(0) = y₀`. -/
def IsGlobalRadialShootSol (N : ℕ) (p γ κ y₀ : ℝ) (y : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 y ∧ Function.Even y ∧ y 0 = y₀ ∧
    ∀ r > 0, deriv (deriv y) r + ((N : ℝ) - 1) / r * deriv y r +
      γ * y r + κ * powerNonlin p (y r) = 0

theorem isGlobalRadialShootSol_def (N : ℕ) (p γ κ y₀ : ℝ) (y : ℝ → ℝ) :
    IsGlobalRadialShootSol N p γ κ y₀ y =
      (ContDiff ℝ 2 y ∧ Function.Even y ∧ y 0 = y₀ ∧
        ∀ r > 0, deriv (deriv y) r + ((N : ℝ) - 1) / r * deriv y r +
          γ * y r + κ * powerNonlin p (y r) = 0) := by rfl

@[simp]
theorem isGlobalRadialShootSol_iff {N : ℕ} {p γ κ y₀ : ℝ} {y : ℝ → ℝ} :
    IsGlobalRadialShootSol N p γ κ y₀ y ↔
      ContDiff ℝ 2 y ∧ Function.Even y ∧ y 0 = y₀ ∧
        ∀ r > 0, deriv (deriv y) r + ((N : ℝ) - 1) / r * deriv y r +
          γ * y r + κ * powerNonlin p (y r) = 0 := by rfl

private noncomputable def shootForce (p γ κ u : ℝ) : ℝ :=
  γ * u + κ * powerNonlin p u

private lemma shootForce_neg (p γ κ u : ℝ) :
    shootForce p γ κ (-u) = -shootForce p γ κ u := by
  simp [shootForce]; ring

private lemma contDiff_one_shootForce {p γ κ : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (shootForce p γ κ) :=
  (contDiff_const.mul contDiff_id).add (contDiff_const.mul (contDiff_one_powerNonlin hp))

private lemma abs_shootForce_le {p γ κ B u : ℝ} (hp : 1 < p) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ)
    (hu : |u| ≤ B) :
    |shootForce p γ κ u| ≤ γ * B + κ * B ^ p := by
  have hB : 0 ≤ B := (abs_nonneg u).trans hu
  calc
    |γ * u + κ * powerNonlin p u|
      ≤ |γ * u| + |κ * powerNonlin p u| := abs_add_le _ _
    _ = γ * |u| + κ * |u| ^ p := by
      rw [abs_mul, abs_of_nonneg hγ, abs_mul, abs_of_nonneg hκ, abs_powerNonlin hp]
    _ ≤ γ * B + κ * B ^ p := by gcongr

private lemma abs_shootForce_sub_le {p γ κ B u v : ℝ} (hp : 1 < p) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ)
    (hu : |u| ≤ B) (hv : |v| ≤ B) :
    |shootForce p γ κ u - shootForce p γ κ v| ≤ (γ + κ * p * B ^ (p - 1)) * |u - v| := by
  have hrew : shootForce p γ κ u - shootForce p γ κ v =
      γ * (u - v) + κ * (powerNonlin p u - powerNonlin p v) := by
    dsimp [shootForce]; ring
  calc
    |shootForce p γ κ u - shootForce p γ κ v|
      ≤ |γ * (u - v)| + |κ * (powerNonlin p u - powerNonlin p v)| := by
        rw [hrew]; exact abs_add_le _ _
    _ = γ * |u - v| + κ * |powerNonlin p u - powerNonlin p v| := by
        rw [abs_mul, abs_of_nonneg hγ, abs_mul, abs_of_nonneg hκ]
    _ ≤ γ * |u - v| + κ * (p * B ^ (p - 1) * |u - v|) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_powerNonlin_sub_le hp hu hv) hκ)
    _ = (γ + κ * p * B ^ (p - 1)) * |u - v| := by ring

private lemma rpow_one_sub_mul_pow_eq_one {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : 0 < s) :
    s ^ (1 - (N : ℝ)) * s ^ (N - 1) = 1 := by
  rw [← Real.rpow_natCast s (N - 1), ← Real.rpow_add hs, Nat.cast_sub hN, Nat.cast_one]
  have hexp : (1 - (N : ℝ)) + ((N : ℝ) - 1) = 0 := by ring
  rw [hexp, Real.rpow_zero]

private lemma deriv_neg_even {y : ℝ → ℝ} (hy_diff : Differentiable ℝ y) (hy_even : Function.Even y)
    (r : ℝ) :
    deriv y (-r) = -deriv y r := by
  have hd1 : HasDerivAt (fun s ↦ y (-s)) (deriv y (-r) * (-1)) r :=
    (hy_diff (-r)).hasDerivAt.comp r (hasDerivAt_id r).neg
  have heq : (fun s ↦ y (-s)) = y := funext fun s ↦ hy_even s
  rw [heq] at hd1
  linarith [hd1.unique (hy_diff r).hasDerivAt]

private lemma deriv_zero_of_even {y : ℝ → ℝ} (hy_diff : Differentiable ℝ y)
    (hy_even : Function.Even y) :
    deriv y 0 = 0 := by
  have h := deriv_neg_even hy_diff hy_even 0
  simp only [neg_zero] at h
  linarith

/-! ### 2. Desingularized Origin Contraction and Global Continuation -/

private noncomputable def singularKernel (N : ℕ) (g : ℝ → ℝ) (σ : ℝ) : ℝ :=
  -σ * ∫ t in (0 : ℝ)..1, t ^ (N - 1) * g (σ * t)

private lemma singularKernel_neg_of_even (N : ℕ) {g : ℝ → ℝ} (hg : Function.Even g) (σ : ℝ) :
    singularKernel N g (-σ) = -singularKernel N g σ := by
  dsimp [singularKernel]
  have heq : (fun t : ℝ ↦ t ^ (N - 1) * g (-σ * t)) = fun t ↦ t ^ (N - 1) * g (σ * t) := by
    ext t; rw [neg_mul, hg (σ * t)]
  rw [heq]; ring

private lemma continuous_singularKernel (N : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (singularKernel N g) := by
  have hint : Continuous (fun σ : ℝ ↦ ∫ t in (0 : ℝ)..1, t ^ (N - 1) * g (σ * t)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((continuous_snd.pow (N - 1)).mul (hg.comp (continuous_fst.mul continuous_snd))) 0 1
  exact continuous_id.neg.mul hint

private lemma abs_singularKernel_le (N : ℕ) {g : ℝ → ℝ} (_hg : Continuous g) {C σ : ℝ}
    (_hC : 0 ≤ C) (hbd : ∀ τ, τ ∈ uIcc 0 σ → |g τ| ≤ C) :
    |singularKernel N g σ| ≤ |σ| * C := by
  dsimp [singularKernel]
  rw [abs_mul, abs_neg]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg σ)
  have hint : ‖∫ t in (0 : ℝ)..1, t ^ (N - 1) * g (σ * t)‖ ≤ C * |1 - (0 : ℝ)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : t ≤ 1 := ht.2
    have hpow : |t ^ (N - 1)| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg ht0 _)]; exact pow_le_one₀ ht0 ht1
    have hmem : σ * t ∈ uIcc 0 σ := by
      rcases le_total 0 σ with hσ | hσ
      · rw [uIcc_of_le hσ]; exact ⟨mul_nonneg hσ ht0, mul_le_of_le_one_right hσ ht1⟩
      · rw [uIcc_of_ge hσ]; exact ⟨by nlinarith, by nlinarith⟩
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |t ^ (N - 1)| * |g (σ * t)| ≤ 1 * C :=
        mul_le_mul hpow (hbd (σ * t) hmem) (abs_nonneg _) zero_le_one
      _ = C := one_mul C
  simpa [Real.norm_eq_abs] using hint

private lemma pow_mul_singularKernel_eq (N : ℕ) (g : ℝ → ℝ) (r : ℝ) :
    r ^ (N - 1) * singularKernel N g r = -∫ τ in (0 : ℝ)..r, τ ^ (N - 1) * g τ := by
  have hsub := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (f := fun τ ↦ τ ^ (N - 1) * g τ) (c := r)
  simp only [mul_zero, mul_one] at hsub
  have hpull : (∫ t in (0 : ℝ)..1, (r * t) ^ (N - 1) * g (r * t)) =
      r ^ (N - 1) * ∫ t in (0 : ℝ)..1, t ^ (N - 1) * g (r * t) := by
    simp_rw [mul_pow, mul_assoc]; exact intervalIntegral.integral_const_mul _ _
  rw [hpull] at hsub; dsimp [singularKernel]; linarith

private lemma contDiff_one_singularKernel (N : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (singularKernel N g) := by
  let H : ℝ → ℝ := fun σ ↦ ∫ t in (0 : ℝ)..1, t ^ (N - 1) * g (σ * t)
  suffices hH : ContDiff ℝ 1 H from contDiff_id.neg.mul hH
  rw [contDiff_one_iff_deriv]
  let F : ℝ → ℝ → ℝ := fun t σ ↦ t ^ (N - 1) * g (σ * t)
  let Ft : ℝ → ℝ → ℝ := fun t σ ↦ t ^ (N - 1) * (deriv g (σ * t) * t)
  have hF_cont : Continuous (Function.uncurry F) :=
    (continuous_fst.pow (N - 1)).mul (hg.continuous.comp (continuous_snd.mul continuous_fst))
  have hFt_cont : Continuous (Function.uncurry Ft) :=
    (continuous_fst.pow (N - 1)).mul
      (((hg.continuous_deriv le_rfl).comp (continuous_snd.mul continuous_fst)).mul continuous_fst)
  have hdH : ∀ σ : ℝ, HasDerivAt H (∫ t in (0 : ℝ)..1, Ft t σ) σ := fun σ ↦ by
    have hd := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
      (F := F) (Ft := Ft) (s := fun _ ↦ (1 : ℝ)) (A := 0) (B := 1) (δ := 1) (a := 0)
      (t₀ := σ) (s' := 0) zero_lt_one hF_cont.continuousOn hFt_cont.continuousOn
      (fun t _ τ _ ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ g (u * t)) (deriv g (τ * t) * t) τ :=
          ((hg.differentiable one_ne_zero (τ * t)).hasDerivAt.comp τ
            ((hasDerivAt_id τ).mul_const t)).congr_deriv (by ring)
        exact h1.const_mul (t ^ (N - 1)))
      ⟨le_rfl, zero_le_one⟩ (Filter.Eventually.of_forall fun _ ↦ ⟨zero_le_one, le_rfl⟩)
      (hasDerivAt_const σ 1)
    simpa [H, mul_zero, zero_add] using hd
  refine ⟨fun σ ↦ (hdH σ).differentiableAt, ?_⟩
  have hderiv_eq : deriv H = fun σ ↦ ∫ t in (0 : ℝ)..1, Ft t σ := funext fun σ ↦ (hdH σ).deriv
  rw [hderiv_eq]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    ((continuous_snd.pow (N - 1)).mul
      (((hg.continuous_deriv le_rfl).comp (continuous_fst.mul continuous_snd)).mul
        continuous_snd)) 0 1

private lemma integral_zero_neg_of_odd {f : ℝ → ℝ} (hf : ∀ x, f (-x) = -f x) (r : ℝ) :
    ∫ σ in (0 : ℝ)..(-r), f σ = ∫ σ in (0 : ℝ)..r, f σ := by
  have hcomp := intervalIntegral.integral_comp_neg (f := f) (a := (0 : ℝ)) (b := r)
  simp only [neg_zero, hf, intervalIntegral.integral_neg] at hcomp
  rw [intervalIntegral.integral_symm 0 (-r)] at hcomp
  linarith

private lemma clamp_neg {δ : ℝ} (_hδ : 0 < δ) (r : ℝ) :
    max (-δ) (min δ (-r)) = -max (-δ) (min δ r) := by
  simp only [min_def, max_def]; split_ifs <;> linarith

private lemma exists_local_smooth_radialShootSol {N : ℕ} {p γ κ : ℝ} (hN : 3 ≤ N) (hp : 1 < p)
    (hγ : 0 < γ) (hκ : 0 ≤ κ) (y₀ : ℝ) :
    ∃ δ > (0 : ℝ), ∃ Z : ℝ → ℝ, ContDiff ℝ 2 Z ∧ Function.Even Z ∧ Z 0 = y₀ ∧
      ∀ r ∈ Ioo 0 δ, deriv (deriv Z) r + ((N : ℝ) - 1) / r * deriv Z r +
        γ * Z r + κ * powerNonlin p (Z r) = 0 := by
  let B : ℝ := |y₀| + 1
  let M : ℝ := γ * B + κ * B ^ p
  let LF : ℝ := γ + κ * p * B ^ (p - 1)
  have hB_pos : 0 < B := by positivity
  have hM_nonneg : 0 ≤ M := by positivity
  have hLF_nonneg : 0 ≤ LF := by positivity
  let δ : ℝ := min 1 (1 / (2 * (M + LF + 1)))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_small : δ * (M + LF + 1) ≤ 1 / 2 := by
    have hle : δ ≤ 1 / (2 * (M + LF + 1)) := min_le_right _ _
    have hden : 0 < 2 * (M + LF + 1) := by positivity
    rw [le_div_iff₀ hden] at hle; linarith
  have hδ2_M : δ ^ 2 * M ≤ 1 := by
    have h1 : δ * M ≤ 1 / 2 := by nlinarith [hδ_small, hLF_nonneg]
    nlinarith [hδ_pos, hδ_le_one, hM_nonneg]
  have hδ2_LF : δ ^ 2 * LF ≤ 1 / 2 := by
    have h1 : δ * LF ≤ 1 / 2 := by nlinarith [hδ_small, hM_nonneg]
    nlinarith [hδ_pos, hδ_le_one, hLF_nonneg]
  let I : Set ℝ := Icc (-δ) δ
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let clamp : ℝ → I := fun r ↦
    ⟨max (-δ) (min δ r), le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp_cont : Continuous clamp :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  have hclamp_eq : ∀ x : I, clamp x.1 = x := fun x ↦ by
    ext; dsimp [clamp]; rw [min_eq_right x.2.2, max_eq_right x.2.1]
  let extI : (I →ᵇ ℝ) → ℝ → ℝ := fun z r ↦ z (clamp r)
  have hextI_cont : ∀ z : I →ᵇ ℝ, Continuous (extI z) :=
    fun z ↦ z.continuous.comp hclamp_cont
  have heval_cont : ∀ x : I, Continuous (fun z : I →ᵇ ℝ ↦ z x) := fun x ↦
    (LipschitzWith.of_dist_le_mul (K := 1) fun z₁ z₂ ↦ by
      rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
      simpa [Real.norm_eq_abs] using (z₁ - z₂).norm_coe_le_norm x).continuous
  let X : Set (I →ᵇ ℝ) :=
    {z | (∀ x : I, |z x - y₀| ≤ 1) ∧
      ∀ x : I, z ⟨-x.1, by linarith [x.2.2], by linarith [x.2.1]⟩ = z x}
  have hX_closed : IsClosed X := by
    have h1 : IsClosed {z : I →ᵇ ℝ | ∀ x : I, |z x - y₀| ≤ 1} := by
      rw [show {z : I →ᵇ ℝ | ∀ x : I, |z x - y₀| ≤ 1} =
          ⋂ x : I, {z : I →ᵇ ℝ | |z x - y₀| ≤ 1} by ext; simp]
      exact isClosed_iInter fun x ↦ isClosed_le
        (continuous_abs.comp ((heval_cont x).sub continuous_const)) continuous_const
    have h2 : IsClosed {z : I →ᵇ ℝ |
        ∀ x : I, z ⟨-x.1, by linarith [x.2.2], by linarith [x.2.1]⟩ = z x} := by
      rw [show {z : I →ᵇ ℝ | ∀ x : I, z ⟨-x.1, by linarith [x.2.2], by linarith [x.2.1]⟩ = z x} =
          ⋂ x : I, {z : I →ᵇ ℝ | z ⟨-x.1, by linarith [x.2.2], by linarith [x.2.1]⟩ = z x} by
        ext; simp]
      exact isClosed_iInter fun x ↦ isClosed_eq (heval_cont _) (heval_cont x)
    exact h1.inter h2
  have : CompleteSpace X := hX_closed.completeSpace_coe
  let z_const : I →ᵇ ℝ := BoundedContinuousFunction.const I y₀
  have hz_const_mem : z_const ∈ X := ⟨fun _ ↦ by simp [z_const], fun _ ↦ by simp [z_const]⟩
  have : Nonempty X := ⟨⟨z_const, hz_const_mem⟩⟩
  have hextI_abs : ∀ z : X, ∀ r : ℝ, |extI z.1 r| ≤ B := fun z r ↦ by
    have htri := abs_add_le (z.1 (clamp r) - y₀) y₀
    have hsub : |z.1 (clamp r) - y₀| ≤ 1 := z.2.1 (clamp r)
    rw [sub_add_cancel] at htri; dsimp [extI, B]; linarith
  have hextI_even : ∀ z : X, Function.Even (extI z.1) := fun z r ↦ by
    simpa [extI, clamp, clamp_neg hδ_pos r] using z.2.2 (clamp r)
  let T_raw : (I →ᵇ ℝ) → ℝ → ℝ := fun z r ↦
    y₀ + ∫ σ in (0 : ℝ)..r, singularKernel N (shootForce p γ κ ∘ extI z) σ
  have hT_cont : ∀ z : I →ᵇ ℝ, Continuous (T_raw z) := fun z ↦ by
    have hg : Continuous (singularKernel N (shootForce p γ κ ∘ extI z)) :=
      continuous_singularKernel N ((contDiff_one_shootForce hp).continuous.comp (hextI_cont z))
    have hderiv : ∀ r, HasDerivAt (T_raw z)
        (singularKernel N (shootForce p γ κ ∘ extI z) r) r := fun r ↦ by
      simpa [T_raw] using (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 r)
        (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).const_add y₀
    exact Differentiable.continuous fun r ↦ (hderiv r).differentiableAt
  let T_bcf : (I →ᵇ ℝ) → (I →ᵇ ℝ) := fun z ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : I ↦ T_raw z x.1, (hT_cont z).comp continuous_subtype_val⟩
  have hT_maps : MapsTo T_bcf X X := by
    intro z hz
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · change |T_raw z x.1 - y₀| ≤ 1
      have hg_cont : Continuous (shootForce p γ κ ∘ extI z) :=
        (contDiff_one_shootForce hp).continuous.comp (hextI_cont z)
      have hker_bd : ∀ σ ∈ uIoc 0 x.1,
          ‖singularKernel N (shootForce p γ κ ∘ extI z) σ‖ ≤ δ * M := by
        intro σ hσ
        have hσ_abs : |σ| ≤ δ :=
          abs_le.mpr (uIoc_subset_uIcc hσ |> (uIcc_subset_Icc ⟨by linarith, by linarith⟩ x.2 ·))
        rw [Real.norm_eq_abs]
        calc
          |singularKernel N (shootForce p γ κ ∘ extI z) σ| ≤ |σ| * M :=
            abs_singularKernel_le N hg_cont hM_nonneg fun τ _ ↦
              abs_shootForce_le hp hγ.le hκ (hextI_abs ⟨z, hz⟩ τ)
          _ ≤ δ * M := mul_le_mul_of_nonneg_right hσ_abs hM_nonneg
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hker_bd
      have hx_abs : |x.1 - 0| ≤ δ := by simpa using abs_le.mpr x.2
      dsimp [T_raw]
      rw [add_sub_cancel_left, ← Real.norm_eq_abs]
      calc
        ‖∫ σ in (0 : ℝ)..x.1, singularKernel N (shootForce p γ κ ∘ extI z) σ‖
          ≤ δ * M * |x.1 - 0| := hint
        _ ≤ δ * M * δ := mul_le_mul_of_nonneg_left hx_abs (mul_nonneg hδ_pos.le hM_nonneg)
        _ = δ ^ 2 * M := by ring
        _ ≤ 1 := hδ2_M
    · change T_raw z (-x.1) = T_raw z x.1
      dsimp [T_raw]; congr 1
      exact integral_zero_neg_of_odd
        (singularKernel_neg_of_even N fun r ↦ by
          simp only [Function.comp_apply, hextI_even ⟨z, hz⟩ r]) x.1
  let T_X : X → X := hT_maps.restrict T_bcf X X
  have hT_contract : ContractingWith (1 / 2) T_X := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
    change dist (T_bcf z₁.1) (T_bcf z₂.1) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist z₁.1 z₂.1
    rw [dist_eq_norm, dist_eq_norm]
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x ↦ ?_
    change ‖T_raw z₁.1 x.1 - T_raw z₂.1 x.1‖ ≤ (1 / 2 : ℝ) * ‖z₁.1 - z₂.1‖
    let g₁ := shootForce p γ κ ∘ extI z₁.1
    let g₂ := shootForce p γ κ ∘ extI z₂.1
    have hg₁_cont : Continuous g₁ := (contDiff_one_shootForce hp).continuous.comp (hextI_cont z₁.1)
    have hg₂_cont : Continuous g₂ := (contDiff_one_shootForce hp).continuous.comp (hextI_cont z₂.1)
    have hker₁_cont := continuous_singularKernel N hg₁_cont
    have hker₂_cont := continuous_singularKernel N hg₂_cont
    have hdiff_eq : T_raw z₁.1 x.1 - T_raw z₂.1 x.1 =
        ∫ σ in (0 : ℝ)..x.1, (singularKernel N g₁ σ - singularKernel N g₂ σ) := by
      dsimp [T_raw]
      rw [add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (hker₁_cont.intervalIntegrable 0 x.1)
          (hker₂_cont.intervalIntegrable 0 x.1)]
    have hker_sub : ∀ σ, singularKernel N g₁ σ - singularKernel N g₂ σ =
        singularKernel N (fun τ ↦ g₁ τ - g₂ τ) σ := fun σ ↦ by
      dsimp [singularKernel]
      have hlin : (∫ t in (0 : ℝ)..1, t ^ (N - 1) * (g₁ (σ * t) - g₂ (σ * t))) =
          (∫ t in (0 : ℝ)..1, t ^ (N - 1) * g₁ (σ * t)) -
            ∫ t in (0 : ℝ)..1, t ^ (N - 1) * g₂ (σ * t) := by
        simp_rw [mul_sub]
        exact intervalIntegral.integral_sub
          (((continuous_id.pow (N - 1)).mul
            (hg₁_cont.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1)
          (((continuous_id.pow (N - 1)).mul
            (hg₂_cont.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1)
      rw [hlin]; ring
    rw [hdiff_eq]; simp_rw [hker_sub]
    have hg_diff_bd : ∀ τ : ℝ, |g₁ τ - g₂ τ| ≤ LF * ‖z₁.1 - z₂.1‖ := fun τ ↦ by
      calc
        |g₁ τ - g₂ τ| ≤ LF * |extI z₁.1 τ - extI z₂.1 τ| :=
          abs_shootForce_sub_le hp hγ.le hκ (hextI_abs z₁ τ) (hextI_abs z₂ τ)
        _ ≤ LF * ‖z₁.1 - z₂.1‖ := by
          refine mul_le_mul_of_nonneg_left ?_ hLF_nonneg
          simpa [extI, Real.norm_eq_abs] using (z₁.1 - z₂.1).norm_coe_le_norm (clamp τ)
    have hker_bd : ∀ σ ∈ uIoc 0 x.1,
        ‖singularKernel N (fun τ ↦ g₁ τ - g₂ τ) σ‖ ≤ δ * (LF * ‖z₁.1 - z₂.1‖) := by
      intro σ hσ
      have hσ_abs : |σ| ≤ δ :=
        abs_le.mpr (uIoc_subset_uIcc hσ |> (uIcc_subset_Icc ⟨by linarith, by linarith⟩ x.2 ·))
      rw [Real.norm_eq_abs]
      calc
        |singularKernel N (fun τ ↦ g₁ τ - g₂ τ) σ| ≤ |σ| * (LF * ‖z₁.1 - z₂.1‖) :=
          abs_singularKernel_le N (hg₁_cont.sub hg₂_cont) (by positivity) fun τ _ ↦ hg_diff_bd τ
        _ ≤ δ * (LF * ‖z₁.1 - z₂.1‖) :=
          mul_le_mul_of_nonneg_right hσ_abs (by positivity)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hker_bd
    have hx_abs : |x.1 - 0| ≤ δ := by simpa using abs_le.mpr x.2
    calc
      ‖∫ σ in (0 : ℝ)..x.1, singularKernel N (fun τ ↦ g₁ τ - g₂ τ) σ‖
        ≤ δ * (LF * ‖z₁.1 - z₂.1‖) * |x.1 - 0| := hint
      _ ≤ δ * (LF * ‖z₁.1 - z₂.1‖) * δ :=
        mul_le_mul_of_nonneg_left hx_abs (by positivity)
      _ = (δ ^ 2 * LF) * ‖z₁.1 - z₂.1‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖z₁.1 - z₂.1‖ :=
        mul_le_mul_of_nonneg_right hδ2_LF (norm_nonneg _)
  let z_fix : X := ContractingWith.fixedPoint T_X hT_contract
  have hz_fix : T_bcf z_fix.1 = z_fix.1 := congrArg Subtype.val hT_contract.fixedPoint_isFixedPt
  let Z₁ : ℝ → ℝ := T_raw z_fix.1
  have hZ₁_eq_ext : ∀ r ∈ Icc (-δ) δ, Z₁ r = extI z_fix.1 r := by
    intro r hr
    let x : I := ⟨r, hr⟩
    have hx : T_bcf z_fix.1 x = z_fix.1 x := by rw [hz_fix]
    simpa [extI, x, hclamp_eq x, T_bcf] using hx
  have hZ₁_c1 : ContDiff ℝ 1 Z₁ := by
    rw [contDiff_one_iff_deriv]
    let k₁ := singularKernel N (shootForce p γ κ ∘ extI z_fix.1)
    have hk₁_cont : Continuous k₁ :=
      continuous_singularKernel N
        ((contDiff_one_shootForce hp).continuous.comp (hextI_cont z_fix.1))
    have hd : ∀ r, HasDerivAt Z₁ (k₁ r) r := fun r ↦ by
      simpa [Z₁, T_raw] using (intervalIntegral.integral_hasDerivAt_right
        (hk₁_cont.intervalIntegrable 0 r) (hk₁_cont.stronglyMeasurableAtFilter _ _)
        hk₁_cont.continuousAt).const_add y₀
    refine ⟨fun r ↦ (hd r).differentiableAt, ?_⟩
    have hdeq : deriv Z₁ = k₁ := funext fun r ↦ (hd r).deriv
    rwa [hdeq]
  let g_smooth : ℝ → ℝ := shootForce p γ κ ∘ Z₁
  have hg_c1 : ContDiff ℝ 1 g_smooth := (contDiff_one_shootForce hp).comp hZ₁_c1
  let k_smooth : ℝ → ℝ := singularKernel N g_smooth
  have hk_c1 : ContDiff ℝ 1 k_smooth := contDiff_one_singularKernel N hg_c1
  let Z : ℝ → ℝ := fun r ↦ y₀ + ∫ σ in (0 : ℝ)..r, k_smooth σ
  have hdZ : ∀ r, HasDerivAt Z (k_smooth r) r := fun r ↦ by
    simpa [Z] using (intervalIntegral.integral_hasDerivAt_right
      (hk_c1.continuous.intervalIntegrable 0 r)
      (hk_c1.continuous.stronglyMeasurableAtFilter _ _)
      hk_c1.continuous.continuousAt).const_add y₀
  have hderiv_Z : deriv Z = k_smooth := funext fun r ↦ (hdZ r).deriv
  have hZ_c2 : ContDiff ℝ 2 Z := by
    change ContDiff ℝ (1 + 1) Z
    rw [contDiff_succ_iff_deriv]
    exact ⟨fun r ↦ (hdZ r).differentiableAt, by simp, hderiv_Z ▸ hk_c1⟩
  have hZ₁_even : Function.Even Z₁ := fun r ↦ by
    dsimp [Z₁, T_raw]; congr 1
    exact integral_zero_neg_of_odd
      (singularKernel_neg_of_even N fun s ↦ by
        simp only [Function.comp_apply, hextI_even z_fix s]) r
  have hZ_even : Function.Even Z := fun r ↦ by
    dsimp [Z]; congr 1
    exact integral_zero_neg_of_odd
      (singularKernel_neg_of_even N fun s ↦ by
        simp only [g_smooth, Function.comp_apply, hZ₁_even s]) r
  have hZ_zero : Z 0 = y₀ := by simp [Z]
  have hZ_eq_Z₁ : ∀ r ∈ Icc (-δ) δ, Z r = Z₁ r := by
    intro r hr
    dsimp [Z, Z₁, T_raw]; congr 1
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    have hσ_mem : σ ∈ Icc (-δ) δ := uIcc_subset_Icc ⟨by linarith, by linarith⟩ hr hσ
    dsimp [k_smooth, singularKernel, g_smooth]; congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hσt_mem : σ * t ∈ Icc (-δ) δ := by
      have habs : |σ * t| ≤ δ := by
        rw [abs_mul, abs_of_nonneg ht.1]
        calc
          |σ| * t ≤ δ * 1 := mul_le_mul (abs_le.mpr hσ_mem) ht.2 ht.1 hδ_pos.le
          _ = δ := mul_one δ
      exact abs_le.mp habs
    simp only [hZ₁_eq_ext (σ * t) hσt_mem]
  refine ⟨δ, hδ_pos, Z, hZ_c2, hZ_even, hZ_zero, fun r hr ↦ ?_⟩
  have hdiv_lhs : HasDerivAt (fun s ↦ s ^ (N - 1) * deriv Z s)
      (((N - 1 : ℕ) : ℝ) * r ^ (N - 2) * deriv Z r + r ^ (N - 1) * deriv (deriv Z) r) r := by
    have hp1 : HasDerivAt (fun s : ℝ ↦ s ^ (N - 1)) (((N - 1 : ℕ) : ℝ) * r ^ ((N - 1) - 1)) r :=
      hasDerivAt_pow (N - 1) r
    have hsub_idx : (N - 1) - 1 = N - 2 := by omega
    rw [hsub_idx] at hp1
    have hp2 : HasDerivAt (deriv Z) (deriv (deriv Z) r) r :=
      (hderiv_Z ▸ hk_c1).differentiable one_ne_zero r |>.hasDerivAt
    exact hp1.mul hp2
  have hdiv_eq : ∀ s : ℝ, s ^ (N - 1) * deriv Z s =
      -∫ τ in (0 : ℝ)..s, τ ^ (N - 1) * g_smooth τ := fun s ↦ by
    rw [hderiv_Z]; exact pow_mul_singularKernel_eq N g_smooth s
  have hdiv_rhs : HasDerivAt (fun s ↦ s ^ (N - 1) * deriv Z s) (-(r ^ (N - 1) * g_smooth r)) r := by
    simp_rw [hdiv_eq]
    have hcont_int : Continuous (fun τ : ℝ ↦ τ ^ (N - 1) * g_smooth τ) :=
      (continuous_id.pow (N - 1)).mul hg_c1.continuous
    exact (intervalIntegral.integral_hasDerivAt_right (hcont_int.intervalIntegrable 0 r)
      (hcont_int.stronglyMeasurableAtFilter _ _) hcont_int.continuousAt).neg
  have heq_deriv := hdiv_lhs.unique hdiv_rhs
  have hr_pos : 0 < r := hr.1
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr_pow_ne : r ^ (N - 2) ≠ 0 := pow_ne_zero _ hr_ne
  have hpow_split : r ^ (N - 1) = r ^ (N - 2) * r := by
    rw [show N - 1 = (N - 2) + 1 by omega, pow_succ]
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hg_r : g_smooth r = γ * Z r + κ * powerNonlin p (Z r) := by
    dsimp [g_smooth, shootForce]
    rw [hZ_eq_Z₁ r ⟨by linarith [hr.1], hr.2.le⟩]
  rw [hpow_split, hcast, hg_r] at heq_deriv
  have hcancel : r ^ (N - 2) *
      (r * (deriv (deriv Z) r + ((N : ℝ) - 1) / r * deriv Z r +
        γ * Z r + κ * powerNonlin p (Z r))) = 0 := by
    have h1 : r * (((N : ℝ) - 1) / r * deriv Z r) = ((N : ℝ) - 1) * deriv Z r := by
      field_simp
    calc
      r ^ (N - 2) *
          (r * (deriv (deriv Z) r + ((N : ℝ) - 1) / r * deriv Z r +
            γ * Z r + κ * powerNonlin p (Z r)))
        = r ^ (N - 2) * (((N : ℝ) - 1) * deriv Z r + r * deriv (deriv Z) r +
            r * (γ * Z r + κ * powerNonlin p (Z r))) := by
          congr 1; linear_combination h1
      _ = (((N : ℝ) - 1) * r ^ (N - 2) * deriv Z r + r ^ (N - 2) * r * deriv (deriv Z) r) -
          (-(r ^ (N - 2) * r * (γ * Z r + κ * powerNonlin p (Z r)))) := by ring
      _ = 0 := sub_eq_zero.mpr heq_deriv
  rcases mul_eq_zero.mp hcancel with h0 | h1
  · exact absurd h0 hr_pow_ne
  · rcases mul_eq_zero.mp h1 with h0 | h2
    · exact absurd h0 hr_ne
    · exact h2

private def radialPhaseDomain : Set (ℝ × ℝ × ℝ) :=
  {q | 0 < q.1}

private noncomputable def radialVectorField (N : ℕ) (p γ κ : ℝ) (q : ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ :=
  (1, q.2.2, -((N : ℝ) - 1) / q.1 * q.2.2 - γ * q.2.1 - κ * powerNonlin p q.2.1)

private lemma isOpen_radialPhaseDomain : IsOpen radialPhaseDomain :=
  isOpen_lt continuous_const continuous_fst

private lemma convex_radialPhaseDomain : Convex ℝ radialPhaseDomain := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  change 0 < a * q₁.1 + b * q₂.1
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab
    subst hab
    simpa [radialPhaseDomain] using hq₂
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hq₁) (mul_nonneg hb (le_of_lt hq₂))

private lemma contDiffOn_one_radialVectorField {N : ℕ} {p γ κ : ℝ} (hp : 1 < p) :
    ContDiffOn ℝ 1 (radialVectorField N p γ κ) radialPhaseDomain := by
  refine ContDiffOn.prodMk contDiffOn_const (ContDiffOn.prodMk ?_ ?_)
  · exact (contDiff_snd.comp contDiff_snd).contDiffOn
  · have h1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ -((N : ℝ) - 1) / q.1 * q.2.2)
        radialPhaseDomain :=
      (contDiffOn_const.div contDiff_fst.contDiffOn fun _ hq ↦ ne_of_gt hq).mul
        (contDiff_snd.comp contDiff_snd).contDiffOn
    have h2 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ γ * q.2.1) radialPhaseDomain :=
      contDiffOn_const.mul (contDiff_fst.comp contDiff_snd).contDiffOn
    have h3 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ κ * powerNonlin p q.2.1) radialPhaseDomain :=
      contDiffOn_const.mul
        ((contDiff_one_powerNonlin hp).comp (contDiff_fst.comp contDiff_snd)).contDiffOn
    exact (h1.sub h2).sub h3

private lemma locallyLipschitzOn_radialVectorField {N : ℕ} {p γ κ : ℝ} (hp : 1 < p) :
    LocallyLipschitzOn radialPhaseDomain (radialVectorField N p γ κ) :=
  (contDiffOn_one_radialVectorField hp).locallyLipschitzOn convex_radialPhaseDomain

private lemma hasDerivAt_fst3 {q : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt q v t) : HasDerivAt (fun s ↦ (q s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h

private lemma hasDerivAt_snd_fst3 {q : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt q v t) : HasDerivAt (fun s ↦ (q s).2.1) v.2.1 t :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t h

private lemma hasDerivAt_snd_snd3 {q : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt q v t) : HasDerivAt (fun s ↦ (q s).2.2) v.2.2 t :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t h

private lemma exists_isGlobalRadialShootSol {N : ℕ} {p γ κ : ℝ} (hN : 3 ≤ N) (hp : 1 < p)
    (hγ : 0 < γ) (hκ : 0 ≤ κ) (y₀ : ℝ) :
    ∃ y : ℝ → ℝ, IsGlobalRadialShootSol N p γ κ y₀ y := by
  obtain ⟨δ, hδ_pos, Z, hZ_c2, hZ_even, hZ_zero, hZ_ode⟩ :=
    exists_local_smooth_radialShootSol hN hp hγ hκ y₀
  let r₀ : ℝ := δ / 2
  have hr₀_pos : 0 < r₀ := half_pos hδ_pos
  let q₀ : ℝ × ℝ × ℝ := (r₀, Z r₀, deriv Z r₀)
  have hq₀_mem : q₀ ∈ radialPhaseDomain := hr₀_pos
  have hV_lip := locallyLipschitzOn_radialVectorField (N := N) (γ := γ) (κ := κ) hp
  have hex_global : ∃ q : ℝ → ℝ × ℝ × ℝ,
      ODE.IsGlobalForwardODESol (radialVectorField N p γ κ) radialPhaseDomain q₀ q := by
    rcases ODE.exists_globalForwardODESol_or_compact_exit
        isOpen_radialPhaseDomain hV_lip hq₀_mem with
      ⟨q, hq, _⟩ | ⟨T_max, hT_pos, q, _, hq, _, hexit⟩
    · exact ⟨q, hq⟩
    · exfalso
      have hr_eq : ∀ t ∈ Ico 0 T_max, (q t).1 = r₀ + t := by
        intro t ht
        let g : ℝ → ℝ := fun s ↦ (q s).1 - (r₀ + s)
        have hg_cont : ContinuousOn g (Icc 0 t) :=
          ((continuous_fst.comp_continuousOn hq.continuousOn).mono
            (Icc_subset_Ico_right ht.2)).sub (continuousOn_const.add continuousOn_id)
        have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g 0 s := fun s hs ↦ by
          have hdq := hasDerivAt_fst3 (hq.hasDerivAt ⟨hs.1, hs.2.trans_le (le_of_lt ht.2)⟩)
          exact (hdq.sub ((hasDerivAt_id s).const_add r₀)).congr_deriv
            (by dsimp [radialVectorField]; ring)
        have hconst : ∀ s ∈ Icc 0 t, g s = g 0 := fun s hs ↦ by
          rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
          · rfl
          · have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
              (hg_cont.mono (Icc_subset_Icc_right hs.2))
              (fun τ hτ ↦ hg_deriv τ ⟨hτ.1, hτ.2.trans_le hs.2⟩)
              intervalIntegrable_const
            simp only [intervalIntegral.integral_zero] at h0; linarith
        have hgt := hconst t ⟨ht.1, le_rfl⟩
        have hg0 : g 0 = 0 := by simp [g, hq.apply_zero, q₀]
        linarith
      let E_q : ℝ → ℝ := fun t ↦
        ((q t).2.2) ^ 2 / 2 + γ * ((q t).2.1) ^ 2 / 2 +
          κ * |(q t).2.1| ^ (p + 1) / (p + 1)
      have hE_cont : ContinuousOn E_q (Ico 0 T_max) := by
        have hy_c : ContinuousOn (fun t ↦ (q t).2.1) (Ico 0 T_max) :=
          (continuous_fst.comp continuous_snd).comp_continuousOn hq.continuousOn
        have hw_c : ContinuousOn (fun t ↦ (q t).2.2) (Ico 0 T_max) :=
          (continuous_snd.comp continuous_snd).comp_continuousOn hq.continuousOn
        have hp_c : Continuous (fun s : ℝ ↦ |s| ^ (p + 1) / (p + 1)) :=
          (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).div_const _
        exact ((hw_c.pow 2).div_const 2).add
          (((continuousOn_const (c := γ)).mul (hy_c.pow 2) |>.div_const 2).add
            ((continuousOn_const (c := κ)).mul (hp_c.comp_continuousOn hy_c)))
          |>.congr fun t _ ↦ by dsimp [E_q]; ring
      have hE_deriv : ∀ t ∈ Ioo 0 T_max,
          HasDerivAt E_q (-(((N : ℝ) - 1) / (q t).1) * ((q t).2.2) ^ 2) t := by
        intro t ht
        have hdq := hq.hasDerivAt ht
        have hdy : HasDerivAt (fun s ↦ (q s).2.1) (q t).2.2 t := hasDerivAt_snd_fst3 hdq
        have hdw : HasDerivAt (fun s ↦ (q s).2.2)
            (-((N : ℝ) - 1) / (q t).1 * (q t).2.2 - γ * (q t).2.1 -
              κ * powerNonlin p (q t).2.1) t := hasDerivAt_snd_snd3 hdq
        have hd1 : HasDerivAt (fun s ↦ ((q s).2.2) ^ 2 / 2)
            ((q t).2.2 * (-((N : ℝ) - 1) / (q t).1 * (q t).2.2 - γ * (q t).2.1 -
              κ * powerNonlin p (q t).2.1)) t :=
          ((hdw.pow 2).div_const 2).congr_deriv (by ring)
        have hd2 : HasDerivAt (fun s ↦ γ * ((q s).2.1) ^ 2 / 2)
            (γ * (q t).2.1 * (q t).2.2) t :=
          ((hdy.pow 2).const_mul γ |>.div_const 2).congr_deriv (by ring)
        have hd3 : HasDerivAt (fun s ↦ κ * |(q s).2.1| ^ (p + 1) / (p + 1))
            (κ * powerNonlin p (q t).2.1 * (q t).2.2) t := by
          have hp_d := (hasDerivAt_abs_rpow_div hp (s := (q t).2.1)).comp t hdy
          exact ((hp_d.const_mul κ).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun s ↦ by dsimp; ring)).congr_deriv (by ring)
        exact ((hd1.add hd2).add hd3).congr_deriv (by ring)
      have hE_le : ∀ t ∈ Ico 0 T_max, E_q t ≤ E_q 0 := by
        intro t ht
        have hant : AntitoneOn E_q (Icc 0 t) := by
          refine antitoneOn_of_hasDerivWithinAt_nonpos
            (f' := fun s ↦ -(((N : ℝ) - 1) / (q s).1) * ((q s).2.2) ^ 2)
            (convex_Icc 0 t) (hE_cont.mono (Icc_subset_Ico_right ht.2))
            (fun s hs ↦ ?_) (fun s hs ↦ ?_)
          · rw [interior_Icc] at hs
            exact (hE_deriv s ⟨hs.1, hs.2.trans ht.2⟩).hasDerivWithinAt
          · rw [interior_Icc] at hs
            have hq_pos : 0 < (q s).1 := hq.mem_domain ⟨hs.1.le, (hs.2.trans ht.2)⟩
            have hN1 : 0 ≤ (N : ℝ) - 1 := by
              have h3 : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN; linarith
            have hnonneg := mul_nonneg (div_nonneg hN1 hq_pos.le) (sq_nonneg (q s).2.2)
            linarith
        exact hant ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
      have hE0_nonneg : 0 ≤ E_q 0 := by dsimp [E_q]; positivity
      let B₁ : ℝ := √(2 * E_q 0 / γ) + 1
      let B₂ : ℝ := √(2 * E_q 0) + 1
      let K : Set (ℝ × ℝ × ℝ) := Icc r₀ (r₀ + T_max) ×ˢ (Icc (-B₁) B₁ ×ˢ Icc (-B₂) B₂)
      have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
      have hK_sub : K ⊆ radialPhaseDomain := fun x hx ↦ lt_of_lt_of_le hr₀_pos hx.1.1
      obtain ⟨t₀, ht₀, hout⟩ := hexit K hK_comp hK_sub
      refine hout t₀ ⟨le_rfl, ht₀.2⟩ ⟨?_, ?_, ?_⟩
      · rw [hr_eq t₀ ht₀]; exact ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
      · have hle := hE_le t₀ ht₀
        have hpot_nonneg : 0 ≤ κ * |(q t₀).2.1| ^ (p + 1) / (p + 1) := by positivity
        have hkin_nonneg : 0 ≤ ((q t₀).2.2) ^ 2 / 2 := by positivity
        have hsq' : ((q t₀).2.1) ^ 2 ≤ 2 * E_q 0 / γ := by
          rw [le_div_iff₀ hγ]; dsimp [E_q] at hle ⊢; linarith
        have habs : |(q t₀).2.1| ≤ √(2 * E_q 0 / γ) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq'
        exact abs_le.mp (by dsimp [B₁]; linarith)
      · have hle := hE_le t₀ ht₀
        have hpot_nonneg : 0 ≤ κ * |(q t₀).2.1| ^ (p + 1) / (p + 1) := by positivity
        have hmass_nonneg : 0 ≤ γ * ((q t₀).2.1) ^ 2 / 2 := by positivity
        have hsq : ((q t₀).2.2) ^ 2 ≤ 2 * E_q 0 := by dsimp [E_q] at hle ⊢; linarith
        have habs : |(q t₀).2.2| ≤ √(2 * E_q 0) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
        exact abs_le.mp (by dsimp [B₂]; linarith)
  obtain ⟨q, hq⟩ := hex_global
  have hr_global : ∀ t ≥ 0, (q t).1 = r₀ + t := by
    intro t ht
    let g : ℝ → ℝ := fun s ↦ (q s).1 - (r₀ + s)
    have hg_cont : ContinuousOn g (Icc 0 (t + 1)) :=
      ((continuous_fst.comp_continuousOn hq.continuousOn).mono Icc_subset_Ici_self).sub
        (continuousOn_const.add continuousOn_id)
    have hg_deriv : ∀ s ∈ Ioo 0 (t + 1), HasDerivAt g 0 s := fun s hs ↦
      ((hasDerivAt_fst3 (hq.hasDerivAt hs.1)).sub ((hasDerivAt_id s).const_add r₀)).congr_deriv
        (by dsimp [radialVectorField]; ring)
    have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (hg_cont.mono (Icc_subset_Icc_right (by linarith)))
      (fun τ hτ ↦ hg_deriv τ ⟨hτ.1, by linarith [hτ.2]⟩) intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at h0
    have hg0 : g 0 = 0 := by simp [g, hq.apply_zero, q₀]
    linarith
  have hoverlap : EqOn q (fun t ↦ (r₀ + t, Z (r₀ + t), deriv Z (r₀ + t))) (Icc 0 (δ / 4)) := by
    refine ODE.eqOn_Icc_of_locallyLipschitzOn hV_lip (hq.restrict_Icc (by positivity)) ?_
    refine ⟨by positivity, by simp [q₀], fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · change 0 < r₀ + t; linarith [hr₀_pos, ht.1]
    · have hrt_in : r₀ + t ∈ Ioo 0 δ := by
        dsimp [r₀]; exact ⟨by linarith [hδ_pos, ht.1], by linarith [hδ_pos, ht.2]⟩
      have hd1 : HasDerivAt (fun s ↦ r₀ + s) 1 t := (hasDerivAt_id t).const_add r₀
      have hd2 : HasDerivAt (fun s ↦ Z (r₀ + s)) (deriv Z (r₀ + t)) t :=
        (((hZ_c2.of_le one_le_two).differentiable one_ne_zero (r₀ + t)).hasDerivAt.comp t
          hd1).congr_deriv (mul_one _)
      have hd3 : HasDerivAt (fun s ↦ deriv Z (r₀ + s)) (deriv (deriv Z) (r₀ + t)) t := by
        have hc1_dZ : ContDiff ℝ 1 (deriv Z) :=
          (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) Z from hZ_c2)).2.2
        exact ((hc1_dZ.differentiable one_ne_zero (r₀ + t)).hasDerivAt.comp t
          hd1).congr_deriv (mul_one _)
      have hode_rt := hZ_ode (r₀ + t) hrt_in
      refine (HasDerivAt.prodMk hd1 (HasDerivAt.prodMk hd2
        (hd3.congr_deriv (by dsimp [radialVectorField]; rw [neg_div]; linarith)))).hasDerivWithinAt
  let Y_ray : ℝ → ℝ := fun r ↦ (q (r - r₀)).2.1
  let W_ray : ℝ → ℝ := fun r ↦ (q (r - r₀)).2.2
  have hdY_ray : ∀ r > r₀, HasDerivAt Y_ray (W_ray r) r := fun r hr ↦ by
    have ht_pos : 0 < r - r₀ := sub_pos.mpr hr
    exact ((hasDerivAt_snd_fst3 (hq.hasDerivAt ht_pos)).comp r
      ((hasDerivAt_id r).sub_const r₀)).congr_deriv (mul_one _)
  have hdW_ray : ∀ r > r₀, HasDerivAt W_ray
      (-((N : ℝ) - 1) / r * W_ray r - γ * Y_ray r - κ * powerNonlin p (Y_ray r)) r := fun r hr ↦ by
    have ht_pos : 0 < r - r₀ := sub_pos.mpr hr
    have hd := (hasDerivAt_snd_snd3 (hq.hasDerivAt ht_pos)).comp r ((hasDerivAt_id r).sub_const r₀)
    have hr_q : (q (r - r₀)).1 = r := by rw [hr_global (r - r₀) ht_pos.le]; ring
    exact hd.congr_deriv (by dsimp [Y_ray, W_ray, radialVectorField]; rw [hr_q]; ring)
  have hY_c2 : ContDiffOn ℝ 2 Y_ray (Ioi r₀) := by
    change ContDiffOn ℝ (1 + 1) Y_ray (Ioi r₀)
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun r hr ↦ (hdY_ray r hr).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hderiv_on : EqOn (deriv Y_ray) W_ray (Ioi r₀) := fun r hr ↦ (hdY_ray r hr).deriv
    refine (contDiffOn_congr hderiv_on).mpr ?_
    rw [contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
    refine ⟨fun r hr ↦ (hdW_ray r hr).differentiableAt.differentiableWithinAt, ?_⟩
    have hcont_rhs : ContinuousOn
        (fun r ↦ -((N : ℝ) - 1) / r * W_ray r - γ * Y_ray r - κ * powerNonlin p (Y_ray r))
        (Ioi r₀) := by
      have hq_cont : ContinuousOn (fun r ↦ q (r - r₀)) (Ioi r₀) :=
        hq.continuousOn.comp (continuousOn_id.sub continuousOn_const)
          fun r (hr : r₀ < r) ↦ sub_nonneg.mpr hr.le
      have hy_c : ContinuousOn Y_ray (Ioi r₀) :=
        (continuous_fst.comp continuous_snd).comp_continuousOn hq_cont
      have hw_c : ContinuousOn W_ray (Ioi r₀) :=
        (continuous_snd.comp continuous_snd).comp_continuousOn hq_cont
      exact (((continuousOn_const.div continuousOn_id fun _ (hr : r₀ < _) ↦
        (hr₀_pos.trans hr).ne').mul hw_c).sub (continuousOn_const.mul hy_c)).sub
        (continuousOn_const.mul ((contDiff_one_powerNonlin hp).continuous.comp_continuousOn hy_c))
    refine hcont_rhs.congr fun r hr ↦ ?_
    rw [derivWithin_of_isOpen isOpen_Ioi hr]
    exact (hdW_ray r hr).deriv
  let y : ℝ → ℝ := fun r ↦ if |r| < 3 * δ / 4 then Z r else Y_ray |r|
  have hy_eq_Z : ∀ r ∈ Ioo (-(3 * δ / 4)) (3 * δ / 4), y r = Z r := fun r hr ↦ by
    simp [y, abs_lt.mpr hr]
  have hy_eq_Y : ∀ r > r₀, y r = Y_ray r := by
    intro r hr
    have hr_pos : 0 < r := hr₀_pos.trans hr
    dsimp [y]
    split_ifs with hlt
    · rw [abs_of_pos hr_pos] at hlt
      have ht_mem : r - r₀ ∈ Icc 0 (δ / 4) := by
        dsimp [r₀] at hr ⊢; exact ⟨by linarith, by linarith⟩
      have h2 := congrArg (fun p ↦ p.2.1) (hoverlap ht_mem)
      dsimp [Y_ray] at h2 ⊢; rw [h2]; ring_nf
    · rw [abs_of_pos hr_pos]
  have hy_even : Function.Even y := fun r ↦ by dsimp [y]; rw [abs_neg, hZ_even r]
  have hy_c2 : ContDiff ℝ 2 y := by
    rw [contDiff_iff_contDiffAt]
    intro r
    by_cases hmid : |r| < 3 * δ / 4
    · have hmem : Ioo (-(3 * δ / 4)) (3 * δ / 4) ∈ 𝓝 r :=
        Ioo_mem_nhds (abs_lt.mp hmid).1 (abs_lt.mp hmid).2
      exact (hZ_c2.contDiffAt (x := r)).congr_of_eventuallyEq
        (Filter.mem_of_superset hmem fun s hs ↦ hy_eq_Z s hs)
    · have hgt : r₀ < |r| := by dsimp [r₀]; linarith [hδ_pos, not_lt.mp hmid]
      rcases le_or_gt 0 r with hr0 | hr0
      · rw [abs_of_nonneg hr0] at hgt
        exact (hY_c2.contDiffAt (Ioi_mem_nhds hgt)).congr_of_eventuallyEq
          (Filter.mem_of_superset (Ioi_mem_nhds hgt) fun s hs ↦ hy_eq_Y s hs)
      · rw [abs_of_neg hr0] at hgt
        have hc_neg : ContDiffAt ℝ 2 y (-r) :=
          (hY_c2.contDiffAt (Ioi_mem_nhds hgt)).congr_of_eventuallyEq
            (Filter.mem_of_superset (Ioi_mem_nhds hgt) fun s hs ↦ hy_eq_Y s hs)
        have heq_neg : y = y ∘ Neg.neg := funext fun s ↦ (hy_even s).symm
        rw [heq_neg]; exact hc_neg.comp r contDiff_neg.contDiffAt
  refine ⟨y, hy_c2, hy_even, ?_, fun r hr ↦ ?_⟩
  · rw [hy_eq_Z 0 ⟨by linarith, by positivity⟩, hZ_zero]
  · by_cases hlt : r < 3 * δ / 4
    · have hnhd : Ioo 0 (3 * δ / 4) ∈ 𝓝 r := Ioo_mem_nhds hr hlt
      have hev : y =ᶠ[𝓝 r] Z :=
        Filter.mem_of_superset hnhd fun s hs ↦ hy_eq_Z s ⟨by linarith [hs.1], hs.2⟩
      have hd1 : deriv y =ᶠ[𝓝 r] deriv Z := hev.deriv
      rw [hev.eq_of_nhds, hd1.eq_of_nhds, hd1.deriv_eq]
      exact hZ_ode r ⟨hr, by linarith [hδ_pos]⟩
    · have hgt : r₀ < r := by dsimp [r₀]; linarith [hδ_pos, not_lt.mp hlt]
      have hev : y =ᶠ[𝓝 r] Y_ray :=
        Filter.mem_of_superset (Ioi_mem_nhds hgt) fun s hs ↦ hy_eq_Y s hs
      have hd1_W : deriv Y_ray =ᶠ[𝓝 r] W_ray :=
        Filter.mem_of_superset (Ioi_mem_nhds hgt) fun s hs ↦ (hdY_ray s hs).deriv
      have hd1 : deriv y =ᶠ[𝓝 r] W_ray := hev.deriv.trans hd1_W
      have hd2 : deriv (deriv y) r =
          -((N : ℝ) - 1) / r * W_ray r - γ * Y_ray r - κ * powerNonlin p (Y_ray r) :=
        hd1.deriv_eq.trans (hdW_ray r hgt).deriv
      rw [hev.eq_of_nhds, hd1.eq_of_nhds, hd2]; ring

/-! ### 3. Public `radialShootSol` Definition and Core Regularity / Origin API -/

/-- Global even `C²(ℝ)` solution of the radial shooting initial-value problem
`y''(r) + ((N - 1) / r) y'(r) + γ y(r) + κ |y(r)|^(p - 1) y(r) = 0` (`r > 0`) with `y(0) = y₀`
and `y'(0) = 0`. -/
noncomputable def radialShootSol (N : ℕ) (p γ κ y₀ : ℝ) : ℝ → ℝ :=
  if h : 3 ≤ N ∧ 1 < p ∧ 0 < γ ∧ 0 ≤ κ then
    Classical.choose (exists_isGlobalRadialShootSol h.1 h.2.1 h.2.2.1 h.2.2.2 y₀)
  else
    fun _ ↦ y₀

/-- For `N ≥ 3`, `p > 1`, `γ > 0`, and `κ ≥ 0`, `radialShootSol N p γ κ y₀` is a global even
`C²(ℝ)` solution of the radial shooting ODE with `radialShootSol N p γ κ y₀ 0 = y₀`. -/
theorem isGlobalRadialShootSol_radialShootSol {N : ℕ} {p γ κ : ℝ} (hN : 3 ≤ N) (hp : 1 < p)
    (hγ : 0 < γ) (hκ : 0 ≤ κ) (y₀ : ℝ) :
    IsGlobalRadialShootSol N p γ κ y₀ (radialShootSol N p γ κ y₀) := by
  have hcond : 3 ≤ N ∧ 1 < p ∧ 0 < γ ∧ 0 ≤ κ := ⟨hN, hp, hγ, hκ⟩
  simp only [radialShootSol, hcond]
  exact Classical.choose_spec (exists_isGlobalRadialShootSol hN hp hγ hκ y₀)

/-- `radialShootSol N p γ κ y₀` is `C²` on all of `ℝ`. -/
theorem contDiff_two_radialShootSol {N : ℕ} {p γ κ : ℝ} (hN : 3 ≤ N) (hp : 1 < p) (hγ : 0 < γ)
    (hκ : 0 ≤ κ) (y₀ : ℝ) :
    ContDiff ℝ 2 (radialShootSol N p γ κ y₀) :=
  (isGlobalRadialShootSol_radialShootSol hN hp hγ hκ y₀).1

/-- `radialShootSol N p γ κ y₀` is an even function on `ℝ`. -/
theorem even_radialShootSol {N : ℕ} {p γ κ : ℝ} (hN : 3 ≤ N) (hp : 1 < p) (hγ : 0 < γ)
    (hκ : 0 ≤ κ) (y₀ : ℝ) :
    Function.Even (radialShootSol N p γ κ y₀) :=
  (isGlobalRadialShootSol_radialShootSol hN hp hγ hκ y₀).2.1

/-- Initial value `radialShootSol N p γ κ y₀ 0 = y₀` at the origin. -/
@[simp]
theorem radialShootSol_zero {N : ℕ} {p γ κ : ℝ} (hN : 3 ≤ N) (hp : 1 < p) (hγ : 0 < γ)
    (hκ : 0 ≤ κ) (y₀ : ℝ) :
    radialShootSol N p γ κ y₀ 0 = y₀ :=
  (isGlobalRadialShootSol_radialShootSol hN hp hγ hκ y₀).2.2.1

/-- Vanishing first derivative `deriv (radialShootSol N p γ κ y₀) 0 = 0` at the origin. -/
@[simp]
theorem deriv_radialShootSol_zero {N : ℕ} {p γ κ : ℝ} (hN : 3 ≤ N) (hp : 1 < p) (hγ : 0 < γ)
    (hκ : 0 ≤ κ) (y₀ : ℝ) :
    deriv (radialShootSol N p γ κ y₀) 0 = 0 :=
  deriv_zero_of_even
    ((contDiff_two_radialShootSol hN hp hγ hκ y₀).of_le one_le_two |>.differentiable one_ne_zero)
    (even_radialShootSol hN hp hγ hκ y₀)

/-- Oddness `deriv (radialShootSol N p γ κ y₀) (-r) = -deriv (radialShootSol N p γ κ y₀) r` of the
first derivative on `ℝ`. -/
theorem deriv_radialShootSol_neg {N : ℕ} {p γ κ : ℝ} (hN : 3 ≤ N) (hp : 1 < p) (hγ : 0 < γ)
    (hκ : 0 ≤ κ) (y₀ r : ℝ) :
    deriv (radialShootSol N p γ κ y₀) (-r) = -deriv (radialShootSol N p γ κ y₀) r :=
  deriv_neg_even
    ((contDiff_two_radialShootSol hN hp hγ hκ y₀).of_le one_le_two |>.differentiable one_ne_zero)
    (even_radialShootSol hN hp hγ hκ y₀) r

/-- `radialShootSol N p γ κ y₀` satisfies the radial shooting ODE at every `r > 0`. -/
theorem radialShootSol_ode {N : ℕ} {p γ κ : ℝ} (hN : 3 ≤ N) (hp : 1 < p) (hγ : 0 < γ)
    (hκ : 0 ≤ κ) (y₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (radialShootSol N p γ κ y₀)) r +
      ((N : ℝ) - 1) / r * deriv (radialShootSol N p γ κ y₀) r +
      γ * radialShootSol N p γ κ y₀ r +
      κ * powerNonlin p (radialShootSol N p γ κ y₀ r) = 0 :=
  (isGlobalRadialShootSol_radialShootSol hN hp hγ hκ y₀).2.2.2 r hr

/-- Exact second derivative of `radialShootSol N p γ κ y₀` at the singular origin `r = 0`:
`-N y''(0) = γ y₀ + κ |y₀|^(p - 1) y₀`. -/
theorem deriv_two_radialShootSol_zero {N : ℕ} {p γ κ : ℝ} (hN : 3 ≤ N) (hp : 1 < p) (hγ : 0 < γ)
    (hκ : 0 ≤ κ) (y₀ : ℝ) :
    -(N : ℝ) * deriv (deriv (radialShootSol N p γ κ y₀)) 0 =
      γ * y₀ + κ * powerNonlin p y₀ := by
  have hy_c2 := contDiff_two_radialShootSol hN hp hγ hκ y₀
  have hc1_dy : ContDiff ℝ 1 (deriv (radialShootSol N p γ κ y₀)) :=
    (contDiff_succ_iff_deriv.mp
      (show ContDiff ℝ (1 + 1) (radialShootSol N p γ κ y₀) from hy_c2)).2.2
  have hd2_cont : Continuous (deriv (deriv (radialShootSol N p γ κ y₀))) :=
    hc1_dy.continuous_deriv le_rfl
  have hd_at_0 : HasDerivAt (deriv (radialShootSol N p γ κ y₀))
      (deriv (deriv (radialShootSol N p γ κ y₀)) 0) 0 :=
    (hc1_dy.differentiable one_ne_zero 0).hasDerivAt
  have hslope_pos : Tendsto (fun r : ℝ ↦ deriv (radialShootSol N p γ κ y₀) r / r) (𝓝[>] 0)
      (𝓝 (deriv (deriv (radialShootSol N p γ κ y₀)) 0)) := by
    refine ((hasDerivAt_iff_tendsto_slope_left_right.mp hd_at_0).2).congr fun r ↦ ?_
    rw [slope_def_field, deriv_radialShootSol_zero hN hp hγ hκ y₀, sub_zero, sub_zero]
  have ht1 : Tendsto (deriv (deriv (radialShootSol N p γ κ y₀))) (𝓝[>] 0)
      (𝓝 (deriv (deriv (radialShootSol N p γ κ y₀)) 0)) :=
    hd2_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun r ↦ ((N : ℝ) - 1) * (deriv (radialShootSol N p γ κ y₀) r / r))
      (𝓝[>] 0) (𝓝 (((N : ℝ) - 1) * deriv (deriv (radialShootSol N p γ κ y₀)) 0)) :=
    tendsto_const_nhds.mul hslope_pos
  have ht3 : Tendsto (fun r ↦ γ * radialShootSol N p γ κ y₀ r +
        κ * powerNonlin p (radialShootSol N p γ κ y₀ r)) (𝓝[>] 0)
      (𝓝 (γ * y₀ + κ * powerNonlin p y₀)) := by
    have hc : Continuous (fun r ↦ γ * radialShootSol N p γ κ y₀ r +
        κ * powerNonlin p (radialShootSol N p γ κ y₀ r)) :=
      (continuous_const.mul hy_c2.continuous).add
        (continuous_const.mul ((contDiff_one_powerNonlin hp).continuous.comp hy_c2.continuous))
    have h0 := hc.continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [radialShootSol_zero hN hp hγ hκ y₀] at h0
  have hsum := (ht1.add ht2).add ht3
  have hzero : Tendsto
      (fun r ↦ (deriv (deriv (radialShootSol N p γ κ y₀)) r +
          ((N : ℝ) - 1) * (deriv (radialShootSol N p γ κ y₀) r / r)) +
        (γ * radialShootSol N p γ κ y₀ r +
          κ * powerNonlin p (radialShootSol N p γ κ y₀ r))) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hode := radialShootSol_ode hN hp hγ hκ y₀ hr
    linarith [show ((N : ℝ) - 1) / r * deriv (radialShootSol N p γ κ y₀) r =
      ((N : ℝ) - 1) * (deriv (radialShootSol N p γ κ y₀) r / r) by ring]
  linarith [tendsto_nhds_unique hsum hzero]

/-! ### 4. Divergence-Form Integral Identity, Stability, and Uniqueness -/

private lemma deriv_eq_integral_of_ode {N : ℕ} {p γ κ R : ℝ} (hN : 3 ≤ N) (hp : 1 < p)
    (hR : 0 < R) {z : ℝ → ℝ} (hz2 : ContDiffOn ℝ 2 z (Ioo 0 R)) (hz1 : ContDiffOn ℝ 1 z (Icc 0 R))
    (hz'0 : derivWithin z (Icc 0 R) 0 = 0)
    (hode : ∀ r ∈ Ioo 0 R, deriv (deriv z) r + ((N : ℝ) - 1) / r * deriv z r +
      γ * z r + κ * powerNonlin p (z r) = 0)
    {s : ℝ} (hs : s ∈ Ioo 0 R) :
    deriv z s = -s ^ (1 - (N : ℝ)) *
      ∫ τ in (0 : ℝ)..s, τ ^ (N - 1) * (γ * z τ + κ * powerNonlin p (z τ)) := by
  let Φ : ℝ → ℝ := fun r ↦ r ^ (N - 1) * derivWithin z (Icc 0 R) r
  have hΦ_cont : ContinuousOn Φ (Icc 0 s) := by
    have hd_cont : ContinuousOn (derivWithin z (Icc 0 R)) (Icc 0 R) :=
      hz1.continuousOn_derivWithin (uniqueDiffOn_Icc hR) le_rfl
    exact ((continuous_id.pow (N - 1)).continuousOn.mul hd_cont).mono
      (Icc_subset_Icc_right hs.2.le)
  have hΦ_zero : Φ 0 = 0 := by simp [Φ, hz'0]
  have hd_eq : ∀ r ∈ Ioo 0 R, derivWithin z (Icc 0 R) r = deriv z r := fun r hr ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)
  let g : ℝ → ℝ := fun τ ↦ γ * z τ + κ * powerNonlin p (z τ)
  have hg_cont : ContinuousOn g (Icc 0 s) :=
    ((continuousOn_const.mul hz1.continuousOn).add
      (continuousOn_const.mul
        ((contDiff_one_powerNonlin hp).continuous.comp_continuousOn hz1.continuousOn))).mono
      (Icc_subset_Icc_right hs.2.le)
  have hΦ_deriv : ∀ r ∈ Ioo 0 s, HasDerivAt Φ (-(r ^ (N - 1) * g r)) r := by
    intro r hr
    have hrR : r ∈ Ioo 0 R := ⟨hr.1, hr.2.trans hs.2⟩
    have hev : Φ =ᶠ[𝓝 r] fun u ↦ u ^ (N - 1) * deriv z u := by
      filter_upwards [Ioo_mem_nhds hrR.1 hrR.2] with u hu
      dsimp [Φ]; rw [hd_eq u hu]
    have hdz_diff : DifferentiableAt ℝ (deriv z) r := by
      have hc1 : ContDiffOn ℝ 1 (deriv z) (Ioo 0 R) :=
        ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp
          (show ContDiffOn ℝ (1 + 1) z (Ioo 0 R) from hz2)).2.2
      exact (hc1.contDiffAt (Ioo_mem_nhds hrR.1 hrR.2)).differentiableAt one_ne_zero
    have hp1 : HasDerivAt (fun u : ℝ ↦ u ^ (N - 1)) (((N : ℝ) - 1) * r ^ (N - 2)) r := by
      have hp0 := hasDerivAt_pow (N - 1) r
      have hidx : (N - 1) - 1 = N - 2 := by omega
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      rwa [hidx, hcast] at hp0
    have hprod : HasDerivAt (fun u ↦ u ^ (N - 1) * deriv z u)
        (((N : ℝ) - 1) * r ^ (N - 2) * deriv z r + r ^ (N - 1) * deriv (deriv z) r) r :=
      hp1.mul hdz_diff.hasDerivAt
    refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
    have hode_r := hode r hrR
    have hpow_split : r ^ (N - 1) = r ^ (N - 2) * r := by
      rw [show N - 1 = (N - 2) + 1 by omega, pow_succ]
    have hr_ne : r ≠ 0 := hr.1.ne'
    have hdiv_r : r * (((N : ℝ) - 1) / r * deriv z r) = ((N : ℝ) - 1) * deriv z r := by
      field_simp
    dsimp [g]; rw [hpow_split]
    linear_combination r ^ (N - 2) * (r * hode_r) - r ^ (N - 2) * hdiv_r
  have hint_cont : ContinuousOn (fun τ ↦ -(τ ^ (N - 1) * g τ)) (Icc 0 s) :=
    ((continuous_id.pow (N - 1)).continuousOn.mul hg_cont).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1.le hΦ_cont hΦ_deriv
    (hint_cont.intervalIntegrable_of_Icc hs.1.le)
  rw [hΦ_zero, sub_zero, intervalIntegral.integral_neg] at hftc
  have hΦ_s : Φ s = s ^ (N - 1) * deriv z s := by dsimp [Φ]; rw [hd_eq s hs]
  rw [hΦ_s] at hftc
  have hmul : s ^ (1 - (N : ℝ)) * (s ^ (N - 1) * deriv z s) =
      s ^ (1 - (N : ℝ)) * (-∫ τ in (0 : ℝ)..s, τ ^ (N - 1) * g τ) :=
    congrArg (fun x ↦ s ^ (1 - (N : ℝ)) * x) hftc.symm
  rw [← mul_assoc, rpow_one_sub_mul_pow_eq_one (by omega) hs.1, one_mul] at hmul
  linarith

/-- Divergence-form integral representation for the first derivative of `radialShootSol` on
`(0, ∞)`. -/
theorem deriv_radialShootSol_eq_integral {N : ℕ} {p γ κ : ℝ} (hN : 3 ≤ N) (hp : 1 < p)
    (hγ : 0 < γ) (hκ : 0 ≤ κ) (y₀ : ℝ) {s : ℝ} (hs : 0 < s) :
    deriv (radialShootSol N p γ κ y₀) s =
      -s ^ (1 - (N : ℝ)) * ∫ τ in (0 : ℝ)..s,
        τ ^ (N - 1) * (γ * radialShootSol N p γ κ y₀ τ +
          κ * powerNonlin p (radialShootSol N p γ κ y₀ τ)) := by
  let y := radialShootSol N p γ κ y₀
  have hy2 := contDiff_two_radialShootSol hN hp hγ hκ y₀
  have hR : 0 < s + 1 := by linarith
  have hz'0 : derivWithin y (Icc 0 (s + 1)) 0 = 0 := by
    have hd0 := ((hy2.of_le one_le_two).differentiable one_ne_zero 0).hasDerivAt
    rw [hd0.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hR) 0 ⟨le_rfl, hR.le⟩)]
    exact deriv_radialShootSol_zero hN hp hγ hκ y₀
  exact deriv_eq_integral_of_ode hN hp hR hy2.contDiffOn (hy2.of_le one_le_two).contDiffOn hz'0
    (fun r hr ↦ radialShootSol_ode hN hp hγ hκ y₀ hr.1) ⟨hs, by linarith⟩

/-- Unified Gronwall stability estimate on `[0, L]` for two `C¹([0, L])` curves satisfying the
divergence-form integral representation on `(0, L]` with parameter perturbation `η ≥ 0`. -/
private lemma gronwall_stability_of_integral_deriv {N : ℕ} {L C η : ℝ} (hN : 3 ≤ N) (hL : 0 ≤ L)
    (hC : 0 ≤ C) (hη : 0 ≤ η) {z₁ z₂ F₁ F₂ : ℝ → ℝ}
    (hz₁ : ContDiffOn ℝ 1 z₁ (Icc 0 L)) (hz₂ : ContDiffOn ℝ 1 z₂ (Icc 0 L))
    (hF₁ : ContinuousOn F₁ (Icc 0 L)) (hF₂ : ContinuousOn F₂ (Icc 0 L))
    (hF_diff : ∀ τ ∈ Icc 0 L, |F₁ τ - F₂ τ| ≤ η + C * |z₁ τ - z₂ τ|)
    (hd₁ : ∀ s ∈ Ioo 0 L, deriv z₁ s =
      -s ^ (1 - (N : ℝ)) * ∫ τ in (0 : ℝ)..s, τ ^ (N - 1) * F₁ τ)
    (hd₂ : ∀ s ∈ Ioo 0 L, deriv z₂ s =
      -s ^ (1 - (N : ℝ)) * ∫ τ in (0 : ℝ)..s, τ ^ (N - 1) * F₂ τ) :
    let ε := |z₁ 0 - z₂ 0| + L ^ 2 * η
    let b := gronwallBound 0 (C * L) ε L
    (∀ s ∈ Icc 0 L, |z₁ s - z₂ s| ≤ ε + C * L * b) ∧
      (∀ s ∈ Ioo 0 L, |deriv z₁ s - deriv z₂ s| ≤ L * η + C * b) := by
  let ε : ℝ := |z₁ 0 - z₂ 0| + L ^ 2 * η
  let b : ℝ := gronwallBound 0 (C * L) ε L
  have hε_nonneg : 0 ≤ ε := by positivity
  let diff_abs : ℝ → ℝ := fun τ ↦ |z₁ (max 0 (min L τ)) - z₂ (max 0 (min L τ))|
  have hdiff_cont : Continuous diff_abs :=
    continuous_abs.comp <|
      (hz₁.continuousOn.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        fun τ ↦ ⟨le_max_left _ _, max_le hL (min_le_left _ _)⟩).sub
      (hz₂.continuousOn.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        fun τ ↦ ⟨le_max_left _ _, max_le hL (min_le_left _ _)⟩)
  let W : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, diff_abs τ
  have hdW : ∀ s, HasDerivAt W (diff_abs s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hdiff_cont.intervalIntegrable 0 s)
      (hdiff_cont.stronglyMeasurableAtFilter _ _) hdiff_cont.continuousAt
  have hW_nonneg : ∀ s ∈ Icc 0 L, 0 ≤ W s := fun s hs ↦
    intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ abs_nonneg _
  have hW_mono : MonotoneOn W (Icc 0 L) := fun s₁ hs₁ s₂ hs₂ h12 ↦
    intervalIntegral.integral_mono_interval le_rfl hs₁.1 h12
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) (hdiff_cont.intervalIntegrable 0 s₂)
  have hderiv_diff_le : ∀ s ∈ Ioo 0 L, |deriv z₁ s - deriv z₂ s| ≤ L * η + C * W s := by
    intro s hs
    have hs_mem : Icc 0 s ⊆ Icc 0 L := Icc_subset_Icc_right hs.2.le
    rw [hd₁ s hs, hd₂ s hs]
    have hrew : (-s ^ (1 - (N : ℝ)) * ∫ τ in (0 : ℝ)..s, τ ^ (N - 1) * F₁ τ) -
        (-s ^ (1 - (N : ℝ)) * ∫ τ in (0 : ℝ)..s, τ ^ (N - 1) * F₂ τ) =
        -s ^ (1 - (N : ℝ)) * ∫ τ in (0 : ℝ)..s, τ ^ (N - 1) * (F₁ τ - F₂ τ) := by
      have hi1 : IntervalIntegrable (fun τ ↦ τ ^ (N - 1) * F₁ τ) volume 0 s :=
        ((continuous_id.pow (N - 1)).continuousOn.mul (hF₁.mono hs_mem)).intervalIntegrable_of_Icc
          hs.1.le
      have hi2 : IntervalIntegrable (fun τ ↦ τ ^ (N - 1) * F₂ τ) volume 0 s :=
        ((continuous_id.pow (N - 1)).continuousOn.mul (hF₂.mono hs_mem)).intervalIntegrable_of_Icc
          hs.1.le
      have hsub := intervalIntegral.integral_sub hi1 hi2
      simp_rw [← mul_sub] at hsub
      rw [hsub]; ring
    rw [hrew, abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
    have hint_le : |∫ τ in (0 : ℝ)..s, τ ^ (N - 1) * (F₁ τ - F₂ τ)| ≤
        s ^ (N - 1) * (s * η + C * W s) := by
      have hf_cont : ContinuousOn (fun τ ↦ τ ^ (N - 1) * (F₁ τ - F₂ τ)) (Icc 0 s) :=
        (continuous_id.pow (N - 1)).continuousOn.mul ((hF₁.sub hF₂).mono hs_mem)
      have hg_cont : ContinuousOn (fun τ ↦ s ^ (N - 1) * (η + C * diff_abs τ)) (Icc 0 s) :=
        continuousOn_const.mul
          (continuousOn_const.add (continuous_const.mul hdiff_cont).continuousOn)
      have hpt : ∀ τ ∈ Icc 0 s, |τ ^ (N - 1) * (F₁ τ - F₂ τ)| ≤
          s ^ (N - 1) * (η + C * diff_abs τ) := by
        intro τ hτ
        rw [abs_mul, abs_of_nonneg (pow_nonneg hτ.1 _)]
        have hpow : τ ^ (N - 1) ≤ s ^ (N - 1) := pow_le_pow_left₀ hτ.1 hτ.2 (N - 1)
        have hτL : τ ∈ Icc 0 L := hs_mem hτ
        have hd_eq : diff_abs τ = |z₁ τ - z₂ τ| := by
          dsimp [diff_abs]; rw [min_eq_right hτL.2, max_eq_right hτL.1]
        rw [hd_eq]
        exact mul_le_mul hpow (hF_diff τ hτL) (abs_nonneg _) (pow_nonneg hs.1.le _)
      have h1 : ‖∫ τ in (0 : ℝ)..s, τ ^ (N - 1) * (F₁ τ - F₂ τ)‖ ≤
          ∫ τ in (0 : ℝ)..s, ‖τ ^ (N - 1) * (F₁ τ - F₂ τ)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hs.1.le
      have h2 : ∫ τ in (0 : ℝ)..s, ‖τ ^ (N - 1) * (F₁ τ - F₂ τ)‖ ≤
          ∫ τ in (0 : ℝ)..s, s ^ (N - 1) * (η + C * diff_abs τ) :=
        intervalIntegral.integral_mono_on hs.1.le
          (hf_cont.norm.intervalIntegrable_of_Icc hs.1.le)
          (hg_cont.intervalIntegrable_of_Icc hs.1.le) fun τ hτ ↦ by
            simpa [Real.norm_eq_abs] using hpt τ hτ
      have h3 : (∫ τ in (0 : ℝ)..s, s ^ (N - 1) * (η + C * diff_abs τ)) =
          s ^ (N - 1) * (s * η + C * W s) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (f := fun _ ↦ η) (g := fun τ ↦ C * diff_abs τ)
            intervalIntegrable_const ((continuous_const.mul hdiff_cont).intervalIntegrable 0 s),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
        simp [W, smul_eq_mul]
      rw [Real.norm_eq_abs] at h1; linarith
    calc
      s ^ (1 - (N : ℝ)) * |∫ τ in (0 : ℝ)..s, τ ^ (N - 1) * (F₁ τ - F₂ τ)|
        ≤ s ^ (1 - (N : ℝ)) * (s ^ (N - 1) * (s * η + C * W s)) :=
          mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hs.1.le _)
      _ = s * η + C * W s := by
          rw [← mul_assoc, rpow_one_sub_mul_pow_eq_one (by omega) hs.1, one_mul]
      _ ≤ L * η + C * W s := by gcongr; exact hs.2.le
  have hval_diff_le : ∀ s ∈ Icc 0 L, |z₁ s - z₂ s| ≤ ε + C * L * W s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · have hW0 : W 0 = 0 := by simp [W]
      rw [hW0]; dsimp [ε]; nlinarith
    · let f : ℝ → ℝ := fun u ↦ z₁ u - z₂ u
      have hf_cont : ContinuousOn f (Icc 0 s) :=
        (hz₁.continuousOn.sub hz₂.continuousOn).mono (Icc_subset_Icc_right hs.2)
      have hf_deriv : ∀ u ∈ Ioo 0 s, HasDerivAt f (deriv z₁ u - deriv z₂ u) u := fun u hu ↦ by
        have huL : Icc 0 L ∈ 𝓝 u := Icc_mem_nhds hu.1 (hu.2.trans_le hs.2)
        exact (((hz₁.contDiffAt huL).differentiableAt one_ne_zero).hasDerivAt).sub
          (((hz₂.contDiffAt huL).differentiableAt one_ne_zero).hasDerivAt)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun u ↦ deriv z₁ u - deriv z₂ u)
        hs_pos hf_cont hf_deriv
      have hc_L : c ∈ Ioo 0 L := ⟨hc.1, hc.2.trans_le hs.2⟩
      have hWc_le : W c ≤ W s := hW_mono ⟨hc.1.le, hc_L.2.le⟩ hs hc.2.le
      have hsub_eq : f s - f 0 = s * (deriv z₁ c - deriv z₂ c) := by
        rw [sub_zero] at hslope
        exact (eq_div_iff hs_pos.ne').mp hslope |>.symm |>.trans (mul_comm _ _)
      have hsub_abs : |f s - f 0| ≤ L ^ 2 * η + C * L * W s := by
        rw [hsub_eq, abs_mul, abs_of_pos hs_pos]
        calc
          s * |deriv z₁ c - deriv z₂ c| ≤ s * (L * η + C * W c) :=
            mul_le_mul_of_nonneg_left (hderiv_diff_le c hc_L) hs_pos.le
          _ ≤ s * (L * η + C * W s) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hWc_le hC))
              hs_pos.le
          _ ≤ L * (L * η + C * W s) :=
            mul_le_mul_of_nonneg_right hs.2
              (add_nonneg (mul_nonneg hL hη) (mul_nonneg hC (hW_nonneg s hs)))
          _ = L ^ 2 * η + C * L * W s := by ring
      calc
        |z₁ s - z₂ s| = |(f s - f 0) + f 0| := by dsimp [f]; ring_nf
        _ ≤ |f s - f 0| + |f 0| := abs_add_le _ _
        _ ≤ (L ^ 2 * η + C * L * W s) + |z₁ 0 - z₂ 0| := add_le_add hsub_abs le_rfl
        _ = ε + C * L * W s := by dsimp [ε]; ring
  have hW_le_b : ∀ s ∈ Icc 0 L, W s ≤ b := by
    have hW_cont : ContinuousOn W (Icc 0 L) :=
      (Differentiable.continuous fun s ↦ (hdW s).differentiableAt).continuousOn
    have hW0 : ‖W 0‖ ≤ 0 := by simp [W]
    have hW_bd : ∀ s ∈ Ico 0 L, ‖diff_abs s‖ ≤ (C * L) * ‖W s‖ + ε := by
      intro s hs
      have hs_Icc : s ∈ Icc 0 L := ⟨hs.1, hs.2.le⟩
      have hd_s : ‖diff_abs s‖ = |z₁ s - z₂ s| := by
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _), min_eq_right hs_Icc.2,
          max_eq_right hs_Icc.1]
      rw [hd_s, Real.norm_eq_abs, abs_of_nonneg (hW_nonneg s hs_Icc)]
      linarith [hval_diff_le s hs_Icc]
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hW_cont
      (fun s _ ↦ (hdW s).hasDerivWithinAt) hW0 hW_bd
    intro s hs
    have hs_norm : W s ≤ gronwallBound 0 (C * L) ε s := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hW_nonneg s hs)] using hgron s hs
    exact hs_norm.trans (gronwallBound_mono le_rfl hε_nonneg (mul_nonneg hC hL) hs.2)
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · exact (hval_diff_le s hs).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hW_le_b s hs) (mul_nonneg hC hL)))
  · exact (hderiv_diff_le s hs).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hW_le_b s ⟨hs.1.le, hs.2.le⟩) hC))

private lemma gronwallBound_zero_le_mul_exp_aux {K ε x : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    gronwallBound 0 K ε x ≤ ε * x * Real.exp (K * x) := by
  rcases eq_or_lt_of_le hK with rfl | hK_pos
  · simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hK_pos.ne']
    dsimp only; rw [zero_mul, zero_add]
    have hexp_bound : Real.exp (K * x) - 1 ≤ (K * x) * Real.exp (K * x) := by
      have h1 := Real.add_one_le_exp (-(K * x))
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (K * x)).le
      rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      linarith
    have hdiv : (Real.exp (K * x) - 1) / K ≤ x * Real.exp (K * x) := by
      rw [div_le_iff₀ hK_pos]; linarith
    calc
      ε / K * (Real.exp (K * x) - 1) = ε * ((Real.exp (K * x) - 1) / K) := by ring
      _ ≤ ε * (x * Real.exp (K * x)) := mul_le_mul_of_nonneg_left hdiv hε
      _ = ε * x * Real.exp (K * x) := by ring

/-- Quantitative Gronwall `C¹([0, L])` perturbation estimate between two global radial shooting
solutions bounded in amplitude by `B` on `[0, L]`. -/
theorem radialShootSol_stability_on_Icc {N : ℕ} {p γ₁ κ₁ y₁ γ₂ κ₂ y₂ L B : ℝ}
    (hN : 3 ≤ N) (hp : 1 < p) (hγ₁ : 0 < γ₁) (hκ₁ : 0 ≤ κ₁) (hγ₂ : 0 < γ₂) (hκ₂ : 0 ≤ κ₂)
    (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hb₁ : ∀ τ ∈ Icc 0 L, |radialShootSol N p γ₁ κ₁ y₁ τ| ≤ B)
    (hb₂ : ∀ τ ∈ Icc 0 L, |radialShootSol N p γ₂ κ₂ y₂ τ| ≤ B) :
    let η := |γ₁ - γ₂| * B + |κ₁ - κ₂| * B ^ p
    let C := γ₂ + κ₂ * p * B ^ (p - 1)
    let ε := |y₁ - y₂| + L ^ 2 * η
    let b := ε * L * Real.exp (C * L ^ 2)
    (∀ s ∈ Icc 0 L,
      |radialShootSol N p γ₁ κ₁ y₁ s - radialShootSol N p γ₂ κ₂ y₂ s| ≤ ε + C * L * b) ∧
    (∀ s ∈ Icc 0 L,
      |deriv (radialShootSol N p γ₁ κ₁ y₁) s - deriv (radialShootSol N p γ₂ κ₂ y₂) s| ≤
        L * η + C * b) := by
  let z₁ := radialShootSol N p γ₁ κ₁ y₁
  let z₂ := radialShootSol N p γ₂ κ₂ y₂
  let η : ℝ := |γ₁ - γ₂| * B + |κ₁ - κ₂| * B ^ p
  let C : ℝ := γ₂ + κ₂ * p * B ^ (p - 1)
  let ε : ℝ := |y₁ - y₂| + L ^ 2 * η
  let b : ℝ := ε * L * Real.exp (C * L ^ 2)
  have hη : 0 ≤ η := by positivity
  have hC : 0 ≤ C := by positivity
  have hε : 0 ≤ ε := by positivity
  have hz₁_c2 := contDiff_two_radialShootSol hN hp hγ₁ hκ₁ y₁
  have hz₂_c2 := contDiff_two_radialShootSol hN hp hγ₂ hκ₂ y₂
  let F₁ : ℝ → ℝ := fun τ ↦ γ₁ * z₁ τ + κ₁ * powerNonlin p (z₁ τ)
  let F₂ : ℝ → ℝ := fun τ ↦ γ₂ * z₂ τ + κ₂ * powerNonlin p (z₂ τ)
  have hF₁_cont : Continuous F₁ := (continuous_const.mul hz₁_c2.continuous).add
    (continuous_const.mul ((contDiff_one_powerNonlin hp).continuous.comp hz₁_c2.continuous))
  have hF₂_cont : Continuous F₂ := (continuous_const.mul hz₂_c2.continuous).add
    (continuous_const.mul ((contDiff_one_powerNonlin hp).continuous.comp hz₂_c2.continuous))
  have hF_diff : ∀ τ ∈ Icc 0 L, |F₁ τ - F₂ τ| ≤ η + C * |z₁ τ - z₂ τ| := fun τ hτ ↦ by
    have hsplit : F₁ τ - F₂ τ = ((γ₁ - γ₂) * z₁ τ + (κ₁ - κ₂) * powerNonlin p (z₁ τ)) +
        (shootForce p γ₂ κ₂ (z₁ τ) - shootForce p γ₂ κ₂ (z₂ τ)) := by
      dsimp [F₁, F₂, shootForce]; ring
    have h1 : |(γ₁ - γ₂) * z₁ τ + (κ₁ - κ₂) * powerNonlin p (z₁ τ)| ≤ η :=
      (abs_add_le _ _).trans <| by
        dsimp [η]; rw [abs_mul, abs_mul, abs_powerNonlin hp]; gcongr <;> exact hb₁ τ hτ
    rw [hsplit]
    exact (abs_add_le _ _).trans
      (add_le_add h1 (abs_shootForce_sub_le hp hγ₂.le hκ₂ (hb₁ τ hτ) (hb₂ τ hτ)))
  have hz₀_eq : |z₁ 0 - z₂ 0| = |y₁ - y₂| := by
    simp [z₁, z₂, radialShootSol_zero hN hp hγ₁ hκ₁ y₁, radialShootSol_zero hN hp hγ₂ hκ₂ y₂]
  have hstab := gronwall_stability_of_integral_deriv hN hL hC hη
    (hz₁_c2.of_le one_le_two).contDiffOn (hz₂_c2.of_le one_le_two).contDiffOn
    hF₁_cont.continuousOn hF₂_cont.continuousOn hF_diff
    (fun s hs ↦ deriv_radialShootSol_eq_integral hN hp hγ₁ hκ₁ y₁ hs.1)
    (fun s hs ↦ deriv_radialShootSol_eq_integral hN hp hγ₂ hκ₂ y₂ hs.1)
  have hb₀_le : gronwallBound 0 (C * L) ε L ≤ b := by
    simpa [b, ε, sq, mul_assoc] using gronwallBound_zero_le_mul_exp_aux (mul_nonneg hC hL) hε
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hval := hstab.1 s hs
    rw [hz₀_eq] at hval
    exact hval.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb₀_le (mul_nonneg hC hL)))
  · rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · change |deriv z₁ 0 - deriv z₂ 0| ≤ L * η + C * b
      rw [deriv_radialShootSol_zero hN hp hγ₁ hκ₁ y₁,
        deriv_radialShootSol_zero hN hp hγ₂ hκ₂ y₂, sub_self, abs_zero]
      positivity
    · have hIoo_le : ∀ u ∈ Ioo 0 L, |deriv z₁ u - deriv z₂ u| ≤ L * η + C * b := fun u hu ↦ by
        have hd := hstab.2 u hu; rw [hz₀_eq] at hd
        exact hd.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb₀_le hC))
      rcases lt_or_eq_of_le hs.2 with hs_lt | rfl
      · exact hIoo_le s ⟨hs_pos, hs_lt⟩
      · have hd1_c : Continuous (deriv z₁) :=
          ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) z₁ from hz₁_c2)).2.2).continuous
        have hd2_c : Continuous (deriv z₂) :=
          ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) z₂ from hz₂_c2)).2.2).continuous
        have hcl : s ∈ closure (Ioo 0 s) := by rw [closure_Ioo hs_pos.ne]; exact ⟨hs_pos.le, le_rfl⟩
        exact ContinuousWithinAt.closure_le hcl
          (continuous_abs.comp (hd1_c.sub hd2_c)).continuousWithinAt
          continuousWithinAt_const hIoo_le

/-- Uniqueness on `[0, R]` (`R > 0`) for the singular radial initial-value problem: any curve
`z ∈ C²((0, R)) ∩ C¹([0, R])` with `z(0) = y₀`, `derivWithin z [0, R] 0 = 0`, and solving the
radial shooting ODE on `(0, R)` agrees with `radialShootSol N p γ κ y₀` throughout `[0, R]`. -/
theorem eqOn_radialShootSol_of_ode {N : ℕ} {p γ κ y₀ R : ℝ} (hN : 3 ≤ N) (hp : 1 < p)
    (hγ : 0 < γ) (hκ : 0 ≤ κ) (hR : 0 < R) {z : ℝ → ℝ}
    (hz2 : ContDiffOn ℝ 2 z (Ioo 0 R)) (hz1 : ContDiffOn ℝ 1 z (Icc 0 R))
    (hz0 : z 0 = y₀) (hz'0 : derivWithin z (Icc 0 R) 0 = 0)
    (hode : ∀ r ∈ Ioo 0 R, deriv (deriv z) r + ((N : ℝ) - 1) / r * deriv z r +
      γ * z r + κ * powerNonlin p (z r) = 0) :
    Set.EqOn z (radialShootSol N p γ κ y₀) (Icc 0 R) := by
  let y := radialShootSol N p γ κ y₀
  have hy2 := contDiff_two_radialShootSol hN hp hγ hκ y₀
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (ContinuousOn.sup (continuous_abs.comp_continuousOn hz1.continuousOn)
      (continuous_abs.comp_continuousOn hy2.continuous.continuousOn))
  let B : ℝ := max B₀ 0
  have hmax_le : ∀ τ ∈ Icc 0 R, max |z τ| |y τ| ≤ B := fun τ hτ ↦ by
    have h := hB₀ τ hτ
    rw [Real.norm_eq_abs] at h; dsimp at h
    rw [abs_of_nonneg (le_max_of_le_left (abs_nonneg _))] at h
    exact h.trans (le_max_left _ _)
  let C : ℝ := γ + κ * p * B ^ (p - 1)
  have hC : 0 ≤ C := by have : 0 ≤ B := le_max_right _ _; positivity
  have hF₁_cont : ContinuousOn (fun τ ↦ γ * z τ + κ * powerNonlin p (z τ)) (Icc 0 R) :=
    (continuousOn_const.mul hz1.continuousOn).add (continuousOn_const.mul
      ((contDiff_one_powerNonlin hp).continuous.comp_continuousOn hz1.continuousOn))
  have hF₂_cont : ContinuousOn (fun τ ↦ γ * y τ + κ * powerNonlin p (y τ)) (Icc 0 R) :=
    (continuousOn_const.mul hy2.continuous.continuousOn).add (continuousOn_const.mul
      ((contDiff_one_powerNonlin hp).continuous.comp_continuousOn hy2.continuous.continuousOn))
  have hF_diff : ∀ τ ∈ Icc 0 R,
      |(γ * z τ + κ * powerNonlin p (z τ)) - (γ * y τ + κ * powerNonlin p (y τ))| ≤
        0 + C * |z τ - y τ| := fun τ hτ ↦ by
    rw [zero_add]
    exact abs_shootForce_sub_le hp hγ.le hκ ((le_max_left _ _).trans (hmax_le τ hτ))
      ((le_max_right _ _).trans (hmax_le τ hτ))
  have hstab := gronwall_stability_of_integral_deriv hN hR.le hC le_rfl
    hz1 (hy2.of_le one_le_two).contDiffOn hF₁_cont hF₂_cont hF_diff
    (fun s hs ↦ deriv_eq_integral_of_ode hN hp hR hz2 hz1 hz'0 hode hs)
    (fun s hs ↦ deriv_radialShootSol_eq_integral hN hp hγ hκ y₀ hs.1)
  intro s hs
  have hval := hstab.1 s hs
  have hε0 : |z 0 - y 0| + R ^ 2 * 0 = 0 := by
    simp [y, hz0, radialShootSol_zero hN hp hγ hκ y₀]
  rw [hε0, gronwallBound_ε0_δ0, mul_zero, add_zero] at hval
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hval)

/-- Global uniqueness of even `C²(ℝ)` radial shooting solutions: any `y` satisfying
`IsGlobalRadialShootSol N p γ κ y₀ y` equals `radialShootSol N p γ κ y₀`. -/
theorem eq_radialShootSol_of_isGlobalRadialShootSol {N : ℕ} {p γ κ y₀ : ℝ}
    (hN : 3 ≤ N) (hp : 1 < p) (hγ : 0 < γ) (hκ : 0 ≤ κ) {y : ℝ → ℝ}
    (hy : IsGlobalRadialShootSol N p γ κ y₀ y) :
    y = radialShootSol N p γ κ y₀ := by
  ext r
  let R : ℝ := |r| + 1
  have hR : 0 < R := by positivity
  have hy_c1 : ContDiff ℝ 1 y := hy.1.of_le one_le_two
  have hz'0 : derivWithin y (Icc 0 R) 0 = 0 := by
    rw [(hy_c1.differentiable one_ne_zero 0).hasDerivAt.hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Icc hR) 0 ⟨le_rfl, hR.le⟩)]
    exact deriv_zero_of_even (hy_c1.differentiable one_ne_zero) hy.2.1
  have heq_abs : y |r| = radialShootSol N p γ κ y₀ |r| :=
    eqOn_radialShootSol_of_ode hN hp hγ hκ hR hy.1.contDiffOn hy_c1.contDiffOn hy.2.2.1 hz'0
      (fun s hs ↦ hy.2.2.2 s hs.1) ⟨abs_nonneg r, by dsimp [R]; linarith⟩
  rcases le_or_gt 0 r with hr | hr
  · simpa [abs_of_nonneg hr] using heq_abs
  · rw [abs_of_neg hr, hy.2.1 r, even_radialShootSol hN hp hγ hκ y₀ r] at heq_abs
    exact heq_abs

end Papers.arxiv_2610_04935
