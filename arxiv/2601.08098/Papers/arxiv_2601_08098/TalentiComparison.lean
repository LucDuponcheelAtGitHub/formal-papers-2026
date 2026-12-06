module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Philip Korman, "Generalized Pohozhaev's identity for radial solutions of
p-Laplace equations", arXiv:2601.08098 (v1), https://arxiv.org/abs/2601.08098
(Georgian Math. J. 30 (2023), no. 2, 263-267).
Original paper copyright (c) 2026 Philip Korman. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2601_08098.ShootingODE
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Whole-Space Talenti Profile and Radial Wronskian Asymptotics

This module formalizes the radial whole-space critical Lane–Emden–Fowler (Talenti) profile
$U(y) = (1 + y^2 / 3)^{-1/2}$ solving $U'' + \frac{2}{y} U' + U^5 = 0$ on $(0, \infty)$ with
$U(0) = 1$, $U'(0) = 0$, together with the radial Wronskian comparison and large-amplitude
integral bounds comparing `shootSol a` ($a > 0$) against the rescaled Talenti family
$T_a(s) = a (1 + a^4 s^2 / 3)^{-1/2}$.

These estimates combine with Korman's three-dimensional generalized Pohozhaev identity
(`pohozhaev_semilinear_power_dim3` in `Applications.lean`) to prove the large-amplitude shooting
limit $\lim_{a \to \infty} R(a) = \pi / 2$ for the Brezis–Nirenberg existence and non-existence
characterization (`BrezisNirenberg.lean`, `arXiv:2601.08098v1`, `p-Pohozhaev5.tex:180-198`).

## Main declarations

* `Papers.arxiv_2601_08098.talentiProfile`: whole-space radial extremal profile
  $U(y) = (1 + y^2 / 3)^{-1/2}$.
* `Papers.arxiv_2601_08098.talentiProfile_ode`: $U''(y) + \frac{2}{y} U'(y) + U(y)^5 = 0$ for
  $y \neq 0$.
* `Papers.arxiv_2601_08098.scaledTalenti`: rescaled profile
  $T_a(s) = a (1 + a^4 s^2 / 3)^{-1/2}$.
* `Papers.arxiv_2601_08098.shootSol_le_scaledTalenti_on_Icc`: Wronskian comparison
  $v_a(s) \le T_a(s)$ and $T_a(s) - v_a(s) \le \frac{1}{6} a s^2$ up to a first zero $R < 7/2$.
* `Papers.arxiv_2601_08098.neg_deriv_shootSol_le_three_div`: slope upper bound
  $-v_a'(R) \le 3 / a$ at a first zero $R \in (\pi / 2, \pi)$.
* `Papers.arxiv_2601_08098.mul_sin_mul_neg_deriv_shootSol_ge`: lower bound
  $R \sin R (-v_a'(R)) \ge \frac{1}{64 a}$ for $a \ge 2$.
* `Papers.arxiv_2601_08098.pohozhaev_quintic_integral_le`: Pohozhaev remainder bound
  $\int_0^R s \lvert 2s \cos(2s) - \sin(2s)\rvert v_a(s)^6\,ds \le \frac{84}{a^4}$ for $a \ge 2$.

## Source correspondence

* `p-Pohozhaev5.tex:180-198`: shoot-and-scale asymptotic regime as initial
  amplitude $a \to \infty$ for the critical radial Brezis–Nirenberg problem in $B_1 \subset
  \mathbb{R}^3$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_08098

open Set Filter Topology intervalIntegral MeasureTheory

/-! ### Whole-Space Talenti Profile and Rescaled Family -/

/-- Whole-space radial Talenti extremal profile $U(y) = (1 + y^2 / 3)^{-1/2}$ solving
$U''(y) + \frac{2}{y} U'(y) + U(y)^5 = 0$ with $U(0) = 1$, $U'(0) = 0$. -/
noncomputable def talentiProfile (y : ℝ) : ℝ :=
  (Real.sqrt (1 + y ^ 2 / 3))⁻¹

theorem talentiProfile_def (y : ℝ) :
    talentiProfile y = (Real.sqrt (1 + y ^ 2 / 3))⁻¹ := rfl

@[simp]
theorem talentiProfile_zero : talentiProfile 0 = 1 := by
  simp [talentiProfile]

/-- Strict positivity of `talentiProfile` on all of $\mathbb{R}$. -/
theorem talentiProfile_pos (y : ℝ) : 0 < talentiProfile y := by
  rw [talentiProfile_def]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

/-- Algebraic defining identity $U(y)^2 (1 + y^2 / 3) = 1$ for `talentiProfile`. -/
theorem sq_talentiProfile_mul (y : ℝ) :
    (talentiProfile y) ^ 2 * (1 + y ^ 2 / 3) = 1 := by
  have hpos : 0 < 1 + y ^ 2 / 3 := by positivity
  rw [talentiProfile_def, inv_pow, Real.sq_sqrt (le_of_lt hpos), inv_mul_cancel₀ (ne_of_gt hpos)]

/-- Rescaled Talenti profile $T_a(s) = a U(a^2 s) = a (1 + a^4 s^2 / 3)^{-1/2}$. -/
noncomputable def scaledTalenti (a s : ℝ) : ℝ :=
  a * talentiProfile (a ^ 2 * s)

theorem scaledTalenti_def (a s : ℝ) :
    scaledTalenti a s = a * talentiProfile (a ^ 2 * s) := rfl

@[simp]
theorem scaledTalenti_zero (a : ℝ) : scaledTalenti a 0 = a := by
  simp [scaledTalenti]

/-- Strict positivity of `scaledTalenti a` for $a > 0$. -/
theorem scaledTalenti_pos {a : ℝ} (ha : 0 < a) (s : ℝ) : 0 < scaledTalenti a s :=
  mul_pos ha (talentiProfile_pos _)

/-- Algebraic defining identity $T_a(s)^2 (1 + a^4 s^2 / 3) = a^2$ for `scaledTalenti`. -/
theorem sq_scaledTalenti_mul (a s : ℝ) :
    (scaledTalenti a s) ^ 2 * (1 + a ^ 4 * s ^ 2 / 3) = a ^ 2 := by
  have harg : (a ^ 2 * s) ^ 2 = a ^ 4 * s ^ 2 := by ring
  calc
    (scaledTalenti a s) ^ 2 * (1 + a ^ 4 * s ^ 2 / 3) =
        a ^ 2 * ((talentiProfile (a ^ 2 * s)) ^ 2 * (1 + (a ^ 2 * s) ^ 2 / 3)) := by
      rw [scaledTalenti_def, harg]
      ring
    _ = a ^ 2 := by
      rw [sq_talentiProfile_mul, mul_one]

/-- First derivative of `talentiProfile`: $U'(y) = -(y / 3) U(y)^3$. -/
theorem hasDerivAt_talentiProfile (y : ℝ) :
    HasDerivAt talentiProfile (-(y / 3) * (talentiProfile y) ^ 3) y := by
  set q : ℝ → ℝ := fun u ↦ 1 + u ^ 2 / 3
  have hq_pos : ∀ u : ℝ, 0 < q u := fun u ↦ by
    dsimp only [q]
    positivity
  have hd_q : ∀ u : ℝ, HasDerivAt q (2 * u / 3) u := fun u ↦ by
    have h := (hasDerivAt_const u (1 : ℝ)).add (((hasDerivAt_pow 2 u).div_const 3))
    change HasDerivAt q _ u at h
    exact h.congr_deriv (by ring)
  set sqf : ℝ → ℝ := fun u ↦ Real.sqrt (q u)
  have hsqf_pos : 0 < sqf y := Real.sqrt_pos.mpr (hq_pos y)
  have hsqf_diff : DifferentiableAt ℝ sqf y := by
    have heq : sqf = fun u ↦ (q u) ^ (1 / 2 : ℝ) :=
      funext fun u ↦ Real.sqrt_eq_rpow (q u)
    rw [heq]
    exact ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (hq_pos y)))).comp y
      (hd_q y)).differentiableAt
  have hdf : HasDerivAt sqf (deriv sqf y) y := hsqf_diff.hasDerivAt
  have hsq_eq : (fun u ↦ (sqf u) ^ 2) = q :=
    funext fun u ↦ Real.sq_sqrt (le_of_lt (hq_pos u))
  have hd_sq := hdf.pow 2
  change HasDerivAt (fun u ↦ (sqf u) ^ 2) _ y at hd_sq
  rw [hsq_eq] at hd_sq
  have hrel : 2 * (sqf y) ^ (2 - 1) * deriv sqf y = 2 * y / 3 := hd_sq.unique (hd_q y)
  have hd_sqf_val : deriv sqf y = y / (3 * sqf y) := by
    have hne : sqf y ≠ 0 := ne_of_gt hsqf_pos
    field_simp [hne]
    linarith [show (sqf y) ^ (2 - 1) = sqf y by simp]
  have hd_inv := hdf.inv (ne_of_gt hsqf_pos)
  change HasDerivAt talentiProfile _ y at hd_inv
  refine hd_inv.congr_deriv ?_
  rw [hd_sqf_val, talentiProfile_def]
  have hne : sqf y ≠ 0 := ne_of_gt hsqf_pos
  change -(y / (3 * sqf y)) / sqf y ^ 2 = -(y / 3) * (sqf y)⁻¹ ^ 3
  field_simp [hne]

@[simp]
theorem deriv_talentiProfile_zero : deriv talentiProfile 0 = 0 := by
  rw [(hasDerivAt_talentiProfile 0).deriv]
  ring

/-- The Talenti profile $U(y) = (1 + y^2 / 3)^{-1/2}$ solves the radial critical ODE
$U''(y) + \frac{2}{y} U'(y) + U(y)^5 = 0$ for all $y \neq 0$. -/
theorem talentiProfile_ode {y : ℝ} (hy : y ≠ 0) :
    deriv (deriv talentiProfile) y + 2 / y * deriv talentiProfile y +
      (talentiProfile y) ^ 5 = 0 := by
  have hd1_fn : deriv talentiProfile = fun u ↦ -(u / 3) * (talentiProfile u) ^ 3 :=
    funext fun u ↦ (hasDerivAt_talentiProfile u).deriv
  have hd_lin : HasDerivAt (fun u : ℝ ↦ -(u / 3)) (-(1 / 3 : ℝ)) y := by
    have h := ((hasDerivAt_id y).div_const 3).neg
    change HasDerivAt (fun u : ℝ ↦ -(u / 3)) _ y at h
    exact h.congr_deriv (by ring)
  have hd2 := hd_lin.mul ((hasDerivAt_talentiProfile y).pow 3)
  change HasDerivAt (fun u ↦ -(u / 3) * (talentiProfile u) ^ 3) _ y at hd2
  rw [← hd1_fn] at hd2
  rw [hd2.deriv, (hasDerivAt_talentiProfile y).deriv]
  dsimp only [Pi.pow_apply]
  push_cast
  have hsq := sq_talentiProfile_mul y
  have hu5 : (talentiProfile y) ^ 5 * (1 + y ^ 2 / 3) = (talentiProfile y) ^ 3 := by
    calc
      (talentiProfile y) ^ 5 * (1 + y ^ 2 / 3) =
          (talentiProfile y) ^ 3 * ((talentiProfile y) ^ 2 * (1 + y ^ 2 / 3)) := by ring
      _ = (talentiProfile y) ^ 3 := by rw [hsq, mul_one]
  have hdiv : 2 / y * (-(y / 3) * (talentiProfile y) ^ 3) =
      -(2 / 3 : ℝ) * (talentiProfile y) ^ 3 := by
    field_simp [hy]
  rw [hdiv]
  calc
    -(1 / 3 : ℝ) * (talentiProfile y) ^ 3 +
        -(y / 3) * (3 * (talentiProfile y) ^ (3 - 1) * (-(y / 3) * (talentiProfile y) ^ 3)) +
        -(2 / 3 : ℝ) * (talentiProfile y) ^ 3 + (talentiProfile y) ^ 5 =
        (talentiProfile y) ^ 5 * (1 + y ^ 2 / 3) - (talentiProfile y) ^ 3 := by ring
    _ = 0 := sub_eq_zero.mpr hu5

/-- First derivative of `scaledTalenti a`: $T_a'(s) = -(a^2 s / 3) T_a(s)^3$. -/
theorem hasDerivAt_scaledTalenti (a s : ℝ) :
    HasDerivAt (scaledTalenti a) (-(a ^ 2 * s / 3) * (scaledTalenti a s) ^ 3) s := by
  have hlin : HasDerivAt (fun u : ℝ ↦ a ^ 2 * u) (a ^ 2) s := by
    have h := (hasDerivAt_id s).const_mul (a ^ 2)
    change HasDerivAt (fun u : ℝ ↦ a ^ 2 * u) _ s at h
    exact h.congr_deriv (mul_one _)
  have hd := ((hasDerivAt_talentiProfile (a ^ 2 * s)).comp s hlin).const_mul a
  change HasDerivAt (scaledTalenti a) _ s at hd
  refine hd.congr_deriv ?_
  rw [scaledTalenti_def]
  ring

/-- Continuity of `scaledTalenti a` on $\mathbb{R}$. -/
theorem continuous_scaledTalenti (a : ℝ) : Continuous (scaledTalenti a) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_scaledTalenti a s).continuousAt

/-- Continuity of `deriv (scaledTalenti a)` on $\mathbb{R}$. -/
theorem continuous_deriv_scaledTalenti (a : ℝ) : Continuous (deriv (scaledTalenti a)) := by
  have hfn : deriv (scaledTalenti a) = fun s ↦ -(a ^ 2 * s / 3) * (scaledTalenti a s) ^ 3 :=
    funext fun s ↦ (hasDerivAt_scaledTalenti a s).deriv
  rw [hfn]
  exact (((continuous_const.mul continuous_id).div_const 3).neg).mul
    ((continuous_scaledTalenti a).pow 3)

/-- Radial divergence derivative $\frac{d}{ds}(s^2 T_a'(s)) = -s^2 T_a(s)^5$ for all $s \in
\mathbb{R}$. -/
theorem hasDerivAt_sq_mul_deriv_scaledTalenti (a s : ℝ) :
    HasDerivAt (fun u ↦ u ^ 2 * deriv (scaledTalenti a) u)
      (-(s ^ 2 * (scaledTalenti a s) ^ 5)) s := by
  have hfn : (fun u ↦ u ^ 2 * deriv (scaledTalenti a) u) =
      fun u ↦ -(a ^ 2 / 3) * u ^ 3 * (scaledTalenti a u) ^ 3 := by
    ext u
    rw [(hasDerivAt_scaledTalenti a u).deriv]
    ring
  rw [hfn]
  have hd1 : HasDerivAt (fun u : ℝ ↦ -(a ^ 2 / 3) * u ^ 3) (-(a ^ 2) * s ^ 2) s := by
    have h := (hasDerivAt_pow 3 s).const_mul (-(a ^ 2 / 3))
    change HasDerivAt (fun u : ℝ ↦ -(a ^ 2 / 3) * u ^ 3) _ s at h
    exact h.congr_deriv (by ring)
  have hd := hd1.mul ((hasDerivAt_scaledTalenti a s).pow 3)
  change HasDerivAt (fun u ↦ -(a ^ 2 / 3) * u ^ 3 * (scaledTalenti a u) ^ 3) _ s at hd
  refine hd.congr_deriv ?_
  have hsq := sq_scaledTalenti_mul a s
  have ht5 : (scaledTalenti a s) ^ 3 * a ^ 2 =
      (scaledTalenti a s) ^ 5 * (1 + a ^ 4 * s ^ 2 / 3) := by
    calc
      (scaledTalenti a s) ^ 3 * a ^ 2 =
          (scaledTalenti a s) ^ 3 * ((scaledTalenti a s) ^ 2 * (1 + a ^ 4 * s ^ 2 / 3)) := by
        rw [hsq]
      _ = (scaledTalenti a s) ^ 5 * (1 + a ^ 4 * s ^ 2 / 3) := by ring
  calc
    -(a ^ 2) * s ^ 2 * (scaledTalenti a s) ^ 3 +
        -(a ^ 2 / 3) * s ^ 3 *
          ((3 : ℕ) * (scaledTalenti a s) ^ (3 - 1) *
            (-(a ^ 2 * s / 3) * (scaledTalenti a s) ^ 3)) =
        -(s ^ 2 * ((scaledTalenti a s) ^ 3 * a ^ 2 -
          (a ^ 4 * s ^ 2 / 3) * (scaledTalenti a s) ^ 5)) := by
      push_cast
      ring
    _ = -(s ^ 2 * (scaledTalenti a s) ^ 5) := by
      rw [ht5]
      ring

/-- Integrated flux identity $s^2 T_a'(s) = -\int_0^s t^2 T_a(t)^5\,dt$. -/
theorem sq_mul_deriv_scaledTalenti (a s : ℝ) :
    s ^ 2 * deriv (scaledTalenti a) s = -∫ t in (0 : ℝ)..s, t ^ 2 * (scaledTalenti a t) ^ 5 := by
  have hint : IntervalIntegrable (fun t ↦ -(t ^ 2 * (scaledTalenti a t) ^ 5)) volume 0 s :=
    (((continuous_pow 2).mul ((continuous_scaledTalenti a).pow 5)).neg).intervalIntegrable 0 s
  have hftc := integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_sq_mul_deriv_scaledTalenti a t) hint
  rw [intervalIntegral.integral_neg] at hftc
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero] at hftc
  linarith

/-! ### Radial Wronskian Comparison Up to a First Zero -/

private theorem shootSol_nonneg_and_le_init {a R : ℝ} (ha : 0 < a)
    (hR : R ∈ Ioo (0 : ℝ) (7 / 2)) (hvR : shootSol a R = 0)
    (hv_pos : ∀ s ∈ Ico 0 R, 0 < shootSol a s) :
    (∀ s ∈ Icc 0 R, 0 ≤ shootSol a s) ∧
      (∀ s ∈ Icc 0 R, deriv (shootSol a) s ≤ 0) ∧
      (∀ s ∈ Icc 0 R, shootSol a s ≤ a) := by
  have hnn : ∀ s ∈ Icc 0 R, 0 ≤ shootSol a s := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · simp [hvR]
    · exact le_of_lt (hv_pos s ⟨hs.1, hlt⟩)
  have hd_le : ∀ s ∈ Icc 0 R, deriv (shootSol a) s ≤ 0 := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp
    · have hflux := sq_mul_deriv_shootSol ha ⟨hs.1, le_trans hs.2 (le_of_lt hR.2)⟩
      have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..s, t ^ 2 * (shootSol a t + (shootSol a t) ^ 5) := by
        refine intervalIntegral.integral_nonneg hs.1 fun t ht ↦ ?_
        have hvt : 0 ≤ shootSol a t := hnn t ⟨ht.1, le_trans ht.2 hs.2⟩
        positivity
      have hsq_pos : 0 < s ^ 2 := sq_pos_of_pos hs_pos
      nlinarith
  refine ⟨hnn, hd_le, ?_⟩
  intro s hs
  have hcd := contDiff_shootSol a
  have hc1 : ContDiff ℝ 1 (shootSol a) := hcd.of_le (by norm_num)
  have hd_at : ∀ t ∈ Icc 0 s, HasDerivAt (shootSol a) (deriv (shootSol a) t) t :=
    fun t _ ↦ (hc1.differentiable one_ne_zero t).hasDerivAt
  have hint_d : IntervalIntegrable (deriv (shootSol a)) volume 0 s :=
    (hc1.continuous_deriv le_rfl).intervalIntegrable 0 s
  have hftc := integral_eq_sub_of_hasDerivAt (fun t ht ↦ hd_at t (by rwa [uIcc_of_le hs.1] at ht))
    hint_d
  have hint_le0 : (∫ t in (0 : ℝ)..s, deriv (shootSol a) t) ≤ 0 := by
    have h := intervalIntegral.integral_nonneg (μ := volume) hs.1 fun t ht ↦
      neg_nonneg.mpr (hd_le t ⟨ht.1, le_trans ht.2 hs.2⟩)
    rw [intervalIntegral.integral_neg] at h
    linarith
  rw [shootSol_zero] at hftc
  linarith

private theorem scaledTalenti_sub_shootSol_le_of_le {a R S : ℝ} (ha : 0 < a)
    (hR : R ∈ Ioo (0 : ℝ) (7 / 2)) (hvR : shootSol a R = 0)
    (hv_pos : ∀ s ∈ Ico 0 R, 0 < shootSol a s) (hSR : S ≤ R)
    (hle : ∀ t ∈ Icc 0 S, shootSol a t ≤ scaledTalenti a t) :
    ∀ t ∈ Icc 0 S, scaledTalenti a t - shootSol a t ≤ (1 / 6 : ℝ) * a * t ^ 2 ∧
      0 < 1 + (shootSol a t) ^ 4 - (scaledTalenti a t) ^ 4 := by
  obtain ⟨hnn, _, hv_le_a⟩ := shootSol_nonneg_and_le_init ha hR hvR hv_pos
  have hc_v : ContDiff ℝ 1 (shootSol a) := (contDiff_shootSol a).of_le (by norm_num)
  have hd_diff_le : ∀ u ∈ Icc 0 S,
      deriv (scaledTalenti a) u - deriv (shootSol a) u ≤ (1 / 3 : ℝ) * a * u := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · rw [(hasDerivAt_scaledTalenti a 0).deriv, deriv_shootSol_zero]
      ring_nf
      exact le_rfl
    · have hu_dom : u ∈ Icc (0 : ℝ) (7 / 2) := ⟨hu.1, le_trans hu.2 (le_trans hSR (le_of_lt hR.2))⟩
      have hfv := sq_mul_deriv_shootSol ha hu_dom
      have hfT := sq_mul_deriv_scaledTalenti a u
      have hint_v : IntervalIntegrable (fun τ ↦ τ ^ 2 * (shootSol a τ + (shootSol a τ) ^ 5))
          volume 0 u :=
        ((continuous_pow 2).mul
          (hc_v.continuous.add (hc_v.continuous.pow 5))).intervalIntegrable 0 u
      have hint_T : IntervalIntegrable (fun τ ↦ τ ^ 2 * (scaledTalenti a τ) ^ 5) volume 0 u :=
        ((continuous_pow 2).mul ((continuous_scaledTalenti a).pow 5)).intervalIntegrable 0 u
      have hsub_flux : u ^ 2 * (deriv (scaledTalenti a) u - deriv (shootSol a) u) =
          ∫ τ in (0 : ℝ)..u,
            (τ ^ 2 * (shootSol a τ + (shootSol a τ) ^ 5) - τ ^ 2 * (scaledTalenti a τ) ^ 5) := by
        rw [intervalIntegral.integral_sub hint_v hint_T]
        linarith
      have hint_a : (∫ τ in (0 : ℝ)..u, τ ^ 2 * a) = (1 / 3 : ℝ) * a * u ^ 3 := by
        have hd_c : ∀ τ : ℝ, HasDerivAt (fun x : ℝ ↦ (1 / 3 : ℝ) * a * x ^ 3) (τ ^ 2 * a) τ := by
          intro τ
          have h := (hasDerivAt_pow 3 τ).const_mul ((1 / 3 : ℝ) * a)
          change HasDerivAt (fun x : ℝ ↦ (1 / 3 : ℝ) * a * x ^ 3) _ τ at h
          exact h.congr_deriv (by ring)
        rw [integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd_c τ)
          (((continuous_pow 2).mul continuous_const).intervalIntegrable 0 u)]
        ring
      have hint_mono :
          (∫ τ in (0 : ℝ)..u,
            (τ ^ 2 * (shootSol a τ + (shootSol a τ) ^ 5) - τ ^ 2 * (scaledTalenti a τ) ^ 5)) ≤
            ∫ τ in (0 : ℝ)..u, τ ^ 2 * a := by
        refine intervalIntegral.integral_mono_on hu.1 (hint_v.sub hint_T)
          (((continuous_pow 2).mul continuous_const).intervalIntegrable 0 u) fun τ hτ ↦ ?_
        have hτS : τ ∈ Icc 0 S := ⟨hτ.1, le_trans hτ.2 hu.2⟩
        have hτR : τ ∈ Icc 0 R := ⟨hτ.1, le_trans hτS.2 hSR⟩
        have hv5_le : (shootSol a τ) ^ 5 ≤ (scaledTalenti a τ) ^ 5 :=
          pow_le_pow_left₀ (hnn τ hτR) (hle τ hτS) 5
        have hva_le : shootSol a τ ≤ a := hv_le_a τ hτR
        have hsq_nn : 0 ≤ τ ^ 2 := sq_nonneg τ
        nlinarith
      rw [hint_a] at hint_mono
      rw [← hsub_flux] at hint_mono
      have hu2_pos : 0 < u ^ 2 := sq_pos_of_pos hu_pos
      have hdiv := (le_div_iff₀ hu2_pos).mpr
        (show (deriv (scaledTalenti a) u - deriv (shootSol a) u) * u ^ 2 ≤
          (1 / 3 : ℝ) * a * u ^ 3 by linarith)
      refine le_trans hdiv (le_of_eq ?_)
      field_simp [ne_of_gt hu_pos]
  intro t ht
  have hd_sub : ∀ u : ℝ, HasDerivAt (fun x ↦ scaledTalenti a x - shootSol a x)
      (deriv (scaledTalenti a) u - deriv (shootSol a) u) u :=
    fun u ↦ (hasDerivAt_scaledTalenti a u).deriv ▸
      ((hasDerivAt_scaledTalenti a u).sub (hc_v.differentiable one_ne_zero u).hasDerivAt)
  have hint_lhs : IntervalIntegrable (fun u ↦ deriv (scaledTalenti a) u - deriv (shootSol a) u)
      volume 0 t :=
    ((continuous_deriv_scaledTalenti a).sub (hc_v.continuous_deriv le_rfl)).intervalIntegrable 0 t
  have hftc_lhs := integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd_sub u) hint_lhs
  rw [scaledTalenti_zero, shootSol_zero, sub_self, sub_zero] at hftc_lhs
  have hint_rhs_eq : (∫ u in (0 : ℝ)..t, (1 / 3 : ℝ) * a * u) = (1 / 6 : ℝ) * a * t ^ 2 := by
    have hd_q : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ (1 / 6 : ℝ) * a * x ^ 2)
        ((1 / 3 : ℝ) * a * u) u := by
      intro u
      have h := (hasDerivAt_pow 2 u).const_mul ((1 / 6 : ℝ) * a)
      change HasDerivAt (fun x : ℝ ↦ (1 / 6 : ℝ) * a * x ^ 2) _ u at h
      exact h.congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd_q u)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 t)]
    ring
  have hquad_le : scaledTalenti a t - shootSol a t ≤ (1 / 6 : ℝ) * a * t ^ 2 := by
    rw [← hftc_lhs, ← hint_rhs_eq]
    exact intervalIntegral.integral_mono_on ht.1 hint_lhs
      ((continuous_const.mul continuous_id).intervalIntegrable 0 t) fun u hu ↦
      hd_diff_le u ⟨hu.1, le_trans hu.2 ht.2⟩
  refine ⟨hquad_le, ?_⟩
  have htR : t ∈ Icc 0 R := ⟨ht.1, le_trans ht.2 hSR⟩
  have hvt_nn : 0 ≤ shootSol a t := hnn t htR
  have hvt_le_T : shootSol a t ≤ scaledTalenti a t := hle t ht
  have hT_pos : 0 < scaledTalenti a t := scaledTalenti_pos ha t
  have hdiff4 : (scaledTalenti a t) ^ 4 - (shootSol a t) ^ 4 ≤
      (2 / 3 : ℝ) * a * t ^ 2 * (scaledTalenti a t) ^ 3 := by
    have hfac : (scaledTalenti a t) ^ 4 - (shootSol a t) ^ 4 =
        (scaledTalenti a t - shootSol a t) *
          ((scaledTalenti a t + shootSol a t) *
            ((scaledTalenti a t) ^ 2 + (shootSol a t) ^ 2)) := by ring
    have hsum1 : scaledTalenti a t + shootSol a t ≤ 2 * scaledTalenti a t := by linarith
    have hsum2 : (scaledTalenti a t) ^ 2 + (shootSol a t) ^ 2 ≤ 2 * (scaledTalenti a t) ^ 2 := by
      have hsq_le : (shootSol a t) ^ 2 ≤ (scaledTalenti a t) ^ 2 :=
        pow_le_pow_left₀ hvt_nn hvt_le_T 2
      linarith
    have hprod2 : (scaledTalenti a t + shootSol a t) *
        ((scaledTalenti a t) ^ 2 + (shootSol a t) ^ 2) ≤ 4 * (scaledTalenti a t) ^ 3 := by
      calc
        (scaledTalenti a t + shootSol a t) * ((scaledTalenti a t) ^ 2 + (shootSol a t) ^ 2) ≤
            (2 * scaledTalenti a t) * (2 * (scaledTalenti a t) ^ 2) :=
          mul_le_mul hsum1 hsum2 (by positivity) (by positivity)
        _ = 4 * (scaledTalenti a t) ^ 3 := by ring
    rw [hfac]
    calc
      (scaledTalenti a t - shootSol a t) *
          ((scaledTalenti a t + shootSol a t) * ((scaledTalenti a t) ^ 2 + (shootSol a t) ^ 2)) ≤
          ((1 / 6 : ℝ) * a * t ^ 2) * (4 * (scaledTalenti a t) ^ 3) :=
        mul_le_mul hquad_le hprod2 (by positivity) (by positivity)
      _ = (2 / 3 : ℝ) * a * t ^ 2 * (scaledTalenti a t) ^ 3 := by ring
  set Q := (2 / 3 : ℝ) * a * t ^ 2 * (scaledTalenti a t) ^ 3
  have hQ_nn : 0 ≤ Q := by
    dsimp only [Q]
    positivity
  set x := a ^ 4 * t ^ 2 / 3
  have hx_nn : 0 ≤ x := by
    dsimp only [x]
    positivity
  have h1x_pos : 0 < (1 + x) ^ 3 := by positivity
  have hQ_sq : Q ^ 2 * (1 + x) ^ 3 = 4 * x ^ 2 := by
    have hT2 := sq_scaledTalenti_mul a t
    have hx_def : 1 + a ^ 4 * t ^ 2 / 3 = 1 + x := rfl
    rw [hx_def] at hT2
    calc
      Q ^ 2 * (1 + x) ^ 3 =
          (4 / 9 : ℝ) * a ^ 2 * t ^ 4 * ((scaledTalenti a t) ^ 2 * (1 + x)) ^ 3 := by
        dsimp only [Q]
        ring
      _ = (4 / 9 : ℝ) * a ^ 2 * t ^ 4 * (a ^ 2) ^ 3 := by rw [hT2]
      _ = 4 * x ^ 2 := by
        dsimp only [x]
        ring
  have hpoly_pos : 4 * x ^ 2 < (1 + x) ^ 3 := by
    have hsq1 : 0 ≤ (x - 1) ^ 2 := sq_nonneg _
    have hsq2 : 0 < (x + 1) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith
  have hQ_sq_lt : Q ^ 2 < 1 := by
    by_contra hge
    push Not at hge
    have hmul_ge : 1 * (1 + x) ^ 3 ≤ Q ^ 2 * (1 + x) ^ 3 :=
      mul_le_mul_of_nonneg_right hge (le_of_lt h1x_pos)
    linarith
  have hQ_lt_one : Q < 1 := by nlinarith
  linarith

/-- **Radial Wronskian Comparison**: if $a > 0$, $R \in (0, 7/2)$, $v_a(R) = 0$, and $v_a > 0$ on
$[0, R)$, then $0 \le v_a(s) \le T_a(s)$ and $T_a(s) - v_a(s) \le \frac{1}{6} a s^2$ for all
$s \in [0, R]$. -/
theorem shootSol_le_scaledTalenti_on_Icc {a R : ℝ} (ha : 0 < a)
    (hR : R ∈ Ioo (0 : ℝ) (7 / 2)) (hvR : shootSol a R = 0)
    (hv_pos : ∀ s ∈ Ico 0 R, 0 < shootSol a s) :
    (∀ s ∈ Icc 0 R, shootSol a s ≤ scaledTalenti a s) ∧
      (∀ s ∈ Icc 0 R, scaledTalenti a s - shootSol a s ≤ (1 / 6 : ℝ) * a * s ^ 2) := by
  have hc_v : ContDiff ℝ 1 (shootSol a) := (contDiff_shootSol a).of_le (by norm_num)
  have hle_all : ∀ s ∈ Icc 0 R, shootSol a s ≤ scaledTalenti a s := by
    by_contra hnot
    push Not at hnot
    obtain ⟨s₀, hs₀_mem, hs₀_gt⟩ := hnot
    set Sbad : Set ℝ := {s ∈ Icc 0 R | scaledTalenti a s < shootSol a s}
    have hS_ne : Sbad.Nonempty := ⟨s₀, hs₀_mem, hs₀_gt⟩
    have hS_bdd : BddBelow Sbad := ⟨0, fun s hs ↦ hs.1.1⟩
    set sStar := sInf Sbad
    have hsStar_ge0 : 0 ≤ sStar := le_csInf hS_ne fun s hs ↦ hs.1.1
    have hsStar_leR : sStar ≤ R := le_trans (csInf_le hS_bdd ⟨hs₀_mem, hs₀_gt⟩) hs₀_mem.2
    have hle_before : ∀ t ∈ Ico 0 sStar, shootSol a t ≤ scaledTalenti a t := by
      intro t ht
      by_contra hgt
      push Not at hgt
      have ht_mem : t ∈ Sbad := ⟨⟨ht.1, le_trans (le_of_lt ht.2) hsStar_leR⟩, hgt⟩
      exact not_le_of_gt ht.2 (csInf_le hS_bdd ht_mem)
    have hcont_diff : Continuous (fun t ↦ shootSol a t - scaledTalenti a t) :=
      hc_v.continuous.sub (continuous_scaledTalenti a)
    have hge_at_star : scaledTalenti a sStar ≤ shootSol a sStar := by
      by_contra hlt_star
      push Not at hlt_star
      have hopen : IsOpen {t : ℝ | shootSol a t - scaledTalenti a t < 0} :=
        isOpen_Iio.preimage hcont_diff
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen sStar
        (show shootSol a sStar - scaledTalenti a sStar < 0 by linarith)
      obtain ⟨s₁, hs₁_mem, hs₁_lt⟩ :=
        (csInf_lt_iff hS_bdd hS_ne).mp (lt_add_of_pos_right sStar hδ_pos)
      have hs₁_ge : sStar ≤ s₁ := csInf_le hS_bdd hs₁_mem
      have hdist : dist s₁ sStar < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        linarith
      have hneg : shootSol a s₁ - scaledTalenti a s₁ < 0 := hball hdist
      linarith [hs₁_mem.2]
    have heq_at_star : shootSol a sStar = scaledTalenti a sStar := by
      rcases eq_or_lt_of_le hsStar_ge0 with h0 | hpos_star
      · rw [← h0]
        simp
      · have hle_lim : Tendsto (fun t ↦ shootSol a t - scaledTalenti a t) (𝓝[<] sStar)
            (𝓝 (shootSol a sStar - scaledTalenti a sStar)) :=
          (hcont_diff.continuousAt (x := sStar)).tendsto.mono_left nhdsWithin_le_nhds
        have hle0 : shootSol a sStar - scaledTalenti a sStar ≤ 0 := by
          refine le_of_tendsto hle_lim ?_
          filter_upwards [Ioo_mem_nhdsLT hpos_star] with t ht
          linarith [hle_before t ⟨le_of_lt ht.1, ht.2⟩]
        linarith
    have hsStar_ltR : sStar < R := by
      rcases eq_or_lt_of_le hsStar_leR with hR_eq | hlt
      · exfalso
        have hT_pos := scaledTalenti_pos ha R
        rw [hR_eq] at heq_at_star
        linarith [hvR]
      · exact hlt
    have hle_Icc_star : ∀ t ∈ Icc 0 sStar, shootSol a t ≤ scaledTalenti a t := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · linarith
      · exact hle_before t ⟨ht.1, hlt⟩
    have hpos_quartic_star : ∀ t ∈ Icc 0 sStar,
        0 < 1 + (shootSol a t) ^ 4 - (scaledTalenti a t) ^ 4 :=
      fun t ht ↦ (scaledTalenti_sub_shootSol_le_of_le ha hR hvR hv_pos hsStar_leR
        hle_Icc_star t ht).2
    have hcont_q : Continuous (fun t ↦ 1 + (shootSol a t) ^ 4 - (scaledTalenti a t) ^ 4) :=
      (continuous_const.add (hc_v.continuous.pow 4)).sub ((continuous_scaledTalenti a).pow 4)
    have hopen_q : IsOpen {t : ℝ | 0 < 1 + (shootSol a t) ^ 4 - (scaledTalenti a t) ^ 4 ∧
        0 < shootSol a t} :=
      (isOpen_Ioi.preimage hcont_q).inter (isOpen_Ioi.preimage hc_v.continuous)
    obtain ⟨δ₀, hδ₀_pos, hball_q⟩ := Metric.isOpen_iff.mp hopen_q sStar
      ⟨hpos_quartic_star sStar ⟨hsStar_ge0, le_rfl⟩, hv_pos sStar ⟨hsStar_ge0, hsStar_ltR⟩⟩
    set δ := min (δ₀ / 2) ((R - sStar) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos (by linarith))
    have hsδ_leR : sStar + δ ≤ R := by
      have hle : δ ≤ (R - sStar) / 2 := min_le_right _ _
      linarith
    set W : ℝ → ℝ := fun u ↦
      (u ^ 2 * deriv (shootSol a) u) * scaledTalenti a u -
        shootSol a u * (u ^ 2 * deriv (scaledTalenti a) u)
    have hd_W : ∀ u ∈ Icc 0 (sStar + δ),
        HasDerivAt W (-(u ^ 2 * shootSol a u * scaledTalenti a u *
          (1 + (shootSol a u) ^ 4 - (scaledTalenti a u) ^ 4))) u := by
      intro u hu
      have hu_lt : u < 7 / 2 := lt_of_le_of_lt (le_trans hu.2 hsδ_leR) hR.2
      have hd_u_fv : HasDerivAt (fun x ↦ x ^ 2 * deriv (shootSol a) x)
          (-(u ^ 2 * (shootSol a u + (shootSol a u) ^ 5))) u := by
        rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
        · have hd2 : DifferentiableAt ℝ (deriv (shootSol a)) 0 := by
            have hc1_d : ContDiff ℝ 1 (deriv (shootSol a)) := by
              have h2 := contDiff_shootSol a
              rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at h2
              exact h2.2.2
            exact hc1_d.differentiable one_ne_zero 0
          have hd_prod := (hasDerivAt_pow 2 (0 : ℝ)).mul hd2.hasDerivAt
          change HasDerivAt (fun x ↦ x ^ 2 * deriv (shootSol a) x) _ 0 at hd_prod
          exact hd_prod.congr_deriv (by simp)
        · have hc_int : Continuous (fun x ↦ x ^ 2 * (shootSol a x + (shootSol a x) ^ 5)) :=
            (continuous_pow 2).mul (hc_v.continuous.add (hc_v.continuous.pow 5))
          have hd_int := (integral_hasDerivAt_right (hc_int.intervalIntegrable 0 u)
            (hc_int.stronglyMeasurableAtFilter volume (𝓝 u)) hc_int.continuousAt).neg
          refine hd_int.congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds hu_pos hu_lt] with y hy
          exact sq_mul_deriv_shootSol ha (Ioo_subset_Icc_self hy)
      have hd1 := hd_u_fv.mul (hasDerivAt_scaledTalenti a u)
      have hd2 := (hc_v.differentiable one_ne_zero u).hasDerivAt.mul
        (hasDerivAt_sq_mul_deriv_scaledTalenti a u)
      have hd := hd1.sub hd2
      change HasDerivAt W _ u at hd
      refine hd.congr_deriv ?_
      rw [(hasDerivAt_scaledTalenti a u).deriv]
      ring
    have hW'_nonpos : ∀ u ∈ Icc 0 (sStar + δ),
        -(u ^ 2 * shootSol a u * scaledTalenti a u *
          (1 + (shootSol a u) ^ 4 - (scaledTalenti a u) ^ 4)) ≤ 0 := by
      intro u hu
      have hpos_both : 0 < 1 + (shootSol a u) ^ 4 - (scaledTalenti a u) ^ 4 ∧
          0 ≤ shootSol a u := by
        rcases le_or_gt u sStar with hle_s | hgt_s
        · exact ⟨hpos_quartic_star u ⟨hu.1, hle_s⟩,
            le_of_lt (hv_pos u ⟨hu.1, lt_of_le_of_lt hle_s hsStar_ltR⟩)⟩
        · have hdist : dist u sStar < δ₀ := by
            rw [Real.dist_eq, abs_of_pos (by linarith)]
            have hle_d : δ ≤ δ₀ / 2 := min_le_left _ _
            linarith [hu.2]
          have hb := hball_q hdist
          exact ⟨hb.1, le_of_lt hb.2⟩
      have hT_pos := scaledTalenti_pos ha u
      have hu2_nn : 0 ≤ u ^ 2 := sq_nonneg u
      have hprod_nn : 0 ≤ u ^ 2 * shootSol a u * scaledTalenti a u *
          (1 + (shootSol a u) ^ 4 - (scaledTalenti a u) ^ 4) :=
        mul_nonneg (mul_nonneg (mul_nonneg hu2_nn hpos_both.2) (le_of_lt hT_pos))
          (le_of_lt hpos_both.1)
      linarith
    have hW_nonpos : ∀ t ∈ Icc 0 (sStar + δ), W t ≤ 0 := by
      intro t ht
      have hc_W' : Continuous (fun u ↦ -(u ^ 2 * shootSol a u * scaledTalenti a u *
          (1 + (shootSol a u) ^ 4 - (scaledTalenti a u) ^ 4))) :=
        ((((continuous_pow 2).mul hc_v.continuous).mul (continuous_scaledTalenti a)).mul
          hcont_q).neg
      have hftc_W := integral_eq_sub_of_hasDerivAt
        (fun u hu ↦ hd_W u ⟨(uIcc_of_le ht.1 ▸ hu).1, le_trans (uIcc_of_le ht.1 ▸ hu).2 ht.2⟩)
        (hc_W'.intervalIntegrable 0 t)
      have hW0 : W 0 = 0 := by simp [W]
      have hint_le0 : (∫ u in (0 : ℝ)..t, -(u ^ 2 * shootSol a u * scaledTalenti a u *
          (1 + (shootSol a u) ^ 4 - (scaledTalenti a u) ^ 4))) ≤ 0 := by
        have h := intervalIntegral.integral_nonneg (μ := volume) ht.1 fun u hu ↦
          neg_nonneg.mpr (hW'_nonpos u ⟨hu.1, le_trans hu.2 ht.2⟩)
        rw [intervalIntegral.integral_neg] at h
        linarith
      linarith
    have hratio_le : ∀ t ∈ Icc 0 (sStar + δ), shootSol a t ≤ scaledTalenti a t := by
      intro t ht
      set Qr : ℝ → ℝ := fun u ↦ shootSol a u / scaledTalenti a u
      have hd_Qr : ∀ u : ℝ, HasDerivAt Qr
          ((deriv (shootSol a) u * scaledTalenti a u -
              shootSol a u * deriv (scaledTalenti a) u) / (scaledTalenti a u) ^ 2) u := by
        intro u
        have h := (hc_v.differentiable one_ne_zero u).hasDerivAt.div (hasDerivAt_scaledTalenti a u)
          (ne_of_gt (scaledTalenti_pos ha u))
        change HasDerivAt Qr _ u at h
        exact h.congr_deriv (by rw [(hasDerivAt_scaledTalenti a u).deriv])
      have hd_Qr_nonpos : ∀ u ∈ Icc 0 (sStar + δ),
          (deriv (shootSol a) u * scaledTalenti a u -
            shootSol a u * deriv (scaledTalenti a) u) / (scaledTalenti a u) ^ 2 ≤ 0 := by
        intro u hu
        rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
        · simp [deriv_shootSol_zero, (hasDerivAt_scaledTalenti a 0).deriv]
        · have hWu := hW_nonpos u hu
          have hrel_W : deriv (shootSol a) u * scaledTalenti a u -
              shootSol a u * deriv (scaledTalenti a) u = W u / u ^ 2 := by
            dsimp only [W]
            field_simp [ne_of_gt hu_pos]
          rw [hrel_W]
          exact div_nonpos_of_nonpos_of_nonneg
            (div_nonpos_of_nonpos_of_nonneg hWu (sq_nonneg u)) (sq_nonneg _)
      have hc_dQr : Continuous (fun u ↦ (deriv (shootSol a) u * scaledTalenti a u -
          shootSol a u * deriv (scaledTalenti a) u) / (scaledTalenti a u) ^ 2) :=
        (((hc_v.continuous_deriv le_rfl).mul (continuous_scaledTalenti a)).sub
          (hc_v.continuous.mul (continuous_deriv_scaledTalenti a))).div
          ((continuous_scaledTalenti a).pow 2)
          fun u ↦ pow_ne_zero 2 (ne_of_gt (scaledTalenti_pos ha u))
      have hftc_Q := integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd_Qr u)
        (hc_dQr.intervalIntegrable 0 t)
      have hQ0 : Qr 0 = 1 := by simp [Qr, ne_of_gt ha]
      have hint_le0 : (∫ u in (0 : ℝ)..t, (deriv (shootSol a) u * scaledTalenti a u -
          shootSol a u * deriv (scaledTalenti a) u) / (scaledTalenti a u) ^ 2) ≤ 0 := by
        have h := intervalIntegral.integral_nonneg (μ := volume) ht.1 fun u hu ↦
          neg_nonneg.mpr (hd_Qr_nonpos u ⟨hu.1, le_trans hu.2 ht.2⟩)
        rw [intervalIntegral.integral_neg] at h
        linarith
      have hQr_le1 : Qr t ≤ 1 := by linarith
      dsimp only [Qr] at hQr_le1
      exact (div_le_one (scaledTalenti_pos ha t)).mp hQr_le1
    obtain ⟨s₁, hs₁_mem, hs₁_lt⟩ :=
      (csInf_lt_iff hS_bdd hS_ne).mp (lt_add_of_pos_right sStar hδ_pos)
    have hs₁_le : shootSol a s₁ ≤ scaledTalenti a s₁ :=
      hratio_le s₁ ⟨hs₁_mem.1.1, le_of_lt hs₁_lt⟩
    linarith [hs₁_mem.2]
  exact ⟨hle_all, fun s hs ↦
    (scaledTalenti_sub_shootSol_le_of_le ha hR hvR hv_pos le_rfl hle_all s hs).1⟩

/-! ### Quantitative Asymptotic Bounds for Large Initial Amplitude $a \ge 2$ -/

private theorem cos_sub_quad_and_sin_sub_cubic_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ Real.cos u - 1 + u ^ 2 / 2 ∧ 0 ≤ Real.sin u - (u - u ^ 3 / 6) := by
  set g1 : ℝ → ℝ := fun x ↦ Real.cos x - 1 + x ^ 2 / 2
  have hd_g1 : ∀ x : ℝ, HasDerivAt g1 (x - Real.sin x) x := fun x ↦ by
    have h := ((Real.hasDerivAt_cos x).sub (hasDerivAt_const x (1 : ℝ))).add
      ((hasDerivAt_pow 2 x).div_const 2)
    change HasDerivAt g1 _ x at h
    exact h.congr_deriv (by ring)
  have hg1_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ g1 x := fun x hx ↦ by
    have hftc := integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd_g1 y)
      ((continuous_id.sub Real.continuous_sin).intervalIntegrable 0 x)
    have hg1_0 : g1 0 = 0 := by simp [g1]
    rw [hg1_0, sub_zero] at hftc
    rw [← hftc]
    exact intervalIntegral.integral_nonneg hx fun y hy ↦ by linarith [Real.sin_le hy.1]
  refine ⟨hg1_nn u hu, ?_⟩
  set g2 : ℝ → ℝ := fun x ↦ Real.sin x - (x - x ^ 3 / 6)
  have hd_g2 : ∀ x : ℝ, HasDerivAt g2 (g1 x) x := fun x ↦ by
    have h := (Real.hasDerivAt_sin x).sub
      ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6))
    change HasDerivAt g2 _ x at h
    refine h.congr_deriv ?_
    dsimp only [g1, id]
    ring
  have hftc2 := integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd_g2 y)
    (((Real.continuous_cos.sub continuous_const).add
      ((continuous_pow 2).div_const 2)).intervalIntegrable 0 u)
  have hg2_0 : g2 0 = 0 := by simp [g2]
  rw [hg2_0, sub_zero] at hftc2
  change 0 ≤ g2 u
  rw [← hftc2]
  exact intervalIntegral.integral_nonneg hu fun y hy ↦ hg1_nn y hy.1

/-- Elementary enclosure $\pi \in (2, 7 / 2)$ matching the `[0, 7 / 2]` ODE shooting domain. -/
theorem pi_mem_Ioo_two_seven_halves : Real.pi ∈ Ioo (2 : ℝ) (7 / 2) := by
  refine ⟨?_, ?_⟩
  · have hg1 := (cos_sub_quad_and_sin_sub_cubic_nonneg (le_of_lt (half_pos Real.pi_pos))).1
    rw [Real.cos_pi_div_two] at hg1
    nlinarith [Real.pi_pos]
  · set g3 : ℝ → ℝ := fun x ↦ 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x
    have hd_g3 : ∀ x : ℝ, HasDerivAt g3 (Real.sin x - (x - x ^ 3 / 6)) x := fun x ↦ by
      have h := (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x)
      change HasDerivAt g3 _ x at h
      exact h.congr_deriv (by ring)
    have hftc3 := integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd_g3 x)
      ((Real.continuous_sin.sub
        (continuous_id.sub ((continuous_pow 3).div_const 6))).intervalIntegrable 0 (7 / 4 : ℝ))
    have hg3_0 : g3 0 = 0 := by simp [g3]
    rw [hg3_0, sub_zero] at hftc3
    have hg3_nn : 0 ≤ g3 (7 / 4 : ℝ) := by
      rw [← hftc3]
      exact intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦
        (cos_sub_quad_and_sin_sub_cubic_nonneg hx.1).2
    have hcos_neg : Real.cos (7 / 4 : ℝ) < 0 := by
      dsimp only [g3] at hg3_nn
      linarith
    by_contra hge
    push Not at hge
    have hcos_nn : 0 ≤ Real.cos (7 / 4 : ℝ) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
    linarith

/-- Elementary lower bound $\sin t \ge \frac{1}{2} t$ for all $t \in [0, 1]$. -/
theorem sin_ge_half_of_mem_Icc_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) * t ≤ Real.sin t := by
  have hg2_nn := (cos_sub_quad_and_sin_sub_cubic_nonneg ht.1).2
  have ht3 : t ^ 3 ≤ t := by nlinarith [ht.1, ht.2, sq_nonneg t]
  linarith [ht.1]

/-- Slope upper bound $-v_a'(R) \le 3 / a$ at a first zero $R \in (\pi / 2, \pi)$ for $a > 0$. -/
theorem neg_deriv_shootSol_le_three_div {a R : ℝ} (ha : 0 < a)
    (hR : R ∈ Ioo (Real.pi / 2) Real.pi) (hvR : shootSol a R = 0)
    (hv_pos : ∀ s ∈ Ico 0 R, 0 < shootSol a s) :
    -deriv (shootSol a) R ≤ 3 / a := by
  have hR_gt1 : 1 < R := by linarith [pi_mem_Ioo_two_seven_halves.1, hR.1]
  have hR_ioo : R ∈ Ioo (0 : ℝ) (7 / 2) :=
    ⟨by linarith, lt_trans hR.2 pi_mem_Ioo_two_seven_halves.2⟩
  have hle_T := (shootSol_le_scaledTalenti_on_Icc ha hR_ioo hvR hv_pos).1
  obtain ⟨hnn, _, _⟩ := shootSol_nonneg_and_le_init ha hR_ioo hvR hv_pos
  have hc_v : Continuous (shootSol a) := (contDiff_shootSol a).continuous
  have hflux_v := sq_mul_deriv_shootSol ha ⟨le_of_lt hR_ioo.1, le_of_lt hR_ioo.2⟩
  have hflux_T := sq_mul_deriv_scaledTalenti a R
  have hint_v : IntervalIntegrable (fun t ↦ t ^ 2 * (shootSol a t + (shootSol a t) ^ 5))
      volume 0 R :=
    ((continuous_pow 2).mul (hc_v.add (hc_v.pow 5))).intervalIntegrable 0 R
  have hint_T1 : IntervalIntegrable (fun t ↦ (2 / a) * t) volume 0 R :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 R
  have hint_T5 : IntervalIntegrable (fun t ↦ t ^ 2 * (scaledTalenti a t) ^ 5) volume 0 R :=
    ((continuous_pow 2).mul ((continuous_scaledTalenti a).pow 5)).intervalIntegrable 0 R
  have hpt_bound : ∀ t ∈ Icc 0 R,
      t ^ 2 * (shootSol a t + (shootSol a t) ^ 5) ≤
        (2 / a) * t + t ^ 2 * (scaledTalenti a t) ^ 5 := by
    intro t ht
    have hv_t : shootSol a t ≤ scaledTalenti a t := hle_T t ht
    have hv5_t : (shootSol a t) ^ 5 ≤ (scaledTalenti a t) ^ 5 :=
      pow_le_pow_left₀ (hnn t ht) hv_t 5
    have hT_bound : t * scaledTalenti a t ≤ 2 / a := by
      have hsq := sq_scaledTalenti_mul a t
      have hnn_tT : 0 ≤ a * t * scaledTalenti a t :=
        mul_nonneg (mul_nonneg (le_of_lt ha) ht.1) (le_of_lt (scaledTalenti_pos ha t))
      have hsq_le : (a * t * scaledTalenti a t) ^ 2 ≤ 4 := by
        have hident_true : (a * t * scaledTalenti a t) ^ 2 * (1 + a ^ 4 * t ^ 2 / 3) =
            a ^ 4 * t ^ 2 := by
          calc
            (a * t * scaledTalenti a t) ^ 2 * (1 + a ^ 4 * t ^ 2 / 3) =
                a ^ 2 * t ^ 2 * ((scaledTalenti a t) ^ 2 * (1 + a ^ 4 * t ^ 2 / 3)) := by ring
            _ = a ^ 2 * t ^ 2 * a ^ 2 := by rw [hsq]
            _ = a ^ 4 * t ^ 2 := by ring
        have hpos_d : 0 < 1 + a ^ 4 * t ^ 2 / 3 := by positivity
        nlinarith
      have hle2 : a * t * scaledTalenti a t ≤ 2 := by nlinarith
      exact (le_div_iff₀' ha).mpr (by linarith)
    have ht2_T : t ^ 2 * shootSol a t ≤ (2 / a) * t := by
      calc
        t ^ 2 * shootSol a t ≤ t ^ 2 * scaledTalenti a t :=
          mul_le_mul_of_nonneg_left hv_t (sq_nonneg t)
        _ = t * (t * scaledTalenti a t) := by ring
        _ ≤ t * (2 / a) := mul_le_mul_of_nonneg_left hT_bound ht.1
        _ = (2 / a) * t := by ring
    have ht2_5 : t ^ 2 * (shootSol a t) ^ 5 ≤ t ^ 2 * (scaledTalenti a t) ^ 5 :=
      mul_le_mul_of_nonneg_left hv5_t (sq_nonneg t)
    linarith
  have hint_le := intervalIntegral.integral_mono_on (le_of_lt hR_ioo.1) hint_v
    (hint_T1.add hint_T5) hpt_bound
  rw [intervalIntegral.integral_add hint_T1 hint_T5] at hint_le
  have hint_lin : (∫ t in (0 : ℝ)..R, (2 / a) * t) = R ^ 2 / a := by
    have hd_l : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ 2 / a) ((2 / a) * t) t := by
      intro t
      have h := (hasDerivAt_pow 2 t).div_const a
      change HasDerivAt (fun x : ℝ ↦ x ^ 2 / a) _ t at h
      exact h.congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd_l t) hint_T1]
    ring
  have hint_5_le : (∫ t in (0 : ℝ)..R, t ^ 2 * (scaledTalenti a t) ^ 5) ≤ 2 / a := by
    have hval : (∫ t in (0 : ℝ)..R, t ^ 2 * (scaledTalenti a t) ^ 5) =
        (a ^ 2 * R ^ 3 / 3) * (scaledTalenti a R) ^ 3 := by
      rw [(hasDerivAt_scaledTalenti a R).deriv] at hflux_T
      linarith [hflux_T, show R ^ 2 * (-(a ^ 2 * R / 3) * (scaledTalenti a R) ^ 3) =
        -((a ^ 2 * R ^ 3 / 3) * (scaledTalenti a R) ^ 3) by ring]
    rw [hval]
    set Y := a * ((a ^ 2 * R ^ 3 / 3) * (scaledTalenti a R) ^ 3)
    have hY_nn : 0 ≤ Y := by
      dsimp only [Y]
      have hT_pos := scaledTalenti_pos ha R
      positivity
    have hY_sq : Y ^ 2 ≤ 4 := by
      have hsq := sq_scaledTalenti_mul a R
      have hid_Y : Y ^ 2 * (1 + a ^ 4 * R ^ 2 / 3) ^ 3 = (a ^ 4 * R ^ 2) ^ 3 / 9 := by
        calc
          Y ^ 2 * (1 + a ^ 4 * R ^ 2 / 3) ^ 3 =
              (a ^ 6 * R ^ 6 / 9) * ((scaledTalenti a R) ^ 2 * (1 + a ^ 4 * R ^ 2 / 3)) ^ 3 := by
            dsimp only [Y]
            ring
          _ = (a ^ 6 * R ^ 6 / 9) * (a ^ 2) ^ 3 := by rw [hsq]
          _ = (a ^ 4 * R ^ 2) ^ 3 / 9 := by ring
      set z := a ^ 4 * R ^ 2 / 3
      have hz_nn : 0 ≤ z := by
        dsimp only [z]
        positivity
      have h3z : (a ^ 4 * R ^ 2) ^ 3 / 9 = 3 * z ^ 3 := by
        dsimp only [z]
        ring
      have hpoly : 3 * z ^ 3 ≤ 4 * (1 + z) ^ 3 := by
        have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
        nlinarith
      have h1z_pos : 0 < (1 + z) ^ 3 := by positivity
      have hz_eq : 1 + a ^ 4 * R ^ 2 / 3 = 1 + z := rfl
      rw [hz_eq, h3z] at hid_Y
      by_contra hgt4
      push Not at hgt4
      have hmul_gt : 4 * (1 + z) ^ 3 < Y ^ 2 * (1 + z) ^ 3 :=
        mul_lt_mul_of_pos_right hgt4 h1z_pos
      linarith
    have hY_le2 : Y ≤ 2 := by nlinarith
    exact (le_div_iff₀' ha).mpr hY_le2
  have hflux_bound : R ^ 2 * (-deriv (shootSol a) R) ≤ 3 * R ^ 2 / a := by
    have hR2_gt1 : 1 < R ^ 2 := by nlinarith
    have h2_le : 2 / a ≤ 2 * R ^ 2 / a :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt ha)
    have hlhs : R ^ 2 * (-deriv (shootSol a) R) =
        ∫ t in (0 : ℝ)..R, t ^ 2 * (shootSol a t + (shootSol a t) ^ 5) := by
      linarith [hflux_v]
    calc
      R ^ 2 * (-deriv (shootSol a) R) ≤ R ^ 2 / a + 2 / a := by
        rw [hlhs, ← hint_lin]
        linarith
      _ ≤ R ^ 2 / a + 2 * R ^ 2 / a := by linarith
      _ = 3 * R ^ 2 / a := by ring
  have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR_ioo.1
  have h3_eq : 3 * R ^ 2 / a = R ^ 2 * (3 / a) := by ring
  rw [h3_eq] at hflux_bound
  exact le_of_mul_le_mul_left hflux_bound hR2_pos

/-- Lower bound $R \sin R (-v_a'(R)) \ge \frac{1}{64 a}$ at a first zero $R \in (\pi / 2, \pi)$
for $a \ge 2$. -/
theorem mul_sin_mul_neg_deriv_shootSol_ge {a R : ℝ} (ha2 : 2 ≤ a)
    (hR : R ∈ Ioo (Real.pi / 2) Real.pi) (hvR : shootSol a R = 0)
    (hv_pos : ∀ s ∈ Ico 0 R, 0 < shootSol a s) :
    1 / (64 * a) ≤ R * Real.sin R * (-deriv (shootSol a) R) := by
  have ha : 0 < a := by linarith
  have hR_gt1 : 1 < R := by linarith [pi_mem_Ioo_two_seven_halves.1, hR.1]
  have hR_ioo : R ∈ Ioo (0 : ℝ) (7 / 2) :=
    ⟨by linarith, lt_trans hR.2 pi_mem_Ioo_two_seven_halves.2⟩
  have hcd := contDiff_shootSol a
  have hc1 : ContDiff ℝ 1 (shootSol a) := hcd.of_le (by norm_num)
  have hc1_d : ContDiff ℝ 1 (deriv (shootSol a)) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at hcd
    exact hcd.2.2
  -- Green's identity: (w' sin t - w cos t)' = -t sin t v_a(t)^5 where w(t) = t v_a(t)
  set B : ℝ → ℝ := fun t ↦
    (shootSol a t + t * deriv (shootSol a) t) * Real.sin t - (t * shootSol a t) * Real.cos t
  have hd_B : ∀ t ∈ Ioo (0 : ℝ) R,
      HasDerivAt B (-(t * Real.sin t * (shootSol a t) ^ 5)) t := by
    intro t ht
    have hd_v := (hc1.differentiable one_ne_zero t).hasDerivAt
    have hd_dv := (hc1_d.differentiable one_ne_zero t).hasDerivAt
    have hd_w' := hd_v.add ((hasDerivAt_id t).mul hd_dv)
    have hd_w := (hasDerivAt_id t).mul hd_v
    have hd := (hd_w'.mul (Real.hasDerivAt_sin t)).sub (hd_w.mul (Real.hasDerivAt_cos t))
    change HasDerivAt B _ t at hd
    refine hd.congr_deriv ?_
    dsimp only [id]
    have hode := shootSol_ode ha ⟨ht.1, lt_trans ht.2 hR_ioo.2⟩
    have hd2_eq : t * deriv (deriv (shootSol a)) t =
        -2 * deriv (shootSol a) t - t * shootSol a t - t * (shootSol a t) ^ 5 := by
      have hmul : t * (deriv (deriv (shootSol a)) t + 2 / t * deriv (shootSol a) t +
          shootSol a t + (shootSol a t) ^ 5) = 0 := by
        rw [hode, mul_zero]
      have hdiv : t * (2 / t * deriv (shootSol a) t) = 2 * deriv (shootSol a) t := by
        field_simp [ne_of_gt ht.1]
      linarith
    calc
      (deriv (shootSol a) t + (1 * deriv (shootSol a) t + t * deriv (deriv (shootSol a)) t)) *
          Real.sin t +
        (shootSol a t + t * deriv (shootSol a) t) * Real.cos t -
        ((1 * shootSol a t + t * deriv (shootSol a) t) * Real.cos t +
          t * shootSol a t * -Real.sin t) =
        (2 * deriv (shootSol a) t + t * deriv (deriv (shootSol a)) t + t * shootSol a t) *
          Real.sin t := by ring
      _ = -(t * Real.sin t * (shootSol a t) ^ 5) := by
        rw [hd2_eq]
        ring
  have hc_B : Continuous B :=
    (((hc1.continuous.add (continuous_id.mul hc1_d.continuous)).mul Real.continuous_sin).sub
      ((continuous_id.mul hc1.continuous).mul Real.continuous_cos))
  have hc_rhs : Continuous (fun t ↦ t * Real.sin t * (shootSol a t) ^ 5) :=
    (continuous_id.mul Real.continuous_sin).mul (hc1.continuous.pow 5)
  have hftc_B := integral_eq_sub_of_hasDerivAt_of_le (le_of_lt hR_ioo.1) hc_B.continuousOn
    hd_B (hc_rhs.neg.intervalIntegrable 0 R)
  have hB0 : B 0 = 0 := by simp [B]
  have hBR : B R = R * Real.sin R * deriv (shootSol a) R := by
    dsimp only [B]
    rw [hvR]
    ring
  rw [intervalIntegral.integral_neg, hBR, hB0, sub_zero] at hftc_B
  have hgreen : R * Real.sin R * (-deriv (shootSol a) R) =
      ∫ t in (0 : ℝ)..R, t * Real.sin t * (shootSol a t) ^ 5 := by linarith
  rw [hgreen]
  obtain ⟨_, hsub_quad⟩ := shootSol_le_scaledTalenti_on_Icc ha hR_ioo hvR hv_pos
  obtain ⟨hnn, _, _⟩ := shootSol_nonneg_and_le_init ha hR_ioo hvR hv_pos
  set t1 := (a ^ 2)⁻¹
  set t2 := 2 * (a ^ 2)⁻¹
  have ha2_ge4 : 4 ≤ a ^ 2 := by nlinarith
  have ht1_pos : 0 < t1 := by
    dsimp only [t1]
    positivity
  have ht1_le_t2 : t1 ≤ t2 := by
    dsimp only [t1, t2]
    linarith
  have ht2_le_half : t2 ≤ 1 / 2 := by
    dsimp only [t2]
    rw [mul_inv_le_iff₀ (by positivity)]
    linarith
  have ht2_le_R : t2 ≤ R := by linarith
  have hnonneg_all : ∀ t ∈ Icc 0 R, 0 ≤ t * Real.sin t * (shootSol a t) ^ 5 := by
    intro t ht
    have hsin_nn : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (le_trans ht.2 (le_of_lt hR.2))
    exact mul_nonneg (mul_nonneg ht.1 hsin_nn) (pow_nonneg (hnn t ht) 5)
  have hsplit1 := (integral_add_adjacent_intervals (μ := volume)
    (hc_rhs.intervalIntegrable 0 t1) (hc_rhs.intervalIntegrable t1 R)).symm
  have hsplit2 := (integral_add_adjacent_intervals (μ := volume)
    (hc_rhs.intervalIntegrable t1 t2) (hc_rhs.intervalIntegrable t2 R)).symm
  have hint_left_nn : 0 ≤ ∫ t in (0 : ℝ)..t1, t * Real.sin t * (shootSol a t) ^ 5 :=
    intervalIntegral.integral_nonneg (le_of_lt ht1_pos) fun t ht ↦
      hnonneg_all t ⟨ht.1, le_trans ht.2 (le_trans ht1_le_t2 ht2_le_R)⟩
  have hint_right_nn : 0 ≤ ∫ t in t2..R, t * Real.sin t * (shootSol a t) ^ 5 :=
    intervalIntegral.integral_nonneg ht2_le_R fun t ht ↦
      hnonneg_all t ⟨le_trans (le_of_lt ht1_pos) (le_trans ht1_le_t2 ht.1), ht.2⟩
  have hmid_lower : ∀ t ∈ Icc t1 t2, a / 64 ≤ t * Real.sin t * (shootSol a t) ^ 5 := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht1_pos ht.1
    have ht_le1 : t ≤ 1 := by linarith [ht.2]
    have hsin_t : (1 / 2 : ℝ) * t1 ≤ Real.sin t :=
      le_trans (mul_le_mul_of_nonneg_left ht.1 (by norm_num))
        (sin_ge_half_of_mem_Icc_one ⟨le_of_lt ht_pos, ht_le1⟩)
    have hT_ge : (3 / 5 : ℝ) * a ≤ scaledTalenti a t := by
      have hsq := sq_scaledTalenti_mul a t
      have ha4_t2 : a ^ 4 * t ^ 2 ≤ 4 := by
        have ht_sq : t ^ 2 ≤ t2 ^ 2 := pow_le_pow_left₀ (le_of_lt ht_pos) ht.2 2
        have ht2_sq : a ^ 4 * t2 ^ 2 = 4 := by
          dsimp only [t2]
          field_simp [ne_of_gt ha]
          ring
        calc
          a ^ 4 * t ^ 2 ≤ a ^ 4 * t2 ^ 2 := mul_le_mul_of_nonneg_left ht_sq (by positivity)
          _ = 4 := ht2_sq
      have hT2_ge : ((3 / 5 : ℝ) * a) ^ 2 * (1 + a ^ 4 * t ^ 2 / 3) ≤
          (scaledTalenti a t) ^ 2 * (1 + a ^ 4 * t ^ 2 / 3) := by
        rw [hsq]
        have ha2_nn : 0 ≤ a ^ 2 := sq_nonneg a
        nlinarith
      have h1x_pos : 0 < 1 + a ^ 4 * t ^ 2 / 3 := by positivity
      have hsq_ge : ((3 / 5 : ℝ) * a) ^ 2 ≤ (scaledTalenti a t) ^ 2 :=
        le_of_mul_le_mul_right hT2_ge h1x_pos
      have hT_pos := scaledTalenti_pos ha t
      nlinarith
    have hquad_le : (1 / 6 : ℝ) * a * t ^ 2 ≤ (1 / 10 : ℝ) * a := by
      have ht_sq : t ^ 2 ≤ t2 ^ 2 := pow_le_pow_left₀ (le_of_lt ht_pos) ht.2 2
      have hval : (1 / 6 : ℝ) * a * t2 ^ 2 = 2 / (3 * a ^ 3) := by
        dsimp only [t2]
        field_simp [ne_of_gt ha]
        ring
      have ha4_ge16 : 16 ≤ a ^ 4 := by nlinarith [ha2_ge4]
      have h2_le : 2 / (3 * a ^ 3) ≤ (1 / 10 : ℝ) * a := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      calc
        (1 / 6 : ℝ) * a * t ^ 2 ≤ (1 / 6 : ℝ) * a * t2 ^ 2 :=
          mul_le_mul_of_nonneg_left ht_sq (by positivity)
        _ = 2 / (3 * a ^ 3) := hval
        _ ≤ (1 / 10 : ℝ) * a := h2_le
    have hv_ge : a / 2 ≤ shootSol a t := by
      have hsub_t := hsub_quad t ⟨le_of_lt ht_pos, le_trans ht.2 ht2_le_R⟩
      linarith
    have hv5_ge : (a / 2) ^ 5 ≤ (shootSol a t) ^ 5 :=
      pow_le_pow_left₀ (by positivity) hv_ge 5
    have ht_sin : (1 / 2 : ℝ) * t1 ^ 2 ≤ t * Real.sin t := by
      calc
        (1 / 2 : ℝ) * t1 ^ 2 = t1 * ((1 / 2 : ℝ) * t1) := by ring
        _ ≤ t * Real.sin t := mul_le_mul ht.1 hsin_t (by positivity) (le_of_lt ht_pos)
    calc
      a / 64 = ((1 / 2 : ℝ) * t1 ^ 2) * (a / 2) ^ 5 := by
        dsimp only [t1]
        field_simp [ne_of_gt ha]
        ring
      _ ≤ (t * Real.sin t) * (shootSol a t) ^ 5 :=
        mul_le_mul ht_sin hv5_ge (by positivity) (le_trans (by positivity) ht_sin)
      _ = t * Real.sin t * (shootSol a t) ^ 5 := by ring
  have hint_mid_ge : 1 / (64 * a) ≤ ∫ t in t1..t2, t * Real.sin t * (shootSol a t) ^ 5 := by
    have hconst : (∫ _ in t1..t2, a / 64) = 1 / (64 * a) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [t1, t2]
      field_simp [ne_of_gt ha]
      ring
    rw [← hconst]
    exact intervalIntegral.integral_mono_on ht1_le_t2 intervalIntegrable_const
      (hc_rhs.intervalIntegrable t1 t2) hmid_lower
  rw [hsplit1, hsplit2]
  linarith

private theorem abs_two_mul_cos_sub_sin_le {s : ℝ} (hs : 0 ≤ s) :
    |2 * s * Real.cos (2 * s) - Real.sin (2 * s)| ≤ 3 * s ^ 3 := by
  set g : ℝ → ℝ := fun u ↦ 2 * u * Real.cos (2 * u) - Real.sin (2 * u)
  have hd_g : ∀ u : ℝ, HasDerivAt g (-(4 * u * Real.sin (2 * u))) u := by
    intro u
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by
      have h := (hasDerivAt_id u).const_mul 2
      change HasDerivAt (fun x : ℝ ↦ 2 * x) _ u at h
      exact h.congr_deriv (mul_one 2)
    have hd1 := hlin.mul ((Real.hasDerivAt_cos (2 * u)).comp u hlin)
    have hd2 := (Real.hasDerivAt_sin (2 * u)).comp u hlin
    have hd := hd1.sub hd2
    change HasDerivAt g _ u at hd
    refine hd.congr_deriv ?_
    dsimp only [Function.comp]
    ring
  have hc_dg : Continuous (fun u ↦ -(4 * u * Real.sin (2 * u))) :=
    ((continuous_const.mul continuous_id).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg
  have hftc := integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd_g u) (hc_dg.intervalIntegrable 0 s)
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at hftc
  change |g s| ≤ 3 * s ^ 3
  rw [← hftc, ← Real.norm_eq_abs]
  have hint_rhs : IntervalIntegrable (fun u : ℝ ↦ 8 * u ^ 2) volume 0 s :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 s
  have hnorm_le : ‖∫ u in (0 : ℝ)..s, -(4 * u * Real.sin (2 * u))‖ ≤
      ∫ u in (0 : ℝ)..s, 8 * u ^ 2 := by
    refine intervalIntegral.norm_integral_le_of_norm_le hs (Eventually.of_forall fun u hu ↦ ?_)
      hint_rhs
    have hu_nn : 0 ≤ u := le_of_lt hu.1
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_nonneg hu_nn]
    have hsin_le : |Real.sin (2 * u)| ≤ 2 * u := by
      have h := Real.abs_sin_le_abs (x := 2 * u)
      have h2u : |2 * u| = 2 * u := abs_of_nonneg (by linarith)
      rwa [h2u] at h
    calc
      4 * u * |Real.sin (2 * u)| ≤ 4 * u * (2 * u) :=
        mul_le_mul_of_nonneg_left hsin_le (by positivity)
      _ = 8 * u ^ 2 := by ring
  have hint_val : (∫ u in (0 : ℝ)..s, 8 * u ^ 2) = (8 / 3 : ℝ) * s ^ 3 := by
    have hd_c : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ (8 / 3 : ℝ) * x ^ 3) (8 * u ^ 2) u := by
      intro u
      have h := (hasDerivAt_pow 3 u).const_mul (8 / 3 : ℝ)
      change HasDerivAt (fun x : ℝ ↦ (8 / 3 : ℝ) * x ^ 3) _ u at h
      exact h.congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd_c u) hint_rhs]
    ring
  rw [hint_val] at hnorm_le
  have hs3_nn : 0 ≤ s ^ 3 := pow_nonneg hs 3
  linarith

/-- Pohozhaev remainder bound
$\int_0^R s \lvert 2s \cos(2s) - \sin(2s)\rvert v_a(s)^6\,ds \le \frac{84}{a^4}$ at a first zero
$R \in (\pi / 2, \pi)$ for $a \ge 2$. -/
theorem pohozhaev_quintic_integral_le {a R : ℝ} (ha2 : 2 ≤ a)
    (hR : R ∈ Ioo (Real.pi / 2) Real.pi) (hvR : shootSol a R = 0)
    (hv_pos : ∀ s ∈ Ico 0 R, 0 < shootSol a s) :
    (∫ s in (0 : ℝ)..R, s * |2 * s * Real.cos (2 * s) - Real.sin (2 * s)| * (shootSol a s) ^ 6) ≤
      84 / a ^ 4 := by
  have ha : 0 < a := by linarith
  have hR_gt1 : 1 < R := by linarith [pi_mem_Ioo_two_seven_halves.1, hR.1]
  have hR_ioo : R ∈ Ioo (0 : ℝ) (7 / 2) :=
    ⟨by linarith, lt_trans hR.2 pi_mem_Ioo_two_seven_halves.2⟩
  have hle_T := (shootSol_le_scaledTalenti_on_Icc ha hR_ioo hvR hv_pos).1
  obtain ⟨hnn, _, _⟩ := shootSol_nonneg_and_le_init ha hR_ioo hvR hv_pos
  have hc_lhs : Continuous (fun s ↦
      s * |2 * s * Real.cos (2 * s) - Real.sin (2 * s)| * (shootSol a s) ^ 6) :=
    (continuous_id.mul
      ((((continuous_const.mul continuous_id).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).sub
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).abs)).mul
      (((contDiff_shootSol a).continuous).pow 6)
  have hc_maj : Continuous (fun s ↦ 3 * s ^ 4 * (scaledTalenti a s) ^ 6) :=
    (continuous_const.mul (continuous_pow 4)).mul ((continuous_scaledTalenti a).pow 6)
  have hstep1 :
      (∫ s in (0 : ℝ)..R, s * |2 * s * Real.cos (2 * s) - Real.sin (2 * s)| * (shootSol a s) ^ 6) ≤
        ∫ s in (0 : ℝ)..R, 3 * s ^ 4 * (scaledTalenti a s) ^ 6 := by
    refine intervalIntegral.integral_mono_on (le_of_lt hR_ioo.1) (hc_lhs.intervalIntegrable 0 R)
      (hc_maj.intervalIntegrable 0 R) fun s hs ↦ ?_
    have hs0 : 0 ≤ s := hs.1
    have hv6 : (shootSol a s) ^ 6 ≤ (scaledTalenti a s) ^ 6 :=
      pow_le_pow_left₀ (hnn s hs) (hle_T s hs) 6
    have hg_le := abs_two_mul_cos_sub_sin_le hs0
    calc
      s * |2 * s * Real.cos (2 * s) - Real.sin (2 * s)| * (shootSol a s) ^ 6 ≤
          s * (3 * s ^ 3) * (scaledTalenti a s) ^ 6 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hg_le hs0) hv6
          (pow_nonneg (hnn s hs) 6) (by positivity)
      _ = 3 * s ^ 4 * (scaledTalenti a s) ^ 6 := by ring
  set t1 := (a ^ 2)⁻¹
  have ht1_pos : 0 < t1 := by
    dsimp only [t1]
    positivity
  have ht1_le_R : t1 ≤ R := by
    have ht1_le1 : t1 ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    linarith
  have hsplit := (integral_add_adjacent_intervals (μ := volume)
    (hc_maj.intervalIntegrable 0 t1) (hc_maj.intervalIntegrable t1 R)).symm
  have hleft_le : (∫ s in (0 : ℝ)..t1, 3 * s ^ 4 * (scaledTalenti a s) ^ 6) ≤ 3 / a ^ 4 := by
    have hpt : ∀ s ∈ Icc 0 t1, 3 * s ^ 4 * (scaledTalenti a s) ^ 6 ≤ 3 / a ^ 2 := by
      intro s hs
      have hT_le_a : scaledTalenti a s ≤ a := by
        have hsq := sq_scaledTalenti_mul a s
        have h1 : (scaledTalenti a s) ^ 2 ≤ a ^ 2 := by
          have hextra : 0 ≤ (scaledTalenti a s) ^ 2 * (a ^ 4 * s ^ 2 / 3) := by positivity
          linarith
        have hT_pos := scaledTalenti_pos ha s
        nlinarith
      have hT6_le : (scaledTalenti a s) ^ 6 ≤ a ^ 6 :=
        pow_le_pow_left₀ (le_of_lt (scaledTalenti_pos ha s)) hT_le_a 6
      have hs4_le : s ^ 4 ≤ t1 ^ 4 := pow_le_pow_left₀ hs.1 hs.2 4
      calc
        3 * s ^ 4 * (scaledTalenti a s) ^ 6 ≤ 3 * t1 ^ 4 * a ^ 6 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hs4_le (by norm_num)) hT6_le
            (by positivity) (by positivity)
        _ = 3 / a ^ 2 := by
          dsimp only [t1]
          field_simp [ne_of_gt ha]
    have hconst : (∫ _ in (0 : ℝ)..t1, 3 / a ^ 2) = 3 / a ^ 4 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [t1]
      field_simp [ne_of_gt ha]
      ring
    rw [← hconst]
    exact intervalIntegral.integral_mono_on (le_of_lt ht1_pos) (hc_maj.intervalIntegrable 0 t1)
      intervalIntegrable_const hpt
  have hright_le : (∫ s in t1..R, 3 * s ^ 4 * (scaledTalenti a s) ^ 6) ≤ 81 / a ^ 4 := by
    have hc_inv2 : ContinuousOn (fun s ↦ 81 / (a ^ 6 * s ^ 2)) (Icc t1 R) :=
      continuousOn_const.div (continuousOn_const.mul (continuousOn_pow 2)) fun s hs ↦
        mul_ne_zero (pow_ne_zero 6 (ne_of_gt ha))
          (pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ht1_pos hs.1)))
    have hpt : ∀ s ∈ Icc t1 R, 3 * s ^ 4 * (scaledTalenti a s) ^ 6 ≤ 81 / (a ^ 6 * s ^ 2) := by
      intro s hs
      have hs_pos : 0 < s := lt_of_lt_of_le ht1_pos hs.1
      have hsq := sq_scaledTalenti_mul a s
      have hid6 : (scaledTalenti a s) ^ 6 * (1 + a ^ 4 * s ^ 2 / 3) ^ 3 = a ^ 6 := by
        calc
          (scaledTalenti a s) ^ 6 * (1 + a ^ 4 * s ^ 2 / 3) ^ 3 =
              ((scaledTalenti a s) ^ 2 * (1 + a ^ 4 * s ^ 2 / 3)) ^ 3 := by ring
          _ = (a ^ 2) ^ 3 := by rw [hsq]
          _ = a ^ 6 := by ring
      have hcube_ge : (a ^ 4 * s ^ 2 / 3) ^ 3 ≤ (1 + a ^ 4 * s ^ 2 / 3) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
      have hT6_mul : (scaledTalenti a s) ^ 6 * (a ^ 12 * s ^ 6 / 27) ≤ a ^ 6 := by
        calc
          (scaledTalenti a s) ^ 6 * (a ^ 12 * s ^ 6 / 27) =
              (scaledTalenti a s) ^ 6 * (a ^ 4 * s ^ 2 / 3) ^ 3 := by ring
          _ ≤ (scaledTalenti a s) ^ 6 * (1 + a ^ 4 * s ^ 2 / 3) ^ 3 :=
            mul_le_mul_of_nonneg_left hcube_ge (by positivity)
          _ = a ^ 6 := hid6
      rw [le_div_iff₀ (by positivity)]
      calc
        3 * s ^ 4 * (scaledTalenti a s) ^ 6 * (a ^ 6 * s ^ 2) =
            (81 / a ^ 6) * ((scaledTalenti a s) ^ 6 * (a ^ 12 * s ^ 6 / 27)) := by
          field_simp [ne_of_gt ha]
          ring
        _ ≤ (81 / a ^ 6) * a ^ 6 :=
          mul_le_mul_of_nonneg_left hT6_mul (by positivity)
        _ = 81 := by field_simp [ne_of_gt ha]
    have hd_ant : ∀ s ∈ uIcc t1 R,
        HasDerivAt (fun x ↦ -(81 / (a ^ 6 * x))) (81 / (a ^ 6 * s ^ 2)) s := by
      intro s hs
      rw [uIcc_of_le ht1_le_R] at hs
      have hs0 : s ≠ 0 := ne_of_gt (lt_of_lt_of_le ht1_pos hs.1)
      have h := (((hasDerivAt_id s).inv hs0).const_mul (81 / a ^ 6)).neg
      change HasDerivAt (fun x ↦ -((81 / a ^ 6) * x⁻¹)) _ s at h
      have hfn : (fun x : ℝ ↦ -((81 / a ^ 6) * x⁻¹)) = fun x : ℝ ↦ -(81 / (a ^ 6 * x)) := by
        ext x
        ring
      rw [hfn] at h
      refine h.congr_deriv ?_
      dsimp only [id]
      field_simp [ne_of_gt ha, hs0]
    have hint_inv2 : IntervalIntegrable (fun s ↦ 81 / (a ^ 6 * s ^ 2)) volume t1 R :=
      hc_inv2.intervalIntegrable_of_Icc ht1_le_R
    have hftc_inv := integral_eq_sub_of_hasDerivAt hd_ant hint_inv2
    have hval_le : -(81 / (a ^ 6 * R)) - -(81 / (a ^ 6 * t1)) ≤ 81 / a ^ 4 := by
      have h1 : 81 / (a ^ 6 * t1) = 81 / a ^ 4 := by
        dsimp only [t1]
        field_simp [ne_of_gt ha]
      have h2 : 0 ≤ 81 / (a ^ 6 * R) := by positivity
      linarith
    have hint_mono := intervalIntegral.integral_mono_on ht1_le_R (hc_maj.intervalIntegrable t1 R)
      hint_inv2 hpt
    linarith
  have hsum : 3 / a ^ 4 + 81 / a ^ 4 = 84 / a ^ 4 := by ring
  linarith

end Papers.arxiv_2601_08098

end
