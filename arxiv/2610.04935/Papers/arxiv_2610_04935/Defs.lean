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

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.RadialFunction
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.Sobolev.W1p.Zero
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Definitions and Functional Setup for Critical and Supercritical Radial NLS in a Ball

This module formalizes the geometric, Sobolev, and differential-operator definitions for classical
radial normalized solutions to critical and supercritical nonlinear Schrödinger equations on the
Euclidean unit ball `B₁ ⊂ ℝ^N` (`N ≥ 3`).

## Main declarations

* `Papers.arxiv_2610_04935.sobolevCritTwoStar`: Sobolev critical exponent `2* = 2N / (N - 2)`.
* `Papers.arxiv_2610_04935.sobolevCritPower`: Sobolev critical power `p_c = (N + 2) / (N - 2)`.
* `Papers.arxiv_2610_04935.critAlpha`, `Papers.arxiv_2610_04935.superAlpha`,
  `Papers.arxiv_2610_04935.superBeta`, `Papers.arxiv_2610_04935.superFowlerC`,
  `Papers.arxiv_2610_04935.liouvilleM`, `Papers.arxiv_2610_04935.liouvilleK`: scaling,
  Fowler, and Liouville exponents used in the critical and supercritical ODE reductions.
* `Papers.arxiv_2610_04935.powerNonlin`: signed power nonlinearity `|s|^(p - 1) * s` together
  with its `C¹` regularity and local Lipschitz bounds for `p > 1`.
* `Papers.arxiv_2610_04935.unitSphereArea`: surface measure `|𝕊^{N-1}|` of the unit sphere in
  `ℝ^N`.
* `Papers.arxiv_2610_04935.ballMass`: `L²` mass `∫_{B₁} |u(x)|² dx` on the Euclidean unit ball.
* `Papers.arxiv_2610_04935.MemUnitBallH01`: membership in `H₀¹(B₁)` via `TauCeti.W1p0`.
* `Papers.arxiv_2610_04935.IsRadialDirichletSol`: classical radial Dirichlet solution
  `u ∈ C²(B₁) ∩ C¹(B̄₁) ∩ H₀¹(B₁)` of `-Δu + λu = |u|^(p - 1) u` in `B₁` with `u = 0` on `∂B₁`.
* `Papers.arxiv_2610_04935.IsNormalizedRadialSol`: radial Dirichlet solution of prescribed `L²`
  mass `ρ`.
* `Papers.arxiv_2610_04935.radialAttainableMassSet`,
  `Papers.arxiv_2610_04935.critRadialAttainableMassSet`: sets `ℛ_rad(p)` and `ℛ_rad` of `L²`
  masses attained by nontrivial classical radial Dirichlet solutions.

## Source correspondence

* Source: `arXiv:2610.04935v2` (`arXiv:2610.04935`,
  `nlsballradopen20261003.tex`, lines 65–84).
* Built under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04935

open MeasureTheory Metric Set Topology InnerProductSpace Laplacian

/-! ### 1. Sobolev Exponents and Fowler / Liouville Scaling Constants -/

/-- The Sobolev critical exponent `2* = 2N / (N - 2)` in dimension `N`. -/
noncomputable def sobolevCritTwoStar (N : ℕ) : ℝ :=
  2 * (N : ℝ) / ((N : ℝ) - 2)

theorem sobolevCritTwoStar_def (N : ℕ) :
    sobolevCritTwoStar N = 2 * (N : ℝ) / ((N : ℝ) - 2) := by rfl

/-- The Sobolev critical nonlinearity power `p_c = (N + 2) / (N - 2)` in dimension `N`. -/
noncomputable def sobolevCritPower (N : ℕ) : ℝ :=
  ((N : ℝ) + 2) / ((N : ℝ) - 2)

theorem sobolevCritPower_def (N : ℕ) :
    sobolevCritPower N = ((N : ℝ) + 2) / ((N : ℝ) - 2) := by rfl

/-- The critical Fowler scaling exponent `α = (N - 2) / 2`. -/
noncomputable def critAlpha (N : ℕ) : ℝ :=
  ((N : ℝ) - 2) / 2

theorem critAlpha_def (N : ℕ) :
    critAlpha N = ((N : ℝ) - 2) / 2 := by rfl

/-- The supercritical scaling exponent `α = 2 / (p - 1)`. -/
noncomputable def superAlpha (p : ℝ) : ℝ :=
  2 / (p - 1)

theorem superAlpha_def (p : ℝ) :
    superAlpha p = 2 / (p - 1) := by rfl

/-- The supercritical Fowler damping coefficient `β = N - 2 - 2α`. -/
noncomputable def superBeta (N : ℕ) (p : ℝ) : ℝ :=
  (N : ℝ) - 2 - 2 * superAlpha p

theorem superBeta_def (N : ℕ) (p : ℝ) :
    superBeta N p = (N : ℝ) - 2 - 2 * superAlpha p := by rfl

/-- The supercritical Fowler linear coefficient `c = α (N - 2 - α)`. -/
noncomputable def superFowlerC (N : ℕ) (p : ℝ) : ℝ :=
  superAlpha p * ((N : ℝ) - 2 - superAlpha p)

theorem superFowlerC_def (N : ℕ) (p : ℝ) :
    superFowlerC N p = superAlpha p * ((N : ℝ) - 2 - superAlpha p) := by rfl

/-- The radial Liouville transformation exponent `m = (N - 1) / 2`. -/
noncomputable def liouvilleM (N : ℕ) : ℝ :=
  ((N : ℝ) - 1) / 2

theorem liouvilleM_def (N : ℕ) :
    liouvilleM N = ((N : ℝ) - 1) / 2 := by rfl

/-- The radial Liouville centrifugal coefficient `k = (N - 1)(N - 3) / 4`. -/
noncomputable def liouvilleK (N : ℕ) : ℝ :=
  ((N : ℝ) - 1) * ((N : ℝ) - 3) / 4

theorem liouvilleK_def (N : ℕ) :
    liouvilleK N = ((N : ℝ) - 1) * ((N : ℝ) - 3) / 4 := by rfl

private lemma nat_sub_two_pos {N : ℕ} (hN : 3 ≤ N) : 0 < (N : ℝ) - 2 := by
  have h3 : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  linarith

theorem two_lt_sobolevCritTwoStar {N : ℕ} (hN : 3 ≤ N) :
    2 < sobolevCritTwoStar N := by
  rw [sobolevCritTwoStar_def, lt_div_iff₀ (nat_sub_two_pos hN)]
  linarith

theorem sobolevCritTwoStar_pos {N : ℕ} (hN : 3 ≤ N) :
    0 < sobolevCritTwoStar N :=
  lt_trans zero_lt_two (two_lt_sobolevCritTwoStar hN)

theorem div_sobolevCritTwoStar_eq {N : ℕ} (hN : 3 ≤ N) :
    (N : ℝ) / sobolevCritTwoStar N = ((N : ℝ) - 2) / 2 := by
  have hpos : (N : ℝ) - 2 ≠ 0 := (nat_sub_two_pos hN).ne'
  have hN0 : (N : ℝ) ≠ 0 := by linarith [nat_sub_two_pos hN]
  rw [sobolevCritTwoStar_def]
  field_simp

theorem sobolevCritTwoStar_sub_two {N : ℕ} (hN : 3 ≤ N) :
    sobolevCritTwoStar N - 2 = 4 / ((N : ℝ) - 2) := by
  have hpos : (N : ℝ) - 2 ≠ 0 := (nat_sub_two_pos hN).ne'
  rw [sobolevCritTwoStar_def]
  field_simp
  ring

theorem sobolevCritPower_eq_twoStar_sub_one {N : ℕ} (hN : 3 ≤ N) :
    sobolevCritPower N = sobolevCritTwoStar N - 1 := by
  have hpos : (N : ℝ) - 2 ≠ 0 := (nat_sub_two_pos hN).ne'
  rw [sobolevCritPower_def, sobolevCritTwoStar_def]
  field_simp
  ring

theorem sobolevCritPower_add_one {N : ℕ} (hN : 3 ≤ N) :
    sobolevCritPower N + 1 = sobolevCritTwoStar N := by
  linarith [sobolevCritPower_eq_twoStar_sub_one hN]

theorem sobolevCritPower_sub_one {N : ℕ} (hN : 3 ≤ N) :
    sobolevCritPower N - 1 = 4 / ((N : ℝ) - 2) := by
  linarith [sobolevCritPower_eq_twoStar_sub_one hN, sobolevCritTwoStar_sub_two hN]

theorem one_lt_sobolevCritPower {N : ℕ} (hN : 3 ≤ N) :
    1 < sobolevCritPower N := by
  linarith [sobolevCritPower_eq_twoStar_sub_one hN, two_lt_sobolevCritTwoStar hN]

theorem sobolevCritPower_pos {N : ℕ} (hN : 3 ≤ N) :
    0 < sobolevCritPower N :=
  lt_trans zero_lt_one (one_lt_sobolevCritPower hN)

theorem critAlpha_pos {N : ℕ} (hN : 3 ≤ N) : 0 < critAlpha N := by
  rw [critAlpha_def]
  linarith [nat_sub_two_pos hN]

theorem two_mul_critAlpha_add_one (N : ℕ) :
    2 * critAlpha N + 1 = (N : ℝ) - 1 := by
  rw [critAlpha_def]; ring

theorem critAlpha_mul_four_div {N : ℕ} (hN : 3 ≤ N) :
    critAlpha N * (4 / ((N : ℝ) - 2)) = 2 := by
  have hpos : (N : ℝ) - 2 ≠ 0 := (nat_sub_two_pos hN).ne'
  rw [critAlpha_def]
  field_simp
  ring

theorem superAlpha_pos {p : ℝ} (hp : 1 < p) : 0 < superAlpha p := by
  rw [superAlpha_def]
  exact div_pos zero_lt_two (by linarith)

theorem superAlpha_mul_sub_one {p : ℝ} (hp : 1 < p) :
    superAlpha p * (p - 1) = 2 := by
  have hp' : p - 1 ≠ 0 := by linarith
  rw [superAlpha_def]
  exact div_mul_cancel₀ 2 hp'

theorem superAlpha_mul_eq_add_two {p : ℝ} (hp : 1 < p) :
    superAlpha p * p = superAlpha p + 2 := by
  linarith [superAlpha_mul_sub_one hp]

theorem superAlpha_lt_critAlpha {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : sobolevCritPower N < p) :
    superAlpha p < critAlpha N := by
  have hp1 : 1 < p := lt_trans (one_lt_sobolevCritPower hN) hp
  have hsub : 4 / ((N : ℝ) - 2) < p - 1 := by
    linarith [sobolevCritPower_sub_one hN]
  have hN2 : 0 < (N : ℝ) - 2 := nat_sub_two_pos hN
  rw [superAlpha_def, critAlpha_def, div_lt_div_iff₀ (by linarith) zero_lt_two]
  rw [div_lt_iff₀ hN2] at hsub
  linarith

theorem superBeta_pos {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : sobolevCritPower N < p) :
    0 < superBeta N p := by
  have hlt := superAlpha_lt_critAlpha hN hp
  rw [superBeta_def]
  rw [critAlpha_def] at hlt
  linarith

theorem superFowlerC_pos {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : sobolevCritPower N < p) :
    0 < superFowlerC N p := by
  have hp1 : 1 < p := lt_trans (one_lt_sobolevCritPower hN) hp
  have hα : 0 < superAlpha p := superAlpha_pos hp1
  have hlt := superAlpha_lt_critAlpha hN hp
  rw [critAlpha_def] at hlt
  rw [superFowlerC_def]
  exact mul_pos hα (by linarith)

theorem superFowler_coeff_cancel (N : ℕ) (p : ℝ) :
    superAlpha p ^ 2 + superBeta N p * superAlpha p - superFowlerC N p = 0 := by
  rw [superBeta_def, superFowlerC_def]; ring

theorem liouvilleM_pos {N : ℕ} (hN : 3 ≤ N) : 0 < liouvilleM N := by
  rw [liouvilleM_def]
  linarith [nat_sub_two_pos hN]

theorem liouvilleK_nonneg {N : ℕ} (hN : 3 ≤ N) : 0 ≤ liouvilleK N := by
  have h3 : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  rw [liouvilleK_def]
  nlinarith

theorem liouvilleM_mul_sub_one (N : ℕ) :
    liouvilleM N * (liouvilleM N - 1) = liouvilleK N := by
  rw [liouvilleM_def, liouvilleK_def]; ring

/-! ### 2. Signed Power Nonlinearity `|s|^(p - 1) s` -/

/-- The odd power nonlinearity `|s|^(p - 1) * s` for real exponent `p`. -/
noncomputable def powerNonlin (p s : ℝ) : ℝ :=
  |s| ^ (p - 1) * s

theorem powerNonlin_def (p s : ℝ) :
    powerNonlin p s = |s| ^ (p - 1) * s := by rfl

@[simp]
theorem powerNonlin_zero (p : ℝ) : powerNonlin p 0 = 0 := by
  simp [powerNonlin_def]

@[simp]
theorem powerNonlin_one_right (p : ℝ) : powerNonlin p 1 = 1 := by
  simp [powerNonlin_def]

@[simp]
theorem powerNonlin_neg (p s : ℝ) : powerNonlin p (-s) = -powerNonlin p s := by
  simp [powerNonlin_def]

theorem powerNonlin_of_nonneg {p s : ℝ} (hp : 1 < p) (hs : 0 ≤ s) :
    powerNonlin p s = s ^ p := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [powerNonlin_zero, Real.zero_rpow (by linarith)]
  · rw [powerNonlin_def, abs_of_pos hs_pos, ← Real.rpow_add_one hs_pos.ne']
    ring_nf

theorem powerNonlin_mul_nonneg {p c s : ℝ} (hp : 1 < p) (hc : 0 ≤ c) :
    powerNonlin p (c * s) = c ^ p * powerNonlin p s := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · rw [powerNonlin_def, powerNonlin_def, abs_mul, abs_of_pos hc_pos,
      Real.mul_rpow hc_pos.le (abs_nonneg s)]
    have hc_pow : c ^ (p - 1) * c = c ^ p := by
      rw [← Real.rpow_add_one hc_pos.ne']
      ring_nf
    calc
      c ^ (p - 1) * |s| ^ (p - 1) * (c * s)
        = (c ^ (p - 1) * c) * (|s| ^ (p - 1) * s) := by ring
      _ = c ^ p * (|s| ^ (p - 1) * s) := by rw [hc_pow]

theorem powerNonlin_mul_self {p s : ℝ} (hp : 0 < p) :
    powerNonlin p s * s = |s| ^ (p + 1) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [Real.zero_rpow (by linarith : p + 1 ≠ 0)]
  · have habs : 0 < |s| := abs_pos.mpr hs
    have hsq : s * s = |s| ^ (2 : ℝ) := by
      rw [Real.rpow_two, sq_abs]
      ring
    calc
      powerNonlin p s * s = |s| ^ (p - 1) * (s * s) := by rw [powerNonlin_def]; ring
      _ = |s| ^ (p - 1) * |s| ^ (2 : ℝ) := by rw [hsq]
      _ = |s| ^ (p - 1 + 2) := (Real.rpow_add habs (p - 1) 2).symm
      _ = |s| ^ (p + 1) := by ring_nf

theorem abs_powerNonlin {p s : ℝ} (hp : 1 < p) :
    |powerNonlin p s| = |s| ^ p := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · have habs : 0 < |s| := abs_pos.mpr hs
    rw [powerNonlin_def, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _),
      ← Real.rpow_add_one habs.ne']
    ring_nf

theorem powerNonlin_sobolevCritPower {N : ℕ} (hN : 3 ≤ N) (s : ℝ) :
    powerNonlin (sobolevCritPower N) s = |s| ^ (sobolevCritTwoStar N - 2) * s := by
  rw [powerNonlin_def, sobolevCritPower_eq_twoStar_sub_one hN]
  ring_nf

theorem hasDerivAt_powerNonlin {p s : ℝ} (hp : 1 < p) :
    HasDerivAt (powerNonlin p) (p * |s| ^ (p - 1)) s := by
  rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
  · have h_eq : powerNonlin p =ᶠ[𝓝 s] fun x ↦ -((-x) ^ p) := by
      filter_upwards [gt_mem_nhds hs_neg] with x hx
      have hnx : 0 ≤ -x := by linarith
      calc
        powerNonlin p x = -powerNonlin p (-x) := by simp
        _ = -((-x) ^ p) := by rw [powerNonlin_of_nonneg hp hnx]
    have hd : HasDerivAt (fun x : ℝ ↦ -((-x) ^ p)) (p * |s| ^ (p - 1)) s := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) s := (hasDerivAt_id s).neg
      have h2 : HasDerivAt (fun x : ℝ ↦ (-x) ^ p) (-1 * p * (-s) ^ (p - 1)) s :=
        h1.rpow_const (p := p) (Or.inl (by linarith))
      have h3 := h2.neg
      rw [show -(-1 * p * (-s) ^ (p - 1)) = p * |s| ^ (p - 1) by
        rw [abs_of_neg hs_neg]; ring] at h3
      exact h3
    exact hd.congr_of_eventuallyEq h_eq
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hp1 : 0 < p - 1 := by linarith
    have hδ : 0 < ε ^ (1 / (p - 1)) := Real.rpow_pos_of_pos hε _
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hh
    simp only [zero_add, powerNonlin_zero, sub_zero, abs_zero, Real.zero_rpow hp1.ne',
      mul_zero, smul_zero, Real.norm_eq_abs]
    rw [powerNonlin_def, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg h) _)]
    rcases eq_or_ne h 0 with rfl | hh0
    · simp [Real.zero_rpow hp1.ne']
    · have habs : 0 < |h| := abs_pos.mpr hh0
      have hle : |h| ^ (p - 1) ≤ ε := by
        calc
          |h| ^ (p - 1) ≤ (ε ^ (1 / (p - 1))) ^ (p - 1) :=
            Real.rpow_le_rpow habs.le hh.le hp1.le
          _ = ε := by
            rw [← Real.rpow_mul hε.le, one_div_mul_cancel hp1.ne', Real.rpow_one]
      exact mul_le_mul_of_nonneg_right hle habs.le
  · have h_eq : powerNonlin p =ᶠ[𝓝 s] fun x ↦ x ^ p := by
      filter_upwards [lt_mem_nhds hs_pos] with x hx
      exact powerNonlin_of_nonneg hp hx.le
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * |s| ^ (p - 1)) s := by
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ p) (1 * p * s ^ (p - 1)) s :=
        (hasDerivAt_id s).rpow_const (p := p) (Or.inl hs_pos.ne')
      rw [show 1 * p * s ^ (p - 1) = p * |s| ^ (p - 1) by
        rw [abs_of_pos hs_pos]; ring] at h2
      exact h2
    exact hd.congr_of_eventuallyEq h_eq

/-- For every `p > 1`, the signed power nonlinearity `s ↦ |s|^(p - 1) s` is `C¹` on `ℝ`. -/
theorem contDiff_one_powerNonlin {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (powerNonlin p) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_powerNonlin hp).differentiableAt, ?_⟩
  have hderiv : deriv (powerNonlin p) = fun s ↦ p * |s| ^ (p - 1) :=
    funext fun s ↦ (hasDerivAt_powerNonlin hp).deriv
  rw [hderiv]
  exact continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))

/-- Derivative of the potential `s ↦ |s|^(p + 1) / (p + 1)` equals `powerNonlin p s`. -/
theorem hasDerivAt_abs_rpow_div {p s : ℝ} (hp : 1 < p) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ (p + 1) / (p + 1)) (powerNonlin p s) s := by
  have hp_pos : (p + 1 : ℝ) ≠ 0 := by linarith
  have hp_gt : (0 : ℝ) < p + 1 := by linarith
  rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
  · have h_eq : (fun x : ℝ ↦ |x| ^ (p + 1) / (p + 1)) =ᶠ[𝓝 s]
        fun x ↦ (-x) ^ (p + 1) / (p + 1) := by
      filter_upwards [gt_mem_nhds hs_neg] with x hx
      rw [abs_of_neg hx]
    have hd : HasDerivAt (fun x : ℝ ↦ (-x) ^ (p + 1) / (p + 1)) (powerNonlin p s) s := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) s := (hasDerivAt_id s).neg
      have h2 : HasDerivAt (fun x : ℝ ↦ (-x) ^ (p + 1) / (p + 1))
          (-1 * (p + 1) * (-s) ^ (p + 1 - 1) / (p + 1)) s :=
        (h1.rpow_const (p := p + 1) (Or.inl (by linarith))).div_const (p + 1)
      have hns : 0 < -s := by linarith
      have hrw : -1 * (p + 1) * (-s) ^ (p + 1 - 1) / (p + 1) = powerNonlin p s := by
        rw [powerNonlin_def, abs_of_neg hs_neg, add_sub_cancel_right]
        have hr : (-s) ^ p = (-s) ^ (p - 1) * (-s) := by
          rw [← Real.rpow_add_one hns.ne']
          ring_nf
        rw [hr]
        field_simp
      rwa [hrw] at h2
    exact hd.congr_of_eventuallyEq h_eq
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hp0 : 0 < p := by linarith
    have hδ : 0 < ((p + 1) * ε) ^ (1 / p) := Real.rpow_pos_of_pos (mul_pos hp_gt hε) _
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hh
    simp only [zero_add, abs_zero, Real.zero_rpow hp_pos, zero_div, sub_zero,
      powerNonlin_zero, smul_zero, Real.norm_eq_abs]
    rcases eq_or_ne h 0 with rfl | hh0
    · simp [Real.zero_rpow hp_pos]
    · have habs : 0 < |h| := abs_pos.mpr hh0
      have hdiv_nonneg : 0 ≤ |h| ^ (p + 1) / (p + 1) :=
        div_nonneg (Real.rpow_nonneg habs.le _) hp_gt.le
      rw [abs_of_nonneg hdiv_nonneg, div_le_iff₀ hp_gt]
      have hle : |h| ^ p ≤ (p + 1) * ε := by
        calc
          |h| ^ p ≤ (((p + 1) * ε) ^ (1 / p)) ^ p :=
            Real.rpow_le_rpow habs.le hh.le hp0.le
          _ = (p + 1) * ε := by
            rw [← Real.rpow_mul (mul_pos hp_gt hε).le, one_div_mul_cancel hp0.ne', Real.rpow_one]
      calc
        |h| ^ (p + 1) = |h| ^ p * |h| := Real.rpow_add_one habs.ne' p
        _ ≤ (p + 1) * ε * |h| := mul_le_mul_of_nonneg_right hle habs.le
        _ = ε * |h| * (p + 1) := by ring
  · have h_eq : (fun x : ℝ ↦ |x| ^ (p + 1) / (p + 1)) =ᶠ[𝓝 s]
        fun x ↦ x ^ (p + 1) / (p + 1) := by
      filter_upwards [lt_mem_nhds hs_pos] with x hx
      rw [abs_of_pos hx]
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ (p + 1) / (p + 1)) (powerNonlin p s) s := by
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (p + 1) / (p + 1))
          (1 * (p + 1) * s ^ (p + 1 - 1) / (p + 1)) s :=
        ((hasDerivAt_id s).rpow_const (p := p + 1) (Or.inl hs_pos.ne')).div_const (p + 1)
      have hrw : 1 * (p + 1) * s ^ (p + 1 - 1) / (p + 1) = powerNonlin p s := by
        rw [powerNonlin_def, abs_of_pos hs_pos, add_sub_cancel_right]
        have hr : s ^ p = s ^ (p - 1) * s := by
          rw [← Real.rpow_add_one hs_pos.ne']
          ring_nf
        rw [hr]
        field_simp
      rwa [hrw] at h2
    exact hd.congr_of_eventuallyEq h_eq

/-- Explicit Lipschitz bound for `powerNonlin p` on `[-B, B]` for `p > 1`. -/
theorem abs_powerNonlin_sub_le {p B x y : ℝ} (hp : 1 < p) (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |powerNonlin p x - powerNonlin p y| ≤ p * B ^ (p - 1) * |x - y| := by
  have hdiff : Differentiable ℝ (powerNonlin p) :=
    fun s ↦ (hasDerivAt_powerNonlin hp).differentiableAt
  have hbound : ∀ z ∈ Icc (-B) B, ‖deriv (powerNonlin p) z‖ ≤ p * B ^ (p - 1) := by
    intro z hz
    have hza : |z| ≤ B := abs_le.mpr hz
    rw [(hasDerivAt_powerNonlin hp).deriv, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg z) _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg z) hza (by linarith)) (by linarith)
  have hmem_x : x ∈ Icc (-B) B := abs_le.mp hx
  have hmem_y : y ∈ Icc (-B) B := abs_le.mp hy
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (-B) B).norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ hdiff z) hbound hmem_y hmem_x

/-! ### 3. Euclidean Unit Ball, Sphere Surface Area, `H₀¹(B₁)`, and Radial Solutions -/

/-- The open unit ball `B₁ ⊂ ℝ^N` as an element of `TopologicalSpace.Opens`. -/
noncomputable def unitBallOpens (N : ℕ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

@[simp]
theorem coe_unitBallOpens (N : ℕ) :
    (unitBallOpens N : Set (EuclideanSpace ℝ (Fin N))) = Metric.ball 0 1 := by rfl

/-- Surface area `|𝕊^{N-1}|` of the unit sphere in `ℝ^N`, defined canonically via the spherical
disintegration measure `volume.toSphere` from `Mathlib`/`TauCeti`. -/
noncomputable def unitSphereArea (N : ℕ) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere.real Set.univ

theorem unitSphereArea_def (N : ℕ) :
    unitSphereArea N = (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere.real Set.univ := by
  rfl

/-- In dimension `N ≥ 1`, the surface area `|𝕊^{N-1}|` is strictly positive. -/
theorem unitSphereArea_pos {N : ℕ} (hN : 1 ≤ N) : 0 < unitSphereArea N := by
  have hne : NeZero N := ⟨by omega⟩
  have hball_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin N))).real (Metric.ball 0 1) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      measure_ball_lt_top.ne
  have hid := TauCeti.integral_Ioo_pow_mul_toSphere_real_univ
    (E := EuclideanSpace ℝ (Fin N)) (μ := volume) (R := 1)
  rw [← unitSphereArea_def] at hid
  have h_nonneg : 0 ≤ unitSphereArea N := by
    rw [unitSphereArea_def]
    exact ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le h_nonneg with h0 | hpos
  · exfalso
    rw [← h0, mul_zero] at hid
    linarith
  · exact hpos

/-- The `L²` mass `∫_{B₁} |u(x)|² dx` of a scalar function on the Euclidean unit ball `B₁ ⊂ ℝ^N`. -/
noncomputable def ballMass {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, |u x| ^ 2

theorem ballMass_def {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    ballMass u = ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, |u x| ^ 2 := by rfl

theorem ballMass_eq_integral_sq {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    ballMass u = ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, u x ^ 2 := by
  simp_rw [ballMass_def, sq_abs]

theorem ballMass_nonneg {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ) : 0 ≤ ballMass u := by
  rw [ballMass_def]
  exact setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _

@[simp]
theorem ballMass_neg {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    ballMass (-u) = ballMass u := by
  simp [ballMass_def]

/-- Membership of `u : ℝ^N → ℝ` in `H₀¹(B₁)`, represented canonically via `TauCeti.W1p0`. -/
def MemUnitBallH01 {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∃ U₀ : TauCeti.W1p0 volume (unitBallOpens N) 2,
    TauCeti.W1p.value (U₀ : TauCeti.W1p volume (unitBallOpens N) 2) =ᵐ[
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)] u

theorem memUnitBallH01_def {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    MemUnitBallH01 u =
      ∃ U₀ : TauCeti.W1p0 volume (unitBallOpens N) 2,
        TauCeti.W1p.value (U₀ : TauCeti.W1p volume (unitBallOpens N) 2) =ᵐ[
          volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)] u := by rfl

@[simp]
theorem memUnitBallH01_iff {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ} :
    MemUnitBallH01 u ↔
      ∃ U₀ : TauCeti.W1p0 volume (unitBallOpens N) 2,
        TauCeti.W1p.value (U₀ : TauCeti.W1p volume (unitBallOpens N) 2) =ᵐ[
          volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)] u := by rfl

/-- Classical radial Dirichlet solution `(u, λ)` of `-Δu + λu = |u|^(p - 1) u` in `B₁ ⊂ ℝ^N` with
`u ∈ C²(B₁) ∩ C¹(B̄₁) ∩ H₀¹(B₁)` and `u = 0` on `∂B₁`. -/
def IsRadialDirichletSol (N : ℕ) (p : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) (lam : ℝ) : Prop :=
  Function.IsRadial u ∧
    ContDiffOn ℝ 2 u (Metric.ball 0 1) ∧
    ContDiffOn ℝ 1 u (Metric.closedBall 0 1) ∧
    MemUnitBallH01 u ∧
    (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, u x = 0) ∧
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      -(Δ u x) + lam * u x = powerNonlin p (u x))

theorem isRadialDirichletSol_def (N : ℕ) (p : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) (lam : ℝ) :
    IsRadialDirichletSol N p u lam =
      (Function.IsRadial u ∧
        ContDiffOn ℝ 2 u (Metric.ball 0 1) ∧
        ContDiffOn ℝ 1 u (Metric.closedBall 0 1) ∧
        MemUnitBallH01 u ∧
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, u x = 0) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
          -(Δ u x) + lam * u x = powerNonlin p (u x))) := by rfl

@[simp]
theorem isRadialDirichletSol_iff {N : ℕ} {p : ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ} {lam : ℝ} :
    IsRadialDirichletSol N p u lam ↔
      Function.IsRadial u ∧
        ContDiffOn ℝ 2 u (Metric.ball 0 1) ∧
        ContDiffOn ℝ 1 u (Metric.closedBall 0 1) ∧
        MemUnitBallH01 u ∧
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, u x = 0) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
          -(Δ u x) + lam * u x = powerNonlin p (u x)) := by rfl

/-- At the Sobolev critical power `p_c = (N + 2) / (N - 2)`, `IsRadialDirichletSol` matches
`-Δu + λu = |u|^(2* - 2) u` verbatim. -/
theorem isRadialDirichletSol_crit_iff {N : ℕ} (hN : 3 ≤ N)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {lam : ℝ} :
    IsRadialDirichletSol N (sobolevCritPower N) u lam ↔
      Function.IsRadial u ∧
        ContDiffOn ℝ 2 u (Metric.ball 0 1) ∧
        ContDiffOn ℝ 1 u (Metric.closedBall 0 1) ∧
        MemUnitBallH01 u ∧
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, u x = 0) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
          -(Δ u x) + lam * u x =
            |u x| ^ (sobolevCritTwoStar N - 2) * u x) := by
  simp_rw [isRadialDirichletSol_iff, powerNonlin_sobolevCritPower hN]

/-- Sign symmetry `u ↦ -u` preserves `IsRadialDirichletSol`. -/
theorem IsRadialDirichletSol.neg {N : ℕ} {p : ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ} {lam : ℝ}
    (h : IsRadialDirichletSol N p u lam) :
    IsRadialDirichletSol N p (-u) lam := by
  rcases h with ⟨hrad, hc2, hc1, ⟨U₀, hU₀⟩, hbdry, hpde⟩
  refine ⟨?_, hc2.neg, hc1.neg, ?_, ?_, ?_⟩
  · intro x y hxy
    simp [hrad hxy]
  · refine ⟨-U₀, ?_⟩
    have hneg := TauCeti.W1p.value_neg_ae (U₀ : TauCeti.W1p volume (unitBallOpens N) 2)
    exact hneg.trans hU₀.neg
  · intro x hx
    simp [hbdry x hx]
  · intro x hx
    have hlap : Δ (-u) x = -(Δ u x) := by
      rw [InnerProductSpace.laplacian_neg]; rfl
    rw [hlap]
    simp only [Pi.neg_apply, powerNonlin_neg]
    linarith [hpde x hx]

/-- A function `u : ℝ^N → ℝ` is nontrivial on the unit ball `B₁` if `u(x) ≠ 0` for some `x ∈ B₁`. -/
def IsNontrivialOnUnitBall {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, u x ≠ 0

theorem isNontrivialOnUnitBall_def {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsNontrivialOnUnitBall u =
      ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, u x ≠ 0 := by rfl

@[simp]
theorem isNontrivialOnUnitBall_iff {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsNontrivialOnUnitBall u ↔
      ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, u x ≠ 0 := by rfl

theorem isNontrivialOnUnitBall_neg_iff {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsNontrivialOnUnitBall (-u) ↔ IsNontrivialOnUnitBall u := by
  simp [IsNontrivialOnUnitBall]

/-- Classical radial solution `(u, λ)` of `-Δu + λu = |u|^(p - 1) u` in `B₁` with prescribed `L²`
mass `∫_{B₁} |u|² dx = ρ`. -/
def IsNormalizedRadialSol (N : ℕ) (p ρ : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) (lam : ℝ) : Prop :=
  IsRadialDirichletSol N p u lam ∧ ballMass u = ρ

theorem isNormalizedRadialSol_def (N : ℕ) (p ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (lam : ℝ) :
    IsNormalizedRadialSol N p ρ u lam =
      (IsRadialDirichletSol N p u lam ∧ ballMass u = ρ) := by rfl

@[simp]
theorem isNormalizedRadialSol_iff {N : ℕ} {p ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {lam : ℝ} :
    IsNormalizedRadialSol N p ρ u lam ↔
      IsRadialDirichletSol N p u lam ∧ ballMass u = ρ := by rfl

/-- Any function with strictly positive `L²` mass on `B₁` is nontrivial on `B₁`. -/
theorem isNontrivialOnUnitBall_of_ballMass_pos {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hpos : 0 < ballMass u) : IsNontrivialOnUnitBall u := by
  by_contra h0
  rw [isNontrivialOnUnitBall_iff] at h0
  push Not at h0
  have heq : ballMass u = 0 := by
    rw [ballMass_def]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    simp [h0 x hx]
  linarith

/-- Any continuous function on `B̄₁` that is nontrivial on `B₁` has strictly positive `L²` mass. -/
theorem ballMass_pos_of_isNontrivialOnUnitBall {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hcont : ContinuousOn u (Metric.closedBall 0 1)) (hnt : IsNontrivialOnUnitBall u) :
    0 < ballMass u := by
  rcases hnt with ⟨x₀, hx₀, hux₀⟩
  have hint : IntegrableOn (fun x ↦ |u x| ^ 2) (Metric.ball 0 1) volume := by
    have hc : ContinuousOn (fun x ↦ |u x| ^ 2) (Metric.closedBall 0 1) :=
      (continuous_abs.comp_continuousOn hcont).pow 2
    exact (hc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      Metric.ball_subset_closedBall
  rw [ballMass_def]
  have hc_ball : ContinuousOn (fun x ↦ |u x| ^ 2) (Metric.ball 0 1) :=
    (continuous_abs.comp_continuousOn (hcont.mono Metric.ball_subset_closedBall)).pow 2
  have hpos_x₀ : 0 < |u x₀| ^ 2 := sq_pos_of_pos (abs_pos.mpr hux₀)
  rcases Metric.continuousOn_iff.mp hc_ball x₀ hx₀ (|u x₀| ^ 2 / 2) (half_pos hpos_x₀) with
    ⟨δ, hδ_pos, hδ⟩
  rcases Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hx₀) with ⟨r₁, hr₁_pos, hr₁⟩
  set r := min δ r₁
  have hr_pos : 0 < r := lt_min hδ_pos hr₁_pos
  have hsub : Metric.ball x₀ r ⊆ Metric.ball 0 1 :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hr₁
  have hlow : ∀ x ∈ Metric.ball x₀ r, |u x₀| ^ 2 / 2 ≤ |u x| ^ 2 := by
    intro x hx
    have hdx : dist x x₀ < δ := lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _)
    have hlt := hδ x (hsub hx) hdx
    rw [Real.dist_eq, abs_lt] at hlt
    linarith
  have hvol_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin N))).real (Metric.ball x₀ r) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr_pos).ne'
      measure_ball_lt_top.ne
  calc
    0 < (|u x₀| ^ 2 / 2) * (volume : Measure (EuclideanSpace ℝ (Fin N))).real (Metric.ball x₀ r) :=
      mul_pos (half_pos hpos_x₀) hvol_pos
    _ = ∫ _ in Metric.ball x₀ r, (|u x₀| ^ 2 / 2) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in Metric.ball x₀ r, |u x| ^ 2 :=
      setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
        (hint.mono_set hsub) measurableSet_ball hlow
    _ ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, |u x| ^ 2 :=
      setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall hsub)

/-- The set `ℛ_rad(p)` of all `L²` masses attained by nontrivial classical radial Dirichlet
solutions of `-Δu + λu = |u|^(p - 1) u` in `B₁ ⊂ ℝ^N`. -/
def radialAttainableMassSet (N : ℕ) (p : ℝ) : Set ℝ :=
  {ρ : ℝ | ∃ (u : EuclideanSpace ℝ (Fin N) → ℝ) (lam : ℝ),
    IsRadialDirichletSol N p u lam ∧ IsNontrivialOnUnitBall u ∧ ballMass u = ρ}

theorem radialAttainableMassSet_def (N : ℕ) (p : ℝ) :
    radialAttainableMassSet N p =
      {ρ : ℝ | ∃ (u : EuclideanSpace ℝ (Fin N) → ℝ) (lam : ℝ),
        IsRadialDirichletSol N p u lam ∧ IsNontrivialOnUnitBall u ∧ ballMass u = ρ} := by rfl

@[simp]
theorem mem_radialAttainableMassSet_iff {N : ℕ} {p ρ : ℝ} :
    ρ ∈ radialAttainableMassSet N p ↔
      ∃ (u : EuclideanSpace ℝ (Fin N) → ℝ) (lam : ℝ),
        IsRadialDirichletSol N p u lam ∧ IsNontrivialOnUnitBall u ∧ ballMass u = ρ := by rfl

/-- The set `ℛ_rad` of all `L²` masses attained by nontrivial classical radial Dirichlet solutions
at the Sobolev critical power `p_c = (N + 2) / (N - 2)`. -/
noncomputable def critRadialAttainableMassSet (N : ℕ) : Set ℝ :=
  radialAttainableMassSet N (sobolevCritPower N)

theorem critRadialAttainableMassSet_def (N : ℕ) :
    critRadialAttainableMassSet N = radialAttainableMassSet N (sobolevCritPower N) := by rfl

@[simp]
theorem mem_critRadialAttainableMassSet_iff {N : ℕ} {ρ : ℝ} :
    ρ ∈ critRadialAttainableMassSet N ↔
      ∃ (u : EuclideanSpace ℝ (Fin N) → ℝ) (lam : ℝ),
        IsRadialDirichletSol N (sobolevCritPower N) u lam ∧
          IsNontrivialOnUnitBall u ∧ ballMass u = ρ := by rfl

/-- Every attainable radial mass is strictly positive. -/
theorem pos_of_mem_radialAttainableMassSet {N : ℕ} {p ρ : ℝ}
    (hρ : ρ ∈ radialAttainableMassSet N p) : 0 < ρ := by
  rcases hρ with ⟨u, lam, hsol, hnt, rfl⟩
  exact ballMass_pos_of_isNontrivialOnUnitBall hsol.2.2.1.continuousOn hnt

end Papers.arxiv_2610_04935
