module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anıl Zenginoğlu, Sebastiano Bernuzzi,
   Andrea Nützi, "Semilinear wave equations in homothetic hyperboloidal coordinates and tail
   decay", arXiv:2608.08863 (v1), https://arxiv.org/abs/2608.08863. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2608_08863.Defs
public import Papers.arxiv_2608_08863.HomotheticHyperboloidal
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Uniform Exponential Tail Decay Rates in Homothetic Coordinates

Formalization of Section V ("Uniform exponential decay rates in homothetic coordinates"),
Sections VI.C, VI.D, and VI.F, and a joint non-vacuity witness on an exact focusing
cubic wave solution from `arXiv:2608.08863v1` under standard Lean axioms.

## Main declarations
- Spherical rates from the Szpak estimate (`sec:rates`): `szpak_fixed_radius_bound`,
  `szpak_fixed_radius_isBigO`, `szpak_chiBound`, `szpak_chiScriBound`,
  `szpak_chiScri_isBigO_one_add`, `szpak_chiScri_isBigO`, `sphericalHomotheticProfile_div_rho`,
  `contDiffOn_sphericalHomotheticProfile_div_rho`, `contDiffOn_sphericalHomotheticProfile`,
  `homothetic_chiBound`, `homothetic_psiBound`, `homothetic_limit_fixed_radius`.
- Higher multipoles, origin regularity, and homothetic self-similar tail mechanism:
  `rinneScriExponent_add`, `originRegularProfile_isBigO`, `homotheticConformalProfile_isBigO`,
  `homotheticConformalProfile_eq_div`, `contDiffOn_homotheticConformalProfile`,
  `deriv_comp_homotheticRetardedU`, `homothetic_tail_radiative_bound`,
  `homothetic_tail_conformal_bound`, `localLogDecayRate_tendsto_of_self_similar_tail`,
  `fixed_radius_from_homogeneous_tail`.
- Computational efficiency, non-compact data exponent comparison, and nongeneric monopole
  cancellation: `homothetic_step_count_advantage`, `noncompactScriExponent_lt_rinne`,
  `monopole_tuning_zero_exists`, `monopoleTuningVelocity_origin_bound`,
  `monopole_cancellation_rate_jump`.
- Joint non-vacuity witness: `exists_joint_self_similar_cubic_wave_witness`.
-/

public section
noncomputable section
namespace Papers.arxiv_2608_08863
open Asymptotics Filter InnerProductSpace Laplacian Metric Real Set TauCeti
open scoped ContDiff Topology

local notation "Sp4" => ℝ × Space3

/-! ### 1. Spherical Decay Rates from the Szpak Estimate -/

/-- Fixed-radius decay bound `|ϕ(t, r)| ≤ C 2^{p-2} t^{-(p-1)}` for `t ≥ 2 r > 0`
from the uniform Szpak estimate. -/
theorem szpak_fixed_radius_bound {C : ℝ} {p : ℕ} {ϕ : ℝ → ℝ → ℝ} (hC : 0 ≤ C) (hp : 3 ≤ p)
    (hsz : ∀ t r, 0 ≤ r → r ≤ t → |ϕ t r| ≤ C / ((1 + t + r) * (1 + t - r) ^ (p - 2)))
    {r : ℝ} (hr : 0 ≤ r) :
    ∀ t, 2 * r ≤ t → 0 < t → |ϕ t r| ≤ (C * 2 ^ (p - 2)) * t ^ (-((p : ℝ) - 1)) := by
  intro t h2r ht
  have hrt : r ≤ t := by linarith
  have h1tr : t ≤ 1 + t + r := by linarith
  have htr2 : t / 2 ≤ 1 + t - r := by linarith
  have hpow : (t / 2) ^ (p - 2) ≤ (1 + t - r) ^ (p - 2) :=
    pow_le_pow_left₀ (by positivity) htr2 (p - 2)
  have hden_pos : 0 < (t / 2) ^ (p - 2) := pow_pos (by positivity) (p - 2)
  have hprod : t * (t / 2) ^ (p - 2) ≤ (1 + t + r) * (1 + t - r) ^ (p - 2) :=
    mul_le_mul h1tr hpow hden_pos.le (by positivity)
  have hden_eq : t * (t / 2) ^ (p - 2) = t ^ (p - 1) / (2 : ℝ) ^ (p - 2) := by
    rw [div_pow, mul_div_assoc', ← pow_succ', show p - 2 + 1 = p - 1 by omega]
  have hstep := (hsz t r hr hrt).trans (div_le_div_of_nonneg_left hC (by positivity) hprod)
  rw [hden_eq, div_div_eq_mul_div] at hstep
  have hrpow : (t ^ (p - 1))⁻¹ = t ^ (-((p : ℝ) - 1)) := by
    rw [← Real.rpow_natCast t (p - 1), ← Real.rpow_neg ht.le, Nat.cast_sub (by omega),
      Nat.cast_one]
  calc
    |ϕ t r| ≤ C * 2 ^ (p - 2) / t ^ (p - 1) := hstep
    _ = C * 2 ^ (p - 2) * (t ^ (p - 1))⁻¹ := by ring
    _ = (C * 2 ^ (p - 2)) * t ^ (-((p : ℝ) - 1)) := by rw [hrpow]

/-- Fixed-radius asymptotic bound `ϕ(·, r) = O(t^{-(p-1)})` as `t → ∞`. -/
theorem szpak_fixed_radius_isBigO {C : ℝ} {p : ℕ} {ϕ : ℝ → ℝ → ℝ} (hC : 0 ≤ C) (hp : 3 ≤ p)
    (hsz : ∀ t r, 0 ≤ r → r ≤ t → |ϕ t r| ≤ C / ((1 + t + r) * (1 + t - r) ^ (p - 2)))
    {r : ℝ} (hr : 0 ≤ r) :
    (fun t ↦ ϕ t r) =O[atTop] fun t ↦ t ^ (-((p : ℝ) - 1)) := by
  refine IsBigO.of_bound (C * 2 ^ (p - 2)) ?_
  filter_upwards [eventually_ge_atTop (max (2 * r) 1)] with t ht
  have h2r : 2 * r ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans ht)
  simpa [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht0 _)] using
    szpak_fixed_radius_bound hC hp hsz hr t h2r ht0

/-- Radiative mode estimate `|χ(t, r)| ≤ C r / ((1 + t + r)(1 + t - r)^{p-2})`
(`eq:chiBound`). -/
theorem szpak_chiBound {C : ℝ} {p : ℕ} {ϕ : ℝ → ℝ → ℝ} (hp : 3 ≤ p)
    (hsz : ∀ t r, 0 ≤ r → r ≤ t → |ϕ t r| ≤ C / ((1 + t + r) * (1 + t - r) ^ (p - 2)))
    {t r : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    |radiativeMode ϕ t r| ≤ C * r / ((1 + t + r) * (1 + t - r) ^ (p - 2)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  rw [radiativeMode_apply, abs_mul, abs_of_nonneg hr]
  have h := mul_le_mul_of_nonneg_left (hsz t r hr hrt) hr
  simpa [mul_div_assoc', mul_comm r C] using h

/-- Null-infinity radiation field estimate `|χ_{ℐ⁺}(u)| ≤ (C / 2) (1 + u)^{-(p-2)}` for `u ≥ 0`.
-/
theorem szpak_chiScriBound {C : ℝ} {p : ℕ} {ϕ : ℝ → ℝ → ℝ} (hC : 0 ≤ C) (hp : 3 ≤ p)
    (hsz : ∀ t r, 0 ≤ r → r ≤ t → |ϕ t r| ≤ C / ((1 + t + r) * (1 + t - r) ^ (p - 2)))
    {u χscri : ℝ} (hu : 0 ≤ u)
    (hlim : Tendsto (fun r ↦ radiativeMode ϕ (u + r) r) atTop (𝓝 χscri)) :
    |χscri| ≤ (C / 2) * (1 + u) ^ (-((p : ℝ) - 2)) := by
  have hbound : ∀ᶠ r in atTop,
      |radiativeMode ϕ (u + r) r| ≤ (C / 2) * (1 + u) ^ (-((p : ℝ) - 2)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hrt : r ≤ u + r := by linarith
    have h1u : 0 < 1 + u := by linarith
    have hchi := szpak_chiBound hp hsz hr_pos.le hrt
    have heq1 : 1 + (u + r) - r = 1 + u := by ring
    have hden1 : 2 * r ≤ 1 + (u + r) + r := by linarith
    have hdiv : C * r / ((1 + (u + r) + r) * (1 + u) ^ (p - 2)) ≤
        C * r / (2 * r * (1 + u) ^ (p - 2)) :=
      div_le_div_of_nonneg_left (mul_nonneg hC hr_pos.le) (by positivity)
        (mul_le_mul_of_nonneg_right hden1 (pow_nonneg h1u.le _))
    have hrpow : ((1 + u) ^ (p - 2))⁻¹ = (1 + u) ^ (-((p : ℝ) - 2)) := by
      rw [← Real.rpow_natCast (1 + u) (p - 2), ← Real.rpow_neg h1u.le,
        Nat.cast_sub (by omega), Nat.cast_ofNat]
    have hsim : C * r / (2 * r * (1 + u) ^ (p - 2)) = (C / 2) * (1 + u) ^ (-((p : ℝ) - 2)) := by
      rw [← hrpow]; field_simp [hr_pos.ne']
    rw [heq1] at hchi
    exact hchi.trans (hdiv.trans_eq hsim)
  exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hlim) hbound

/-- Asymptotic null-infinity radiation decay `χ_{ℐ⁺}(u) = O((1 + u)^{-(p-2)})`. -/
theorem szpak_chiScri_isBigO_one_add {C : ℝ} {p : ℕ} {ϕ : ℝ → ℝ → ℝ} {χscri : ℝ → ℝ}
    (hC : 0 ≤ C) (hp : 3 ≤ p)
    (hsz : ∀ t r, 0 ≤ r → r ≤ t → |ϕ t r| ≤ C / ((1 + t + r) * (1 + t - r) ^ (p - 2)))
    (hlim : ∀ᶠ u in atTop, Tendsto (fun r ↦ radiativeMode ϕ (u + r) r) atTop (𝓝 (χscri u))) :
    χscri =O[atTop] fun u ↦ (1 + u) ^ (-((p : ℝ) - 2)) := by
  refine IsBigO.of_bound (C / 2) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ), hlim] with u hu hlu
  have h1u : 0 < 1 + u := by linarith
  simpa [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos h1u _)] using
    szpak_chiScriBound hC hp hsz hu hlu

/-- Asymptotic null-infinity radiation decay `χ_{ℐ⁺}(u) = O(u^{-(p-2)})`. -/
theorem szpak_chiScri_isBigO {C : ℝ} {p : ℕ} {ϕ : ℝ → ℝ → ℝ} {χscri : ℝ → ℝ}
    (hC : 0 ≤ C) (hp : 3 ≤ p)
    (hsz : ∀ t r, 0 ≤ r → r ≤ t → |ϕ t r| ≤ C / ((1 + t + r) * (1 + t - r) ^ (p - 2)))
    (hlim : ∀ᶠ u in atTop, Tendsto (fun r ↦ radiativeMode ϕ (u + r) r) atTop (𝓝 (χscri u))) :
    χscri =O[atTop] fun u ↦ u ^ (-((p : ℝ) - 2)) := by
  refine (szpak_chiScri_isBigO_one_add hC hp hsz hlim).trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have h1u : u ≤ 1 + u := by linarith
  have hq : 0 ≤ (p : ℝ) - 2 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hle : (1 + u) ^ (-((p : ℝ) - 2)) ≤ u ^ (-((p : ℝ) - 2)) :=
    Real.rpow_le_rpow_of_nonpos hu0 h1u (by linarith)
  simpa [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < 1 + u) _),
    abs_of_pos (Real.rpow_pos_of_pos hu0 _)] using hle

/-- Regularity quotient `G_0(ρ) / ρ = (2 R)^{-(p-2)} (1 + ρ)^{p-3}` for `ρ ≠ 0`. -/
theorem sphericalHomotheticProfile_div_rho (R : ℝ) (p : ℕ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    sphericalHomotheticProfile R p ρ / ρ =
      (2 * R) ^ (-((p : ℝ) - 2)) * (1 + ρ) ^ ((p : ℝ) - 3) := by
  rw [sphericalHomotheticProfile_apply]; field_simp [hρ]

/-- Smoothness of `G_0(ρ) / ρ = (2 R)^{-(p-2)} (1 + ρ)^{p-3}` across `[0, 1]`. -/
theorem contDiffOn_sphericalHomotheticProfile_div_rho (R : ℝ) (p : ℕ) :
    ContDiffOn ℝ ⊤ (fun ρ ↦ (2 * R) ^ (-((p : ℝ) - 2)) * (1 + ρ) ^ ((p : ℝ) - 3)) (Icc 0 1) := by
  refine contDiffOn_const.mul ?_
  intro ρ hρ
  have hne : 1 + ρ ≠ 0 := by linarith [hρ.1]
  exact ((Real.contDiffAt_rpow_const_of_ne (p := (p : ℝ) - 3) (n := ⊤) hne).comp ρ
    (contDiffAt_const.add contDiffAt_id)).contDiffWithinAt

/-- Smoothness of the spherical homothetic profile `G_0(ρ)` on `[0, 1]`. -/
theorem contDiffOn_sphericalHomotheticProfile (R : ℝ) (p : ℕ) :
    ContDiffOn ℝ ⊤ (sphericalHomotheticProfile R p) (Icc 0 1) := by
  rw [sphericalHomotheticProfile_def]
  refine ((contDiffOn_const.mul contDiffOn_id).mul ?_)
  intro ρ hρ
  have hne : 1 + ρ ≠ 0 := by linarith [hρ.1]
  exact ((Real.contDiffAt_rpow_const_of_ne (p := (p : ℝ) - 3) (n := ⊤) hne).comp ρ
    (contDiffAt_const.add contDiffAt_id)).contDiffWithinAt

private lemma homotheticRetardedU_rpow_neg {R τ ρ q : ℝ} (hR : 0 < R) (h1p : 0 < 1 + ρ) :
    (homotheticRetardedU R τ ρ) ^ (-q) =
      exp (-q * τ) * (2 * R) ^ (-q) * (1 + ρ) ^ q := by
  rw [homotheticRetardedU_apply, Real.div_rpow (by positivity) h1p.le,
    Real.mul_rpow (by positivity) (exp_pos _).le, ← Real.exp_mul,
    div_eq_mul_inv, ← Real.rpow_neg h1p.le, neg_neg]
  ring_nf

/-- Homothetic radiative bound `|χ(τ, ρ)| ≤ C e^{-(p-2) τ} G_0(ρ)` on `0 ≤ ρ < 1`
(`eq:chiTauBound`). -/
theorem homothetic_chiBound {C R τ ρ : ℝ} {p : ℕ} {ϕ : ℝ → ℝ → ℝ}
    (hC : 0 ≤ C) (hp : 3 ≤ p) (hR : 0 < R) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hsz : ∀ t r, 0 ≤ r → r ≤ t → |ϕ t r| ≤ C / ((1 + t + r) * (1 + t - r) ^ (p - 2))) :
    let t := 2 * R * exp τ / (1 - ρ ^ 2)
    |radiativeMode ϕ t (t * ρ)| ≤
      C * exp (-(((p : ℝ) - 2) * τ)) * sphericalHomotheticProfile R p ρ := by
  intro t
  have h1m : 0 < 1 - ρ ^ 2 := by nlinarith
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hr0 : 0 ≤ t * ρ := mul_nonneg ht_pos.le hρ0
  have hrt : t * ρ ≤ t := mul_le_of_le_one_right ht_pos.le hρ1.le
  have h1p : 0 < 1 + ρ := by linarith
  have hu_pos : 0 < homotheticRetardedU R τ ρ := by
    rw [homotheticRetardedU_apply]; positivity
  have htr_eq : t - t * ρ = homotheticRetardedU R τ ρ := homotheticRetardedU_eq R τ ρ hρ1.ne
  have hden1 : t * (1 + ρ) ≤ 1 + t + t * ρ := by linarith
  have hden2 : homotheticRetardedU R τ ρ ≤ 1 + t - t * ρ := by linarith
  have hpow2 : homotheticRetardedU R τ ρ ^ (p - 2) ≤ (1 + t - t * ρ) ^ (p - 2) :=
    pow_le_pow_left₀ hu_pos.le hden2 (p - 2)
  have hprod : t * (1 + ρ) * homotheticRetardedU R τ ρ ^ (p - 2) ≤
      (1 + t + t * ρ) * (1 + t - t * ρ) ^ (p - 2) :=
    mul_le_mul hden1 hpow2 (pow_nonneg hu_pos.le _) (by positivity)
  have hchi := (szpak_chiBound hp hsz hr0 hrt).trans
    (div_le_div_of_nonneg_left (mul_nonneg hC hr0) (by positivity) hprod)
  have hru : (homotheticRetardedU R τ ρ ^ (p - 2))⁻¹ =
      exp (-(((p : ℝ) - 2) * τ)) * (2 * R) ^ (-((p : ℝ) - 2)) * (1 + ρ) ^ ((p : ℝ) - 2) := by
    rw [← Real.rpow_natCast _ (p - 2), ← Real.rpow_neg hu_pos.le,
      Nat.cast_sub (by omega), Nat.cast_ofNat]
    simpa only [neg_mul] using
      homotheticRetardedU_rpow_neg (R := R) (τ := τ) (ρ := ρ) (q := (p : ℝ) - 2) hR h1p
  have hrpow1p : (1 + ρ) ^ ((p : ℝ) - 2) * (1 + ρ)⁻¹ = (1 + ρ) ^ ((p : ℝ) - 3) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add h1p]; ring_nf
  have hsim : C * (t * ρ) / (t * (1 + ρ) * homotheticRetardedU R τ ρ ^ (p - 2)) =
      C * exp (-(((p : ℝ) - 2) * τ)) * sphericalHomotheticProfile R p ρ := by
    rw [div_eq_mul_inv, mul_inv, mul_inv, hru, sphericalHomotheticProfile_apply]
    calc
      C * (t * ρ) * (((t⁻¹ * (1 + ρ)⁻¹) *
          (exp (-(((p : ℝ) - 2) * τ)) * (2 * R) ^ (-((p : ℝ) - 2)) * (1 + ρ) ^ ((p : ℝ) - 2))))
        = C * exp (-(((p : ℝ) - 2) * τ)) * (2 * R) ^ (-((p : ℝ) - 2)) * ρ *
            (t * t⁻¹) * ((1 + ρ) ^ ((p : ℝ) - 2) * (1 + ρ)⁻¹) := by ring
      _ = C * exp (-(((p : ℝ) - 2) * τ)) *
            ((2 * R) ^ (-((p : ℝ) - 2)) * ρ * (1 + ρ) ^ ((p : ℝ) - 3)) := by
          rw [mul_inv_cancel₀ ht_pos.ne', mul_one, hrpow1p]; ring
  exact hchi.trans_eq hsim

/-- Homothetic conformal-unknown bound `|ψ(τ, ρ)| ≤ C e^{-(p-2) τ} (G_0(ρ) / ρ)` for
`0 < ρ < 1`. -/
theorem homothetic_psiBound {C R τ ρ : ℝ} {p : ℕ} {ϕ : ℝ → ℝ → ℝ}
    (hC : 0 ≤ C) (hp : 3 ≤ p) (hR : 0 < R) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hsz : ∀ t r, 0 ≤ r → r ≤ t → |ϕ t r| ≤ C / ((1 + t + r) * (1 + t - r) ^ (p - 2))) :
    let t := 2 * R * exp τ / (1 - ρ ^ 2)
    |homotheticConformalMode ϕ t (t * ρ)| ≤
      C * exp (-(((p : ℝ) - 2) * τ)) * (sphericalHomotheticProfile R p ρ / ρ) := by
  intro t
  have heq : homotheticConformalMode ϕ t (t * ρ) = radiativeMode ϕ t (t * ρ) / ρ := by
    rw [homotheticConformalMode_apply, radiativeMode_apply]; field_simp [hρ0.ne']
  rw [heq, abs_div, abs_of_pos hρ0, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (homothetic_chiBound hC hp hR hρ0.le hρ1 hsz) hρ0.le

/-- Fixed-radius homothetic limit (`eq:homothetic_limit`): along fixed `r > 0`, as `t → ∞`,
`ρ = r / t → 0`, `(t - r) / t → 1`, `τ → ∞`, and `e^{-(p-2)τ} G_0(r / t) ~ r t^{-(p-1)}`. -/
theorem homothetic_limit_fixed_radius {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (σ : UnitSphere2)
    (p : ℕ) :
    Tendsto (fun t ↦ r / t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ (t - r) / t) atTop (𝓝 1) ∧
      Tendsto (fun t ↦ homotheticTau R (t, r • (σ : Space3))) atTop atTop ∧
      ((fun t ↦ exp (-(((p : ℝ) - 2) * homotheticTau R (t, r • (σ : Space3)))) *
          sphericalHomotheticProfile R p (r / t)) ~[atTop] fun t ↦ r * t ^ (-((p : ℝ) - 1))) := by
  have hrho : Tendsto (fun t ↦ r / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hu : Tendsto (fun t ↦ (t - r) / t) atTop (𝓝 1) := by
    have heq : (fun t ↦ (t - r) / t) =ᶠ[atTop] fun t ↦ 1 - r / t := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht).ne'
      field_simp [ht0]
    simpa using (tendsto_const_nhds.sub hrho).congr' heq.symm
  have hnorm : ‖r • (σ : Space3)‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere σ, mul_one, Real.norm_of_nonneg hr.le]
  have htau : Tendsto (fun t ↦ homotheticTau R (t, r • (σ : Space3))) atTop atTop := by
    have hfac : Tendsto (fun t ↦ (1 - (r / t) ^ 2) * (t / (2 * R))) atTop atTop := by
      have h1 : Tendsto (fun t ↦ 1 - (r / t) ^ 2) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (hrho.pow 2)
      have h2 : Tendsto (fun t ↦ t / (2 * R)) atTop atTop :=
        tendsto_id.atTop_div_const (by positivity)
      exact h1.pos_mul_atTop zero_lt_one h2
    have heq : (fun t ↦ (1 - (r / t) ^ 2) * (t / (2 * R))) =ᶠ[atTop]
        fun t ↦ (t ^ 2 - ‖r • (σ : Space3)‖ ^ 2) / (2 * R * t) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht).ne'
      rw [hnorm]; field_simp [ht0, hR.ne']
    have harg : Tendsto (fun t ↦ (t ^ 2 - ‖r • (σ : Space3)‖ ^ 2) / (2 * R * t)) atTop atTop :=
      hfac.congr' heq
    simpa only [homotheticTau_apply, Function.comp_def] using Real.tendsto_log_atTop.comp harg
  refine ⟨hrho, hu, htau, ?_⟩
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    exact (mul_pos hr (Real.rpow_pos_of_pos ht0 _)).ne'
  have hlim_fac : Tendsto (fun t ↦ (1 - r / t) ^ (-((p : ℝ) - 2)) * (1 + r / t) ^ (-1 : ℝ))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun t ↦ 1 - r / t) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hrho
    have h2 : Tendsto (fun t ↦ 1 + r / t) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hrho
    have h1p : Tendsto (fun t ↦ (1 - r / t) ^ (-((p : ℝ) - 2))) atTop
        (𝓝 ((1 : ℝ) ^ (-((p : ℝ) - 2)))) :=
      h1.rpow_const (Or.inl one_ne_zero)
    have h2p : Tendsto (fun t ↦ (1 + r / t) ^ (-1 : ℝ)) atTop (𝓝 ((1 : ℝ) ^ (-1 : ℝ))) :=
      h2.rpow_const (Or.inl one_ne_zero)
    simpa using h1p.mul h2p
  refine hlim_fac.congr' ?_
  filter_upwards [eventually_ge_atTop (max (2 * r) 1)] with t ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans ht)
  have h2r : 2 * r ≤ t := (le_max_left _ _).trans ht
  have h1mr : 0 < 1 - r / t := by
    have : r / t ≤ 1 / 2 := (div_le_iff₀ ht_pos).mpr (by linarith)
    linarith
  have h1pr : 0 < 1 + r / t := by positivity
  have hnum_pos : 0 < (t ^ 2 - ‖r • (σ : Space3)‖ ^ 2) / (2 * R * t) := by
    rw [hnorm]
    have hsq : r ^ 2 < t ^ 2 := by nlinarith
    exact div_pos (by linarith) (by positivity)
  have harg_eq : (t ^ 2 - ‖r • (σ : Space3)‖ ^ 2) / (2 * R * t) =
      t * (1 - r / t) * (1 + r / t) / (2 * R) := by
    rw [hnorm]; field_simp [ht_pos.ne', hR.ne']; ring
  have hexp_eq : exp (-(((p : ℝ) - 2) * homotheticTau R (t, r • (σ : Space3)))) =
      t ^ (-((p : ℝ) - 2)) * (1 - r / t) ^ (-((p : ℝ) - 2)) *
        (1 + r / t) ^ (-((p : ℝ) - 2)) / (2 * R) ^ (-((p : ℝ) - 2)) := by
    rw [homotheticTau_apply,
      show -(((p : ℝ) - 2) * log ((t ^ 2 - ‖r • (σ : Space3)‖ ^ 2) / (2 * R * t))) =
        log ((t ^ 2 - ‖r • (σ : Space3)‖ ^ 2) / (2 * R * t)) * (-((p : ℝ) - 2)) by ring,
      ← Real.rpow_def_of_pos hnum_pos, harg_eq, Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) h1pr.le, Real.mul_rpow ht_pos.le h1mr.le]
  have htpow : t ^ (-((p : ℝ) - 2)) * t⁻¹ = t ^ (-((p : ℝ) - 1)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht_pos]; ring_nf
  have h1ppow : (1 + r / t) ^ (-((p : ℝ) - 2)) * (1 + r / t) ^ ((p : ℝ) - 3) =
      (1 + r / t) ^ (-1 : ℝ) := by
    rw [← Real.rpow_add h1pr]; ring_nf
  have h2Rne : (2 * R) ^ (-((p : ℝ) - 2)) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have htne : t ^ (-((p : ℝ) - 1)) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
  change (1 - r / t) ^ (-((p : ℝ) - 2)) * (1 + r / t) ^ (-1 : ℝ) =
    (exp (-(((p : ℝ) - 2) * homotheticTau R (t, r • (σ : Space3)))) *
      sphericalHomotheticProfile R p (r / t)) / (r * t ^ (-((p : ℝ) - 1)))
  rw [hexp_eq, sphericalHomotheticProfile_apply,
    show (2 * R) ^ (-((p : ℝ) - 2)) * (r / t) =
      (2 * R) ^ (-((p : ℝ) - 2)) * (r * t⁻¹) by rw [div_eq_mul_inv]]
  have hrearr :
      ((t ^ (-((p : ℝ) - 2)) * (1 - r / t) ^ (-((p : ℝ) - 2)) *
          (1 + r / t) ^ (-((p : ℝ) - 2)) / (2 * R) ^ (-((p : ℝ) - 2))) *
        ((2 * R) ^ (-((p : ℝ) - 2)) * (r * t⁻¹) * (1 + r / t) ^ ((p : ℝ) - 3))) /
        (r * t ^ (-((p : ℝ) - 1))) =
      ((1 - r / t) ^ (-((p : ℝ) - 2)) *
        ((1 + r / t) ^ (-((p : ℝ) - 2)) * (1 + r / t) ^ ((p : ℝ) - 3))) *
        ((2 * R) ^ (-((p : ℝ) - 2)) / (2 * R) ^ (-((p : ℝ) - 2))) *
        ((r * (t ^ (-((p : ℝ) - 2)) * t⁻¹)) / (r * t ^ (-((p : ℝ) - 1))) ) := by ring
  rw [hrearr, h1ppow, htpow, div_self h2Rne, div_self (mul_ne_zero hr.ne' htne), mul_one, mul_one]

/-! ### 2. Higher Multipoles, Origin Regularity, and Homothetic Tail Mechanism -/

/-- Exact arithmetic identity between Rinne's null-infinity and finite-radius decay exponents:
`q̃_ℓ + (ℓ + 1) = q_ℓ`. -/
theorem rinneScriExponent_add (p ℓ : ℕ) :
    rinneScriExponent p ℓ + (ℓ + 1) = rinneFiniteRadiusExponent p ℓ := by
  rw [rinneScriExponent_apply, rinneFiniteRadiusExponent_apply]; omega

private lemma bound_norm_nhdsWithin {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hf : ContinuousWithinAt f s x) : ∃ C ≥ 0, ∀ᶠ y in 𝓝[s] x, |f y| ≤ C := by
  refine ⟨|f x| + 1, by positivity, ?_⟩
  have hlim : ∀ᶠ y in 𝓝[s] x, dist (f y) (f x) < 1 :=
    Metric.tendsto_nhds.mp hf.tendsto 1 zero_lt_one
  refine hlim.mono fun y hy ↦ ?_
  rw [Real.dist_eq] at hy
  linarith [abs_sub_abs_le_abs_sub (f y) (f x)]

/-- Origin regularity of the radiative mode profile: `F_ℓ(ρ) = O(ρ^{ℓ+1})` as `ρ → 0⁺`. -/
theorem originRegularProfile_isBigO (ℓ : ℕ) {K : ℝ → ℝ} (hK : ContinuousWithinAt K (Ici 0) 0) :
    originRegularProfile ℓ K =O[𝓝[≥] 0] fun ρ ↦ ρ ^ (ℓ + 1) := by
  obtain ⟨C, _, hC⟩ := bound_norm_nhdsWithin hK
  refine IsBigO.of_bound C ?_
  filter_upwards [hC] with ρ hρ
  rw [originRegularProfile_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hρ (abs_nonneg _)

/-- Origin regularity of the homothetic conformal profile: `Q_ℓ(ρ) = O(ρ^ℓ)` as `ρ → 0⁺`. -/
theorem homotheticConformalProfile_isBigO (R q : ℝ) (ℓ : ℕ) {K : ℝ → ℝ}
    (hK : ContinuousWithinAt K (Ici 0) 0) :
    homotheticConformalProfile R q ℓ K =O[𝓝[≥] 0] fun ρ ↦ ρ ^ ℓ := by
  have hcont : ContinuousWithinAt (fun ρ ↦ (2 * R) ^ (-q) * (1 + ρ) ^ q * K ρ) (Ici 0) 0 := by
    have h1 : ContinuousAt (fun ρ : ℝ ↦ (2 * R) ^ (-q) * (1 + ρ) ^ q) 0 :=
      continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow_const
        (Or.inl (by norm_num)))
    exact h1.continuousWithinAt.mul hK
  obtain ⟨C, _, hC⟩ := bound_norm_nhdsWithin hcont
  refine IsBigO.of_bound C ?_
  filter_upwards [hC] with ρ hρ
  rw [homotheticConformalProfile_apply, Real.norm_eq_abs, Real.norm_eq_abs]
  have heq : (2 * R) ^ (-q) * (1 + ρ) ^ q * ρ ^ ℓ * K ρ =
      ((2 * R) ^ (-q) * (1 + ρ) ^ q * K ρ) * ρ ^ ℓ := by ring
  rw [heq, abs_mul]
  exact mul_le_mul_of_nonneg_right hρ (abs_nonneg _)

/-- Relation `P_ℓ(ρ) / ρ = Q_ℓ(ρ)` between the homothetic radiative and conformal tail profiles
for `ρ ≠ 0`. -/
theorem homotheticConformalProfile_eq_div (R q : ℝ) (ℓ : ℕ) (K : ℝ → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    homotheticRadiativeProfile R q (originRegularProfile ℓ K) ρ / ρ =
      homotheticConformalProfile R q ℓ K ρ := by
  rw [homotheticRadiativeProfile_apply, originRegularProfile_apply,
    homotheticConformalProfile_apply, pow_succ]
  field_simp [hρ]

/-- Smoothness of `Q_ℓ(ρ) = (2 R)^{-q} (1 + ρ)^q ρ^ℓ K_ℓ(ρ)` on `[0, 1]` when `K_ℓ` is smooth. -/
theorem contDiffOn_homotheticConformalProfile (R q : ℝ) (ℓ : ℕ) {K : ℝ → ℝ}
    (hK : ContDiffOn ℝ ⊤ K (Icc 0 1)) :
    ContDiffOn ℝ ⊤ (homotheticConformalProfile R q ℓ K) (Icc 0 1) := by
  rw [homotheticConformalProfile_def]
  have h1p : ContDiffOn ℝ ⊤ (fun ρ : ℝ ↦ (2 * R) ^ (-q) * (1 + ρ) ^ q) (Icc 0 1) := by
    refine contDiffOn_const.mul ?_
    intro ρ hρ
    have hne : 1 + ρ ≠ 0 := by linarith [hρ.1]
    exact ((Real.contDiffAt_rpow_const_of_ne (p := q) (n := ⊤) hne).comp ρ
      (contDiffAt_const.add contDiffAt_id)).contDiffWithinAt
  exact ((h1p.mul (contDiffOn_id.pow ℓ)).mul hK)

/-- Homothetic time differentiation identity `(∂_τ)_ρ = u (∂_u)_ρ` along
`u = homotheticRetardedU R τ ρ`. -/
theorem deriv_comp_homotheticRetardedU (R τ ρ : ℝ) {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (homotheticRetardedU R τ ρ)) :
    HasDerivAt (fun s ↦ f (homotheticRetardedU R s ρ))
      (homotheticRetardedU R τ ρ * deriv f (homotheticRetardedU R τ ρ)) τ := by
  have hu : HasDerivAt (fun s ↦ homotheticRetardedU R s ρ) (homotheticRetardedU R τ ρ) τ := by
    have heq : (fun s ↦ homotheticRetardedU R s ρ) = fun s ↦ exp s * (2 * R / (1 + ρ)) :=
      funext fun s ↦ by rw [homotheticRetardedU_apply]; ring
    rw [heq, homotheticRetardedU_apply, show 2 * R * exp τ / (1 + ρ) =
      exp τ * (2 * R / (1 + ρ)) by ring]
    exact (Real.hasDerivAt_exp τ).mul_const _
  exact (hf.hasDerivAt.comp τ hu).congr_deriv (mul_comm _ _)

private lemma homotheticRetardedU_ge_mul_exp_of_mem {R τ ρ : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ Icc (0 : ℝ) 1) : R * exp τ ≤ homotheticRetardedU R τ ρ := by
  rw [homotheticRetardedU_apply, le_div_iff₀ (by linarith [hρ.1])]
  calc
    R * exp τ * (1 + ρ) ≤ R * exp τ * 2 :=
      mul_le_mul_of_nonneg_left (by linarith [hρ.2]) (by positivity)
    _ = 2 * R * exp τ := by ring

/-- Homothetic radiative tail bound (`eq:chi-homogeneous-tail`): for `u₀ ≤ R e^τ` and
`ρ ∈ [0, 1]`, `|χ_ℓ(τ, ρ) - e^{-q τ} P_ℓ(ρ)| ≤ M₁ R^{-(q+δ)} e^{-(q+δ)τ} ρ^{ℓ+1}`. -/
theorem homothetic_tail_radiative_bound {R q δ M₁ u₀ : ℝ} {ℓ : ℕ}
    {χ_ℓ R_ℓ : ℝ → ℝ → ℝ} {F_ℓ : ℝ → ℝ} (hR : 0 < R) (hq : 0 < q) (hδ : 0 < δ)
    (hM₁ : 0 ≤ M₁)
    (htail : ∀ u ≥ u₀, ∀ ρ ∈ Icc (0 : ℝ) 1,
      χ_ℓ u ρ = u ^ (-q) * F_ℓ ρ + R_ℓ u ρ ∧ |R_ℓ u ρ| ≤ M₁ * u ^ (-(q + δ)) * ρ ^ (ℓ + 1))
    {τ ρ : ℝ} (hτ : u₀ ≤ R * exp τ) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    |χ_ℓ (homotheticRetardedU R τ ρ) ρ -
        exp (-q * τ) * homotheticRadiativeProfile R q F_ℓ ρ| ≤
      (M₁ * R ^ (-(q + δ))) * exp (-(q + δ) * τ) * ρ ^ (ℓ + 1) := by
  have hu_ge : R * exp τ ≤ homotheticRetardedU R τ ρ := homotheticRetardedU_ge_mul_exp_of_mem hR hρ
  have hu_u₀ : u₀ ≤ homotheticRetardedU R τ ρ := hτ.trans hu_ge
  have h1p : 0 < 1 + ρ := by linarith [hρ.1]
  obtain ⟨hrep, hrem⟩ := htail _ hu_u₀ ρ hρ
  have hpow : (homotheticRetardedU R τ ρ) ^ (-q) * F_ℓ ρ =
      exp (-q * τ) * homotheticRadiativeProfile R q F_ℓ ρ := by
    rw [homotheticRetardedU_rpow_neg hR h1p, homotheticRadiativeProfile_apply]; ring
  rw [hrep, hpow, add_sub_cancel_left]
  have hqd : 0 < q + δ := add_pos hq hδ
  have hu_rpow : (homotheticRetardedU R τ ρ) ^ (-(q + δ)) ≤
      (R * exp τ) ^ (-(q + δ)) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hR (exp_pos τ)) hu_ge (by linarith)
  have hr_exp : (R * exp τ) ^ (-(q + δ)) = R ^ (-(q + δ)) * exp (-(q + δ) * τ) := by
    rw [Real.mul_rpow hR.le (exp_pos τ).le, ← Real.exp_mul, mul_comm τ, neg_mul]
  have hρ_pow : 0 ≤ ρ ^ (ℓ + 1) := pow_nonneg hρ.1 _
  calc
    |R_ℓ (homotheticRetardedU R τ ρ) ρ| ≤
        M₁ * (homotheticRetardedU R τ ρ) ^ (-(q + δ)) * ρ ^ (ℓ + 1) := hrem
    _ ≤ M₁ * (R * exp τ) ^ (-(q + δ)) * ρ ^ (ℓ + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_rpow hM₁) hρ_pow
    _ = (M₁ * R ^ (-(q + δ))) * exp (-(q + δ) * τ) * ρ ^ (ℓ + 1) := by rw [hr_exp]; ring

/-- Homothetic conformal tail bound (`eq:psi-homogeneous-tail`): for `u₀ ≤ R e^τ` and
`ρ ∈ (0, 1]`, `|ψ_ℓ(τ, ρ) - e^{-q τ} Q_ℓ(ρ)| ≤ M₁ R^{-(q+δ)} e^{-(q+δ)τ} ρ^ℓ`. -/
theorem homothetic_tail_conformal_bound {R q δ M₁ u₀ : ℝ} {ℓ : ℕ}
    {χ_ℓ R_ℓ : ℝ → ℝ → ℝ} {K_ℓ : ℝ → ℝ} (hR : 0 < R) (hq : 0 < q) (hδ : 0 < δ)
    (hM₁ : 0 ≤ M₁)
    (htail : ∀ u ≥ u₀, ∀ ρ ∈ Icc (0 : ℝ) 1,
      χ_ℓ u ρ = u ^ (-q) * originRegularProfile ℓ K_ℓ ρ + R_ℓ u ρ ∧
        |R_ℓ u ρ| ≤ M₁ * u ^ (-(q + δ)) * ρ ^ (ℓ + 1))
    {τ ρ : ℝ} (hτ : u₀ ≤ R * exp τ) (hρ : ρ ∈ Ioc (0 : ℝ) 1) :
    |χ_ℓ (homotheticRetardedU R τ ρ) ρ / ρ -
        exp (-q * τ) * homotheticConformalProfile R q ℓ K_ℓ ρ| ≤
      (M₁ * R ^ (-(q + δ))) * exp (-(q + δ) * τ) * ρ ^ ℓ := by
  have hrad := homothetic_tail_radiative_bound hR hq hδ hM₁ htail hτ ⟨hρ.1.le, hρ.2⟩
  rw [← homotheticConformalProfile_eq_div R q ℓ K_ℓ hρ.1.ne', mul_div_assoc', ← sub_div,
    abs_div, abs_of_pos hρ.1]
  have hdiv := div_le_div_of_nonneg_right hrad hρ.1.le
  rw [pow_succ, ← mul_assoc _ (ρ ^ ℓ) ρ, mul_div_assoc, div_self hρ.1.ne', mul_one] at hdiv
  exact hdiv

private lemma localLogDecayRate_sub_isBigO_of_exp {a R₁ : ℝ → ℝ} {A k δ : ℝ}
    (ha : ∀ᶠ τ in atTop, a τ = A * exp (-k * τ) + R₁ τ) (hA : A ≠ 0) (hδ : 0 < δ)
    (hRdiff : ∀ᶠ τ in atTop, DifferentiableAt ℝ R₁ τ)
    (hR : R₁ =O[atTop] fun τ ↦ exp (-(k + δ) * τ))
    (hdR : deriv R₁ =O[atTop] fun τ ↦ exp (-(k + δ) * τ)) :
    ((fun τ ↦ localLogDecayRate a τ - k) =O[atTop] fun τ ↦ exp (-δ * τ)) ∧
      Tendsto (localLogDecayRate a) atTop (𝓝 k) := by
  let ε : ℝ → ℝ := fun τ ↦ (exp (k * τ) / A) * R₁ τ
  have hε_bigO : ε =O[atTop] fun τ ↦ exp (-δ * τ) := by
    obtain ⟨C₁, hC₁⟩ := hR.bound
    refine IsBigO.of_bound (C₁ / |A|) ?_
    filter_upwards [hC₁] with τ hτ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)] at hτ ⊢
    dsimp [ε]
    rw [abs_mul, abs_div, abs_of_pos (exp_pos _)]
    have hexp : exp (k * τ) * exp (-(k + δ) * τ) = exp (-δ * τ) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      exp (k * τ) / |A| * |R₁ τ| ≤ exp (k * τ) / |A| * (C₁ * exp (-(k + δ) * τ)) :=
        mul_le_mul_of_nonneg_left hτ (by positivity)
      _ = C₁ / |A| * (exp (k * τ) * exp (-(k + δ) * τ)) := by ring
      _ = C₁ / |A| * exp (-δ * τ) := by rw [hexp]
  have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
    hε_bigO.trans_tendsto
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ)))
  have hε_small : ∀ᶠ τ in atTop, |ε τ| ≤ 1 / 2 :=
    (Metric.tendsto_nhds.mp hε_tendsto (1 / 2) (by norm_num)).mono fun τ hτ ↦ by
      simpa [Real.dist_eq] using hτ.le
  obtain ⟨C₂, hC₂⟩ := hdR.bound
  have hcomb : ∀ᶠ τ in atTop, a τ = A * exp (-k * τ) + R₁ τ ∧
      DifferentiableAt ℝ R₁ τ ∧ |ε τ| ≤ 1 / 2 :=
    ha.and (hRdiff.and hε_small)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hcomb
  let ε' : ℝ → ℝ := fun τ ↦ k * ε τ + (exp (k * τ) / A) * deriv R₁ τ
  have hε'_bigO : ε' =O[atTop] fun τ ↦ exp (-δ * τ) := by
    have h1 : (fun τ ↦ k * ε τ) =O[atTop] fun τ ↦ exp (-δ * τ) := hε_bigO.const_mul_left k
    have h2 : (fun τ ↦ (exp (k * τ) / A) * deriv R₁ τ) =O[atTop] fun τ ↦ exp (-δ * τ) := by
      refine IsBigO.of_bound (C₂ / |A|) ?_
      filter_upwards [hC₂] with τ hτ
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)] at hτ ⊢
      rw [abs_mul, abs_div, abs_of_pos (exp_pos _)]
      have hexp : exp (k * τ) * exp (-(k + δ) * τ) = exp (-δ * τ) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        exp (k * τ) / |A| * |deriv R₁ τ| ≤ exp (k * τ) / |A| * (C₂ * exp (-(k + δ) * τ)) :=
          mul_le_mul_of_nonneg_left hτ (by positivity)
        _ = C₂ / |A| * exp (-δ * τ) := by rw [← hexp]; ring
    exact h1.add h2
  have hev : ∀ᶠ τ in atTop, localLogDecayRate a τ - k = -(ε' τ / (1 + ε τ)) := by
    filter_upwards [eventually_gt_atTop T₁] with τ hτ
    have hτ1 : 1 + ε τ > 0 := by
      have hhalf := (hT₁ τ hτ.le).2.2
      linarith [abs_le.mp hhalf]
    have hε_deriv : HasDerivAt ε (ε' τ) τ := by
      have hexp : HasDerivAt (fun s ↦ exp (k * s) / A) (k * exp (k * τ) / A) τ := by
        have hk := ((Real.hasDerivAt_exp (k * τ)).comp τ
          ((hasDerivAt_id τ).const_mul k)).div_const A
        simpa [mul_comm k, mul_div_assoc] using hk
      exact (hexp.mul (hT₁ τ hτ.le).2.1.hasDerivAt).congr_deriv (by dsimp [ε']; ring)
    have hlog_eq : ∀ s ∈ Ioi T₁, log |a s| = log |A| + (-k * s) + log (1 + ε s) := fun s hs ↦ by
      obtain ⟨has, _, hεs⟩ := hT₁ s (le_of_lt hs)
      have hs1 : 0 < 1 + ε s := by linarith [abs_le.mp hεs]
      have ha_eq : a s = A * exp (-k * s) * (1 + ε s) := by
        dsimp [ε]
        have hexp : exp (-k * s) * exp (k * s) = 1 := by
          rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
        rw [has]
        calc
          A * exp (-k * s) + R₁ s =
            A * exp (-k * s) + (A / A) * (exp (-k * s) * exp (k * s)) * R₁ s := by
            rw [div_self hA, hexp, one_mul, one_mul]
          _ = A * exp (-k * s) * (1 + exp (k * s) / A * R₁ s) := by ring
      rw [ha_eq, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_pos hs1,
        Real.log_mul (mul_ne_zero (abs_pos.mpr hA).ne' (exp_pos _).ne') hs1.ne',
        Real.log_mul (abs_pos.mpr hA).ne' (exp_pos _).ne', Real.log_exp]
    have hlog_deriv : HasDerivAt (fun s ↦ log |A| + (-k * s) + log (1 + ε s))
        (-k + ε' τ / (1 + ε τ)) τ := by
      have hl1 : HasDerivAt (fun s ↦ log |A| + (-k * s)) (-k) τ :=
        (((hasDerivAt_id τ).const_mul (-k)).const_add (log |A|)).congr_deriv (by ring)
      have hl2 : HasDerivAt (fun s ↦ log (1 + ε s)) (ε' τ / (1 + ε τ)) τ :=
        ((hasDerivAt_const τ (1 : ℝ)).add hε_deriv).log hτ1.ne' |>.congr_deriv
          (by simp [div_eq_mul_inv])
      exact hl1.add hl2
    have hfull : HasDerivAt (fun s ↦ log |a s|) (-k + ε' τ / (1 + ε τ)) τ :=
      hlog_deriv.congr_of_eventuallyEq ((eventually_nhds_iff.mpr
        ⟨Ioi T₁, hlog_eq, isOpen_Ioi, hτ⟩).mono fun _ hs ↦ hs)
    rw [localLogDecayRate_apply, hfull.deriv]
    ring
  have hbigO : (fun τ ↦ localLogDecayRate a τ - k) =O[atTop] fun τ ↦ exp (-δ * τ) := by
    have hquot : (fun τ ↦ -(ε' τ / (1 + ε τ))) =O[atTop] fun τ ↦ exp (-δ * τ) := by
      obtain ⟨C', hC'⟩ := hε'_bigO.bound
      refine IsBigO.of_bound (2 * C') ?_
      filter_upwards [hC', hε_small] with τ hτ1 hτ2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)] at hτ1 ⊢
      have h1e : 1 / 2 ≤ 1 + ε τ := by linarith [abs_le.mp hτ2]
      rw [abs_neg, abs_div, abs_of_pos (by linarith : 0 < 1 + ε τ)]
      calc
        |ε' τ| / (1 + ε τ) ≤ |ε' τ| / (1 / 2) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) h1e
        _ = 2 * |ε' τ| := by ring
        _ ≤ 2 * (C' * exp (-δ * τ)) := mul_le_mul_of_nonneg_left hτ1 (by norm_num)
        _ = (2 * C') * exp (-δ * τ) := by ring
    exact hquot.congr' (EventuallyEq.symm hev) (EventuallyEq.refl _ _)
  have hlim : Tendsto (localLogDecayRate a) atTop (𝓝 k) := by
    have hsub0 : Tendsto (fun τ ↦ localLogDecayRate a τ - k) atTop (𝓝 0) :=
      hbigO.trans_tendsto
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ)))
    have hadd : Tendsto (fun τ ↦ (localLogDecayRate a τ - k) + k) atTop (𝓝 (0 + k)) :=
      hsub0.add_const k
    rw [zero_add] at hadd
    exact hadd.congr fun τ ↦ sub_add_cancel (localLogDecayRate a τ) k
  exact ⟨hbigO, hlim⟩

/-- Uniform exponential decay of the local logarithmic rate (`eq:local-homothetic-rate`):
for every fixed `ρ ∈ (0, 1]` with `P_ℓ(ρ) ≠ 0`, both `χ_ℓ(τ, ρ)` and `ψ_ℓ(τ, ρ) = χ_ℓ(τ, ρ) / ρ`
satisfy `-∂_τ ln |·| = q + O(e^{-δ τ}) → q` as `τ → ∞`. -/
theorem localLogDecayRate_tendsto_of_self_similar_tail {R q δ M₁ M₂ u₀ : ℝ} {ℓ : ℕ}
    {χ_ℓ R_ℓ : ℝ → ℝ → ℝ} {F_ℓ : ℝ → ℝ} (hR : 0 < R) (hq : 0 < q) (hδ : 0 < δ)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hu₀ : 0 < u₀)
    (htail : ∀ u ≥ u₀, ∀ ρ ∈ Icc (0 : ℝ) 1,
      χ_ℓ u ρ = u ^ (-q) * F_ℓ ρ + R_ℓ u ρ ∧ |R_ℓ u ρ| ≤ M₁ * u ^ (-(q + δ)) * ρ ^ (ℓ + 1))
    (hderiv : ∀ u ≥ u₀, ∀ ρ ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (fun v ↦ R_ℓ v ρ) u ∧
        |u * deriv (fun v ↦ R_ℓ v ρ) u| ≤ M₂ * u ^ (-(q + δ)) * ρ ^ (ℓ + 1))
    {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) (hP : homotheticRadiativeProfile R q F_ℓ ρ ≠ 0) :
    ((fun τ ↦ localLogDecayRate (fun s ↦ χ_ℓ (homotheticRetardedU R s ρ) ρ) τ - q) =O[atTop]
        fun τ ↦ exp (-δ * τ)) ∧
      Tendsto (localLogDecayRate (fun s ↦ χ_ℓ (homotheticRetardedU R s ρ) ρ)) atTop (𝓝 q) ∧
      ((fun τ ↦ localLogDecayRate (fun s ↦ χ_ℓ (homotheticRetardedU R s ρ) ρ / ρ) τ - q) =O[atTop]
        fun τ ↦ exp (-δ * τ)) ∧
      Tendsto (localLogDecayRate (fun s ↦ χ_ℓ (homotheticRetardedU R s ρ) ρ / ρ)) atTop (𝓝 q) := by
  let a : ℝ → ℝ := fun τ ↦ χ_ℓ (homotheticRetardedU R τ ρ) ρ
  let R₁ : ℝ → ℝ := fun τ ↦ R_ℓ (homotheticRetardedU R τ ρ) ρ
  let Pρ : ℝ := homotheticRadiativeProfile R q F_ℓ ρ
  have hρIcc : ρ ∈ Icc (0 : ℝ) 1 := ⟨hρ.1.le, hρ.2⟩
  have h1p : 0 < 1 + ρ := by linarith [hρ.1]
  have hτ_u₀ : ∀ᶠ τ in atTop, u₀ ≤ R * exp τ := by
    filter_upwards [eventually_ge_atTop (log (u₀ / R))] with τ hτ
    have hexp := Real.exp_le_exp.mpr hτ
    rw [Real.exp_log (div_pos hu₀ hR)] at hexp
    exact (div_le_iff₀' hR).mp hexp
  have ha_eq : ∀ᶠ τ in atTop, a τ = Pρ * exp (-q * τ) + R₁ τ := by
    filter_upwards [hτ_u₀] with τ hτ
    have hu_u₀ : u₀ ≤ homotheticRetardedU R τ ρ :=
      hτ.trans (homotheticRetardedU_ge_mul_exp_of_mem hR hρIcc)
    have hrep := (htail _ hu_u₀ ρ hρIcc).1
    have hpow : (homotheticRetardedU R τ ρ) ^ (-q) * F_ℓ ρ = Pρ * exp (-q * τ) := by
      dsimp only [Pρ]
      rw [homotheticRetardedU_rpow_neg hR h1p, homotheticRadiativeProfile_apply]; ring
    dsimp [a, R₁]; rw [hrep, hpow]
  have hR₁_diff : ∀ᶠ τ in atTop, DifferentiableAt ℝ R₁ τ := by
    filter_upwards [hτ_u₀] with τ hτ
    have hu_u₀ : u₀ ≤ homotheticRetardedU R τ ρ :=
      hτ.trans (homotheticRetardedU_ge_mul_exp_of_mem hR hρIcc)
    exact (deriv_comp_homotheticRetardedU R τ ρ (hderiv _ hu_u₀ ρ hρIcc).1).differentiableAt
  have hqd : 0 < q + δ := add_pos hq hδ
  have hR₁_bigO : R₁ =O[atTop] fun τ ↦ exp (-(q + δ) * τ) := by
    refine IsBigO.of_bound (M₁ * R ^ (-(q + δ)) * ρ ^ (ℓ + 1)) ?_
    filter_upwards [hτ_u₀] with τ hτ
    have hu_ge := homotheticRetardedU_ge_mul_exp_of_mem (τ := τ) hR hρIcc
    have hu_u₀ := hτ.trans hu_ge
    have hr := (htail _ hu_u₀ ρ hρIcc).2
    have hu_rpow : (homotheticRetardedU R τ ρ) ^ (-(q + δ)) ≤ (R * exp τ) ^ (-(q + δ)) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hR (exp_pos τ)) hu_ge (by linarith)
    have hr_exp : (R * exp τ) ^ (-(q + δ)) = R ^ (-(q + δ)) * exp (-(q + δ) * τ) := by
      rw [Real.mul_rpow hR.le (exp_pos τ).le, ← Real.exp_mul, mul_comm τ, neg_mul]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    calc
      |R₁ τ| ≤ M₁ * (homotheticRetardedU R τ ρ) ^ (-(q + δ)) * ρ ^ (ℓ + 1) := hr
      _ ≤ M₁ * (R * exp τ) ^ (-(q + δ)) * ρ ^ (ℓ + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_rpow hM₁)
            (pow_nonneg hρ.1.le _)
      _ = (M₁ * R ^ (-(q + δ)) * ρ ^ (ℓ + 1)) * exp (-(q + δ) * τ) := by rw [hr_exp]; ring
  have hdR₁_bigO : deriv R₁ =O[atTop] fun τ ↦ exp (-(q + δ) * τ) := by
    refine IsBigO.of_bound (M₂ * R ^ (-(q + δ)) * ρ ^ (ℓ + 1)) ?_
    filter_upwards [hτ_u₀] with τ hτ
    have hu_ge := homotheticRetardedU_ge_mul_exp_of_mem (τ := τ) hR hρIcc
    have hu_u₀ := hτ.trans hu_ge
    obtain ⟨hd_u, hbd⟩ := hderiv _ hu_u₀ ρ hρIcc
    have hder : deriv R₁ τ =
        homotheticRetardedU R τ ρ * deriv (fun v ↦ R_ℓ v ρ) (homotheticRetardedU R τ ρ) :=
      (deriv_comp_homotheticRetardedU R τ ρ hd_u).deriv
    have hu_rpow : (homotheticRetardedU R τ ρ) ^ (-(q + δ)) ≤ (R * exp τ) ^ (-(q + δ)) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hR (exp_pos τ)) hu_ge (by linarith)
    have hr_exp : (R * exp τ) ^ (-(q + δ)) = R ^ (-(q + δ)) * exp (-(q + δ) * τ) := by
      rw [Real.mul_rpow hR.le (exp_pos τ).le, ← Real.exp_mul, mul_comm τ, neg_mul]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _), hder]
    calc
      |homotheticRetardedU R τ ρ * deriv (fun v ↦ R_ℓ v ρ) (homotheticRetardedU R τ ρ)|
        ≤ M₂ * (homotheticRetardedU R τ ρ) ^ (-(q + δ)) * ρ ^ (ℓ + 1) := hbd
      _ ≤ M₂ * (R * exp τ) ^ (-(q + δ)) * ρ ^ (ℓ + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_rpow hM₂)
            (pow_nonneg hρ.1.le _)
      _ = (M₂ * R ^ (-(q + δ)) * ρ ^ (ℓ + 1)) * exp (-(q + δ) * τ) := by rw [hr_exp]; ring
  obtain ⟨hbigO_a, hlim_a⟩ :=
    localLogDecayRate_sub_isBigO_of_exp ha_eq hP hδ hR₁_diff hR₁_bigO hdR₁_bigO
  have hdiv_eq : ∀ᶠ τ in atTop, localLogDecayRate (fun s ↦ a s / ρ) τ = localLogDecayRate a τ := by
    have ha_ne : ∀ᶠ τ in atTop, a τ ≠ 0 := by
      have hsmall : ∀ᶠ τ in atTop, |R₁ τ| ≤ |Pρ| * exp (-q * τ) / 2 := by
        obtain ⟨C₁, hC₁⟩ := hR₁_bigO.bound
        have hexp_lim : Tendsto (fun τ ↦ C₁ * exp (-δ * τ)) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds.mul
            (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
              (neg_lt_zero.mpr hδ))))
        have hexp_le : ∀ᶠ τ in atTop, C₁ * exp (-δ * τ) ≤ |Pρ| / 2 :=
          (hexp_lim.eventually_le_const (by positivity : (0 : ℝ) < |Pρ| / 2))
        filter_upwards [hC₁, hexp_le] with τ hτ1 hτ2
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)] at hτ1
        have hsplit : exp (-(q + δ) * τ) = exp (-q * τ) * exp (-δ * τ) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsplit] at hτ1
        calc
          |R₁ τ| ≤ C₁ * (exp (-q * τ) * exp (-δ * τ)) := hτ1
          _ = (C₁ * exp (-δ * τ)) * exp (-q * τ) := by ring
          _ ≤ (|Pρ| / 2) * exp (-q * τ) := mul_le_mul_of_nonneg_right hτ2 (exp_pos _).le
          _ = |Pρ| * exp (-q * τ) / 2 := by ring
      filter_upwards [ha_eq, hsmall] with τ hτ1 hτ2
      rw [hτ1]
      intro hzero
      have hR_eq : |R₁ τ| = |Pρ| * exp (-q * τ) := by
        have : R₁ τ = -(Pρ * exp (-q * τ)) := by linarith
        rw [this, abs_neg, abs_mul, abs_of_pos (exp_pos _)]
      have hpos : 0 < |Pρ| * exp (-q * τ) := mul_pos (abs_pos.mpr hP) (exp_pos _)
      linarith
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp ha_ne
    filter_upwards [eventually_gt_atTop T₀] with τ hτ
    have hev_log : (fun s ↦ log |a s / ρ|) =ᶠ[𝓝 τ] fun s ↦ log |a s| - log ρ := by
      refine (eventually_nhds_iff.mpr ⟨Ioi T₀, fun s hs ↦ ?_, isOpen_Ioi, hτ⟩)
      dsimp only
      rw [abs_div, abs_of_pos hρ.1, Real.log_div (abs_ne_zero.mpr (hT₀ s hs.le)) hρ.1.ne']
    rw [localLogDecayRate_apply, localLogDecayRate_apply, hev_log.deriv_eq]
    simp [deriv_sub_const]
  exact ⟨hbigO_a, hlim_a, hbigO_a.congr' (hdiv_eq.mono fun _ h ↦ by dsimp only; rw [← h])
    (EventuallyEq.refl _ _), hlim_a.congr' (EventuallyEq.symm hdiv_eq)⟩

/-- Fixed-radius decay equivalence from the self-similar homothetic tail
(`eq:fixed-radius-from-homogeneous-tail`): for `r > 0`, `K_ℓ` continuous at `0` with
`K_ℓ(0) ≠ 0`, `χ_ℓ(t - r, r / t) ~ r^{ℓ+1} K_ℓ(0) t^{-(q + ℓ + 1)}` and
`φ_ℓ(t, r) = χ_ℓ(t - r, r / t) / r ~ r^ℓ K_ℓ(0) t^{-(q + ℓ + 1)}`. -/
theorem fixed_radius_from_homogeneous_tail {q δ M₁ u₀ : ℝ} {ℓ : ℕ}
    {χ_ℓ R_ℓ : ℝ → ℝ → ℝ} {K_ℓ : ℝ → ℝ} (hδ : 0 < δ) (hu₀ : 0 < u₀)
    (htail : ∀ u ≥ u₀, ∀ ρ ∈ Icc (0 : ℝ) 1,
      χ_ℓ u ρ = u ^ (-q) * originRegularProfile ℓ K_ℓ ρ + R_ℓ u ρ ∧
        |R_ℓ u ρ| ≤ M₁ * u ^ (-(q + δ)) * ρ ^ (ℓ + 1))
    {r : ℝ} (hr : 0 < r) (hK_cont : ContinuousAt K_ℓ 0) (hK0 : K_ℓ 0 ≠ 0) :
    ((fun t ↦ χ_ℓ (t - r) (r / t)) ~[atTop] fun t ↦ r ^ (ℓ + 1) * K_ℓ 0 * t ^ (-(q + ℓ + 1))) ∧
      ((fun t ↦ χ_ℓ (t - r) (r / t) / r) ~[atTop]
        fun t ↦ r ^ ℓ * K_ℓ 0 * t ^ (-(q + ℓ + 1))) := by
  have hg_ne : ∀ᶠ t in atTop, r ^ (ℓ + 1) * K_ℓ 0 * t ^ (-(q + ℓ + 1)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hr.ne') hK0)
      (Real.rpow_pos_of_pos ht0 _).ne'
  have hrho : Tendsto (fun t ↦ r / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have htr : Tendsto (fun t ↦ (t - r) / t) atTop (𝓝 1) := by
    have heq : (fun t ↦ (t - r) / t) =ᶠ[atTop] fun t ↦ 1 - r / t := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      field_simp [(zero_lt_one.trans_le ht).ne']
    simpa using (tendsto_const_nhds.sub hrho).congr' heq.symm
  have hmain_lim : Tendsto (fun t ↦ ((t - r) / t) ^ (-q) * (K_ℓ (r / t) / K_ℓ 0)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t ↦ ((t - r) / t) ^ (-q)) atTop (𝓝 ((1 : ℝ) ^ (-q))) :=
      htr.rpow_const (Or.inl one_ne_zero)
    have h2 : Tendsto (fun t ↦ K_ℓ (r / t) / K_ℓ 0) atTop (𝓝 (K_ℓ 0 / K_ℓ 0)) :=
      (hK_cont.tendsto.comp hrho).div_const (K_ℓ 0)
    simpa [div_self hK0] using h1.mul h2
  have hrem_bound : Tendsto (fun t ↦ (M₁ / |K_ℓ 0|) * ((t - r) / t) ^ (-q) * (t - r) ^ (-δ))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ ((t - r) / t) ^ (-q)) atTop (𝓝 1) := by
      simpa using htr.rpow_const (Or.inl one_ne_zero)
    have h2 : Tendsto (fun t ↦ (t - r) ^ (-δ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hδ).comp (tendsto_id.atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds.mul h1).mul h2
  have hratio_lim : Tendsto (fun t ↦ χ_ℓ (t - r) (r / t) /
      (r ^ (ℓ + 1) * K_ℓ 0 * t ^ (-(q + ℓ + 1)))) atTop (𝓝 1) := by
    let main : ℝ → ℝ := fun t ↦ ((t - r) / t) ^ (-q) * (K_ℓ (r / t) / K_ℓ 0)
    let err : ℝ → ℝ := fun t ↦ R_ℓ (t - r) (r / t) / (r ^ (ℓ + 1) * K_ℓ 0 * t ^ (-(q + ℓ + 1)))
    have herr_lim : Tendsto err atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hrem_bound
      filter_upwards [eventually_ge_atTop (max (u₀ + r) (max r 1))] with t ht
      have htu : u₀ ≤ t - r := by linarith [(le_max_left _ _).trans ht]
      have htr_pos : 0 < t - r := lt_of_lt_of_le hu₀ htu
      have ht_pos : 0 < t :=
        lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans ((le_max_right _ _).trans ht))
      have hrt : r ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
      have hρ_mem : r / t ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one ht_pos).mpr hrt⟩
      have hbd := (htail (t - r) htu (r / t) hρ_mem).2
      have hsplit : (t - r) ^ (-(q + δ)) = (t - r) ^ (-q) * (t - r) ^ (-δ) := by
        rw [← Real.rpow_add htr_pos]; congr 1; ring
      have ht_split : t ^ (-(q + ℓ + 1)) = t ^ (-q) * ((t ^ (ℓ + 1))⁻¹) := by
        rw [← Real.rpow_natCast t (ℓ + 1), ← Real.rpow_neg ht_pos.le,
          ← Real.rpow_add ht_pos]; push_cast; ring_nf
      have htr_pow : (t - r) ^ (-q) / t ^ (-q) = ((t - r) / t) ^ (-q) := by
        rw [Real.div_rpow htr_pos.le ht_pos.le]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos (pow_pos hr _),
        abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
      have hstep := div_le_div_of_nonneg_right hbd (by positivity :
        0 ≤ r ^ (ℓ + 1) * |K_ℓ 0| * t ^ (-(q + ℓ + 1)))
      refine hstep.trans_eq ?_
      rw [hsplit, ht_split, div_pow, mul_div_assoc', ← htr_pow]
      have hne1 : r ^ (ℓ + 1) ≠ 0 := pow_ne_zero _ hr.ne'
      have hne2 : |K_ℓ 0| ≠ 0 := abs_ne_zero.mpr hK0
      have hne3 : t ^ (-q) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
      have hne4 : t ^ (ℓ + 1) ≠ 0 := pow_ne_zero _ ht_pos.ne'
      field_simp [hne1, hne2, hne3, hne4]
    have heq : (fun t ↦ main t + err t) =ᶠ[atTop]
        fun t ↦ χ_ℓ (t - r) (r / t) / (r ^ (ℓ + 1) * K_ℓ 0 * t ^ (-(q + ℓ + 1))) := by
      filter_upwards [eventually_ge_atTop (max (u₀ + r) (max r 1))] with t ht
      have htu : u₀ ≤ t - r := by linarith [(le_max_left _ _).trans ht]
      have htr_pos : 0 < t - r := lt_of_lt_of_le hu₀ htu
      have ht_pos : 0 < t :=
        lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans ((le_max_right _ _).trans ht))
      have hrt : r ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
      have hρ_mem : r / t ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one ht_pos).mpr hrt⟩
      have hrep := (htail (t - r) htu (r / t) hρ_mem).1
      have ht_split : t ^ (-(q + ℓ + 1)) = t ^ (-q) * ((t ^ (ℓ + 1))⁻¹) := by
        rw [← Real.rpow_natCast t (ℓ + 1), ← Real.rpow_neg ht_pos.le,
          ← Real.rpow_add ht_pos]; push_cast; ring_nf
      have htr_pow : (t - r) ^ (-q) / t ^ (-q) = ((t - r) / t) ^ (-q) := by
        rw [Real.div_rpow htr_pos.le ht_pos.le]
      dsimp [main, err]
      rw [hrep, originRegularProfile_apply, add_div]
      congr 1
      rw [ht_split, div_pow, ← htr_pow]
      have hne1 : r ^ (ℓ + 1) ≠ 0 := pow_ne_zero _ hr.ne'
      have hne3 : t ^ (-q) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
      have hne4 : t ^ (ℓ + 1) ≠ 0 := pow_ne_zero _ ht_pos.ne'
      field_simp [hne1, hK0, hne3, hne4]
    simpa using (hmain_lim.add herr_lim).congr' heq
  have hchi_eq : (fun t ↦ χ_ℓ (t - r) (r / t)) ~[atTop]
      fun t ↦ r ^ (ℓ + 1) * K_ℓ 0 * t ^ (-(q + ℓ + 1)) :=
    (isEquivalent_iff_tendsto_one hg_ne).mpr hratio_lim
  refine ⟨hchi_eq, ?_⟩
  have hg2_ne : ∀ᶠ t in atTop, r ^ ℓ * K_ℓ 0 * t ^ (-(q + ℓ + 1)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hr.ne') hK0)
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) _).ne'
  refine (isEquivalent_iff_tendsto_one hg2_ne).mpr ?_
  refine hratio_lim.congr' (Eventually.of_forall fun t ↦ ?_)
  change χ_ℓ (t - r) (r / t) / (r ^ (ℓ + 1) * K_ℓ 0 * t ^ (-(q + ℓ + 1))) =
    (χ_ℓ (t - r) (r / t) / r) / (r ^ ℓ * K_ℓ 0 * t ^ (-(q + ℓ + 1)))
  rw [div_div]; congr 1; rw [pow_succ]; ring

/-! ### 3. Computational Efficiency, Non-Compact Boundary Data, and Monopole Cancellation -/

/-- Logarithmic step-count advantage of homothetic time over stationary retarded time at `ℐ⁺`
(Sec. VI.C): `(ln(U / R) / Δτ) / (U / Δu) → 0` as `U → ∞`. -/
theorem homothetic_step_count_advantage {R dτ du : ℝ} (hR : 0 < R) (hdτ : 0 < dτ)
    (hdu : 0 < du) :
    Tendsto (fun U ↦ (log (U / R) / dτ) / (U / du)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ ↦ log x / x) atTop (𝓝 0) := by
    simpa [id] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hcomp : Tendsto (fun U ↦ log (U / R) / (U / R)) atTop (𝓝 0) :=
    hlog.comp (tendsto_id.atTop_div_const hR)
  have heq : (fun U ↦ (log (U / R) / dτ) / (U / du)) =
      fun U ↦ (du / (R * dτ)) * (log (U / R) / (U / R)) :=
    funext fun U ↦ by field_simp [hR.ne', hdτ.ne', hdu.ne']
  rw [heq]
  simpa using tendsto_const_nhds.mul hcomp

/-- Non-compact boundary-data decay is strictly slower than Rinne's compact-support exponent
precisely when `ℓ + 1 < p - 2` (Sec. VI.D). -/
theorem noncompactScriExponent_lt_rinne (p ℓ : ℕ) :
    noncompactScriExponent ℓ < rinneScriExponent p ℓ ↔ ℓ + 1 < p - 2 := by
  rw [noncompactScriExponent_apply, rinneScriExponent_apply]; omega

/-- Intermediate-value existence of a monopole-cancelling tuning parameter `λ_* ∈ (λ₁, λ₂)`
whenever `A₁(λ)` changes sign on `[λ₁, λ₂]` (Sec. VI.F). -/
theorem monopole_tuning_zero_exists {A₁ : ℝ → ℝ} {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    (hcont : ContinuousOn A₁ (Icc lam₁ lam₂)) (hopp : A₁ lam₁ * A₁ lam₂ < 0) :
    ∃ lamStar ∈ Ioo lam₁ lam₂, A₁ lamStar = 0 := by
  rcases mul_neg_iff.mp hopp with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
  · have hmem : (0 : ℝ) ∈ Ioo (A₁ lam₂) (A₁ lam₁) := ⟨hneg, hpos⟩
    obtain ⟨lamStar, hmem', heq⟩ := intermediate_value_Ioo' hlam hcont hmem
    exact ⟨lamStar, hmem', heq⟩
  · have hmem : (0 : ℝ) ∈ Ioo (A₁ lam₁) (A₁ lam₂) := ⟨hneg, hpos⟩
    obtain ⟨lamStar, hmem', heq⟩ := intermediate_value_Ioo hlam hcont hmem
    exact ⟨lamStar, hmem', heq⟩

/-- Origin-regularity bound `‖∂_τ ψ(0, ρ, σ)‖ ≤ |A| (|Y₂₀(σ)| + |λ| |Y₀₀(σ)|) ρ⁴`
for the monopole-tuning initial velocity family (`eq:p3-counterexample-data`). -/
theorem monopoleTuningVelocity_origin_bound (A ρ₀ δρ lam : ℝ) (Y20 Y00 : UnitSphere2 → ℝ)
    (ρ : ℝ) (σ : UnitSphere2) :
    ‖monopoleTuningVelocity A ρ₀ δρ lam Y20 Y00 ρ σ‖ ≤
      |A| * (|Y20 σ| + |lam| * |Y00 σ|) * ρ ^ 4 := by
  rw [monopoleTuningVelocity_apply, Real.norm_eq_abs]
  have hexp : exp (-((ρ - ρ₀) / δρ) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have hρ4 : |ρ ^ 4| = ρ ^ 4 := abs_of_nonneg (by positivity : 0 ≤ ρ ^ 4)
  calc
    |A * ρ ^ 4 * exp (-((ρ - ρ₀) / δρ) ^ 2) * (Y20 σ + lam * Y00 σ)|
      = |A| * ρ ^ 4 * exp (-((ρ - ρ₀) / δρ) ^ 2) * |Y20 σ + lam * Y00 σ| := by
        rw [abs_mul, abs_mul, abs_mul, hρ4, abs_of_pos (exp_pos _)]
    _ ≤ |A| * ρ ^ 4 * 1 * (|Y20 σ| + |lam| * |Y00 σ|) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity))
          ((abs_add_le _ _).trans (add_le_add le_rfl (by rw [abs_mul])))
          (abs_nonneg _) (by positivity)
    _ = |A| * (|Y20 σ| + |lam| * |Y00 σ|) * ρ ^ 4 := by ring

/-- Nongeneric monopole cancellation rate jump (Sec. VI.F, `eq:non-generic-monopole-expansion`):
for `a(τ) = A₁ e^{-τ} + A₂ e^{-2τ} + R(τ)` with `R, ∂_τ R = O(e^{-3τ})`, `-∂_τ ln |a| → 1`
when `A₁ ≠ 0` and `-∂_τ ln |a| → 2` when `A₁ = 0, A₂ ≠ 0`. -/
theorem monopole_cancellation_rate_jump {a R : ℝ → ℝ} {A₁ A₂ : ℝ}
    (ha : ∀ τ, a τ = A₁ * exp (-τ) + A₂ * exp (-2 * τ) + R τ)
    (hRdiff : ∀ᶠ τ in atTop, DifferentiableAt ℝ R τ)
    (hR : R =O[atTop] fun τ ↦ exp (-3 * τ))
    (hdR : deriv R =O[atTop] fun τ ↦ exp (-3 * τ)) :
    (A₁ ≠ 0 → Tendsto (localLogDecayRate a) atTop (𝓝 1)) ∧
      (A₁ = 0 → A₂ ≠ 0 → Tendsto (localLogDecayRate a) atTop (𝓝 2)) := by
  refine ⟨fun hA₁ ↦ ?_, fun hA₁ hA₂ ↦ ?_⟩
  · let R₁ : ℝ → ℝ := fun τ ↦ A₂ * exp (-2 * τ) + R τ
    have hexp_le : (fun τ ↦ exp (-3 * τ)) =O[atTop] fun τ ↦ exp (-2 * τ) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _), abs_of_pos (exp_pos _),
        one_mul]
      exact Real.exp_le_exp.mpr (by linarith)
    have hR₁_diff : ∀ᶠ τ in atTop, DifferentiableAt ℝ R₁ τ :=
      hRdiff.mono fun τ hτ ↦
        ((Real.differentiableAt_exp.comp τ ((differentiableAt_id).const_mul (-2))).const_mul A₂).add
          hτ
    have hR₁_bigO : R₁ =O[atTop] fun τ ↦ exp (-(1 + 1) * τ) := by
      have h2 : (fun τ ↦ A₂ * exp (-2 * τ)) =O[atTop] fun τ ↦ exp (-2 * τ) :=
        (isBigO_refl _ _).const_mul_left A₂
      rw [show (-(1 + 1) : ℝ) = -2 by norm_num]
      exact h2.add (hR.trans hexp_le)
    have hdR₁_eq : deriv R₁ =ᶠ[atTop] fun τ ↦ -2 * A₂ * exp (-2 * τ) + deriv R τ := by
      filter_upwards [hRdiff] with τ hτ
      have h1 : HasDerivAt (fun s ↦ A₂ * exp (-2 * s)) (-2 * A₂ * exp (-2 * τ)) τ := by
        have hk := ((Real.hasDerivAt_exp (-2 * τ)).comp τ
          ((hasDerivAt_id τ).const_mul (-2))).const_mul A₂
        simpa [mul_comm, mul_assoc, mul_left_comm] using hk
      exact (h1.add hτ.hasDerivAt).deriv
    have hdR₁_bigO : deriv R₁ =O[atTop] fun τ ↦ exp (-(1 + 1) * τ) := by
      have h2 : (fun τ ↦ -2 * A₂ * exp (-2 * τ)) =O[atTop] fun τ ↦ exp (-2 * τ) :=
        (isBigO_refl _ _).const_mul_left (-2 * A₂)
      have hsum : (fun τ ↦ -2 * A₂ * exp (-2 * τ) + deriv R τ) =O[atTop] fun τ ↦ exp (-2 * τ) :=
        h2.add (hdR.trans hexp_le)
      rw [show (-(1 + 1) : ℝ) = -2 by norm_num]
      exact hsum.congr' (EventuallyEq.symm hdR₁_eq) (EventuallyEq.refl _ _)
    have ha' : ∀ᶠ τ in atTop, a τ = A₁ * exp (-1 * τ) + R₁ τ :=
      Eventually.of_forall fun τ ↦ by rw [ha τ, neg_one_mul, add_assoc]
    exact (localLogDecayRate_sub_isBigO_of_exp ha' hA₁ zero_lt_one hR₁_diff hR₁_bigO hdR₁_bigO).2
  · have ha' : ∀ᶠ τ in atTop, a τ = A₂ * exp (-2 * τ) + R τ :=
      Eventually.of_forall fun τ ↦ by rw [ha τ, hA₁, zero_mul, zero_add]
    have hR' : R =O[atTop] fun τ ↦ exp (-(2 + 1) * τ) := by
      rw [show (-(2 + 1) : ℝ) = -3 by norm_num]; exact hR
    have hdR' : deriv R =O[atTop] fun τ ↦ exp (-(2 + 1) * τ) := by
      rw [show (-(2 + 1) : ℝ) = -3 by norm_num]; exact hdR
    exact (localLogDecayRate_sub_isBigO_of_exp ha' hA₂ zero_lt_one hRdiff hR' hdR').2

/-! ### 4. Joint Non-Vacuity Witness on an Exact Focusing Cubic Wave Solution -/

private def jointCubicPhi : Sp4 → ℝ :=
  fun z ↦ 2 / ((z.1 + 2) ^ 2 - ‖z.2‖ ^ 2 - 1 / 2)

private def jointCubicChi (u ρ : ℝ) : ℝ :=
  2 * ρ * u / ((1 + ρ) * u ^ 2 + 4 * u + (7 / 2) * (1 - ρ))

private def jointCubicK0 (ρ : ℝ) : ℝ := 2 / (1 + ρ)

private def jointCubicRem (u ρ : ℝ) : ℝ :=
  jointCubicChi u ρ - u ^ (-1 : ℝ) * originRegularProfile 0 jointCubicK0 ρ

private lemma jointCubicPhi_pde {z : Sp4} (hz : 0 < (z.1 + 2) ^ 2 - ‖z.2‖ ^ 2 - 1 / 2) :
    minkowskiWaveOp jointCubicPhi z + jointCubicPhi z ^ 3 = 0 := by
  obtain ⟨t, x⟩ := z
  have hw : 0 < (t + 2) ^ 2 - ‖x‖ ^ 2 - 1 / 2 := hz
  set w : ℝ := (t + 2) ^ 2 - ‖x‖ ^ 2 - 1 / 2
  let g : ℝ → ℝ := fun s ↦ (s + 2) ^ 2 - ‖x‖ ^ 2 - 1 / 2
  have hg_d1 : ∀ s, HasDerivAt g (2 * (s + 2)) s := fun s ↦ by
    have h := (((hasDerivAt_id s).add_const 2).pow 2).sub_const (‖x‖ ^ 2 + 1 / 2)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv (by simp)
    dsimp [g]; ring
  have hg_nhds : ∀ᶠ s in 𝓝 t, g s ≠ 0 :=
    (((continuous_id.add continuous_const).pow 2).sub continuous_const |>.sub
      continuous_const).continuousAt.eventually_ne hw.ne'
  have hdt1 : ∀ᶠ s in 𝓝 t,
      deriv (fun y ↦ jointCubicPhi (y, x)) s = -4 * (s + 2) / (g s) ^ 2 := by
    refine hg_nhds.mono fun s hs ↦ ?_
    have hmul : HasDerivAt (fun y ↦ jointCubicPhi (y, x))
        (2 * (-(2 * (s + 2)) / g s ^ 2)) s := by
      refine (((hg_d1 s).inv hs).const_mul (2 : ℝ)).congr_of_eventuallyEq ?_
      exact Eventually.of_forall fun y ↦ by simp [jointCubicPhi, g, div_eq_mul_inv]
    rw [hmul.deriv]; ring
  have hdt2 : deriv (deriv (fun y ↦ jointCubicPhi (y, x))) t =
      16 * (t + 2) ^ 2 / w ^ 3 - 4 / w ^ 2 := by
    rw [Filter.EventuallyEq.deriv_eq hdt1]
    have hnum : HasDerivAt (fun s : ℝ ↦ -4 * (s + 2)) (-4) t := by
      simpa using ((hasDerivAt_id t).add_const 2).const_mul (-4 : ℝ)
    have hden : HasDerivAt (fun s ↦ (g s) ^ 2) (4 * (t + 2) * w) t :=
      ((hg_d1 t).fun_pow 2).congr_deriv (by dsimp [g, w]; simp; ring)
    have hq : HasDerivAt (fun s : ℝ ↦ -4 * (s + 2) / (g s) ^ 2)
        ((-4 * g t ^ 2 - -4 * (t + 2) * (4 * (t + 2) * w)) / (g t ^ 2) ^ 2) t :=
      hnum.fun_div hden (pow_ne_zero 2 hw.ne')
    rw [hq.deriv]
    have hg_eq : g t = w := rfl
    rw [hg_eq]
    field_simp [hw.ne']; ring
  let q : Space3 → ℝ := fun y ↦ (t + 2) ^ 2 - ‖y‖ ^ 2 - 1 / 2
  let F : ℝ → ℝ := fun u ↦ 2 / u
  have hq_cd : ContDiffAt ℝ 2 q x :=
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).sub contDiff_const).contDiffAt
  have hF_cd : ContDiffAt ℝ 2 F (q x) := contDiffAt_const.div contDiffAt_id hw.ne'
  have hgrad : HasGradientAt q ((-2 : ℝ) • x) x := by
    have hf := (((hasFDerivAt_const ((t + 2) ^ 2) x).sub
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt).sub (hasFDerivAt_const (1 / 2 : ℝ) x))
    refine hasGradientAt_iff_hasFDerivAt.mpr (hf.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_))
    simp [InnerProductSpace.toDual_apply_apply, two_smul]
  have hΔq : laplacian q x = -6 := by
    have hq_eq : q = (fun _ ↦ (t + 2) ^ 2 - 1 / 2) + (fun y : Space3 ↦ -(‖y‖ ^ 2)) :=
      funext fun y ↦ by dsimp [q]; ring
    rw [hq_eq, ContDiffAt.laplacian_add contDiffAt_const
      (contDiff_norm_sq ℝ).neg.contDiffAt, laplacian_const, Pi.zero_apply, zero_add,
      show (fun y : Space3 ↦ -(‖y‖ ^ 2)) = -(fun y : Space3 ↦ ‖y‖ ^ 2) from rfl,
      InnerProductSpace.laplacian_neg, Pi.neg_apply,
      TauCeti.laplacian_norm_sq x, finrank_euclideanSpace_fin]
    norm_num
  have hF_d1 : ∀ᶠ s in 𝓝 (q x), deriv F s = -2 / s ^ 2 := by
    filter_upwards [continuousAt_id.eventually_ne hw.ne'] with s (hs : s ≠ 0)
    have h : HasDerivAt F (-2 / s ^ 2) s := by
      refine ((hasDerivAt_const s (2 : ℝ)).div (hasDerivAt_id s) hs).congr_deriv ?_
      simp
    exact h.deriv
  have hF_d2 : deriv (deriv F) (q x) = 4 / w ^ 3 := by
    rw [Filter.EventuallyEq.deriv_eq hF_d1]
    have hq_ne : q x ≠ 0 := hw.ne'
    have hd : HasDerivAt (fun s : ℝ ↦ -2 / s ^ 2) (4 / (q x) ^ 3) (q x) := by
      refine ((hasDerivAt_const (q x) (-2 : ℝ)).div (hasDerivAt_pow 2 (q x))
        (pow_ne_zero 2 hq_ne)).congr_deriv ?_
      field_simp [hq_ne]; ring
    exact hd.deriv
  have hΔϕ : laplacian (fun y ↦ jointCubicPhi (t, y)) x = 16 * ‖x‖ ^ 2 / w ^ 3 + 12 / w ^ 2 := by
    have hfq : (fun y ↦ jointCubicPhi (t, y)) = F ∘ q := rfl
    have hqx : q x = w := rfl
    rw [hfq, hF_cd.laplacian_comp hq_cd, hF_d2, hF_d1.self_of_nhds, hgrad.gradient, hΔq,
      norm_smul, Real.norm_eq_abs, hqx]
    norm_num; field_simp [hw.ne']; ring
  have hx2 : ‖x‖ ^ 2 = (t + 2) ^ 2 - 1 / 2 - w := by dsimp [w]; ring
  rw [minkowskiWaveOp_apply, hdt2, hΔϕ, hx2]
  change -(16 * (t + 2) ^ 2 / w ^ 3 - 4 / w ^ 2) +
    (16 * ((t + 2) ^ 2 - 1 / 2 - w) / w ^ 3 + 12 / w ^ 2) + (2 / w) ^ 3 = 0
  field_simp [hw.ne']; ring

private lemma jointCubicChi_tail {u ρ : ℝ} (hu : 2 ≤ u) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    jointCubicChi u ρ = u ^ (-1 : ℝ) * originRegularProfile 0 jointCubicK0 ρ + jointCubicRem u ρ ∧
      |jointCubicRem u ρ| ≤ 12 * u ^ (-((1 : ℝ) + 1)) * ρ ^ (0 + 1) ∧
      DifferentiableAt ℝ (fun v ↦ jointCubicRem v ρ) u ∧
      |u * deriv (fun v ↦ jointCubicRem v ρ) u| ≤ 272 * u ^ (-((1 : ℝ) + 1)) * ρ ^ (0 + 1) := by
  have hu_pos : 0 < u := by linarith
  have h1p : 1 ≤ 1 + ρ := by linarith [hρ.1]
  have h1p_pos : 0 < 1 + ρ := zero_lt_one.trans_le h1p
  have h1m : 0 ≤ 1 - ρ := by linarith [hρ.2]
  have hD_ge : u ^ 2 ≤ (1 + ρ) * u ^ 2 + 4 * u + 7 / 2 * (1 - ρ) := by nlinarith
  have hD_pos : 0 < (1 + ρ) * u ^ 2 + 4 * u + 7 / 2 * (1 - ρ) :=
    lt_of_lt_of_le (sq_pos_of_pos hu_pos) hD_ge
  let D : ℝ → ℝ := fun v ↦ (1 + ρ) * v ^ 2 + 4 * v + 7 / 2 * (1 - ρ)
  let N : ℝ → ℝ := fun v ↦ 8 * v + 7 * (1 - ρ)
  let M : ℝ → ℝ := fun v ↦ v * D v
  have hR_eq : ∀ v > 0, jointCubicRem v ρ = -(ρ / (1 + ρ)) * (N v / M v) := fun v hv ↦ by
    dsimp [jointCubicRem, jointCubicChi, N, M, D]
    rw [originRegularProfile_apply, pow_one, Real.rpow_neg_one]
    dsimp [jointCubicK0]
    have hDv : D v ≠ 0 := (by dsimp [D]; nlinarith : 0 < D v).ne'
    field_simp [hv.ne', h1p_pos.ne', hDv]
    ring
  have hM_ge : u ^ 3 ≤ M u := by
    dsimp [M]
    calc
      u ^ 3 = u * u ^ 2 := by ring
      _ ≤ u * D u := mul_le_mul_of_nonneg_left hD_ge hu_pos.le
  have hR_bd : |jointCubicRem u ρ| ≤ 12 * u ^ (-((1 : ℝ) + 1)) * ρ ^ (0 + 1) := by
    have hN_nonneg : 0 ≤ N u := by dsimp [N]; nlinarith
    have hM_pos : 0 < M u := mul_pos hu_pos hD_pos
    rw [hR_eq u hu_pos, abs_mul, abs_neg, abs_div, abs_of_nonneg hρ.1, abs_of_pos h1p_pos,
      abs_div, abs_of_nonneg hN_nonneg, abs_of_pos hM_pos]
    have hN_le : N u ≤ 12 * u := by dsimp [N]; linarith
    have hurpow : u ^ (-((1 : ℝ) + 1)) = (u ^ 2)⁻¹ := by
      rw [show -((1 : ℝ) + 1) = (-2 : ℝ) by norm_num, Real.rpow_neg hu_pos.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [pow_one, hurpow]
    calc
      ρ / (1 + ρ) * (N u / M u) ≤ (ρ / 1) * (12 * u / u ^ 3) :=
        mul_le_mul (div_le_div_of_nonneg_left hρ.1 zero_lt_one h1p)
          (div_le_div₀ (by positivity) hN_le (pow_pos hu_pos 3) hM_ge)
          (div_nonneg hN_nonneg hM_pos.le) (div_nonneg hρ.1 zero_le_one)
      _ = 12 * (u ^ 2)⁻¹ * ρ := by field_simp [hu_pos.ne']
  have hN_der : HasDerivAt N 8 u :=
    (((hasDerivAt_id u).const_mul (8 : ℝ)).add_const (7 * (1 - ρ))).congr_deriv (by simp)
  have hD_der : HasDerivAt D (2 * (1 + ρ) * u + 4) u := by
    have h := ((((hasDerivAt_id u).fun_pow 2).const_mul (1 + ρ)).add
      ((hasDerivAt_id u).const_mul (4 : ℝ))).add_const (7 / 2 * (1 - ρ))
    exact h.congr_deriv (by simp; ring)
  have hM_der : HasDerivAt M (3 * (1 + ρ) * u ^ 2 + 8 * u + 7 / 2 * (1 - ρ)) u :=
    ((hasDerivAt_id u).mul hD_der).congr_deriv (by dsimp [D]; simp; ring)
  have hR_der : HasDerivAt (fun v ↦ jointCubicRem v ρ)
      (-(ρ / (1 + ρ)) * ((8 * M u - N u * (3 * (1 + ρ) * u ^ 2 + 8 * u + 7 / 2 * (1 - ρ))) /
        (M u) ^ 2)) u := by
    have hq := (hN_der.fun_div hM_der (mul_pos hu_pos hD_pos).ne').const_mul (-(ρ / (1 + ρ)))
    refine hq.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hu_pos] with v hv
    exact hR_eq v hv
  have hder_bd : |u * deriv (fun v ↦ jointCubicRem v ρ) u| ≤
      272 * u ^ (-((1 : ℝ) + 1)) * ρ ^ (0 + 1) := by
    rw [hR_der.deriv]
    have hnum_eq : 8 * M u - N u * (3 * (1 + ρ) * u ^ 2 + 8 * u + 7 / 2 * (1 - ρ)) =
        -(16 * (1 + ρ) * u ^ 3 + (32 + 21 * (1 - ρ ^ 2)) * u ^ 2 +
          56 * (1 - ρ) * u + 49 / 2 * (1 - ρ) ^ 2) := by
      dsimp [M, D, N]; ring
    have h1m2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
    have hS_pos : 0 ≤ 16 * (1 + ρ) * u ^ 3 + (32 + 21 * (1 - ρ ^ 2)) * u ^ 2 +
        56 * (1 - ρ) * u + 49 / 2 * (1 - ρ) ^ 2 := by positivity
    have hS_le : 16 * (1 + ρ) * u ^ 3 + (32 + 21 * (1 - ρ ^ 2)) * u ^ 2 +
        56 * (1 - ρ) * u + 49 / 2 * (1 - ρ) ^ 2 ≤ 272 * u ^ 3 := by
      have h1 : 16 * (1 + ρ) * u ^ 3 ≤ 32 * u ^ 3 := by
        nlinarith [hρ.2, pow_nonneg hu_pos.le 3]
      have h2 : (32 + 21 * (1 - ρ ^ 2)) * u ^ 2 ≤ 53 * u ^ 3 := by
        have : (32 + 21 * (1 - ρ ^ 2)) * u ^ 2 ≤ 53 * u ^ 2 := by nlinarith [sq_nonneg u]
        nlinarith [hu, sq_nonneg u]
      have h3 : 56 * (1 - ρ) * u ≤ 56 * u ^ 3 := by nlinarith [hρ.1, hu]
      have h4 : 49 / 2 * (1 - ρ) ^ 2 ≤ 25 * u ^ 3 := by
        have : (1 - ρ) ^ 2 ≤ 1 := by nlinarith [hρ.1, hρ.2]
        nlinarith [hu]
      linarith
    have hM2_ge : u ^ 6 ≤ (M u) ^ 2 := by
      have hu3_nonneg : 0 ≤ u ^ 3 := pow_nonneg hu_pos.le 3
      calc
        u ^ 6 = (u ^ 3) ^ 2 := by ring
        _ ≤ (M u) ^ 2 := pow_le_pow_left₀ hu3_nonneg hM_ge 2
    have hM2_pos : 0 < (M u) ^ 2 := sq_pos_of_pos (mul_pos hu_pos hD_pos)
    have hurpow : u ^ (-((1 : ℝ) + 1)) = (u ^ 2)⁻¹ := by
      rw [show -((1 : ℝ) + 1) = (-2 : ℝ) by norm_num, Real.rpow_neg hu_pos.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hval :
        u * (-(ρ / (1 + ρ)) * ((8 * M u - N u * (3 * (1 + ρ) * u ^ 2 + 8 * u +
          7 / 2 * (1 - ρ))) / (M u) ^ 2)) =
        u * (ρ / (1 + ρ) * ((16 * (1 + ρ) * u ^ 3 + (32 + 21 * (1 - ρ ^ 2)) * u ^ 2 +
          56 * (1 - ρ) * u + 49 / 2 * (1 - ρ) ^ 2) / (M u) ^ 2)) := by
      rw [hnum_eq]; ring
    rw [hval, abs_mul, abs_of_pos hu_pos, abs_mul, abs_div, abs_of_nonneg hρ.1,
      abs_of_pos h1p_pos, abs_div, abs_of_nonneg hS_pos, abs_of_pos hM2_pos, pow_one, hurpow]
    calc
      u * (ρ / (1 + ρ) * ((16 * (1 + ρ) * u ^ 3 + (32 + 21 * (1 - ρ ^ 2)) * u ^ 2 +
          56 * (1 - ρ) * u + 49 / 2 * (1 - ρ) ^ 2) / (M u) ^ 2))
        ≤ u * ((ρ / 1) * (272 * u ^ 3 / u ^ 6)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (div_le_div_of_nonneg_left hρ.1 zero_lt_one h1p)
            (div_le_div₀ (by positivity) hS_le (pow_pos hu_pos 6) hM2_ge)
            (div_nonneg hS_pos hM2_pos.le) (div_nonneg hρ.1 zero_le_one)) hu_pos.le
      _ = 272 * (u ^ 2)⁻¹ * ρ := by field_simp [hu_pos.ne']
  exact ⟨by dsimp [jointCubicRem]; ring, hR_bd, hR_der.differentiableAt, hder_bd⟩

/-- Joint non-vacuity witness on the exact focusing cubic (`p = 3`) wave solution
`ϕ(t, x) = 2 / ((t + 2)² - ‖x‖² - 1 / 2)`: verifies the PDE on the open cone `{0 < (t+2)² -
‖x‖² - 1/2}` containing `{‖x‖ ≤ t ∧ 0 ≤ t}`, the uniform Szpak bound `(p = 3, C = 2)`, the
radiative mode formula and `ℐ⁺` limit, all self-similar tail mechanism hypotheses (`q = 1`, `δ = 1`,
`ℓ = 0`, `M₁ = 12`, `M₂ = 272`, `u₀ = 2`), nonvanishing homothetic profile `P₀(ρ) = ρ / R ≠ 0`,
uniform exponential local decay rate `1`, and fixed-radius `t^{-2}` asymptotic equivalence. -/
theorem exists_joint_self_similar_cubic_wave_witness :
    ∃ (ϕ_wit : Sp4 → ℝ) (χ_wit R_wit : ℝ → ℝ → ℝ) (K₀ : ℝ → ℝ),
      let U : Set Sp4 := {z : Sp4 | 0 < (z.1 + 2) ^ 2 - ‖z.2‖ ^ 2 - 1 / 2}
      let S : Set Sp4 := {z : Sp4 | ‖z.2‖ ≤ z.1 ∧ 0 ≤ z.1}
      (∀ z : Sp4, ϕ_wit z = 2 / ((z.1 + 2) ^ 2 - ‖z.2‖ ^ 2 - 1 / 2)) ∧
      (∀ u ρ : ℝ, χ_wit u ρ = 2 * ρ * u / ((1 + ρ) * u ^ 2 + 4 * u + (7 / 2) * (1 - ρ))) ∧
      (∀ ρ : ℝ, K₀ ρ = 2 / (1 + ρ)) ∧
      IsOpen U ∧ S ⊆ U ∧ IsFocusingWaveSolutionOn 3 U ϕ_wit ∧ IsFocusingWaveSolutionOn 3 S ϕ_wit ∧
      (∀ (t r : ℝ) (σ : UnitSphere2), 0 ≤ r → r ≤ t →
        ϕ_wit (t, r • (σ : Space3)) = 2 / ((t + 2) ^ 2 - r ^ 2 - 1 / 2) ∧
          |ϕ_wit (t, r • (σ : Space3))| ≤ 2 / ((1 + t + r) * (1 + t - r) ^ (3 - 2))) ∧
      (∀ u ρ : ℝ, 0 < u → ρ < 1 →
        χ_wit u ρ = radiativeMode (fun t r ↦ 2 / ((t + 2) ^ 2 - r ^ 2 - 1 / 2))
          (u / (1 - ρ)) (ρ * u / (1 - ρ))) ∧
      (∀ u : ℝ, 0 < u →
        Tendsto (fun ρ ↦ radiativeMode (fun t r ↦ 2 / ((t + 2) ^ 2 - r ^ 2 - 1 / 2))
          (u / (1 - ρ)) (ρ * u / (1 - ρ))) (𝓝[<] 1) (𝓝 (χ_wit u 1))) ∧
      ContDiffOn ℝ ⊤ K₀ (Icc 0 1) ∧
      (∀ u ≥ (2 : ℝ), ∀ ρ ∈ Icc (0 : ℝ) 1,
        χ_wit u ρ = u ^ (-1 : ℝ) * originRegularProfile 0 K₀ ρ + R_wit u ρ ∧
          |R_wit u ρ| ≤ 12 * u ^ (-((1 : ℝ) + 1)) * ρ ^ (0 + 1) ∧
          DifferentiableAt ℝ (fun v ↦ R_wit v ρ) u ∧
          |u * deriv (fun v ↦ R_wit v ρ) u| ≤ 272 * u ^ (-((1 : ℝ) + 1)) * ρ ^ (0 + 1)) ∧
      (∀ R > (0 : ℝ), ∀ ρ ∈ Ioc (0 : ℝ) 1,
        homotheticRadiativeProfile R 1 (originRegularProfile 0 K₀) ρ = ρ / R ∧
          homotheticRadiativeProfile R 1 (originRegularProfile 0 K₀) ρ ≠ 0 ∧
          Tendsto (localLogDecayRate (fun s ↦ χ_wit (homotheticRetardedU R s ρ) ρ))
            atTop (𝓝 1)) ∧
      (∀ r > (0 : ℝ), (fun t ↦ χ_wit (t - r) (r / t)) ~[atTop] fun t ↦ (2 * r) * t ^ (-2 : ℝ)) := by
  let U : Set Sp4 := {z : Sp4 | 0 < (z.1 + 2) ^ 2 - ‖z.2‖ ^ 2 - 1 / 2}
  let S : Set Sp4 := {z : Sp4 | ‖z.2‖ ≤ z.1 ∧ 0 ≤ z.1}
  have hU_open : IsOpen U := isOpen_lt continuous_const
    (((continuous_fst.add continuous_const).pow 2).sub
      ((continuous_norm.comp continuous_snd).pow 2) |>.sub continuous_const)
  have hSU : S ⊆ U := fun z hz ↦ by
    change 0 < (z.1 + 2) ^ 2 - ‖z.2‖ ^ 2 - 1 / 2
    have hsq : ‖z.2‖ ^ 2 ≤ z.1 ^ 2 := by nlinarith [norm_nonneg z.2, hz.1, hz.2]
    nlinarith [hz.2]
  have hϕ_cdU : ContDiffOn ℝ 2 jointCubicPhi U := by
    have hcd : ContDiffOn ℝ ∞ jointCubicPhi U := by
      refine contDiffOn_const.div ?_ fun z hz ↦ ?_
      · exact ((((contDiff_fst.add contDiff_const).pow 2).sub
          ((contDiff_norm_sq ℝ).comp contDiff_snd)).sub contDiff_const).contDiffOn
      · exact (hz : 0 < (z.1 + 2) ^ 2 - ‖z.2‖ ^ 2 - 1 / 2).ne'
    exact hcd.of_le (by norm_num)
  have hsolU : IsFocusingWaveSolutionOn 3 U jointCubicPhi :=
    (isFocusingWaveSolutionOn_iff 3 U jointCubicPhi).mpr
      ⟨⟨1, rfl⟩, le_rfl, hϕ_cdU, fun _ hz ↦ jointCubicPhi_pde hz⟩
  have hsolS : IsFocusingWaveSolutionOn 3 S jointCubicPhi :=
    (isFocusingWaveSolutionOn_iff 3 S jointCubicPhi).mpr
      ⟨⟨1, rfl⟩, le_rfl, hϕ_cdU.mono hSU, fun _ hz ↦ jointCubicPhi_pde (hSU hz)⟩
  have hszpak : ∀ (t r : ℝ) (σ : UnitSphere2), 0 ≤ r → r ≤ t →
      jointCubicPhi (t, r • (σ : Space3)) = 2 / ((t + 2) ^ 2 - r ^ 2 - 1 / 2) ∧
        |jointCubicPhi (t, r • (σ : Space3))| ≤ 2 / ((1 + t + r) * (1 + t - r) ^ (3 - 2)) := by
    intro t r σ hr hrt
    have hnr : ‖r • (σ : Space3)‖ ^ 2 = r ^ 2 := by
      rw [norm_smul, norm_eq_of_mem_sphere σ, mul_one, Real.norm_of_nonneg hr]
    have heq : jointCubicPhi (t, r • (σ : Space3)) = 2 / ((t + 2) ^ 2 - r ^ 2 - 1 / 2) := by
      simp [jointCubicPhi, hnr]
    refine ⟨heq, ?_⟩
    have ht0 : 0 ≤ t := hr.trans hrt
    have hden1 : 0 < (1 + t + r) * (1 + t - r) ^ (3 - 2) := by
      rw [show (3 - 2 : ℕ) = 1 by rfl, pow_one]; exact mul_pos (by linarith) (by linarith)
    have hle : (1 + t + r) * (1 + t - r) ^ (3 - 2) ≤ (t + 2) ^ 2 - r ^ 2 - 1 / 2 := by
      rw [show (3 - 2 : ℕ) = 1 by rfl, pow_one]; linarith
    have hpos : 0 < 2 / ((t + 2) ^ 2 - r ^ 2 - 1 / 2) := div_pos zero_lt_two (hden1.trans_le hle)
    rw [heq, abs_of_pos hpos]
    exact div_le_div_of_nonneg_left zero_le_two hden1 hle
  have hrad_eq : ∀ u ρ : ℝ, 0 < u → ρ < 1 →
      jointCubicChi u ρ = radiativeMode (fun t r ↦ 2 / ((t + 2) ^ 2 - r ^ 2 - 1 / 2))
        (u / (1 - ρ)) (ρ * u / (1 - ρ)) := by
    intro u ρ _ hρ1
    have h1m : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ1.ne'
    rw [radiativeMode_apply]; dsimp [jointCubicChi]
    have hden : (u / (1 - ρ) + 2) ^ 2 - (ρ * u / (1 - ρ)) ^ 2 - 1 / 2 =
        ((1 + ρ) * u ^ 2 + 4 * u + 7 / 2 * (1 - ρ)) / (1 - ρ) := by
      field_simp [h1m]; ring
    rw [hden]; field_simp [h1m]
  have hrad_lim : ∀ u : ℝ, 0 < u →
      Tendsto (fun ρ ↦ radiativeMode (fun t r ↦ 2 / ((t + 2) ^ 2 - r ^ 2 - 1 / 2))
        (u / (1 - ρ)) (ρ * u / (1 - ρ))) (𝓝[<] 1) (𝓝 (jointCubicChi u 1)) := by
    intro u hu
    have hden1 : (1 + (1 : ℝ)) * u ^ 2 + 4 * u + 7 / 2 * (1 - 1) ≠ 0 := by positivity
    have hcont : ContinuousAt (fun ρ ↦ jointCubicChi u ρ) 1 := by
      refine ((continuousAt_const.mul continuousAt_id).mul continuousAt_const).div ?_ hden1
      exact (((continuousAt_const.add continuousAt_id).mul continuousAt_const).add
        continuousAt_const).add (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
    refine hcont.continuousWithinAt.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact hrad_eq u ρ hu hρ
  have hK₀_cd : ContDiffOn ℝ ⊤ jointCubicK0 (Icc 0 1) := by
    refine contDiffOn_const.div (contDiffOn_const.add contDiffOn_id) fun ρ hρ ↦ by linarith [hρ.1]
  have htail_wit : ∀ u ≥ (2 : ℝ), ∀ ρ ∈ Icc (0 : ℝ) 1,
      jointCubicChi u ρ = u ^ (-1 : ℝ) * originRegularProfile 0 jointCubicK0 ρ + jointCubicRem u ρ ∧
        |jointCubicRem u ρ| ≤ 12 * u ^ (-((1 : ℝ) + 1)) * ρ ^ (0 + 1) ∧
        DifferentiableAt ℝ (fun v ↦ jointCubicRem v ρ) u ∧
        |u * deriv (fun v ↦ jointCubicRem v ρ) u| ≤ 272 * u ^ (-((1 : ℝ) + 1)) * ρ ^ (0 + 1) :=
    fun _ hu _ hρ ↦ jointCubicChi_tail hu hρ
  have hprof : ∀ R > (0 : ℝ), ∀ ρ ∈ Ioc (0 : ℝ) 1,
      homotheticRadiativeProfile R 1 (originRegularProfile 0 jointCubicK0) ρ = ρ / R ∧
        homotheticRadiativeProfile R 1 (originRegularProfile 0 jointCubicK0) ρ ≠ 0 ∧
        Tendsto (localLogDecayRate (fun s ↦ jointCubicChi (homotheticRetardedU R s ρ) ρ))
          atTop (𝓝 1) := by
    intro R hR ρ hρ
    have h1p : 1 + ρ ≠ 0 := by linarith [hρ.1]
    have hP_eq :
        homotheticRadiativeProfile R 1 (originRegularProfile 0 jointCubicK0) ρ = ρ / R := by
      rw [homotheticRadiativeProfile_apply, originRegularProfile_apply, pow_one,
        Real.rpow_neg_one, Real.rpow_one]
      dsimp [jointCubicK0]; field_simp [hR.ne', h1p]
    have hP_ne :
        homotheticRadiativeProfile R 1 (originRegularProfile 0 jointCubicK0) ρ ≠ 0 := by
      rw [hP_eq]; exact (div_pos hρ.1 hR).ne'
    have hlim := (localLogDecayRate_tendsto_of_self_similar_tail (q := 1) (δ := 1) (M₁ := 12)
      (M₂ := 272) (u₀ := 2) (ℓ := 0) hR zero_lt_one zero_lt_one (by norm_num) (by norm_num)
      zero_lt_two (fun u hu ρ' hρ' ↦ ⟨(htail_wit u hu ρ' hρ').1, (htail_wit u hu ρ' hρ').2.1⟩)
      (fun u hu ρ' hρ' ↦ (htail_wit u hu ρ' hρ').2.2) hρ hP_ne).2.1
    exact ⟨hP_eq, hP_ne, hlim⟩
  have hfixed : ∀ r > (0 : ℝ),
      (fun t ↦ jointCubicChi (t - r) (r / t)) ~[atTop] fun t ↦ (2 * r) * t ^ (-2 : ℝ) := by
    intro r hr
    have hcontK : ContinuousAt jointCubicK0 0 :=
      continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
    have hK00 : jointCubicK0 0 = 2 := by norm_num [jointCubicK0]
    have hres := (fixed_radius_from_homogeneous_tail (q := 1) (δ := 1) (M₁ := 12) (u₀ := 2)
      (ℓ := 0) zero_lt_one zero_lt_two
      (fun u hu ρ' hρ' ↦ ⟨(htail_wit u hu ρ' hρ').1, (htail_wit u hu ρ' hρ').2.1⟩)
      hr hcontK (by rw [hK00]; norm_num)).1
    have heq :
        (fun t : ℝ ↦ r ^ (0 + 1) * jointCubicK0 0 * t ^ (-((1 : ℝ) + ((0 : ℕ) : ℝ) + 1))) =
          fun t ↦ (2 * r) * t ^ (-2 : ℝ) := funext fun t ↦ by
      rw [hK00, zero_add, pow_one, Nat.cast_zero, add_zero, mul_comm r 2,
        show -((1 : ℝ) + 1) = (-2 : ℝ) by norm_num]
    rw [← heq]; exact hres
  exact ⟨jointCubicPhi, jointCubicChi, jointCubicRem, jointCubicK0, fun _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ ↦ rfl, hU_open, hSU, hsolU, hsolS, hszpak, hrad_eq, hrad_lim, hK₀_cd, htail_wit,
    hprof, hfixed⟩

end Papers.arxiv_2608_08863
