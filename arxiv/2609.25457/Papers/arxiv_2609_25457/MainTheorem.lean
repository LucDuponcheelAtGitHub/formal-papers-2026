module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, "Density of large
   holes among power-free lattice points", arXiv:2609.25457 (v2),
   https://arxiv.org/abs/2609.25457v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25457.Constants
public import Papers.arxiv_2609_25457.RepresentativeDensity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2609_25457.Capacity
import Papers.arxiv_2609_25457.ConstantSigns
import Papers.arxiv_2609_25457.DensityBounds
import Papers.arxiv_2609_25457.Survivors

/-!
# Main Asymptotic Theorem and Fixed-Norm Corollaries

Formalizes the main fixed-dimension asymptotic theorem (`thm:main`), its planar visible-point
corollaries (`cor:fixed-norms`), and the asymptotic log-ratio remark (`rem:three-statistics`) from
Francesco Cellarosi, *Density of large holes among power-free lattice points*
(`arXiv:2609.25457v2`, `power_free_lattice_holes_v56.tex`), under
standard Lean axioms.

## Main declarations

- `hasLatDensity_three_statistics`: existence of the three lattice densities $\lambda_{d,r,q}(R)$,
  $\kappa_{d,r,q}(R)$, and $\eta_{d,r,q}(R)$ for $dr > 1$.
- `exists_main_cell`: cell-count asymptotic (`thm:main`, `eq:main-cell`) uniformly for
  $1 \le q \le \infty$ and $\xi \in \{\lambda, \kappa, \eta\}$.
- `exists_main_radius`, `exists_main_radius_div`: radius-expansion asymptotic (`thm:main`,
  `eq:main-radius-step-1`–`eq:main-radius`) and its normalized form divided by $a_{d,r,q} R^d$.
- `aConst_two_one_one`, `aConst_two_one_two`, `aConst_two_one_top`: explicit planar visible-point
  prefactors $12/\pi^2$, $6/\pi$, and $24/\pi^2$ (`eq:cor-visible-a-values`).
- `exists_cor_fixed_norms_diamond`, `exists_cor_fixed_norms_disc`, `exists_cor_fixed_norms_box`,
  `exists_cor_fixed_norms`: fixed-norm visible planar lattice hole asymptotics (`cor:fixed-norms`,
  `eq:visible-diamond-linear`–`eq:visible-box-next`).
- `exists_log_deepDensity_div_repDensity_bound`: uniform log-ratio bound
  $0 \le \log(\eta_{d,r,q}(R)/\lambda_{d,r,q}(R)) = O_{d,r}(\mathcal{R}(N_{d,q}(R)))$
  (`rem:three-statistics`).

## Source correspondence

`power_free_lattice_holes_v56.tex`:
- `\label{thm:main}` (`\label{eq:main-cell}`, lines 337–379 and 3159–3302):
  `hasLatDensity_three_statistics`,
  `exists_main_cell`, `exists_main_radius`, `exists_main_radius_div`.
- `\label{cor:fixed-norms}` (`\label{eq:visible-diamond-linear}`–`\label{eq:visible-box-next}`,
  lines 381–441 and 3304–3328): `aConst_two_one_one`, `aConst_two_one_two`, `aConst_two_one_top`,
  `exists_cor_fixed_norms_diamond`, `exists_cor_fixed_norms_disc`, `exists_cor_fixed_norms_box`,
  `exists_cor_fixed_norms`.
- `\label{rem:three-statistics}` (lines 457–471): `exists_log_deepDensity_div_repDensity_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25457

open Filter
open scoped ENNReal

/-! ### Existence and cell-count form of the main theorem -/

section CellCountForm

/-- Existence of the three lattice densities $\lambda_{d,r,q}(R)$, $\kappa_{d,r,q}(R)$, and
$\eta_{d,r,q}(R)$ for all integers $d, r$ with $dr > 1$, all $q \in [1, \infty]$, and all
$R \in \mathbb{R}$. -/
theorem hasLatDensity_three_statistics {d r : ℕ} (hdr : 1 < d * r) (q : ℝ≥0∞) (R : ℝ) :
    HasLatDensity d (repSet d r q R) (repDensity d r q R) ∧
      HasLatDensity d (deepRepSet d r q R) (deepRepDensity d r q R) ∧
      HasLatDensity d (deepSet d r q R) (deepDensity d r q R) :=
  ⟨repDensity_eq_modelProb hdr ▸ hasLatDensity_repSet hdr,
    deepRepDensity_eq_modelProb hdr ▸ hasLatDensity_deepRepSet hdr,
    deepDensity_eq_modelProb hdr ▸ hasLatDensity_deepSet hdr⟩

/-- Cell-count form of the main theorem: for fixed
integers $d, r \ge 1$ with $s = dr > 1$, there exist $R_0 \ge 3$ and $C > 0$ such that for every
$R \ge R_0$ and $1 \le q \le \infty$, all three densities $\lambda_{d,r,q}(R)$,
$\kappa_{d,r,q}(R)$, $\eta_{d,r,q}(R)$ are positive and each $\xi \in \{\lambda, \kappa, \eta\}$
satisfies $|-\log \xi - \Psi_s(K^0_{d,r,q}(R))| \le C \mathcal{R}(N_{d,q}(R))$. -/
theorem exists_main_cell {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hdr : 1 < d * r) :
    ∃ R₀ : ℝ, 3 ≤ R₀ ∧ ∃ C > 0, ∀ {R : ℝ}, R₀ ≤ R → ∀ {q : ℝ≥0∞}, 1 ≤ q →
      0 < repDensity d r q R ∧
      0 < deepRepDensity d r q R ∧
      0 < deepDensity d r q R ∧
      ∀ ξ ∈ ({repDensity d r q R, deepRepDensity d r q R, deepDensity d r q R} : Set ℝ),
        |-Real.log ξ - Psi ((d * r : ℕ) : ℝ) (K0Const d r q R)| ≤
          C * errScale (windowCount d q R : ℝ) := by
  obtain ⟨C_up, hC_up, R₁, hR₁, hup⟩ := exists_centre_upper hd hr hdr
  obtain ⟨R₄, _hR₄, C_low, hC_low, hlow⟩ := exists_representative_lower hd hr hdr
  refine ⟨max R₁ R₄, hR₁.trans (le_max_left _ _), max C_up C_low,
    lt_of_lt_of_le hC_up (le_max_left _ _), fun {R} hR {q} hq ↦ ?_⟩
  have hR₁_le : R₁ ≤ R := (le_max_left _ _).trans hR
  have hR₄_le : R₄ ≤ R := (le_max_right _ _).trans hR
  have hR0 : 0 ≤ R := by linarith only [hR₁, hR₁_le]
  have hup_R := hup hR₁_le hq
  obtain ⟨hrep_pos, hlow_R⟩ := hlow hR₄_le hq
  have hrep_le_deepRep := repDensity_le_deepRepDensity_of_lt hdr hq hR0
  have hdeepRep_le_deep := deepRepDensity_le_deepDensity_of_lt hdr (q := q) (R := R)
  have hdeepRep_pos : 0 < deepRepDensity d r q R := hrep_pos.trans_le hrep_le_deepRep
  have hdeep_pos : 0 < deepDensity d r q R := hdeepRep_pos.trans_le hdeepRep_le_deep
  have hlog_le₁ : -Real.log (deepDensity d r q R) ≤ -Real.log (deepRepDensity d r q R) :=
    neg_le_neg (Real.log_le_log hdeepRep_pos hdeepRep_le_deep)
  have hlog_le₂ : -Real.log (deepRepDensity d r q R) ≤ -Real.log (repDensity d r q R) :=
    neg_le_neg (Real.log_le_log hrep_pos hrep_le_deepRep)
  have herr_nn : 0 ≤ errScale (windowCount d q R : ℝ) := by
    rw [errScale_def]
    positivity
  have hC_up_le : C_up * errScale (windowCount d q R : ℝ) ≤
      max C_up C_low * errScale (windowCount d q R : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) herr_nn
  have hC_low_le : C_low * errScale (windowCount d q R : ℝ) ≤
      max C_up C_low * errScale (windowCount d q R : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) herr_nn
  refine ⟨hrep_pos, hdeepRep_pos, hdeep_pos, fun ξ hξ ↦ ?_⟩
  rw [abs_le]
  rcases hξ with rfl | rfl | rfl <;> constructor <;>
    linarith only [hup_R, hlow_R, hlog_le₁, hlog_le₂, hC_up_le, hC_low_le]

end CellCountForm

/-! ### Radius expansion helpers and proof of the radius form -/

section RadiusExpansion

private lemma aConst_uniform_bounds {d r : ℕ} (hdr : 1 < d * r) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    (2 : ℝ) ^ d / (2 * (d.factorial : ℝ)) ≤ aConst d r q ∧
      aConst d r q ≤ (2 : ℝ) ^ d := by
  have hs2 : (2 : ℝ) ≤ ((d * r : ℕ) : ℝ) := by exact_mod_cast hdr
  have hz1 : 1 < zetaReal ((d * r : ℕ) : ℝ) := one_lt_zetaReal (by linarith)
  have hz2 : zetaReal ((d * r : ℕ) : ℝ) < 2 := zetaReal_lt_two hs2
  have hz_pos : 0 < zetaReal ((d * r : ℕ) : ℝ) := by linarith
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  rw [aConst_def]
  constructor
  · calc (2 : ℝ) ^ d / (2 * (d.factorial : ℝ))
        = ((2 : ℝ) ^ d / (d.factorial : ℝ)) / 2 := by ring
      _ ≤ unitBallVol d q / zetaReal ((d * r : ℕ) : ℝ) :=
          div_le_div₀ (unitBallVol_pos d q).le (two_pow_div_factorial_le_unitBallVol d hq)
            hz_pos hz2.le
  · calc unitBallVol d q / zetaReal ((d * r : ℕ) : ℝ)
        ≤ unitBallVol d q := div_le_self (unitBallVol_pos d q).le hz1.le
      _ ≤ (2 : ℝ) ^ d := unitBallVol_le_two_pow d hq

private lemma abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have h1u_ge : (1 / 2 : ℝ) ≤ 1 + u := by linarith [(abs_le.mp hu).1]
  have h1u_pos : 0 < 1 + u := by linarith
  have hub : Real.log (1 + u) - u ≤ 2 * u ^ 2 := by
    have hlog := Real.log_le_sub_one_of_pos h1u_pos
    nlinarith only [hlog, sq_nonneg u]
  have hlb : -(2 * u ^ 2) ≤ Real.log (1 + u) - u := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
    rw [Real.log_inv] at hinv
    have h1 : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by field_simp [h1u_pos.ne']; ring
    have h2 : u - u / (1 + u) = u ^ 2 / (1 + u) := by field_simp [h1u_pos.ne']; ring
    have h3 : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 := by
      calc u ^ 2 / (1 + u) ≤ u ^ 2 / (1 / 2) :=
            div_le_div_of_nonneg_left (sq_nonneg u) (by norm_num) h1u_ge
        _ = 2 * u ^ 2 := by ring
    linarith only [hinv, h1, h2, h3]
  exact abs_le.mpr ⟨hlb, hub⟩

private lemma exists_log_cube_le_mul (c : ℝ) (hc : 0 < c) :
    ∃ R_c : ℝ, 3 ≤ R_c ∧ ∀ {R : ℝ}, R_c ≤ R → (Real.log R) ^ 3 ≤ c * R := by
  have ho := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)
  have hev : ∀ᶠ R : ℝ in atTop, (Real.log R) ^ 3 ≤ c * R := by
    have hε : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc _
    filter_upwards [ho.bound hε, eventually_ge_atTop (1 : ℝ)] with R hR hR1
    have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg hR1
    have hrpow_nn : 0 ≤ R ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrpow_nn] at hR
    calc (Real.log R) ^ 3
        ≤ (c ^ (1 / 3 : ℝ) * R ^ (1 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ hlog_nn hR 3
      _ = (c ^ (1 / 3 : ℝ)) ^ 3 * (R ^ (1 / 3 : ℝ)) ^ 3 := mul_pow _ _ 3
      _ = (c ^ (1 / 3 : ℝ)) ^ ((3 : ℕ) : ℝ) * (R ^ (1 / 3 : ℝ)) ^ ((3 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast, Real.rpow_natCast]
      _ = c ^ ((1 / 3 : ℝ) * (3 : ℕ)) * R ^ ((1 / 3 : ℝ) * (3 : ℕ)) := by
          rw [← Real.rpow_mul hc.le, ← Real.rpow_mul (by linarith)]
      _ = c * R := by norm_num
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hev
  exact ⟨max 3 R₀, le_max_left _ _, fun {R} hR ↦ hR₀ R ((le_max_right _ _).trans hR)⟩

private lemma psi_at_aConst_mul_pow_identity {d r : ℕ} (hd : 1 ≤ d) (hdr : 1 < d * r)
    (q : ℝ≥0∞) {R : ℝ} (hR_pos : 0 < R) (hlogR_pos : 0 < Real.log R)
    (hlogX_pos : 0 < Real.log (aConst d r q * R ^ d)) :
    let s : ℝ := ((d * r : ℕ) : ℝ);
    let a : ℝ := aConst d r q;
    let X : ℝ := a * R ^ d;
    let u : ℝ := Real.log a / ((d : ℝ) * Real.log R);
    let e₁ : ℝ := Real.log (1 + u) - u;
    let e₂ : ℝ := (Real.log X)⁻¹ - ((d : ℝ) * Real.log R)⁻¹;
    let e₃ : ℝ := u + e₁;
    let L_main : ℝ := Real.log (Real.log R) + Real.log (d : ℝ) -
      Real.log (Iconst s) - 1 - bconst s;
    Psi s X / X -
      ((d : ℝ) * (s - 1) * Real.log R + s * Real.log (Real.log R) - UpsilonConst d r q +
        (r : ℝ) * (Real.log (Real.log R) / Real.log R) - LambdaConst d r q / Real.log R) =
      s * e₁ + s * e₂ * L_main + (s / Real.log X) * e₃ := by
  dsimp only
  set s : ℝ := ((d * r : ℕ) : ℝ)
  set a : ℝ := aConst d r q
  set X : ℝ := a * R ^ d
  set u : ℝ := Real.log a / ((d : ℝ) * Real.log R)
  set e₁ : ℝ := Real.log (1 + u) - u
  set e₂ : ℝ := (Real.log X)⁻¹ - ((d : ℝ) * Real.log R)⁻¹
  set e₃ : ℝ := u + e₁
  set L_main : ℝ := Real.log (Real.log R) + Real.log (d : ℝ) -
    Real.log (Iconst s) - 1 - bconst s
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hs_eq : s = (d : ℝ) * (r : ℝ) := by dsimp only [s]; push_cast; rfl
  have ha_pos : 0 < a := aConst_pos hdr q
  have hX_pos : 0 < X := mul_pos ha_pos (pow_pos hR_pos d)
  have hdlogR_pos : 0 < (d : ℝ) * Real.log R := mul_pos hd_pos hlogR_pos
  have hlogX_eq : Real.log X = (d : ℝ) * Real.log R + Real.log a := by
    dsimp only [X]
    rw [Real.log_mul ha_pos.ne' (pow_pos hR_pos d).ne', Real.log_pow]; ring
  have hlogX_fac : Real.log X = ((d : ℝ) * Real.log R) * (1 + u) := by
    rw [hlogX_eq]; dsimp only [u]; field_simp [hdlogR_pos.ne']
  have h1u_pos : 0 < 1 + u := by
    by_contra hle
    push Not at hle
    have : Real.log X ≤ 0 := by
      rw [hlogX_fac]; exact mul_nonpos_of_nonneg_of_nonpos hdlogR_pos.le hle
    linarith only [hlogX_pos, this]
  have hloglogX_e : Real.log (Real.log X) =
      Real.log (Real.log R) + Real.log (d : ℝ) + u + e₁ := by
    rw [hlogX_fac, Real.log_mul hdlogR_pos.ne' h1u_pos.ne',
      Real.log_mul hd_pos.ne' hlogR_pos.ne']
    dsimp only [e₁]; ring
  have hdivX : Psi s X / X =
      (s - 1) * Real.log X + s * Real.log (Real.log X) - betaconst s +
        (s / Real.log X) * (Real.log (Real.log X) - Real.log (Iconst s) - 1 - bconst s) := by
    rw [Psi_def, Phi_def]
    field_simp [hX_pos.ne', hlogX_pos.ne']
  have hcorr_arg : Real.log (Real.log X) - Real.log (Iconst s) - 1 - bconst s = L_main + e₃ := by
    rw [hloglogX_e]; dsimp only [L_main, e₃]; ring
  have hinv_X : (Real.log X)⁻¹ = ((d : ℝ) * Real.log R)⁻¹ + e₂ := by
    dsimp only [e₂]; ring
  have hcorr_split : (s / Real.log X) * (L_main + e₃) =
      (r : ℝ) * (L_main / Real.log R) + s * e₂ * L_main + (s / Real.log X) * e₃ := by
    have hsd : s * ((d : ℝ) * Real.log R)⁻¹ = (r : ℝ) / Real.log R := by
      rw [hs_eq]; field_simp [hd_pos.ne', hlogR_pos.ne']
    calc (s / Real.log X) * (L_main + e₃)
        = (s * (Real.log X)⁻¹) * L_main + (s / Real.log X) * e₃ := by ring
      _ = (s * (((d : ℝ) * Real.log R)⁻¹ + e₂)) * L_main + (s / Real.log X) * e₃ := by rw [hinv_X]
      _ = (s * ((d : ℝ) * Real.log R)⁻¹) * L_main + s * e₂ * L_main +
            (s / Real.log X) * e₃ := by ring
      _ = ((r : ℝ) / Real.log R) * L_main + s * e₂ * L_main + (s / Real.log X) * e₃ := by rw [hsd]
      _ = (r : ℝ) * (L_main / Real.log R) + s * e₂ * L_main + (s / Real.log X) * e₃ := by ring
  have hsu : s * u = (r : ℝ) * (Real.log a / Real.log R) := by
    dsimp only [u]; rw [hs_eq]; field_simp [hd_pos.ne', hlogR_pos.ne']
  have hUps := UpsilonConst_eq_beta_sub hdr q
  have hLam := LambdaConst_eq_r_mul_sub hdr q
  change UpsilonConst d r q = betaconst s - (s - 1) * Real.log a - s * Real.log (d : ℝ) at hUps
  change LambdaConst d r q = (r : ℝ) * (1 + bconst s + Real.log (Iconst s) -
    Real.log (d : ℝ) - Real.log a) at hLam
  rw [hdivX, hcorr_arg, hcorr_split, hloglogX_e, hlogX_eq, hUps, hLam]
  have hlin : (s - 1) * ((d : ℝ) * Real.log R + Real.log a) +
      s * (Real.log (Real.log R) + Real.log (d : ℝ) + u + e₁) - betaconst s =
      (d : ℝ) * (s - 1) * Real.log R + s * Real.log (Real.log R) -
        (betaconst s - (s - 1) * Real.log a - s * Real.log (d : ℝ)) +
        (r : ℝ) * (Real.log a / Real.log R) + s * e₁ := by
    linarith only [hsu]
  have hsub : (r : ℝ) * (Real.log a / Real.log R) + (r : ℝ) * (L_main / Real.log R) =
      (r : ℝ) * (Real.log (Real.log R) / Real.log R) -
        (r : ℝ) * (1 + bconst s + Real.log (Iconst s) - Real.log (d : ℝ) - Real.log a) /
          Real.log R := by
    dsimp only [L_main]; ring
  linarith only [hlin, hsub]

private lemma psi_at_aConst_mul_pow_expansion {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hdr : 1 < d * r) {A_log : ℝ} (hA : 1 ≤ A_log) {q : ℝ≥0∞} {R : ℝ} (hR3 : 3 ≤ R)
    (hlogR_ge : max (2 * A_log) (Real.exp 1) ≤ Real.log R)
    (hloga : |Real.log (aConst d r q)| ≤ A_log) :
    let s : ℝ := ((d * r : ℕ) : ℝ);
    let a : ℝ := aConst d r q;
    let X : ℝ := a * R ^ d;
    let C_exp : ℝ := 2 * s * A_log ^ 2 +
      2 * s * A_log * (2 + Real.log (d : ℝ) + |Real.log (Iconst s)| + |bconst s|) +
      2 * (r : ℝ) * (A_log + 2 * A_log ^ 2);
    |Psi s X / X -
      ((d : ℝ) * (s - 1) * Real.log R + s * Real.log (Real.log R) - UpsilonConst d r q +
        (r : ℝ) * (Real.log (Real.log R) / Real.log R) - LambdaConst d r q / Real.log R)| ≤
      C_exp * ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2) := by
  dsimp only
  set s : ℝ := ((d * r : ℕ) : ℝ)
  set a : ℝ := aConst d r q
  set X : ℝ := a * R ^ d
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hs_eq : s = (d : ℝ) * (r : ℝ) := by dsimp only [s]; push_cast; rfl
  have hs_pos : 0 < s := by positivity
  have ha_pos : 0 < a := aConst_pos hdr q
  have hR_pos : 0 < R := by linarith only [hR3]
  have hlogR_A : 2 * A_log ≤ Real.log R := (le_max_left _ _).trans hlogR_ge
  have hlogR_e : Real.exp 1 ≤ Real.log R := (le_max_right _ _).trans hlogR_ge
  have hlogR_pos : 0 < Real.log R := (Real.exp_pos 1).trans_le hlogR_e
  have hlogR_ge1 : 1 ≤ Real.log R := by linarith only [hlogR_e, Real.add_one_le_exp (1 : ℝ)]
  have hloglogR_ge1 : 1 ≤ Real.log (Real.log R) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hlogR_e
  have hloglogR_sq : 1 ≤ (Real.log (Real.log R)) ^ 2 := by nlinarith only [hloglogR_ge1]
  have hloglogR_le_sq : Real.log (Real.log R) ≤ (Real.log (Real.log R)) ^ 2 := by
    nlinarith only [hloglogR_ge1]
  have hdlogR_pos : 0 < (d : ℝ) * Real.log R := mul_pos hd_pos hlogR_pos
  set u : ℝ := Real.log a / ((d : ℝ) * Real.log R)
  have hu_abs : |u| ≤ A_log / Real.log R := by
    rw [abs_div, abs_of_pos hdlogR_pos]
    calc |Real.log a| / ((d : ℝ) * Real.log R)
        ≤ A_log / (1 * Real.log R) :=
          div_le_div₀ (by positivity) hloga (by positivity) (by nlinarith only [hd1, hlogR_pos])
      _ = A_log / Real.log R := by rw [one_mul]
  have hu_half : |u| ≤ 1 / 2 := by
    have : A_log / Real.log R ≤ 1 / 2 := by rw [div_le_iff₀ hlogR_pos]; linarith only [hlogR_A]
    exact hu_abs.trans this
  have h1u_ge : (1 / 2 : ℝ) ≤ 1 + u := by linarith only [(abs_le.mp hu_half).1]
  have h1u_pos : 0 < 1 + u := by linarith only [h1u_ge]
  have hlogX_eq : Real.log X = (d : ℝ) * Real.log R + Real.log a := by
    dsimp only [X]
    rw [Real.log_mul ha_pos.ne' (pow_pos hR_pos d).ne', Real.log_pow]; ring
  have hlogX_fac : Real.log X = ((d : ℝ) * Real.log R) * (1 + u) := by
    rw [hlogX_eq]; dsimp only [u]; field_simp [hdlogR_pos.ne']
  have hlogX_ge : (d : ℝ) * Real.log R / 2 ≤ Real.log X := by
    rw [hlogX_fac]; nlinarith only [hdlogR_pos, h1u_ge]
  have hlogX_pos : 0 < Real.log X := by linarith only [hlogX_ge, hdlogR_pos]
  set e₁ : ℝ := Real.log (1 + u) - u
  set e₂ : ℝ := (Real.log X)⁻¹ - ((d : ℝ) * Real.log R)⁻¹
  set e₃ : ℝ := u + e₁
  set L_main : ℝ := Real.log (Real.log R) + Real.log (d : ℝ) -
    Real.log (Iconst s) - 1 - bconst s
  have he₁_bound : |e₁| ≤ 2 * A_log ^ 2 / (Real.log R) ^ 2 := by
    have h1 := abs_log_one_add_sub_le hu_half
    have h2 : u ^ 2 ≤ (A_log / Real.log R) ^ 2 := by
      rw [← sq_abs u]
      exact pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
    calc |e₁| ≤ 2 * u ^ 2 := h1
      _ ≤ 2 * (A_log / Real.log R) ^ 2 := by linarith only [h2]
      _ = 2 * A_log ^ 2 / (Real.log R) ^ 2 := by ring
  have he₂_eq : e₂ = -u / ((d : ℝ) * Real.log R * (1 + u)) := by
    dsimp only [e₂]
    rw [hlogX_fac]
    field_simp [hdlogR_pos.ne', h1u_pos.ne']
    ring
  have he₂_bound : |e₂| ≤ 2 * A_log / (Real.log R) ^ 2 := by
    rw [he₂_eq, abs_div, abs_neg, abs_of_pos (mul_pos hdlogR_pos h1u_pos)]
    have hden_ge : Real.log R / 2 ≤ (d : ℝ) * Real.log R * (1 + u) := by
      have : Real.log R ≤ (d : ℝ) * Real.log R := by nlinarith only [hd1, hlogR_pos]
      nlinarith only [this, h1u_ge, hlogR_pos]
    calc |u| / ((d : ℝ) * Real.log R * (1 + u))
        ≤ (A_log / Real.log R) / (Real.log R / 2) :=
          div_le_div₀ (by positivity) hu_abs (by positivity) hden_ge
      _ = 2 * A_log / (Real.log R) ^ 2 := by field_simp [hlogR_pos.ne']
  have he₃_bound : |e₃| ≤ (A_log + 2 * A_log ^ 2) / Real.log R := by
    have htri : |e₃| ≤ |u| + |e₁| := abs_add_le u e₁
    have hsq : Real.log R ≤ (Real.log R) ^ 2 := by nlinarith only [hlogR_ge1]
    have he₁_div : 2 * A_log ^ 2 / (Real.log R) ^ 2 ≤ 2 * A_log ^ 2 / Real.log R :=
      div_le_div_of_nonneg_left (by positivity) hlogR_pos hsq
    calc |e₃| ≤ |u| + |e₁| := htri
      _ ≤ A_log / Real.log R + 2 * A_log ^ 2 / Real.log R :=
          by linarith only [hu_abs, he₁_bound, he₁_div]
      _ = (A_log + 2 * A_log ^ 2) / Real.log R := by ring
  have hL_main_bound : |L_main| ≤
      (2 + Real.log (d : ℝ) + |Real.log (Iconst s)| + |bconst s|) * Real.log (Real.log R) := by
    have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd1
    have htri : |L_main| ≤ Real.log (Real.log R) + Real.log (d : ℝ) +
        |Real.log (Iconst s)| + 1 + |bconst s| := by
      dsimp only [L_main]
      have h1 := abs_sub (Real.log (Real.log R) + Real.log (d : ℝ) -
        Real.log (Iconst s) - 1) (bconst s)
      have h2 := abs_sub (Real.log (Real.log R) + Real.log (d : ℝ) - Real.log (Iconst s)) 1
      have h3 := abs_sub (Real.log (Real.log R) + Real.log (d : ℝ)) (Real.log (Iconst s))
      have h4 : |Real.log (Real.log R) + Real.log (d : ℝ)| =
          Real.log (Real.log R) + Real.log (d : ℝ) :=
        abs_of_nonneg (by linarith only [hloglogR_ge1, hlogd_nn])
      rw [abs_one] at h2
      linarith only [h1, h2, h3, h4]
    have hconst_nn : 0 ≤ 1 + Real.log (d : ℝ) + |Real.log (Iconst s)| + |bconst s| := by
      positivity
    nlinarith only [htri, hconst_nn, hloglogR_ge1]
  have hident := psi_at_aConst_mul_pow_identity hd hdr q hR_pos hlogR_pos hlogX_pos
  dsimp only at hident
  rw [hident]
  have hterm1 : |s * e₁| ≤ (2 * s * A_log ^ 2) *
      ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2) := by
    rw [abs_mul, abs_of_pos hs_pos]
    calc s * |e₁| ≤ s * (2 * A_log ^ 2 / (Real.log R) ^ 2) :=
          mul_le_mul_of_nonneg_left he₁_bound hs_pos.le
      _ = (2 * s * A_log ^ 2) * (1 / (Real.log R) ^ 2) := by ring
      _ ≤ (2 * s * A_log ^ 2) * ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hloglogR_sq (sq_nonneg _)) (by positivity)
  have hterm2 : |s * e₂ * L_main| ≤
      (2 * s * A_log * (2 + Real.log (d : ℝ) + |Real.log (Iconst s)| + |bconst s|)) *
        ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_pos hs_pos]
    have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd1
    have hM_nn : 0 ≤ 2 + Real.log (d : ℝ) + |Real.log (Iconst s)| + |bconst s| := by positivity
    calc s * |e₂| * |L_main|
        ≤ s * (2 * A_log / (Real.log R) ^ 2) *
            ((2 + Real.log (d : ℝ) + |Real.log (Iconst s)| + |bconst s|) *
              Real.log (Real.log R)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left he₂_bound hs_pos.le) hL_main_bound
            (abs_nonneg _) (by positivity)
      _ = (2 * s * A_log * (2 + Real.log (d : ℝ) + |Real.log (Iconst s)| + |bconst s|)) *
            (Real.log (Real.log R) / (Real.log R) ^ 2) := by ring
      _ ≤ (2 * s * A_log * (2 + Real.log (d : ℝ) + |Real.log (Iconst s)| + |bconst s|)) *
            ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hloglogR_le_sq (sq_nonneg _)) (by positivity)
  have hterm3 : |(s / Real.log X) * e₃| ≤
      (2 * (r : ℝ) * (A_log + 2 * A_log ^ 2)) *
        ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2) := by
    rw [abs_mul, abs_of_pos (div_pos hs_pos hlogX_pos)]
    have hs_div : s / Real.log X ≤ 2 * (r : ℝ) / Real.log R := by
      calc s / Real.log X ≤ s / ((d : ℝ) * Real.log R / 2) :=
            div_le_div_of_nonneg_left hs_pos.le (by positivity) hlogX_ge
        _ = 2 * (r : ℝ) / Real.log R := by rw [hs_eq]; field_simp [hd_pos.ne', hlogR_pos.ne']
    calc (s / Real.log X) * |e₃|
        ≤ (2 * (r : ℝ) / Real.log R) * ((A_log + 2 * A_log ^ 2) / Real.log R) :=
          mul_le_mul hs_div he₃_bound (abs_nonneg _) (by positivity)
      _ = (2 * (r : ℝ) * (A_log + 2 * A_log ^ 2)) * (1 / (Real.log R) ^ 2) := by ring
      _ ≤ (2 * (r : ℝ) * (A_log + 2 * A_log ^ 2)) *
            ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hloglogR_sq (sq_nonneg _)) (by positivity)
  have htri1 := abs_add_le (s * e₁ + s * e₂ * L_main) ((s / Real.log X) * e₃)
  have htri2 := abs_add_le (s * e₁) (s * e₂ * L_main)
  linarith only [htri1, htri2, hterm1, hterm2, hterm3]

/-- Radius-expansion form of the main theorem: for fixed integers $d, r \ge 1$ with $s = dr >
1$, there exist
$R_0 \ge 3$ and $C > 0$ such that for all $R \ge R_0$, all $1 \le q \le \infty$, and every
$\xi \in \{\lambda_{d,r,q}(R), \kappa_{d,r,q}(R), \eta_{d,r,q}(R)\}$, the densities are positive
and $-\log \xi$ satisfies the five-term radius expansion up to
$C a_{d,r,q} R^d (\log\log R)^2 / (\log R)^2$. -/
theorem exists_main_radius {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hdr : 1 < d * r) :
    ∃ R₀ : ℝ, 3 ≤ R₀ ∧ ∃ C > 0, ∀ {R : ℝ}, R₀ ≤ R → ∀ {q : ℝ≥0∞}, 1 ≤ q →
      0 < repDensity d r q R ∧
      0 < deepRepDensity d r q R ∧
      0 < deepDensity d r q R ∧
      ∀ ξ ∈ ({repDensity d r q R, deepRepDensity d r q R, deepDensity d r q R} : Set ℝ),
        let s : ℝ := ((d * r : ℕ) : ℝ)
        |-Real.log ξ - aConst d r q * R ^ d *
          ((d : ℝ) * (s - 1) * Real.log R + s * Real.log (Real.log R) - UpsilonConst d r q +
            (r : ℝ) * (Real.log (Real.log R) / Real.log R) - LambdaConst d r q / Real.log R)| ≤
          C * aConst d r q * R ^ d * ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2) := by
  have hs2 : 2 ≤ d * r := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hs_pos : (0 : ℝ) < ((d * r : ℕ) : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  obtain ⟨R_cell, hR_cell, C_cell, hC_cell, hcell⟩ := exists_main_cell hd hr hdr
  obtain ⟨R_win, _c_d, C_d, hR_win, _, hC_d, hwin⟩ := exists_windowCount_asymp hd
  obtain ⟨C_lat, hC_lat, hlat⟩ := exists_abs_windowCount_sub_le hd
  obtain ⟨C_psi, hC_psi, hPsi_stab⟩ := exists_abs_Psi_add_sub_Psi_le hs2
  let a_min : ℝ := (2 : ℝ) ^ d / (2 * (d.factorial : ℝ))
  let a_max : ℝ := (2 : ℝ) ^ d
  have ha_min_pos : 0 < a_min := by positivity
  have ha_max_pos : 0 < a_max := by positivity
  let A_log : ℝ := max |Real.log a_min| |Real.log a_max| + 1
  have hA_ge1 : 1 ≤ A_log := by
    have h0 : 0 ≤ max |Real.log a_min| |Real.log a_max| :=
      (abs_nonneg _).trans (le_max_left _ _)
    dsimp only [A_log]
    linarith only [h0]
  obtain ⟨R_cub, hR_cub, hcub⟩ := exists_log_cube_le_mul a_min ha_min_pos
  let s : ℝ := ((d * r : ℕ) : ℝ)
  let C_exp : ℝ := 2 * s * A_log ^ 2 +
    2 * s * A_log * (2 + Real.log (d : ℝ) + |Real.log (Iconst s)| + |bconst s|) +
    2 * (r : ℝ) * (A_log + 2 * A_log ^ 2)
  let C_tot : ℝ := C_cell * (4 * C_d / a_min) + C_psi * C_lat * ((d : ℝ) + 1) + C_exp
  let R₀ : ℝ := max (max (max R_cell R_win) R_cub)
    (max (Real.exp (max (max (2 * A_log) (Real.exp 1)) (3 * (d : ℝ))))
      (max (3 / a_min) (2 * C_lat / a_min)))
  have hR₀_ge3 : 3 ≤ R₀ :=
    hR_cell.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hC_tot_pos : 0 < C_tot := by
    have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
    have hC_exp_pos : 0 < C_exp := by positivity
    positivity
  refine ⟨R₀, hR₀_ge3, C_tot, hC_tot_pos, fun {R} hR {q} hq ↦ ?_⟩
  have hR_cell_le : R_cell ≤ R :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hR
  have hR_win_le : R_win ≤ R :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hR
  have hR_cub_le : R_cub ≤ R :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hR_exp_le : Real.exp (max (max (2 * A_log) (Real.exp 1)) (3 * (d : ℝ))) ≤ R :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hR_3a : 3 / a_min ≤ R :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hR
  have hR_2C : 2 * C_lat / a_min ≤ R :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hR
  have hR3 : 3 ≤ R := hR₀_ge3.trans hR
  have hR_pos : 0 < R := by linarith only [hR3]
  have hR_ge1 : 1 ≤ R := by linarith only [hR3]
  have hlogR_all : max (max (2 * A_log) (Real.exp 1)) (3 * (d : ℝ)) ≤ Real.log R := by
    rw [← Real.log_exp (max (max (2 * A_log) (Real.exp 1)) (3 * (d : ℝ)))]
    exact Real.log_le_log (Real.exp_pos _) hR_exp_le
  have hlogR_ge : max (2 * A_log) (Real.exp 1) ≤ Real.log R :=
    (le_max_left _ _).trans hlogR_all
  have hlogR_3d : 3 * (d : ℝ) ≤ Real.log R := (le_max_right _ _).trans hlogR_all
  have hlogR_e : Real.exp 1 ≤ Real.log R := (le_max_right _ _).trans hlogR_ge
  have hlogR_A : 2 * A_log ≤ Real.log R := (le_max_left _ _).trans hlogR_ge
  have hlogR_pos : 0 < Real.log R := (Real.exp_pos 1).trans_le hlogR_e
  have hloglogR_ge1 : 1 ≤ Real.log (Real.log R) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hlogR_e
  obtain ⟨ha_lo, ha_hi⟩ := aConst_uniform_bounds hdr hq
  set a : ℝ := aConst d r q
  set X : ℝ := a * R ^ d
  have ha_pos : 0 < a := aConst_pos hdr q
  have hX_pos : 0 < X := mul_pos ha_pos (pow_pos hR_pos d)
  have hloga_bound : |Real.log a| ≤ A_log := by
    have h1 : Real.log a_min ≤ Real.log a := Real.log_le_log ha_min_pos ha_lo
    have h2 : Real.log a ≤ Real.log a_max := Real.log_le_log ha_pos ha_hi
    rw [abs_le]
    have hlo' : -|Real.log a_min| ≤ Real.log a_min := neg_abs_le _
    have hhi' : Real.log a_max ≤ |Real.log a_max| := le_abs_self _
    have hm1 : |Real.log a_min| ≤ max |Real.log a_min| |Real.log a_max| := le_max_left _ _
    have hm2 : |Real.log a_max| ≤ max |Real.log a_min| |Real.log a_max| := le_max_right _ _
    dsimp only [A_log]
    constructor <;> linarith only [h1, h2, hlo', hhi', hm1, hm2]
  have hPsi_lat : |Psi s (K0Const d r q R) - Psi s X| ≤
      (C_psi * C_lat * ((d : ℝ) + 1)) * (a * R ^ d *
        ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2)) := by
    have hs_gt1 : (1 : ℝ) < ((d * r : ℕ) : ℝ) := by exact_mod_cast hdr
    have hz1 : 1 < zetaReal ((d * r : ℕ) : ℝ) := one_lt_zetaReal hs_gt1
    have hK0_diff : |K0Const d r q R - X| ≤ C_lat * R ^ (d - 1) := by
      have hsub : K0Const d r q R - X =
          ((windowCount d q R : ℝ) - unitBallVol d q * R ^ d) / zetaReal ((d * r : ℕ) : ℝ) := by
        dsimp only [X, a]; rw [K0Const_def, aConst_def]; ring
      rw [hsub, abs_div, abs_of_pos (by linarith only [hz1] : 0 < zetaReal ((d * r : ℕ) : ℝ))]
      exact (div_le_self (abs_nonneg _) hz1.le).trans (hlat q hq R hR_ge1)
    have hRd_eq : R ^ d = R * R ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
    have hX_ge3 : 3 ≤ X := by
      have h1 : 3 ≤ a_min * R := by linarith only [(div_le_iff₀ ha_min_pos).mp hR_3a]
      have hR_le_Rd : R ≤ R ^ d := by
        calc R = R ^ 1 := (pow_one R).symm
          _ ≤ R ^ d := pow_le_pow_right₀ hR_ge1 hd
      dsimp only [X]
      calc (3 : ℝ) ≤ a_min * R := h1
        _ ≤ a * R := mul_le_mul_of_nonneg_right ha_lo hR_pos.le
        _ ≤ a * R ^ d := mul_le_mul_of_nonneg_left hR_le_Rd ha_pos.le
    have hK0_half : |K0Const d r q R - X| ≤ X / 2 := by
      have h1 : 2 * C_lat ≤ a_min * R := by linarith only [(div_le_iff₀ ha_min_pos).mp hR_2C]
      have h2 : 2 * C_lat * R ^ (d - 1) ≤ a * R ^ d := by
        rw [hRd_eq]
        calc 2 * C_lat * R ^ (d - 1) ≤ (a_min * R) * R ^ (d - 1) :=
              mul_le_mul_of_nonneg_right h1 (pow_nonneg hR_pos.le _)
          _ ≤ (a * R) * R ^ (d - 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha_lo hR_pos.le)
                (pow_nonneg hR_pos.le _)
          _ = a * (R * R ^ (d - 1)) := by ring
      dsimp only [X]
      linarith only [hK0_diff, h2]
    have hstab : |Psi s (K0Const d r q R) - Psi s X| ≤
        C_psi * |K0Const d r q R - X| * Real.log X := by
      have h := hPsi_stab hX_ge3 hK0_half
      rwa [add_sub_cancel] at h
    have hlogX_ub : Real.log X ≤ ((d : ℝ) + 1) * Real.log R := by
      have heq : Real.log X = (d : ℝ) * Real.log R + Real.log a := by
        dsimp only [X]
        rw [Real.log_mul ha_pos.ne' (pow_pos hR_pos d).ne', Real.log_pow]; ring
      have hloga_le : Real.log a ≤ Real.log R := by
        linarith only [(abs_le.mp hloga_bound).2, hlogR_A, hA_ge1]
      linarith only [heq, hloga_le]
    have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith only [hX_ge3])
    have hRdm1_le : R ^ (d - 1) * Real.log R ≤
        a * R ^ d * ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2) := by
      have hcub_R : (Real.log R) ^ 3 ≤ a * R :=
        (hcub hR_cub_le).trans (mul_le_mul_of_nonneg_right ha_lo hR_pos.le)
      have h1 : R ^ (d - 1) * Real.log R ≤ a * R ^ d / (Real.log R) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hlogR_pos), hRd_eq]
        have : R ^ (d - 1) * Real.log R * (Real.log R) ^ 2 = R ^ (d - 1) * (Real.log R) ^ 3 := by
          ring
        rw [this]
        calc R ^ (d - 1) * (Real.log R) ^ 3 ≤ R ^ (d - 1) * (a * R) :=
              mul_le_mul_of_nonneg_left hcub_R (pow_nonneg hR_pos.le _)
          _ = a * (R * R ^ (d - 1)) := by ring
      have hsq1 : 1 ≤ (Real.log (Real.log R)) ^ 2 := by nlinarith only [hloglogR_ge1]
      calc R ^ (d - 1) * Real.log R ≤ a * R ^ d / (Real.log R) ^ 2 := h1
        _ = a * R ^ d * (1 / (Real.log R) ^ 2) := by ring
        _ ≤ a * R ^ d * ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq1 (sq_nonneg _))
              (by positivity)
    calc |Psi s (K0Const d r q R) - Psi s X|
        ≤ C_psi * |K0Const d r q R - X| * Real.log X := hstab
      _ ≤ C_psi * (C_lat * R ^ (d - 1)) * (((d : ℝ) + 1) * Real.log R) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hK0_diff hC_psi.le) hlogX_ub hlogX_nn
            (by positivity)
      _ = (C_psi * C_lat * ((d : ℝ) + 1)) * (R ^ (d - 1) * Real.log R) := by ring
      _ ≤ (C_psi * C_lat * ((d : ℝ) + 1)) *
            (a * R ^ d * ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2)) :=
          mul_le_mul_of_nonneg_left hRdm1_le (by positivity)
  have herr_scale : errScale (windowCount d q R : ℝ) ≤
      (4 * C_d / a_min) * (a * R ^ d * ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2)) := by
    have hwin_R := hwin hR_win_le hq
    set N : ℝ := (windowCount d q R : ℝ)
    have hlogN_ge : Real.log R ≤ Real.log N := hwin_R.2.2.2.1
    have hlogN_le : Real.log N ≤ 3 * (d : ℝ) * Real.log R := hwin_R.2.2.2.2
    have hlogN_pos : 0 < Real.log N := lt_of_lt_of_le hlogR_pos hlogN_ge
    have hloglogN_le : Real.log (Real.log N) ≤ 2 * Real.log (Real.log R) := by
      have h1 : Real.log (Real.log N) ≤ Real.log (3 * (d : ℝ) * Real.log R) :=
        Real.log_le_log hlogN_pos hlogN_le
      rw [Real.log_mul (by positivity) hlogR_pos.ne'] at h1
      have h2 : Real.log (3 * (d : ℝ)) ≤ Real.log (Real.log R) :=
        Real.log_le_log (by positivity) hlogR_3d
      linarith only [h1, h2]
    have hloglogN_nn : 0 ≤ Real.log (Real.log N) :=
      Real.log_nonneg (by linarith only [hlogN_ge, hlogR_e, Real.add_one_le_exp (1 : ℝ)])
    rw [errScale_def]
    have hnum : N * (Real.log (Real.log N)) ^ 2 ≤
        (C_d * R ^ d) * (2 * Real.log (Real.log R)) ^ 2 :=
      mul_le_mul hwin_R.2.1 (pow_le_pow_left₀ hloglogN_nn hloglogN_le 2) (sq_nonneg _)
        (by positivity)
    have hden : (Real.log R) ^ 2 ≤ (Real.log N) ^ 2 :=
      pow_le_pow_left₀ hlogR_pos.le hlogN_ge 2
    have h1 : N * (Real.log (Real.log N)) ^ 2 / (Real.log N) ^ 2 ≤
        (4 * C_d) * (R ^ d * ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2)) := by
      calc N * (Real.log (Real.log N)) ^ 2 / (Real.log N) ^ 2
          ≤ (C_d * R ^ d) * (2 * Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2 :=
            div_le_div₀ (by positivity) hnum (sq_pos_of_pos hlogR_pos) hden
        _ = (4 * C_d) * (R ^ d * ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2)) := by ring
    have ha_inv : 1 ≤ a / a_min := (one_le_div ha_min_pos).mpr ha_lo
    have h2 : (4 * C_d) * (R ^ d * ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2)) ≤
        (4 * C_d / a_min) * (a * R ^ d * ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2)) := by
      have hfac : (4 * C_d / a_min) * (a * R ^ d *
          ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2)) =
          (a / a_min) * ((4 * C_d) * (R ^ d *
            ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2))) := by ring
      rw [hfac]
      exact le_mul_of_one_le_left (by positivity) ha_inv
    exact h1.trans h2
  have hPsi_exp_div := psi_at_aConst_mul_pow_expansion hd hr hdr hA_ge1 hR3 hlogR_ge hloga_bound
  have hPsi_exp : |Psi s X - a * R ^ d *
      ((d : ℝ) * (s - 1) * Real.log R + s * Real.log (Real.log R) - UpsilonConst d r q +
        (r : ℝ) * (Real.log (Real.log R) / Real.log R) - LambdaConst d r q / Real.log R)| ≤
      C_exp * (a * R ^ d * ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2)) := by
    have hmul : |X * (Psi s X / X -
        ((d : ℝ) * (s - 1) * Real.log R + s * Real.log (Real.log R) - UpsilonConst d r q +
          (r : ℝ) * (Real.log (Real.log R) / Real.log R) - LambdaConst d r q / Real.log R))| ≤
        X * (C_exp * ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2)) := by
      rw [abs_mul, abs_of_pos hX_pos]
      exact mul_le_mul_of_nonneg_left hPsi_exp_div hX_pos.le
    have hlhs : X * (Psi s X / X -
        ((d : ℝ) * (s - 1) * Real.log R + s * Real.log (Real.log R) - UpsilonConst d r q +
          (r : ℝ) * (Real.log (Real.log R) / Real.log R) - LambdaConst d r q / Real.log R)) =
        Psi s X - X *
          ((d : ℝ) * (s - 1) * Real.log R + s * Real.log (Real.log R) - UpsilonConst d r q +
            (r : ℝ) * (Real.log (Real.log R) / Real.log R) - LambdaConst d r q / Real.log R) := by
      field_simp [hX_pos.ne']
    rw [hlhs] at hmul
    calc _ ≤ X * (C_exp * ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2)) := hmul
      _ = C_exp * (a * R ^ d * ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2)) := by
          dsimp only [X]; ring
  obtain ⟨hrep_pos, hdeepRep_pos, hdeep_pos, hcell_R⟩ := hcell hR_cell_le hq
  refine ⟨hrep_pos, hdeepRep_pos, hdeep_pos, fun ξ hξ ↦ ?_⟩
  dsimp only
  have hcell_ξ := hcell_R ξ hξ
  have hcell_R' : |-Real.log ξ - Psi s (K0Const d r q R)| ≤
      (C_cell * (4 * C_d / a_min)) *
        (a * R ^ d * ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2)) := by
    calc |-Real.log ξ - Psi s (K0Const d r q R)|
        ≤ C_cell * errScale (windowCount d q R : ℝ) := hcell_ξ
      _ ≤ C_cell * ((4 * C_d / a_min) *
            (a * R ^ d * ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2))) :=
          mul_le_mul_of_nonneg_left herr_scale hC_cell.le
      _ = (C_cell * (4 * C_d / a_min)) *
            (a * R ^ d * ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2)) := by ring
  set P : ℝ := a * R ^ d *
    ((d : ℝ) * (s - 1) * Real.log R + s * Real.log (Real.log R) - UpsilonConst d r q +
      (r : ℝ) * (Real.log (Real.log R) / Real.log R) - LambdaConst d r q / Real.log R)
  have htri : |-Real.log ξ - P| ≤
      |-Real.log ξ - Psi s (K0Const d r q R)| + |Psi s (K0Const d r q R) - Psi s X| +
        |Psi s X - P| := by
    have h1 := abs_sub_le (-Real.log ξ) (Psi s (K0Const d r q R)) P
    have h2 := abs_sub_le (Psi s (K0Const d r q R)) (Psi s X) P
    linarith only [h1, h2]
  have hsum_eq : C_tot * a * R ^ d * ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2) =
      (C_cell * (4 * C_d / a_min)) * (a * R ^ d *
        ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2)) +
      (C_psi * C_lat * ((d : ℝ) + 1)) * (a * R ^ d *
        ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2)) +
      C_exp * (a * R ^ d * ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2)) := by
    dsimp only [C_tot]; ring
  linarith only [htri, hcell_R', hPsi_lat, hPsi_exp, hsum_eq]

/-- Normalized radius-expansion form of the main theorem, divided by $a_{d,r,q} R^d$. -/
theorem exists_main_radius_div {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hdr : 1 < d * r) :
    ∃ R₀ : ℝ, 3 ≤ R₀ ∧ ∃ C > 0, ∀ {R : ℝ}, R₀ ≤ R → ∀ {q : ℝ≥0∞}, 1 ≤ q →
      ∀ ξ ∈ ({repDensity d r q R, deepRepDensity d r q R, deepDensity d r q R} : Set ℝ),
        let s : ℝ := ((d * r : ℕ) : ℝ)
        |-Real.log ξ / (aConst d r q * R ^ d) -
          ((d : ℝ) * (s - 1) * Real.log R + s * Real.log (Real.log R) - UpsilonConst d r q +
            (r : ℝ) * (Real.log (Real.log R) / Real.log R) - LambdaConst d r q / Real.log R)| ≤
          C * ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2) := by
  obtain ⟨R₀, hR₀, C, hC, hmain⟩ := exists_main_radius hd hr hdr
  refine ⟨R₀, hR₀, C, hC, fun {R} hR {q} hq ξ hξ ↦ ?_⟩
  dsimp only
  have hR_pos : 0 < R := by linarith only [hR₀, hR]
  have hX_pos : 0 < aConst d r q * R ^ d := mul_pos (aConst_pos hdr q) (pow_pos hR_pos d)
  have hbound := (hmain hR hq).2.2.2 ξ hξ
  dsimp only at hbound
  set M : ℝ := (d : ℝ) * (((d * r : ℕ) : ℝ) - 1) * Real.log R +
    ((d * r : ℕ) : ℝ) * Real.log (Real.log R) - UpsilonConst d r q +
    (r : ℝ) * (Real.log (Real.log R) / Real.log R) - LambdaConst d r q / Real.log R
  have hdiv : |-Real.log ξ / (aConst d r q * R ^ d) - M| =
      |-Real.log ξ - aConst d r q * R ^ d * M| / (aConst d r q * R ^ d) := by
    calc |-Real.log ξ / (aConst d r q * R ^ d) - M|
        = |(-Real.log ξ - aConst d r q * R ^ d * M) / (aConst d r q * R ^ d)| := by
            congr 1; field_simp [(aConst_pos hdr q).ne', (pow_pos hR_pos d).ne']
      _ = |-Real.log ξ - aConst d r q * R ^ d * M| / (aConst d r q * R ^ d) := by
            rw [abs_div, abs_of_pos hX_pos]
  rw [hdiv, div_le_iff₀ hX_pos]
  have hrhs : C * ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2) * (aConst d r q * R ^ d) =
      C * aConst d r q * R ^ d * ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2) := by ring
  linarith only [hbound, hrhs]

end RadiusExpansion

/-! ### Fixed-norm planar visible lattice hole corollaries -/

section FixedNormCorollaries

/-- `\label{eq:cor-visible-a-values}`: $a_{2,1,1} = 12 / \pi^2$. -/
theorem aConst_two_one_one : aConst 2 1 1 = 12 / Real.pi ^ 2 := by
  rw [aConst_def, unitBallVol_one, show ((2 * 1 : ℕ) : ℝ) = 2 by norm_num, zetaReal_two]
  norm_num; ring

/-- `\label{eq:cor-visible-a-values}`: $a_{2,1,2} = 6 / \pi$. -/
theorem aConst_two_one_two : aConst 2 1 2 = 6 / Real.pi := by
  rw [aConst_def, unitBallVol_two_two, show ((2 * 1 : ℕ) : ℝ) = 2 by norm_num, zetaReal_two]
  field_simp [Real.pi_pos.ne']

/-- `\label{eq:cor-visible-a-values}`: $a_{2,1,\infty} = 24 / \pi^2$. -/
theorem aConst_two_one_top : aConst 2 1 ⊤ = 24 / Real.pi ^ 2 := by
  rw [aConst_def, unitBallVol_top, show ((2 * 1 : ℕ) : ℝ) = 2 by norm_num, zetaReal_two]
  norm_num; ring

/-- Corollary `\label{cor:fixed-norms}` for $\ell_1$-balls (diamonds,
`\label{eq:visible-diamond-linear}`–`\label{eq:visible-diamond-next}`), $d = 2, r = 1, q = 1$. -/
theorem exists_cor_fixed_norms_diamond :
    ∃ R₀ : ℝ, 3 ≤ R₀ ∧ ∃ C > 0, ∀ {R : ℝ}, R₀ ≤ R →
      ∀ ξ ∈ ({repDensity 2 1 1 R, deepRepDensity 2 1 1 R, deepDensity 2 1 1 R} : Set ℝ),
        |-Real.log ξ - (12 / Real.pi ^ 2) * R ^ 2 *
          (2 * Real.log R + 2 * Real.log (Real.log R) - (1 + Real.log (Real.pi ^ 4 / 192)) +
            Real.log (Real.log R) / Real.log R -
            (1 + Real.log (Real.pi ^ 3 / 48)) / Real.log R)| ≤
          C * (12 / Real.pi ^ 2) * R ^ 2 * ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2) := by
  obtain ⟨R₀, hR₀, C, hC, hmain⟩ :=
    exists_main_radius (d := 2) (r := 1) (by omega) le_rfl (by omega)
  refine ⟨R₀, hR₀, C, hC, fun {R} hR ξ hξ ↦ ?_⟩
  have h := (hmain hR le_rfl).2.2.2 ξ hξ
  dsimp only at h
  rw [aConst_two_one_one, UpsilonConst_two_one_one, LambdaConst_two_one_one] at h
  have h21 : (2 : ℝ) * (2 - 1) = 2 := by norm_num
  simpa [Nat.cast_one, Nat.cast_ofNat, one_mul, h21] using h

/-- Corollary `\label{cor:fixed-norms}` for Euclidean discs
(`\label{eq:visible-disc-linear}`–`\label{eq:visible-disc-next}`), $d = 2, r = 1, q = 2$. -/
theorem exists_cor_fixed_norms_disc :
    ∃ R₀ : ℝ, 3 ≤ R₀ ∧ ∃ C > 0, ∀ {R : ℝ}, R₀ ≤ R →
      ∀ ξ ∈ ({repDensity 2 1 2 R, deepRepDensity 2 1 2 R, deepDensity 2 1 2 R} : Set ℝ),
        |-Real.log ξ - (6 / Real.pi) * R ^ 2 *
          (2 * Real.log R + 2 * Real.log (Real.log R) - (1 + Real.log (Real.pi ^ 3 / 96)) +
            Real.log (Real.log R) / Real.log R -
            (1 + Real.log (Real.pi ^ 2 / 24)) / Real.log R)| ≤
          C * (6 / Real.pi) * R ^ 2 * ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2) := by
  obtain ⟨R₀, hR₀, C, hC, hmain⟩ :=
    exists_main_radius (d := 2) (r := 1) (by omega) le_rfl (by omega)
  refine ⟨R₀, hR₀, C, hC, fun {R} hR ξ hξ ↦ ?_⟩
  have h := (hmain hR (by norm_num : (1 : ℝ≥0∞) ≤ 2)).2.2.2 ξ hξ
  dsimp only at h
  rw [aConst_two_one_two, UpsilonConst_two_one_two, LambdaConst_two_one_two] at h
  have h21 : (2 : ℝ) * (2 - 1) = 2 := by norm_num
  simpa [Nat.cast_one, Nat.cast_ofNat, one_mul, h21] using h

/-- Corollary `\label{cor:fixed-norms}` for $\ell_\infty$-balls (boxes,
`\label{eq:visible-box-linear}`–`\label{eq:visible-box-next}`), $d = 2, r = 1, q = \infty$. -/
theorem exists_cor_fixed_norms_box :
    ∃ R₀ : ℝ, 3 ≤ R₀ ∧ ∃ C > 0, ∀ {R : ℝ}, R₀ ≤ R →
      ∀ ξ ∈ ({repDensity 2 1 ⊤ R, deepRepDensity 2 1 ⊤ R, deepDensity 2 1 ⊤ R} : Set ℝ),
        |-Real.log ξ - (24 / Real.pi ^ 2) * R ^ 2 *
          (2 * Real.log R + 2 * Real.log (Real.log R) - (1 + Real.log (Real.pi ^ 4 / 384)) +
            Real.log (Real.log R) / Real.log R -
            (1 + Real.log (Real.pi ^ 3 / 96)) / Real.log R)| ≤
          C * (24 / Real.pi ^ 2) * R ^ 2 * ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2) := by
  obtain ⟨R₀, hR₀, C, hC, hmain⟩ :=
    exists_main_radius (d := 2) (r := 1) (by omega) le_rfl (by omega)
  refine ⟨R₀, hR₀, C, hC, fun {R} hR ξ hξ ↦ ?_⟩
  have h := (hmain hR le_top).2.2.2 ξ hξ
  dsimp only at h
  rw [aConst_two_one_top, UpsilonConst_two_one_top, LambdaConst_two_one_top] at h
  have h21 : (2 : ℝ) * (2 - 1) = 2 := by norm_num
  simpa [Nat.cast_one, Nat.cast_ofNat, one_mul, h21] using h

/-- Combined Corollary `\label{cor:fixed-norms}`: simultaneous asymptotic expansions for planar
visible lattice holes in diamonds ($q = 1$), Euclidean balls ($q = 2$), and boxes ($q = \infty$)
with a single absolute threshold $R_0 \ge 3$ and error constant $C > 0$. -/
theorem exists_cor_fixed_norms :
    ∃ R₀ : ℝ, 3 ≤ R₀ ∧ ∃ C > 0, ∀ {R : ℝ}, R₀ ≤ R →
      (∀ ξ ∈ ({repDensity 2 1 1 R, deepRepDensity 2 1 1 R, deepDensity 2 1 1 R} : Set ℝ),
        |-Real.log ξ - (12 / Real.pi ^ 2) * R ^ 2 *
          (2 * Real.log R + 2 * Real.log (Real.log R) - (1 + Real.log (Real.pi ^ 4 / 192)) +
            Real.log (Real.log R) / Real.log R -
            (1 + Real.log (Real.pi ^ 3 / 48)) / Real.log R)| ≤
          C * (12 / Real.pi ^ 2) * R ^ 2 * ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2)) ∧
      (∀ ξ ∈ ({repDensity 2 1 2 R, deepRepDensity 2 1 2 R, deepDensity 2 1 2 R} : Set ℝ),
        |-Real.log ξ - (6 / Real.pi) * R ^ 2 *
          (2 * Real.log R + 2 * Real.log (Real.log R) - (1 + Real.log (Real.pi ^ 3 / 96)) +
            Real.log (Real.log R) / Real.log R -
            (1 + Real.log (Real.pi ^ 2 / 24)) / Real.log R)| ≤
          C * (6 / Real.pi) * R ^ 2 * ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2)) ∧
      (∀ ξ ∈ ({repDensity 2 1 ⊤ R, deepRepDensity 2 1 ⊤ R, deepDensity 2 1 ⊤ R} : Set ℝ),
        |-Real.log ξ - (24 / Real.pi ^ 2) * R ^ 2 *
          (2 * Real.log R + 2 * Real.log (Real.log R) - (1 + Real.log (Real.pi ^ 4 / 384)) +
            Real.log (Real.log R) / Real.log R -
            (1 + Real.log (Real.pi ^ 3 / 96)) / Real.log R)| ≤
          C * (24 / Real.pi ^ 2) * R ^ 2 * ((Real.log (Real.log R)) ^ 2 / (Real.log R) ^ 2)) := by
  obtain ⟨R₀, hR₀, C, hC, hmain⟩ :=
    exists_main_radius (d := 2) (r := 1) (by omega) le_rfl (by omega)
  have h21 : (2 : ℝ) * (2 - 1) = 2 := by norm_num
  refine ⟨R₀, hR₀, C, hC, fun {R} hR ↦ ⟨?_, ?_, ?_⟩⟩
  · intro ξ hξ
    have h := (hmain hR le_rfl).2.2.2 ξ hξ
    dsimp only at h
    rw [aConst_two_one_one, UpsilonConst_two_one_one, LambdaConst_two_one_one] at h
    simpa [Nat.cast_one, Nat.cast_ofNat, one_mul, h21] using h
  · intro ξ hξ
    have h := (hmain hR (by norm_num : (1 : ℝ≥0∞) ≤ 2)).2.2.2 ξ hξ
    dsimp only at h
    rw [aConst_two_one_two, UpsilonConst_two_one_two, LambdaConst_two_one_two] at h
    simpa [Nat.cast_one, Nat.cast_ofNat, one_mul, h21] using h
  · intro ξ hξ
    have h := (hmain hR le_top).2.2.2 ξ hξ
    dsimp only at h
    rw [aConst_two_one_top, UpsilonConst_two_one_top, LambdaConst_two_one_top] at h
    simpa [Nat.cast_one, Nat.cast_ofNat, one_mul, h21] using h

end FixedNormCorollaries

/-! ### Asymptotic log-ratio comparison of the three statistics -/

section ThreeStatisticsRemark

/-- Remark `\label{rem:three-statistics}`: uniformly for $1 \le q \le \infty$,
$0 \le \log(\eta_{d,r,q}(R) / \lambda_{d,r,q}(R)) = O_{d,r}(\mathcal{R}(N_{d,q}(R)))$ as
$R \to \infty$. -/
theorem exists_log_deepDensity_div_repDensity_bound {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hdr : 1 < d * r) :
    ∃ R₀ : ℝ, 3 ≤ R₀ ∧ ∃ C > 0, ∀ {R : ℝ}, R₀ ≤ R → ∀ {q : ℝ≥0∞}, 1 ≤ q →
      0 ≤ Real.log (deepDensity d r q R / repDensity d r q R) ∧
      Real.log (deepDensity d r q R / repDensity d r q R) ≤
        C * errScale (windowCount d q R : ℝ) := by
  obtain ⟨R₀, hR₀, C, hC, hcell⟩ := exists_main_cell hd hr hdr
  refine ⟨R₀, hR₀, 2 * C, by positivity, fun {R} hR {q} hq ↦ ?_⟩
  obtain ⟨hrep_pos, _hdeepRep_pos, hdeep_pos, hξ⟩ := hcell hR hq
  have hR0 : 0 ≤ R := by linarith only [hR₀, hR]
  have hle : repDensity d r q R ≤ deepDensity d r q R :=
    (repDensity_le_deepRepDensity_of_lt hdr hq hR0).trans
      (deepRepDensity_le_deepDensity_of_lt hdr)
  have hlog_div : Real.log (deepDensity d r q R / repDensity d r q R) =
      (-Real.log (repDensity d r q R) - Psi ((d * r : ℕ) : ℝ) (K0Const d r q R)) -
      (-Real.log (deepDensity d r q R) - Psi ((d * r : ℕ) : ℝ) (K0Const d r q R)) := by
    rw [Real.log_div hdeep_pos.ne' hrep_pos.ne']
    ring
  have h1 : |-Real.log (repDensity d r q R) - Psi ((d * r : ℕ) : ℝ) (K0Const d r q R)| ≤
      C * errScale (windowCount d q R : ℝ) := hξ _ (by simp)
  have h2 : |-Real.log (deepDensity d r q R) - Psi ((d * r : ℕ) : ℝ) (K0Const d r q R)| ≤
      C * errScale (windowCount d q R : ℝ) := hξ _ (by simp)
  constructor
  · exact Real.log_nonneg ((one_le_div hrep_pos).mpr hle)
  · rw [hlog_div]
    linarith only [(abs_le.mp h1).2, (abs_le.mp h2).1]

end ThreeStatisticsRemark

end Papers.arxiv_2609_25457
