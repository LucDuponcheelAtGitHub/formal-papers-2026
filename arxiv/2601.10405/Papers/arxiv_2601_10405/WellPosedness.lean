module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Malinzi, Amina Eladdadi, Rachid
   Ouifki, Raluca Eftimie, Anotida Madzvamuse, Helen M. Byrne, "A Predictive Model for
   Synergistic Oncolytic Virotherapy: Unveiling the Ping-Pong Mechanism and Optimal Timing of
   Combined Vesicular Stomatitis and Vaccinia Viruses", arXiv:2601.10405 (v1),
   https://arxiv.org/abs/2601.10405. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AutonomousFlow
public import Papers.arxiv_2601_10405.Defs
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Well-Posedness, Positivity, and Boundedness of the 5D QSSA Virotherapy Model

This module formalizes the well-posedness, positivity, forward invariance, compact trapping,
global forward existence and uniqueness, and asymptotic viral bounds for the 5-dimensional
dimensionless quasi-steady-state approximation (QSSA) ODE model of combined Vaccinia Virus (VV)
and Vesicular Stomatitis Virus (VSV) oncolytic virotherapy under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_10405.nonnegOrthant`: The non-negative orthant
  $\mathbb{R}^5_+ = \{Y \in \mathbb{R}^5 \mid \forall i,\, 0 \le Y_i\}$.
* `Papers.arxiv_2601_10405.posVirusDomain`: The biologically active initial domain
  $\{Y \in \mathbb{R}^5 \mid 0 \le y_u \wedge 0 \le y_1 \wedge 0 \le y_2 \wedge 0 < x_1 \wedge
  0 < x_2\}$ with strictly positive free virus concentrations.
* `Papers.arxiv_2601_10405.regularDomain`: The open regularity domain on which all
  Michaelis-Menten and $\mathrm{IFN}$-$\alpha$/B18R denominators of `qssaVectorField` are strictly
  positive, with `isOpen_regularDomain`, `nonnegOrthant_subset_regularDomain`, and
  `contDiffOn_qssaVectorField`.
* `Papers.arxiv_2601_10405.generalBoundedDomain` and `Papers.arxiv_2601_10405.boundedDomain`:
  The compact trapping boxes and the biologically meaningful bounded domain
  $\Omega(p) = \{Y \in \mathbb{R}^5_+ \mid y_u + y_1 + y_2 \le 1,\, x_1 \le b_1 / \delta_1,\,
  x_2 \le b_2 / \delta_2\}$, with `isClosed_boundedDomain`, `isCompact_boundedDomain`, and
  `isBounded_boundedDomain`.
* `Papers.arxiv_2601_10405.exists_maximal_qssaSolution_open` and
  `Papers.arxiv_2601_10405.exists_maximal_qssaSolution`: Maximal and local existence and
  uniqueness of solutions to the 5-dimensional QSSA system.
* `Papers.arxiv_2601_10405.qssaVectorField_nonneg_of_coord_eq_zero`,
  `Papers.arxiv_2601_10405.nonnegOrthant_invariant_of_qssaSolution`, and
  `Papers.arxiv_2601_10405.positivity_of_qssaSolution`: Quasi-positivity on the boundary of
  $\mathbb{R}^5_+$, forward invariance of the non-negative orthant, and preservation of strict
  viral positivity ($x_1(t) > 0$, $x_2(t) > 0$) along trajectories.
* `Papers.arxiv_2601_10405.totalDimensionlessTumor_le_max_of_qssaSolution`,
  `Papers.arxiv_2601_10405.totalDimensionlessTumor_le_one_of_qssaSolution`,
  `Papers.arxiv_2601_10405.qssaVectorField_virus_le`,
  `Papers.arxiv_2601_10405.qssaVectorField_virus_le_of_totalTumor_le_one`,
  `Papers.arxiv_2601_10405.virus_affine_exp_bounds_of_qssaSolution`,
  `Papers.arxiv_2601_10405.boundedDomain_invariant`,
  `Papers.arxiv_2601_10405.eventually_virus_le_add_eps`,
  `Papers.arxiv_2601_10405.limsup_virus_le_of_qssaSolution`, and
  `Papers.arxiv_2601_10405.limsup_virus_le_of_qssaSolution_boundedDomain`: Total tumor
  carrying-capacity bounds, viral differential and exponential comparison inequalities, positive
  invariance of $\Omega(p)$, and explicit $\limsup_{t \to \infty} x_i(t) \le b_i / \delta_i$
  bounds for $x_1(t)$ and $x_2(t)$.
* `Papers.arxiv_2601_10405.existsUnique_global_qssaSolution_boundedDomain`,
  `Papers.arxiv_2601_10405.existsUnique_global_qssaSolution_nonnegOrthant`, and
  `Papers.arxiv_2601_10405.wellPosedness_baselineNondimParams_witness`: Global forward existence
  and uniqueness on $[0, \infty)$ via compact trapping, together with a concrete verification on
  the experimentally calibrated `baselineNondimParams`.

## Source correspondence

* Section 4.1, Theorem 1:
  - Part (a) (Existence and Uniqueness): `isOpen_regularDomain`, `contDiffOn_qssaVectorField`,
    `exists_maximal_qssaSolution_open`, `exists_maximal_qssaSolution`.
  - Part (b) (Positivity): `posVirusDomain`, `qssaVectorField_nonneg_of_coord_eq_zero`,
    `nonnegOrthant_invariant_of_qssaSolution`, `positivity_of_qssaSolution`.
  - Part (c) (Boundedness and Positive Invariance of $\Omega$): `boundedDomain`,
    `isCompact_boundedDomain`, `totalDimensionlessTumor_le_one_of_qssaSolution`,
    `boundedDomain_invariant`, `existsUnique_global_qssaSolution_boundedDomain`,
    `existsUnique_global_qssaSolution_nonnegOrthant`.
* Appendix D.1 of `arXiv:2601.10405v1`:
  `qssaVectorField_nonneg_of_coord_eq_zero`, `mul_qssaVectorField_eq_zero_of_coord_eq_zero`,
  `totalDimensionlessTumor_le_max_of_qssaSolution`,
  `qssaVectorField_virus_le_of_totalTumor_le_one`, `virus_affine_exp_bounds_of_qssaSolution`,
  `eventually_virus_le_add_eps`, `limsup_virus_le_of_qssaSolution`.

## Formalization Notes

* None (the differential inequality $x_i' \le b_i - \delta_i x_i$ in Appendix D.1,
  `Main_file.tex:1232, 1238`, holds whenever $y_u + y_1 + y_2 \le 1$, e.g. via
  `totalDimensionlessTumor_le_one_of_qssaSolution` when $y_u(0) + y_1(0) + y_2(0) \le 1$, as
  proved in `qssaVectorField_virus_le_of_totalTumor_le_one` and
  `limsup_virus_le_of_qssaSolution`).
-/

public section

open Filter Function Metric Real Set Topology
open scoped ContDiff Topology

namespace Papers.arxiv_2601_10405

/-! ### Section 1: State Domains, Regularity Open Set, Compact Boxes, and Smoothness -/

/-- The non-negative orthant $\mathbb{R}^5_+ = \{Y \in \mathbb{R}^5 \mid \forall i,\, 0 \le Y_i\}$
for the 5-dimensional dimensionless QSSA state vector $Y = (y_u, y_1, y_2, x_1, x_2)$. -/
@[expose]
def nonnegOrthant : Set (Fin 5 → ℝ) := {Y | ∀ i, 0 ≤ Y i}

/-- Definitional unfolding of `nonnegOrthant`. -/
theorem nonnegOrthant_def : nonnegOrthant = {Y : Fin 5 → ℝ | ∀ i, 0 ≤ Y i} := rfl

/-- Membership in `nonnegOrthant` holds if and only if all five coordinates are non-negative. -/
@[simp, grind =]
theorem mem_nonnegOrthant_iff (Y : Fin 5 → ℝ) : Y ∈ nonnegOrthant ↔ ∀ i, 0 ≤ Y i := Iff.rfl

/-- Explicit five-coordinate characterization of membership in `nonnegOrthant`. -/
theorem mem_nonnegOrthant_iff_coords (Y : Fin 5 → ℝ) :
    Y ∈ nonnegOrthant ↔ 0 ≤ Y 0 ∧ 0 ≤ Y 1 ∧ 0 ≤ Y 2 ∧ 0 ≤ Y 3 ∧ 0 ≤ Y 4 := by
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4⟩, ?_⟩
  rintro ⟨h0, h1, h2, h3, h4⟩ i; fin_cases i <;> assumption

/-- Constructor helper for membership of `mkQssaState yu y₁ y₂ x₁ x₂` in `nonnegOrthant`. -/
@[grind =]
theorem mkQssaState_mem_nonnegOrthant_iff (yu y₁ y₂ x₁ x₂ : ℝ) :
    mkQssaState yu y₁ y₂ x₁ x₂ ∈ nonnegOrthant ↔
      0 ≤ yu ∧ 0 ≤ y₁ ∧ 0 ≤ y₂ ∧ 0 ≤ x₁ ∧ 0 ≤ x₂ := by
  rw [mem_nonnegOrthant_iff_coords]; simp

/-- The origin $0 \in \mathbb{R}^5$ belongs to `nonnegOrthant`. -/
theorem zero_mem_nonnegOrthant : (0 : Fin 5 → ℝ) ∈ nonnegOrthant := fun _ ↦ le_rfl

/-- The non-negative orthant $\mathbb{R}^5_+$ is a closed subset of $\mathbb{R}^5$. -/
theorem isClosed_nonnegOrthant : IsClosed nonnegOrthant := by
  have heq : nonnegOrthant = ⋂ i : Fin 5, {Y : Fin 5 → ℝ | 0 ≤ Y i} := by
    ext Y; simp [nonnegOrthant]
  rw [heq]; exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)

/-- For any state $Y \in \mathbb{R}^5_+$, `totalDimensionlessTumor Y` is non-negative. -/
theorem totalDimensionlessTumor_nonneg {Y : Fin 5 → ℝ} (hY : Y ∈ nonnegOrthant) :
    0 ≤ totalDimensionlessTumor Y := by
  rw [totalDimensionlessTumor_def]; linarith [hY 0, hY 1, hY 2]

/-- For any state $Y \in \mathbb{R}^5_+$, each tumor compartment $Y_0, Y_1, Y_2$ is bounded above
by `totalDimensionlessTumor Y`. -/
theorem coord_le_totalDimensionlessTumor {Y : Fin 5 → ℝ} (hY : Y ∈ nonnegOrthant) :
    Y 0 ≤ totalDimensionlessTumor Y ∧
      Y 1 ≤ totalDimensionlessTumor Y ∧ Y 2 ≤ totalDimensionlessTumor Y := by
  rw [totalDimensionlessTumor_def]
  exact ⟨by linarith [hY 1, hY 2], by linarith [hY 0, hY 2], by linarith [hY 0, hY 1]⟩

/-- The positive-virus state domain
$\{Y \in \mathbb{R}^5 \mid 0 \le Y_0 \wedge 0 \le Y_1 \wedge 0 \le Y_2 \wedge 0 < Y_3 \wedge
0 < Y_4\}$ consisting of non-negative tumor cell densities and strictly positive free VV and VSV
concentrations. -/
@[expose]
def posVirusDomain : Set (Fin 5 → ℝ) :=
  {Y | 0 ≤ Y 0 ∧ 0 ≤ Y 1 ∧ 0 ≤ Y 2 ∧ 0 < Y 3 ∧ 0 < Y 4}

/-- Definitional unfolding of `posVirusDomain`. -/
theorem posVirusDomain_def :
    posVirusDomain = {Y : Fin 5 → ℝ | 0 ≤ Y 0 ∧ 0 ≤ Y 1 ∧ 0 ≤ Y 2 ∧ 0 < Y 3 ∧ 0 < Y 4} := rfl

/-- Characterization of membership in `posVirusDomain`. -/
@[simp, grind =]
theorem mem_posVirusDomain_iff (Y : Fin 5 → ℝ) :
    Y ∈ posVirusDomain ↔ 0 ≤ Y 0 ∧ 0 ≤ Y 1 ∧ 0 ≤ Y 2 ∧ 0 < Y 3 ∧ 0 < Y 4 := Iff.rfl

/-- Characterization of membership of `mkQssaState yu y₁ y₂ x₁ x₂` in `posVirusDomain`. -/
@[grind =]
theorem mkQssaState_mem_posVirusDomain_iff (yu y₁ y₂ x₁ x₂ : ℝ) :
    mkQssaState yu y₁ y₂ x₁ x₂ ∈ posVirusDomain ↔
      0 ≤ yu ∧ 0 ≤ y₁ ∧ 0 ≤ y₂ ∧ 0 < x₁ ∧ 0 < x₂ := by simp [posVirusDomain]

/-- Every state in `posVirusDomain` belongs to `nonnegOrthant`. -/
theorem posVirusDomain_subset_nonnegOrthant : posVirusDomain ⊆ nonnegOrthant := by
  intro Y hY; rw [mem_nonnegOrthant_iff_coords]
  exact ⟨hY.1, hY.2.1, hY.2.2.1, hY.2.2.2.1.le, hY.2.2.2.2.le⟩

/-- The open regularity domain of `qssaVectorField p`, consisting of all states $Y \in \mathbb{R}^5$
where the Michaelis-Menten denominators $\kappa_1 + y_u + y_1 + y_2$ and
$\kappa_2 + y_u + y_1 + y_2$ and the B18R/$\mathrm{IFN}$-$\alpha$ synergy denominators
$\theta_2 + y_1$ and $\theta_2 + y_1 + \theta_1 y_2$ are strictly positive. -/
@[expose]
def regularDomain (p : NondimParams) : Set (Fin 5 → ℝ) :=
  {Y | 0 < p.κ₁ + Y 0 + Y 1 + Y 2 ∧ 0 < p.κ₂ + Y 0 + Y 1 + Y 2 ∧
       0 < p.θ₂ + Y 1 ∧ 0 < p.θ₂ + Y 1 + p.θ₁ * Y 2}

/-- Definitional unfolding of `regularDomain`. -/
theorem regularDomain_def (p : NondimParams) :
    regularDomain p =
      {Y : Fin 5 → ℝ | 0 < p.κ₁ + Y 0 + Y 1 + Y 2 ∧ 0 < p.κ₂ + Y 0 + Y 1 + Y 2 ∧
        0 < p.θ₂ + Y 1 ∧ 0 < p.θ₂ + Y 1 + p.θ₁ * Y 2} := rfl

/-- Characterization of membership in `regularDomain p`. -/
@[simp, grind =]
theorem mem_regularDomain_iff (p : NondimParams) (Y : Fin 5 → ℝ) :
    Y ∈ regularDomain p ↔
      0 < p.κ₁ + Y 0 + Y 1 + Y 2 ∧ 0 < p.κ₂ + Y 0 + Y 1 + Y 2 ∧
        0 < p.θ₂ + Y 1 ∧ 0 < p.θ₂ + Y 1 + p.θ₁ * Y 2 := Iff.rfl

/-- The regularity domain `regularDomain p` is an open subset of $\mathbb{R}^5$. -/
theorem isOpen_regularDomain (p : NondimParams) : IsOpen (regularDomain p) := by
  have h1 : IsOpen {Y : Fin 5 → ℝ | 0 < p.κ₁ + Y 0 + Y 1 + Y 2} :=
    isOpen_lt continuous_const (by fun_prop)
  have h2 : IsOpen {Y : Fin 5 → ℝ | 0 < p.κ₂ + Y 0 + Y 1 + Y 2} :=
    isOpen_lt continuous_const (by fun_prop)
  have h3 : IsOpen {Y : Fin 5 → ℝ | 0 < p.θ₂ + Y 1} :=
    isOpen_lt continuous_const (by fun_prop)
  have h4 : IsOpen {Y : Fin 5 → ℝ | 0 < p.θ₂ + Y 1 + p.θ₁ * Y 2} :=
    isOpen_lt continuous_const (by fun_prop)
  exact h1.inter (h2.inter (h3.inter h4))

/-- For positive dimensionless parameters `p.IsPositive`, the non-negative orthant $\mathbb{R}^5_+$
is contained in the open regularity domain `regularDomain p`. -/
theorem nonnegOrthant_subset_regularDomain {p : NondimParams} (hp : p.IsPositive) :
    nonnegOrthant ⊆ regularDomain p := by
  intro Y hY; rw [mem_regularDomain_iff]
  have h0 := hY 0; have h1 := hY 1; have h2 := hY 2
  have hκ₁ := hp.κ₁_pos; have hκ₂ := hp.κ₂_pos; have hθ₁ := hp.θ₁_nonneg; have hθ₂ := hp.θ₂_pos
  have hmul : 0 ≤ p.θ₁ * Y 2 := mul_nonneg hθ₁ h2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- For positive dimensionless parameters `p.IsPositive`, `posVirusDomain` is contained in
`regularDomain p`. -/
theorem posVirusDomain_subset_regularDomain {p : NondimParams} (hp : p.IsPositive) :
    posVirusDomain ⊆ regularDomain p :=
  posVirusDomain_subset_nonnegOrthant.trans (nonnegOrthant_subset_regularDomain hp)

/-- On `regularDomain p`, the VV Michaelis-Menten denominator $\kappa_1 + y_u + y_1 + y_2$ is
non-zero. -/
theorem regularDomain_denom_κ₁_ne_zero {p : NondimParams} {Y : Fin 5 → ℝ}
    (hY : Y ∈ regularDomain p) : p.κ₁ + Y 0 + Y 1 + Y 2 ≠ 0 := ne_of_gt hY.1

/-- On `regularDomain p`, the VSV Michaelis-Menten denominator $\kappa_2 + y_u + y_1 + y_2$ is
non-zero. -/
theorem regularDomain_denom_κ₂_ne_zero {p : NondimParams} {Y : Fin 5 → ℝ}
    (hY : Y ∈ regularDomain p) : p.κ₂ + Y 0 + Y 1 + Y 2 ≠ 0 := ne_of_gt hY.2.1

/-- On `regularDomain p`, the B18R denominator $\theta_2 + y_1$ is non-zero. -/
theorem regularDomain_denom_θ₂_ne_zero {p : NondimParams} {Y : Fin 5 → ℝ}
    (hY : Y ∈ regularDomain p) : p.θ₂ + Y 1 ≠ 0 := ne_of_gt hY.2.2.1

/-- On `regularDomain p`, the synergy factor $1 + (\theta_1 / (\theta_2 + y_1)) y_2$ is strictly
positive. -/
theorem regularDomain_synergy_denom_pos {p : NondimParams} {Y : Fin 5 → ℝ}
    (hY : Y ∈ regularDomain p) : 0 < 1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2 := by
  have h1 : 0 < p.θ₂ + Y 1 := hY.2.2.1
  have h2 : 0 < p.θ₂ + Y 1 + p.θ₁ * Y 2 := hY.2.2.2
  have heq : 1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2 = (p.θ₂ + Y 1 + p.θ₁ * Y 2) / (p.θ₂ + Y 1) := by
    field_simp [h1.ne']
  rw [heq]; exact div_pos h2 h1

/-- On `regularDomain p`, the synergy factor $1 + (\theta_1 / (\theta_2 + y_1)) y_2$ is non-zero. -/
theorem regularDomain_synergy_denom_ne_zero {p : NondimParams} {Y : Fin 5 → ℝ}
    (hY : Y ∈ regularDomain p) : 1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2 ≠ 0 :=
  ne_of_gt (regularDomain_synergy_denom_pos hY)

/-- On `regularDomain p` with `p.IsPositive`, the effective VSV infection rate
$\beta_2 / (1 + (\theta_1 / (\theta_2 + y_1)) y_2)$ is strictly positive. -/
theorem regularDomain_effectiveBeta2_pos {p : NondimParams} (hp : p.IsPositive)
    {Y : Fin 5 → ℝ} (hY : Y ∈ regularDomain p) :
    0 < p.β₂ / (1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2) :=
  div_pos hp.β₂_pos (regularDomain_synergy_denom_pos hY)

/-- The 5-dimensional QSSA vector field `qssaVectorField p` is $C^n$ smooth (for any
$n \in \mathbb{N}_\infty^\top$, in particular $C^\infty$ and $C^1$) on the open regularity domain
`regularDomain p`. -/
theorem contDiffOn_qssaVectorField (p : NondimParams) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (qssaVectorField p) (regularDomain p) := by
  rw [contDiffOn_pi]; intro i
  have hc : ∀ j : Fin 5, ContDiffOn ℝ n (fun Y : Fin 5 → ℝ ↦ Y j) (regularDomain p) :=
    fun j ↦ (contDiff_apply ℝ (fun _ : Fin 5 ↦ ℝ) j).contDiffOn
  have hden₁ : ContDiffOn ℝ n (fun Y : Fin 5 → ℝ ↦ p.κ₁ + Y 0 + Y 1 + Y 2) (regularDomain p) :=
    ((contDiffOn_const.add (hc 0)).add (hc 1)).add (hc 2)
  have hden₂ : ContDiffOn ℝ n (fun Y : Fin 5 → ℝ ↦ p.κ₂ + Y 0 + Y 1 + Y 2) (regularDomain p) :=
    ((contDiffOn_const.add (hc 0)).add (hc 1)).add (hc 2)
  have hθ₂ : ContDiffOn ℝ n (fun Y : Fin 5 → ℝ ↦ p.θ₂ + Y 1) (regularDomain p) :=
    contDiffOn_const.add (hc 1)
  have hsyn_den : ContDiffOn ℝ n
      (fun Y : Fin 5 → ℝ ↦ 1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2) (regularDomain p) :=
    contDiffOn_const.add
      ((contDiffOn_const.div hθ₂ fun _ hY ↦ regularDomain_denom_θ₂_ne_zero hY).mul (hc 2))
  have hβ₂_eff : ContDiffOn ℝ n
      (fun Y : Fin 5 → ℝ ↦ p.β₂ / (1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2)) (regularDomain p) :=
    contDiffOn_const.div hsyn_den fun _ hY ↦ regularDomain_synergy_denom_ne_zero hY
  have hvv_inf : ContDiffOn ℝ n
      (fun Y : Fin 5 → ℝ ↦ p.β₁ * (Y 0 * Y 3) / (p.κ₁ + Y 0 + Y 1 + Y 2)) (regularDomain p) :=
    (contDiffOn_const.mul ((hc 0).mul (hc 3))).div hden₁
      fun _ hY ↦ regularDomain_denom_κ₁_ne_zero hY
  have hvsv_inf : ContDiffOn ℝ n
      (fun Y : Fin 5 → ℝ ↦
        (p.β₂ / (1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2)) * (Y 0 * Y 4) / (p.κ₂ + Y 0 + Y 1 + Y 2))
      (regularDomain p) :=
    (hβ₂_eff.mul ((hc 0).mul (hc 4))).div hden₂ fun _ hY ↦ regularDomain_denom_κ₂_ne_zero hY
  have hlog : ContDiffOn ℝ n
      (fun Y : Fin 5 → ℝ ↦ Y 0 * (1 - Y 0 - Y 1 - Y 2)) (regularDomain p) :=
    (hc 0).mul (((contDiffOn_const.sub (hc 0)).sub (hc 1)).sub (hc 2))
  fin_cases i
  · change ContDiffOn ℝ n (fun Y : Fin 5 → ℝ ↦ qssaVectorField p Y 0) (regularDomain p)
    simp only [qssaVectorField_apply_zero]; exact (hlog.sub hvv_inf).sub hvsv_inf
  · change ContDiffOn ℝ n (fun Y : Fin 5 → ℝ ↦ qssaVectorField p Y 1) (regularDomain p)
    simp only [qssaVectorField_apply_one]; exact hvv_inf.sub (contDiffOn_const.mul (hc 1))
  · change ContDiffOn ℝ n (fun Y : Fin 5 → ℝ ↦ qssaVectorField p Y 2) (regularDomain p)
    simp only [qssaVectorField_apply_two]; exact hvsv_inf.sub (contDiffOn_const.mul (hc 2))
  · change ContDiffOn ℝ n (fun Y : Fin 5 → ℝ ↦ qssaVectorField p Y 3) (regularDomain p)
    simp only [qssaVectorField_apply_three]
    exact ((contDiffOn_const.mul (hc 1)).sub hvv_inf).sub (contDiffOn_const.mul (hc 3))
  · change ContDiffOn ℝ n (fun Y : Fin 5 → ℝ ↦ qssaVectorField p Y 4) (regularDomain p)
    simp only [qssaVectorField_apply_four]
    exact ((contDiffOn_const.mul (hc 2)).sub hvsv_inf).sub (contDiffOn_const.mul (hc 4))

/-- The 5-dimensional QSSA vector field `qssaVectorField p` is $C^1$ on `regularDomain p`. -/
theorem contDiffOn_one_qssaVectorField (p : NondimParams) :
    ContDiffOn ℝ 1 (qssaVectorField p) (regularDomain p) := contDiffOn_qssaVectorField p 1

/-- The 5-dimensional QSSA vector field `qssaVectorField p` is continuous on `regularDomain p`. -/
theorem continuousOn_qssaVectorField (p : NondimParams) :
    ContinuousOn (qssaVectorField p) (regularDomain p) :=
  (contDiffOn_qssaVectorField p 0).continuousOn

/-- Generalized compact trapping region
$\Omega(M, B_1, B_2) = \{Y \in \mathbb{R}^5_+ \mid y_u + y_1 + y_2 \le M,\, x_1 \le B_1,\,
x_2 \le B_2\}$. -/
@[expose]
def generalBoundedDomain (M B₁ B₂ : ℝ) : Set (Fin 5 → ℝ) :=
  {Y ∈ nonnegOrthant | totalDimensionlessTumor Y ≤ M ∧ Y 3 ≤ B₁ ∧ Y 4 ≤ B₂}

/-- Definitional unfolding of `generalBoundedDomain`. -/
theorem generalBoundedDomain_def (M B₁ B₂ : ℝ) :
    generalBoundedDomain M B₁ B₂ =
      {Y ∈ nonnegOrthant | totalDimensionlessTumor Y ≤ M ∧ Y 3 ≤ B₁ ∧ Y 4 ≤ B₂} := rfl

/-- Characterization of membership in `generalBoundedDomain M B₁ B₂`. -/
@[simp, grind =]
theorem mem_generalBoundedDomain_iff (M B₁ B₂ : ℝ) (Y : Fin 5 → ℝ) :
    Y ∈ generalBoundedDomain M B₁ B₂ ↔
      Y ∈ nonnegOrthant ∧ totalDimensionlessTumor Y ≤ M ∧ Y 3 ≤ B₁ ∧ Y 4 ≤ B₂ := Iff.rfl

/-- Every state in `generalBoundedDomain M B₁ B₂` belongs to `nonnegOrthant`. -/
theorem generalBoundedDomain_subset_nonnegOrthant (M B₁ B₂ : ℝ) :
    generalBoundedDomain M B₁ B₂ ⊆ nonnegOrthant := fun _ hY ↦ hY.1

/-- For `p.IsPositive`, `generalBoundedDomain M B₁ B₂` is contained in `regularDomain p`. -/
theorem generalBoundedDomain_subset_regularDomain {p : NondimParams} (hp : p.IsPositive)
    (M B₁ B₂ : ℝ) : generalBoundedDomain M B₁ B₂ ⊆ regularDomain p :=
  (generalBoundedDomain_subset_nonnegOrthant M B₁ B₂).trans (nonnegOrthant_subset_regularDomain hp)

/-- The trapping domain `generalBoundedDomain M B₁ B₂` is closed in $\mathbb{R}^5$. -/
theorem isClosed_generalBoundedDomain (M B₁ B₂ : ℝ) :
    IsClosed (generalBoundedDomain M B₁ B₂) := by
  have h1 : IsClosed {Y : Fin 5 → ℝ | totalDimensionlessTumor Y ≤ M} := by
    simp only [totalDimensionlessTumor_def]; exact isClosed_le (by fun_prop) continuous_const
  have h2 : IsClosed {Y : Fin 5 → ℝ | Y 3 ≤ B₁} :=
    isClosed_le (continuous_apply 3) continuous_const
  have h3 : IsClosed {Y : Fin 5 → ℝ | Y 4 ≤ B₂} :=
    isClosed_le (continuous_apply 4) continuous_const
  exact isClosed_nonnegOrthant.inter (h1.inter (h2.inter h3))

/-- The trapping domain `generalBoundedDomain M B₁ B₂` is compact in $\mathbb{R}^5$. -/
theorem isCompact_generalBoundedDomain (M B₁ B₂ : ℝ) :
    IsCompact (generalBoundedDomain M B₁ B₂) := by
  let B : ℝ := max M (max B₁ B₂)
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin 5 ↦ Icc (0 : ℝ) B) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_generalBoundedDomain M B₁ B₂) ?_
  intro Y ⟨hnn, htot, h3, h4⟩ i _
  have hcoords := coord_le_totalDimensionlessTumor hnn
  have hM : M ≤ B := le_max_left _ _
  have hB₁ : B₁ ≤ B := (le_max_left B₁ B₂).trans (le_max_right M _)
  have hB₂ : B₂ ≤ B := (le_max_right B₁ B₂).trans (le_max_right M _)
  refine ⟨hnn i, ?_⟩
  fin_cases i
  · exact hcoords.1.trans (htot.trans hM)
  · exact hcoords.2.1.trans (htot.trans hM)
  · exact hcoords.2.2.trans (htot.trans hM)
  · exact h3.trans hB₁
  · exact h4.trans hB₂

/-- The trapping domain `generalBoundedDomain M B₁ B₂` is bounded in $\mathbb{R}^5$. -/
theorem isBounded_generalBoundedDomain (M B₁ B₂ : ℝ) :
    Bornology.IsBounded (generalBoundedDomain M B₁ B₂) :=
  (isCompact_generalBoundedDomain M B₁ B₂).isBounded

/-- The biologically meaningful bounded invariant domain
$\Omega(p) = \{Y \in \mathbb{R}^5_+ \mid y_u + y_1 + y_2 \le 1,\, x_1 \le b_1 / \delta_1,\,
x_2 \le b_2 / \delta_2\}$ of the 5-dimensional dimensionless QSSA model. -/
@[expose]
noncomputable def boundedDomain (p : NondimParams) : Set (Fin 5 → ℝ) :=
  generalBoundedDomain 1 (p.b₁ / p.δ₁) (p.b₂ / p.δ₂)

/-- Definitional unfolding of `boundedDomain`. -/
theorem boundedDomain_def (p : NondimParams) :
    boundedDomain p =
      {Y ∈ nonnegOrthant |
        totalDimensionlessTumor Y ≤ 1 ∧ Y 3 ≤ p.b₁ / p.δ₁ ∧ Y 4 ≤ p.b₂ / p.δ₂} := rfl

/-- Characterization of membership in `boundedDomain p`. -/
@[simp, grind =]
theorem mem_boundedDomain_iff (p : NondimParams) (Y : Fin 5 → ℝ) :
    Y ∈ boundedDomain p ↔
      Y ∈ nonnegOrthant ∧
        totalDimensionlessTumor Y ≤ 1 ∧ Y 3 ≤ p.b₁ / p.δ₁ ∧ Y 4 ≤ p.b₂ / p.δ₂ := Iff.rfl

/-- Explicit coordinate characterization of membership in `boundedDomain p`. -/
theorem mem_boundedDomain_iff_coords (p : NondimParams) (Y : Fin 5 → ℝ) :
    Y ∈ boundedDomain p ↔
      (∀ i, 0 ≤ Y i) ∧ Y 0 + Y 1 + Y 2 ≤ 1 ∧ Y 3 ≤ p.b₁ / p.δ₁ ∧ Y 4 ≤ p.b₂ / p.δ₂ := Iff.rfl

/-- Every state in `boundedDomain p` belongs to `nonnegOrthant`. -/
theorem boundedDomain_subset_nonnegOrthant (p : NondimParams) :
    boundedDomain p ⊆ nonnegOrthant :=
  generalBoundedDomain_subset_nonnegOrthant 1 (p.b₁ / p.δ₁) (p.b₂ / p.δ₂)

/-- For `p.IsPositive`, `boundedDomain p` is contained in `regularDomain p`. -/
theorem boundedDomain_subset_regularDomain {p : NondimParams} (hp : p.IsPositive) :
    boundedDomain p ⊆ regularDomain p :=
  generalBoundedDomain_subset_regularDomain hp 1 (p.b₁ / p.δ₁) (p.b₂ / p.δ₂)

/-- The domain `boundedDomain p` is closed in $\mathbb{R}^5$. -/
theorem isClosed_boundedDomain (p : NondimParams) : IsClosed (boundedDomain p) :=
  isClosed_generalBoundedDomain 1 (p.b₁ / p.δ₁) (p.b₂ / p.δ₂)

/-- The domain `boundedDomain p` is compact in $\mathbb{R}^5$. -/
theorem isCompact_boundedDomain (p : NondimParams) : IsCompact (boundedDomain p) :=
  isCompact_generalBoundedDomain 1 (p.b₁ / p.δ₁) (p.b₂ / p.δ₂)

/-- The domain `boundedDomain p` is bounded in $\mathbb{R}^5$. -/
theorem isBounded_boundedDomain (p : NondimParams) :
    Bornology.IsBounded (boundedDomain p) :=
  isBounded_generalBoundedDomain 1 (p.b₁ / p.δ₁) (p.b₂ / p.δ₂)

/-! ### Section 2: Quasi-Positivity and Positivity / Non-Negativity Invariance -/

/-- Tangential quasi-positivity barrier property of `qssaVectorField`: for positive dimensionless
parameters `p.IsPositive` and any state $Y \in \mathbb{R}^5_+$, if the $i$-th coordinate $Y_i$
vanishes, then the $i$-th component of the vector field `qssaVectorField p Y i` is non-negative. -/
theorem qssaVectorField_nonneg_of_coord_eq_zero {p : NondimParams} (hp : p.IsPositive)
    {Y : Fin 5 → ℝ} (hY : Y ∈ nonnegOrthant) (i : Fin 5) (hi : Y i = 0) :
    0 ≤ qssaVectorField p Y i := by
  have hreg : Y ∈ regularDomain p := nonnegOrthant_subset_regularDomain hp hY
  have h0 := hY 0; have h1 := hY 1; have h2 := hY 2; have h3 := hY 3; have h4 := hY 4
  have hden₁ : 0 < p.κ₁ + Y 0 + Y 1 + Y 2 := hreg.1
  have hden₂ : 0 < p.κ₂ + Y 0 + Y 1 + Y 2 := hreg.2.1
  have hβ₁ := hp.β₁_pos; have hb₁ := hp.b₁_pos; have hb₂ := hp.b₂_pos
  have hβ₂_eff : 0 < p.β₂ / (1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2) :=
    regularDomain_effectiveBeta2_pos hp hreg
  fin_cases i
  · change 0 ≤ qssaVectorField p Y 0; change Y 0 = 0 at hi
    simp [qssaVectorField_apply_zero, hi]
  · change 0 ≤ qssaVectorField p Y 1; change Y 1 = 0 at hi
    have hmul : p.a₁ * Y 1 = 0 := by rw [hi, mul_zero]
    rw [qssaVectorField_apply_one, hmul, sub_zero]; positivity
  · change 0 ≤ qssaVectorField p Y 2; change Y 2 = 0 at hi
    have hmul : p.a₂ * Y 2 = 0 := by rw [hi, mul_zero]
    rw [qssaVectorField_apply_two, hmul, sub_zero]; positivity
  · change 0 ≤ qssaVectorField p Y 3; change Y 3 = 0 at hi
    rw [qssaVectorField_apply_three, hi]; simp only [mul_zero, zero_div, sub_zero]; positivity
  · change 0 ≤ qssaVectorField p Y 4; change Y 4 = 0 at hi
    rw [qssaVectorField_apply_four, hi]; simp only [mul_zero, zero_div, sub_zero]; positivity

/-- Boundary product identity: when $Y_i = 0$, the product $Y_i \cdot F_i(Y)$ vanishes (and in
particular satisfies $Y_i \cdot F_i(Y) \ge 0$). -/
theorem mul_qssaVectorField_eq_zero_of_coord_eq_zero (p : NondimParams) (Y : Fin 5 → ℝ)
    (i : Fin 5) (hi : Y i = 0) : Y i * qssaVectorField p Y i = 0 := by rw [hi, zero_mul]

private lemma hasDerivWithinAt_coord {Y : ℝ → Fin 5 → ℝ} {v : Fin 5 → ℝ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt Y v s t) (i : Fin 5) : HasDerivWithinAt (fun r ↦ Y r i) (v i) s t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt
    t h

private lemma hasDerivAt_coord {Y : ℝ → Fin 5 → ℝ} {v : Fin 5 → ℝ} {t : ℝ}
    (h : HasDerivAt Y v t) (i : Fin 5) : HasDerivAt (fun r ↦ Y r i) (v i) t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t h

private lemma restrict_qssaSolution_Icc {p : NondimParams} {Y : ℝ → Fin 5 → ℝ} {t_max t : ℝ}
    (hY : ∀ s ∈ Icc 0 t_max, Y s ∈ regularDomain p ∧
      HasDerivWithinAt Y (qssaVectorField p (Y s)) (Icc 0 t_max) s) (ht : t ∈ Icc 0 t_max) :
    ContinuousOn Y (Icc 0 t) ∧ (∀ s ∈ Icc 0 t, Y s ∈ regularDomain p) ∧
      ∀ s ∈ Ico 0 t, HasDerivWithinAt Y (qssaVectorField p (Y s)) (Ici s) s := by
  have hsub : Icc 0 t ⊆ Icc 0 t_max := Icc_subset_Icc_right ht.2
  refine ⟨fun s hs ↦ ((hY s (hsub hs)).2.continuousWithinAt).mono hsub,
    fun s hs ↦ (hY s (hsub hs)).1, fun s hs ↦ ?_⟩
  have hnhds : Icc 0 t_max ∈ 𝓝[Ici s] s :=
    mem_of_superset (inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds (hs.2.trans_le ht.2)))
      fun r hr ↦ ⟨hs.1.trans hr.1, hr.2.le⟩
  exact ((hY s (hsub (Ico_subset_Icc_self hs))).2).mono_of_mem_nhdsWithin hnhds

private lemma restrict_qssaSolution_Ico {p : NondimParams} {Y : ℝ → Fin 5 → ℝ} {T t : ℝ}
    (hY : ∀ s ∈ Ico 0 T, Y s ∈ regularDomain p ∧
      HasDerivWithinAt Y (qssaVectorField p (Y s)) (Ici 0) s) (ht : t ∈ Ico 0 T) :
    ContinuousOn Y (Icc 0 t) ∧ (∀ s ∈ Icc 0 t, Y s ∈ regularDomain p) ∧
      ∀ s ∈ Ico 0 t, HasDerivWithinAt Y (qssaVectorField p (Y s)) (Ici s) s := by
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  exact ⟨fun s hs ↦ ((hY s (hsub hs)).2.continuousWithinAt).mono Icc_subset_Ici_self,
    fun s hs ↦ (hY s (hsub hs)).1,
    fun s hs ↦ ((hY s (hsub (Ico_subset_Icc_self hs))).2).mono (Ici_subset_Ici.mpr hs.1)⟩

/-- Scalar multiplicative ODE non-negativity and strict positivity on `[0, t₁]`: if `u` and `g`
are continuous on `[0, t₁]` (`0 ≤ t₁`) and `u' s = u s * g s` along right derivatives on `[0, t₁)`,
then `0 ≤ u 0` implies `0 ≤ u t₁`, and `0 < u 0` implies `0 < u t₁`. -/
private lemma nonneg_and_pos_of_hasDerivWithinAt_mul_Icc {u g : ℝ → ℝ} {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (hu : ContinuousOn u (Icc 0 t₁)) (hg : ContinuousOn g (Icc 0 t₁))
    (hud : ∀ s ∈ Ico 0 t₁, HasDerivWithinAt u (u s * g s) (Ici s) s) :
    (0 ≤ u 0 → 0 ≤ u t₁) ∧ (0 < u 0 → 0 < u t₁) := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn hg.abs).bddAbove
  let M : ℝ := max M₀ 0
  have hM_abs : ∀ s ∈ Icc 0 t₁, |g s| ≤ M := fun s hs ↦
    (hM₀ ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  have hnn_all : 0 ≤ u 0 → ∀ s ∈ Icc 0 t₁, 0 ≤ u s := by
    intro hu0
    have hIco : ∀ s ∈ Ico 0 t₁, 0 ≤ u s := fun s hs ↦ by
      let w : ℝ → ℝ := fun r ↦ -u r * Real.exp (-M * r)
      let w' : ℝ → ℝ := fun r ↦ (-u r * (g r - M)) * Real.exp (-M * r)
      have hw_cont : ContinuousOn w (Ico 0 t₁) :=
        (hu.mono Ico_subset_Icc_self).neg.mul (Continuous.continuousOn (by fun_prop))
      have hw_deriv : ∀ r ∈ Ico 0 t₁, HasDerivWithinAt w (w' r) (Ici r) r := fun r hr ↦ by
        have hexp : HasDerivAt (fun τ ↦ Real.exp (-M * τ)) (-M * Real.exp (-M * r)) r := by
          simpa [mul_comm] using ((hasDerivAt_id' r).const_mul (-M)).exp
        exact ((hud r hr).neg.mul hexp.hasDerivWithinAt).congr_deriv
          (by simp only [Pi.neg_apply, neg_mul, w']; ring)
      have hw_dec : ∀ r ∈ Ico 0 t₁, 0 < w r → w' r ≤ 0 := fun r hr hwr ↦ by
        have hur : -u r > 0 := by
          by_contra hle
          have : w r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (Real.exp_pos _).le
          linarith
        have hgm : g r - M ≤ 0 := by
          have := (abs_le.mp (hM_abs r (Ico_subset_Icc_self hr))).2; linarith
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hur.le hgm) (Real.exp_pos _).le
      have hws : w s ≤ 0 :=
        ODE.le_of_hasDerivWithinAt_nonpos_of_gt hw_cont hw_deriv (by simp [w, hu0]) hw_dec s hs
      by_contra hneg
      have : 0 < w s := mul_pos (by linarith) (Real.exp_pos (-M * s))
      linarith
    intro s hs; rcases eq_or_lt_of_le hs.2 with hst | hlt
    · subst s; rcases eq_or_lt_of_le ht₁ with ht0 | ht₁_pos
      · rw [← ht0]; exact hu0
      · have hcont : ContinuousWithinAt u (Ico 0 t₁) t₁ :=
          (hu t₁ ⟨ht₁, le_rfl⟩).mono Ico_subset_Icc_self
        have hne : (𝓝[Ico 0 t₁] t₁).NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT ht₁_pos]; infer_instance
        exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun r hr ↦ hIco r hr)
    · exact hIco s ⟨hs.1, hlt⟩
  refine ⟨fun hu0 ↦ hnn_all hu0 t₁ ⟨ht₁, le_rfl⟩, fun hu0 ↦ ?_⟩
  have hnn := hnn_all hu0.le
  let z : ℝ → ℝ := fun r ↦ -u r * Real.exp (M * r)
  let z' : ℝ → ℝ := fun r ↦ (-u r * (g r + M)) * Real.exp (M * r)
  have hz_cont : ContinuousOn z (Icc 0 t₁) :=
    hu.neg.mul (Continuous.continuousOn (by fun_prop))
  have hz_deriv : ∀ r ∈ Ico 0 t₁, HasDerivWithinAt z (z' r) (Ici r) r := fun r hr ↦ by
    have hexp : HasDerivAt (fun τ ↦ Real.exp (M * τ)) (M * Real.exp (M * r)) r := by
      simpa [mul_comm] using ((hasDerivAt_id' r).const_mul M).exp
    exact ((hud r hr).neg.mul hexp.hasDerivWithinAt).congr_deriv
      (by simp only [Pi.neg_apply, z']; ring)
  have hz_le : ∀ r ∈ Ico 0 t₁, z' r ≤ -0 * z r := fun r hr ↦ by
    simp only [neg_zero, zero_mul]
    have hur : 0 ≤ u r := hnn r (Ico_subset_Icc_self hr)
    have hgm : 0 ≤ g r + M := by
      have := (abs_le.mp (hM_abs r (Ico_subset_Icc_self hr))).1; linarith
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (Real.exp_pos _).le
  have hzt₁ := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    hz_cont hz_deriv hz_le ⟨ht₁, le_rfl⟩
  simp only [z, zero_mul, mul_zero, neg_zero, Real.exp_zero, mul_one] at hzt₁
  by_contra hle
  have : 0 ≤ -u t₁ * Real.exp (M * t₁) := mul_nonneg (by linarith) (Real.exp_pos (M * t₁)).le
  linarith

/-- Cooperative 2D differential inequality positivity lemma on `[0, t₁]`: if `(y, x)` satisfies
`y' s ≥ c s * x s - a * y s` and `x' s ≥ b * y s - (c s + δ) * x s` with `c s ≥ 0`, `b ≥ 0`,
`y 0 ≥ 0`, and `x 0 > 0`, then `y t₁ ≥ 0` and `x t₁ > 0`. -/
private lemma cooperative_pair_pos_of_deriv_ge {y y' x x' c : ℝ → ℝ} {a b δ t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (hb : 0 ≤ b)
    (hy : ContinuousOn y (Icc 0 t₁)) (hx : ContinuousOn x (Icc 0 t₁))
    (hc : ContinuousOn c (Icc 0 t₁)) (hc_nn : ∀ s ∈ Icc 0 t₁, 0 ≤ c s)
    (hyd : ∀ s ∈ Ico 0 t₁, HasDerivWithinAt y (y' s) (Ici s) s)
    (hxd : ∀ s ∈ Ico 0 t₁, HasDerivWithinAt x (x' s) (Ici s) s)
    (hy_ge : ∀ s ∈ Ico 0 t₁, c s * x s - a * y s ≤ y' s)
    (hx_ge : ∀ s ∈ Ico 0 t₁, b * y s - (c s + δ) * x s ≤ x' s)
    (hy0 : 0 ≤ y 0) (hx0 : 0 < x 0) :
    0 ≤ y t₁ ∧ 0 < x t₁ := by
  have hstep : ∀ τ ∈ Icc 0 t₁, (∀ s ∈ Ico 0 τ, 0 ≤ x s) →
      (∀ s ∈ Icc 0 τ, 0 ≤ y s) ∧ 0 < x τ := fun τ hτ hx_nn ↦ by
    have hy_nn : ∀ s ∈ Icc 0 τ, 0 ≤ y s := fun s hs ↦ by
      have hsub : Icc 0 τ ⊆ Icc 0 t₁ := Icc_subset_Icc_right hτ.2
      have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
        (V := fun r ↦ -y r) (V' := fun r ↦ -y' r) (a := 0) (b := τ) (lam := a)
        (hy.mono hsub).neg (fun r hr ↦ (hyd r ⟨hr.1, hr.2.trans_le hτ.2⟩).neg)
        (fun r hr ↦ by
          have hr_t₁ : r ∈ Ico 0 t₁ := ⟨hr.1, hr.2.trans_le hτ.2⟩
          have hcx : 0 ≤ c r * x r :=
            mul_nonneg (hc_nn r (Ico_subset_Icc_self hr_t₁)) (hx_nn r hr)
          linarith [hy_ge r hr_t₁]) hs
      have h0 : (-y 0) * Real.exp (-(a * (s - 0))) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
      linarith
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
      ((hc.mono (Icc_subset_Icc_right hτ.2)).add continuousOn_const)).bddAbove
    have hxτ_le := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      (V := fun r ↦ -x r) (V' := fun r ↦ -x' r) (a := 0) (b := τ) (lam := M)
      (hx.mono (Icc_subset_Icc_right hτ.2)).neg
      (fun r hr ↦ (hxd r ⟨hr.1, hr.2.trans_le hτ.2⟩).neg)
      (fun r hr ↦ by
        have hr_t₁ : r ∈ Ico 0 t₁ := ⟨hr.1, hr.2.trans_le hτ.2⟩
        have hby : 0 ≤ b * y r := mul_nonneg hb (hy_nn r (Ico_subset_Icc_self hr))
        have hM_r : c r + δ ≤ M := hM ⟨r, Ico_subset_Icc_self hr, rfl⟩
        have hcx : (c r + δ) * x r ≤ M * x r := mul_le_mul_of_nonneg_right hM_r (hx_nn r hr)
        have hMx : -M * (-x r) = M * x r := by ring
        linarith [hx_ge r hr_t₁]) ⟨hτ.1, le_rfl⟩
    have hneg : (-x 0) * Real.exp (-(M * (τ - 0))) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)
    exact ⟨hy_nn, by linarith⟩
  have hx_all : ∀ s ∈ Icc 0 t₁, 0 < x s := fun s₁ hs₁ ↦ by
    by_contra hnot
    let S : Set ℝ := {s ∈ Icc 0 t₁ | x s ≤ 0}
    have hS_closed : IsClosed S := hx.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let τ : ℝ := sInf S
    have hτ_mem : τ ∈ S :=
      hS_closed.csInf_mem ⟨s₁, hs₁, not_lt.mp hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
    have hbefore : ∀ s ∈ Ico 0 τ, 0 ≤ x s := fun s hs ↦ by
      by_contra hneg
      exact (not_le_of_gt hs.2)
        (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hτ_mem.1.2⟩, (not_le.mp hneg).le⟩)
    linarith [(hstep τ hτ_mem.1 hbefore).2, hτ_mem.2]
  have hfin := hstep t₁ ⟨ht₁, le_rfl⟩ (fun s hs ↦ (hx_all s (Ico_subset_Icc_self hs)).le)
  exact ⟨hfin.1 t₁ ⟨ht₁, le_rfl⟩, hfin.2⟩

/-- Cooperative 2D differential inequality non-negativity lemma on `[0, t₁]`: if `(y, x)` satisfies
`y' s ≥ c s * x s - a * y s` and `x' s ≥ b * y s - (c s + δ) * x s` with `c s ≥ 0`, `b ≥ 0`,
`y 0 ≥ 0`, and `x 0 ≥ 0`, then `y t₁ ≥ 0` and `x t₁ ≥ 0`. -/
private lemma cooperative_pair_nonneg_of_deriv_ge {y y' x x' c : ℝ → ℝ} {a b δ t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (hb : 0 ≤ b)
    (hy : ContinuousOn y (Icc 0 t₁)) (hx : ContinuousOn x (Icc 0 t₁))
    (hc : ContinuousOn c (Icc 0 t₁)) (hc_nn : ∀ s ∈ Icc 0 t₁, 0 ≤ c s)
    (hyd : ∀ s ∈ Ico 0 t₁, HasDerivWithinAt y (y' s) (Ici s) s)
    (hxd : ∀ s ∈ Ico 0 t₁, HasDerivWithinAt x (x' s) (Ici s) s)
    (hy_ge : ∀ s ∈ Ico 0 t₁, c s * x s - a * y s ≤ y' s)
    (hx_ge : ∀ s ∈ Ico 0 t₁, b * y s - (c s + δ) * x s ≤ x' s)
    (hy0 : 0 ≤ y 0) (hx0 : 0 ≤ x 0) :
    0 ≤ y t₁ ∧ 0 ≤ x t₁ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  let L : ℝ := max (C - a) (b - δ)
  have hε : ∀ ε > 0,
      0 ≤ y t₁ + ε * Real.exp (L * t₁) ∧ 0 < x t₁ + ε * Real.exp (L * t₁) := fun ε hε ↦ by
    let yε : ℝ → ℝ := fun s ↦ y s + ε * Real.exp (L * s)
    let yε' : ℝ → ℝ := fun s ↦ y' s + ε * (L * Real.exp (L * s))
    let xε : ℝ → ℝ := fun s ↦ x s + ε * Real.exp (L * s)
    let xε' : ℝ → ℝ := fun s ↦ x' s + ε * (L * Real.exp (L * s))
    have hexp_cont : ContinuousOn (fun s ↦ ε * Real.exp (L * s)) (Icc 0 t₁) :=
      Continuous.continuousOn (by fun_prop)
    have hexp_d : ∀ s : ℝ, HasDerivAt (fun r ↦ ε * Real.exp (L * r))
        (ε * (L * Real.exp (L * s))) s := fun s ↦ by
      have h1 : HasDerivAt (fun r ↦ Real.exp (L * r)) (L * Real.exp (L * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id' s).const_mul L).exp
      exact h1.const_mul ε
    exact cooperative_pair_pos_of_deriv_ge (y := yε) (y' := yε') (x := xε) (x' := xε')
      (c := c) (a := a) (b := b) (δ := δ) (t₁ := t₁) ht₁ hb
      (hy.add hexp_cont) (hx.add hexp_cont) hc hc_nn
      (fun s hs ↦ (hyd s hs).add (hexp_d s).hasDerivWithinAt)
      (fun s hs ↦ (hxd s hs).add (hexp_d s).hasDerivWithinAt)
      (fun s hs ↦ by
        have hCs : c s ≤ C := hC ⟨s, Ico_subset_Icc_self hs, rfl⟩
        have hL : c s - a ≤ L := (sub_le_sub_right hCs a).trans (le_max_left _ _)
        have hpos : 0 ≤ ε * (L + a - c s) * Real.exp (L * s) :=
          mul_nonneg (mul_nonneg hε.le (by linarith)) (Real.exp_pos _).le
        dsimp only [yε, yε', xε]; linarith [hy_ge s hs])
      (fun s hs ↦ by
        have hcs_nn : 0 ≤ c s := hc_nn s (Ico_subset_Icc_self hs)
        have hL : b - δ ≤ L := le_max_right _ _
        have hpos : 0 ≤ ε * (L + c s + δ - b) * Real.exp (L * s) :=
          mul_nonneg (mul_nonneg hε.le (by linarith)) (Real.exp_pos _).le
        dsimp only [yε, xε, xε']; linarith [hx_ge s hs])
      (by dsimp only [yε]; simp only [mul_zero, Real.exp_zero, mul_one]; linarith)
      (by dsimp only [xε]; simp only [mul_zero, Real.exp_zero, mul_one]; linarith)
  have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have htend_y : Tendsto (fun ε : ℝ ↦ y t₁ + ε * Real.exp (L * t₁)) (𝓝[>] 0) (𝓝 (y t₁)) := by
    simpa using tendsto_const_nhds.add (hid.mul_const (Real.exp (L * t₁)))
  have htend_x : Tendsto (fun ε : ℝ ↦ x t₁ + ε * Real.exp (L * t₁)) (𝓝[>] 0) (𝓝 (x t₁)) := by
    simpa using tendsto_const_nhds.add (hid.mul_const (Real.exp (L * t₁)))
  exact ⟨ge_of_tendsto htend_y (eventually_nhdsWithin_of_forall fun ε hε_pos ↦ (hε ε hε_pos).1),
    ge_of_tendsto htend_x (eventually_nhdsWithin_of_forall fun ε hε_pos ↦ (hε ε hε_pos).2.le)⟩

/-- Core trajectory positivity and non-negativity lemma on a compact interval `[0, t]`: along any
curve `Y : ℝ → Fin 5 → ℝ` continuous on `[0, t]` (`0 ≤ t`), staying in `regularDomain p`, and
solving `Y' s = qssaVectorField p (Y s)` along right derivatives on `[0, t)`:
1. If `0 ≤ Y 0 0`, then `0 ≤ Y t 0` (and if `0 < Y 0 0`, then `0 < Y t 0`).
2. If `Y 0 ∈ nonnegOrthant`, then `Y t ∈ nonnegOrthant`.
3. If `Y 0 ∈ posVirusDomain`, then `Y t ∈ posVirusDomain`. -/
theorem positivity_and_nonneg_of_qssaSolution_Icc {p : NondimParams} (hp : p.IsPositive)
    {Y : ℝ → Fin 5 → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hY_cont : ContinuousOn Y (Icc 0 t))
    (hY_reg : ∀ s ∈ Icc 0 t, Y s ∈ regularDomain p)
    (hY_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt Y (qssaVectorField p (Y s)) (Ici s) s) :
    (0 ≤ Y 0 0 → 0 ≤ Y t 0) ∧
      (0 < Y 0 0 → 0 < Y t 0) ∧
      (Y 0 ∈ nonnegOrthant → Y t ∈ nonnegOrthant) ∧
      (Y 0 ∈ posVirusDomain → Y t ∈ posVirusDomain) := by
  have hc : ∀ i : Fin 5, ContinuousOn (fun s ↦ Y s i) (Icc 0 t) :=
    fun i ↦ (continuous_apply i).comp_continuousOn hY_cont
  have hden₁_cont : ContinuousOn (fun s ↦ p.κ₁ + Y s 0 + Y s 1 + Y s 2) (Icc 0 t) :=
    (((continuousOn_const.add (hc 0)).add (hc 1)).add (hc 2))
  have hden₂_cont : ContinuousOn (fun s ↦ p.κ₂ + Y s 0 + Y s 1 + Y s 2) (Icc 0 t) :=
    (((continuousOn_const.add (hc 0)).add (hc 1)).add (hc 2))
  have hθ₂_cont : ContinuousOn (fun s ↦ p.θ₂ + Y s 1) (Icc 0 t) := continuousOn_const.add (hc 1)
  have hsyn_cont : ContinuousOn (fun s ↦ 1 + (p.θ₁ / (p.θ₂ + Y s 1)) * Y s 2) (Icc 0 t) :=
    continuousOn_const.add
      ((continuousOn_const.div hθ₂_cont fun s hs ↦ regularDomain_denom_θ₂_ne_zero (hY_reg s hs)).mul
        (hc 2))
  have hβ₂_cont : ContinuousOn
      (fun s ↦ p.β₂ / (1 + (p.θ₁ / (p.θ₂ + Y s 1)) * Y s 2)) (Icc 0 t) :=
    continuousOn_const.div hsyn_cont fun s hs ↦ regularDomain_synergy_denom_ne_zero (hY_reg s hs)
  let g₀ : ℝ → ℝ := fun s ↦
    (1 - Y s 0 - Y s 1 - Y s 2) -
      p.β₁ * Y s 3 / (p.κ₁ + Y s 0 + Y s 1 + Y s 2) -
      (p.β₂ / (1 + (p.θ₁ / (p.θ₂ + Y s 1)) * Y s 2)) * Y s 4 / (p.κ₂ + Y s 0 + Y s 1 + Y s 2)
  have hg₀_cont : ContinuousOn g₀ (Icc 0 t) := by
    refine (((((continuousOn_const.sub (hc 0)).sub (hc 1)).sub (hc 2)).sub ?_).sub ?_)
    · exact (continuousOn_const.mul (hc 3)).div hden₁_cont
        fun s hs ↦ regularDomain_denom_κ₁_ne_zero (hY_reg s hs)
    · exact (hβ₂_cont.mul (hc 4)).div hden₂_cont
        fun s hs ↦ regularDomain_denom_κ₂_ne_zero (hY_reg s hs)
  have hY0_d : ∀ s ∈ Ico 0 t, HasDerivWithinAt (fun r ↦ Y r 0) (Y s 0 * g₀ s) (Ici s) s :=
    fun s hs ↦ (hasDerivWithinAt_coord (hY_deriv s hs) 0).congr_deriv
      (by simp only [qssaVectorField_apply_zero, g₀]; ring)
  have h0_step : ∀ τ ∈ Icc 0 t, (0 ≤ Y 0 0 → 0 ≤ Y τ 0) ∧ (0 < Y 0 0 → 0 < Y τ 0) :=
    fun τ hτ ↦ nonneg_and_pos_of_hasDerivWithinAt_mul_Icc hτ.1
      ((hc 0).mono (Icc_subset_Icc_right hτ.2)) (hg₀_cont.mono (Icc_subset_Icc_right hτ.2))
      (fun s hs ↦ hY0_d s ⟨hs.1, hs.2.trans_le hτ.2⟩)
  let c₁ : ℝ → ℝ := fun s ↦ p.β₁ * Y s 0 / (p.κ₁ + Y s 0 + Y s 1 + Y s 2)
  let c₂ : ℝ → ℝ := fun s ↦
    (p.β₂ / (1 + (p.θ₁ / (p.θ₂ + Y s 1)) * Y s 2)) * Y s 0 / (p.κ₂ + Y s 0 + Y s 1 + Y s 2)
  have hc₁_cont : ContinuousOn c₁ (Icc 0 t) :=
    (continuousOn_const.mul (hc 0)).div hden₁_cont
      fun s hs ↦ regularDomain_denom_κ₁_ne_zero (hY_reg s hs)
  have hc₂_cont : ContinuousOn c₂ (Icc 0 t) :=
    (hβ₂_cont.mul (hc 0)).div hden₂_cont
      fun s hs ↦ regularDomain_denom_κ₂_ne_zero (hY_reg s hs)
  have hc₁_nn : 0 ≤ Y 0 0 → ∀ s ∈ Icc 0 t, 0 ≤ c₁ s := fun h0 s hs ↦ by
    have hy0s : 0 ≤ Y s 0 := (h0_step s hs).1 h0
    have hden : 0 < p.κ₁ + Y s 0 + Y s 1 + Y s 2 := (hY_reg s hs).1
    have hβ₁ : 0 < p.β₁ := hp.β₁_pos
    dsimp only [c₁]; positivity
  have hc₂_nn : 0 ≤ Y 0 0 → ∀ s ∈ Icc 0 t, 0 ≤ c₂ s := fun h0 s hs ↦ by
    have hy0s : 0 ≤ Y s 0 := (h0_step s hs).1 h0
    have hden : 0 < p.κ₂ + Y s 0 + Y s 1 + Y s 2 := (hY_reg s hs).2.1
    have hβ₂s : 0 < p.β₂ / (1 + (p.θ₁ / (p.θ₂ + Y s 1)) * Y s 2) :=
      regularDomain_effectiveBeta2_pos hp (hY_reg s hs)
    dsimp only [c₂]; positivity
  have hY1_d : ∀ s ∈ Ico 0 t,
      HasDerivWithinAt (fun r ↦ Y r 1) (c₁ s * Y s 3 - p.a₁ * Y s 1) (Ici s) s := fun s hs ↦
    (hasDerivWithinAt_coord (hY_deriv s hs) 1).congr_deriv
      (by simp only [qssaVectorField_apply_one, c₁]; ring)
  have hY3_d : ∀ s ∈ Ico 0 t,
      HasDerivWithinAt (fun r ↦ Y r 3) (p.b₁ * Y s 1 - (c₁ s + p.δ₁) * Y s 3) (Ici s) s :=
    fun s hs ↦ (hasDerivWithinAt_coord (hY_deriv s hs) 3).congr_deriv
      (by simp only [qssaVectorField_apply_three, c₁]; ring)
  have hY2_d : ∀ s ∈ Ico 0 t,
      HasDerivWithinAt (fun r ↦ Y r 2) (c₂ s * Y s 4 - p.a₂ * Y s 2) (Ici s) s := fun s hs ↦
    (hasDerivWithinAt_coord (hY_deriv s hs) 2).congr_deriv
      (by simp only [qssaVectorField_apply_two, c₂]; ring)
  have hY4_d : ∀ s ∈ Ico 0 t,
      HasDerivWithinAt (fun r ↦ Y r 4) (p.b₂ * Y s 2 - (c₂ s + p.δ₂) * Y s 4) (Ici s) s :=
    fun s hs ↦ (hasDerivWithinAt_coord (hY_deriv s hs) 4).congr_deriv
      (by simp only [qssaVectorField_apply_four, c₂]; ring)
  refine ⟨(h0_step t ⟨ht, le_rfl⟩).1, (h0_step t ⟨ht, le_rfl⟩).2, ?_, ?_⟩
  · intro hY0; rw [mem_nonnegOrthant_iff_coords] at hY0 ⊢
    rcases hY0 with ⟨h0, h1, h2, h3, h4⟩
    have h13 := cooperative_pair_nonneg_of_deriv_ge ht hp.b₁_pos.le (hc 1) (hc 3) hc₁_cont
      (hc₁_nn h0) hY1_d hY3_d (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) h1 h3
    have h24 := cooperative_pair_nonneg_of_deriv_ge ht hp.b₂_pos.le (hc 2) (hc 4) hc₂_cont
      (hc₂_nn h0) hY2_d hY4_d (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) h2 h4
    exact ⟨(h0_step t ⟨ht, le_rfl⟩).1 h0, h13.1, h24.1, h13.2, h24.2⟩
  · intro hY0; rw [mem_posVirusDomain_iff] at hY0 ⊢
    rcases hY0 with ⟨h0, h1, h2, h3, h4⟩
    have h13 := cooperative_pair_pos_of_deriv_ge ht hp.b₁_pos.le (hc 1) (hc 3) hc₁_cont
      (hc₁_nn h0) hY1_d hY3_d (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) h1 h3
    have h24 := cooperative_pair_pos_of_deriv_ge ht hp.b₂_pos.le (hc 2) (hc 4) hc₂_cont
      (hc₂_nn h0) hY2_d hY4_d (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) h2 h4
    exact ⟨(h0_step t ⟨ht, le_rfl⟩).1 h0, h13.1, h24.1, h13.2, h24.2⟩

/-- Forward invariance of `nonnegOrthant` on `[0, T)`: if `Y` solves `Y' = qssaVectorField p Y`
on `[0, T)` inside `regularDomain p` with `Y 0 ∈ nonnegOrthant`, then `Y t ∈ nonnegOrthant` for
all `t ∈ [0, T)`. -/
theorem nonnegOrthant_invariant_of_qssaSolution_Ico {p : NondimParams} (hp : p.IsPositive)
    {Y : ℝ → Fin 5 → ℝ} {T : ℝ}
    (hY : ∀ t ∈ Ico 0 T, Y t ∈ regularDomain p ∧
      HasDerivWithinAt Y (qssaVectorField p (Y t)) (Ici 0) t)
    (hY0 : Y 0 ∈ nonnegOrthant) :
    ∀ t ∈ Ico 0 T, Y t ∈ nonnegOrthant := fun t ht ↦ by
  obtain ⟨hcont, hreg, hd⟩ := restrict_qssaSolution_Ico hY ht
  exact (positivity_and_nonneg_of_qssaSolution_Icc hp ht.1 hcont hreg hd).2.2.1 hY0

/-- Forward invariance of `nonnegOrthant` on `[0, t_max]`: if `Y` solves
`Y' = qssaVectorField p Y` on `[0, t_max]` inside `regularDomain p` with `Y 0 ∈ nonnegOrthant`,
then `Y t ∈ nonnegOrthant` for all `t ∈ [0, t_max]`. -/
theorem nonnegOrthant_invariant_of_qssaSolution {p : NondimParams} (hp : p.IsPositive)
    {Y : ℝ → Fin 5 → ℝ} {t_max : ℝ}
    (hY : ∀ t ∈ Icc 0 t_max, Y t ∈ regularDomain p ∧
      HasDerivWithinAt Y (qssaVectorField p (Y t)) (Icc 0 t_max) t)
    (hY0 : Y 0 ∈ nonnegOrthant) :
    ∀ t ∈ Icc 0 t_max, Y t ∈ nonnegOrthant := fun t ht ↦ by
  obtain ⟨hcont, hreg, hd⟩ := restrict_qssaSolution_Icc hY ht
  exact (positivity_and_nonneg_of_qssaSolution_Icc hp ht.1 hcont hreg hd).2.2.1 hY0

/-- Positivity of solutions on `[0, T)`: if $y_u(0) \ge 0$, $y_1(0) \ge 0$, $y_2(0) \ge 0$,
$x_1(0) > 0$, and $x_2(0) > 0$ (i.e. `Y 0 ∈ posVirusDomain`), then along any solution of
`qssaVectorField p` on `[0, T)` in `regularDomain p`, $y_u(t) \ge 0$, $y_1(t) \ge 0$,
$y_2(t) \ge 0$, $x_1(t) > 0$, and $x_2(t) > 0$ for all $t \in [0, T)$. -/
theorem positivity_of_qssaSolution_Ico {p : NondimParams} (hp : p.IsPositive)
    {Y : ℝ → Fin 5 → ℝ} {T : ℝ}
    (hY : ∀ t ∈ Ico 0 T, Y t ∈ regularDomain p ∧
      HasDerivWithinAt Y (qssaVectorField p (Y t)) (Ici 0) t)
    (hY0 : Y 0 ∈ posVirusDomain) :
    ∀ t ∈ Ico 0 T, Y t ∈ posVirusDomain := fun t ht ↦ by
  obtain ⟨hcont, hreg, hd⟩ := restrict_qssaSolution_Ico hY ht
  exact (positivity_and_nonneg_of_qssaSolution_Icc hp ht.1 hcont hreg hd).2.2.2 hY0

/-- Positivity of solutions on `[0, t_max]`: if $y_u(0) \ge 0$, $y_1(0) \ge 0$, $y_2(0) \ge 0$,
$x_1(0) > 0$, and $x_2(0) > 0$ (i.e. `Y 0 ∈ posVirusDomain`), then along any solution of
`qssaVectorField p` on `[0, t_max]` in `regularDomain p`, $y_u(t) \ge 0$, $y_1(t) \ge 0$,
$y_2(t) \ge 0$, $x_1(t) > 0$, and $x_2(t) > 0$ for all $t \in [0, t_{\mathrm{max}}]$. -/
theorem positivity_of_qssaSolution {p : NondimParams} (hp : p.IsPositive)
    {Y : ℝ → Fin 5 → ℝ} {t_max : ℝ}
    (hY : ∀ t ∈ Icc 0 t_max, Y t ∈ regularDomain p ∧
      HasDerivWithinAt Y (qssaVectorField p (Y t)) (Icc 0 t_max) t)
    (hY0 : Y 0 ∈ posVirusDomain) :
    ∀ t ∈ Icc 0 t_max, Y t ∈ posVirusDomain := fun t ht ↦ by
  obtain ⟨hcont, hreg, hd⟩ := restrict_qssaSolution_Icc hY ht
  exact (positivity_and_nonneg_of_qssaSolution_Icc hp ht.1 hcont hreg hd).2.2.2 hY0

/-! ### Section 3: Maximal and Local Existence and Uniqueness -/

/-- Maximal open-interval existence, uniqueness, and compact-escape property for the 5-dimensional
QSSA system on `regularDomain p`. -/
theorem exists_maximal_qssaSolution_open (p : NondimParams) {Y₀ : Fin 5 → ℝ}
    (hY₀ : Y₀ ∈ regularDomain p) :
    ∃ (J : Set ℝ) (Y : ℝ → Fin 5 → ℝ),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ Y 0 = Y₀ ∧
      (∀ t ∈ J, Y t ∈ regularDomain p ∧ HasDerivAt Y (qssaVectorField p (Y t)) t) ∧
      (∀ (I : Set ℝ) (Z : ℝ → Fin 5 → ℝ), IsOpen I → I.OrdConnected → (0 : ℝ) ∈ I → Z 0 = Y₀ →
        (∀ t ∈ I, Z t ∈ regularDomain p ∧ HasDerivAt Z (qssaVectorField p (Z t)) t) →
        I ⊆ J ∧ EqOn Z Y I) ∧
      (∀ (T : ℝ) (Z : ℝ → Fin 5 → ℝ), 0 < T → Z 0 = Y₀ →
        (∀ t ∈ Ico 0 T, Z t ∈ regularDomain p ∧
          HasDerivWithinAt Z (qssaVectorField p (Z t)) (Ici 0) t) →
        Ico 0 T ⊆ J ∧ EqOn Z Y (Ico 0 T)) ∧
      (BddAbove J → ∀ K : Set (Fin 5 → ℝ), IsCompact K → K ⊆ regularDomain p →
        ∀ᶠ t in 𝓝[<] (sSup J), Y t ∉ K) :=
  ODE.exists_maximalSolutionOn_open (isOpen_regularDomain p) (contDiffOn_one_qssaVectorField p) hY₀

/-- Local existence, uniqueness, positivity, and non-negativity of a solution to the
5-dimensional QSSA system in $\mathbb{R}^5_+$ on an interval $[0, t_{\mathrm{max}}]$ with
$t_{\mathrm{max}} > 0$ for any initial state $Y_0 \in \mathbb{R}^5_+$. Obtained from the
maximal open interval $J$ (`exists_maximal_qssaSolution_open`) and extended globally to
$[0, \infty)$ via `existsUnique_global_qssaSolution_nonnegOrthant`. -/
theorem exists_maximal_qssaSolution {p : NondimParams} (hp : p.IsPositive)
    {Y₀ : Fin 5 → ℝ} (hY₀ : Y₀ ∈ nonnegOrthant) :
    ∃ (t_max : ℝ) (Y : ℝ → Fin 5 → ℝ),
      0 < t_max ∧ Y 0 = Y₀ ∧
      (∀ t ∈ Icc 0 t_max, Y t ∈ nonnegOrthant ∧ HasDerivAt Y (qssaVectorField p (Y t)) t) ∧
      (Y₀ ∈ posVirusDomain → ∀ t ∈ Icc 0 t_max, Y t ∈ posVirusDomain) ∧
      ∀ Z : ℝ → Fin 5 → ℝ, Z 0 = Y₀ →
        (∀ t ∈ Icc 0 t_max, Z t ∈ regularDomain p ∧
          HasDerivWithinAt Z (qssaVectorField p (Z t)) (Ici 0) t) →
        EqOn Z Y (Icc 0 t_max) := by
  obtain ⟨J, Y, hJ_open, hJ_ord, h0J, hY0, hY_sol, -, huniq_Ico, -⟩ :=
    exists_maximal_qssaSolution_open p (nonnegOrthant_subset_regularDomain hp hY₀)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  let t_max : ℝ := ε / 2
  have ht_max_pos : 0 < t_max := half_pos hε
  have hIcc_sub : Icc 0 t_max ⊆ J := fun t ht ↦
    hball ⟨by linarith [ht.1], by dsimp only [t_max] at ht; linarith [ht.2]⟩
  have hY_Icc : ∀ t ∈ Icc 0 t_max, Y t ∈ regularDomain p ∧
      HasDerivWithinAt Y (qssaVectorField p (Y t)) (Icc 0 t_max) t :=
    fun t ht ↦ ⟨(hY_sol t (hIcc_sub ht)).1, (hY_sol t (hIcc_sub ht)).2.hasDerivWithinAt⟩
  have hY_nn : ∀ t ∈ Icc 0 t_max, Y t ∈ nonnegOrthant :=
    nonnegOrthant_invariant_of_qssaSolution hp hY_Icc (hY0.symm ▸ hY₀)
  have hY_pos : Y₀ ∈ posVirusDomain → ∀ t ∈ Icc 0 t_max, Y t ∈ posVirusDomain :=
    fun hpos ↦ positivity_of_qssaSolution hp hY_Icc (hY0.symm ▸ hpos)
  refine ⟨t_max, Y, ht_max_pos, hY0,
    fun t ht ↦ ⟨hY_nn t ht, (hY_sol t (hIcc_sub ht)).2⟩, hY_pos, ?_⟩
  intro Z hZ0 hZ t ht
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hEq_Ico : EqOn Z Y (Ico 0 t_max) :=
      (huniq_Ico t_max Z ht_max_pos hZ0 fun s hs ↦ hZ s (Ico_subset_Icc_self hs)).2
    have hZ_cont : ContinuousWithinAt Z (Ico 0 t_max) t_max :=
      ((hZ t_max ⟨ht_max_pos.le, le_rfl⟩).2.continuousWithinAt).mono Ico_subset_Ici_self
    have hY_cont : ContinuousWithinAt Y (Ico 0 t_max) t_max :=
      ((hY_sol t_max (hIcc_sub ⟨ht_max_pos.le, le_rfl⟩)).2.continuousAt).continuousWithinAt
    have hne : (𝓝[Ico 0 t_max] t_max).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT ht_max_pos]; infer_instance
    have hZ_lim : Tendsto Y (𝓝[Ico 0 t_max] t_max) (𝓝 (Z t_max)) :=
      hZ_cont.tendsto.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ hEq_Ico hs)
    exact tendsto_nhds_unique hZ_lim hY_cont.tendsto
  · exact (huniq_Ico t_max Z ht_max_pos hZ0 fun s hs ↦ hZ s (Ico_subset_Icc_self hs)).2 ⟨ht.1, hlt⟩

/-! ### Section 4: Boundedness, Positive Invariance, Global Solutions, and Asymptotics -/

/-- Exact right-hand derivative of the total dimensionless tumor density
$Y_0(s) + Y_1(s) + Y_2(s)$ along a trajectory of `qssaVectorField p`. -/
theorem hasDerivWithinAt_totalDimensionlessTumor {p : NondimParams}
    {Y : ℝ → Fin 5 → ℝ} {s : Set ℝ} {t : ℝ}
    (hY : HasDerivWithinAt Y (qssaVectorField p (Y t)) s t) :
    HasDerivWithinAt (fun r ↦ totalDimensionlessTumor (Y r))
      (Y t 0 * (1 - totalDimensionlessTumor (Y t)) - p.a₁ * Y t 1 - p.a₂ * Y t 2) s t := by
  have hsum : HasDerivWithinAt (fun r ↦ Y r 0 + Y r 1 + Y r 2)
      (qssaVectorField p (Y t) 0 + qssaVectorField p (Y t) 1 + qssaVectorField p (Y t) 2) s t :=
    ((hasDerivWithinAt_coord hY 0).add (hasDerivWithinAt_coord hY 1)).add
      (hasDerivWithinAt_coord hY 2)
  refine hsum.congr_deriv ?_
  rw [qssaVectorField_totalTumor_add, totalDimensionlessTumor_def]; ring

/-- Along any non-negative state $Y \in \mathbb{R}^5_+$ with positive parameters `p.IsPositive`,
the total dimensionless tumor derivative satisfies
$y_u' + y_1' + y_2' \le y_u (1 - (y_u + y_1 + y_2))$. -/
theorem qssaVectorField_totalTumor_le {p : NondimParams} (hp : p.IsPositive)
    {Y : Fin 5 → ℝ} (hY : Y ∈ nonnegOrthant) :
    qssaVectorField p Y 0 + qssaVectorField p Y 1 + qssaVectorField p Y 2 ≤
      Y 0 * (1 - totalDimensionlessTumor Y) := by
  rw [qssaVectorField_totalTumor_add, totalDimensionlessTumor_def]
  have ha₁ : 0 ≤ p.a₁ * Y 1 := mul_nonneg hp.a₁_pos.le (hY 1)
  have ha₂ : 0 ≤ p.a₂ * Y 2 := mul_nonneg hp.a₂_pos.le (hY 2)
  linarith

/-- Total dimensionless tumor upper bound on `[0, t]`: along any non-negative solution of
`qssaVectorField p`, if $1 \le M$ and $y_u(0) + y_1(0) + y_2(0) \le M$, then
$y_u(t) + y_1(t) + y_2(t) \le M$. -/
private lemma totalDimensionlessTumor_le_of_qssaSolution_Icc {p : NondimParams}
    (hp : p.IsPositive) {Y : ℝ → Fin 5 → ℝ} {t M : ℝ} (ht : 0 ≤ t) (hM : 1 ≤ M)
    (hY_cont : ContinuousOn Y (Icc 0 t))
    (hY_nn : ∀ s ∈ Icc 0 t, Y s ∈ nonnegOrthant)
    (hY_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt Y (qssaVectorField p (Y s)) (Ici s) s)
    (hY0 : totalDimensionlessTumor (Y 0) ≤ M) :
    totalDimensionlessTumor (Y t) ≤ M := by
  let Ttot : ℝ → ℝ := fun s ↦ totalDimensionlessTumor (Y s)
  have hT_cont : ContinuousOn Ttot (Icc 0 t) := by
    change ContinuousOn (fun s ↦ Y s 0 + Y s 1 + Y s 2) (Icc 0 t)
    exact ((((continuous_apply 0).comp_continuousOn hY_cont).add
      ((continuous_apply 1).comp_continuousOn hY_cont)).add
      ((continuous_apply 2).comp_continuousOn hY_cont))
  have hIco : ∀ s ∈ Ico 0 t, Ttot s ≤ M := by
    refine ODE.le_of_hasDerivWithinAt_nonpos_of_gt (hT_cont.mono Ico_subset_Icc_self)
      (fun s hs ↦ hasDerivWithinAt_totalDimensionlessTumor (hY_deriv s hs)) hY0 ?_
    intro s hs hgt
    have hnn := hY_nn s (Ico_subset_Icc_self hs)
    have ha₁ : 0 ≤ p.a₁ * Y s 1 := mul_nonneg hp.a₁_pos.le (hnn 1)
    have ha₂ : 0 ≤ p.a₂ * Y s 2 := mul_nonneg hp.a₂_pos.le (hnn 2)
    have hprod : Y s 0 * (1 - Ttot s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hnn 0) (by linarith)
    linarith
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact hY0
  · have hcont : ContinuousWithinAt Ttot (Ico 0 t) t :=
      (hT_cont t ⟨ht, le_rfl⟩).mono Ico_subset_Icc_self
    have hne : (𝓝[Ico 0 t] t).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT ht_pos]; infer_instance
    exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ hIco s hs)

/-- Along any non-negative solution of `qssaVectorField p` on `[0, t]`, the total dimensionless
tumor density satisfies $y_u(t) + y_1(t) + y_2(t) \le \max(y_u(0) + y_1(0) + y_2(0), 1)$. -/
theorem totalDimensionlessTumor_le_max_of_qssaSolution {p : NondimParams} (hp : p.IsPositive)
    {Y : ℝ → Fin 5 → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hY_cont : ContinuousOn Y (Icc 0 t))
    (hY_nn : ∀ s ∈ Icc 0 t, Y s ∈ nonnegOrthant)
    (hY_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt Y (qssaVectorField p (Y s)) (Ici s) s) :
    totalDimensionlessTumor (Y t) ≤ max (totalDimensionlessTumor (Y 0)) 1 :=
  totalDimensionlessTumor_le_of_qssaSolution_Icc hp ht (le_max_right _ _) hY_cont hY_nn hY_deriv
    (le_max_left _ _)

/-- Carrying-capacity barrier theorem: along any non-negative solution of `qssaVectorField p` on
`[0, t]`, if $y_u(0) + y_1(0) + y_2(0) \le 1$, then $y_u(t) + y_1(t) + y_2(t) \le 1$. -/
theorem totalDimensionlessTumor_le_one_of_qssaSolution {p : NondimParams} (hp : p.IsPositive)
    {Y : ℝ → Fin 5 → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hY_cont : ContinuousOn Y (Icc 0 t))
    (hY_nn : ∀ s ∈ Icc 0 t, Y s ∈ nonnegOrthant)
    (hY_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt Y (qssaVectorField p (Y s)) (Ici s) s)
    (hY0 : totalDimensionlessTumor (Y 0) ≤ 1) :
    totalDimensionlessTumor (Y t) ≤ 1 :=
  totalDimensionlessTumor_le_of_qssaSolution_Icc hp ht le_rfl hY_cont hY_nn hY_deriv hY0

private lemma qssaVectorField_virus_le_aux {p : NondimParams} (hp : p.IsPositive)
    {Y : Fin 5 → ℝ} (hY : Y ∈ nonnegOrthant) {M : ℝ} (hM : totalDimensionlessTumor Y ≤ M) :
    qssaVectorField p Y 3 ≤ p.b₁ * M - p.δ₁ * Y 3 ∧
      qssaVectorField p Y 4 ≤ p.b₂ * M - p.δ₂ * Y 4 := by
  have hreg : Y ∈ regularDomain p := nonnegOrthant_subset_regularDomain hp hY
  have hcoords := coord_le_totalDimensionlessTumor hY
  have hy1M : Y 1 ≤ M := hcoords.2.1.trans hM
  have hy2M : Y 2 ≤ M := hcoords.2.2.trans hM
  have h0 := hY 0; have h3 := hY 3; have h4 := hY 4
  have hden₁ : 0 < p.κ₁ + Y 0 + Y 1 + Y 2 := hreg.1
  have hden₂ : 0 < p.κ₂ + Y 0 + Y 1 + Y 2 := hreg.2.1
  have hβ₁ := hp.β₁_pos
  have hβ₂_eff : 0 < p.β₂ / (1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2) :=
    regularDomain_effectiveBeta2_pos hp hreg
  have hloss₁ : 0 ≤ p.β₁ * (Y 0 * Y 3) / (p.κ₁ + Y 0 + Y 1 + Y 2) := by positivity
  have hloss₂ : 0 ≤
      (p.β₂ / (1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2)) * (Y 0 * Y 4) / (p.κ₂ + Y 0 + Y 1 + Y 2) := by
    positivity
  have hb₁ : 0 ≤ p.b₁ * (M - Y 1) := mul_nonneg hp.b₁_pos.le (by linarith)
  have hb₂ : 0 ≤ p.b₂ * (M - Y 2) := mul_nonneg hp.b₂_pos.le (by linarith)
  rw [qssaVectorField_apply_three, qssaVectorField_apply_four]
  exact ⟨by linarith, by linarith⟩

/-- Differential inequalities for free virus populations $x_1$ and $x_2$: whenever
$Y \in \mathbb{R}^5_+$, the viral derivatives satisfy
$x_1' \le b_1 (y_u + y_1 + y_2) - \delta_1 x_1$ and
$x_2' \le b_2 (y_u + y_1 + y_2) - \delta_2 x_2$. -/
theorem qssaVectorField_virus_le {p : NondimParams} (hp : p.IsPositive)
    {Y : Fin 5 → ℝ} (hY : Y ∈ nonnegOrthant) :
    qssaVectorField p Y 3 ≤ p.b₁ * totalDimensionlessTumor Y - p.δ₁ * Y 3 ∧
      qssaVectorField p Y 4 ≤ p.b₂ * totalDimensionlessTumor Y - p.δ₂ * Y 4 :=
  qssaVectorField_virus_le_aux hp hY le_rfl

/-- Differential inequalities for free virus populations $x_1$ and $x_2$ under the carrying-capacity
bound $y_u + y_1 + y_2 \le 1$ (Appendix D.1, `Main_file.tex:1232, 1238`):
$x_1' \le b_1 - \delta_1 x_1$ and $x_2' \le b_2 - \delta_2 x_2$. -/
theorem qssaVectorField_virus_le_of_totalTumor_le_one {p : NondimParams} (hp : p.IsPositive)
    {Y : Fin 5 → ℝ} (hY : Y ∈ nonnegOrthant) (hM : totalDimensionlessTumor Y ≤ 1) :
    qssaVectorField p Y 3 ≤ p.b₁ - p.δ₁ * Y 3 ∧
      qssaVectorField p Y 4 ≤ p.b₂ - p.δ₂ * Y 4 := by
  simpa only [mul_one] using qssaVectorField_virus_le_aux hp hY hM

/-- Exponential affine comparison bounds for the free virus concentrations $x_1(t)$ and $x_2(t)$
along any non-negative solution of `qssaVectorField p` on `[0, t]` with
$y_u(s) + y_1(s) + y_2(s) \le M$:
$$x_i(t) \le x_i(0) e^{-\delta_i t} + \frac{b_i M}{\delta_i}\left(1 - e^{-\delta_i t}\right).$$ -/
theorem virus_affine_exp_bounds_of_qssaSolution {p : NondimParams} (hp : p.IsPositive)
    {Y : ℝ → Fin 5 → ℝ} {t M : ℝ} (ht : 0 ≤ t)
    (hY_cont : ContinuousOn Y (Icc 0 t))
    (hY_nn : ∀ s ∈ Icc 0 t, Y s ∈ nonnegOrthant)
    (hY_tot : ∀ s ∈ Icc 0 t, totalDimensionlessTumor (Y s) ≤ M)
    (hY_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt Y (qssaVectorField p (Y s)) (Ici s) s) :
    Y t 3 ≤ Y 0 3 * Real.exp (-p.δ₁ * t) + (p.b₁ * M / p.δ₁) * (1 - Real.exp (-p.δ₁ * t)) ∧
      Y t 4 ≤ Y 0 4 * Real.exp (-p.δ₂ * t) + (p.b₂ * M / p.δ₂) * (1 - Real.exp (-p.δ₂ * t)) := by
  have hc3 : ContinuousOn (fun s ↦ Y s 3) (Icc 0 t) :=
    (continuous_apply 3).comp_continuousOn hY_cont
  have hc4 : ContinuousOn (fun s ↦ Y s 4) (Icc 0 t) :=
    (continuous_apply 4).comp_continuousOn hY_cont
  have h3_Ico : ∀ s ∈ Ico 0 t,
      Y s 3 ≤ Y 0 3 * Real.exp (-p.δ₁ * s) + (p.b₁ * M / p.δ₁) * (1 - Real.exp (-p.δ₁ * s)) :=
    fun s hs ↦ ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico_zero hp.δ₁_pos
      (hc3.mono Ico_subset_Icc_self) (fun r hr ↦ hasDerivWithinAt_coord (hY_deriv r hr) 3)
      (fun r hr ↦ by
        have hle := (qssaVectorField_virus_le_aux hp (hY_nn r (Ico_subset_Icc_self hr))
          (hY_tot r (Ico_subset_Icc_self hr))).1
        linarith) hs
  have h4_Ico : ∀ s ∈ Ico 0 t,
      Y s 4 ≤ Y 0 4 * Real.exp (-p.δ₂ * s) + (p.b₂ * M / p.δ₂) * (1 - Real.exp (-p.δ₂ * s)) :=
    fun s hs ↦ ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico_zero hp.δ₂_pos
      (hc4.mono Ico_subset_Icc_self) (fun r hr ↦ hasDerivWithinAt_coord (hY_deriv r hr) 4)
      (fun r hr ↦ by
        have hle := (qssaVectorField_virus_le_aux hp (hY_nn r (Ico_subset_Icc_self hr))
          (hY_tot r (Ico_subset_Icc_self hr))).2
        linarith) hs
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hne : (𝓝[Ico 0 t] t).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT ht_pos]; infer_instance
    have hrhs₁ : ContinuousWithinAt
        (fun s ↦ Y 0 3 * Real.exp (-p.δ₁ * s) + (p.b₁ * M / p.δ₁) * (1 - Real.exp (-p.δ₁ * s)))
        (Ico 0 t) t :=
      (Continuous.continuousAt (by fun_prop)).continuousWithinAt
    have hrhs₂ : ContinuousWithinAt
        (fun s ↦ Y 0 4 * Real.exp (-p.δ₂ * s) + (p.b₂ * M / p.δ₂) * (1 - Real.exp (-p.δ₂ * s)))
        (Ico 0 t) t :=
      (Continuous.continuousAt (by fun_prop)).continuousWithinAt
    refine ⟨le_of_tendsto_of_tendsto ((hc3 t ⟨ht, le_rfl⟩).mono Ico_subset_Icc_self) hrhs₁
      (eventually_nhdsWithin_of_forall fun s hs ↦ h3_Ico s hs),
      le_of_tendsto_of_tendsto ((hc4 t ⟨ht, le_rfl⟩).mono Ico_subset_Icc_self) hrhs₂
      (eventually_nhdsWithin_of_forall fun s hs ↦ h4_Ico s hs)⟩

/-- Forward invariance of the generalized compact trapping box `generalBoundedDomain M B₁ B₂`
whenever $1 \le M$, $b_1 M / \delta_1 \le B_1$, and $b_2 M / \delta_2 \le B_2$. -/
theorem generalBoundedDomain_invariant_Icc {p : NondimParams} (hp : p.IsPositive)
    {M B₁ B₂ : ℝ} (hM : 1 ≤ M) (hB₁ : p.b₁ * M / p.δ₁ ≤ B₁) (hB₂ : p.b₂ * M / p.δ₂ ≤ B₂)
    {Y : ℝ → Fin 5 → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hY_cont : ContinuousOn Y (Icc 0 t))
    (hY_reg : ∀ s ∈ Icc 0 t, Y s ∈ regularDomain p)
    (hY_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt Y (qssaVectorField p (Y s)) (Ici s) s)
    (hY0 : Y 0 ∈ generalBoundedDomain M B₁ B₂) :
    Y t ∈ generalBoundedDomain M B₁ B₂ := by
  have hY_nn : ∀ s ∈ Icc 0 t, Y s ∈ nonnegOrthant := fun s hs ↦ by
    have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
    exact (positivity_and_nonneg_of_qssaSolution_Icc hp hs.1 (hY_cont.mono hsub)
      (fun r hr ↦ hY_reg r (hsub hr))
      (fun r hr ↦ hY_deriv r ⟨hr.1, hr.2.trans_le hs.2⟩)).2.2.1 hY0.1
  have hY_tot : ∀ s ∈ Icc 0 t, totalDimensionlessTumor (Y s) ≤ M := fun s hs ↦ by
    have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
    exact totalDimensionlessTumor_le_of_qssaSolution_Icc hp hs.1 hM (hY_cont.mono hsub)
      (fun r hr ↦ hY_nn r (hsub hr))
      (fun r hr ↦ hY_deriv r ⟨hr.1, hr.2.trans_le hs.2⟩) hY0.2.1
  have hv := virus_affine_exp_bounds_of_qssaSolution hp ht hY_cont hY_nn hY_tot hY_deriv
  have hexp₁_pos : 0 ≤ Real.exp (-p.δ₁ * t) := (Real.exp_pos _).le
  have hexp₁_sub : 0 ≤ 1 - Real.exp (-p.δ₁ * t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hp.δ₁_pos]))
  have hexp₂_pos : 0 ≤ Real.exp (-p.δ₂ * t) := (Real.exp_pos _).le
  have hexp₂_sub : 0 ≤ 1 - Real.exp (-p.δ₂ * t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hp.δ₂_pos]))
  have h3 : Y t 3 ≤ B₁ := by
    have h30 : Y 0 3 ≤ B₁ := hY0.2.2.1
    calc Y t 3
        ≤ Y 0 3 * Real.exp (-p.δ₁ * t) + (p.b₁ * M / p.δ₁) * (1 - Real.exp (-p.δ₁ * t)) := hv.1
      _ ≤ B₁ * Real.exp (-p.δ₁ * t) + B₁ * (1 - Real.exp (-p.δ₁ * t)) := by gcongr
      _ = B₁ := by ring
  have h4 : Y t 4 ≤ B₂ := by
    have h40 : Y 0 4 ≤ B₂ := hY0.2.2.2
    calc Y t 4
        ≤ Y 0 4 * Real.exp (-p.δ₂ * t) + (p.b₂ * M / p.δ₂) * (1 - Real.exp (-p.δ₂ * t)) := hv.2
      _ ≤ B₂ * Real.exp (-p.δ₂ * t) + B₂ * (1 - Real.exp (-p.δ₂ * t)) := by gcongr
      _ = B₂ := by ring
  exact ⟨hY_nn t ⟨ht, le_rfl⟩, hY_tot t ⟨ht, le_rfl⟩, h3, h4⟩

/-- Positive invariance of the biologically bounded domain
$\Omega(p) = \{Y \in \mathbb{R}^5_+ \mid y_u + y_1 + y_2 \le 1,\, x_1 \le b_1 / \delta_1,\,
x_2 \le b_2 / \delta_2\}$ on `[0, t_max]`. -/
theorem boundedDomain_invariant {p : NondimParams} (hp : p.IsPositive)
    {Y : ℝ → Fin 5 → ℝ} {t_max : ℝ}
    (hY : ∀ t ∈ Icc 0 t_max, Y t ∈ regularDomain p ∧
      HasDerivWithinAt Y (qssaVectorField p (Y t)) (Icc 0 t_max) t)
    (hY0 : Y 0 ∈ boundedDomain p) :
    ∀ t ∈ Icc 0 t_max, Y t ∈ boundedDomain p := fun t ht ↦ by
  obtain ⟨hcont, hreg, hd⟩ := restrict_qssaSolution_Icc hY ht
  exact generalBoundedDomain_invariant_Icc hp le_rfl (by simp) (by simp) ht.1 hcont hreg hd hY0

/-- Positive invariance of $\Omega(p) = \mathrm{boundedDomain}\ p$ on `[0, T)`. -/
theorem boundedDomain_invariant_Ico {p : NondimParams} (hp : p.IsPositive)
    {Y : ℝ → Fin 5 → ℝ} {T : ℝ}
    (hY : ∀ t ∈ Ico 0 T, Y t ∈ regularDomain p ∧
      HasDerivWithinAt Y (qssaVectorField p (Y t)) (Ici 0) t)
    (hY0 : Y 0 ∈ boundedDomain p) :
    ∀ t ∈ Ico 0 T, Y t ∈ boundedDomain p := fun t ht ↦ by
  obtain ⟨hcont, hreg, hd⟩ := restrict_qssaSolution_Ico hY ht
  exact generalBoundedDomain_invariant_Icc hp le_rfl (by simp) (by simp) ht.1 hcont hreg hd hY0

/-- Asymptotic viral upper bounds: along any global non-negative solution of `qssaVectorField p` on
$[0, \infty)$ with initial total tumor density $y_u(0) + y_1(0) + y_2(0) \le 1$, for every
$\varepsilon > 0$ one has $x_1(t) \le b_1 / \delta_1 + \varepsilon$ and
$x_2(t) \le b_2 / \delta_2 + \varepsilon$ eventually as $t \to \infty$
(reflecting $\limsup_{t \to \infty} x_i(t) \le b_i / \delta_i$). -/
theorem eventually_virus_le_add_eps {p : NondimParams} (hp : p.IsPositive)
    {Y : ℝ → Fin 5 → ℝ}
    (hY : ∀ t ∈ Ici (0 : ℝ), Y t ∈ nonnegOrthant ∧
      HasDerivWithinAt Y (qssaVectorField p (Y t)) (Ici 0) t)
    (hY0 : totalDimensionlessTumor (Y 0) ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, Y t 3 ≤ p.b₁ / p.δ₁ + ε ∧ Y t 4 ≤ p.b₂ / p.δ₂ + ε := by
  have hbound : ∀ t ≥ 0,
      Y t 3 ≤ Y 0 3 * Real.exp (-p.δ₁ * t) + (p.b₁ / p.δ₁) * (1 - Real.exp (-p.δ₁ * t)) ∧
      Y t 4 ≤ Y 0 4 * Real.exp (-p.δ₂ * t) + (p.b₂ / p.δ₂) * (1 - Real.exp (-p.δ₂ * t)) := by
    intro t ht
    have hcont : ContinuousOn Y (Icc 0 t) :=
      fun s hs ↦ ((hY s hs.1).2.continuousWithinAt).mono Icc_subset_Ici_self
    have htot : ∀ s ∈ Icc 0 t, totalDimensionlessTumor (Y s) ≤ 1 := fun s hs ↦
      totalDimensionlessTumor_le_one_of_qssaSolution hp hs.1
        (hcont.mono (Icc_subset_Icc_right hs.2)) (fun r hr ↦ (hY r hr.1).1)
        (fun r hr ↦ ((hY r hr.1).2).mono (Ici_subset_Ici.mpr hr.1)) hY0
    have hv := virus_affine_exp_bounds_of_qssaSolution (M := 1) hp ht hcont
      (fun s hs ↦ (hY s hs.1).1) htot
      (fun s hs ↦ ((hY s hs.1).2).mono (Ici_subset_Ici.mpr hs.1))
    simpa only [mul_one] using hv
  have hexp₁ : Tendsto (fun t : ℝ ↦ Real.exp (-p.δ₁ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hp.δ₁_pos))
  have hexp₂ : Tendsto (fun t : ℝ ↦ Real.exp (-p.δ₂ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hp.δ₂_pos))
  have hrhs₁ : Tendsto
      (fun t : ℝ ↦ Y 0 3 * Real.exp (-p.δ₁ * t) + (p.b₁ / p.δ₁) * (1 - Real.exp (-p.δ₁ * t)))
      atTop (𝓝 (p.b₁ / p.δ₁)) := by
    have h := (hexp₁.const_mul (Y 0 3)).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp₁).const_mul (p.b₁ / p.δ₁))
    simpa using h
  have hrhs₂ : Tendsto
      (fun t : ℝ ↦ Y 0 4 * Real.exp (-p.δ₂ * t) + (p.b₂ / p.δ₂) * (1 - Real.exp (-p.δ₂ * t)))
      atTop (𝓝 (p.b₂ / p.δ₂)) := by
    have h := (hexp₂.const_mul (Y 0 4)).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp₂).const_mul (p.b₂ / p.δ₂))
    simpa using h
  have hev₁ := hrhs₁.eventually (Iic_mem_nhds (show p.b₁ / p.δ₁ < p.b₁ / p.δ₁ + ε by linarith))
  have hev₂ := hrhs₂.eventually (Iic_mem_nhds (show p.b₂ / p.δ₂ < p.b₂ / p.δ₂ + ε by linarith))
  filter_upwards [eventually_ge_atTop (0 : ℝ), hev₁, hev₂] with t ht h1 h2
  exact ⟨(hbound t ht).1.trans h1, (hbound t ht).2.trans h2⟩

/-- Explicit $\limsup$ asymptotic bounds for free viruses (Appendix D.1, `Main_file.tex:1234,
1240`): along any global non-negative solution of `qssaVectorField p` on $[0, \infty)$ with
$y_u(0) + y_1(0) + y_2(0) \le 1$, both viral populations satisfy
$\limsup_{t \to \infty} x_1(t) \le b_1 / \delta_1$ and
$\limsup_{t \to \infty} x_2(t) \le b_2 / \delta_2$. -/
theorem limsup_virus_le_of_qssaSolution {p : NondimParams} (hp : p.IsPositive)
    {Y : ℝ → Fin 5 → ℝ}
    (hY : ∀ t ∈ Ici (0 : ℝ), Y t ∈ nonnegOrthant ∧
      HasDerivWithinAt Y (qssaVectorField p (Y t)) (Ici 0) t)
    (hY0 : totalDimensionlessTumor (Y 0) ≤ 1) :
    Filter.limsup (fun t ↦ Y t 3) atTop ≤ p.b₁ / p.δ₁ ∧
      Filter.limsup (fun t ↦ Y t 4) atTop ≤ p.b₂ / p.δ₂ := by
  have hcob3 : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ Y t 3) :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hY t ht).1 3)
  have hcob4 : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ Y t 4) :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hY t ht).1 4)
  refine ⟨le_of_forall_pos_le_add fun ε hε ↦ ?_, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  · exact Filter.limsup_le_of_le hcob3
      ((eventually_virus_le_add_eps hp hY hY0 hε).mono fun t ht ↦ ht.1)
  · exact Filter.limsup_le_of_le hcob4
      ((eventually_virus_le_add_eps hp hY hY0 hε).mono fun t ht ↦ ht.2)

/-- Asymptotic viral $\limsup$ bounds for global trajectories initialized inside
$\Omega(p) = \mathrm{boundedDomain}\ p$. -/
theorem limsup_virus_le_of_qssaSolution_boundedDomain {p : NondimParams} (hp : p.IsPositive)
    {Y : ℝ → Fin 5 → ℝ}
    (hY : ∀ t ∈ Ici (0 : ℝ), Y t ∈ nonnegOrthant ∧
      HasDerivWithinAt Y (qssaVectorField p (Y t)) (Ici 0) t)
    (hY0 : Y 0 ∈ boundedDomain p) :
    Filter.limsup (fun t ↦ Y t 3) atTop ≤ p.b₁ / p.δ₁ ∧
      Filter.limsup (fun t ↦ Y t 4) atTop ≤ p.b₂ / p.δ₂ :=
  limsup_virus_le_of_qssaSolution hp hY hY0.2.1

/-- Global forward existence, uniqueness, positive invariance of $\Omega(p)$, and viral positivity
on $[0, \infty)$ for any initial state $Y_0 \in \Omega(p) = \mathrm{boundedDomain}\ p$. -/
theorem existsUnique_global_qssaSolution_boundedDomain {p : NondimParams} (hp : p.IsPositive)
    {Y₀ : Fin 5 → ℝ} (hY₀ : Y₀ ∈ boundedDomain p) :
    ∃ Y : ℝ → Fin 5 → ℝ,
      Y 0 = Y₀ ∧
      (∀ t ∈ Ici (0 : ℝ), Y t ∈ boundedDomain p ∧ HasDerivAt Y (qssaVectorField p (Y t)) t) ∧
      (Y₀ ∈ posVirusDomain → ∀ t ∈ Ici (0 : ℝ), Y t ∈ posVirusDomain) ∧
      ∀ Z : ℝ → Fin 5 → ℝ, Z 0 = Y₀ →
        (∀ t ∈ Ici (0 : ℝ), Z t ∈ regularDomain p ∧
          HasDerivWithinAt Z (qssaVectorField p (Z t)) (Ici 0) t) →
        EqOn Z Y (Ici 0) := by
  obtain ⟨Y, hY0, hY, huniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping
      (isOpen_regularDomain p) (contDiffOn_one_qssaVectorField p)
      (boundedDomain_subset_regularDomain hp hY₀) (isCompact_boundedDomain p)
      (boundedDomain_subset_regularDomain hp)
      (fun T γ _ hγ0 hγ ↦ boundedDomain_invariant_Ico hp hγ (hγ0.symm ▸ hY₀))
  have hpos : Y₀ ∈ posVirusDomain → ∀ t ∈ Ici (0 : ℝ), Y t ∈ posVirusDomain :=
    fun hY₀_pos t ht ↦ positivity_of_qssaSolution_Ico (T := t + 1) hp
      (fun s hs ↦ ⟨(hY s hs.1).1, (hY s hs.1).2.2.hasDerivWithinAt⟩)
      (hY0.symm ▸ hY₀_pos) t ⟨ht, by linarith⟩
  exact ⟨Y, hY0, fun t ht ↦ ⟨(hY t ht).2.1, (hY t ht).2.2⟩, hpos, huniq⟩

/-- Global forward existence, uniqueness, compact trapping, and viral positivity on $[0, \infty)$
for every initial state $Y_0 \in \mathbb{R}^5_+ = \mathrm{nonnegOrthant}$. -/
theorem existsUnique_global_qssaSolution_nonnegOrthant {p : NondimParams} (hp : p.IsPositive)
    {Y₀ : Fin 5 → ℝ} (hY₀ : Y₀ ∈ nonnegOrthant) :
    let M := max (totalDimensionlessTumor Y₀) 1
    let B₁ := max (Y₀ 3) (p.b₁ * M / p.δ₁)
    let B₂ := max (Y₀ 4) (p.b₂ * M / p.δ₂)
    ∃ Y : ℝ → Fin 5 → ℝ,
      Y 0 = Y₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        Y t ∈ generalBoundedDomain M B₁ B₂ ∧ HasDerivAt Y (qssaVectorField p (Y t)) t) ∧
      (Y₀ ∈ posVirusDomain → ∀ t ∈ Ici (0 : ℝ), Y t ∈ posVirusDomain) ∧
      ∀ Z : ℝ → Fin 5 → ℝ, Z 0 = Y₀ →
        (∀ t ∈ Ici (0 : ℝ), Z t ∈ regularDomain p ∧
          HasDerivWithinAt Z (qssaVectorField p (Z t)) (Ici 0) t) →
        EqOn Z Y (Ici 0) := by
  intro M B₁ B₂
  have hY₀_mem : Y₀ ∈ generalBoundedDomain M B₁ B₂ :=
    ⟨hY₀, le_max_left _ _, le_max_left _ _, le_max_left _ _⟩
  obtain ⟨Y, hY0, hY, huniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping
      (isOpen_regularDomain p) (contDiffOn_one_qssaVectorField p)
      (nonnegOrthant_subset_regularDomain hp hY₀) (isCompact_generalBoundedDomain M B₁ B₂)
      (generalBoundedDomain_subset_regularDomain hp M B₁ B₂)
      (fun T γ _ hγ0 hγ t ht ↦ by
        obtain ⟨hcont, hreg, hd⟩ := restrict_qssaSolution_Ico hγ ht
        exact generalBoundedDomain_invariant_Icc hp (le_max_right _ _) (le_max_right _ _)
          (le_max_right _ _) ht.1 hcont hreg hd (hγ0.symm ▸ hY₀_mem))
  have hpos : Y₀ ∈ posVirusDomain → ∀ t ∈ Ici (0 : ℝ), Y t ∈ posVirusDomain :=
    fun hY₀_pos t ht ↦ positivity_of_qssaSolution_Ico (T := t + 1) hp
      (fun s hs ↦ ⟨(hY s hs.1).1, (hY s hs.1).2.2.hasDerivWithinAt⟩)
      (hY0.symm ▸ hY₀_pos) t ⟨ht, by linarith⟩
  exact ⟨Y, hY0, fun t ht ↦ ⟨(hY t ht).2.1, (hY t ht).2.2⟩, hpos, huniq⟩

/-- Concrete intended-domain non-vacuity verification on `baselineNondimParams`: the calibrated
baseline initial state $Y_0 = (1/2, 0, 0, 1, 1)$ belongs to both
`boundedDomain baselineNondimParams` and `posVirusDomain`, and admits a unique global forward
solution on $[0, \infty)$ that remains in `boundedDomain baselineNondimParams ∩ posVirusDomain` for
all $t \ge 0$. -/
theorem wellPosedness_baselineNondimParams_witness :
    let Y₀ := mkQssaState (1 / 2) 0 0 1 1
    Y₀ ∈ boundedDomain baselineNondimParams ∧
      Y₀ ∈ posVirusDomain ∧
      ∃ Y : ℝ → Fin 5 → ℝ,
        Y 0 = Y₀ ∧
        (∀ t ∈ Ici (0 : ℝ),
          Y t ∈ boundedDomain baselineNondimParams ∧
          Y t ∈ posVirusDomain ∧
          HasDerivAt Y (qssaVectorField baselineNondimParams (Y t)) t) ∧
        ∀ Z : ℝ → Fin 5 → ℝ, Z 0 = Y₀ →
          (∀ t ∈ Ici (0 : ℝ), Z t ∈ regularDomain baselineNondimParams ∧
            HasDerivWithinAt Z (qssaVectorField baselineNondimParams (Z t)) (Ici 0) t) →
          EqOn Z Y (Ici 0) := by
  intro Y₀
  have hb₁ : baselineNondimParams.b₁ = 60 := rfl
  have hδ₁ : baselineNondimParams.δ₁ = 0.0250 := rfl
  have hb₂ : baselineNondimParams.b₂ = 37.5 := rfl
  have hδ₂ : baselineNondimParams.δ₂ = 0.0013 := rfl
  have hbdd : Y₀ ∈ boundedDomain baselineNondimParams := by
    rw [mem_boundedDomain_iff, hb₁, hδ₁, hb₂, hδ₂]
    simp only [Y₀, mkQssaState_mem_nonnegOrthant_iff, totalDimensionlessTumor_mkQssaState,
      mkQssaState_three, mkQssaState_four]
    norm_num
  have hpos : Y₀ ∈ posVirusDomain := by
    simp only [Y₀, mkQssaState_mem_posVirusDomain_iff]
    norm_num
  obtain ⟨Y, hY0, hY_bdd, hY_pos, huniq⟩ :=
    existsUnique_global_qssaSolution_boundedDomain isPositive_baselineNondimParams hbdd
  exact ⟨hbdd, hpos, Y, hY0,
    fun t ht ↦ ⟨(hY_bdd t ht).1, hY_pos hpos t ht, (hY_bdd t ht).2⟩, huniq⟩

end Papers.arxiv_2601_10405

end
