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

public import PaperLib.Analysis.ODE.LocalStability
public import Papers.arxiv_2601_10405.Defs
public import Papers.arxiv_2601_10405.WellPosedness
public import Papers.arxiv_2601_10405.ReproductionNumbers
public import Papers.arxiv_2601_10405.MonotherapyVV
public import Papers.arxiv_2601_10405.MonotherapyVSV
public import Papers.arxiv_2601_10405.CombinedJacobian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# 5D Full Interior Coexistence Equilibria and Calibrated Baseline Steady-State Audit

Formalizes strictly positive 5D interior coexistence equilibria $X^3_c$ of `qssaVectorField` and
the steady-state/stability audit of `baselineNondimParams` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_10405.IsPosCombinedEquilibrium`,
  `Papers.arxiv_2601_10405.isPosCombinedEquilibrium_iff_algebraic`: Positive 5D coexistence
  predicate and exact 5-equation algebraic reduction (`qssaVectorField_eq_zero_iff_of_pos`).
* `Papers.arxiv_2601_10405.totalDimensionlessTumor_lt_one_of_isPosCombinedEquilibrium`,
  `Papers.arxiv_2601_10405.isStrongSynergyRegime_of_isPosCombinedEquilibrium`,
  `Papers.arxiv_2601_10405.replicationAsymmetry_of_isPosCombinedEquilibrium`: Carrying-capacity
  bounds, dual supercriticality, and equal-saturation replication asymmetry.
* `Papers.arxiv_2601_10405.exists_posCombinedEquilibrium_isHurwitzStable`,
  `Papers.arxiv_2601_10405.exists_posCombinedEquilibrium_localExpDecay`: Hurwitz-stable and
  locally exponentially stable 5D interior coexistence witness.
* `Papers.arxiv_2601_10405.not_exists_isPosCombinedEquilibrium_baselineNondimParams`,
  `Papers.arxiv_2601_10405.existsUnique_pos_vsvOnlyEquilibrium_baselineNondimParams_unstable`,
  `Papers.arxiv_2601_10405.pos_vvOnlyEquilibrium_baselineNondimParams_unstable`,
  `Papers.arxiv_2601_10405.baseline_equilibrium_stability_summary`, and
  `Papers.arxiv_2601_10405.not_forall_unstableBoundary_exists_posCombinedEquilibrium`:
  Steady-state and 3D/5D Hurwitz instability audit on `baselineNondimParams`, plus universal
  disproof of Theorem 4(5) (and `vsvOnly_equilibrium_y2_lt_one`).

## Source correspondence

* Section 4.2.3, Theorem 4(5), Appendix D.4, Section 4.3, Table 3, and Section 5.1.

## Formalization Notes

* Theorem 4(5) (`Main_file.tex:500`) and Appendix D.4
  (`Main_file.tex:1313`) of `arXiv:2601.10405v1` state that
  $X^3_c$ exists whenever $1 < \mathcal{R}_0^1, \mathcal{R}_0^2$ and both monotherapy
  coexistences are unstable; `baselineNondimParams` satisfies all these yet admits no positive
  5D equilibrium (`baseline_equilibrium_stability_summary`,
  `not_forall_unstableBoundary_exists_posCombinedEquilibrium`).
* Table 3 of `arXiv:2601.10405v1` labels $X^2_c$ (row 4) stable despite
  $\Sigma_2(J_{\mathrm{VSV}}(X^2_c)) < 0$, and lists extra rows with $y_2 = 2.73, 4.771 > 1$
  violating $y_u + y_2 < 1$ (`vsvOnly_equilibrium_y2_lt_one`).
-/

public section

namespace Papers.arxiv_2601_10405

/-! ### Section 1: 5D Full Interior Coexistence Equilibria $X^3_c$ -/

/-- Strictly positive 5D interior coexistence equilibrium predicate for `qssaVectorField p`. -/
@[expose]
def IsPosCombinedEquilibrium (p : NondimParams) (Y : Fin 5 → ℝ) : Prop :=
  0 < Y 0 ∧ 0 < Y 1 ∧ 0 < Y 2 ∧ 0 < Y 3 ∧ 0 < Y 4 ∧ qssaVectorField p Y = 0

/-- Definitional unfolding of `IsPosCombinedEquilibrium`. -/
theorem isPosCombinedEquilibrium_def (p : NondimParams) (Y : Fin 5 → ℝ) :
    IsPosCombinedEquilibrium p Y =
      (0 < Y 0 ∧ 0 < Y 1 ∧ 0 < Y 2 ∧ 0 < Y 3 ∧ 0 < Y 4 ∧ qssaVectorField p Y = 0) := rfl

/-- Equational characterization of `IsPosCombinedEquilibrium`. -/
@[simp, grind =] theorem isPosCombinedEquilibrium_iff (p : NondimParams) (Y : Fin 5 → ℝ) :
    IsPosCombinedEquilibrium p Y ↔
      0 < Y 0 ∧ 0 < Y 1 ∧ 0 < Y 2 ∧ 0 < Y 3 ∧ 0 < Y 4 ∧ qssaVectorField p Y = 0 := Iff.rfl

/-- Every positive 5D coexistence equilibrium belongs to `posVirusDomain`. -/
theorem mem_posVirusDomain_of_isPosCombinedEquilibrium {p : NondimParams} {Y : Fin 5 → ℝ}
    (hY : IsPosCombinedEquilibrium p Y) : Y ∈ posVirusDomain :=
  ⟨hY.1.le, hY.2.1.le, hY.2.2.1.le, hY.2.2.2.1, hY.2.2.2.2.1⟩

/-- Every positive 5D coexistence equilibrium belongs to $\mathbb{R}^5_+$. -/
theorem mem_nonnegOrthant_of_isPosCombinedEquilibrium {p : NondimParams} {Y : Fin 5 → ℝ}
    (hY : IsPosCombinedEquilibrium p Y) : Y ∈ nonnegOrthant :=
  posVirusDomain_subset_nonnegOrthant (mem_posVirusDomain_of_isPosCombinedEquilibrium hY)

/-- Under `p.IsPositive`, every positive 5D coexistence equilibrium belongs to `regularDomain p`. -/
theorem mem_regularDomain_of_isPosCombinedEquilibrium {p : NondimParams} (hp : p.IsPositive)
    {Y : Fin 5 → ℝ} (hY : IsPosCombinedEquilibrium p Y) : Y ∈ regularDomain p :=
  posVirusDomain_subset_regularDomain hp (mem_posVirusDomain_of_isPosCombinedEquilibrium hY)

/-- Exact algebraic reduction of the 5D QSSA steady-state system when $y_u, y_1, y_2 > 0$. -/
theorem qssaVectorField_eq_zero_iff_of_pos {p : NondimParams} (hp : p.IsPositive) {Y : Fin 5 → ℝ}
    (h0 : 0 < Y 0) (h1 : 0 < Y 1) (h2 : 0 < Y 2) :
    qssaVectorField p Y = 0 ↔
      Y 3 = (p.b₁ - p.a₁) / p.δ₁ * Y 1 ∧ Y 4 = (p.b₂ - p.a₂) / p.δ₂ * Y 2 ∧
      (p.b₁ - p.a₁) * p.β₁ * Y 0 = p.a₁ * p.δ₁ * (p.κ₁ + Y 0 + Y 1 + Y 2) ∧
      (p.b₂ - p.a₂) * p.β₂ * Y 0 =
        p.a₂ * p.δ₂ * (1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2) * (p.κ₂ + Y 0 + Y 1 + Y 2) ∧
      Y 0 * (1 - Y 0 - Y 1 - Y 2) = p.a₁ * Y 1 + p.a₂ * Y 2 := by
  have hδ₁ := hp.δ₁_pos; have hδ₂ := hp.δ₂_pos; have hκ₁ := hp.κ₁_pos; have hκ₂ := hp.κ₂_pos
  have hθ₁ := hp.θ₁_nonneg; have hθ₂ := hp.θ₂_pos
  set D₁ := p.κ₁ + Y 0 + Y 1 + Y 2; set D₂ := p.κ₂ + Y 0 + Y 1 + Y 2
  set S := 1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2
  have hD₁ : 0 < D₁ := by dsimp [D₁]; linarith
  have hD₂ : 0 < D₂ := by dsimp [D₂]; linarith
  have hS : 0 < S := by dsimp [S]; linarith [show 0 ≤ (p.θ₁ / (p.θ₂ + Y 1)) * Y 2 by positivity]
  constructor
  · intro hF
    have hF0 : Y 0 * (1 - Y 0 - Y 1 - Y 2) - p.β₁ * (Y 0 * Y 3) / D₁ -
        (p.β₂ / S) * (Y 0 * Y 4) / D₂ = 0 := by simpa [D₁, D₂, S] using congrFun hF 0
    have hF1 : p.β₁ * (Y 0 * Y 3) / D₁ - p.a₁ * Y 1 = 0 := by simpa [D₁] using congrFun hF 1
    have hF2 : (p.β₂ / S) * (Y 0 * Y 4) / D₂ - p.a₂ * Y 2 = 0 := by
      simpa [D₂, S] using congrFun hF 2
    have hF3 : p.b₁ * Y 1 - p.β₁ * (Y 0 * Y 3) / D₁ - p.δ₁ * Y 3 = 0 := by
      simpa [D₁] using congrFun hF 3
    have hF4 : p.b₂ * Y 2 - (p.β₂ / S) * (Y 0 * Y 4) / D₂ - p.δ₂ * Y 4 = 0 := by
      simpa [D₂, S] using congrFun hF 4
    have hx1_rel : Y 3 * p.δ₁ = (p.b₁ - p.a₁) * Y 1 := by linear_combination -(hF1 + hF3)
    have hx2_rel : Y 4 * p.δ₂ = (p.b₂ - p.a₂) * Y 2 := by linear_combination -(hF2 + hF4)
    have hinf1 := (div_eq_iff hD₁.ne').mp (sub_eq_zero.mp hF1)
    have hrel1_mul : Y 1 * ((p.b₁ - p.a₁) * p.β₁ * Y 0 - p.a₁ * p.δ₁ * D₁) = 0 := by
      linear_combination p.δ₁ * hinf1 - p.β₁ * Y 0 * hx1_rel
    have hinf2 : p.β₂ * (Y 0 * Y 4) = p.a₂ * Y 2 * S * D₂ := by
      linear_combination (div_eq_iff hS.ne').mp
        (by simpa [div_mul_eq_mul_div] using (div_eq_iff hD₂.ne').mp (sub_eq_zero.mp hF2))
    have hrel2_mul : Y 2 * ((p.b₂ - p.a₂) * p.β₂ * Y 0 - p.a₂ * p.δ₂ * S * D₂) = 0 := by
      linear_combination p.δ₂ * hinf2 - p.β₂ * Y 0 * hx2_rel
    exact ⟨by rw [div_mul_eq_mul_div, eq_div_iff hδ₁.ne']; exact hx1_rel,
      by rw [div_mul_eq_mul_div, eq_div_iff hδ₂.ne']; exact hx2_rel,
      sub_eq_zero.mp ((mul_eq_zero.mp hrel1_mul).resolve_left h1.ne'),
      sub_eq_zero.mp ((mul_eq_zero.mp hrel2_mul).resolve_left h2.ne'),
      by linear_combination hF0 + hF1 + hF2⟩
  · rintro ⟨hx1, hx2, hrel1, hrel2, hlog⟩
    have hx1_rel : Y 3 * p.δ₁ = (p.b₁ - p.a₁) * Y 1 :=
      (eq_div_iff hδ₁.ne').mp (by rw [hx1, div_mul_eq_mul_div])
    have hx2_rel : Y 4 * p.δ₂ = (p.b₂ - p.a₂) * Y 2 :=
      (eq_div_iff hδ₂.ne').mp (by rw [hx2, div_mul_eq_mul_div])
    have hinf1_mul : p.δ₁ * (p.β₁ * (Y 0 * Y 3) - p.a₁ * Y 1 * D₁) = 0 := by
      linear_combination Y 1 * hrel1 + p.β₁ * Y 0 * hx1_rel
    have hdiv1 : p.β₁ * (Y 0 * Y 3) / D₁ = p.a₁ * Y 1 :=
      (div_eq_iff hD₁.ne').mpr (sub_eq_zero.mp ((mul_eq_zero.mp hinf1_mul).resolve_left hδ₁.ne'))
    have hinf2_mul : p.δ₂ * (p.β₂ * (Y 0 * Y 4) - p.a₂ * Y 2 * S * D₂) = 0 := by
      linear_combination Y 2 * hrel2 + p.β₂ * Y 0 * hx2_rel
    have hdiv2 : (p.β₂ / S) * (Y 0 * Y 4) / D₂ = p.a₂ * Y 2 := by
      rw [div_mul_eq_mul_div, div_div, div_eq_iff (mul_ne_zero hS.ne' hD₂.ne')]
      linear_combination sub_eq_zero.mp ((mul_eq_zero.mp hinf2_mul).resolve_left hδ₂.ne')
    ext i; fin_cases i
    · change Y 0 * (1 - Y 0 - Y 1 - Y 2) - p.β₁ * (Y 0 * Y 3) / D₁ -
        (p.β₂ / S) * (Y 0 * Y 4) / D₂ = 0; rw [hdiv1, hdiv2]; linear_combination hlog
    · change p.β₁ * (Y 0 * Y 3) / D₁ - p.a₁ * Y 1 = 0; rw [hdiv1, sub_self]
    · change (p.β₂ / S) * (Y 0 * Y 4) / D₂ - p.a₂ * Y 2 = 0; rw [hdiv2, sub_self]
    · change p.b₁ * Y 1 - _ - p.δ₁ * Y 3 = 0; rw [hdiv1]; linear_combination -hx1_rel
    · change p.b₂ * Y 2 - _ - p.δ₂ * Y 4 = 0; rw [hdiv2]; linear_combination -hx2_rel

/-- Complete algebraic characterization of `IsPosCombinedEquilibrium p Y` under `p.IsPositive`. -/
theorem isPosCombinedEquilibrium_iff_algebraic {p : NondimParams} (hp : p.IsPositive)
    (Y : Fin 5 → ℝ) :
    IsPosCombinedEquilibrium p Y ↔
      0 < Y 0 ∧ 0 < Y 1 ∧ 0 < Y 2 ∧
      Y 3 = (p.b₁ - p.a₁) / p.δ₁ * Y 1 ∧ Y 4 = (p.b₂ - p.a₂) / p.δ₂ * Y 2 ∧
      (p.b₁ - p.a₁) * p.β₁ * Y 0 = p.a₁ * p.δ₁ * (p.κ₁ + Y 0 + Y 1 + Y 2) ∧
      (p.b₂ - p.a₂) * p.β₂ * Y 0 =
        p.a₂ * p.δ₂ * (1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2) * (p.κ₂ + Y 0 + Y 1 + Y 2) ∧
      Y 0 * (1 - Y 0 - Y 1 - Y 2) = p.a₁ * Y 1 + p.a₂ * Y 2 := by
  refine ⟨fun ⟨h0, h1, h2, _, _, hF⟩ ↦
    ⟨h0, h1, h2, (qssaVectorField_eq_zero_iff_of_pos hp h0 h1 h2).mp hF⟩, ?_⟩
  rintro ⟨h0, h1, h2, hx1, hx2, hrel1, hrel2, hlog⟩
  have hβ₁ := hp.β₁_pos; have hβ₂ := hp.β₂_pos; have ha₁ := hp.a₁_pos; have ha₂ := hp.a₂_pos
  have hδ₁ := hp.δ₁_pos; have hδ₂ := hp.δ₂_pos; have hκ₁ := hp.κ₁_pos; have hκ₂ := hp.κ₂_pos
  have hθ₁ := hp.θ₁_nonneg; have hθ₂ := hp.θ₂_pos
  have hD₁ : 0 < p.κ₁ + Y 0 + Y 1 + Y 2 := by linarith
  have hD₂ : 0 < p.κ₂ + Y 0 + Y 1 + Y 2 := by linarith
  have hS : 0 < 1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2 := by
    linarith [show 0 ≤ (p.θ₁ / (p.θ₂ + Y 1)) * Y 2 by positivity]
  have hb₁a₁ := pos_of_mul_pos_left
    (by rw [← mul_assoc, hrel1]; positivity : 0 < (p.b₁ - p.a₁) * (p.β₁ * Y 0)) (by positivity)
  have hb₂a₂ := pos_of_mul_pos_left
    (by rw [← mul_assoc, hrel2]; positivity : 0 < (p.b₂ - p.a₂) * (p.β₂ * Y 0)) (by positivity)
  exact ⟨h0, h1, h2, by rw [hx1]; positivity, by rw [hx2]; positivity,
    (qssaVectorField_eq_zero_iff_of_pos hp h0 h1 h2).mpr ⟨hx1, hx2, hrel1, hrel2, hlog⟩⟩

/-- At any positive 5D coexistence state, total tumor burden satisfies $y_u + y_1 + y_2 < 1$. -/
theorem totalDimensionlessTumor_lt_one_of_isPosCombinedEquilibrium {p : NondimParams}
    (hp : p.IsPositive) {Y : Fin 5 → ℝ} (hY : IsPosCombinedEquilibrium p Y) :
    Y 0 + Y 1 + Y 2 < 1 := by
  obtain ⟨h0, h1, h2, _, _, _, _, hlog⟩ := (isPosCombinedEquilibrium_iff_algebraic hp Y).mp hY
  have ha₁ := hp.a₁_pos; have ha₂ := hp.a₂_pos
  linarith [pos_of_mul_pos_right (by rw [hlog]; positivity : 0 < Y 0 * (1 - Y 0 - Y 1 - Y 2)) h0.le]

/-- Any positive 5D coexistence equilibrium requires $a_1 < b_1$ and $a_2 < b_2$. -/
theorem lt_burst_of_isPosCombinedEquilibrium {p : NondimParams} (hp : p.IsPositive)
    {Y : Fin 5 → ℝ} (hY : IsPosCombinedEquilibrium p Y) : p.a₁ < p.b₁ ∧ p.a₂ < p.b₂ := by
  rcases hY with ⟨h0, h1, h2, h3, h4, hF⟩
  obtain ⟨hx1, hx2, _, _, _⟩ := (qssaVectorField_eq_zero_iff_of_pos hp h0 h1 h2).mp hF
  have hd1 := (div_pos_iff_of_pos_right hp.δ₁_pos).mp (pos_of_mul_pos_left (hx1 ▸ h3) h1.le)
  have hd2 := (div_pos_iff_of_pos_right hp.δ₂_pos).mp (pos_of_mul_pos_left (hx2 ▸ h4) h2.le)
  exact ⟨by linarith, by linarith⟩

/-- Every positive 5D coexistence equilibrium lies inside `boundedDomain p`. -/
theorem mem_boundedDomain_of_isPosCombinedEquilibrium {p : NondimParams} (hp : p.IsPositive)
    {Y : Fin 5 → ℝ} (hY : IsPosCombinedEquilibrium p Y) : Y ∈ boundedDomain p := by
  have htot := totalDimensionlessTumor_lt_one_of_isPosCombinedEquilibrium hp hY
  have hburst := lt_burst_of_isPosCombinedEquilibrium hp hY
  obtain ⟨h0, h1, h2, hx1, hx2, _, _, _⟩ := (isPosCombinedEquilibrium_iff_algebraic hp Y).mp hY
  have ha₁ := hp.a₁_pos; have ha₂ := hp.a₂_pos; have hδ₁ := hp.δ₁_pos; have hδ₂ := hp.δ₂_pos
  rw [mem_boundedDomain_iff]
  refine ⟨mem_nonnegOrthant_of_isPosCombinedEquilibrium hY,
    by rw [totalDimensionlessTumor_def]; exact htot.le, ?_, ?_⟩
  · rw [hx1, div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by nlinarith [hburst.1]) hδ₁.le
  · rw [hx2, div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by nlinarith [hburst.2]) hδ₂.le

/-- Necessary dual supercriticality inequalities for 5D interior coexistence. -/
theorem supercritical_of_isPosCombinedEquilibrium {p : NondimParams} (hp : p.IsPositive)
    {Y : Fin 5 → ℝ} (hY : IsPosCombinedEquilibrium p Y) :
    p.a₁ * (p.δ₁ + p.β₁ + p.δ₁ * p.κ₁) < p.b₁ * p.β₁ ∧
      p.a₂ * (p.δ₂ + p.β₂ + p.δ₂ * p.κ₂) < p.b₂ * p.β₂ := by
  have htot := totalDimensionlessTumor_lt_one_of_isPosCombinedEquilibrium hp hY
  obtain ⟨h0, h1, h2, _, _, hrel1, hrel2, _⟩ := (isPosCombinedEquilibrium_iff_algebraic hp Y).mp hY
  have ha₁ := hp.a₁_pos; have ha₂ := hp.a₂_pos; have hδ₁ := hp.δ₁_pos; have hδ₂ := hp.δ₂_pos
  have hκ₁ := hp.κ₁_pos; have hκ₂ := hp.κ₂_pos; have hθ₁ := hp.θ₁_nonneg; have hθ₂ := hp.θ₂_pos
  have hmul1 : p.a₁ * p.δ₁ * ((p.κ₁ + 1) * Y 0) < (p.b₁ - p.a₁) * p.β₁ * Y 0 := by
    rw [hrel1]; exact mul_lt_mul_of_pos_left (by nlinarith) (mul_pos ha₁ hδ₁)
  have hvv : p.a₁ * (p.δ₁ + p.β₁ + p.δ₁ * p.κ₁) < p.b₁ * p.β₁ := by
    linarith [lt_of_mul_lt_mul_right
      (by linarith : p.a₁ * p.δ₁ * (p.κ₁ + 1) * Y 0 < (p.b₁ - p.a₁) * p.β₁ * Y 0) h0.le]
  have hS_ge : 1 ≤ 1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2 := by
    linarith [show 0 ≤ (p.θ₁ / (p.θ₂ + Y 1)) * Y 2 by positivity]
  have hSD₂_gt :
      (p.κ₂ + 1) * Y 0 < (1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2) * (p.κ₂ + Y 0 + Y 1 + Y 2) :=
    (by nlinarith : (p.κ₂ + 1) * Y 0 < p.κ₂ + Y 0 + Y 1 + Y 2).trans_le
      (le_mul_of_one_le_left (by linarith) hS_ge)
  have hmul2 : p.a₂ * p.δ₂ * ((p.κ₂ + 1) * Y 0) < (p.b₂ - p.a₂) * p.β₂ * Y 0 := by
    linarith [mul_lt_mul_of_pos_left hSD₂_gt (mul_pos ha₂ hδ₂), hrel2]
  have hvsv : p.a₂ * (p.δ₂ + p.β₂ + p.δ₂ * p.κ₂) < p.b₂ * p.β₂ := by
    linarith [lt_of_mul_lt_mul_right
      (by linarith : p.a₂ * p.δ₂ * (p.κ₂ + 1) * Y 0 < (p.b₂ - p.a₂) * p.β₂ * Y 0) h0.le]
  exact ⟨hvv, hvsv⟩

/-- Existence of a positive 5D coexistence equilibrium forces `IsStrongSynergyRegime p`. -/
theorem isStrongSynergyRegime_of_isPosCombinedEquilibrium {p : NondimParams} (hp : p.IsPositive)
    {Y : Fin 5 → ℝ} (hY : IsPosCombinedEquilibrium p Y) : IsStrongSynergyRegime p := by
  obtain ⟨hvv, hvsv⟩ := supercritical_of_isPosCombinedEquilibrium hp hY
  exact ⟨(one_lt_vvR0_iff hp).mpr hvv, (one_lt_vsvR0_iff hp).mpr hvsv⟩

/-- Equal-saturation ($\kappa_1 = \kappa_2$) replication asymmetry under `p.IsStrictlyPositive`. -/
theorem replicationAsymmetry_of_isPosCombinedEquilibrium {p : NondimParams}
    (hp : p.IsStrictlyPositive) (hκ : p.κ₁ = p.κ₂) {Y : Fin 5 → ℝ}
    (hY : IsPosCombinedEquilibrium p Y) :
    (p.b₁ - p.a₁) * p.β₁ / (p.a₁ * p.δ₁) < (p.b₂ - p.a₂) * p.β₂ / (p.a₂ * p.δ₂) ∧
      1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2 =
        ((p.b₂ - p.a₂) * p.β₂ * p.a₁ * p.δ₁) / ((p.b₁ - p.a₁) * p.β₁ * p.a₂ * p.δ₂) := by
  have hp_pos := hp.isPositive; have hθ₁ := hp.θ₁_pos
  have hburst := lt_burst_of_isPosCombinedEquilibrium hp_pos hY
  obtain ⟨h0, h1, h2, _, _, hrel1, hrel2, _⟩ :=
    (isPosCombinedEquilibrium_iff_algebraic hp_pos Y).mp hY
  have hβ₁ := hp_pos.β₁_pos; have ha₁ := hp_pos.a₁_pos; have hδ₁ := hp_pos.δ₁_pos
  have ha₂ := hp_pos.a₂_pos; have hδ₂ := hp_pos.δ₂_pos; have hθ₂ := hp_pos.θ₂_pos
  rw [← hκ] at hrel2; set S := 1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2
  have hb₁a₁ : 0 < p.b₁ - p.a₁ := sub_pos.mpr hburst.1
  have hden : 0 < (p.b₁ - p.a₁) * p.β₁ * p.a₂ * p.δ₂ := by positivity
  have hS_mul : S * ((p.b₁ - p.a₁) * p.β₁ * p.a₂ * p.δ₂) = (p.b₂ - p.a₂) * p.β₂ * p.a₁ * p.δ₁ :=
    mul_right_cancel₀ h0.ne' (by linear_combination p.a₂ * p.δ₂ * S * hrel1 - p.a₁ * p.δ₁ * hrel2)
  have hS_gt_one : 1 < S := by
    dsimp [S]; linarith [show 0 < (p.θ₁ / (p.θ₂ + Y 1)) * Y 2 by positivity]
  have hcross : (p.b₁ - p.a₁) * p.β₁ * (p.a₂ * p.δ₂) < (p.b₂ - p.a₂) * p.β₂ * (p.a₁ * p.δ₁) := by
    linarith [lt_mul_of_one_lt_left hden hS_gt_one, hS_mul]
  exact ⟨(div_lt_div_iff₀ (mul_pos ha₁ hδ₁) (mul_pos ha₂ hδ₂)).mpr hcross,
    (eq_div_iff hden.ne').mpr hS_mul⟩

/-- Nonlinear 5D local exponential stability around a Hurwitz-stable positive coexistence state. -/
theorem exists_ball_localExpDecay_of_isPosCombinedEquilibrium {p : NondimParams} (hp : p.IsPositive)
    {Y : Fin 5 → ℝ} (hY : IsPosCombinedEquilibrium p Y)
    (hJ : (qssaJacobianAt p Y).IsHurwitzStable) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ y : ℝ → Fin 5 → ℝ, ContinuousOn y (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt y (qssaVectorField p (y t)) (Set.Ici 0) t) →
        ‖y 0 - Y‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖y t - Y‖ < r ∧ ‖y t - Y‖ ≤ K * Real.exp (-α * t) * ‖y 0 - Y‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr hY.2.2.2.2.2
    (hasFDerivAt_qssaVectorField_of_mem_regularDomain
      (mem_regularDomain_of_isPosCombinedEquilibrium hp hY)) hJ

private lemma qssaJacobianAt_def_aux (p : NondimParams) (Y : Fin 5 → ℝ) :
    qssaJacobianAt p Y =
      let D₁ := p.κ₁ + Y 0 + Y 1 + Y 2; let D₂ := p.κ₂ + Y 0 + Y 1 + Y 2
      let T := p.θ₂ + Y 1; let S := 1 + (p.θ₁ / T) * Y 2; let β₂eff := p.β₂ / S
      let d₁₀ := p.β₁ * Y 3 * (p.κ₁ + Y 1 + Y 2) / D₁ ^ 2; let d₁₃ := p.β₁ * Y 0 / D₁
      let d₁₁ := -p.β₁ * (Y 0 * Y 3) / D₁ ^ 2; let d₂₄ := β₂eff * Y 0 / D₂
      let d₂₀ := β₂eff * Y 4 * (p.κ₂ + Y 1 + Y 2) / D₂ ^ 2
      let d₂₁ := (p.β₂ * p.θ₁ * Y 2 / (S ^ 2 * T ^ 2)) * (Y 0 * Y 4) / D₂ -
        β₂eff * (Y 0 * Y 4) / D₂ ^ 2
      let d₂₂ := -(p.β₂ * p.θ₁ / (S ^ 2 * T)) * (Y 0 * Y 4) / D₂ - β₂eff * (Y 0 * Y 4) / D₂ ^ 2
      Matrix.of
        ![![1 - 2 * Y 0 - Y 1 - Y 2 - d₁₀ - d₂₀, -Y 0 - d₁₁ - d₂₁, -Y 0 - d₁₁ - d₂₂, -d₁₃, -d₂₄],
          ![d₁₀, d₁₁ - p.a₁, d₁₁, d₁₃, 0], ![d₂₀, d₂₁, d₂₂ - p.a₂, 0, d₂₄],
          ![-d₁₀, p.b₁ - d₁₁, -d₁₁, -d₁₃ - p.δ₁, 0],
          ![-d₂₀, -d₂₁, p.b₂ - d₂₂, 0, -d₂₄ - p.δ₂]] := rfl

private noncomputable def witParams5D : NondimParams :=
  { β₁ := 1 / 4, β₂ := 1, κ₁ := 5 / 4, κ₂ := 5 / 4, a₁ := 1 / 2, a₂ := 1 / 2,
    b₁ := 5 / 2, b₂ := 5 / 2, δ₁ := 1 / 4, δ₂ := 1 / 2, θ₁ := 8, θ₂ := 7 / 8 }
private noncomputable def witState5D : Fin 5 → ℝ := mkQssaState (1 / 2) (1 / 8) (1 / 8) 1 (1 / 2)
private def witB5D : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
  ![![-6, -5, -41, 10, -11], ![2, -16, 0, 3, 8], ![19, 0, 3, 4, -5],
    ![-6, 78, 54, 0, 75], ![-77, 4, 40, 12, -24]]
private noncomputable def witP5D : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
  ![![-18292 / 4651205, -3204 / 1788925, 658556 / 23256025, -584 / 1788925, -132889 / 23256025],
    ![7467 / 930241, -13354 / 357785, 37521 / 4651205, 6098 / 1073355, -219 / 4651205],
    ![-79058 / 4651205, 12284 / 1788925, 438799 / 23256025, 17 / 5366775, 143219 / 23256025],
    ![166968 / 4651205, 81431 / 1788925, 1783816 / 23256025, 57928 / 5366775, 383046 / 23256025],
    ![3326 / 930241, 12068 / 357785, -91672 / 4651205, 7939 / 1073355, -22522 / 4651205]]
private noncomputable def witJB5D : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
  ![![65 / 8, 69 / 16, 9, -257 / 32, 5 / 16], ![-83 / 32, 413 / 32, -9 / 16, -25 / 32, -7 / 16],
    ![-801 / 32, 1 / 32, -19 / 16, -11 / 16, -1 / 8],
    ![259 / 32, -2061 / 32, -207 / 16, 217 / 32, -37 / 16],
    ![3249 / 32, -65 / 32, -205 / 16, 43 / 16, 17 / 8]]
private noncomputable def witM5D : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
  ![![-75503733 / 57245600, -4880303 / 744192800, 269681 / 28622800,
      -301763 / 74419280, -1303 / 84760],
    ![2801 / 2146710, -60477439 / 74419280, 15399 / 1431140, -219113 / 89303136, 467 / 101712],
    ![-500821 / 171736800, 2380513 / 744192800, -7390101 / 28622800,
      60165883 / 446515680, 1223 / 508560],
    ![2282011 / 171736800, 11941817 / 744192800, -4129909 / 28622800,
      -115709593 / 446515680, -4193 / 508560],
    ![107983 / 34347360, -2442919 / 148838560, 16943 / 5724560,
      -390487 / 89303136, -3923 / 101712]]

private lemma isStrictlyPositive_witParams5D : witParams5D.IsStrictlyPositive := by
  rw [NondimParams.isStrictlyPositive_iff, NondimParams.isPositive_iff]; norm_num [witParams5D]

private lemma isPosCombinedEquilibrium_wit5D : IsPosCombinedEquilibrium witParams5D witState5D := by
  rw [isPosCombinedEquilibrium_iff]
  refine ⟨by norm_num [witState5D], by norm_num [witState5D], by norm_num [witState5D],
    by norm_num [witState5D], by norm_num [witState5D], ?_⟩
  ext i; fin_cases i <;> simp [witParams5D, witState5D] <;> norm_num

private lemma isHurwitzStable_wit5D : (qssaJacobianAt witParams5D witState5D).IsHurwitzStable := by
  have hPB : witP5D * witB5D = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_five, witP5D, witB5D] <;> norm_num
  have hB_det : witB5D.det ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have hdet : witP5D.det * witB5D.det = 1 := by rw [← Matrix.det_mul, hPB, Matrix.det_one]
    rwa [h0, mul_zero] at hdet
  have hJB : qssaJacobianAt witParams5D witState5D * witB5D = witJB5D := by
    rw [qssaJacobianAt_def_aux]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_five, witParams5D, witState5D, witB5D, witJB5D] <;>
      norm_num
  have hM : witP5D * witJB5D = witM5D := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_five, witP5D, witJB5D, witM5D] <;> norm_num
  rw [← Matrix.isHurwitzStable_conj_iff hB_det, Matrix.inv_eq_left_inv hPB,
    Matrix.mul_assoc, hJB, hM]
  refine Matrix.isHurwitzStable_of_add_offDiagRowSum_neg fun i ↦ ?_
  fin_cases i <;> simp [Matrix.offDiagRowSum_def, Fin.sum_univ_five, witM5D] <;> norm_num

/-- Non-vacuity and realizability of Hurwitz-stable 5D full interior coexistence. -/
theorem exists_posCombinedEquilibrium_isHurwitzStable :
    ∃ (p : NondimParams) (Y : Fin 5 → ℝ), p.IsStrictlyPositive ∧ IsStrongSynergyRegime p ∧
      IsPosCombinedEquilibrium p Y ∧ (qssaJacobianAt p Y).IsHurwitzStable :=
  ⟨witParams5D, witState5D, isStrictlyPositive_witParams5D,
    isStrongSynergyRegime_of_isPosCombinedEquilibrium
      isStrictlyPositive_witParams5D.isPositive isPosCombinedEquilibrium_wit5D,
    isPosCombinedEquilibrium_wit5D, isHurwitzStable_wit5D⟩

/-- Concrete nonlinear local exponential stability witness for 5D full interior coexistence. -/
theorem exists_posCombinedEquilibrium_localExpDecay :
    ∃ (p : NondimParams) (Y : Fin 5 → ℝ), p.IsStrictlyPositive ∧ IsPosCombinedEquilibrium p Y ∧
      ∀ r > (0 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ y : ℝ → Fin 5 → ℝ, ContinuousOn y (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt y (qssaVectorField p (y t)) (Set.Ici 0) t) →
          ‖y 0 - Y‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖y t - Y‖ < r ∧ ‖y t - Y‖ ≤ K * Real.exp (-α * t) * ‖y 0 - Y‖ :=
  ⟨witParams5D, witState5D, isStrictlyPositive_witParams5D, isPosCombinedEquilibrium_wit5D,
    fun _ hr ↦ exists_ball_localExpDecay_of_isPosCombinedEquilibrium
      isStrictlyPositive_witParams5D.isPositive isPosCombinedEquilibrium_wit5D
      isHurwitzStable_wit5D hr⟩

/-! ### Section 2: Calibrated Baseline Steady-State Audit & Stability Counterexamples -/

/-- No strictly positive 5D interior coexistence equilibrium exists for `baselineNondimParams`. -/
theorem not_exists_isPosCombinedEquilibrium_baselineNondimParams :
    ¬ ∃ Y : Fin 5 → ℝ, IsPosCombinedEquilibrium baselineNondimParams Y := by
  rintro ⟨Y, hY⟩
  have hp := isStrictlyPositive_baselineNondimParams
  have htot := totalDimensionlessTumor_lt_one_of_isPosCombinedEquilibrium hp.isPositive hY
  have hκ : baselineNondimParams.κ₁ = baselineNondimParams.κ₂ := by
    rw [baselineNondimParams_κ₁, baselineNondimParams_κ₂]
  have hasym := (replicationAsymmetry_of_isPosCombinedEquilibrium hp hκ hY).2
  obtain ⟨h0, h1, h2, _, _, hrel1, _, hlog⟩ :=
    (isPosCombinedEquilibrium_iff_algebraic hp.isPositive Y).mp hY
  rw [baselineNondimParams_b₁, baselineNondimParams_a₁, baselineNondimParams_β₁,
    baselineNondimParams_δ₁, baselineNondimParams_κ₁] at hrel1
  rw [baselineNondimParams_a₁, baselineNondimParams_a₂] at hlog
  rw [baselineNondimParams_θ₁, baselineNondimParams_θ₂, baselineNondimParams_b₂,
    baselineNondimParams_a₂, baselineNondimParams_β₂, baselineNondimParams_a₁,
    baselineNondimParams_δ₁, baselineNondimParams_b₁, baselineNondimParams_β₁,
    baselineNondimParams_δ₂] at hasym
  have hy2_lt : Y 2 < 24 / 1000 := by
    have : Y 0 < 12 / 10000 := by linarith
    have : Y 0 * (1 - Y 0 - Y 1 - Y 2) < Y 0 := by nlinarith
    linarith
  have hS_gt : 19 < 1 + (2e-8 / (5e-11 + Y 1)) * Y 2 := by rw [hasym]; norm_num
  have hdiv_gt : 18 < (2e-8 * Y 2) / (5e-11 + Y 1) := by
    linarith [div_mul_eq_mul_div (2e-8 : ℝ) (5e-11 + Y 1) (Y 2)]
  linarith [(lt_div_iff₀ (by linarith : (0 : ℝ) < 5e-11 + Y 1)).mp hdiv_gt]

/-- Any VSV-only equilibrium $X = (y_u, y_2, x_2)$ with $y_u \ge 0$ and $y_2 > 0$ satisfies
$0 < y_u$, $y_u + y_2 < 1$, and $y_2 < 1$. -/
theorem vsvOnly_equilibrium_y2_lt_one {p : NondimParams} (hp : p.IsPositive) {X : Fin 3 → ℝ}
    (h0_nn : 0 ≤ X 0) (h1 : 0 < X 1) (hF : vsvOnlyVectorField p X = 0) :
    0 < X 0 ∧ X 0 + X 1 < 1 ∧ X 1 < 1 := by
  have ha₂ := hp.a₂_pos
  have hF0 : X 0 * (1 - X 0 - X 1) -
      (p.β₂ / (1 + (p.θ₁ / p.θ₂) * X 1)) * (X 0 * X 2) / (p.κ₂ + X 0 + X 1) = 0 := by
    simpa using congrFun hF 0
  have hF1 : (p.β₂ / (1 + (p.θ₁ / p.θ₂) * X 1)) * (X 0 * X 2) / (p.κ₂ + X 0 + X 1) -
      p.a₂ * X 1 = 0 := by simpa using congrFun hF 1
  have hrhs_pos : 0 < X 0 * (1 - X 0 - X 1) := by
    rw [show X 0 * (1 - X 0 - X 1) = p.a₂ * X 1 by linear_combination hF0 + hF1]; positivity
  have h0 : 0 < X 0 := lt_of_le_of_ne h0_nn fun h0 ↦
    lt_irrefl (0 : ℝ) (by rw [← h0, zero_mul] at hrhs_pos; exact hrhs_pos)
  have hsub : 0 < 1 - X 0 - X 1 := pos_of_mul_pos_right hrhs_pos h0_nn
  exact ⟨h0, by linarith, by linarith⟩

/-- Any embedded VSV-only equilibrium `embedVSVOnly X` with $X_0 \ge 0$ and $X_1 > 0$ satisfies
$0 < X_0$, $X_0 + X_1 < 1$, and $X_1 < 1$. -/
theorem embedVSVOnly_equilibrium_y2_lt_one {p : NondimParams} (hp : p.IsPositive) {X : Fin 3 → ℝ}
    (h0_nn : 0 ≤ X 0) (h1 : 0 < X 1) (hF : qssaVectorField p (embedVSVOnly X) = 0) :
    0 < X 0 ∧ X 0 + X 1 < 1 ∧ X 1 < 1 := by
  rw [qssaVectorField_embedVSVOnly] at hF
  refine vsvOnly_equilibrium_y2_lt_one hp h0_nn h1 (funext fun i ↦ ?_)
  fin_cases i <;> [simpa using congrFun hF 0; simpa using congrFun hF 2; simpa using congrFun hF 4]

private noncomputable def monoJacobianAux (u y x β κ c a b δ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let S := 1 + c * y; let D := κ + u + y
  let d₀ := (β / S) * x * (κ + y) / D ^ 2; let d₂ := (β / S) * u / D
  let d₁ := -(β * c / S ^ 2) * (u * x) / D - (β / S) * (u * x) / D ^ 2
  Matrix.of ![![1 - 2 * u - y - d₀, -u - d₁, -d₂], ![d₀, d₁ - a, d₂], ![-d₀, b - d₁, -d₂ - δ]]

private lemma vvOnlyJacobianAt_def_aux (p : NondimParams) (X : Fin 3 → ℝ) :
    vvOnlyJacobianAt p X =
      let D := p.κ₁ + X 0 + X 1; let d₀ := p.β₁ * X 2 * (p.κ₁ + X 1) / D ^ 2
      let d₁ := -p.β₁ * (X 0 * X 2) / D ^ 2; let d₂ := p.β₁ * X 0 / D
      Matrix.of ![![1 - 2 * X 0 - X 1 - d₀, -X 0 - d₁, -d₂],
        ![d₀, d₁ - p.a₁, d₂], ![-d₀, p.b₁ - d₁, -d₂ - p.δ₁]] := rfl

private lemma vsvOnlyJacobianAt_eq_monoJacobianAux (p : NondimParams) (X : Fin 3 → ℝ) :
    vsvOnlyJacobianAt p X =
      monoJacobianAux (X 0) (X 1) (X 2) p.β₂ p.κ₂ (p.θ₁ / p.θ₂) p.a₂ p.b₂ p.δ₂ := rfl

private lemma vvOnlyJacobianAt_eq_monoJacobianAux (p : NondimParams) (X : Fin 3 → ℝ) :
    vvOnlyJacobianAt p X = monoJacobianAux (X 0) (X 1) (X 2) p.β₁ p.κ₁ 0 p.a₁ p.b₁ p.δ₁ := by
  rw [vvOnlyJacobianAt_def_aux]
  ext i j; fin_cases i <;> fin_cases j <;> simp [monoJacobianAux, neg_div]

private def equivVVAux : Fin 3 ⊕ Fin 2 ≃ Fin 5 where
  toFun := Sum.elim ![0, 1, 3] ![2, 4]
  invFun := ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1]
  left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
private def equivVSVAux : Fin 3 ⊕ Fin 2 ≃ Fin 5 where
  toFun := Sum.elim ![0, 2, 4] ![1, 3]
  invFun := ![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2]
  left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private lemma charpoly_qssaJacobianAt_embedVVOnly_dvd_aux (p : NondimParams) (X : Fin 3 → ℝ) :
    (vvOnlyJacobianAt p X).charpoly ∣ (qssaJacobianAt p (embedVVOnly X)).charpoly := by
  set J := qssaJacobianAt p (embedVVOnly X)
  let M₁₂ := Matrix.of fun (i : Fin 3) (j : Fin 2) ↦ J (equivVVAux (.inl i)) (equivVVAux (.inr j))
  let M₂₂ := Matrix.of fun (i : Fin 2) (j : Fin 2) ↦ J (equivVVAux (.inr i)) (equivVVAux (.inr j))
  have hblk : Matrix.reindex equivVVAux.symm equivVVAux.symm J =
      Matrix.fromBlocks (vvOnlyJacobianAt p X) M₁₂ 0 M₂₂ := by
    ext (i | i) (j | j) <;> try rfl
    · fin_cases i <;> fin_cases j <;>
        simp [J, qssaJacobianAt_def_aux, vvOnlyJacobianAt_def_aux, equivVVAux]
    · fin_cases i <;> fin_cases j <;> simp [J, qssaJacobianAt_def_aux, equivVVAux]
  exact ⟨M₂₂.charpoly, by
    rw [← Matrix.charpoly_reindex equivVVAux.symm J, hblk, Matrix.charpoly_fromBlocks_zero₂₁]⟩

private lemma charpoly_qssaJacobianAt_embedVSVOnly_dvd_aux (p : NondimParams) (X : Fin 3 → ℝ) :
    (vsvOnlyJacobianAt p X).charpoly ∣ (qssaJacobianAt p (embedVSVOnly X)).charpoly := by
  set J := qssaJacobianAt p (embedVSVOnly X)
  let M₁₂ := Matrix.of fun (i : Fin 3) (j : Fin 2) ↦ J (equivVSVAux (.inl i)) (equivVSVAux (.inr j))
  let M₂₂ := Matrix.of fun (i : Fin 2) (j : Fin 2) ↦ J (equivVSVAux (.inr i)) (equivVSVAux (.inr j))
  have hd : p.β₂ * (p.θ₁ / p.θ₂) / (1 + (p.θ₁ / p.θ₂) * X 1) ^ 2 =
      p.β₂ * p.θ₁ / ((1 + (p.θ₁ / p.θ₂) * X 1) ^ 2 * p.θ₂) := by
    rw [← mul_div_assoc, div_div, mul_comm p.θ₂]
  have hblk : Matrix.reindex equivVSVAux.symm equivVSVAux.symm J =
      Matrix.fromBlocks (vsvOnlyJacobianAt p X) M₁₂ 0 M₂₂ := by
    ext (i | i) (j | j) <;> try rfl
    · fin_cases i <;> fin_cases j <;>
        simp [J, qssaJacobianAt_def_aux, vsvOnlyJacobianAt_eq_monoJacobianAux, monoJacobianAux,
          equivVSVAux, hd]
    · fin_cases i <;> fin_cases j <;> simp [J, qssaJacobianAt_def_aux, equivVSVAux]
  exact ⟨M₂₂.charpoly, by
    rw [← Matrix.charpoly_reindex equivVSVAux.symm J, hblk, Matrix.charpoly_fromBlocks_zero₂₁]⟩

private lemma not_isHurwitzStable_of_charpoly_dvd_aux {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {M₁ : Matrix ι₁ ι₁ ℝ} {M₂ : Matrix ι₂ ι₂ ℝ}
    (hdvd : M₁.charpoly ∣ M₂.charpoly) (hM₁ : ¬ M₁.IsHurwitzStable) :
    ¬ M₂.IsHurwitzStable := fun hM₂ ↦ hM₁ <| by
  obtain ⟨Q, hQ⟩ := hdvd; rw [Matrix.isHurwitzStable_iff] at hM₂ ⊢
  exact fun z hz ↦ hM₂ z (by rw [hQ, map_mul, hz, zero_mul])

private lemma mono_principalMinorSum_two_neg_aux {u y x β κ c a b δ : ℝ}
    (hu : 0 < u) (hy : 0 < y) (hβ : 0 < β) (hκ : 0 < κ) (hc : 0 ≤ c) (ha : 0 < a)
    (hy_rel : y * (u + a) = u * (1 - u)) (hx_rel : x * δ = (b - a) * y)
    (hinf : (β / (1 + c * y)) * (u * x) = a * y * (κ + u + y))
    (h1 : 2 * u + y + (κ + u + y) ≤ 1) (h2 : 2 * u + y + δ ≤ 1)
    (h3 : δ * (κ + u + y) < a * (1 - (κ + u + y) - u)) :
    (monoJacobianAux u y x β κ c a b δ).principalMinorSum 2 < 0 := by
  dsimp only [monoJacobianAux]
  set S := 1 + c * y; set D := κ + u + y; set d₀ := (β / S) * x * (κ + y) / D ^ 2
  set d₁ := -(β * c / S ^ 2) * (u * x) / D - (β / S) * (u * x) / D ^ 2; set d₂ := (β / S) * u / D
  have hS_pos : 0 < S := by dsimp [S]; linarith [mul_nonneg hc hy.le]
  have hD_pos : 0 < D := by dsimp [D]; linarith
  have hS : S ≠ 0 := hS_pos.ne'; have hD : D ≠ 0 := hD_pos.ne'
  have hS2 : S ^ 2 ≠ 0 := pow_ne_zero 2 hS; have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hinf_S : β * (u * x) = a * y * S * D := by
    linear_combination (div_eq_iff hS).mp (by simpa [div_mul_eq_mul_div, S, D] using hinf)
  have hd₂_rel : d₂ * (b - a) = a * δ := by
    dsimp [d₂]; rw [div_mul_eq_mul_div, div_eq_iff hD]
    have hmul : y * ((β / S) * u * (b - a) - a * δ * D) = 0 := by
      linear_combination δ * hinf - (β / S) * u * hx_rel
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hy.ne')
  have hid : (Matrix.of ![![1 - 2 * u - y - d₀, -u - d₁, -d₂], ![d₀, d₁ - a, d₂],
        ![-d₀, b - d₁, -d₂ - δ]]).principalMinorSum 2 =
      (-a * y * (1 - 2 * u - y - D) + u * (δ * D - a * (1 - D - u)) -
        (1 - 2 * u - y) * (β / S) * u - (1 - 2 * u - y - δ) * (a * y * c * D / S)) / D := by
    rw [Matrix.principalMinorSum_two_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hpoly : ((1 - 2 * u - y - d₀) * (d₁ - a) - (-u - d₁) * d₀) +
        ((1 - 2 * u - y - d₀) * (-d₂ - δ) - (-d₂) * (-d₀)) +
        ((d₁ - a) * (-d₂ - δ) - d₂ * (b - d₁)) =
        (1 - 2 * u - y - δ) * d₁ - (1 - 2 * u - y) * d₂ +
          (d₀ * (u + a + δ) - (a + δ) * (1 - 2 * u - y)) + (a * δ - d₂ * (b - a)) := by ring
    rw [hpoly, hd₂_rel, sub_self, add_zero]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hu.ne' hS2) hD2)
    have h_d₀ : u * S ^ 2 * D ^ 2 * d₀ = S * (β * (u * x)) * (D - u) := by
      dsimp [d₀]; field_simp [hS, hD]; ring
    have h_d₁ : u * S ^ 2 * D ^ 2 * d₁ = -u * (β * (u * x)) * (c * D + S) := by
      dsimp [d₁]; field_simp [hS, hD]; ring
    have h_d₂ : u * S ^ 2 * D ^ 2 * d₂ = u ^ 2 * S * D * β := by dsimp [d₂]; field_simp [hS, hD]
    have hlhs : u * S ^ 2 * D ^ 2 * ((1 - 2 * u - y - δ) * d₁ - (1 - 2 * u - y) * d₂ +
          (d₀ * (u + a + δ) - (a + δ) * (1 - 2 * u - y))) =
        (1 - 2 * u - y - δ) * (u * S ^ 2 * D ^ 2 * d₁) -
          (1 - 2 * u - y) * (u * S ^ 2 * D ^ 2 * d₂) +
          (u + a + δ) * (u * S ^ 2 * D ^ 2 * d₀) -
          u * S ^ 2 * D ^ 2 * (a + δ) * (1 - 2 * u - y) := by ring
    have hrhs : u * S ^ 2 * D ^ 2 * ((-a * y * (1 - 2 * u - y - D) + u * (δ * D - a * (1 - D - u)) -
          (1 - 2 * u - y) * (β / S) * u - (1 - 2 * u - y - δ) * (a * y * c * D / S)) / D) =
        u * D * (S ^ 2 * (-a * y * (1 - 2 * u - y - D) + u * (δ * D - a * (1 - D - u))) -
          (1 - 2 * u - y) * β * u * S - (1 - 2 * u - y - δ) * a * y * c * D * S) := by
      field_simp [hS, hD]
    rw [hlhs, hrhs, h_d₀, h_d₁, h_d₂]
    linear_combination
      (S * (u + a + δ) * (D - u) - u * (1 - 2 * u - y - δ) * (c * D + S)) * hinf_S +
      D * S ^ 2 * (a * (D - u) + δ * D) * hy_rel
  rw [hid]; refine div_neg_of_neg_of_pos ?_ hD_pos
  have ht1 : 0 ≤ a * y * (1 - 2 * u - y - D) := mul_nonneg (by positivity) (by dsimp [D]; linarith)
  have ht2 : u * (δ * D - a * (1 - D - u)) < 0 := mul_neg_of_pos_of_neg hu (by dsimp [D]; linarith)
  have ht3 : 0 ≤ (1 - 2 * u - y) * (β / S) * u :=
    mul_nonneg (mul_nonneg (by linarith) (by positivity)) hu.le
  have ht4 : 0 ≤ (1 - 2 * u - y - δ) * (a * y * c * D / S) :=
    mul_nonneg (by linarith) (by positivity)
  linarith

private noncomputable def vsvCubicAux (p : NondimParams) (u : ℝ) : ℝ :=
  let c := p.θ₁ / p.θ₂
  (p.b₂ - p.a₂) * p.β₂ * u * (u + p.a₂) ^ 2 -
    p.a₂ * p.δ₂ * (u + p.a₂ + c * u * (1 - u)) * ((p.κ₂ + p.a₂ + 1) * u + p.κ₂ * p.a₂)

private lemma vsvCubicAux_eq_zero_of_isPosMonoEquilibrium {p : NondimParams} (hp : p.IsPositive)
    {X : Fin 3 → ℝ} (hX : IsPosMonoEquilibrium (vsvOnlyVectorField p) X) :
    vsvCubicAux p (X 0) = 0 := by
  obtain ⟨hy2, _, hrel⟩ := (isPosVSVOnlyEquilibrium_iff hp hX.1 hX.2.1).mp hX.2.2.2
  have hy2_rel := (eq_div_iff (by linarith [hX.1, hp.a₂_pos] : X 0 + p.a₂ ≠ 0)).mp hy2
  set c := p.θ₁ / p.θ₂
  have hS_mul : (1 + c * X 1) * (X 0 + p.a₂) = X 0 + p.a₂ + c * X 0 * (1 - X 0) := by
    linear_combination c * hy2_rel
  have hD_mul : (p.κ₂ + X 0 + X 1) * (X 0 + p.a₂) = (p.κ₂ + p.a₂ + 1) * X 0 + p.κ₂ * p.a₂ := by
    linear_combination hy2_rel
  unfold vsvCubicAux; dsimp only; rw [← hS_mul, ← hD_mul]
  linear_combination (X 0 + p.a₂) ^ 2 * hrel

private lemma vsvCubicAux_baseline_strictMonoOn :
    StrictMonoOn (vsvCubicAux baselineNondimParams) (Set.Ici 0) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  have hu₁0 : 0 ≤ u₁ := hu₁; have hu₂0 : 0 ≤ u₂ := hu₂
  simp only [vsvCubicAux, baselineNondimParams_b₂, baselineNondimParams_a₂,
    baselineNondimParams_β₂, baselineNondimParams_δ₂, baselineNondimParams_θ₁,
    baselineNondimParams_θ₂, baselineNondimParams_κ₂]
  have hsq : u₁ ^ 2 < u₂ ^ 2 := by nlinarith
  nlinarith [show u₂ ^ 3 - u₁ ^ 3 = (u₂ - u₁) * (u₂ ^ 2 + u₂ * u₁ + u₁ ^ 2) by ring]

/-- Under `baselineNondimParams`, there exists a unique positive VSV-only coexistence equilibrium
$X^2_c = (y_u^*, y_2^*, x_2^*)$, satisfying $7.60 \times 10^{-6} < y_u^* < 7.61 \times 10^{-6}$,
$1.45 \times 10^{-4} < y_2^* < 1.47 \times 10^{-4}$, $4.20 < x_2^* < 4.21$, and
$\Sigma_2(J_{\mathrm{VSV}}(X^2_c)) < 0$, so $X^2_c$ is Hurwitz unstable in both 3D and 5D. -/
theorem existsUnique_pos_vsvOnlyEquilibrium_baselineNondimParams_unstable :
    (∃! X : Fin 3 → ℝ, IsPosMonoEquilibrium (vsvOnlyVectorField baselineNondimParams) X) ∧
    ∀ X : Fin 3 → ℝ, IsPosMonoEquilibrium (vsvOnlyVectorField baselineNondimParams) X →
      X 0 ∈ Set.Ioo (760 / 10 ^ 8) (761 / 10 ^ 8) ∧
      X 1 ∈ Set.Ioo (145 / 10 ^ 6) (147 / 10 ^ 6) ∧ X 2 ∈ Set.Ioo (420 / 100) (421 / 100) ∧
      (vsvOnlyJacobianAt baselineNondimParams X).principalMinorSum 2 < 0 ∧
      ¬ (vsvOnlyJacobianAt baselineNondimParams X).IsHurwitzStable ∧
      ¬ (qssaJacobianAt baselineNondimParams (embedVSVOnly X)).IsHurwitzStable := by
  have hp := isPositive_baselineNondimParams
  obtain ⟨X₀, hX₀, _⟩ := exists_pos_vsvOnlyEquilibrium_of_lt hp
    ((one_lt_vsvR0_iff hp).mp isStrongSynergyRegime_baselineNondimParams.2)
  have huniq : ∀ X₁ X₂ : Fin 3 → ℝ,
      IsPosMonoEquilibrium (vsvOnlyVectorField baselineNondimParams) X₁ →
      IsPosMonoEquilibrium (vsvOnlyVectorField baselineNondimParams) X₂ → X₁ = X₂ := by
    intro X₁ X₂ h₁ h₂
    have hu_eq : X₁ 0 = X₂ 0 := vsvCubicAux_baseline_strictMonoOn.injOn h₁.1.le h₂.1.le
      ((vsvCubicAux_eq_zero_of_isPosMonoEquilibrium hp h₁).trans
        (vsvCubicAux_eq_zero_of_isPosMonoEquilibrium hp h₂).symm)
    obtain ⟨hy₁, hx₁, _⟩ := (isPosVSVOnlyEquilibrium_iff hp h₁.1 h₁.2.1).mp h₁.2.2.2
    obtain ⟨hy₂, hx₂, _⟩ := (isPosVSVOnlyEquilibrium_iff hp h₂.1 h₂.2.1).mp h₂.2.2.2
    have hy_eq : X₁ 1 = X₂ 1 := by rw [hy₁, hy₂, hu_eq]
    have hx_eq : X₁ 2 = X₂ 2 := by rw [hx₁, hx₂, hy_eq]
    ext i; fin_cases i <;> assumption
  refine ⟨⟨X₀, hX₀, fun Y hY ↦ huniq Y X₀ hY hX₀⟩, fun X hX ↦ ?_⟩
  have hcX := vsvCubicAux_eq_zero_of_isPosMonoEquilibrium hp hX
  have hg_bds : vsvCubicAux baselineNondimParams (760 / 10 ^ 8) < 0 ∧
      0 < vsvCubicAux baselineNondimParams (761 / 10 ^ 8) := by
    simp only [vsvCubicAux, baselineNondimParams_b₂, baselineNondimParams_a₂,
      baselineNondimParams_β₂, baselineNondimParams_δ₂, baselineNondimParams_θ₁,
      baselineNondimParams_θ₂, baselineNondimParams_κ₂]; norm_num
  have hu_lo : 760 / 10 ^ 8 < X 0 := lt_of_not_ge fun h ↦ (eq_or_lt_of_le h).elim
    (fun heq ↦ by rw [heq] at hcX; linarith [hg_bds.1])
    (fun hlt ↦ by linarith [vsvCubicAux_baseline_strictMonoOn hX.1.le (by norm_num) hlt, hg_bds.1])
  have hu_hi : X 0 < 761 / 10 ^ 8 := lt_of_not_ge fun h ↦ (eq_or_lt_of_le h).elim
    (fun heq ↦ by rw [← heq] at hcX; linarith [hg_bds.2])
    (fun hgt ↦ by linarith [vsvCubicAux_baseline_strictMonoOn (by norm_num) hX.1.le hgt, hg_bds.2])
  obtain ⟨hy2, hx2, _⟩ := (isPosVSVOnlyEquilibrium_iff hp hX.1 hX.2.1).mp hX.2.2.2
  have hua_pos : 0 < X 0 + baselineNondimParams.a₂ := by rw [baselineNondimParams_a₂]; linarith
  have hy_lo : 145 / 10 ^ 6 < X 1 := by
    rw [hy2, lt_div_iff₀ hua_pos, baselineNondimParams_a₂]; nlinarith
  have hy_hi : X 1 < 147 / 10 ^ 6 := by
    rw [hy2, div_lt_iff₀ hua_pos, baselineNondimParams_a₂]; nlinarith
  have hx_eq : X 2 = ((37.5 - 521e-4) * (X 0 * (1 - X 0))) / (13e-4 * (X 0 + 521e-4)) := by
    rw [hx2, hy2, baselineNondimParams_b₂, baselineNondimParams_a₂, baselineNondimParams_δ₂,
      div_mul_div_comm]
  have hx_den : 0 < 13e-4 * (X 0 + 521e-4) := by linarith [hX.1]
  have hx_lo : 420 / 100 < X 2 := by rw [hx_eq, lt_div_iff₀ hx_den]; nlinarith
  have hx_hi : X 2 < 421 / 100 := by rw [hx_eq, div_lt_iff₀ hx_den]; nlinarith
  have hm2_neg : (vsvOnlyJacobianAt baselineNondimParams X).principalMinorSum 2 < 0 := by
    have hD_pos : 0 < baselineNondimParams.κ₂ + X 0 + X 1 := by linarith [hp.κ₂_pos, hX.1, hX.2.1]
    have hF1 := congrFun hX.2.2.2 1; have hF2 := congrFun hX.2.2.2 2
    rw [vsvOnlyVectorField_apply_one, Pi.zero_apply] at hF1
    rw [vsvOnlyVectorField_apply_two, Pi.zero_apply] at hF2
    rw [vsvOnlyJacobianAt_eq_monoJacobianAux]
    exact mono_principalMinorSum_two_neg_aux hX.1 hX.2.1 hp.β₂_pos hp.κ₂_pos
      (div_nonneg hp.θ₁_nonneg hp.θ₂_pos.le) hp.a₂_pos
      ((eq_div_iff hua_pos.ne').mp hy2) (by linear_combination -(hF1 + hF2))
      ((div_eq_iff hD_pos.ne').mp (sub_eq_zero.mp hF1))
      (by rw [baselineNondimParams_κ₂]; linarith [hX.1, hX.2.1, hu_hi, hy_hi])
      (by rw [baselineNondimParams_δ₂]; linarith [hX.1, hX.2.1, hu_hi, hy_hi])
      (by rw [baselineNondimParams_δ₂, baselineNondimParams_a₂, baselineNondimParams_κ₂]
          linarith [hX.1, hX.2.1, hu_hi, hy_hi])
  have hnot3 : ¬ (vsvOnlyJacobianAt baselineNondimParams X).IsHurwitzStable := by
    rw [isHurwitzStable_vsvOnlyJacobianAt_iff]; rintro ⟨_, hm2_pos, _, _⟩; linarith
  exact ⟨⟨hu_lo, hu_hi⟩, ⟨hy_lo, hy_hi⟩, ⟨hx_lo, hx_hi⟩, hm2_neg, hnot3,
    not_isHurwitzStable_of_charpoly_dvd_aux
      (charpoly_qssaJacobianAt_embedVSVOnly_dvd_aux baselineNondimParams X) hnot3⟩

private lemma pos_vvOnly_baseline_unstable_aux {X₁ : Fin 3 → ℝ}
    (hX₁ : IsPosMonoEquilibrium (vvOnlyVectorField baselineNondimParams) X₁) :
    X₁ 0 ∈ Set.Ioo (1457 / 10 ^ 7) (1458 / 10 ^ 7) ∧
    (vvOnlyJacobianAt baselineNondimParams X₁).principalMinorSum 2 < 0 ∧
    ¬ (vvOnlyJacobianAt baselineNondimParams X₁).IsHurwitzStable ∧
    ¬ (qssaJacobianAt baselineNondimParams (embedVVOnly X₁)).IsHurwitzStable := by
  have hp := isPositive_baselineNondimParams
  obtain ⟨hy1, _, hquad⟩ := (isPosVVOnlyEquilibrium_iff hp hX₁.1 hX₁.2.1).mp hX₁.2.2.2
  rw [baselineNondimParams_b₁, baselineNondimParams_a₁, baselineNondimParams_β₁,
    baselineNondimParams_δ₁, baselineNondimParams_κ₁] at hquad
  have hu_lo : 1457 / 10 ^ 7 < X₁ 0 := by by_contra h; nlinarith [hX₁.1]
  have hu_hi : X₁ 0 < 1458 / 10 ^ 7 := by by_contra h; nlinarith [hX₁.1]
  have hua_pos : 0 < X₁ 0 + baselineNondimParams.a₁ := by rw [baselineNondimParams_a₁]; linarith
  have hy_hi : X₁ 1 < 4 / 1000 := by
    rw [hy1, div_lt_iff₀ hua_pos, baselineNondimParams_a₁]; nlinarith [hX₁.1, hu_hi]
  have hm2_neg : (vvOnlyJacobianAt baselineNondimParams X₁).principalMinorSum 2 < 0 := by
    have hD_pos : 0 < baselineNondimParams.κ₁ + X₁ 0 + X₁ 1 := by
      linarith [hp.κ₁_pos, hX₁.1, hX₁.2.1]
    have hF1 := congrFun hX₁.2.2.2 1; have hF2 := congrFun hX₁.2.2.2 2
    rw [vvOnlyVectorField_apply_one, Pi.zero_apply] at hF1
    rw [vvOnlyVectorField_apply_two, Pi.zero_apply] at hF2
    rw [vvOnlyJacobianAt_eq_monoJacobianAux]
    exact mono_principalMinorSum_two_neg_aux hX₁.1 hX₁.2.1 hp.β₁_pos hp.κ₁_pos le_rfl
      hp.a₁_pos ((eq_div_iff hua_pos.ne').mp hy1) (by linear_combination -(hF1 + hF2))
      (by rw [zero_mul, add_zero, div_one]; exact (div_eq_iff hD_pos.ne').mp (sub_eq_zero.mp hF1))
      (by rw [baselineNondimParams_κ₁]; linarith [hX₁.1, hX₁.2.1, hu_hi, hy_hi])
      (by rw [baselineNondimParams_δ₁]; linarith [hX₁.1, hX₁.2.1, hu_hi, hy_hi])
      (by rw [baselineNondimParams_δ₁, baselineNondimParams_a₁, baselineNondimParams_κ₁]
          linarith [hX₁.1, hX₁.2.1, hu_hi, hy_hi])
  have hnot3 : ¬ (vvOnlyJacobianAt baselineNondimParams X₁).IsHurwitzStable := by
    rw [isHurwitzStable_vvOnlyJacobianAt_iff hp hX₁]; rintro ⟨hm2_pos, _⟩; linarith
  exact ⟨⟨hu_lo, hu_hi⟩, hm2_neg, hnot3,
    not_isHurwitzStable_of_charpoly_dvd_aux
      (charpoly_qssaJacobianAt_embedVVOnly_dvd_aux baselineNondimParams X₁) hnot3⟩

/-- Under `baselineNondimParams`, the unique positive VV-only coexistence state $X^1_c$ satisfies
$1.457 \times 10^{-4} < y_u^* < 1.458 \times 10^{-4}$ and $\Sigma_2(J_{\mathrm{VV}}(X^1_c)) < 0$,
and is Hurwitz unstable in both 3D and 5D. -/
theorem pos_vvOnlyEquilibrium_baselineNondimParams_unstable :
    let X₁ := vvCoexistenceState baselineNondimParams
    IsPosMonoEquilibrium (vvOnlyVectorField baselineNondimParams) X₁ ∧
    X₁ 0 ∈ Set.Ioo (1457 / 10 ^ 7) (1458 / 10 ^ 7) ∧
    (vvOnlyJacobianAt baselineNondimParams X₁).principalMinorSum 2 < 0 ∧
    ¬ (vvOnlyJacobianAt baselineNondimParams X₁).IsHurwitzStable ∧
    ¬ (qssaJacobianAt baselineNondimParams (embedVVOnly X₁)).IsHurwitzStable := by
  have hp := isPositive_baselineNondimParams
  have hX₁ := (isPosMonoEquilibrium_vvCoexistenceState hp
    ((one_lt_vvR0_iff hp).mp isStrongSynergyRegime_baselineNondimParams.1)).1
  exact ⟨hX₁, pos_vvOnly_baseline_unstable_aux hX₁⟩

/-- Complete equilibrium and stability synthesis for `baselineNondimParams`: Strong Synergy holds,
unique positive VV-only and VSV-only boundary coexistences exist and are Hurwitz unstable in 3D/5D,
and no strictly positive 5D interior coexistence equilibrium exists. -/
theorem baseline_equilibrium_stability_summary :
    IsStrongSynergyRegime baselineNondimParams ∧
    ((∃! X₁ : Fin 3 → ℝ, IsPosMonoEquilibrium (vvOnlyVectorField baselineNondimParams) X₁) ∧
      ∀ X₁ : Fin 3 → ℝ, IsPosMonoEquilibrium (vvOnlyVectorField baselineNondimParams) X₁ →
        ¬ (vvOnlyJacobianAt baselineNondimParams X₁).IsHurwitzStable ∧
        ¬ (qssaJacobianAt baselineNondimParams (embedVVOnly X₁)).IsHurwitzStable) ∧
    ((∃! X₂ : Fin 3 → ℝ, IsPosMonoEquilibrium (vsvOnlyVectorField baselineNondimParams) X₂) ∧
      ∀ X₂ : Fin 3 → ℝ, IsPosMonoEquilibrium (vsvOnlyVectorField baselineNondimParams) X₂ →
        ¬ (vsvOnlyJacobianAt baselineNondimParams X₂).IsHurwitzStable ∧
        ¬ (qssaJacobianAt baselineNondimParams (embedVSVOnly X₂)).IsHurwitzStable) ∧
    ¬ ∃ Y : Fin 5 → ℝ, IsPosCombinedEquilibrium baselineNondimParams Y := by
  have hp := isPositive_baselineNondimParams
  have hsyn := isStrongSynergyRegime_baselineNondimParams
  have hvsv := existsUnique_pos_vsvOnlyEquilibrium_baselineNondimParams_unstable
  exact ⟨hsyn, ⟨(existsUnique_pos_vvOnlyEquilibrium_iff hp).mpr ((one_lt_vvR0_iff hp).mp hsyn.1),
    fun X₁ hX₁ ↦ ⟨(pos_vvOnly_baseline_unstable_aux hX₁).2.2.1,
      (pos_vvOnly_baseline_unstable_aux hX₁).2.2.2⟩⟩,
    ⟨hvsv.1, fun X₂ hX₂ ↦ ⟨(hvsv.2 X₂ hX₂).2.2.2.2.1, (hvsv.2 X₂ hX₂).2.2.2.2.2⟩⟩,
    not_exists_isPosCombinedEquilibrium_baselineNondimParams⟩

/-- Universal disproof of Theorem 4(5) (`Main_file.tex:500`) and
Appendix D.4 (`Main_file.tex:1313`): even under strictly positive
parameters in the Strong Synergy regime where both unique positive monotherapy boundary equilibria
$X^1_c$ and $X^2_c$ exist and are Hurwitz unstable in both 3D and 5D, a strictly positive 5D
interior coexistence equilibrium $X^3_c$ need not exist (refuted by `baselineNondimParams`). -/
theorem not_forall_unstableBoundary_exists_posCombinedEquilibrium :
    ¬ ∀ p : NondimParams,
      p.IsStrictlyPositive → IsStrongSynergyRegime p →
      (∃! X₁ : Fin 3 → ℝ, IsPosMonoEquilibrium (vvOnlyVectorField p) X₁) →
      (∀ X₁ : Fin 3 → ℝ, IsPosMonoEquilibrium (vvOnlyVectorField p) X₁ →
        ¬ (vvOnlyJacobianAt p X₁).IsHurwitzStable ∧
        ¬ (qssaJacobianAt p (embedVVOnly X₁)).IsHurwitzStable) →
      (∃! X₂ : Fin 3 → ℝ, IsPosMonoEquilibrium (vsvOnlyVectorField p) X₂) →
      (∀ X₂ : Fin 3 → ℝ, IsPosMonoEquilibrium (vsvOnlyVectorField p) X₂ →
        ¬ (vsvOnlyJacobianAt p X₂).IsHurwitzStable ∧
        ¬ (qssaJacobianAt p (embedVSVOnly X₂)).IsHurwitzStable) →
      ∃ Y : Fin 5 → ℝ, IsPosCombinedEquilibrium p Y := by
  intro h
  have hsum := baseline_equilibrium_stability_summary
  exact hsum.2.2.2 (h baselineNondimParams isStrictlyPositive_baselineNondimParams
    hsum.1 hsum.2.1.1 hsum.2.1.2 hsum.2.2.1.1 hsum.2.2.1.2)

end Papers.arxiv_2601_10405

end
