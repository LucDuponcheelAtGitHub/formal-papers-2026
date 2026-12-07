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

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2601_10405.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Viral Basic Reproduction Numbers, Next-Generation Matrices, Elasticities, and Therapeutic Regimes

This module formalizes the viral basic reproduction number analysis, next-generation matrix
derivation, critical burst size bifurcation thresholds, parameter elasticity coefficients, and the
four-regime therapeutic landscape for combined Vaccinia Virus (VV) and Vesicular Stomatitis Virus
(VSV) oncolytic virotherapy under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_10405.viralR0`, `Papers.arxiv_2601_10405.vvR0`,
  `Papers.arxiv_2601_10405.vsvR0`, and `Papers.arxiv_2601_10405.synergyRatio`:
  The basic reproduction number formula
  $\mathcal{R}_0 = \frac{b \beta}{a(\delta + \beta + \delta \kappa)}$,
  the dimensionless VV and VSV basic reproduction numbers $\mathcal{R}_0^1$ and $\mathcal{R}_0^2$,
  their threshold equivalences against unity, and the replication synergy ratio
  $\mathcal{R}_0^2 / \mathcal{R}_0^1$.
* `Papers.arxiv_2601_10405.nextGenF`, `Papers.arxiv_2601_10405.nextGenV`,
  `Papers.arxiv_2601_10405.nextGenVInv`, and `Papers.arxiv_2601_10405.nextGenMatrix`:
  The $2 \times 2$ next-generation matrices $\mathbf{F}_i$, $\mathbf{V}_i$, $\mathbf{V}_i^{-1}$,
  and $\mathbf{F}_i \mathbf{V}_i^{-1}$ at the tumor carrying-capacity equilibrium $T_u = K$, with
  inversion proofs (`nextGenV_mul_nextGenVInv`, `nextGenVInv_mul_nextGenV`), explicit matrix
  entries (`nextGenMatrix_eq`), trace, determinant, characteristic polynomial
  (`charpoly_nextGenMatrix`), and the dimensional-to-dimensionless equivalence theorems
  (`vvR0_toNondimParams_eq_nextGenMatrix`, `vsvR0_toNondimParams_eq_nextGenMatrix`).
* `Papers.arxiv_2601_10405.directPlugVVR0` and `Papers.arxiv_2601_10405.directPlugVSVR0`:
  Direct substitution of calibrated dimensional rate constants into the reproduction number ratio
  and quantitative verification of the supercritical regime ($\mathcal{R}_0^1 > 1$,
  $\mathcal{R}_0^2 > 1$, and $0 < \mathcal{R}_0^2 / \mathcal{R}_0^1 < 1$) for both the HT29 and
  4T1 tumor models.
* `Papers.arxiv_2601_10405.criticalBurstSize`, `Papers.arxiv_2601_10405.vvCriticalBurstSize`,
  `Papers.arxiv_2601_10405.vsvCriticalBurstSize`,
  `Papers.arxiv_2601_10405.dimCriticalBurstSize1`, and
  `Papers.arxiv_2601_10405.dimCriticalBurstSize2`:
  The critical burst size threshold
  $b^{\mathrm{critical}} = \frac{a(\delta + \beta + \delta \kappa)}{\beta}$
  characterizing the transcritical bifurcation at $\mathcal{R}_0^i = 1$, together with exact
  evaluations and ordering ($0 < b_1^{\mathrm{critical}} < b_2^{\mathrm{critical}}$) on the
  calibrated tumor models.
* `Papers.arxiv_2601_10405.elasticity`, `Papers.arxiv_2601_10405.hasDerivAt_viralR0_beta`,
  `Papers.arxiv_2601_10405.hasDerivAt_viralR0_b`,
  `Papers.arxiv_2601_10405.hasDerivAt_viralR0_delta`,
  `Papers.arxiv_2601_10405.elasticity_viralR0_beta`,
  `Papers.arxiv_2601_10405.elasticity_viralR0_b`, and
  `Papers.arxiv_2601_10405.elasticity_viralR0_delta`:
  Exact partial derivatives and normalized elasticity coefficients
  $S_p = \frac{\partial \mathcal{R}_0^i}{\partial p} \cdot \frac{p}{\mathcal{R}_0^i}$ of the basic
  reproduction number with respect to all five viral parameters, sign and range inequalities, and
  elasticity conservation laws.
* `Papers.arxiv_2601_10405.IsTreatmentFailureRegime`,
  `Papers.arxiv_2601_10405.IsPartialResponseRegime`,
  `Papers.arxiv_2601_10405.IsVSVDominantRegime`, and
  `Papers.arxiv_2601_10405.IsStrongSynergyRegime`:
  The four therapeutic regimes of the $(\mathcal{R}_0^1, \mathcal{R}_0^2)$ phase diagram, their
  pairwise mutual exclusivity, critical burst size characterizations, and proofs that the
  calibrated baseline, HT29, and 4T1 parameter sets reside in the Strong Synergy regime.

## Source correspondence

* Section 6.1, Equation (13), Table 4, and Figure 9:
  `viralR0`, `vvR0`, `vsvR0`, `synergyRatio`, `viralR0_lt_one_iff`, `one_lt_viralR0_iff`,
  `viralR0_eq_one_iff`.
* Section 6.2, Appendix B.2, Table 9, and Appendix E.3 (Table 11):
  `elasticity`, `hasDerivAt_viralR0_beta`, `hasDerivAt_viralR0_b`, `hasDerivAt_viralR0_delta`,
  `hasDerivAt_viralR0_a`, `hasDerivAt_viralR0_kappa`, `elasticity_viralR0_beta`,
  `elasticity_viralR0_b`, `elasticity_viralR0_delta`, `elasticity_viralR0_a`,
  `elasticity_viralR0_kappa`.
* Section 6.3, Equations (14) and (15), and Figure 10:
  `criticalBurstSize`, `vvCriticalBurstSize`, `vsvCriticalBurstSize`, `dimCriticalBurstSize1`,
  `dimCriticalBurstSize2`, `viralR0_eq_div_criticalBurstSize`,
  `dimCriticalBurstSize1_ht29FullParams`, `dimCriticalBurstSize2_ht29FullParams`,
  `ht29_vv_burstSize_margin`, `ht29_vsv_burstSize_margin`,
  `dimCriticalBurstSize1_lt_dimCriticalBurstSize2_ht29`.
* Section 6.4 and Figure 12:
  `IsTreatmentFailureRegime`, `IsPartialResponseRegime`, `IsVSVDominantRegime`,
  `IsStrongSynergyRegime`, `isStrongSynergyRegime_baselineNondimParams`.
* Appendix E.1–E.2 of `arXiv:2601.10405v1`:
  `nextGenF`, `nextGenV`, `nextGenVInv`, `nextGenMatrix`, `nextGenV_mul_nextGenVInv`,
  `nextGenVInv_mul_nextGenV`, `nextGenMatrix_eq`, `trace_nextGenMatrix`, `det_nextGenMatrix`,
  `charpoly_nextGenMatrix`, `vvR0_toNondimParams_eq_nextGenMatrix`,
  `vsvR0_toNondimParams_eq_nextGenMatrix`, `directPlugVVR0`, `directPlugVSVR0`,
  `directPlug_synergyRatio_ht29FullParams`, `directPlug_synergyRatio_fourT1FullParams`.

## Formalization Notes

* In Section 6.2 (`Main_file.tex:765`), Table 9 (Appendix B.2, `Main_file.tex:1071-1097`), and
  Table 11 (Appendix E.3, `Main_file.tex:1402-1422`) of `arXiv:2601.10405v1`, the normalized
  elasticities
  $S_p = \frac{\partial \mathcal{R}_0^i}{\partial p} \cdot \frac{p}{\mathcal{R}_0^i}$ are tabulated
  as $S_{\beta_i} = 0.45$, $S_{b_i} = 0.40$, and $S_{\delta_i} = -0.35$. Because $\mathcal{R}_0^i$
  is strictly linear in $b_i$ and homogeneous of degree $0$ in $(\beta_i, \delta_i)$, the exact
  algebraic identities $S_{b_i} = 1$ (`elasticity_viralR0_b`) and
  $S_{\beta_i} + S_{\delta_i} = 0$ (`elasticity_viralR0_beta_add_delta`) hold for all non-zero
  parameters, while all qualitative sign and range bounds ($0 < S_{\beta_i} < 1$, $0 < S_{b_i}$,
  $-1 < S_{\delta_i} < 0$) remain valid (`elasticity_viralR0_beta_bounds`,
  `elasticity_viralR0_b_pos`, `elasticity_viralR0_delta_bounds`).
* In Section 6.1, Table 4 (`Main_file.tex:725, 736-737`), Section 6.3
  (`Main_file.tex:779-795, 820`), and Appendix E.2 (`Main_file.tex:1392-1396`), the displayed
  arithmetic evaluations on the HT29 and 4T1 parameters (`ht29FullParams`, `fourT1FullParams`)
  differ numerically from the exact rational values: HT29 gives `800000 / 141 ≈ 5673.76`,
  `25000 / 17 ≈ 1470.59`, and synergy ratio `141 / 544 ≈ 0.2592` (vs printed `1855.07`,
  `363.64`, `0.196`), 4T1 gives `800000 / 131 ≈ 6106.87`, `500000 / 287 ≈ 1742.16`, and
  synergy ratio `655 / 2296 ≈ 0.2853` (vs printed `347.83`, `51.02`, `0.147`), and the HT29
  critical burst sizes `141 / 4000 = 0.03525` and `17 / 250 = 0.068` give exact burst-size fold
  margins `800000 / 141` and `25000 / 17` (`ht29_vv_burstSize_margin`,
  `ht29_vsv_burstSize_margin`) vs printed `0.034`, `0.052`, `5,882`-fold, and `1,923`-fold. All
  qualitative threshold and ordering conclusions ($1 < \mathcal{R}_0^2 < \mathcal{R}_0^1$ and
  $0 < b_1^{\mathrm{critical}} < b_2^{\mathrm{critical}} \ll b_i$) hold as stated
  (`directPlug_supercritical_and_vv_dominates_ht29`,
  `directPlug_supercritical_and_vv_dominates_fourT1`,
  `dimCriticalBurstSize1_lt_dimCriticalBurstSize2_ht29`).
* In Section 6.4 (`Main_file.tex:830`) and Figure 12 (`PhasePlotForR.png`,
  `Main_file.tex:837`), the prose assigns the optimal point to the Partial Response regime
  ($\mathcal{R}_0^1 > 1, \mathcal{R}_0^2 < 1$), whereas the plotted star `(5.1, 1.0)` lies on
  the $\mathcal{R}_0^2 = 1$ boundary line. In Appendix A, Table 5
  (`Main_file.tex:915`) lists VSV tumor lysis rate $l_2 = 1/24 \approx 0.0417$, while Table 8
  (`Main_file.tex:995`) lists rounded fitted values $l_2 = 0.04$ (HT29) and $l_2 = 0.042$ (4T1).
-/

public section

namespace Papers.arxiv_2601_10405

/-! ### Section 1: Viral Basic Reproduction Numbers $\mathcal{R}_0^1$ and $\mathcal{R}_0^2$ -/

/-- General single-virus basic reproduction number formula
$\mathcal{R}_0 = \frac{b \beta}{a(\delta + \beta + \delta \kappa)}$, expressing the ratio of viral
replication potential $b \beta$ to the combined loss rate $a(\delta + \beta + \delta \kappa)$ from
infected cell lysis $a$, viral clearance $\delta$, infection-mediated loss $\beta$, and
Michaelis-Menten saturation $\delta \kappa$. -/
@[expose]
noncomputable def viralR0 (b β a δ κ : ℝ) : ℝ :=
  (b * β) / (a * (δ + β + δ * κ))

/-- Definitional unfolding of `viralR0`. -/
theorem viralR0_def (b β a δ κ : ℝ) :
    viralR0 b β a δ κ = (b * β) / (a * (δ + β + δ * κ)) := rfl

/-- When burst size $b = 0$, the basic reproduction number vanishes. -/
@[simp, grind =]
theorem viralR0_zero_left (β a δ κ : ℝ) :
    viralR0 0 β a δ κ = 0 := by
  simp [viralR0]

/-- When infection rate $\beta = 0$, the basic reproduction number vanishes. -/
@[simp, grind =]
theorem viralR0_zero_beta (b a δ κ : ℝ) :
    viralR0 b 0 a δ κ = 0 := by
  simp [viralR0]

/-- For strictly positive viral and cellular parameters $b, \beta, a, \delta, \kappa > 0$, the
basic reproduction number `viralR0 b β a δ κ` is strictly positive. -/
theorem viralR0_pos {b β a δ κ : ℝ} (hb : 0 < b) (hβ : 0 < β) (ha : 0 < a) (hδ : 0 < δ)
    (hκ : 0 < κ) : 0 < viralR0 b β a δ κ := by
  unfold viralR0
  positivity

/-- For non-negative $b, \beta \ge 0$ and strictly positive $a, \delta, \kappa > 0$, the basic
reproduction number `viralR0 b β a δ κ` is non-negative. -/
theorem viralR0_nonneg {b β a δ κ : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) (ha : 0 < a) (hδ : 0 < δ)
    (hκ : 0 < κ) : 0 ≤ viralR0 b β a δ κ := by
  unfold viralR0
  positivity

/-- Subthreshold criterion: for positive parameters $\beta, a, \delta, \kappa > 0$, the basic
reproduction number is strictly less than $1$ if and only if
$b \beta < a(\delta + \beta + \delta \kappa)$. -/
theorem viralR0_lt_one_iff {b β a δ κ : ℝ} (hβ : 0 < β) (ha : 0 < a) (hδ : 0 < δ)
    (hκ : 0 < κ) :
    viralR0 b β a δ κ < 1 ↔ b * β < a * (δ + β + δ * κ) := by
  unfold viralR0
  have hden : 0 < a * (δ + β + δ * κ) := by positivity
  exact div_lt_one hden

/-- Supercritical threshold criterion: for positive parameters $\beta, a, \delta, \kappa > 0$, the
basic reproduction number exceeds $1$ if and only if
$a(\delta + \beta + \delta \kappa) < b \beta$. -/
theorem one_lt_viralR0_iff {b β a δ κ : ℝ} (hβ : 0 < β) (ha : 0 < a) (hδ : 0 < δ)
    (hκ : 0 < κ) :
    1 < viralR0 b β a δ κ ↔ a * (δ + β + δ * κ) < b * β := by
  unfold viralR0
  have hden : 0 < a * (δ + β + δ * κ) := by positivity
  exact one_lt_div hden

/-- Critical bifurcation criterion: for positive parameters $\beta, a, \delta, \kappa > 0$, the
basic reproduction number equals $1$ if and only if
$b \beta = a(\delta + \beta + \delta \kappa)$. -/
theorem viralR0_eq_one_iff {b β a δ κ : ℝ} (hβ : 0 < β) (ha : 0 < a) (hδ : 0 < δ)
    (hκ : 0 < κ) :
    viralR0 b β a δ κ = 1 ↔ b * β = a * (δ + β + δ * κ) := by
  unfold viralR0
  have hden : a * (δ + β + δ * κ) ≠ 0 := by positivity
  exact div_eq_one_iff_eq hden

/-- Vaccinia Virus (VV) basic reproduction number
$\mathcal{R}_0^1 = \frac{b_1 \beta_1}{a_1(\delta_1 + \beta_1 + \delta_1 \kappa_1)}$ expressed in
terms of the dimensionless QSSA parameter set `p : NondimParams`. -/
@[expose]
noncomputable def vvR0 (p : NondimParams) : ℝ :=
  viralR0 p.b₁ p.β₁ p.a₁ p.δ₁ p.κ₁

/-- Definitional unfolding of `vvR0`. -/
theorem vvR0_def (p : NondimParams) :
    vvR0 p = (p.b₁ * p.β₁) / (p.a₁ * (p.δ₁ + p.β₁ + p.δ₁ * p.κ₁)) := rfl

/-- For any positive dimensionless parameter set `p.IsPositive`, the VV basic reproduction number
$\mathcal{R}_0^1$ is strictly positive. -/
theorem vvR0_pos {p : NondimParams} (hp : p.IsPositive) : 0 < vvR0 p :=
  viralR0_pos hp.b₁_pos hp.β₁_pos hp.a₁_pos hp.δ₁_pos hp.κ₁_pos

/-- Subthreshold equivalence for the VV basic reproduction number $\mathcal{R}_0^1 < 1$. -/
theorem vvR0_lt_one_iff {p : NondimParams} (hp : p.IsPositive) :
    vvR0 p < 1 ↔ p.b₁ * p.β₁ < p.a₁ * (p.δ₁ + p.β₁ + p.δ₁ * p.κ₁) :=
  viralR0_lt_one_iff hp.β₁_pos hp.a₁_pos hp.δ₁_pos hp.κ₁_pos

/-- Supercritical equivalence for the VV basic reproduction number $1 < \mathcal{R}_0^1$. -/
theorem one_lt_vvR0_iff {p : NondimParams} (hp : p.IsPositive) :
    1 < vvR0 p ↔ p.a₁ * (p.δ₁ + p.β₁ + p.δ₁ * p.κ₁) < p.b₁ * p.β₁ :=
  one_lt_viralR0_iff hp.β₁_pos hp.a₁_pos hp.δ₁_pos hp.κ₁_pos

/-- Critical threshold equivalence for the VV basic reproduction number $\mathcal{R}_0^1 = 1$. -/
theorem vvR0_eq_one_iff {p : NondimParams} (hp : p.IsPositive) :
    vvR0 p = 1 ↔ p.b₁ * p.β₁ = p.a₁ * (p.δ₁ + p.β₁ + p.δ₁ * p.κ₁) :=
  viralR0_eq_one_iff hp.β₁_pos hp.a₁_pos hp.δ₁_pos hp.κ₁_pos

/-- Vesicular Stomatitis Virus (VSV) basic reproduction number
$\mathcal{R}_0^2 = \frac{b_2 \beta_2}{a_2(\delta_2 + \beta_2 + \delta_2 \kappa_2)}$ expressed in
terms of the dimensionless QSSA parameter set `p : NondimParams`. -/
@[expose]
noncomputable def vsvR0 (p : NondimParams) : ℝ :=
  viralR0 p.b₂ p.β₂ p.a₂ p.δ₂ p.κ₂

/-- Definitional unfolding of `vsvR0`. -/
theorem vsvR0_def (p : NondimParams) :
    vsvR0 p = (p.b₂ * p.β₂) / (p.a₂ * (p.δ₂ + p.β₂ + p.δ₂ * p.κ₂)) := rfl

/-- For any positive dimensionless parameter set `p.IsPositive`, the VSV basic reproduction number
$\mathcal{R}_0^2$ is strictly positive. -/
theorem vsvR0_pos {p : NondimParams} (hp : p.IsPositive) : 0 < vsvR0 p :=
  viralR0_pos hp.b₂_pos hp.β₂_pos hp.a₂_pos hp.δ₂_pos hp.κ₂_pos

/-- Subthreshold equivalence for the VSV basic reproduction number $\mathcal{R}_0^2 < 1$. -/
theorem vsvR0_lt_one_iff {p : NondimParams} (hp : p.IsPositive) :
    vsvR0 p < 1 ↔ p.b₂ * p.β₂ < p.a₂ * (p.δ₂ + p.β₂ + p.δ₂ * p.κ₂) :=
  viralR0_lt_one_iff hp.β₂_pos hp.a₂_pos hp.δ₂_pos hp.κ₂_pos

/-- Supercritical equivalence for the VSV basic reproduction number $1 < \mathcal{R}_0^2$. -/
theorem one_lt_vsvR0_iff {p : NondimParams} (hp : p.IsPositive) :
    1 < vsvR0 p ↔ p.a₂ * (p.δ₂ + p.β₂ + p.δ₂ * p.κ₂) < p.b₂ * p.β₂ :=
  one_lt_viralR0_iff hp.β₂_pos hp.a₂_pos hp.δ₂_pos hp.κ₂_pos

/-- Critical threshold equivalence for the VSV basic reproduction number $\mathcal{R}_0^2 = 1$. -/
theorem vsvR0_eq_one_iff {p : NondimParams} (hp : p.IsPositive) :
    vsvR0 p = 1 ↔ p.b₂ * p.β₂ = p.a₂ * (p.δ₂ + p.β₂ + p.δ₂ * p.κ₂) :=
  viralR0_eq_one_iff hp.β₂_pos hp.a₂_pos hp.δ₂_pos hp.κ₂_pos

/-- Replication synergy ratio $\mathcal{R}_0^2 / \mathcal{R}_0^1$ comparing the intrinsic basic
reproduction number of VSV to that of VV. -/
@[expose]
noncomputable def synergyRatio (p : NondimParams) : ℝ :=
  vsvR0 p / vvR0 p

/-- Definitional unfolding of `synergyRatio`. -/
theorem synergyRatio_def (p : NondimParams) :
    synergyRatio p = vsvR0 p / vvR0 p := rfl

/-- For any positive dimensionless parameter set `p.IsPositive`, the replication synergy ratio
$\mathcal{R}_0^2 / \mathcal{R}_0^1$ is strictly positive. -/
theorem synergyRatio_pos {p : NondimParams} (hp : p.IsPositive) :
    0 < synergyRatio p :=
  div_pos (vsvR0_pos hp) (vvR0_pos hp)

/-- For any positive dimensionless parameter set `p.IsPositive`, the synergy ratio is strictly less
than $1$ if and only if VV has a strictly larger intrinsic basic reproduction number than VSV
($\mathcal{R}_0^2 < \mathcal{R}_0^1$). -/
theorem synergyRatio_lt_one_iff {p : NondimParams} (hp : p.IsPositive) :
    synergyRatio p < 1 ↔ vsvR0 p < vvR0 p :=
  div_lt_one (vvR0_pos hp)

/-! ### Section 2: Next-Generation Matrix Derivation of $\mathcal{R}_0^1$ and $\mathcal{R}_0^2$ -/

/-- The $2 \times 2$ new-infection matrix
$\mathbf{F}_i = \begin{bmatrix} 0 & \beta_i \frac{K}{K_i + K} \\ 0 & 0 \end{bmatrix}$
obtained by linearizing the infected cell and free virus compartments $(T_i, V_i)$ about the
disease-free carrying-capacity equilibrium $T_u = K$. -/
@[expose]
noncomputable def nextGenF (β K K_i : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, β * (K / (K_i + K))], ![0, 0]]

/-- Definitional unfolding of `nextGenF`. -/
theorem nextGenF_def (β K K_i : ℝ) :
    nextGenF β K K_i = Matrix.of ![![0, β * (K / (K_i + K))], ![0, 0]] := rfl

/-- The $2 \times 2$ transition matrix
$\mathbf{V}_i =
\begin{bmatrix} l_i & 0 \\ -b_i l_i & \gamma_i + \beta_i \frac{K}{K_i + K} \end{bmatrix}$
governing infected cell lysis, viral burst release, viral clearance, and infection-mediated free
virus removal at the carrying-capacity equilibrium $T_u = K$. -/
@[expose]
noncomputable def nextGenV (l b γ β K K_i : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![l, 0], ![-b * l, γ + β * (K / (K_i + K))]]

/-- Definitional unfolding of `nextGenV`. -/
theorem nextGenV_def (l b γ β K K_i : ℝ) :
    nextGenV l b γ β K K_i =
      Matrix.of ![![l, 0], ![-b * l, γ + β * (K / (K_i + K))]] := rfl

/-- Determinant of the transition matrix $\mathbf{V}_i$:
$\det(\mathbf{V}_i) = l_i \left(\gamma_i + \beta_i \frac{K}{K_i + K}\right)$. -/
theorem det_nextGenV (l b γ β K K_i : ℝ) :
    (nextGenV l b γ β K K_i).det = l * (γ + β * (K / (K_i + K))) := by
  simp [nextGenV, Matrix.det_fin_two]

/-- The explicit inverse transition matrix
$\mathbf{V}_i^{-1} = \begin{bmatrix} 1 / l_i & 0 \\ b_i / d_i & 1 / d_i \end{bmatrix}$,
where $d_i = \gamma_i + \beta_i \frac{K}{K_i + K}$. -/
@[expose]
noncomputable def nextGenVInv (l b γ β K K_i : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let d := γ + β * (K / (K_i + K))
  Matrix.of ![![1 / l, 0], ![b / d, 1 / d]]

/-- Definitional unfolding of `nextGenVInv`. -/
theorem nextGenVInv_def (l b γ β K K_i : ℝ) :
    nextGenVInv l b γ β K K_i =
      let d := γ + β * (K / (K_i + K))
      Matrix.of ![![1 / l, 0], ![b / d, 1 / d]] := rfl

/-- Right-inverse verification: $\mathbf{V}_i \mathbf{V}_i^{-1} = \mathbf{I}_2$ whenever
$l_i \neq 0$ and $d_i = \gamma_i + \beta_i \frac{K}{K_i + K} \neq 0$. -/
theorem nextGenV_mul_nextGenVInv {l : ℝ} (b : ℝ) {γ β K K_i : ℝ}
    (hl : l ≠ 0) (hd : γ + β * (K / (K_i + K)) ≠ 0) :
    nextGenV l b γ β K K_i * nextGenVInv l b γ β K K_i = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nextGenV, nextGenVInv, Matrix.mul_apply, Fin.sum_univ_two, -one_div,
      mul_assoc b, mul_one_div_cancel hl, mul_one_div_cancel hd, mul_div_cancel₀ _ hd]

/-- Left-inverse verification: $\mathbf{V}_i^{-1} \mathbf{V}_i = \mathbf{I}_2$ whenever
$l_i \neq 0$ and $d_i = \gamma_i + \beta_i \frac{K}{K_i + K} \neq 0$. -/
theorem nextGenVInv_mul_nextGenV {l : ℝ} (b : ℝ) {γ β K K_i : ℝ}
    (hl : l ≠ 0) (hd : γ + β * (K / (K_i + K)) ≠ 0) :
    nextGenVInv l b γ β K K_i * nextGenV l b γ β K K_i = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nextGenV, nextGenVInv, Matrix.mul_apply, Fin.sum_univ_two, -one_div,
      one_div_mul_cancel hl, one_div_mul_cancel hd]
  ring

/-- The $2 \times 2$ next-generation matrix $\mathbf{F}_i \mathbf{V}_i^{-1}$ governing secondary
viral infections per generation at the tumor carrying-capacity equilibrium $T_u = K$. -/
@[expose]
noncomputable def nextGenMatrix (l b γ β K K_i : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  nextGenF β K K_i * nextGenVInv l b γ β K K_i

/-- Definitional unfolding of `nextGenMatrix`. -/
theorem nextGenMatrix_def (l b γ β K K_i : ℝ) :
    nextGenMatrix l b γ β K K_i = nextGenF β K K_i * nextGenVInv l b γ β K K_i := rfl

/-- Explicit $2 \times 2$ matrix representation of the next-generation matrix:
$\mathbf{F}_i \mathbf{V}_i^{-1} =
\begin{bmatrix}
\frac{\beta_i K b_i}{(K_i + K) d_i} & \frac{\beta_i K}{(K_i + K) d_i} \\ 0 & 0
\end{bmatrix}$
where $d_i = \gamma_i + \beta_i \frac{K}{K_i + K}$. -/
theorem nextGenMatrix_eq (l b γ β K K_i : ℝ) :
    nextGenMatrix l b γ β K K_i =
      let d := γ + β * (K / (K_i + K))
      Matrix.of ![![(β * K * b) / ((K_i + K) * d), (β * K) / ((K_i + K) * d)], ![0, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [nextGenMatrix, nextGenF, nextGenVInv, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add]
  · rw [mul_assoc, div_mul_div_comm, ← mul_div_assoc]
    ring
  · rw [mul_assoc, div_mul_div_comm, ← mul_div_assoc]
    ring

/-- Top-left $(0, 0)$ entry of the next-generation matrix $\mathbf{F}_i \mathbf{V}_i^{-1}$. -/
@[simp, grind =]
theorem nextGenMatrix_zero_zero (l b γ β K K_i : ℝ) :
    nextGenMatrix l b γ β K K_i 0 0 =
      (b * β * K) / ((K_i + K) * (γ + β * (K / (K_i + K)))) := by
  rw [nextGenMatrix_eq]
  simp only [Matrix.of_apply, Matrix.cons_val_zero]
  ring

/-- Top-right $(0, 1)$ entry of the next-generation matrix $\mathbf{F}_i \mathbf{V}_i^{-1}$. -/
@[simp, grind =]
theorem nextGenMatrix_zero_one (l b γ β K K_i : ℝ) :
    nextGenMatrix l b γ β K K_i 0 1 =
      (β * K) / ((K_i + K) * (γ + β * (K / (K_i + K)))) := by
  rw [nextGenMatrix_eq]
  rfl

/-- Bottom-left $(1, 0)$ entry of the next-generation matrix $\mathbf{F}_i \mathbf{V}_i^{-1}$. -/
@[simp, grind =]
theorem nextGenMatrix_one_zero (l b γ β K K_i : ℝ) :
    nextGenMatrix l b γ β K K_i 1 0 = 0 := by
  rw [nextGenMatrix_eq]
  rfl

/-- Bottom-right $(1, 1)$ entry of the next-generation matrix $\mathbf{F}_i \mathbf{V}_i^{-1}$. -/
@[simp, grind =]
theorem nextGenMatrix_one_one (l b γ β K K_i : ℝ) :
    nextGenMatrix l b γ β K K_i 1 1 = 0 := by
  rw [nextGenMatrix_eq]
  rfl

/-- Trace of the next-generation matrix $\mathbf{F}_i \mathbf{V}_i^{-1}$:
$\mathrm{tr}(\mathbf{F}_i \mathbf{V}_i^{-1}) =
\frac{b_i \beta_i K}{(K_i + K)\left(\gamma_i + \beta_i \frac{K}{K_i + K}\right)}$. -/
theorem trace_nextGenMatrix (l b γ β K K_i : ℝ) :
    (nextGenMatrix l b γ β K K_i).trace =
      (b * β * K) / ((K_i + K) * (γ + β * (K / (K_i + K)))) := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Determinant of the rank-one next-generation matrix $\mathbf{F}_i \mathbf{V}_i^{-1}$ is zero. -/
theorem det_nextGenMatrix (l b γ β K K_i : ℝ) :
    (nextGenMatrix l b γ β K K_i).det = 0 := by
  simp [Matrix.det_fin_two]

/-- Characteristic polynomial of the $2 \times 2$ next-generation matrix
$\mathbf{F}_i \mathbf{V}_i^{-1}$:
$\det(\lambda \mathbf{I}_2 - \mathbf{F}_i \mathbf{V}_i^{-1}) =
\lambda \left(\lambda - (\mathbf{F}_i \mathbf{V}_i^{-1})_{0, 0}\right)$, proving that the two
eigenvalues are $0$ and $(\mathbf{F}_i \mathbf{V}_i^{-1})_{0, 0} =
\frac{b_i \beta_i K}{(K_i + K)\left(\gamma_i + \beta_i \frac{K}{K_i + K}\right)}$. -/
theorem charpoly_nextGenMatrix (l b γ β K K_i : ℝ) :
    (nextGenMatrix l b γ β K K_i).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (nextGenMatrix l b γ β K K_i 0 0)) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp [Matrix.charmatrix, Matrix.diagonal]
  ring

/-- The top-left entry $(\mathbf{F}_i \mathbf{V}_i^{-1})_{0, 0}$ is a root of the characteristic
polynomial of the next-generation matrix. -/
theorem isRoot_charpoly_nextGenMatrix_zero_zero (l b γ β K K_i : ℝ) :
    ((nextGenMatrix l b γ β K K_i).charpoly).IsRoot (nextGenMatrix l b γ β K K_i 0 0) := by
  rw [charpoly_nextGenMatrix]
  simp [Polynomial.IsRoot]

/-- Zero is a root of the characteristic polynomial of the rank-one next-generation matrix. -/
theorem isRoot_charpoly_nextGenMatrix_zero (l b γ β K K_i : ℝ) :
    ((nextGenMatrix l b γ β K K_i).charpoly).IsRoot 0 := by
  rw [charpoly_nextGenMatrix]
  simp [Polynomial.IsRoot]

/-- Complete characterization of the roots of the characteristic polynomial of
$\mathbf{F}_i \mathbf{V}_i^{-1}$: $\mu$ is an eigenvalue if and only if $\mu = 0$ or
$\mu = (\mathbf{F}_i \mathbf{V}_i^{-1})_{0, 0}$. -/
theorem isRoot_charpoly_nextGenMatrix_iff (l b γ β K K_i μ : ℝ) :
    ((nextGenMatrix l b γ β K K_i).charpoly).IsRoot μ ↔
      μ = 0 ∨ μ = nextGenMatrix l b γ β K K_i 0 0 := by
  rw [charpoly_nextGenMatrix]
  simp [Polynomial.IsRoot, sub_eq_zero]

private theorem FullParams.t₀_def (p : FullParams) : p.t₀ = 1 / p.α := rfl

private theorem FullParams.toNondimParams_def (p : FullParams) (V₁Star V₂Star C₁Star : ℝ) :
    p.toNondimParams V₁Star V₂Star C₁Star =
      { β₁ := p.β₁ * V₁Star * p.t₀ / p.K
        β₂ := p.β₂ * V₂Star * p.t₀ / p.K
        κ₁ := p.K₁ / p.K
        κ₂ := p.K₂ / p.K
        a₁ := p.l₁ * p.t₀
        a₂ := p.l₂ * p.t₀
        b₁ := p.b₁ * p.l₁ * p.K * p.t₀ / V₁Star
        b₂ := p.b₂ * p.l₂ * p.K * p.t₀ / V₂Star
        δ₁ := p.γ₁ * p.t₀
        δ₂ := p.γ₂ * p.t₀
        θ₁ := p.aBar₂ * p.δ₃ / (p.aBar₁ C₁Star * p.lamTilde C₁Star)
        θ₂ := p.δ₃ * p.δ₄ / (p.lamTilde C₁Star * p.aBar₁ C₁Star) } := rfl

private theorem ht29FullParams_def :
    ht29FullParams =
      { α := 0.40, K := 200.00, β₁ := 0.20, β₂ := 0.10, K₁ := 500.00, K₂ := 500.00,
        l₁ := 0.03, l₂ := 0.04, γ₁ := 0.01, γ₂ := 0.02, b₁ := 200.00, b₂ := 100.00,
        α₁ := 1.00, μ₁ := 0.02, α₂ := 1.00, μ₂ := 0.01, lam := 0.50,
        C₂Star := 1000.00 } := rfl

private theorem fourT1FullParams_def :
    fourT1FullParams =
      { α := 0.10, K := 600.00, β₁ := 0.20, β₂ := 0.10, K₁ := 500.00, K₂ := 500.00,
        l₁ := 0.03, l₂ := 0.042, γ₁ := 0.01, γ₂ := 0.02, b₁ := 200.00, b₂ := 100.00,
        α₁ := 1.00, μ₁ := 0.02, α₂ := 1.00, μ₂ := 0.01, lam := 0.50,
        C₂Star := 1000.00 } := rfl

private theorem baselineNondimParams_def :
    baselineNondimParams =
      { β₁ := 0.017, β₂ := 0.035, κ₁ := 0.1389, κ₂ := 0.1389, a₁ := 0.0417, a₂ := 0.0521,
        b₁ := 60, b₂ := 37.5, δ₁ := 0.0250, δ₂ := 0.0013, θ₁ := 2e-8, θ₂ := 5e-11 } := rfl

/-- Dimensional-to-dimensionless bridge for the VV basic reproduction number $\mathcal{R}_0^1$:
under the non-dimensionalization scaling `p.toNondimParams p.K V₂Star C₁Star` with viral reference
scale $V_1^* = K$, the dimensionless expression
$\frac{\tilde{b}_1 \bar{\beta}_1}{a_1(\delta_1 + \bar{\beta}_1 + \delta_1 \kappa_1)}$ simplifies
identically to the spectral radius $(\mathbf{F}_1 \mathbf{V}_1^{-1})_{0, 0}$ of the dimensional
next-generation matrix. -/
theorem vvR0_toNondimParams_eq_nextGenMatrix {p : FullParams} (hp : p.IsPositive)
    (V₂Star C₁Star : ℝ) :
    vvR0 (p.toNondimParams p.K V₂Star C₁Star) =
      nextGenMatrix p.l₁ p.b₁ p.γ₁ p.β₁ p.K p.K₁ 0 0 := by
  rw [nextGenMatrix_zero_zero, FullParams.toNondimParams_def, FullParams.t₀_def]
  unfold vvR0 viralR0
  dsimp only
  have hα : p.α ≠ 0 := hp.α_ne_zero
  have hK : p.K ≠ 0 := hp.K_ne_zero
  have hl₁ : p.l₁ ≠ 0 := ne_of_gt hp.l₁_pos
  have hKsum : p.K₁ + p.K ≠ 0 := ne_of_gt (add_pos hp.K₁_pos hp.K_pos)
  have hd : p.γ₁ + p.β₁ * (p.K / (p.K₁ + p.K)) ≠ 0 := by
    have h1 := hp.γ₁_pos
    have h2 := hp.β₁_pos
    have h3 := hp.K_pos
    have h4 := hp.K₁_pos
    positivity
  field_simp
  ring

/-- Dimensional-to-dimensionless bridge for the VSV basic reproduction number $\mathcal{R}_0^2$:
under the non-dimensionalization scaling `p.toNondimParams V₁Star p.K C₁Star` with viral reference
scale $V_2^* = K$, the dimensionless expression
$\frac{\tilde{b}_2 \bar{\beta}_2}{a_2(\delta_2 + \bar{\beta}_2 + \delta_2 \kappa_2)}$ simplifies
identically to the spectral radius $(\mathbf{F}_2 \mathbf{V}_2^{-1})_{0, 0}$ of the dimensional
next-generation matrix. -/
theorem vsvR0_toNondimParams_eq_nextGenMatrix {p : FullParams} (hp : p.IsPositive)
    (V₁Star C₁Star : ℝ) :
    vsvR0 (p.toNondimParams V₁Star p.K C₁Star) =
      nextGenMatrix p.l₂ p.b₂ p.γ₂ p.β₂ p.K p.K₂ 0 0 := by
  rw [nextGenMatrix_zero_zero, FullParams.toNondimParams_def, FullParams.t₀_def]
  unfold vsvR0 viralR0
  dsimp only
  have hα : p.α ≠ 0 := hp.α_ne_zero
  have hK : p.K ≠ 0 := hp.K_ne_zero
  have hl₂ : p.l₂ ≠ 0 := ne_of_gt hp.l₂_pos
  have hKsum : p.K₂ + p.K ≠ 0 := ne_of_gt (add_pos hp.K₂_pos hp.K_pos)
  have hd : p.γ₂ + p.β₂ * (p.K / (p.K₂ + p.K)) ≠ 0 := by
    have h1 := hp.γ₂_pos
    have h2 := hp.β₂_pos
    have h3 := hp.K_pos
    have h4 := hp.K₂_pos
    positivity
  field_simp
  ring

/-- Direct substitution of dimensional VV parameters $(b_1, \beta_1, l_1, \gamma_1, K_1 / K)$ into
the algebraic ratio $\frac{b_1 \beta_1}{l_1(\gamma_1 + \beta_1 + \gamma_1 \kappa_1)}$ used for the
numerical validation calculation. -/
@[expose]
noncomputable def directPlugVVR0 (p : FullParams) : ℝ :=
  viralR0 p.b₁ p.β₁ p.l₁ p.γ₁ (p.K₁ / p.K)

/-- Definitional unfolding of `directPlugVVR0`. -/
theorem directPlugVV_R0_def (p : FullParams) :
    directPlugVVR0 p =
      (p.b₁ * p.β₁) / (p.l₁ * (p.γ₁ + p.β₁ + p.γ₁ * (p.K₁ / p.K))) := rfl

/-- Direct substitution of dimensional VSV parameters $(b_2, \beta_2, l_2, \gamma_2, K_2 / K)$ into
the algebraic ratio $\frac{b_2 \beta_2}{l_2(\gamma_2 + \beta_2 + \gamma_2 \kappa_2)}$ used for the
numerical validation calculation. -/
@[expose]
noncomputable def directPlugVSVR0 (p : FullParams) : ℝ :=
  viralR0 p.b₂ p.β₂ p.l₂ p.γ₂ (p.K₂ / p.K)

/-- Definitional unfolding of `directPlugVSVR0`. -/
theorem directPlugVSV_R0_def (p : FullParams) :
    directPlugVSVR0 p =
      (p.b₂ * p.β₂) / (p.l₂ * (p.γ₂ + p.β₂ + p.γ₂ * (p.K₂ / p.K))) := rfl

/-- Exact evaluation of `directPlugVVR0` on the calibrated HT29 parameter set:
$\frac{200 \times 0.20}{0.03 \times (0.01 + 0.20 + 0.01 \times 2.5)} = \frac{800000}{141}$. -/
theorem directPlugVV_R0_ht29FullParams :
    directPlugVVR0 ht29FullParams = 800000 / 141 := by
  unfold directPlugVVR0 viralR0
  rw [ht29FullParams_def]
  norm_num

/-- Exact evaluation of `directPlugVSVR0` on the calibrated HT29 parameter set:
$\frac{100 \times 0.10}{0.04 \times (0.02 + 0.10 + 0.02 \times 2.5)} = \frac{25000}{17}$. -/
theorem directPlugVSV_R0_ht29FullParams :
    directPlugVSVR0 ht29FullParams = 25000 / 17 := by
  unfold directPlugVSVR0 viralR0
  rw [ht29FullParams_def]
  norm_num

/-- For the calibrated HT29 tumor model, both `directPlugVVR0` and `directPlugVSVR0` strictly
exceed the therapeutic threshold $1$, with VV dominating VSV
($0 < \mathcal{R}_0^2 / \mathcal{R}_0^1 < 1$). -/
theorem directPlug_supercritical_and_vv_dominates_ht29 :
    1 < directPlugVVR0 ht29FullParams ∧
      1 < directPlugVSVR0 ht29FullParams ∧
      0 < directPlugVSVR0 ht29FullParams / directPlugVVR0 ht29FullParams ∧
      directPlugVSVR0 ht29FullParams / directPlugVVR0 ht29FullParams < 1 := by
  rw [directPlugVV_R0_ht29FullParams, directPlugVSV_R0_ht29FullParams]
  norm_num

/-- Exact rational synergy ratio `directPlugVSVR0 / directPlugVVR0` on the calibrated HT29
parameter set: $(25000 / 17) / (800000 / 141) = 141 / 544 \approx 0.2592$. -/
theorem directPlug_synergyRatio_ht29FullParams :
    directPlugVSVR0 ht29FullParams / directPlugVVR0 ht29FullParams = 141 / 544 := by
  rw [directPlugVV_R0_ht29FullParams, directPlugVSV_R0_ht29FullParams]
  norm_num

/-- Exact evaluation of `directPlugVVR0` on the calibrated 4T1 parameter set:
$\frac{200 \times 0.20}{0.03 \times (0.01 + 0.20 + 0.01 \times (5 / 6))} = \frac{800000}{131}$. -/
theorem directPlugVV_R0_fourT1FullParams :
    directPlugVVR0 fourT1FullParams = 800000 / 131 := by
  unfold directPlugVVR0 viralR0
  rw [fourT1FullParams_def]
  norm_num

/-- Exact evaluation of `directPlugVSVR0` on the calibrated 4T1 parameter set:
$\frac{100 \times 0.10}{0.042 \times (0.02 + 0.10 + 0.02 \times (5 / 6))} = \frac{500000}{287}$. -/
theorem directPlugVSV_R0_fourT1FullParams :
    directPlugVSVR0 fourT1FullParams = 500000 / 287 := by
  unfold directPlugVSVR0 viralR0
  rw [fourT1FullParams_def]
  norm_num

/-- For the calibrated 4T1 tumor model, both `directPlugVVR0` and `directPlugVSVR0` strictly
exceed the therapeutic threshold $1$, with VV dominating VSV
($0 < \mathcal{R}_0^2 / \mathcal{R}_0^1 < 1$). -/
theorem directPlug_supercritical_and_vv_dominates_fourT1 :
    1 < directPlugVVR0 fourT1FullParams ∧
      1 < directPlugVSVR0 fourT1FullParams ∧
      0 < directPlugVSVR0 fourT1FullParams / directPlugVVR0 fourT1FullParams ∧
      directPlugVSVR0 fourT1FullParams / directPlugVVR0 fourT1FullParams < 1 := by
  rw [directPlugVV_R0_fourT1FullParams, directPlugVSV_R0_fourT1FullParams]
  norm_num

/-- Exact rational synergy ratio `directPlugVSVR0 / directPlugVVR0` on the calibrated 4T1
parameter set: $(500000 / 287) / (800000 / 131) = 655 / 2296 \approx 0.2853$. -/
theorem directPlug_synergyRatio_fourT1FullParams :
    directPlugVSVR0 fourT1FullParams / directPlugVVR0 fourT1FullParams = 655 / 2296 := by
  rw [directPlugVV_R0_fourT1FullParams, directPlugVSV_R0_fourT1FullParams]
  norm_num

/-- Under the non-dimensionalization map with viral scales $V_1^* = V_2^* = K$, the calibrated
HT29 parameters yield strictly supercritical reproduction numbers ($1 < \mathcal{R}_0^1$ and
$1 < \mathcal{R}_0^2$) with VV replication dominance
($0 < \mathcal{R}_0^2 / \mathcal{R}_0^1 < 1$). -/
theorem toNondimParams_supercritical_and_vv_dominates_ht29 (C₁Star : ℝ) :
    let p := ht29FullParams.toNondimParams ht29FullParams.K ht29FullParams.K C₁Star
    1 < vvR0 p ∧ 1 < vsvR0 p ∧ 0 < synergyRatio p ∧ synergyRatio p < 1 := by
  dsimp only
  unfold synergyRatio vvR0 vsvR0 viralR0
  rw [FullParams.toNondimParams_def, FullParams.t₀_def, ht29FullParams_def]
  norm_num

/-- Under the non-dimensionalization map with viral scales $V_1^* = V_2^* = K$, the calibrated
4T1 parameters yield strictly supercritical reproduction numbers ($1 < \mathcal{R}_0^1$ and
$1 < \mathcal{R}_0^2$) with VV replication dominance
($0 < \mathcal{R}_0^2 / \mathcal{R}_0^1 < 1$). -/
theorem toNondimParams_supercritical_and_vv_dominates_fourT1 (C₁Star : ℝ) :
    let p := fourT1FullParams.toNondimParams fourT1FullParams.K fourT1FullParams.K C₁Star
    1 < vvR0 p ∧ 1 < vsvR0 p ∧ 0 < synergyRatio p ∧ synergyRatio p < 1 := by
  dsimp only
  unfold synergyRatio vvR0 vsvR0 viralR0
  rw [FullParams.toNondimParams_def, FullParams.t₀_def, fourT1FullParams_def]
  norm_num

/-- For the calibrated baseline dimensionless parameter set `baselineNondimParams`, both VV and VSV
operate deep within the supercritical regime ($1 < \mathcal{R}_0^1$ and $1 < \mathcal{R}_0^2$). -/
theorem baselineNondimParams_supercritical :
    1 < vvR0 baselineNondimParams ∧ 1 < vsvR0 baselineNondimParams := by
  unfold vvR0 vsvR0 viralR0
  rw [baselineNondimParams_def]
  norm_num

/-! ### Section 3: Critical Burst Sizes and Transcritical Bifurcation Thresholds -/

/-- Critical burst size threshold
$b^{\mathrm{critical}} = \frac{a(\delta + \beta + \delta \kappa)}{\beta}$ at which the viral basic
reproduction number equals unity ($\mathcal{R}_0 = 1$). -/
@[expose]
noncomputable def criticalBurstSize (a δ β κ : ℝ) : ℝ :=
  a * (δ + β + δ * κ) / β

/-- Definitional unfolding of `criticalBurstSize`. -/
theorem criticalBurstSize_def (a δ β κ : ℝ) :
    criticalBurstSize a δ β κ = a * (δ + β + δ * κ) / β := rfl

/-- For strictly positive parameters $a, \delta, \beta, \kappa > 0$, the critical burst size
$b^{\mathrm{critical}}$ is strictly positive. -/
theorem criticalBurstSize_pos {a δ β κ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hβ : 0 < β)
    (hκ : 0 < κ) : 0 < criticalBurstSize a δ β κ := by
  unfold criticalBurstSize
  positivity

/-- Exact proportionality between the basic reproduction number and the viral burst size:
$\mathcal{R}_0 = b / b^{\mathrm{critical}}$. -/
theorem viralR0_eq_div_criticalBurstSize (b β a δ κ : ℝ) :
    viralR0 b β a δ κ = b / criticalBurstSize a δ β κ := by
  unfold viralR0 criticalBurstSize
  rw [div_div_eq_mul_div, mul_div_assoc]

/-- The basic reproduction number is strictly less than $1$ if and only if the burst size $b$ lies
below the critical burst size $b^{\mathrm{critical}}$. -/
theorem viralR0_lt_one_iff_criticalBurstSize {b β a δ κ : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (hδ : 0 < δ) (hκ : 0 < κ) :
    viralR0 b β a δ κ < 1 ↔ b < criticalBurstSize a δ β κ := by
  rw [viralR0_eq_div_criticalBurstSize]
  exact div_lt_one (criticalBurstSize_pos ha hδ hβ hκ)

/-- The basic reproduction number exceeds $1$ if and only if the burst size $b$ exceeds the
critical burst size $b^{\mathrm{critical}}$. -/
theorem one_lt_viralR0_iff_criticalBurstSize {b β a δ κ : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (hδ : 0 < δ) (hκ : 0 < κ) :
    1 < viralR0 b β a δ κ ↔ criticalBurstSize a δ β κ < b := by
  rw [viralR0_eq_div_criticalBurstSize]
  exact one_lt_div (criticalBurstSize_pos ha hδ hβ hκ)

/-- The basic reproduction number equals $1$ if and only if the burst size $b$ equals the critical
burst size $b^{\mathrm{critical}}$. -/
theorem viralR0_eq_one_iff_criticalBurstSize {b β a δ κ : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (hδ : 0 < δ) (hκ : 0 < κ) :
    viralR0 b β a δ κ = 1 ↔ b = criticalBurstSize a δ β κ := by
  rw [viralR0_eq_div_criticalBurstSize]
  exact div_eq_one_iff_eq (ne_of_gt (criticalBurstSize_pos ha hδ hβ hκ))

/-- Dimensionless critical burst size
$b_1^{\mathrm{critical}} = \frac{a_1(\delta_1 + \beta_1 + \delta_1 \kappa_1)}{\beta_1}$ for
Vaccinia Virus (VV). -/
@[expose]
noncomputable def vvCriticalBurstSize (p : NondimParams) : ℝ :=
  criticalBurstSize p.a₁ p.δ₁ p.β₁ p.κ₁

/-- Definitional unfolding of `vvCriticalBurstSize`. -/
theorem vvCriticalBurstSize_def (p : NondimParams) :
    vvCriticalBurstSize p = p.a₁ * (p.δ₁ + p.β₁ + p.δ₁ * p.κ₁) / p.β₁ := rfl

/-- For any positive dimensionless parameter set `p.IsPositive`, the VV critical burst size is
strictly positive. -/
theorem vvCriticalBurstSize_pos {p : NondimParams} (hp : p.IsPositive) :
    0 < vvCriticalBurstSize p :=
  criticalBurstSize_pos hp.a₁_pos hp.δ₁_pos hp.β₁_pos hp.κ₁_pos

/-- Ratio representation of the VV basic reproduction number:
$\mathcal{R}_0^1 = b_1 / b_1^{\mathrm{critical}}$. -/
theorem vvR0_eq_div_vvCriticalBurstSize (p : NondimParams) :
    vvR0 p = p.b₁ / vvCriticalBurstSize p :=
  viralR0_eq_div_criticalBurstSize p.b₁ p.β₁ p.a₁ p.δ₁ p.κ₁

/-- Supercritical VV replication ($1 < \mathcal{R}_0^1$) holds if and only if
$b_1^{\mathrm{critical}} < b_1$. -/
theorem one_lt_vvR0_iff_vvCriticalBurstSize {p : NondimParams} (hp : p.IsPositive) :
    1 < vvR0 p ↔ vvCriticalBurstSize p < p.b₁ :=
  one_lt_viralR0_iff_criticalBurstSize hp.β₁_pos hp.a₁_pos hp.δ₁_pos hp.κ₁_pos

/-- Critical VV replication ($\mathcal{R}_0^1 = 1$) holds if and only if
$b_1 = b_1^{\mathrm{critical}}$. -/
theorem vvR0_eq_one_iff_vvCriticalBurstSize {p : NondimParams} (hp : p.IsPositive) :
    vvR0 p = 1 ↔ p.b₁ = vvCriticalBurstSize p :=
  viralR0_eq_one_iff_criticalBurstSize hp.β₁_pos hp.a₁_pos hp.δ₁_pos hp.κ₁_pos

/-- Subthreshold VV replication ($\mathcal{R}_0^1 < 1$) holds if and only if
$b_1 < b_1^{\mathrm{critical}}$. -/
theorem vvR0_lt_one_iff_vvCriticalBurstSize {p : NondimParams} (hp : p.IsPositive) :
    vvR0 p < 1 ↔ p.b₁ < vvCriticalBurstSize p :=
  viralR0_lt_one_iff_criticalBurstSize hp.β₁_pos hp.a₁_pos hp.δ₁_pos hp.κ₁_pos

/-- Dimensionless critical burst size
$b_2^{\mathrm{critical}} = \frac{a_2(\delta_2 + \beta_2 + \delta_2 \kappa_2)}{\beta_2}$ for
Vesicular Stomatitis Virus (VSV). -/
@[expose]
noncomputable def vsvCriticalBurstSize (p : NondimParams) : ℝ :=
  criticalBurstSize p.a₂ p.δ₂ p.β₂ p.κ₂

/-- Definitional unfolding of `vsvCriticalBurstSize`. -/
theorem vsvCriticalBurstSize_def (p : NondimParams) :
    vsvCriticalBurstSize p = p.a₂ * (p.δ₂ + p.β₂ + p.δ₂ * p.κ₂) / p.β₂ := rfl

/-- For any positive dimensionless parameter set `p.IsPositive`, the VSV critical burst size is
strictly positive. -/
theorem vsvCriticalBurstSize_pos {p : NondimParams} (hp : p.IsPositive) :
    0 < vsvCriticalBurstSize p :=
  criticalBurstSize_pos hp.a₂_pos hp.δ₂_pos hp.β₂_pos hp.κ₂_pos

/-- Ratio representation of the VSV basic reproduction number:
$\mathcal{R}_0^2 = b_2 / b_2^{\mathrm{critical}}$. -/
theorem vsvR0_eq_div_vsvCriticalBurstSize (p : NondimParams) :
    vsvR0 p = p.b₂ / vsvCriticalBurstSize p :=
  viralR0_eq_div_criticalBurstSize p.b₂ p.β₂ p.a₂ p.δ₂ p.κ₂

/-- Supercritical VSV replication ($1 < \mathcal{R}_0^2$) holds if and only if
$b_2^{\mathrm{critical}} < b_2$. -/
theorem one_lt_vsvR0_iff_vsvCriticalBurstSize {p : NondimParams} (hp : p.IsPositive) :
    1 < vsvR0 p ↔ vsvCriticalBurstSize p < p.b₂ :=
  one_lt_viralR0_iff_criticalBurstSize hp.β₂_pos hp.a₂_pos hp.δ₂_pos hp.κ₂_pos

/-- Critical VSV replication ($\mathcal{R}_0^2 = 1$) holds if and only if
$b_2 = b_2^{\mathrm{critical}}$. -/
theorem vsvR0_eq_one_iff_vsvCriticalBurstSize {p : NondimParams} (hp : p.IsPositive) :
    vsvR0 p = 1 ↔ p.b₂ = vsvCriticalBurstSize p :=
  viralR0_eq_one_iff_criticalBurstSize hp.β₂_pos hp.a₂_pos hp.δ₂_pos hp.κ₂_pos

/-- Subthreshold VSV replication ($\mathcal{R}_0^2 < 1$) holds if and only if
$b_2 < b_2^{\mathrm{critical}}$. -/
theorem vsvR0_lt_one_iff_vsvCriticalBurstSize {p : NondimParams} (hp : p.IsPositive) :
    vsvR0 p < 1 ↔ p.b₂ < vsvCriticalBurstSize p :=
  viralR0_lt_one_iff_criticalBurstSize hp.β₂_pos hp.a₂_pos hp.δ₂_pos hp.κ₂_pos

/-- Dimensional critical burst size
$b_1^{\mathrm{critical}} = \frac{l_1(\gamma_1 + \beta_1 + \gamma_1 \kappa_1)}{\beta_1}$ for
Vaccinia Virus (VV), with $\kappa_1 = K_1 / K$. -/
@[expose]
noncomputable def dimCriticalBurstSize1 (p : FullParams) : ℝ :=
  criticalBurstSize p.l₁ p.γ₁ p.β₁ (p.K₁ / p.K)

/-- Definitional unfolding of `dimCriticalBurstSize1`. -/
theorem dimCriticalBurstSize1_def (p : FullParams) :
    dimCriticalBurstSize1 p =
      p.l₁ * (p.γ₁ + p.β₁ + p.γ₁ * (p.K₁ / p.K)) / p.β₁ := rfl

/-- Dimensional critical burst size
$b_2^{\mathrm{critical}} = \frac{l_2(\gamma_2 + \beta_2 + \gamma_2 \kappa_2)}{\beta_2}$ for
Vesicular Stomatitis Virus (VSV), with $\kappa_2 = K_2 / K$. -/
@[expose]
noncomputable def dimCriticalBurstSize2 (p : FullParams) : ℝ :=
  criticalBurstSize p.l₂ p.γ₂ p.β₂ (p.K₂ / p.K)

/-- Definitional unfolding of `dimCriticalBurstSize2`. -/
theorem dimCriticalBurstSize2_def (p : FullParams) :
    dimCriticalBurstSize2 p =
      p.l₂ * (p.γ₂ + p.β₂ + p.γ₂ * (p.K₂ / p.K)) / p.β₂ := rfl

/-- Scaling relation between dimensionless and dimensional VV critical burst sizes under
non-dimensionalization with viral reference scale $V_1^* = K$:
`vvCriticalBurstSize (p.toNondimParams p.K V₂Star C₁Star) = p.t₀ * dimCriticalBurstSize1 p`. -/
theorem vvCriticalBurstSize_toNondimParams {p : FullParams} (hp : p.IsPositive)
    (V₂Star C₁Star : ℝ) :
    vvCriticalBurstSize (p.toNondimParams p.K V₂Star C₁Star) =
      p.t₀ * dimCriticalBurstSize1 p := by
  unfold vvCriticalBurstSize dimCriticalBurstSize1 criticalBurstSize
  rw [FullParams.toNondimParams_def, FullParams.t₀_def]
  dsimp only
  have hα : p.α ≠ 0 := hp.α_ne_zero
  have hK : p.K ≠ 0 := hp.K_ne_zero
  have hβ₁ : p.β₁ ≠ 0 := ne_of_gt hp.β₁_pos
  field_simp

/-- Scaling relation between dimensionless and dimensional VSV critical burst sizes under
non-dimensionalization with viral reference scale $V_2^* = K$:
`vsvCriticalBurstSize (p.toNondimParams V₁Star p.K C₁Star) = p.t₀ * dimCriticalBurstSize2 p`. -/
theorem vsvCriticalBurstSize_toNondimParams {p : FullParams} (hp : p.IsPositive)
    (V₁Star C₁Star : ℝ) :
    vsvCriticalBurstSize (p.toNondimParams V₁Star p.K C₁Star) =
      p.t₀ * dimCriticalBurstSize2 p := by
  unfold vsvCriticalBurstSize dimCriticalBurstSize2 criticalBurstSize
  rw [FullParams.toNondimParams_def, FullParams.t₀_def]
  dsimp only
  have hα : p.α ≠ 0 := hp.α_ne_zero
  have hK : p.K ≠ 0 := hp.K_ne_zero
  have hβ₂ : p.β₂ ≠ 0 := ne_of_gt hp.β₂_pos
  field_simp

/-- Exact rational evaluation of the VV critical burst size on the calibrated HT29 parameters:
$b_1^{\mathrm{critical}} = \frac{141}{4000} = 0.03525$. -/
theorem dimCriticalBurstSize1_ht29FullParams :
    dimCriticalBurstSize1 ht29FullParams = 141 / 4000 := by
  unfold dimCriticalBurstSize1 criticalBurstSize
  rw [ht29FullParams_def]
  norm_num

/-- Exact rational evaluation of the VSV critical burst size on the calibrated HT29 parameters:
$b_2^{\mathrm{critical}} = \frac{17}{250} = 0.068$. -/
theorem dimCriticalBurstSize2_ht29FullParams :
    dimCriticalBurstSize2 ht29FullParams = 17 / 250 := by
  unfold dimCriticalBurstSize2 criticalBurstSize
  rw [ht29FullParams_def]
  norm_num

/-- Exact rational fold margin $b_1 / b_1^{\mathrm{critical}} = 800000 / 141 \approx 5673.76$ on
the calibrated HT29 parameters (compare the rounded figure $5{,}882$-fold in Section 6.3,
`Main_file.tex:795, 820`). -/
theorem ht29_vv_burstSize_margin :
    ht29FullParams.b₁ / dimCriticalBurstSize1 ht29FullParams = 800000 / 141 := by
  rw [dimCriticalBurstSize1_ht29FullParams, ht29FullParams_def]
  norm_num

/-- Exact rational fold margin $b_2 / b_2^{\mathrm{critical}} = 25000 / 17 \approx 1470.59$ on the
calibrated HT29 parameters (compare the rounded figure $1{,}923$-fold in Section 6.3,
`Main_file.tex:795, 820`). -/
theorem ht29_vsv_burstSize_margin :
    ht29FullParams.b₂ / dimCriticalBurstSize2 ht29FullParams = 25000 / 17 := by
  rw [dimCriticalBurstSize2_ht29FullParams, ht29FullParams_def]
  norm_num

/-- On the calibrated HT29 parameter set, VV has a strictly smaller critical burst size than VSV
($0 < b_1^{\mathrm{critical}} < b_2^{\mathrm{critical}}$), and both critical thresholds lie more
than three orders of magnitude below the experimental burst sizes ($b_1 = 200$, $b_2 = 100$). -/
theorem dimCriticalBurstSize1_lt_dimCriticalBurstSize2_ht29 :
    0 < dimCriticalBurstSize1 ht29FullParams ∧
      dimCriticalBurstSize1 ht29FullParams < dimCriticalBurstSize2 ht29FullParams ∧
      dimCriticalBurstSize1 ht29FullParams < ht29FullParams.b₁ ∧
      dimCriticalBurstSize2 ht29FullParams < ht29FullParams.b₂ := by
  rw [dimCriticalBurstSize1_ht29FullParams, dimCriticalBurstSize2_ht29FullParams,
    ht29FullParams_def]
  norm_num

/-- On the calibrated 4T1 parameter set, VV also has a strictly smaller critical burst size than
VSV ($0 < b_1^{\mathrm{critical}} < b_2^{\mathrm{critical}}$). -/
theorem dimCriticalBurstSize1_lt_dimCriticalBurstSize2_fourT1 :
    0 < dimCriticalBurstSize1 fourT1FullParams ∧
      dimCriticalBurstSize1 fourT1FullParams < dimCriticalBurstSize2 fourT1FullParams ∧
      dimCriticalBurstSize1 fourT1FullParams < fourT1FullParams.b₁ ∧
      dimCriticalBurstSize2 fourT1FullParams < fourT1FullParams.b₂ := by
  unfold dimCriticalBurstSize1 dimCriticalBurstSize2 criticalBurstSize
  rw [fourT1FullParams_def]
  norm_num

/-- Under non-dimensionalization with $V_1^* = V_2^* = K$, the dimensionless VV critical burst size
is strictly positive and strictly smaller than the dimensionless VSV critical burst size on the
calibrated HT29 tumor model. -/
theorem vvCriticalBurstSize_lt_vsvCriticalBurstSize_ht29 (C₁Star : ℝ) :
    let p := ht29FullParams.toNondimParams ht29FullParams.K ht29FullParams.K C₁Star
    0 < vvCriticalBurstSize p ∧ vvCriticalBurstSize p < vsvCriticalBurstSize p := by
  dsimp only
  unfold vvCriticalBurstSize vsvCriticalBurstSize criticalBurstSize
  rw [FullParams.toNondimParams_def, FullParams.t₀_def, ht29FullParams_def]
  norm_num

/-- On the calibrated baseline dimensionless parameter set `baselineNondimParams`, both critical
burst sizes are strictly positive and lie far below the baseline burst sizes $b_1 = 60$ and
$b_2 = 37.5$. -/
theorem criticalBurstSizes_lt_burstSizes_baselineNondimParams :
    0 < vvCriticalBurstSize baselineNondimParams ∧
      vvCriticalBurstSize baselineNondimParams < baselineNondimParams.b₁ ∧
      0 < vsvCriticalBurstSize baselineNondimParams ∧
      vsvCriticalBurstSize baselineNondimParams < baselineNondimParams.b₂ := by
  unfold vvCriticalBurstSize vsvCriticalBurstSize criticalBurstSize
  rw [baselineNondimParams_def]
  norm_num

/-! ### Section 4: Sensitivity Analysis Using Elasticity Coefficients -/

/-- Exact partial derivative of the basic reproduction number $\mathcal{R}_0$ with respect to the
infection rate $\beta$, expressed in the difference form
$\frac{\partial \mathcal{R}_0}{\partial \beta} =
\frac{b}{a(\delta + \beta + \delta \kappa)} - \frac{b \beta}{a(\delta + \beta + \delta \kappa)^2}$.
-/
theorem hasDerivAt_viralR0_beta (b β : ℝ) {a δ κ : ℝ} (ha : a ≠ 0)
    (hden : δ + β + δ * κ ≠ 0) :
    HasDerivAt (fun x => viralR0 b x a δ κ)
      (b / (a * (δ + β + δ * κ)) - (b * β) / (a * (δ + β + δ * κ) ^ 2)) β := by
  unfold viralR0
  have hnum : HasDerivAt (fun x : ℝ => b * x) b β := by
    simpa using (hasDerivAt_id β).const_mul b
  have hden_deriv : HasDerivAt (fun x : ℝ => a * (δ + x + δ * κ)) a β := by
    have h1 : HasDerivAt (fun x : ℝ => δ + x) 1 β := (hasDerivAt_id β).const_add δ
    have h2 : HasDerivAt (fun x : ℝ => δ + x + δ * κ) 1 β := h1.add_const (δ * κ)
    simpa using h2.const_mul a
  have hden_ne : a * (δ + β + δ * κ) ≠ 0 := mul_ne_zero ha hden
  convert hnum.div hden_deriv hden_ne using 1
  field_simp

/-- Algebraic equivalence between the difference form and the consolidated positive numerator form
of $\frac{\partial \mathcal{R}_0}{\partial \beta}$:
$\frac{b}{a(\delta + \beta + \delta \kappa)} - \frac{b \beta}{a(\delta + \beta + \delta \kappa)^2} =
\frac{b \delta (1 + \kappa)}{a(\delta + \beta + \delta \kappa)^2}$. -/
theorem deriv_viralR0_beta_eq (b β : ℝ) {a δ κ : ℝ} (ha : a ≠ 0)
    (hden : δ + β + δ * κ ≠ 0) :
    b / (a * (δ + β + δ * κ)) - (b * β) / (a * (δ + β + δ * κ) ^ 2) =
      (b * δ * (1 + κ)) / (a * (δ + β + δ * κ) ^ 2) := by
  field_simp
  ring

/-- Exact partial derivative of the basic reproduction number $\mathcal{R}_0$ with respect to the
burst size $b$:
$\frac{\partial \mathcal{R}_0}{\partial b} = \frac{\beta}{a(\delta + \beta + \delta \kappa)}$. -/
theorem hasDerivAt_viralR0_b (b β a δ κ : ℝ) :
    HasDerivAt (fun x => viralR0 x β a δ κ)
      (β / (a * (δ + β + δ * κ))) b := by
  unfold viralR0
  have hnum : HasDerivAt (fun x : ℝ => x * β) β b := by
    simpa using (hasDerivAt_id b).mul_const β
  exact hnum.div_const (a * (δ + β + δ * κ))

/-- Exact partial derivative of the basic reproduction number $\mathcal{R}_0$ with respect to the
viral clearance rate $\delta$:
$\frac{\partial \mathcal{R}_0}{\partial \delta} =
-\frac{b \beta (1 + \kappa)}{a(\delta + \beta + \delta \kappa)^2}$. -/
theorem hasDerivAt_viralR0_delta (b β : ℝ) {a δ κ : ℝ} (ha : a ≠ 0)
    (hden : δ + β + δ * κ ≠ 0) :
    HasDerivAt (fun x => viralR0 b β a x κ)
      (-(b * β * (1 + κ)) / (a * (δ + β + δ * κ) ^ 2)) δ := by
  unfold viralR0
  have hinner : HasDerivAt (fun x : ℝ => a * (x + β + x * κ)) (a * (1 + κ)) δ := by
    have h1 : HasDerivAt (fun x : ℝ => x + β) 1 δ := (hasDerivAt_id δ).add_const β
    have h2 : HasDerivAt (fun x : ℝ => x * κ) κ δ := by
      simpa using (hasDerivAt_id δ).mul_const κ
    have h3 : HasDerivAt (fun x : ℝ => x + β + x * κ) (1 + κ) δ := h1.add h2
    exact h3.const_mul a
  have hden_ne : a * (δ + β + δ * κ) ≠ 0 := mul_ne_zero ha hden
  have hdiv := (hinner.inv hden_ne).const_mul (b * β)
  convert hdiv using 1
  · ext x
    exact div_eq_mul_inv (b * β) (a * (x + β + x * κ))
  · field_simp

/-- Exact partial derivative of the basic reproduction number $\mathcal{R}_0$ with respect to the
infected cell lysis rate $a$:
$\frac{\partial \mathcal{R}_0}{\partial a} =
-\frac{b \beta}{a^2 (\delta + \beta + \delta \kappa)}$. -/
theorem hasDerivAt_viralR0_a (b β : ℝ) {a δ κ : ℝ} (ha : a ≠ 0)
    (hden : δ + β + δ * κ ≠ 0) :
    HasDerivAt (fun x => viralR0 b β x δ κ)
      (-(b * β) / (a ^ 2 * (δ + β + δ * κ))) a := by
  unfold viralR0
  have hinner : HasDerivAt (fun x : ℝ => x * (δ + β + δ * κ)) (δ + β + δ * κ) a := by
    simpa using (hasDerivAt_id a).mul_const (δ + β + δ * κ)
  have hden_ne : a * (δ + β + δ * κ) ≠ 0 := mul_ne_zero ha hden
  have hdiv := (hinner.inv hden_ne).const_mul (b * β)
  convert hdiv using 1
  · ext x
    exact div_eq_mul_inv (b * β) (x * (δ + β + δ * κ))
  · field_simp

/-- Exact partial derivative of the basic reproduction number $\mathcal{R}_0$ with respect to the
saturation constant $\kappa$:
$\frac{\partial \mathcal{R}_0}{\partial \kappa} =
-\frac{b \beta \delta}{a(\delta + \beta + \delta \kappa)^2}$. -/
theorem hasDerivAt_viralR0_kappa (b β : ℝ) {a δ κ : ℝ} (ha : a ≠ 0)
    (hden : δ + β + δ * κ ≠ 0) :
    HasDerivAt (fun x => viralR0 b β a δ x)
      (-(b * β * δ) / (a * (δ + β + δ * κ) ^ 2)) κ := by
  unfold viralR0
  have hinner : HasDerivAt (fun x : ℝ => a * (δ + β + δ * x)) (a * δ) κ := by
    have h1 : HasDerivAt (fun x : ℝ => δ * x) δ κ := by
      simpa using (hasDerivAt_id κ).const_mul δ
    have h2 : HasDerivAt (fun x : ℝ => δ + β + δ * x) δ κ := h1.const_add (δ + β)
    exact h2.const_mul a
  have hden_ne : a * (δ + β + δ * κ) ≠ 0 := mul_ne_zero ha hden
  have hdiv := (hinner.inv hden_ne).const_mul (b * β)
  convert hdiv using 1
  · ext x
    exact div_eq_mul_inv (b * β) (a * (δ + β + δ * x))
  · field_simp

/-- Normalized elasticity coefficient (relative sensitivity index)
$S_p = \frac{\partial f}{\partial p} \cdot \frac{p}{f(p)}$ measuring the proportional change in an
observable $f$ per unit proportional change in parameter $p$. -/
@[expose]
noncomputable def elasticity (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  deriv f p * (p / f p)

/-- Definitional unfolding of `elasticity`. -/
theorem elasticity_def (f : ℝ → ℝ) (p : ℝ) :
    elasticity f p = deriv f p * (p / f p) := rfl

/-- Helper lemma evaluating `elasticity f p` from a `HasDerivAt f f' p` certificate. -/
theorem elasticity_of_hasDerivAt {f : ℝ → ℝ} {f' p : ℝ} (hf : HasDerivAt f f' p) :
    elasticity f p = f' * (p / f p) := by
  unfold elasticity
  rw [hf.deriv]

/-- Closed-form elasticity of the basic reproduction number $\mathcal{R}_0$ with respect to the
viral infection rate $\beta$:
$S_\beta = \frac{\delta(1 + \kappa)}{\delta + \beta + \delta \kappa}$. -/
theorem elasticity_viralR0_beta {b β a δ κ : ℝ} (hb : b ≠ 0) (hβ : β ≠ 0) (ha : a ≠ 0)
    (hden : δ + β + δ * κ ≠ 0) :
    elasticity (fun x => viralR0 b x a δ κ) β =
      (δ * (1 + κ)) / (δ + β + δ * κ) := by
  rw [elasticity_of_hasDerivAt (hasDerivAt_viralR0_beta b β ha hden),
    deriv_viralR0_beta_eq b β ha hden]
  unfold viralR0
  field_simp

/-- Closed-form elasticity of the basic reproduction number $\mathcal{R}_0$ with respect to the
viral burst size $b$: $S_b = 1$. -/
theorem elasticity_viralR0_b {b β a δ κ : ℝ} (hb : b ≠ 0) (hβ : β ≠ 0) (ha : a ≠ 0)
    (hden : δ + β + δ * κ ≠ 0) :
    elasticity (fun x => viralR0 x β a δ κ) b = 1 := by
  rw [elasticity_of_hasDerivAt (hasDerivAt_viralR0_b b β a δ κ)]
  unfold viralR0
  field_simp

/-- Closed-form elasticity of the basic reproduction number $\mathcal{R}_0$ with respect to the
viral clearance rate $\delta$:
$S_\delta = -\frac{\delta(1 + \kappa)}{\delta + \beta + \delta \kappa}$. -/
theorem elasticity_viralR0_delta {b β a δ κ : ℝ} (hb : b ≠ 0) (hβ : β ≠ 0) (ha : a ≠ 0)
    (hden : δ + β + δ * κ ≠ 0) :
    elasticity (fun x => viralR0 b β a x κ) δ =
      -((δ * (1 + κ)) / (δ + β + δ * κ)) := by
  rw [elasticity_of_hasDerivAt (hasDerivAt_viralR0_delta b β ha hden)]
  unfold viralR0
  field_simp

/-- Closed-form elasticity of the basic reproduction number $\mathcal{R}_0$ with respect to the
infected cell lysis rate $a$: $S_a = -1$. -/
theorem elasticity_viralR0_a {b β a δ κ : ℝ} (hb : b ≠ 0) (hβ : β ≠ 0) (ha : a ≠ 0)
    (hden : δ + β + δ * κ ≠ 0) :
    elasticity (fun x => viralR0 b β x δ κ) a = -1 := by
  rw [elasticity_of_hasDerivAt (hasDerivAt_viralR0_a b β ha hden)]
  unfold viralR0
  field_simp

/-- Closed-form elasticity of the basic reproduction number $\mathcal{R}_0$ with respect to the
Michaelis-Menten saturation ratio $\kappa$:
$S_\kappa = -\frac{\delta \kappa}{\delta + \beta + \delta \kappa}$. -/
theorem elasticity_viralR0_kappa {b β a δ κ : ℝ} (hb : b ≠ 0) (hβ : β ≠ 0) (ha : a ≠ 0)
    (hden : δ + β + δ * κ ≠ 0) :
    elasticity (fun x => viralR0 b β a δ x) κ =
      -((δ * κ) / (δ + β + δ * κ)) := by
  rw [elasticity_of_hasDerivAt (hasDerivAt_viralR0_kappa b β ha hden)]
  unfold viralR0
  field_simp

/-- For all strictly positive parameter values $b, \beta, a, \delta, \kappa > 0$, the infection-rate
elasticity $S_\beta$ is strictly positive and strictly bounded above by $1$ ($0 < S_\beta < 1$). -/
theorem elasticity_viralR0_beta_bounds {b β a δ κ : ℝ} (hb : 0 < b) (hβ : 0 < β) (ha : 0 < a)
    (hδ : 0 < δ) (hκ : 0 < κ) :
    0 < elasticity (fun x => viralR0 b x a δ κ) β ∧
      elasticity (fun x => viralR0 b x a δ κ) β < 1 := by
  have hden : 0 < δ + β + δ * κ := by positivity
  rw [elasticity_viralR0_beta (ne_of_gt hb) (ne_of_gt hβ) (ne_of_gt ha) (ne_of_gt hden)]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hden]
  linarith

/-- For all strictly positive parameter values $b, \beta, a, \delta, \kappa > 0$, the burst-size
elasticity $S_b$ is strictly positive ($S_b = 1 > 0$). -/
theorem elasticity_viralR0_b_pos {b β a δ κ : ℝ} (hb : 0 < b) (hβ : 0 < β) (ha : 0 < a)
    (hδ : 0 < δ) (hκ : 0 < κ) :
    0 < elasticity (fun x => viralR0 x β a δ κ) b := by
  have hden : 0 < δ + β + δ * κ := by positivity
  rw [elasticity_viralR0_b (ne_of_gt hb) (ne_of_gt hβ) (ne_of_gt ha) (ne_of_gt hden)]
  exact zero_lt_one

/-- For all strictly positive parameter values $b, \beta, a, \delta, \kappa > 0$, the clearance-rate
elasticity $S_\delta$ is strictly negative and strictly bounded below by $-1$
($-1 < S_\delta < 0$). -/
theorem elasticity_viralR0_delta_bounds {b β a δ κ : ℝ} (hb : 0 < b) (hβ : 0 < β) (ha : 0 < a)
    (hδ : 0 < δ) (hκ : 0 < κ) :
    -1 < elasticity (fun x => viralR0 b β a x κ) δ ∧
      elasticity (fun x => viralR0 b β a x κ) δ < 0 := by
  have hden : 0 < δ + β + δ * κ := by positivity
  rw [elasticity_viralR0_delta (ne_of_gt hb) (ne_of_gt hβ) (ne_of_gt ha) (ne_of_gt hden)]
  have hpos : 0 < (δ * (1 + κ)) / (δ + β + δ * κ) := by positivity
  have hlt : (δ * (1 + κ)) / (δ + β + δ * κ) < 1 := by
    rw [div_lt_one hden]
    linarith
  constructor <;> linarith

/-- Exact elasticity conservation law between viral infection rate $\beta$ and viral clearance rate
$\delta$: $S_\beta + S_\delta = 0$, reflecting scale invariance of $\mathcal{R}_0$ under
simultaneous proportional rescaling of $(\beta, \delta)$. -/
theorem elasticity_viralR0_beta_add_delta {b β a δ κ : ℝ} (hb : b ≠ 0) (hβ : β ≠ 0)
    (ha : a ≠ 0) (hden : δ + β + δ * κ ≠ 0) :
    elasticity (fun x => viralR0 b x a δ κ) β +
      elasticity (fun x => viralR0 b β a x κ) δ = 0 := by
  rw [elasticity_viralR0_beta hb hβ ha hden, elasticity_viralR0_delta hb hβ ha hden]
  ring

/-- Exact elasticity conservation law between viral burst size $b$ and infected cell lysis rate $a$:
$S_b + S_a = 0$. -/
theorem elasticity_viralR0_b_add_a {b β a δ κ : ℝ} (hb : b ≠ 0) (hβ : β ≠ 0) (ha : a ≠ 0)
    (hden : δ + β + δ * κ ≠ 0) :
    elasticity (fun x => viralR0 x β a δ κ) b +
      elasticity (fun x => viralR0 b β x δ κ) a = 0 := by
  rw [elasticity_viralR0_b hb hβ ha hden, elasticity_viralR0_a hb hβ ha hden]
  ring

/-! ### Section 5: Four Therapeutic Regimes of the $(\mathcal{R}_0^1, \mathcal{R}_0^2)$ Landscape -/

/-- The Treatment Failure therapeutic regime ($\mathcal{R}_0^1 < 1$ and $\mathcal{R}_0^2 < 1$), in
which neither VV nor VSV achieves sustainable replication. -/
@[expose]
def IsTreatmentFailureRegime (p : NondimParams) : Prop :=
  vvR0 p < 1 ∧ vsvR0 p < 1

/-- Definitional unfolding of `IsTreatmentFailureRegime`. -/
theorem isTreatmentFailureRegime_def (p : NondimParams) :
    IsTreatmentFailureRegime p = (vvR0 p < 1 ∧ vsvR0 p < 1) := rfl

/-- Characterization of `IsTreatmentFailureRegime`. -/
@[simp, grind =]
theorem isTreatmentFailureRegime_iff (p : NondimParams) :
    IsTreatmentFailureRegime p ↔ vvR0 p < 1 ∧ vsvR0 p < 1 := Iff.rfl

/-- The Partial Response therapeutic regime ($1 < \mathcal{R}_0^1$ and $\mathcal{R}_0^2 < 1$), in
which VV replicates sustainably while intrinsic VSV replication remains subthreshold. -/
@[expose]
def IsPartialResponseRegime (p : NondimParams) : Prop :=
  1 < vvR0 p ∧ vsvR0 p < 1

/-- Definitional unfolding of `IsPartialResponseRegime`. -/
theorem isPartialResponseRegime_def (p : NondimParams) :
    IsPartialResponseRegime p = (1 < vvR0 p ∧ vsvR0 p < 1) := rfl

/-- Characterization of `IsPartialResponseRegime`. -/
@[simp, grind =]
theorem isPartialResponseRegime_iff (p : NondimParams) :
    IsPartialResponseRegime p ↔ 1 < vvR0 p ∧ vsvR0 p < 1 := Iff.rfl

/-- The VSV Dominant therapeutic regime ($\mathcal{R}_0^1 < 1$ and $1 < \mathcal{R}_0^2$), in which
VSV replicates sustainably while VV remains subthreshold. -/
@[expose]
def IsVSVDominantRegime (p : NondimParams) : Prop :=
  vvR0 p < 1 ∧ 1 < vsvR0 p

/-- Definitional unfolding of `IsVSVDominantRegime`. -/
theorem isVSVDominantRegime_def (p : NondimParams) :
    IsVSVDominantRegime p = (vvR0 p < 1 ∧ 1 < vsvR0 p) := rfl

/-- Characterization of `IsVSVDominantRegime`. -/
@[simp, grind =]
theorem isVSVDominantRegime_iff (p : NondimParams) :
    IsVSVDominantRegime p ↔ vvR0 p < 1 ∧ 1 < vsvR0 p := Iff.rfl

/-- The Strong Synergy therapeutic regime ($1 < \mathcal{R}_0^1$ and $1 < \mathcal{R}_0^2$), in
which both VV and VSV independently exceed the critical replication threshold and cooperate via the
B18R-$\mathrm{IFN}$-$\alpha$ ping-pong mechanism. -/
@[expose]
def IsStrongSynergyRegime (p : NondimParams) : Prop :=
  1 < vvR0 p ∧ 1 < vsvR0 p

/-- Definitional unfolding of `IsStrongSynergyRegime`. -/
theorem isStrongSynergyRegime_def (p : NondimParams) :
    IsStrongSynergyRegime p = (1 < vvR0 p ∧ 1 < vsvR0 p) := rfl

/-- Characterization of `IsStrongSynergyRegime`. -/
@[simp, grind =]
theorem isStrongSynergyRegime_iff (p : NondimParams) :
    IsStrongSynergyRegime p ↔ 1 < vvR0 p ∧ 1 < vsvR0 p := Iff.rfl

/-- Characterization of the Treatment Failure regime in terms of critical burst sizes:
$b_1 < b_1^{\mathrm{critical}}$ and $b_2 < b_2^{\mathrm{critical}}$. -/
theorem isTreatmentFailureRegime_iff_criticalBurstSizes {p : NondimParams}
    (hp : p.IsPositive) :
    IsTreatmentFailureRegime p ↔
      p.b₁ < vvCriticalBurstSize p ∧ p.b₂ < vsvCriticalBurstSize p := by
  rw [isTreatmentFailureRegime_iff, vvR0_lt_one_iff_vvCriticalBurstSize hp,
    vsvR0_lt_one_iff_vsvCriticalBurstSize hp]

/-- Characterization of the Partial Response regime in terms of critical burst sizes:
$b_1^{\mathrm{critical}} < b_1$ and $b_2 < b_2^{\mathrm{critical}}$. -/
theorem isPartialResponseRegime_iff_criticalBurstSizes {p : NondimParams}
    (hp : p.IsPositive) :
    IsPartialResponseRegime p ↔
      vvCriticalBurstSize p < p.b₁ ∧ p.b₂ < vsvCriticalBurstSize p := by
  rw [isPartialResponseRegime_iff, one_lt_vvR0_iff_vvCriticalBurstSize hp,
    vsvR0_lt_one_iff_vsvCriticalBurstSize hp]

/-- Characterization of the VSV Dominant regime in terms of critical burst sizes:
$b_1 < b_1^{\mathrm{critical}}$ and $b_2^{\mathrm{critical}} < b_2$. -/
theorem isVSVDominantRegime_iff_criticalBurstSizes {p : NondimParams}
    (hp : p.IsPositive) :
    IsVSVDominantRegime p ↔
      p.b₁ < vvCriticalBurstSize p ∧ vsvCriticalBurstSize p < p.b₂ := by
  rw [isVSVDominantRegime_iff, vvR0_lt_one_iff_vvCriticalBurstSize hp,
    one_lt_vsvR0_iff_vsvCriticalBurstSize hp]

/-- Characterization of the Strong Synergy regime in terms of critical burst sizes:
$b_1^{\mathrm{critical}} < b_1$ and $b_2^{\mathrm{critical}} < b_2$. -/
theorem isStrongSynergyRegime_iff_criticalBurstSizes {p : NondimParams}
    (hp : p.IsPositive) :
    IsStrongSynergyRegime p ↔
      vvCriticalBurstSize p < p.b₁ ∧ vsvCriticalBurstSize p < p.b₂ := by
  rw [isStrongSynergyRegime_iff, one_lt_vvR0_iff_vvCriticalBurstSize hp,
    one_lt_vsvR0_iff_vsvCriticalBurstSize hp]

/-- Mutual exclusivity of the Treatment Failure and Partial Response regimes. -/
theorem not_isPartialResponseRegime_of_isTreatmentFailureRegime {p : NondimParams}
    (h : IsTreatmentFailureRegime p) : ¬ IsPartialResponseRegime p := by
  intro h2
  linarith [h.1, h2.1]

/-- Mutual exclusivity of the Treatment Failure and VSV Dominant regimes. -/
theorem not_isVSVDominantRegime_of_isTreatmentFailureRegime {p : NondimParams}
    (h : IsTreatmentFailureRegime p) : ¬ IsVSVDominantRegime p := by
  intro h2
  linarith [h.2, h2.2]

/-- Mutual exclusivity of the Treatment Failure and Strong Synergy regimes. -/
theorem not_isStrongSynergyRegime_of_isTreatmentFailureRegime {p : NondimParams}
    (h : IsTreatmentFailureRegime p) : ¬ IsStrongSynergyRegime p := by
  intro h2
  linarith [h.1, h2.1]

/-- Mutual exclusivity of the Partial Response and VSV Dominant regimes. -/
theorem not_isVSVDominantRegime_of_isPartialResponseRegime {p : NondimParams}
    (h : IsPartialResponseRegime p) : ¬ IsVSVDominantRegime p := by
  intro h2
  linarith [h.1, h2.1]

/-- Mutual exclusivity of the Partial Response and Strong Synergy regimes. -/
theorem not_isStrongSynergyRegime_of_isPartialResponseRegime {p : NondimParams}
    (h : IsPartialResponseRegime p) : ¬ IsStrongSynergyRegime p := by
  intro h2
  linarith [h.2, h2.2]

/-- Mutual exclusivity of the VSV Dominant and Strong Synergy regimes. -/
theorem not_isStrongSynergyRegime_of_isVSVDominantRegime {p : NondimParams}
    (h : IsVSVDominantRegime p) : ¬ IsStrongSynergyRegime p := by
  intro h2
  linarith [h.1, h2.1]

/-- Away from the critical threshold lines $\mathcal{R}_0^1 = 1$ and $\mathcal{R}_0^2 = 1$, every
parameter set belongs to one of the four therapeutic regimes. -/
theorem regime_trichotomy (p : NondimParams) (h₁ : vvR0 p ≠ 1) (h₂ : vsvR0 p ≠ 1) :
    IsTreatmentFailureRegime p ∨ IsPartialResponseRegime p ∨
      IsVSVDominantRegime p ∨ IsStrongSynergyRegime p := by
  rcases lt_or_gt_of_ne h₁ with h1lt | h1gt <;> rcases lt_or_gt_of_ne h₂ with h2lt | h2gt
  · exact Or.inl ⟨h1lt, h2lt⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h1lt, h2gt⟩))
  · exact Or.inr (Or.inl ⟨h1gt, h2lt⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨h1gt, h2gt⟩))

/-- The calibrated baseline dimensionless parameter set `baselineNondimParams` lies in the Strong
Synergy therapeutic regime ($1 < \mathcal{R}_0^1$ and $1 < \mathcal{R}_0^2$). -/
theorem isStrongSynergyRegime_baselineNondimParams :
    IsStrongSynergyRegime baselineNondimParams :=
  baselineNondimParams_supercritical

/-- Under non-dimensionalization with $V_1^* = V_2^* = K$, the calibrated HT29 colorectal
adenocarcinoma parameter set lies in the Strong Synergy therapeutic regime. -/
theorem isStrongSynergyRegime_ht29FullParams (C₁Star : ℝ) :
    IsStrongSynergyRegime
      (ht29FullParams.toNondimParams ht29FullParams.K ht29FullParams.K C₁Star) := by
  have h := toNondimParams_supercritical_and_vv_dominates_ht29 C₁Star
  exact ⟨h.1, h.2.1⟩

/-- Under non-dimensionalization with $V_1^* = V_2^* = K$, the calibrated 4T1 mammary carcinoma
parameter set lies in the Strong Synergy therapeutic regime. -/
theorem isStrongSynergyRegime_fourT1FullParams (C₁Star : ℝ) :
    IsStrongSynergyRegime
      (fourT1FullParams.toNondimParams fourT1FullParams.K fourT1FullParams.K C₁Star) := by
  have h := toNondimParams_supercritical_and_vv_dominates_fourT1 C₁Star
  exact ⟨h.1, h.2.1⟩

end Papers.arxiv_2601_10405
