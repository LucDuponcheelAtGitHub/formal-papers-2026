module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Cotton, "Marginally Useful: An
   Information-Gap Identity in Conformal Prediction", arXiv:2608.07479 (v2),
   https://arxiv.org/abs/2608.07479. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Papers.arxiv_2608_07479.LogScoreOrthogonality

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# The Conformal Information-Gap Identity and Single-Shape Optimality

Formalizes Section 3 (The conformal information gap, Proposition 1, Equations (4) and (5),
Footnote 1, the Kelly betting-rent interpretation, and the heteroscedastic
zero-conditional-mean example) and Section 4 (closing the information gap via normalized
residuals) of Peter Cotton,
*Marginally Useful: An Information-Gap Identity in Split Conformal Prediction*
(`arXiv:2608.07479v2`):

1. **Master Regret Identity (Eq. (5))**: for a location predictor $\hat{\mu}$ with
   residual $R = Y - \hat{\mu}(X)$, oracle density $q^\star(y \mid x) = r(y - \hat{\mu}(x) \mid x)$,
   and any single-shape forecaster $y \mapsto h(y - \hat{\mu}(x))$,
   $$\mathcal{R}(h) = \mathbb{E}\!\left[\log \frac{r(R \mid X)}{h(R)}\right]
     = \mathrm{KL}(P_{X, R} \,\|\, P_X \otimes H) = I(R; X) + \mathrm{KL}(\bar{r} \,\|\, h).$$
2. **Residual-Information Gap (Proposition 1, Eq. (4))**: setting
   $h = \bar{r} = g$ (the signed conformal predictive system $\pi_x(y) = g(y - \hat{\mu}(x))$)
   eliminates $\mathrm{KL}(\bar{r} \,\|\, h)$, giving
   $$\mathbb{E}[\log q^\star(Y \mid X)] - \mathbb{E}[\log \pi_X(Y)] = I(R; X) \ge 0,$$
   and by Gibbs' inequality the signed CPS uniquely maximizes $\mathbb{E}[\log h(R)]$ among all
   single-shape forecasters; moreover, no $X$-blind recalibration can reduce the regret below
   $I(R; X)$, and no invertible $X$-blind re-leveling reduces $I(R; X)$.
3. **Symmetrized Unsigned Residual Law (Footnote 1)**: for
   $h_{\mathrm{sym}}(z) = \tfrac{1}{2}(g(z) + g(-z))$,
   $$\mathbb{E}[\log q^\star(Y \mid X)] - \mathbb{E}[\log h_{\mathrm{sym}}(R)]
     = I(R; X) + \mathrm{KL}(\bar{r} \,\|\, h_{\mathrm{sym}}),$$
   with $0 \le \mathrm{KL}(\bar{r} \,\|\, h_{\mathrm{sym}}) \le \log 2$ and equality at $0$ when
   $g$ is symmetric ($g(-z) = g(z)$).
4. **Betting Rent, Heteroscedastic Zero-Conditional-Mean Example, and Normalized Residuals**:
   expresses $I(R; X) = \mathbb{E}_X[\mathrm{KL}(r(\cdot \mid X) \,\|\, \bar{r})]$ as the Kelly
   log-wealth growth rate against $\bar{r}$, constructs a heteroscedastic zero-conditional-mean
   Gaussian mixture where $\mathbb{E}[R \mid X] = 0$ yet $0 < I(R; X) < \infty$, and proves that
   normalizing by conditional scale $\hat{\sigma}(X)$ in a location-scale family yields
   $I(R_{\mathrm{norm}}; X) = 0$.

## Main declarations

* `Papers.arxiv_2608_07479.residual`: model residual $R = Y - \hat{\mu}(X)$.
* `Papers.arxiv_2608_07479.singleShapeDensity`, `Papers.arxiv_2608_07479.oracleDensity`,
  `Papers.arxiv_2608_07479.cpsDensity`, `Papers.arxiv_2608_07479.cpsCDF`: single-shape,
  oracle, and signed conformal predictive system densities and cumulative distribution function.
* `Papers.arxiv_2608_07479.expectedLogScoreRegret`: expected log-score regret $\mathcal{R}(h)$
  relative to the oracle density $q^\star$.
* `Papers.arxiv_2608_07479.symmetrizedDensity`: symmetrized marginal residual density
  $h_{\mathrm{sym}}(z) = \frac{1}{2}(g(z) + g(-z))$.
* `Papers.arxiv_2608_07479.klDiv_joint_prod_singleShape_eq`,
  `Papers.arxiv_2608_07479.cps_minimizes_klDiv_among_singleShape`,
  `Papers.arxiv_2608_07479.klDiv_joint_prod_singleShape_eq_mutualInfo_iff`,
  `Papers.arxiv_2608_07479.blind_recalibration_data_processing`,
  `Papers.arxiv_2608_07479.blind_recalibration_no_gap_reduction`: measure-theoretic master
  identity, unique single-shape optimality of the marginal residual law, invariance under
  invertible $X$-blind re-leveling, and $X$-blind recalibration regret lower bound.
* `Papers.arxiv_2608_07479.expectedLogScoreRegret_eq_klDiv_and_mutualInfo`,
  `Papers.arxiv_2608_07479.residual_information_gap`,
  `Papers.arxiv_2608_07479.cps_maximizes_singleShape_expectedLogScore`: density-level master
  identity (Eq. (5)) and Proposition 1 (Eq. (4)).
* `Papers.arxiv_2608_07479.symmetrized_regret_eq`,
  `Papers.arxiv_2608_07479.klDiv_symmetrizedDensity_eq_zero_of_even`,
  `Papers.arxiv_2608_07479.klDiv_symmetrizedDensity_le_log_two`: Footnote 1 regret identity,
  symmetry vanishing, and one-bit ($\log 2$) bound.
* `Papers.arxiv_2608_07479.kelly_expected_betting_rent_eq_mutualInfo`: Kelly log-wealth rent
  identity $I(R; X) = \mathbb{E}_X[\mathrm{KL}(\kappa(X) \,\|\, P_R)]$.
* `Papers.arxiv_2608_07479.heteroscedasticGaussianJoint`,
  `Papers.arxiv_2608_07479.heteroscedasticGaussianJoint_condMean_zero`,
  `Papers.arxiv_2608_07479.heteroscedasticGaussianJoint_mutualInfo_pos_and_ne_top`,
  `Papers.arxiv_2608_07479.normalizedResidual_zero_mutualInfo_of_scale_family`: heteroscedastic
  zero-conditional-mean witness ($I(R; X) > 0$ despite $\mathbb{E}[R \mid X] = 0$) and gap
  closure via scale normalization.

## Source correspondence

* Proposition 1 and Eq. (4) in `marginally-useful.tex`:
  `Papers.arxiv_2608_07479.residual_information_gap`,
  `Papers.arxiv_2608_07479.cps_maximizes_singleShape_expectedLogScore`,
  `Papers.arxiv_2608_07479.cps_minimizes_klDiv_among_singleShape`,
  `Papers.arxiv_2608_07479.blind_recalibration_data_processing`,
  `Papers.arxiv_2608_07479.blind_recalibration_no_gap_reduction`.
* Eq. (5) in `marginally-useful.tex`:
  `Papers.arxiv_2608_07479.klDiv_joint_prod_singleShape_eq`,
  `Papers.arxiv_2608_07479.expectedLogScoreRegret_eq_klDiv_and_mutualInfo`.
* Footnote 1 in `marginally-useful.tex`:
  `Papers.arxiv_2608_07479.symmetrizedDensity`,
  `Papers.arxiv_2608_07479.symmetrized_regret_eq`,
  `Papers.arxiv_2608_07479.klDiv_symmetrizedDensity_eq_zero_of_even`,
  `Papers.arxiv_2608_07479.klDiv_symmetrizedDensity_le_log_two`.
* Section 3 (`A betting rent` and heteroscedastic Bayes-optimal location) in
  `marginally-useful.tex`:
  `Papers.arxiv_2608_07479.kelly_expected_betting_rent_eq_mutualInfo`,
  `Papers.arxiv_2608_07479.heteroscedasticGaussianJoint`,
  `Papers.arxiv_2608_07479.heteroscedasticGaussianJoint_condMean_zero`,
  `Papers.arxiv_2608_07479.heteroscedasticGaussianJoint_mutualInfo_pos_and_ne_top`.
* Section 4 (Discussion) in `marginally-useful.tex`:
  `Papers.arxiv_2608_07479.normalizedResidual_zero_mutualInfo_of_scale_family`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_07479

section Definitions

/-- Model residual $R(\omega) = Y(\omega) - \hat{\mu}(X(\omega))$. -/
def residual {Ω α : Type*} (μHat : α → ℝ) (X : Ω → α) (YVal : Ω → ℝ) (ω : Ω) : ℝ :=
  YVal ω - μHat (X ω)

theorem residual_def {Ω α : Type*} (μHat : α → ℝ) (X : Ω → α) (YVal : Ω → ℝ) :
    residual μHat X YVal = fun ω ↦ YVal ω - μHat (X ω) := by
  delta residual
  rfl

@[simp]
theorem residual_apply {Ω α : Type*} (μHat : α → ℝ) (X : Ω → α) (YVal : Ω → ℝ) (ω : Ω) :
    residual μHat X YVal ω = YVal ω - μHat (X ω) := by
  delta residual
  rfl

/-- Single-shape predictive density $y \mapsto h(y - \hat{\mu}(x))$ induced by a residual
density $h : \mathbb{R} \to \mathbb{R}$. -/
def singleShapeDensity {α : Type*} (μHat : α → ℝ) (h : ℝ → ℝ) (x : α) (y : ℝ) : ℝ :=
  h (y - μHat x)

theorem singleShapeDensity_def {α : Type*} (μHat : α → ℝ) (h : ℝ → ℝ) :
    singleShapeDensity μHat h = fun x y ↦ h (y - μHat x) := by
  delta singleShapeDensity
  rfl

@[simp]
theorem singleShapeDensity_apply {α : Type*} (μHat : α → ℝ) (h : ℝ → ℝ) (x : α) (y : ℝ) :
    singleShapeDensity μHat h x y = h (y - μHat x) := by
  delta singleShapeDensity
  rfl

/-- Oracle conditional predictive density $q^\star(y \mid x) = r(y - \hat{\mu}(x) \mid x)$
determined by the true conditional residual density $r(\cdot \mid x)$. -/
def oracleDensity {α : Type*} (μHat : α → ℝ) (rCond : α → ℝ → ℝ) (x : α) (y : ℝ) : ℝ :=
  rCond x (y - μHat x)

theorem oracleDensity_def {α : Type*} (μHat : α → ℝ) (rCond : α → ℝ → ℝ) :
    oracleDensity μHat rCond = fun x y ↦ rCond x (y - μHat x) := by
  delta oracleDensity
  rfl

@[simp]
theorem oracleDensity_apply {α : Type*} (μHat : α → ℝ) (rCond : α → ℝ → ℝ) (x : α) (y : ℝ) :
    oracleDensity μHat rCond x y = rCond x (y - μHat x) := by
  delta oracleDensity
  rfl

/-- Large-calibration-limit signed conformal predictive system (CPS) density
$\pi_x(y) = g(y - \hat{\mu}(x))$ where $g = \bar{r}$ is the marginal signed-residual density. -/
def cpsDensity {α : Type*} (μHat : α → ℝ) (g : ℝ → ℝ) (x : α) (y : ℝ) : ℝ :=
  g (y - μHat x)

theorem cpsDensity_def {α : Type*} (μHat : α → ℝ) (g : ℝ → ℝ) :
    cpsDensity μHat g = fun x y ↦ g (y - μHat x) := by
  delta cpsDensity
  rfl

@[simp]
theorem cpsDensity_apply {α : Type*} (μHat : α → ℝ) (g : ℝ → ℝ) (x : α) (y : ℝ) :
    cpsDensity μHat g x y = g (y - μHat x) := by
  delta cpsDensity
  rfl

theorem cpsDensity_eq_singleShapeDensity {α : Type*} (μHat : α → ℝ) (g : ℝ → ℝ) :
    cpsDensity μHat g = singleShapeDensity μHat g := by
  ext x y
  simp

/-- Large-calibration-limit signed conformal predictive system CDF
$\Pi_x(y) = G(y - \hat{\mu}(x)) = \int_{(-\infty, y - \hat{\mu}(x)]} g(z)\,dz$. -/
noncomputable def cpsCDF {α : Type*} (μHat : α → ℝ) (g : ℝ → ℝ) (x : α) (y : ℝ) : ℝ :=
  ∫ z in Iic (y - μHat x), g z

theorem cpsCDF_def {α : Type*} (μHat : α → ℝ) (g : ℝ → ℝ) (x : α) (y : ℝ) :
    cpsCDF μHat g x y = ∫ z in Iic (y - μHat x), g z := by
  delta cpsCDF
  rfl

/-- Expected logarithmic-score regret $\mathcal{R}(h) =
\mathbb{E}\!\left[\log \frac{q^\star(Y \mid X)}{h(Y - \hat{\mu}(X))}\right]$ of a single-shape
forecaster $h$ relative to the oracle density $q^\star$. -/
noncomputable def expectedLogScoreRegret {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μHat : α → ℝ) (X : Ω → α) (YVal : Ω → ℝ) (rCond : α → ℝ → ℝ) (h : ℝ → ℝ) : ℝ :=
  ∫ ω, Real.log
    (oracleDensity μHat rCond (X ω) (YVal ω) / singleShapeDensity μHat h (X ω) (YVal ω)) ∂P

theorem expectedLogScoreRegret_def {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μHat : α → ℝ) (X : Ω → α) (YVal : Ω → ℝ) (rCond : α → ℝ → ℝ) (h : ℝ → ℝ) :
    expectedLogScoreRegret P μHat X YVal rCond h =
      ∫ ω, Real.log
        (oracleDensity μHat rCond (X ω) (YVal ω) /
          singleShapeDensity μHat h (X ω) (YVal ω)) ∂P := by
  delta expectedLogScoreRegret
  rfl

/-- Symmetrized marginal residual density $h_{\mathrm{sym}}(z) = \frac{1}{2}(g(z) + g(-z))$
associated with reading unsigned absolute-residual intervals as a predictive distribution. -/
noncomputable def symmetrizedDensity (g : ℝ → ℝ) (z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (g z + g (-z))

theorem symmetrizedDensity_def (g : ℝ → ℝ) :
    symmetrizedDensity g = fun z ↦ (1 / 2 : ℝ) * (g z + g (-z)) := by
  delta symmetrizedDensity
  rfl

@[simp]
theorem symmetrizedDensity_apply (g : ℝ → ℝ) (z : ℝ) :
    symmetrizedDensity g z = (1 / 2 : ℝ) * (g z + g (-z)) := by
  delta symmetrizedDensity
  rfl

end Definitions

section MeasureTheoreticGap

/-- **Measure-theoretic master regret decomposition (Eq. (5))**: for any joint
probability law $P_{X, R}$ of $(X, R)$ and any single-shape residual probability measure $H$ on
$\mathbb{R}$,
$$\mathrm{KL}(P_{X, R} \,\|\, P_X \otimes H) = I(R; X) + \mathrm{KL}(P_R \,\|\, H).$$ -/
theorem klDiv_joint_prod_singleShape_eq {α : Type*} [MeasurableSpace α]
    (P_XR : Measure (α × ℝ)) (H : Measure ℝ)
    [IsProbabilityMeasure P_XR] [IsProbabilityMeasure H] :
    InformationTheory.klDiv P_XR (P_XR.fst.prod H) =
      InformationTheory.mutualInfo P_XR + InformationTheory.klDiv P_XR.snd H :=
  InformationTheory.klDiv_fst_prod_eq_mutualInfo_add P_XR H

/-- **Single-shape optimality of the marginal residual law (Proposition 1)**:
among all single-shape probability laws $H$ on $\mathbb{R}$,
$$I(R; X) \le \mathrm{KL}(P_{X, R} \,\|\, P_X \otimes H).$$ -/
theorem cps_minimizes_klDiv_among_singleShape {α : Type*} [MeasurableSpace α]
    (P_XR : Measure (α × ℝ)) (H : Measure ℝ)
    [IsProbabilityMeasure P_XR] [IsProbabilityMeasure H] :
    InformationTheory.mutualInfo P_XR ≤ InformationTheory.klDiv P_XR (P_XR.fst.prod H) :=
  InformationTheory.mutualInfo_le_klDiv_fst_prod P_XR H

/-- Uniqueness of the signed CPS marginal residual law $P_R$ as the single-shape minimizer when
$I(R; X) < \infty$. -/
theorem klDiv_joint_prod_singleShape_eq_mutualInfo_iff {α : Type*} [MeasurableSpace α]
    {P_XR : Measure (α × ℝ)} {H : Measure ℝ}
    [IsProbabilityMeasure P_XR] [IsProbabilityMeasure H]
    (hfin : InformationTheory.mutualInfo P_XR ≠ ∞) :
    InformationTheory.klDiv P_XR (P_XR.fst.prod H) = InformationTheory.mutualInfo P_XR ↔
      H = P_XR.snd :=
  InformationTheory.klDiv_fst_prod_eq_mutualInfo_iff hfin

/-- **Invertible $X$-blind re-leveling preserves mutual information**: for any bimeasurable map
$e : \mathbb{R} \simeq_m \mathbb{R}$ applied solely to the residual $R$ without observing $X$,
two-sided data processing yields $I(X; e(R)) = I(X; R)$, so no invertible $X$-blind re-leveling
can reduce $I(R; X)$. -/
theorem blind_recalibration_data_processing {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {R : Ω → ℝ}
    (e : ℝ ≃ᵐ ℝ) (hX : Measurable X) (hR : Measurable R) :
    InformationTheory.mutualInfoRV X (e ∘ R) P = InformationTheory.mutualInfoRV X R P := by
  refine le_antisymm ?_ ?_
  · simpa [Function.id_comp] using
      InformationTheory.mutualInfoRV_comp_le hX.aemeasurable hR.aemeasurable measurable_id
        e.measurable
  · have hcomp : R = e.symm ∘ (e ∘ R) := by
      ext ω
      simp
    conv_lhs => rw [hcomp]
    simpa [Function.id_comp] using
      InformationTheory.mutualInfoRV_comp_le hX.aemeasurable (e.measurable.comp hR).aemeasurable
        measurable_id e.symm.measurable

/-- **No $X$-blind recalibration reduces the regret below $I(R; X)$**: applying any measurable
$X$-blind transformation $T : \mathbb{R} \to \mathbb{R}$ to a single-shape predictive residual law
$H_0$ yields a single-shape law $T_* H_0$ whose KL regret still satisfies
$$I(R; X) \le \mathrm{KL}(P_{X, R} \,\|\, P_X \otimes T_* H_0).$$ -/
theorem blind_recalibration_no_gap_reduction {α : Type*} [MeasurableSpace α]
    (P_XR : Measure (α × ℝ)) (H₀ : Measure ℝ) [IsProbabilityMeasure P_XR]
    [IsProbabilityMeasure H₀] {T : ℝ → ℝ} (hT : Measurable T) :
    InformationTheory.mutualInfo P_XR ≤
      InformationTheory.klDiv P_XR (P_XR.fst.prod (H₀.map T)) := by
  have : IsProbabilityMeasure (H₀.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  exact cps_minimizes_klDiv_among_singleShape P_XR (H₀.map T)

/-- **Kelly betting-rent identity**: when $P_{X, R} = P_X \otimesₘ \kappa$ is given by a Markov
kernel $\kappa(x) = r(\cdot \mid x)$, the expected relative entropy
$\mathbb{E}_X[\mathrm{KL}(\kappa(X) \,\|\, P_R)]$ (the oracle gambler's expected log-wealth
growth rate per round against odds set by $\bar{r}$) equals $I(R; X)$. -/
theorem kelly_expected_betting_rent_eq_mutualInfo {α : Type*} [MeasurableSpace α]
    (P_X : Measure α) (κ : Kernel α ℝ) [IsProbabilityMeasure P_X] [IsMarkovKernel κ] :
    (∫⁻ x, InformationTheory.klDiv (κ x) (P_X ⊗ₘ κ).snd ∂P_X) =
      InformationTheory.mutualInfo (P_X ⊗ₘ κ) := by
  have hfst : (P_X ⊗ₘ κ).fst = P_X := Measure.fst_compProd P_X κ
  have hprod : P_X.prod (P_X ⊗ₘ κ).snd = P_X ⊗ₘ Kernel.const α (P_X ⊗ₘ κ).snd :=
    Measure.compProd_const.symm
  rw [InformationTheory.mutualInfo_def, hfst, hprod,
    TauCeti.klDiv_compProd_eq_add_lintegral, InformationTheory.klDiv_self, zero_add]
  simp only [Kernel.const_apply]

end MeasureTheoreticGap

section DensityGapAndProposition

/-- **Log-score decomposition of regret**: when both $\log q^\star(Y \mid X)$ and
$\log h(Y - \hat{\mu}(X))$ are $P$-integrable and positive $P$-a.e.,
$$\mathcal{R}(h) = \mathbb{E}[\log q^\star(Y \mid X)] - \mathbb{E}[\log h(Y - \hat{\mu}(X))].$$ -/
theorem expectedLogScoreRegret_eq_sub {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μHat : α → ℝ} {X : Ω → α} {YVal : Ω → ℝ} {rCond : α → ℝ → ℝ} {h : ℝ → ℝ}
    (hq_pos : ∀ᵐ ω ∂P, 0 < oracleDensity μHat rCond (X ω) (YVal ω))
    (hh_pos : ∀ᵐ ω ∂P, 0 < singleShapeDensity μHat h (X ω) (YVal ω))
    (hq_int : Integrable (fun ω ↦ Real.log (oracleDensity μHat rCond (X ω) (YVal ω))) P)
    (hh_int : Integrable (fun ω ↦ Real.log (singleShapeDensity μHat h (X ω) (YVal ω))) P) :
    expectedLogScoreRegret P μHat X YVal rCond h =
      expectedLogScore P X YVal (oracleDensity μHat rCond) -
        expectedLogScore P X YVal (singleShapeDensity μHat h) := by
  rw [expectedLogScoreRegret_def, expectedLogScore_def, expectedLogScore_def,
    ← integral_sub hq_int hh_int]
  refine integral_congr_ae ?_
  filter_upwards [hq_pos, hh_pos] with ω hq hh
  exact Real.log_div hq.ne' hh.ne'

/-- **Density-level Master Regret Identity (Eq. (5))**: when $(X, R)$ with
$R = Y - \hat{\mu}(X)$ has joint law $P_{X, R}$ with log-likelihood ratio against $P_X \otimes H$
equal $P_{X, R}$-a.e. to $(x, \rho) \mapsto \log(r(\rho \mid x) / h(\rho))$, the expected
log-score regret satisfies
$$\mathcal{R}(h) = \big(\mathrm{KL}(P_{X, R} \,\|\, P_X \otimes H)\big).\mathrm{toReal}
  = \big(I(R; X)\big).\mathrm{toReal} + \big(\mathrm{KL}(P_R \,\|\, H)\big).\mathrm{toReal}.$$ -/
theorem expectedLogScoreRegret_eq_klDiv_and_mutualInfo {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {μHat : α → ℝ} {X : Ω → α} {YVal : Ω → ℝ} (hX : Measurable X) (hY : Measurable YVal)
    (hμ : Measurable μHat) {rCond : α → ℝ → ℝ} {h : ℝ → ℝ}
    {H : Measure ℝ} [IsProbabilityMeasure H]
    (hac : P.map (fun ω ↦ (X ω, residual μHat X YVal ω)) ≪
      (P.map (fun ω ↦ (X ω, residual μHat X YVal ω))).fst.prod H)
    (hint : Integrable
      (llr (P.map (fun ω ↦ (X ω, residual μHat X YVal ω)))
        ((P.map (fun ω ↦ (X ω, residual μHat X YVal ω))).fst.prod H))
      (P.map (fun ω ↦ (X ω, residual μHat X YVal ω))))
    (hfin_mi : InformationTheory.mutualInfo (P.map (fun ω ↦ (X ω, residual μHat X YVal ω))) ≠ ∞)
    (hfin_kl : InformationTheory.klDiv (P.map (fun ω ↦ (X ω, residual μHat X YVal ω))).snd H ≠ ∞)
    (hllr : ∀ᵐ p ∂(P.map (fun ω ↦ (X ω, residual μHat X YVal ω))),
      llr (P.map (fun ω ↦ (X ω, residual μHat X YVal ω)))
        ((P.map (fun ω ↦ (X ω, residual μHat X YVal ω))).fst.prod H) p =
        Real.log (rCond p.1 p.2 / h p.2)) :
    expectedLogScoreRegret P μHat X YVal rCond h =
      (InformationTheory.mutualInfo (P.map (fun ω ↦ (X ω, residual μHat X YVal ω)))).toReal +
        (InformationTheory.klDiv
          (P.map (fun ω ↦ (X ω, residual μHat X YVal ω))).snd H).toReal := by
  let R := residual μHat X YVal
  have hR : Measurable R := hY.sub (hμ.comp hX)
  have hXR : Measurable (fun ω ↦ (X ω, R ω)) := hX.prodMk hR
  let P_XR := P.map (fun ω ↦ (X ω, R ω))
  have h_ae_ω : ∀ᵐ ω ∂P,
      Real.log (oracleDensity μHat rCond (X ω) (YVal ω) /
        singleShapeDensity μHat h (X ω) (YVal ω)) =
      llr P_XR (P_XR.fst.prod H) (X ω, R ω) := by
    filter_upwards [ae_of_ae_map hXR.aemeasurable hllr] with ω hω
    simp only [oracleDensity_apply, singleShapeDensity_apply, R, residual_apply] at hω ⊢
    exact hω.symm
  have h_int_eq : expectedLogScoreRegret P μHat X YVal rCond h =
      ∫ p, llr P_XR (P_XR.fst.prod H) p ∂P_XR := by
    rw [expectedLogScoreRegret_def, integral_congr_ae h_ae_ω,
      integral_map hXR.aemeasurable hint.aestronglyMeasurable]
  rw [h_int_eq, ← InformationTheory.toReal_klDiv_of_measure_eq hac (by simp),
    klDiv_joint_prod_singleShape_eq P_XR H, ENNReal.toReal_add hfin_mi hfin_kl]

/-- **Proposition 1 (Eq. (4) — The residual-information gap)**:
for the large-calibration-limit signed conformal predictive system $\pi_x(y) = g(y - \hat{\mu}(x))$
with $g = \bar{r}$ the marginal residual density,
$$\mathbb{E}[\log q^\star(Y \mid X)] - \mathbb{E}[\log \pi_X(Y)] = I(R; X) \ge 0.$$ -/
theorem residual_information_gap {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μHat : α → ℝ} {X : Ω → α} {YVal : Ω → ℝ} (hX : Measurable X) (hY : Measurable YVal)
    (hμ : Measurable μHat) {rCond : α → ℝ → ℝ} {g : ℝ → ℝ}
    (hac : P.map (fun ω ↦ (X ω, residual μHat X YVal ω)) ≪
      (P.map (fun ω ↦ (X ω, residual μHat X YVal ω))).fst.prod
        (P.map (fun ω ↦ (X ω, residual μHat X YVal ω))).snd)
    (hint : Integrable
      (llr (P.map (fun ω ↦ (X ω, residual μHat X YVal ω)))
        ((P.map (fun ω ↦ (X ω, residual μHat X YVal ω))).fst.prod
          (P.map (fun ω ↦ (X ω, residual μHat X YVal ω))).snd))
      (P.map (fun ω ↦ (X ω, residual μHat X YVal ω))))
    (hfin_mi : InformationTheory.mutualInfo (P.map (fun ω ↦ (X ω, residual μHat X YVal ω))) ≠ ∞)
    (hllr : ∀ᵐ p ∂(P.map (fun ω ↦ (X ω, residual μHat X YVal ω))),
      llr (P.map (fun ω ↦ (X ω, residual μHat X YVal ω)))
        ((P.map (fun ω ↦ (X ω, residual μHat X YVal ω))).fst.prod
          (P.map (fun ω ↦ (X ω, residual μHat X YVal ω))).snd) p =
        Real.log (rCond p.1 p.2 / g p.2))
    (hq_pos : ∀ᵐ ω ∂P, 0 < oracleDensity μHat rCond (X ω) (YVal ω))
    (hg_pos : ∀ᵐ ω ∂P, 0 < cpsDensity μHat g (X ω) (YVal ω))
    (hq_int : Integrable (fun ω ↦ Real.log (oracleDensity μHat rCond (X ω) (YVal ω))) P)
    (hg_int : Integrable (fun ω ↦ Real.log (cpsDensity μHat g (X ω) (YVal ω))) P) :
    expectedLogScore P X YVal (oracleDensity μHat rCond) -
      expectedLogScore P X YVal (cpsDensity μHat g) =
      (InformationTheory.mutualInfo (P.map (fun ω ↦ (X ω, residual μHat X YVal ω)))).toReal := by
  let P_XR := P.map (fun ω ↦ (X ω, residual μHat X YVal ω))
  have h1 := expectedLogScoreRegret_eq_klDiv_and_mutualInfo (H := P_XR.snd)
    hX hY hμ hac hint hfin_mi (by simp [P_XR, InformationTheory.klDiv_self]) hllr
  rw [InformationTheory.klDiv_self, ENNReal.toReal_zero, add_zero] at h1
  have h2 := expectedLogScoreRegret_eq_sub hq_pos
    (by simpa [cpsDensity_eq_singleShapeDensity] using hg_pos) hq_int
    (by simpa [cpsDensity_eq_singleShapeDensity] using hg_int)
  rw [← cpsDensity_eq_singleShapeDensity] at h2
  linarith

/-- **Single-shape expected log-score optimality of the signed CPS**: for every single-shape
forecaster $y \mapsto h(y - \hat{\mu}(x))$ satisfying the regularity assumptions,
$$\mathbb{E}[\log h(R)] \le \mathbb{E}[\log \bar{r}(R)].$$ -/
theorem cps_maximizes_singleShape_expectedLogScore {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {μHat : α → ℝ} {X : Ω → α} {YVal : Ω → ℝ} (hX : Measurable X) (hY : Measurable YVal)
    (hμ : Measurable μHat) {rCond : α → ℝ → ℝ} {g h : ℝ → ℝ}
    {H : Measure ℝ} [IsProbabilityMeasure H]
    (hac_g : P.map (fun ω ↦ (X ω, residual μHat X YVal ω)) ≪
      (P.map (fun ω ↦ (X ω, residual μHat X YVal ω))).fst.prod
        (P.map (fun ω ↦ (X ω, residual μHat X YVal ω))).snd)
    (hint_g : Integrable
      (llr (P.map (fun ω ↦ (X ω, residual μHat X YVal ω)))
        ((P.map (fun ω ↦ (X ω, residual μHat X YVal ω))).fst.prod
          (P.map (fun ω ↦ (X ω, residual μHat X YVal ω))).snd))
      (P.map (fun ω ↦ (X ω, residual μHat X YVal ω))))
    (hllr_g : ∀ᵐ p ∂(P.map (fun ω ↦ (X ω, residual μHat X YVal ω))),
      llr (P.map (fun ω ↦ (X ω, residual μHat X YVal ω)))
        ((P.map (fun ω ↦ (X ω, residual μHat X YVal ω))).fst.prod
          (P.map (fun ω ↦ (X ω, residual μHat X YVal ω))).snd) p =
        Real.log (rCond p.1 p.2 / g p.2))
    (hac_h : P.map (fun ω ↦ (X ω, residual μHat X YVal ω)) ≪
      (P.map (fun ω ↦ (X ω, residual μHat X YVal ω))).fst.prod H)
    (hint_h : Integrable
      (llr (P.map (fun ω ↦ (X ω, residual μHat X YVal ω)))
        ((P.map (fun ω ↦ (X ω, residual μHat X YVal ω))).fst.prod H))
      (P.map (fun ω ↦ (X ω, residual μHat X YVal ω))))
    (hfin_mi : InformationTheory.mutualInfo (P.map (fun ω ↦ (X ω, residual μHat X YVal ω))) ≠ ∞)
    (hfin_kl : InformationTheory.klDiv (P.map (fun ω ↦ (X ω, residual μHat X YVal ω))).snd H ≠ ∞)
    (hllr_h : ∀ᵐ p ∂(P.map (fun ω ↦ (X ω, residual μHat X YVal ω))),
      llr (P.map (fun ω ↦ (X ω, residual μHat X YVal ω)))
        ((P.map (fun ω ↦ (X ω, residual μHat X YVal ω))).fst.prod H) p =
        Real.log (rCond p.1 p.2 / h p.2))
    (hq_pos : ∀ᵐ ω ∂P, 0 < oracleDensity μHat rCond (X ω) (YVal ω))
    (hg_pos : ∀ᵐ ω ∂P, 0 < cpsDensity μHat g (X ω) (YVal ω))
    (hh_pos : ∀ᵐ ω ∂P, 0 < singleShapeDensity μHat h (X ω) (YVal ω))
    (hq_int : Integrable (fun ω ↦ Real.log (oracleDensity μHat rCond (X ω) (YVal ω))) P)
    (hg_int : Integrable (fun ω ↦ Real.log (cpsDensity μHat g (X ω) (YVal ω))) P)
    (hh_int : Integrable (fun ω ↦ Real.log (singleShapeDensity μHat h (X ω) (YVal ω))) P) :
    expectedLogScore P X YVal (singleShapeDensity μHat h) ≤
      expectedLogScore P X YVal (cpsDensity μHat g) := by
  have hgap := residual_information_gap hX hY hμ hac_g hint_g hfin_mi hllr_g hq_pos hg_pos
    hq_int hg_int
  have hmaster := expectedLogScoreRegret_eq_klDiv_and_mutualInfo hX hY hμ hac_h hint_h
    hfin_mi hfin_kl hllr_h
  have hsub := expectedLogScoreRegret_eq_sub hq_pos hh_pos hq_int hh_int
  have hnonneg : 0 ≤ (InformationTheory.klDiv
      (P.map (fun ω ↦ (X ω, residual μHat X YVal ω))).snd H).toReal := ENNReal.toReal_nonneg
  linarith

end DensityGapAndProposition

section SymmetrizedUnsignedSystem

/-- Nonnegativity of the symmetrized residual density $h_{\mathrm{sym}}(z) =
\frac{1}{2}(g(z) + g(-z))$. -/
theorem symmetrizedDensity_nonneg {g : ℝ → ℝ} (hg : ∀ z, 0 ≤ g z) (z : ℝ) :
    0 ≤ symmetrizedDensity g z := by
  rw [symmetrizedDensity_apply]
  have h1 := hg z
  have h2 := hg (-z)
  positivity

/-- Pointwise lower bound $\frac{1}{2} g(z) \le h_{\mathrm{sym}}(z)$ for nonnegative $g$. -/
theorem half_le_symmetrizedDensity {g : ℝ → ℝ} (hg : ∀ z, 0 ≤ g z) (z : ℝ) :
    (1 / 2 : ℝ) * g z ≤ symmetrizedDensity g z := by
  rw [symmetrizedDensity_apply]
  linarith [hg (-z)]

/-- When $g$ is symmetric ($g(-z) = g(z)$), the symmetrized density coincides with $g$. -/
theorem symmetrizedDensity_eq_self_of_even {g : ℝ → ℝ} (heven : ∀ z, g (-z) = g z) :
    symmetrizedDensity g = g := by
  ext z
  rw [symmetrizedDensity_apply, heven z]
  ring

/-- When $g$ is integrable on $\mathbb{R}$ with $\int g = 1$, the symmetrized density
$h_{\mathrm{sym}}(z) = \frac{1}{2}(g(z) + g(-z))$ is integrable with $\int h_{\mathrm{sym}} = 1$.
-/
theorem integral_symmetrizedDensity_eq_one {g : ℝ → ℝ} (hg_int : Integrable g volume)
    (hg_one : ∫ z, g z = 1) :
    Integrable (symmetrizedDensity g) volume ∧ ∫ z, symmetrizedDensity g z = 1 := by
  have hg_neg : Integrable (fun z ↦ g (-z)) volume := hg_int.comp_neg
  have hsum_int : Integrable (symmetrizedDensity g) volume := by
    rw [symmetrizedDensity_def]
    exact (hg_int.add hg_neg).const_mul (1 / 2 : ℝ)
  refine ⟨hsum_int, ?_⟩
  rw [symmetrizedDensity_def, integral_const_mul, integral_add hg_int hg_neg,
    integral_neg_eq_self g, hg_one]
  ring

/-- **Footnote 1 (symmetry case)**: when the residual density $g$ is symmetric ($g(-z) = g(z)$),
the extra divergence term $\mathrm{KL}(\bar{r} \,\|\, h_{\mathrm{sym}})$ vanishes. -/
theorem klDiv_symmetrizedDensity_eq_zero_of_even {g : ℝ → ℝ} (heven : ∀ z, g (-z) = g z) :
    InformationTheory.klDiv
      (volume.withDensity (fun z ↦ ENNReal.ofReal (g z)))
      (volume.withDensity (fun z ↦ ENNReal.ofReal (symmetrizedDensity g z))) = 0 := by
  rw [symmetrizedDensity_eq_self_of_even heven]
  exact InformationTheory.klDiv_self _

/-- **Footnote 1 (regret of the symmetrized unsigned system)**: applying Eq. (5) to
$h_{\mathrm{sym}}(z) = \frac{1}{2}(g(z) + g(-z))$ gives
$$\mathbb{E}[\log q^\star(Y \mid X)] - \mathbb{E}[\log h_{\mathrm{sym}}(R)]
  = I(R; X) + \mathrm{KL}(P_R \,\|\, H_{\mathrm{sym}}).$$ -/
theorem symmetrized_regret_eq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μHat : α → ℝ} {X : Ω → α} {YVal : Ω → ℝ} (hX : Measurable X) (hY : Measurable YVal)
    (hμ : Measurable μHat) {rCond : α → ℝ → ℝ} {g : ℝ → ℝ}
    {H_sym : Measure ℝ} [IsProbabilityMeasure H_sym]
    (hac : P.map (fun ω ↦ (X ω, residual μHat X YVal ω)) ≪
      (P.map (fun ω ↦ (X ω, residual μHat X YVal ω))).fst.prod H_sym)
    (hint : Integrable
      (llr (P.map (fun ω ↦ (X ω, residual μHat X YVal ω)))
        ((P.map (fun ω ↦ (X ω, residual μHat X YVal ω))).fst.prod H_sym))
      (P.map (fun ω ↦ (X ω, residual μHat X YVal ω))))
    (hfin_mi : InformationTheory.mutualInfo (P.map (fun ω ↦ (X ω, residual μHat X YVal ω))) ≠ ∞)
    (hfin_kl :
      InformationTheory.klDiv (P.map (fun ω ↦ (X ω, residual μHat X YVal ω))).snd H_sym ≠ ∞)
    (hllr : ∀ᵐ p ∂(P.map (fun ω ↦ (X ω, residual μHat X YVal ω))),
      llr (P.map (fun ω ↦ (X ω, residual μHat X YVal ω)))
        ((P.map (fun ω ↦ (X ω, residual μHat X YVal ω))).fst.prod H_sym) p =
        Real.log (rCond p.1 p.2 / symmetrizedDensity g p.2))
    (hq_pos : ∀ᵐ ω ∂P, 0 < oracleDensity μHat rCond (X ω) (YVal ω))
    (hsym_pos : ∀ᵐ ω ∂P, 0 < singleShapeDensity μHat (symmetrizedDensity g) (X ω) (YVal ω))
    (hq_int : Integrable (fun ω ↦ Real.log (oracleDensity μHat rCond (X ω) (YVal ω))) P)
    (hsym_int :
      Integrable (fun ω ↦ Real.log (singleShapeDensity μHat (symmetrizedDensity g) (X ω) (YVal ω)))
        P) :
    expectedLogScore P X YVal (oracleDensity μHat rCond) -
      expectedLogScore P X YVal (singleShapeDensity μHat (symmetrizedDensity g)) =
      (InformationTheory.mutualInfo (P.map (fun ω ↦ (X ω, residual μHat X YVal ω)))).toReal +
        (InformationTheory.klDiv
          (P.map (fun ω ↦ (X ω, residual μHat X YVal ω))).snd H_sym).toReal := by
  have h1 := expectedLogScoreRegret_eq_klDiv_and_mutualInfo hX hY hμ hac hint hfin_mi hfin_kl hllr
  have h2 := expectedLogScoreRegret_eq_sub hq_pos hsym_pos hq_int hsym_int
  linarith

private lemma klFun_le_mul_log_two_add_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    InformationTheory.klFun x ≤ x * Real.log 2 + 1 - x := by
  rw [InformationTheory.klFun]
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · simp
  · have hlog : Real.log x ≤ Real.log 2 := Real.log_le_log hxpos hx2
    have hmul : x * Real.log x ≤ x * Real.log 2 := mul_le_mul_of_nonneg_left hlog hx0
    linarith

private lemma klDiv_le_log_two_of_rnDeriv_le_two {β : Type*} [MeasurableSpace β]
    {P Q : Measure β} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hac : P ≪ Q) (hrn : ∀ᵐ z ∂Q, (P.rnDeriv Q z).toReal ≤ 2) :
    InformationTheory.klDiv P Q ≤ ENNReal.ofReal (Real.log 2) ∧
      (InformationTheory.klDiv P Q).toReal ≤ Real.log 2 := by
  have hint_rn : Integrable (fun z ↦ (P.rnDeriv Q z).toReal) Q :=
    Measure.integrable_toReal_rnDeriv
  have hint_rhs : Integrable (fun z ↦ (P.rnDeriv Q z).toReal * Real.log 2 + 1 -
      (P.rnDeriv Q z).toReal) Q :=
    ((hint_rn.mul_const (Real.log 2)).add (integrable_const 1)).sub hint_rn
  have hint_lhs : Integrable (fun z ↦ InformationTheory.klFun (P.rnDeriv Q z).toReal) Q := by
    have hmeas : AEStronglyMeasurable
        (fun z ↦ InformationTheory.klFun (P.rnDeriv Q z).toReal) Q :=
      (InformationTheory.measurable_klFun.comp
        (Measure.measurable_rnDeriv P Q).ennreal_toReal).aestronglyMeasurable
    refine Integrable.mono' hint_rhs hmeas ?_
    filter_upwards [hrn] with z hz
    rw [Real.norm_of_nonneg (InformationTheory.klFun_nonneg ENNReal.toReal_nonneg)]
    exact klFun_le_mul_log_two_add_one_sub ENNReal.toReal_nonneg hz
  have hmono : (∫ z, InformationTheory.klFun (P.rnDeriv Q z).toReal ∂Q) ≤
      ∫ z, ((P.rnDeriv Q z).toReal * Real.log 2 + 1 - (P.rnDeriv Q z).toReal) ∂Q := by
    refine integral_mono_ae hint_lhs hint_rhs ?_
    filter_upwards [hrn] with z hz
    exact klFun_le_mul_log_two_add_one_sub ENNReal.toReal_nonneg hz
  have hint_one : (∫ z, (P.rnDeriv Q z).toReal ∂Q) = 1 := by
    rw [Measure.integral_toReal_rnDeriv hac, probReal_univ]
  have hrhs_eq :
      (∫ z, ((P.rnDeriv Q z).toReal * Real.log 2 + 1 - (P.rnDeriv Q z).toReal) ∂Q) =
        Real.log 2 := by
    rw [integral_sub
        (f := fun z ↦ (P.rnDeriv Q z).toReal * Real.log 2 + 1)
        (g := fun z ↦ (P.rnDeriv Q z).toReal)
        ((hint_rn.mul_const (Real.log 2)).add (integrable_const 1)) hint_rn,
      integral_add
        (f := fun z ↦ (P.rnDeriv Q z).toReal * Real.log 2)
        (g := fun _ ↦ (1 : ℝ))
        (hint_rn.mul_const (Real.log 2)) (integrable_const 1),
      integral_mul_const, integral_const, probReal_univ, one_smul, hint_one]
    ring
  have h1 : InformationTheory.klDiv P Q ≤ ENNReal.ofReal (Real.log 2) := by
    rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac,
      ← ofReal_integral_eq_lintegral_ofReal hint_lhs
        (ae_of_all _ fun _ ↦ InformationTheory.klFun_nonneg ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_le_ofReal (le_trans hmono (le_of_eq hrhs_eq))
  refine ⟨h1, ?_⟩
  have hne_top : InformationTheory.klDiv P Q ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  rw [← ENNReal.ofReal_toReal hne_top] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (Real.log_nonneg (by norm_num))).mp h1

/-- **Footnote 1 (one-bit upper bound)**: for any nonnegative integrable probability density $g$
with $\int g = 1$, discarding the residual sign costs at most $\log 2$ nats (one bit):
$$0 \le \big(\mathrm{KL}(P_R \,\|\, H_{\mathrm{sym}})\big).\mathrm{toReal} \le \log 2.$$ -/
theorem klDiv_symmetrizedDensity_le_log_two {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_nonneg : ∀ z, 0 ≤ g z) (hg_int : Integrable g volume) (hg_one : ∫ z, g z = 1) :
    let P_R := volume.withDensity (fun z ↦ ENNReal.ofReal (g z))
    let H_sym := volume.withDensity (fun z ↦ ENNReal.ofReal (symmetrizedDensity g z))
    InformationTheory.klDiv P_R H_sym ≤ ENNReal.ofReal (Real.log 2) ∧
      (InformationTheory.klDiv P_R H_sym).toReal ≤ Real.log 2 := by
  intro P_R H_sym
  obtain ⟨hsym_int, hsym_one⟩ := integral_symmetrizedDensity_eq_one hg_int hg_one
  have hsym_meas : Measurable (symmetrizedDensity g) := by
    rw [symmetrizedDensity_def]
    exact ((hg_meas.add (hg_meas.comp measurable_neg)).const_mul (1 / 2 : ℝ))
  have hP_prob : IsProbabilityMeasure P_R := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nonneg), hg_one,
      ENNReal.ofReal_one]
  have hH_prob : IsProbabilityMeasure H_sym := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hsym_int
        (ae_of_all _ (symmetrizedDensity_nonneg hg_nonneg)), hsym_one, ENNReal.ofReal_one]
  have hac : P_R ≪ H_sym := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hHs ↦ ?_
    rw [withDensity_apply _ hs] at hHs ⊢
    rw [lintegral_eq_zero_iff hsym_meas.ennreal_ofReal] at hHs
    rw [lintegral_eq_zero_iff hg_meas.ennreal_ofReal]
    filter_upwards [hHs] with z hz
    have hle : ENNReal.ofReal ((1 / 2 : ℝ) * g z) ≤ ENNReal.ofReal (symmetrizedDensity g z) :=
      ENNReal.ofReal_le_ofReal (half_le_symmetrizedDensity hg_nonneg z)
    rw [hz, Pi.zero_apply, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    exact ENNReal.ofReal_of_nonpos (by linarith)
  have hrn_prod :
      (fun z ↦ ENNReal.ofReal (symmetrizedDensity g z) * P_R.rnDeriv H_sym z) =ᵐ[volume]
        fun z ↦ ENNReal.ofReal (g z) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      (hsym_meas.ennreal_ofReal.mul (Measure.measurable_rnDeriv P_R H_sym))
      hg_meas.ennreal_ofReal fun s hs _ ↦ ?_
    have hmul_eq :
        (fun x ↦ ENNReal.ofReal (symmetrizedDensity g x) * P_R.rnDeriv H_sym x) =
          (fun x ↦ ENNReal.ofReal (symmetrizedDensity g x)) * P_R.rnDeriv H_sym := rfl
    rw [← withDensity_apply _ hs, hmul_eq, withDensity_mul _ hsym_meas.ennreal_ofReal
      (Measure.measurable_rnDeriv P_R H_sym), Measure.withDensity_rnDeriv_eq P_R H_sym hac,
      withDensity_apply _ hs]
  have hrn_le_two : ∀ᵐ z ∂H_sym, (P_R.rnDeriv H_sym z).toReal ≤ 2 := by
    rw [ae_withDensity_iff hsym_meas.ennreal_ofReal]
    filter_upwards [hrn_prod] with z hprod hpos
    have hsym_pos : 0 < symmetrizedDensity g z := ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hpos)
    have hprod_real : symmetrizedDensity g z * (P_R.rnDeriv H_sym z).toReal = g z := by
      have h1 := congrArg ENNReal.toReal hprod
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (symmetrizedDensity_nonneg hg_nonneg z),
        ENNReal.toReal_ofReal (hg_nonneg z)] at h1
      exact h1
    have hhalf := half_le_symmetrizedDensity hg_nonneg z
    have hmul_le : symmetrizedDensity g z * (P_R.rnDeriv H_sym z).toReal ≤
        symmetrizedDensity g z * 2 := by
      linarith
    exact le_of_mul_le_mul_left hmul_le hsym_pos
  exact klDiv_le_log_two_of_rnDeriv_le_two hac hrn_le_two

end SymmetrizedUnsignedSystem

section HeteroscedasticAndNormalized

/-- Concrete heteroscedastic joint distribution on `Bool × ℝ`: $X \sim \mathrm{Uniform}(\{0, 1\})$,
$Y \mid X = \mathrm{false} \sim N(0, 1)$, and $Y \mid X = \mathrm{true} \sim N(0, 4)$. -/
noncomputable def heteroscedasticGaussianJoint : Measure (Bool × ℝ) :=
  (2⁻¹ : ℝ≥0) • ((Measure.dirac false).prod (gaussianReal 0 1)) +
    (2⁻¹ : ℝ≥0) • ((Measure.dirac true).prod (gaussianReal 0 4))

theorem heteroscedasticGaussianJoint_def :
    heteroscedasticGaussianJoint =
      (2⁻¹ : ℝ≥0) • ((Measure.dirac false).prod (gaussianReal 0 1)) +
        (2⁻¹ : ℝ≥0) • ((Measure.dirac true).prod (gaussianReal 0 4)) := by
  delta heteroscedasticGaussianJoint
  rfl

scoped instance instIsProbabilityMeasureHeteroscedasticGaussianJoint :
    IsProbabilityMeasure heteroscedasticGaussianJoint := by
  refine ⟨?_⟩
  rw [heteroscedasticGaussianJoint_def]
  simp [ENNReal.inv_two_add_inv_two]

theorem heteroscedasticGaussianJoint_fst :
    heteroscedasticGaussianJoint.fst = InformationTheory.uniformBoolMeasure := by
  refine Measure.ext fun s hs ↦ ?_
  have hpre : (Prod.fst ⁻¹' s : Set (Bool × ℝ)) = s ×ˢ (Set.univ : Set ℝ) := by ext x; simp
  simp [Measure.fst, heteroscedasticGaussianJoint_def, Measure.map_apply measurable_fst hs,
    hpre, Measure.prod_prod, InformationTheory.uniformBoolMeasure_def]

theorem heteroscedasticGaussianJoint_snd :
    heteroscedasticGaussianJoint.snd =
      (2⁻¹ : ℝ≥0) • gaussianReal 0 1 + (2⁻¹ : ℝ≥0) • gaussianReal 0 4 := by
  refine Measure.ext fun s hs ↦ ?_
  have hpre : (Prod.snd ⁻¹' s : Set (Bool × ℝ)) = (Set.univ : Set Bool) ×ˢ s := by ext x; simp
  simp [Measure.snd, heteroscedasticGaussianJoint_def, Measure.map_apply measurable_snd hs,
    hpre, Measure.prod_prod]

/-- Both conditional components of `heteroscedasticGaussianJoint` have zero mean
($\mathbb{E}[Y \mid X = x] = 0$), so $\hat{\mu} \equiv 0$ is Bayes-optimal and
$\mathbb{E}[R \mid X = x] = 0$. -/
theorem heteroscedasticGaussianJoint_condMean_zero :
    (∫ y, y ∂(gaussianReal 0 1)) = 0 ∧ (∫ y, y ∂(gaussianReal 0 4)) = 0 := by
  simp [integral_id_gaussianReal]

private lemma gaussianReal_one_le_two_smul_four :
    gaussianReal 0 1 ≤ (2 : ℝ≥0) • gaussianReal 0 4 := by
  refine Measure.le_intro fun s hs _ ↦ ?_
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul, gaussianReal_apply 0 one_ne_zero s,
    gaussianReal_apply 0 (by norm_num : (4 : ℝ≥0) ≠ 0) s,
    ← lintegral_const_mul _ (measurable_gaussianPDF 0 4)]
  refine setLIntegral_mono' hs fun y _ ↦ ?_
  simp only [gaussianPDF_def, gaussianPDFReal_def, sub_zero, NNReal.coe_one, NNReal.coe_ofNat]
  have h2 : ((2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : √4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt : √(2 * Real.pi * 4) = 2 * √(2 * Real.pi * 1) := by
    rw [show 2 * Real.pi * 4 = 4 * (2 * Real.pi * 1) by ring, Real.sqrt_mul (by norm_num), h4]
  rw [hsqrt]
  have hexp : Real.exp (-y ^ 2 / (2 * 1)) ≤ Real.exp (-y ^ 2 / (2 * 4)) := by
    refine Real.exp_le_exp.mpr ?_
    have hy : 0 ≤ y ^ 2 := sq_nonneg y
    linarith
  have hpi_pos : 0 < √(2 * Real.pi * 1) := by positivity
  calc (√(2 * Real.pi * 1))⁻¹ * Real.exp (-y ^ 2 / (2 * 1))
    _ ≤ (√(2 * Real.pi * 1))⁻¹ * Real.exp (-y ^ 2 / (2 * 4)) :=
      mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hpi_pos.le)
    _ = 2 * ((2 * √(2 * Real.pi * 1))⁻¹ * Real.exp (-y ^ 2 / (2 * 4))) := by
      field_simp

/-- **Heteroscedastic zero-conditional-mean non-vacuity witness (Section 3)**:
for `heteroscedasticGaussianJoint` with Bayes-optimal predictor $\hat{\mu} \equiv 0$,
$\mathbb{E}[R \mid X] = 0$ identically, yet the conformal information gap $I(R; X)$ is strictly
positive and finite:
$$0 < I(R; X) < \infty.$$ -/
theorem heteroscedasticGaussianJoint_mutualInfo_pos_and_ne_top :
    0 < InformationTheory.mutualInfo heteroscedasticGaussianJoint ∧
      InformationTheory.mutualInfo heteroscedasticGaussianJoint ≠ ∞ := by
  refine ⟨?_, ?_⟩
  · rw [pos_iff_ne_zero, ne_eq, InformationTheory.mutualInfo_eq_zero_iff]
    intro heq
    have hmeas_eq : gaussianReal 0 1 = gaussianReal 0 4 := by
      refine Measure.ext fun s hs ↦ ?_
      have hs_eval := congrArg (fun μ : Measure (Bool × ℝ) ↦ μ ({false} ×ˢ s)) heq
      rw [heteroscedasticGaussianJoint_fst, heteroscedasticGaussianJoint_snd,
        heteroscedasticGaussianJoint_def, add_apply, smul_apply, smul_apply,
        Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
        InformationTheory.uniformBoolMeasure_singleton] at hs_eval
      simp only [Measure.dirac_apply' _ (measurableSet_singleton false), Set.mem_singleton_iff,
        Set.indicator_of_mem, Set.indicator_of_notMem, Bool.true_eq_false, not_false_eq_true,
        Pi.one_apply, one_mul, zero_mul, mul_zero, add_zero, add_apply, smul_apply,
        ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0),
        ENNReal.coe_ofNat] at hs_eval
      have h2inv : (2 : ℝ≥0∞)⁻¹ ≠ 0 := by simp
      have h2inv_top : (2 : ℝ≥0∞)⁻¹ ≠ ∞ := by simp
      have htwice : gaussianReal 0 1 s =
          (2 : ℝ≥0∞)⁻¹ * gaussianReal 0 1 s + (2 : ℝ≥0∞)⁻¹ * gaussianReal 0 4 s :=
        (ENNReal.mul_right_inj h2inv h2inv_top).mp hs_eval
      have hadd_self : (2 : ℝ≥0∞)⁻¹ * gaussianReal 0 1 s + (2 : ℝ≥0∞)⁻¹ * gaussianReal 0 1 s =
          (2 : ℝ≥0∞)⁻¹ * gaussianReal 0 1 s + (2 : ℝ≥0∞)⁻¹ * gaussianReal 0 4 s := by
        conv_lhs => rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul, htwice]
      have hne_top : (2 : ℝ≥0∞)⁻¹ * gaussianReal 0 1 s ≠ ∞ :=
        ENNReal.mul_ne_top h2inv_top (measure_ne_top _ s)
      have hmul_eq := (ENNReal.add_right_inj hne_top).mp hadd_self
      exact (ENNReal.mul_right_inj h2inv h2inv_top).mp hmul_eq
    have hv := (ProbabilityTheory.gaussianReal_ext_iff.mp hmeas_eq).2
    norm_num at hv
  · let ν₂ := gaussianReal 0 4
    have hdom : heteroscedasticGaussianJoint ≤
        (2 : ℝ≥0) • (heteroscedasticGaussianJoint.fst.prod ν₂) := by
      have h1 : (Measure.dirac false).prod (gaussianReal 0 1) ≤
          (2 : ℝ≥0) • ((Measure.dirac false).prod ν₂) := by
        refine Measure.le_intro fun A hA _ ↦ ?_
        rw [smul_apply, Measure.prod_apply hA, Measure.prod_apply hA,
          lintegral_dirac, lintegral_dirac]
        exact gaussianReal_one_le_two_smul_four (Prod.mk false ⁻¹' A)
      have h2 : (Measure.dirac true).prod (gaussianReal 0 4) ≤
          (2 : ℝ≥0) • ((Measure.dirac true).prod ν₂) := by
        refine Measure.le_intro fun A _ _ ↦ ?_
        rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
        exact le_mul_of_one_le_left bot_le (by norm_num)
      refine Measure.le_intro fun A hA _ ↦ ?_
      rw [heteroscedasticGaussianJoint_fst, InformationTheory.uniformBoolMeasure_def,
        heteroscedasticGaussianJoint_def, add_apply, smul_apply, smul_apply,
        Measure.add_prod, smul_apply, add_apply]
      have h1A := h1 A
      have h2A := h2 A
      rw [smul_apply] at h1A h2A
      have hsmul0 : (((2⁻¹ : ℝ≥0) • Measure.dirac false).prod ν₂) A =
          (2⁻¹ : ℝ≥0) • ((Measure.dirac false).prod ν₂ A) := by
        rw [Measure.prod_apply hA, lintegral_smul_measure, ← Measure.prod_apply hA]
      have hsmul1 : (((2⁻¹ : ℝ≥0) • Measure.dirac true).prod ν₂) A =
          (2⁻¹ : ℝ≥0) • ((Measure.dirac true).prod ν₂ A) := by
        rw [Measure.prod_apply hA, lintegral_smul_measure, ← Measure.prod_apply hA]
      rw [hsmul0, hsmul1]
      simp only [ENNReal.smul_def, smul_eq_mul,
        ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat] at h1A h2A ⊢
      have hlin : (2 : ℝ≥0∞)⁻¹ * ((Measure.dirac false).prod (gaussianReal 0 1)) A +
          (2 : ℝ≥0∞)⁻¹ * ((Measure.dirac true).prod (gaussianReal 0 4)) A ≤
          (2 : ℝ≥0∞)⁻¹ * (2 * ((Measure.dirac false).prod ν₂) A) +
          (2 : ℝ≥0∞)⁻¹ * (2 * ((Measure.dirac true).prod ν₂) A) :=
        add_le_add (mul_le_mul_right h1A _) (mul_le_mul_right h2A _)
      refine le_trans hlin ?_
      have hcancel : (2 : ℝ≥0∞)⁻¹ * (2 * ((Measure.dirac false).prod ν₂) A) +
          (2 : ℝ≥0∞)⁻¹ * (2 * ((Measure.dirac true).prod ν₂) A) =
          2 * ((2 : ℝ≥0∞)⁻¹ * ((Measure.dirac false).prod ν₂) A +
            (2 : ℝ≥0∞)⁻¹ * ((Measure.dirac true).prod ν₂) A) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, mul_comm (2 : ℝ≥0∞)⁻¹ 2, mul_assoc, mul_assoc]
      exact le_of_eq hcancel
    let μ₀ := heteroscedasticGaussianJoint.fst.prod ν₂
    have : SigmaFinite μ₀ := by dsimp [μ₀]; infer_instance
    have hac : heteroscedasticGaussianJoint ≪ μ₀ :=
      Measure.absolutelyContinuous_of_le_smul hdom
    have hrn_le : ∀ᵐ p ∂μ₀, (heteroscedasticGaussianJoint.rnDeriv μ₀ p).toReal ≤ 2 := by
      have h1 := Measure.rnDeriv_le_one_of_le hdom
      have h1_ae : ∀ᵐ p ∂μ₀, heteroscedasticGaussianJoint.rnDeriv ((2 : ℝ≥0) • μ₀) p ≤ 1 := by
        change ∀ᵐ p ∂((2 : ℝ≥0) • μ₀),
          heteroscedasticGaussianJoint.rnDeriv ((2 : ℝ≥0) • μ₀) p ≤ 1 at h1
        rw [ae_iff] at h1 ⊢
        rw [smul_apply, ENNReal.smul_def, smul_eq_mul, mul_eq_zero] at h1
        exact h1.resolve_left (by norm_num)
      have hrn_smul := Measure.rnDeriv_smul_right heteroscedasticGaussianJoint μ₀
        (by norm_num : (2 : ℝ≥0) ≠ 0)
      filter_upwards [h1_ae, hrn_smul] with p hp hsmul
      rw [hsmul] at hp
      simp only [Pi.smul_apply, ENNReal.smul_def, smul_eq_mul,
        ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat] at hp
      have h2le : (2 : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ * heteroscedasticGaussianJoint.rnDeriv μ₀ p) ≤
          (2 : ℝ≥0∞) * 1 := mul_le_mul_right hp 2
      rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, mul_one] at h2le
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using h2le)
    have hkl_le := (klDiv_le_log_two_of_rnDeriv_le_two hac hrn_le).1
    have hkl_ne_top : InformationTheory.klDiv heteroscedasticGaussianJoint μ₀ ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl_le
    have hmi_le := InformationTheory.mutualInfo_le_klDiv_fst_prod heteroscedasticGaussianJoint ν₂
    exact ne_top_of_le_ne_top hkl_ne_top hmi_le

/-- **Closing the conformal information gap via scale normalization (Section 4)**:
when $Y = \hat{\mu}(X) + \hat{\sigma}(X) \varepsilon$ with $\hat{\sigma}(x) \ne 0$ and
$\varepsilon \perp X$, the normalized residual
$R_{\mathrm{norm}} = (Y - \hat{\mu}(X)) / \hat{\sigma}(X)$ satisfies $I(R_{\mathrm{norm}}; X) = 0$.
-/
theorem normalizedResidual_zero_mutualInfo_of_scale_family {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {ε : Ω → ℝ} {μHat σHat : α → ℝ}
    (hX : Measurable X) (hε : Measurable ε)
    (hσ : ∀ x, σHat x ≠ 0) (hindep : X ⟂ᵢ[P] ε) :
    InformationTheory.mutualInfoRV X
      (fun ω ↦ ((μHat (X ω) + σHat (X ω) * ε ω) - μHat (X ω)) / σHat (X ω)) P = 0 := by
  have heq : (fun ω ↦ ((μHat (X ω) + σHat (X ω) * ε ω) - μHat (X ω)) / σHat (X ω)) = ε := by
    ext ω
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (hσ (X ω))]
  rw [heq, InformationTheory.mutualInfoRV_eq_zero_iff_indepFun hX.aemeasurable hε.aemeasurable]
  exact hindep

end HeteroscedasticAndNormalized

end Papers.arxiv_2608_07479
