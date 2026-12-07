module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Kouridakis, Anay Mehrotra, Alkis
   Kalavasis, Constantine Caramanis, "Linear Regression with Unknown Truncation Beyond Gaussian
   Features", arXiv:2602.12534 (v1), https://arxiv.org/abs/2602.12534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12534.SubGaussianFeatures
public import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# OLS Warm-Start Estimators and Finite-Sample Concentration

Population and empirical second/cross moments (`obsSecondMomentMatrix`, `obsCrossMoment`, `wTilde`,
`empiricalSecondMomentMatrix`, `empiricalCrossMoment`, `olsEstimator`, `projectionBall`),
infinite-sample closeness (`lem:wTildeWStarCloseness`), vector and matrix concentration
(`lem:vectorConcentration`, `lem:matrixConcentration`), finite-sample OLS closeness
(`lem:wHatWTidleCloseness`, `lem:wHatWStarCloseness`), and projection-ball coverage
(`eq:projectionSetDefinition`) for `arXiv:2602.12534v2`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Matrix Topology

namespace Papers.arxiv_2602_12534
private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

section WarmStartConcentration
variable {d : ℕ}

/-- Population observed second-moment matrix
$\Sigma_{\mathrm{obs}} = \mathbb{E}_{x \sim \mathcal{D}_{\mathrm{obs}}}[x x^\top]$. -/
def obsSecondMomentMatrix (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  secondMomentMatrix (obsFeatureMeasure D wStar SStar) id

theorem obsSecondMomentMatrix_def (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ) :
    obsSecondMomentMatrix D wStar SStar =
      secondMomentMatrix (obsFeatureMeasure D wStar SStar) id := rfl

/-- Population truncated cross-moment vector
$\nu_{\mathrm{obs}} = \mathbb{E}_{x \sim \mathcal{D}_{\mathrm{obs}}}[\mathbb{E}_{y \sim
\mathcal{N}(\langle w^\star, x \rangle, 1, S^\star)}[y] \cdot x]$. -/
def obsCrossMoment (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ) : EuclideanSpace ℝ (Fin d) :=
  ∫ x, (∫ y, y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar)) • x
    ∂(obsFeatureMeasure D wStar SStar)

theorem obsCrossMoment_def (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ) :
    obsCrossMoment D wStar SStar = ∫ x, (∫ y, y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar)) • x
      ∂(obsFeatureMeasure D wStar SStar) := rfl

/-- Infinite-sample OLS parameter $\tilde{w} = \Sigma_{\mathrm{obs}}^{-1} \nu_{\mathrm{obs}}$
(`eq:wTildeDef`, `main.tex` L2167). -/
def wTilde (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ) : EuclideanSpace ℝ (Fin d) :=
  (obsSecondMomentMatrix D wStar SStar)⁻¹.toEuclideanLin (obsCrossMoment D wStar SStar)

theorem wTilde_def (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ) :
    wTilde D wStar SStar =
      (obsSecondMomentMatrix D wStar SStar)⁻¹.toEuclideanLin (obsCrossMoment D wStar SStar) := rfl

/-- Empirical second-moment matrix
$\widehat{\Sigma} = \frac{1}{n} \sum_{i < n} x^{(i)} x^{(i) \top}$. -/
def empiricalSecondMomentMatrix {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (x i).ofLp (x i).ofLp

theorem empiricalSecondMomentMatrix_def {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    empiricalSecondMomentMatrix x =
      (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (x i).ofLp (x i).ofLp := rfl

/-- Empirical cross-moment vector $\widehat{\nu} = \frac{1}{n} \sum_{i < n} y^{(i)} x^{(i)}$. -/
def empiricalCrossMoment {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, y i • x i

theorem empiricalCrossMoment_def {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) :
    empiricalCrossMoment x y = (n : ℝ)⁻¹ • ∑ i : Fin n, y i • x i := rfl

/-- Ordinary least squares warm-start estimator $\widehat{w} = \widehat{\Sigma}^{-1} \widehat{\nu}$
(`eq:wHatDef`, `main.tex` L2157). -/
def olsEstimator {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  (empiricalSecondMomentMatrix x)⁻¹.toEuclideanLin (empiricalCrossMoment x y)

theorem olsEstimator_def {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) :
    olsEstimator x y =
      (empiricalSecondMomentMatrix x)⁻¹.toEuclideanLin (empiricalCrossMoment x y) := rfl

/-- Projection set $\mathcal{P} = \overline{B}(\widehat{w}, 6\Lambda / (\rho^2 \alpha))$
for projected SGD (`eq:projectionSetDefinition`, `main.tex` L2239). -/
def projectionBall (wHat : EuclideanSpace ℝ (Fin d)) (Λ ρ α : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall wHat (6 * Λ / (ρ ^ 2 * α))

theorem projectionBall_def (wHat : EuclideanSpace ℝ (Fin d)) (Λ ρ α : ℝ) :
    projectionBall wHat Λ ρ α = Metric.closedBall wHat (6 * Λ / (ρ ^ 2 * α)) := rfl

@[simp, grind =]
theorem mem_projectionBall_iff (wHat w : EuclideanSpace ℝ (Fin d)) (Λ ρ α : ℝ) :
    w ∈ projectionBall wHat Λ ρ α ↔ dist w wHat ≤ 6 * Λ / (ρ ^ 2 * α) := Iff.rfl

private lemma inner_integral_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Euc d} (hf : Integrable f μ) (v : Euc d) :
    ⟪v, ∫ ω, f ω ∂μ⟫_ℝ = ∫ ω, ⟪v, f ω⟫_ℝ ∂μ := by
  have hc := (innerSL ℝ v).integral_comp_comm hf
  dsimp only [Function.comp_def, innerSL_apply_apply] at hc; exact hc.symm
private lemma measurable_truncatedNormalMean (wStar : Euc d) {SStar : Set ℝ}
    (hS : MeasurableSet SStar) :
    Measurable (fun x ↦ ∫ z, z ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar)) := by
  rw [show (fun x ↦ ∫ z, z ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar)) = fun x ↦
      (survivalProb x wStar SStar)⁻¹ * ∫ z, SStar.indicator (fun _ ↦ (1 : ℝ)) z *
        (z * gaussianPDFReal ⟪wStar, x⟫_ℝ 1 z) by
    ext x; rw [integral_truncatedNormalMeasure_eq_indicator ⟪wStar, x⟫_ℝ hS (fun z ↦ z),
      survivalProb_def]; exact congrArg _ (integral_congr_ae (ae_of_all _ fun z ↦ by
        by_cases hz : z ∈ SStar <;> simp [hz]))]
  have hcont : Continuous (fun p : Euc d × ℝ ↦ p.2 * gaussianPDFReal ⟪wStar, p.1⟫_ℝ 1 p.2) := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]; fun_prop
  exact (measurable_survivalProb wStar hS).inv.mul (((measurable_const.indicator hS).comp
    measurable_snd).stronglyMeasurable.mul hcont.stronglyMeasurable).integral_prod_right'.measurable
private lemma mul_sqrt_add_div_lt_of_sample_le {C ζ t : ℝ} {n : ℕ} (hC : 0 < C) (hζ : 0 < ζ)
    (ht : 0 < t) (hn : 1 ≤ n) (h : ((4 * C) ^ 2 / ζ ^ 2 + (4 * C) / ζ) * t ≤ (n : ℝ)) :
    C * (Real.sqrt (t / n) + t / n) < ζ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : (4 * C) ^ 2 / ζ ^ 2 * t ≤ n := by nlinarith [show 0 ≤ 4 * C / ζ * t by positivity]
  have h2 : (4 * C) / ζ * t ≤ n := by nlinarith [show 0 ≤ (4 * C) ^ 2 / ζ ^ 2 * t by positivity]
  have hsq : Real.sqrt (t / n) ≤ ζ / (4 * C) := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    (by rw [Real.sq_sqrt (by positivity), div_pow, div_le_div_iff₀ hn_pos (by positivity)]
        rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hζ)] at h1; linarith)
  have hlin : t / n ≤ ζ / (4 * C) := (div_le_div_iff₀ hn_pos (by positivity)).mpr <| by
    rw [div_mul_eq_mul_div, div_le_iff₀ hζ] at h2; linarith
  linarith [((mul_le_mul_of_nonneg_left (add_le_add hsq hlin) hC.le).trans_eq
    (by field_simp [hC.ne']; ring) : C * (Real.sqrt (t / n) + t / n) ≤ ζ / 2)]
private lemma bernstein_comp_orliczPsi1_tail_le {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ω'}
    {n : ℕ} (hn : 1 ≤ n) {K t : ℝ} (hK : 0 < K) (ht : 0 < t)
    {X : Fin n → Ω → Ω'} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) {g : Ω' → ℝ}
    (hg : Measurable g) (hmean : ∫ z, g z ∂μ = 0) (hmem : MemOrliczPsi 1 g μ)
    (hle : psiOrliczNorm 1 g μ ≤ K) : P.real {ω | 12 * K * (Real.sqrt (t / n) + t / n) ≤
      |(n : ℝ)⁻¹ * ∑ i : Fin n, g (X i ω)|} ≤ 2 * Real.exp (-t) :=
  bernstein_orliczPsi1_tail_le hn hK ht (hindep.comp (fun _ ↦ g) fun _ ↦ hg)
    (fun i ↦ (hg.comp_aemeasurable (hlaw i).aemeasurable).aestronglyMeasurable) (fun i ↦ by
      rw [← integral_map (hlaw i).aemeasurable hg.aestronglyMeasurable, (hlaw i).map_eq, hmean])
    fun i ↦ by
      obtain ⟨hm_P, hn_P⟩ := psiOrliczNorm_comp_eq_of_hasLaw (hlaw i) 1 hg
      rw [← eOrliczPsiNorm_eq_eLuxemburgNorm_expPowerYoung,
        ← ENNReal.ofReal_toReal (hm_P.mpr hmem), ← psiOrliczNorm_def]
      exact ENNReal.ofReal_le_ofReal (hn_P.le.trans hle)
private lemma memLp_id_two_D {D : Measure (Euc d)} {Λ M : ℝ}
    (hmom : HasFeatureMomentBounds D Λ M) : MemLp (id : Euc d → Euc d) 2 D := by
  refine (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr ?_
  rw [show (fun x : Euc d ↦ ‖id x‖ ^ 2) = fun x ↦ ∑ i : Fin d, ⟪x, EuclideanSpace.single i
      (1 : ℝ)⟫_ℝ ^ 2 by
    ext x; rw [id_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [EuclideanSpace.inner_single_right]]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (hmom.2.2.1 (EuclideanSpace.single i (1 : ℝ))).integrable_sq
private lemma memLp_id_two_obs {D : Measure (Euc d)} {wStar : Euc d}
    {SStar : Set ℝ} {Λ M : ℝ} (hS : MeasurableSet SStar) (hmom : HasFeatureMomentBounds D Λ M) :
    MemLp (id : Euc d → Euc d) 2 (obsFeatureMeasure D wStar SStar) :=
  (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr
    (integrable_obsFeatureMeasure hS <| (memLp_two_iff_integrable_sq_norm
      continuous_id.aestronglyMeasurable).mp (memLp_id_two_D hmom))
private lemma inner_toEuclideanLin_eq_dotProduct (A : Matrix (Fin d) (Fin d) ℝ) (u v : Euc d) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by change (A *ᵥ v.ofLp) i * u.ofLp i = u.ofLp i * _; ring
private lemma posDef_of_isSymm_of_quad_ge {A : Matrix (Fin d) (Fin d) ℝ} (hsym : Aᵀ = A) {c : ℝ}
    (hc : 0 < c) (hquad : ∀ v : Euc d, c * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ) : A.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr hsym, fun x hx ↦ ?_⟩
  have hv0 : WithLp.toLp 2 x ≠ 0 :=
    fun h ↦ hx (by ext i; exact congrArg (fun u : Euc d ↦ u.ofLp i) h)
  have hq := hquad (WithLp.toLp 2 x)
  rw [inner_toEuclideanLin_eq_dotProduct, WithLp.ofLp_toLp] at hq
  simpa [star_trivial] using (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hv0))).trans_le hq
private lemma toEuclideanLin_inv_cancel {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (u : Euc d) : A.toEuclideanLin (A⁻¹.toEuclideanLin u) = u := by
  ext i; change (A *ᵥ (A⁻¹ *ᵥ u.ofLp)) i = u.ofLp i; rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), Matrix.one_mulVec]
private lemma inv_toEuclideanLin_cancel {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (u : Euc d) : A⁻¹.toEuclideanLin (A.toEuclideanLin u) = u := by
  ext i; change (A⁻¹ *ᵥ (A *ᵥ u.ofLp)) i = u.ofLp i; rw [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), Matrix.one_mulVec]
private lemma norm_inv_toEuclideanLin_le_of_quad_ge {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {c : ℝ} (hc : 0 < c) (hquad : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ) (u : Euc d) :
    ‖A⁻¹.toEuclideanLin u‖ ≤ c⁻¹ * ‖u‖ := by
  set z := A⁻¹.toEuclideanLin u; by_cases hz : z = 0
  · simp only [hz, norm_zero]; positivity
  · have h1 : c * ‖z‖ ^ 2 ≤ ‖z‖ * ‖u‖ := ((hquad z).trans_eq
      (by rw [toEuclideanLin_inv_cancel hA])).trans (real_inner_le_norm z u)
    rw [inv_mul_eq_div, le_div_iff₀ hc]
    exact le_of_mul_le_mul_right (by nlinarith : ‖z‖ * c * ‖z‖ ≤ ‖u‖ * ‖z‖) (norm_pos_iff.mpr hz)
private lemma inner_obsSecondMomentMatrix_toEuclideanLin {D : Measure (Euc d)}
    {wStar : Euc d} {SStar : Set ℝ} {Λ M : ℝ} (hS : MeasurableSet SStar)
    (hmom : HasFeatureMomentBounds D Λ M) (u v : Euc d) :
    ⟪u, (obsSecondMomentMatrix D wStar SStar).toEuclideanLin v⟫_ℝ =
      ∫ x, ⟪u, x⟫_ℝ * ⟪v, x⟫_ℝ ∂(obsFeatureMeasure D wStar SStar) := by
  have hmem2 := memLp_id_two_obs (wStar := wStar) hS hmom
  rw [inner_toEuclideanLin_eq_dotProduct, obsSecondMomentMatrix_def,
    secondMomentMatrix_eq_crossSecondMomentMatrix_self,
    dotProduct_crossSecondMomentMatrix_mulVec hmem2 hmem2 u.ofLp v.ofLp]
  refine integral_congr_ae <| ae_of_all _ fun x ↦ ?_
  simp only [id_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma K_vec_pos {α σ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hσ : 1 ≤ σ) (w μ : Euc d) :
    0 < 48 * (1 + ‖w‖) * (σ ^ 2 * (1 + Real.log (1 / α)) + ‖μ‖ ^ 2) := by
  have := Real.log_nonneg ((one_le_div hα).mpr hα1); have := zero_lt_one.trans_le hσ; positivity
private lemma K_mat_pos {α σ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hσ : 1 ≤ σ) (μ : Euc d) :
    0 < 4 * (σ * Real.sqrt (1 + Real.log (1 / α)) + ‖μ‖) ^ 2 := by
  have := Real.log_nonneg ((one_le_div hα).mpr hα1); have := zero_lt_one.trans_le hσ; positivity
private lemma measureReal_le_and_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {R δ : ℝ} (hbad : P.real {ω | R < f ω} ≤ δ) :
    P.real {ω | R < f ω} ≤ δ ∧ 1 - δ ≤ P.real {ω | f ω ≤ R} := by
  have hm := (measureReal_mono (μ := P) (show Set.univ ⊆ {ω | R < f ω} ∪ {ω | f ω ≤ R} from
    fun ω _ ↦ lt_or_ge R (f ω)) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  rw [probReal_univ] at hm; exact ⟨hbad, by linarith⟩
private lemma measureReal_sub_le_of_add_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → Euc d} {wT wS : Euc d} {R1 R2 R δ : ℝ}
    (hb : P.real {ω | R1 < ‖f ω - wT‖} ≤ δ) (hg : 1 - δ ≤ P.real {ω | ‖f ω - wT‖ ≤ R1})
    (hw : ‖wT - wS‖ ≤ R2) (heq : R1 + R2 = R) :
    P.real {ω | R < ‖f ω - wS‖} ≤ δ ∧ 1 - δ ≤ P.real {ω | ‖f ω - wS‖ ≤ R} :=
  let ht ω := (norm_sub_le_norm_sub_add_norm_sub (f ω) wT wS).trans (add_le_add_right hw _)
  ⟨(measureReal_mono (fun ω h ↦ by dsimp at h ⊢; linarith [ht ω])
    (measure_ne_top _ _)).trans hb, hg.trans (measureReal_mono
      (fun ω h ↦ by dsimp at h ⊢; linarith [ht ω]) (measure_ne_top _ _))⟩

/-- Under `HasIdentifiableObsSecondMoment` and `HasFeatureMomentBounds`, the population observed
second-moment matrix $\Sigma_{\mathrm{obs}}$ is positive definite. -/
theorem obsSecondMomentMatrix_posDef {D : Measure (EuclideanSpace ℝ (Fin d))}
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {Λ M ρ : ℝ}
    (hS : MeasurableSet SStar) (hmom : HasFeatureMomentBounds D Λ M)
    (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ) :
    (obsSecondMomentMatrix D wStar SStar).PosDef :=
  posDef_of_isSymm_of_quad_ge (secondMomentMatrix_transpose _ _) (sq_pos_of_pos hcons.1) fun v ↦ by
    rw [inner_obsSecondMomentMatrix_toEuclideanLin hS hmom v v]
    simpa only [sq, real_inner_comm] using hcons.2 v

/-- Relation between `obsCrossMoment` and the joint integral over `truncatedModelMeasure`. -/
theorem obsCrossMoment_eq_integral_truncatedModelMeasure
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α σ : ℝ}
    (hS : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hsg : IsSubGaussianFeature D σ) :
    obsCrossMoment D wStar SStar =
      ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, p.2 • p.1 ∂(truncatedModelMeasure D wStar SStar) := by
  have hint := integrable_truncatedModelMeasure_smul hS hmass hsg
  rw [integral_truncatedModelMeasure_eq D wStar hS hint, obsCrossMoment_def]
  refine integral_congr_ae <| (survivalProb_pos_ae_obsFeatureMeasure D wStar hS).mono fun x hx ↦ ?_
  have : IsProbabilityMeasure (truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar) :=
    isProbabilityMeasure_truncatedNormalMeasure fun h0 ↦
      by simp [survivalProb_def, measureReal_def, h0] at hx
  simpa [Function.comp_def] using (((ContinuousLinearMap.id ℝ ℝ).smulRight x).integral_comp_comm
    ((memLp_id_truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar 1).integrable le_rfl)).symm

/-- **Lemma 3.6 / E.1 (`lem:wTildeWStarCloseness`, `main.tex` L2164)**: Under Assumptions 1, 3, 4
(`HasSurvivalMass`, `HasIdentifiableObsSecondMoment`, `HasFeatureMomentBounds`),
$$\|\tilde{w} - w^\star\|_2 \le \frac{3 \Lambda}{2 \rho^2 \alpha}.$$ -/
theorem norm_wTilde_sub_wStar_le {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α Λ M ρ : ℝ}
    (hS : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M)
    (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ) :
    ‖wTilde D wStar SStar - wStar‖ ≤ 3 * Λ / (2 * ρ ^ 2 * α) := by
  set Dobs := obsFeatureMeasure D wStar SStar; set Sig := obsSecondMomentMatrix D wStar SStar
  have hSig_pd := obsSecondMomentMatrix_posDef hS hmom hcons
  have hZ_pos := hmass.expectedSurvivalProb_pos
  have hdens : Measurable (fun x ↦ ENNReal.ofReal (survivalProb x wStar SStar /
      expectedSurvivalProb D wStar SStar)) :=
    ((measurable_survivalProb wStar hS).div_const _).ennreal_ofReal
  have hint_res : Integrable (fun x : Euc d ↦ ((∫ y, y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1
      SStar)) - ⟪wStar, x⟫_ℝ) • x) Dobs := by
    dsimp only [Dobs]
    rw [obsFeatureMeasure_def, integrable_withDensity_iff_integrable_smul' hdens
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (((memLp_id_two_D hmom).integrable one_le_two).norm.const_mul
        (3 / 2 / expectedSurvivalProb D wStar SStar)).mono'
      (hdens.ennreal_toReal.aestronglyMeasurable.smul (((measurable_truncatedNormalMean wStar
        hS).sub (innerSL ℝ wStar).continuous.measurable).aestronglyMeasurable.smul
        continuous_id.aestronglyMeasurable)) (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.toReal_ofReal
      (div_nonneg (survivalProb_nonneg x wStar SStar) hZ_pos.le), Real.norm_eq_abs, id_eq]
    rcases eq_or_lt_of_le (survivalProb_nonneg x wStar SStar) with hp0 | hp_pos
    · rw [← hp0, zero_div, zero_mul]; positivity
    · exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left
        (abs_truncatedNormalMeasure_mean_sub_le ⟪wStar, x⟫_ℝ hS hp_pos) hp_pos.le).trans
        (mul_sqrt_two_log_inv_add_one_le hp_pos.le (survivalProb_le_one x wStar SStar)))
        hZ_pos.le) (norm_nonneg x)).trans_eq' (by ring)
  have hint_lin : Integrable (fun x : Euc d ↦ ⟪wStar, x⟫_ℝ • x) Dobs :=
    (((memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mp
      (memLp_id_two_obs (wStar := wStar) hS hmom)).const_mul ‖wStar‖).mono'
      ((innerSL ℝ wStar).continuous.smul continuous_id).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs, id_eq, sq]
        exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm wStar x)
          (norm_nonneg x)).trans_eq (by ring))
  set u := ∫ x, ((∫ y, y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar)) - ⟪wStar, x⟫_ℝ) • x ∂Dobs
  have hu_eq : u = obsCrossMoment D wStar SStar - Sig.toEuclideanLin wStar := by
    have hSig_w : Sig.toEuclideanLin wStar = ∫ x, ⟪wStar, x⟫_ℝ • x ∂Dobs :=
      ext_inner_left ℝ fun v ↦ by
        rw [inner_obsSecondMomentMatrix_toEuclideanLin hS hmom v wStar, inner_integral_eq hint_lin]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [inner_smul_right, mul_comm])
    rw [hSig_w, obsCrossMoment_def, ← integral_sub ((hint_res.add hint_lin).congr (ae_of_all _
      fun x ↦ by dsimp only [Pi.add_apply]; rw [← add_smul, sub_add_cancel])) hint_lin]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [sub_smul])
  have hu_norm : ‖u‖ ≤ 3 * Λ / (2 * α) := by
    by_cases hu0 : u = 0
    · simpa [hu0] using
        div_nonneg (mul_nonneg (by norm_num) hmom.1) (mul_nonneg zero_le_two hmass.1.le)
    · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0; set v := ‖u‖⁻¹ • u
      rw [show ‖u‖ = |⟪v, u⟫_ℝ| by rw [inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, inv_mul_eq_div, sq, mul_div_cancel_right₀ _ hun.ne',
        abs_of_pos hun], inner_integral_eq hint_res]
      simpa [inner_smul_right] using abs_integral_inner_truncatedResidual_le hS hmass hmom
        (by simp [v, norm_smul, inv_mul_cancel₀ hun.ne'] : ‖v‖ = 1)
  rw [show wTilde D wStar SStar - wStar = Sig⁻¹.toEuclideanLin u by
    rw [hu_eq, map_sub, inv_toEuclideanLin_cancel hSig_pd, wTilde_def]]
  exact ((norm_inv_toEuclideanLin_le_of_quad_ge hSig_pd (sq_pos_of_pos hcons.1) (fun v ↦ by
    rw [inner_obsSecondMomentMatrix_toEuclideanLin hS hmom v v]
    simpa only [sq, real_inner_comm] using hcons.2 v) u).trans
    (mul_le_mul_of_nonneg_left hu_norm (by positivity))).trans_eq (by ring)

/-- **Lemma E.2 (`lem:vectorConcentration`, exponential tail form)**:
For $n \ge 1$ i.i.d.\ samples $(x^{(i)}, y^{(i)})$ from `truncatedModelMeasure D wStar SStar`
and $u > 0$, letting $K = 48 (1 + \|w^\star\|_2) (\sigma^2 (1 + \log(1/\alpha)) + \|\mu\|_2^2)$,
$$\Pr\left(12 K \sqrt{d} \left(\sqrt{\frac{u}{n}} + \frac{u}{n}\right) <
  \left\|\frac{1}{n}\sum_{i < n} y^{(i)} x^{(i)} - \nu_{\mathrm{obs}}\right\|_2\right)
  \le 2 d e^{-u}.$$ -/
theorem measureReal_norm_empiricalCrossMoment_sub_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α σ : ℝ}
    (hS : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hsg : IsSubGaussianFeature D σ) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {y : Fin n → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (x i ω, y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (x i ω, y i ω)) (truncatedModelMeasure D wStar SStar) P)
    {u : ℝ} (hu : 0 < u) :
    let μ := ∫ x', x' ∂D
    let K := 48 * (1 + ‖wStar‖) * (σ ^ 2 * (1 + Real.log (1 / α)) + ‖μ‖ ^ 2)
    P.real {ω | 12 * K * Real.sqrt d * (Real.sqrt (u / n) + u / n) <
        ‖empiricalCrossMoment (fun i ↦ x i ω) (fun i ↦ y i ω) -
          obsCrossMoment D wStar SStar‖} ≤
      2 * (d : ℝ) * Real.exp (-u) := by
  intro μ K; have hK_pos := K_vec_pos hmass.1 hmass.2.1 hsg.1 wStar μ
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Subsingleton.elim (empiricalCrossMoment _ _) (obsCrossMoment D wStar SStar)]
  · set ν := obsCrossMoment D wStar SStar; set μtr := truncatedModelMeasure D wStar SStar
    set emp : Ω → Euc d := fun ω ↦ empiricalCrossMoment (fun i ↦ x i ω) (fun i ↦ y i ω)
    have := isProbabilityMeasure_truncatedModelMeasure D wStar hS hmass.expectedSurvivalProb_pos
    have hν_eq := obsCrossMoment_eq_integral_truncatedModelMeasure hS hmass hsg
    have hint_prod := integrable_truncatedModelMeasure_smul hS hmass hsg
    set t0 : ℝ := 12 * K * (Real.sqrt (u / n) + u / n)
    have hsub : {ω | 12 * K * Real.sqrt d * (Real.sqrt (u / n) + u / n) < ‖emp ω - ν‖} ⊆
        ⋃ k : Fin d, {ω | t0 ≤ |⟪EuclideanSpace.single k (1 : ℝ), emp ω - ν⟫_ℝ|} := by
      intro ω hω; simp only [Set.mem_ofPred_eq, mem_iUnion] at hω ⊢
      by_contra hnot; push Not at hnot
      have hsq : ‖emp ω - ν‖ ^ 2 ≤ (12 * K * Real.sqrt d * (Real.sqrt (u / n) + u / n)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine (Finset.sum_le_sum (g := fun _ ↦ t0 ^ 2) fun k _ ↦ by
          simpa [Real.norm_eq_abs, EuclideanSpace.inner_single_left] using
            pow_le_pow_left₀ (abs_nonneg _) (hnot k).le 2).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, show (d : ℝ) *
          t0 ^ 2 = Real.sqrt d ^ 2 * t0 ^ 2 by rw [Real.sq_sqrt (Nat.cast_nonneg d)]]
        dsimp only [t0]; ring
      linarith [(sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq]
    have hcoord : ∀ k : Fin d, P.real {ω | t0 ≤ |⟪EuclideanSpace.single k (1 : ℝ), emp ω - ν⟫_ℝ|}
        ≤ 2 * Real.exp (-u) := fun k ↦ by
      set ek := EuclideanSpace.single k (1 : ℝ)
      have hek : ‖ek‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 k
      let g : Euc d × ℝ → ℝ := fun q ↦ ⟪ek, q.2 • q.1 - ν⟫_ℝ
      have hmean : ∫ q, g q ∂μtr = 0 := by
        have hsub_int : Integrable (fun q : Euc d × ℝ ↦ q.2 • q.1 - ν) μtr :=
          hint_prod.sub (integrable_const ν)
        dsimp only [g]
        rw [← inner_integral_eq hsub_int, integral_sub hint_prod (integrable_const ν),
          integral_const, probReal_univ, one_smul, ← hν_eq, sub_self, inner_zero_right]
      obtain ⟨hmem_g, hle_g⟩ := psiOrliczNorm_one_truncated_le hS hmass hsg hek
      rw [← hν_eq] at hmem_g hle_g
      have hsum_eq : ∀ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, g (x i ω, y i ω) = ⟪ek, emp ω - ν⟫_ℝ :=
        fun ω ↦ by
          simp only [g, emp, empiricalCrossMoment_def, inner_sub_right, inner_sum, inner_smul_right,
            Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_sub]; field_simp [(Nat.cast_pos.mpr hn).ne']
      simpa only [hsum_eq] using bernstein_comp_orliczPsi1_tail_le hn hK_pos hu hindep hlaw (g := g)
        ((innerSL ℝ ek).continuous.measurable.comp ((continuous_snd.smul continuous_fst).sub
          continuous_const).measurable) hmean hmem_g hle_g
    exact ((measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_iUnion_fintype_le _)
      ).trans ((Finset.sum_le_sum fun k _ ↦ hcoord k).trans_eq (by simp; ring))

/-- **Lemma E.2 (`lem:vectorConcentration`, sample-complexity form, `main.tex` L3343)**:
With $K = 48 (1 + \|w^\star\|_2)(\sigma^2 (1 + \log(1/\alpha)) + \|\mu\|_2^2)$, if
$0 < \delta \le 1$, $\zeta > 0$, and
$n \ge ((48 K)^2 d / \zeta^2 + 48 K \sqrt{d} / \zeta) \log(2 \max(d, 1) / \delta)$,
then $\Pr(\|\widehat{\nu} - \nu_{\mathrm{obs}}\|_2 \ge \zeta) \le \delta$. -/
theorem measureReal_norm_empiricalCrossMoment_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α σ : ℝ}
    (hS : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hsg : IsSubGaussianFeature D σ) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {y : Fin n → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (x i ω, y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (x i ω, y i ω)) (truncatedModelMeasure D wStar SStar) P)
    {ζ δ : ℝ} (hζ : 0 < ζ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsample :
      let μ := ∫ x', x' ∂D
      let K := 48 * (1 + ‖wStar‖) * (σ ^ 2 * (1 + Real.log (1 / α)) + ‖μ‖ ^ 2)
      ((48 * K) ^ 2 * (d : ℝ) / ζ ^ 2 + 48 * K * Real.sqrt d / ζ) *
        Real.log (2 * max (d : ℝ) 1 / δ) ≤ (n : ℝ)) :
    P.real {ω | ζ ≤ ‖empiricalCrossMoment (fun i ↦ x i ω) (fun i ↦ y i ω) -
        obsCrossMoment D wStar SStar‖} ≤ δ := by
  set μ := ∫ x', x' ∂D; set K := 48 * (1 + ‖wStar‖) * (σ ^ 2 * (1 + Real.log (1 / α)) + ‖μ‖ ^ 2)
  set u := Real.log (2 * max (d : ℝ) 1 / δ); have h2d_pos : 0 < 2 * max (d : ℝ) 1 := by positivity
  have hu_pos : 0 < u := Real.log_pos ((one_lt_div hδ0).mpr (by linarith [le_max_right (d : ℝ) 1]))
  have hlt : 12 * K * Real.sqrt d * (Real.sqrt (u / n) + u / n) < ζ := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simpa using hζ
    · refine mul_sqrt_add_div_lt_of_sample_le (mul_pos (mul_pos (by norm_num) (K_vec_pos hmass.1
        hmass.2.1 hsg.1 wStar μ)) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))) hζ hu_pos hn (by
          rwa [show (4 * (12 * K * Real.sqrt d)) ^ 2 = (48 * K) ^ 2 * (d : ℝ) by
            rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring,
            show 4 * (12 * K * Real.sqrt d) = 48 * K * Real.sqrt d by ring])
  refine (measureReal_mono (fun _ hω ↦ hlt.trans_le hω) (measure_ne_top _ _)).trans
    ((measureReal_norm_empiricalCrossMoment_sub_tail hS hmass hsg hn hindep hlaw hu_pos).trans ?_)
  rw [show Real.exp (-u) = δ / (2 * max (d : ℝ) 1) by
    rw [Real.exp_neg, Real.exp_log (div_pos h2d_pos hδ0), inv_div]]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two)
    (by positivity)).trans_eq (by field_simp [h2d_pos.ne'])

/-- **Lemma E.3 (`lem:matrixConcentration`, exponential tail form)**:
For $n \ge 1$ i.i.d.\ samples $x^{(i)} \sim \mathcal{D}_{\mathrm{obs}}$ and $t > 0$, letting
$K_{\mathrm{mat}} = 4 (\sigma \sqrt{1 + \log(1/\alpha)} + \|\mu\|_2)^2$,
$$\Pr\left(24 K_{\mathrm{mat}} \left(\sqrt{\frac{t}{n}} + \frac{t}{n}\right) <
  \|\widehat{\Sigma} - \Sigma_{\mathrm{obs}}\|_{\mathrm{op}}\right)
  \le 2 \cdot 81^d e^{-t}.$$ -/
theorem measureReal_spectralNorm_empiricalSecondMoment_sub_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α Λ M σ : ℝ}
    (hS : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M)
    (hsg : IsSubGaussianFeature D σ) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hindep : iIndepFun x P) (hlaw : ∀ i, HasLaw (x i) (obsFeatureMeasure D wStar SStar) P)
    {t : ℝ} (ht : 0 < t) :
    let μ := ∫ x', x' ∂D
    let Kmat := 4 * (σ * Real.sqrt (1 + Real.log (1 / α)) + ‖μ‖) ^ 2
    P.real {ω | 24 * Kmat * (Real.sqrt (t / n) + t / n) <
        Matrix.spectralNorm (empiricalSecondMomentMatrix (fun i ↦ x i ω) -
          obsSecondMomentMatrix D wStar SStar)} ≤
      2 * (81 : ℝ) ^ d * Real.exp (-t) := by
  intro μ Kmat; set Dobs := obsFeatureMeasure D wStar SStar
  set Sig := obsSecondMomentMatrix D wStar SStar
  set Mdiff : Ω → Matrix (Fin d) (Fin d) ℝ :=
    fun ω ↦ empiricalSecondMomentMatrix (fun i ↦ x i ω) - Sig
  have := isProbabilityMeasure_obsFeatureMeasure D wStar hS hmass.expectedSurvivalProb_pos
  have hK_pos := K_mat_pos hmass.1 hmass.2.1 hsg.1 μ
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
    exists_finset_isCover_sphere_euclideanSpace d (η := (1 / 4 : ℝ≥0)) (by norm_num)
  set m0 : ℝ := 12 * Kmat * (Real.sqrt (t / n) + t / n)
  have hsub : {ω | 24 * Kmat * (Real.sqrt (t / n) + t / n) < Matrix.spectralNorm (Mdiff ω)} ⊆
      ⋃ p ∈ N ×ˢ N, {ω | m0 ≤ |p.1.ofLp ⬝ᵥ ((Mdiff ω) *ᵥ p.2.ofLp)|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, mem_iUnion, Finset.mem_product, exists_prop,
      Prod.exists] at hω ⊢; by_contra hnot; push Not at hnot
    have hspec := spectralNorm_le_of_isCover_sphere (Mdiff ω) (η := (1 / 4 : ℝ≥0)) (by norm_num)
      (by positivity : 0 ≤ m0) (hN_sub.trans Metric.sphere_subset_closedBall) hN_cov hN_cov
      fun u hu v hv ↦ (hnot u v ⟨hu, hv⟩).le
    rw [show (1 - 2 * ((1 / 4 : ℝ≥0) : ℝ))⁻¹ = 2 by norm_num] at hspec
    linarith [show 2 * m0 = 24 * Kmat * (Real.sqrt (t / n) + t / n) by dsimp only [m0]; ring]
  have hmem2 := memLp_id_two_obs (wStar := wStar) hS hmom
  have hNsph : ∀ q ∈ N, ‖q‖ = 1 := fun q hq ↦ by
    simpa [Metric.mem_sphere, dist_zero_right] using hN_sub hq
  set Sb : ℝ := σ * Real.sqrt (1 + Real.log (1 / α)) + ‖μ‖
  have hpair : ∀ p ∈ N ×ˢ N, P.real {ω | m0 ≤ |p.1.ofLp ⬝ᵥ ((Mdiff ω) *ᵥ p.2.ofLp)|} ≤
      2 * Real.exp (-t) := fun p hp ↦ by
    set exp_uv : ℝ := ∫ z, ⟪p.1, z⟫_ℝ * ⟪p.2, z⟫_ℝ ∂Dobs
    let g : Euc d → ℝ := fun z ↦ ⟪p.1, z⟫_ℝ * ⟪p.2, z⟫_ℝ - exp_uv
    have hint_uv : Integrable (fun z : Euc d ↦ ⟪p.1, z⟫_ℝ * ⟪p.2, z⟫_ℝ) Dobs :=
      (by simpa [Function.comp_def] using (innerSL ℝ p.1).comp_memLp' hmem2 :
        MemLp (fun z ↦ ⟪p.1, z⟫_ℝ) 2 Dobs).integrable_mul
        (by simpa [Function.comp_def] using (innerSL ℝ p.2).comp_memLp' hmem2 :
          MemLp (fun z ↦ ⟪p.2, z⟫_ℝ) 2 Dobs)
    have hmean : ∫ z, g z ∂Dobs = 0 := by
      change ∫ z, (⟪p.1, z⟫_ℝ * ⟪p.2, z⟫_ℝ - exp_uv) ∂Dobs = 0
      rw [integral_sub hint_uv (integrable_const exp_uv), integral_const, probReal_univ, one_smul]
      simp [exp_uv]
    obtain ⟨hm_u, hle_u⟩ := psiOrliczNorm_two_obsFeatureMeasure_le_clean hS hmass hsg p.1
    obtain ⟨hm_v, hle_v⟩ := psiOrliczNorm_two_obsFeatureMeasure_le_clean hS hmass hsg p.2
    rw [hNsph _ (Finset.mem_product.mp hp).1, mul_one] at hle_u
    rw [hNsph _ (Finset.mem_product.mp hp).2, mul_one] at hle_v
    have hmu := (innerSL ℝ p.1).continuous.aestronglyMeasurable (μ := Dobs)
    have hmv := (innerSL ℝ p.2).continuous.aestronglyMeasurable (μ := Dobs)
    obtain ⟨hmem_prod, hle_prod0⟩ := psiOrliczNorm_mul_le hmu hmv hm_u hm_v
    have hle_prod : psiOrliczNorm 1 (fun z ↦ ⟪p.1, z⟫_ℝ * ⟪p.2, z⟫_ℝ) Dobs ≤ 2 * Sb ^ 2 :=
      hle_prod0.trans ((mul_le_mul hle_u hle_v (psiOrliczNorm_nonneg _ _ _)
        ((psiOrliczNorm_nonneg _ _ _).trans hle_u)).trans (by nlinarith [sq_nonneg Sb]))
    obtain ⟨hmem_c, hle_c⟩ := psiOrliczNorm_centered_le le_rfl (hmu.mul hmv) hmem_prod
    have hsum_eq : ∀ ω : Ω, (n : ℝ)⁻¹ * ∑ i : Fin n, g (x i ω) =
        p.1.ofLp ⬝ᵥ ((Mdiff ω) *ᵥ p.2.ofLp) := fun ω ↦ by
      have hemp_bil : p.1.ofLp ⬝ᵥ (empiricalSecondMomentMatrix (fun i ↦ x i ω)) *ᵥ p.2.ofLp =
          (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪p.1, x i ω⟫_ℝ * ⟪p.2, x i ω⟫_ℝ := by
        simp only [empiricalSecondMomentMatrix_def, Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]; congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [dotProduct, Matrix.mulVec,
          Matrix.vecMulVec_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      dsimp only [Mdiff]; rw [Matrix.sub_mulVec, dotProduct_sub, hemp_bil,
        ← inner_toEuclideanLin_eq_dotProduct, inner_obsSecondMomentMatrix_toEuclideanLin hS hmom]
      simp only [g, exp_uv, Dobs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_sub]; field_simp [(Nat.cast_pos.mpr hn).ne']
    simpa only [hsum_eq] using bernstein_comp_orliczPsi1_tail_le hn hK_pos ht hindep hlaw (g := g)
      (((innerSL ℝ p.1).continuous.mul (innerSL ℝ p.2).continuous).sub continuous_const
        ).measurable hmean hmem_c (hle_c.trans ((mul_le_mul_of_nonneg_left hle_prod
        zero_le_two).trans_eq (by dsimp only [Kmat, Sb]; ring)))
  have hcard_prod : ((N ×ˢ N).card : ℝ) ≤ (81 : ℝ) ^ d := by
    rw [show (1 + 2 / ((1 / 4 : ℝ≥0) : ℝ)) = 9 by norm_num] at hN_card
    rw [Finset.card_product, Nat.cast_mul, ← sq]; exact (pow_le_pow_left₀ (Nat.cast_nonneg _)
      hN_card 2).trans_eq (by rw [← pow_mul, mul_comm, pow_mul]; norm_num)
  exact ((measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    ).trans (((Finset.sum_le_sum hpair).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
      (by linarith [mul_le_mul_of_nonneg_right hcard_prod (by positivity : 0 ≤ 2 * Real.exp (-t))]))

/-- **Lemma E.3 (`lem:matrixConcentration`, sample-complexity form, `main.tex` L3420)**:
With $K_{\mathrm{mat}} = 4 (\sigma \sqrt{1 + \log(1/\alpha)} + \|\mu\|_2)^2$, if $0 < \delta \le 1$,
$\zeta > 0$, and $n \ge ((96 K_{\mathrm{mat}})^2 / \zeta^2 + 96 K_{\mathrm{mat}} / \zeta)
(d \log 81 + \log(2 / \delta))$, then
$\Pr(\|\widehat{\Sigma} - \Sigma_{\mathrm{obs}}\|_{\mathrm{op}} \ge \zeta) \le \delta$. -/
theorem measureReal_spectralNorm_empiricalSecondMoment_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α Λ M σ : ℝ}
    (hS : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M)
    (hsg : IsSubGaussianFeature D σ) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hindep : iIndepFun x P) (hlaw : ∀ i, HasLaw (x i) (obsFeatureMeasure D wStar SStar) P)
    {ζ δ : ℝ} (hζ : 0 < ζ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsample :
      let μ := ∫ x', x' ∂D
      let Kmat := 4 * (σ * Real.sqrt (1 + Real.log (1 / α)) + ‖μ‖) ^ 2
      ((96 * Kmat) ^ 2 / ζ ^ 2 + 96 * Kmat / ζ) *
        ((d : ℝ) * Real.log 81 + Real.log (2 / δ)) ≤ (n : ℝ)) :
    P.real {ω | ζ ≤ Matrix.spectralNorm (empiricalSecondMomentMatrix (fun i ↦ x i ω) -
        obsSecondMomentMatrix D wStar SStar)} ≤ δ := by
  set μ := ∫ x', x' ∂D; set Kmat := 4 * (σ * Real.sqrt (1 + Real.log (1 / α)) + ‖μ‖) ^ 2
  set t := (d : ℝ) * Real.log 81 + Real.log (2 / δ)
  have ht_pos : 0 < t := add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg d)
    (Real.log_nonneg (by norm_num))) (Real.log_pos ((one_lt_div hδ0).mpr (by linarith)))
  have hlt : 24 * Kmat * (Real.sqrt (t / n) + t / n) < ζ := mul_sqrt_add_div_lt_of_sample_le
    (mul_pos (by norm_num) (K_mat_pos hmass.1 hmass.2.1 hsg.1 μ)) hζ ht_pos hn
    (by rwa [show 4 * (24 * Kmat) = 96 * Kmat by ring])
  refine (measureReal_mono (fun _ hω ↦ hlt.trans_le hω) (measure_ne_top _ _)).trans
    ((measureReal_spectralNorm_empiricalSecondMoment_sub_tail hS hmass hmom hsg hn hindep hlaw
      ht_pos).trans_eq ?_)
  have hexp : Real.exp (-t) = (81 : ℝ)⁻¹ ^ d * (δ / 2) := by
    dsimp only [t]
    rw [neg_add, Real.exp_add, ← mul_neg, Real.exp_nat_mul, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 81), Real.exp_neg,
      Real.exp_log (div_pos two_pos hδ0), inv_div]
  rw [hexp, show 2 * (81 : ℝ) ^ d * ((81 : ℝ)⁻¹ ^ d * (δ / 2)) =
      ((81 : ℝ) * (81 : ℝ)⁻¹) ^ d * δ by rw [mul_pow]; ring,
    mul_inv_cancel₀ (by norm_num), one_pow, one_mul]

/-- **Lemma E.4 (`lem:wHatWTidleCloseness`, general $0 < \rho$, `main.tex` L3487/L3598)**:
Under Assumptions 1--4, for $n$ i.i.d.\ samples from `truncatedModelMeasure D wStar SStar`
satisfying the vector and matrix sample-complexity bounds,
$\Pr(\|\widehat{w} - \tilde{w}\|_2 \le \frac{3\Lambda}{2\rho^2\alpha} + 3) \ge 1 - \delta$. -/
theorem measureReal_norm_olsEstimator_sub_wTilde_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ}
    {α Λ M ρ σ : ℝ} (hS : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M)
    (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ) (hsg : IsSubGaussianFeature D σ)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {y : Fin n → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (x i ω, y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (x i ω, y i ω)) (truncatedModelMeasure D wStar SStar) P)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsample_vec : let μ := ∫ x', x' ∂D
      let K := 48 * (1 + ‖wStar‖) * (σ ^ 2 * (1 + Real.log (1 / α)) + ‖μ‖ ^ 2)
      ((48 * K) ^ 2 * (d : ℝ) / (ρ ^ 2) ^ 2 + 48 * K * Real.sqrt d / ρ ^ 2) *
        Real.log (2 * max (d : ℝ) 1 / (δ / 2)) ≤ (n : ℝ))
    (hsample_mat : let μ := ∫ x', x' ∂D
      let Kmat := 4 * (σ * Real.sqrt (1 + Real.log (1 / α)) + ‖μ‖) ^ 2
      let ζm := ρ ^ 2 / (2 * (1 + ‖wStar‖))
      ((96 * Kmat) ^ 2 / ζm ^ 2 + 96 * Kmat / ζm) *
        ((d : ℝ) * Real.log 81 + Real.log (2 / (δ / 2))) ≤ (n : ℝ)) :
    P.real {ω | 3 * Λ / (2 * ρ ^ 2 * α) + 3 <
        ‖olsEstimator (fun i ↦ x i ω) (fun i ↦ y i ω) - wTilde D wStar SStar‖} ≤ δ ∧
      1 - δ ≤ P.real {ω | ‖olsEstimator (fun i ↦ x i ω) (fun i ↦ y i ω) -
        wTilde D wStar SStar‖ ≤ 3 * Λ / (2 * ρ ^ 2 * α) + 3} := by
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hcons.1
  have hvec := measureReal_norm_empiricalCrossMoment_sub_le hS hmass hsg hn hindep hlaw hρ2
    (half_pos hδ0) (by linarith) hsample_vec
  have hmat := measureReal_spectralNorm_empiricalSecondMoment_sub_le hS hmass hmom hsg hn
    (hindep.comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst)) (fun i ↦
      (hasLaw_fst_truncatedModelMeasure D wStar SStar).comp (hlaw i)) (by positivity)
    (half_pos hδ0) (by linarith) hsample_mat
  dsimp only [Function.comp_def] at hmat; set Sig := obsSecondMomentMatrix D wStar SStar
  set nu := obsCrossMoment D wStar SStar; have hSig_pd := obsSecondMomentMatrix_posDef hS hmom hcons
  have hw_tilde := norm_wTilde_sub_wStar_le hS hmass hmom hcons
  set empW : Ω → Euc d := fun ω ↦ olsEstimator (fun i ↦ x i ω) (fun i ↦ y i ω)
  have hbad_sub : {ω | 3 * Λ / (2 * ρ ^ 2 * α) + 3 < ‖empW ω - wTilde D wStar SStar‖} ⊆
      {ω | ρ ^ 2 ≤ ‖empiricalCrossMoment (fun i ↦ x i ω) (fun i ↦ y i ω) - nu‖} ∪ {ω | ρ ^ 2 /
        (2 * (1 + ‖wStar‖)) ≤ Matrix.spectralNorm (empiricalSecondMomentMatrix (fun i ↦ x i ω) -
          Sig)} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω
    by_contra hnot; simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hnot
    rcases hnot with ⟨h1, h2⟩; set hSig := empiricalSecondMomentMatrix (fun i ↦ x i ω)
    set hnu := empiricalCrossMoment (fun i ↦ x i ω) (fun i ↦ y i ω)
    have hquad_hSig : ∀ v, (ρ ^ 2 / 2) * ‖v‖ ^ 2 ≤ ⟪v, hSig.toEuclideanLin v⟫_ℝ := fun v ↦ by
      have hSq : ρ ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, Sig.toEuclideanLin v⟫_ℝ := by
        rw [inner_obsSecondMomentMatrix_toEuclideanLin hS hmom v v]
        simpa only [sq, real_inner_comm] using hcons.2 v
      have hda : |⟪v, (hSig - Sig).toEuclideanLin v⟫_ℝ| ≤ (ρ ^ 2 / 2) * ‖v‖ ^ 2 :=
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (Matrix.norm_toEuclideanLin_le_spectralNorm _ _) (norm_nonneg v))).trans
          ((mul_le_mul_of_nonneg_right (h2.le.trans (div_le_div_of_nonneg_left hρ2.le
            zero_lt_two (by linarith [norm_nonneg wStar]))) (sq_nonneg _)).trans_eq' (by ring))
      linarith [(abs_le.mp hda).1, show ⟪v, hSig.toEuclideanLin v⟫_ℝ = ⟪v, Sig.toEuclideanLin v⟫_ℝ
        + ⟪v, (hSig - Sig).toEuclideanLin v⟫_ℝ by
          rw [← inner_add_right, ← LinearMap.add_apply, ← map_add, add_sub_cancel]]
    have hhSig_pd : hSig.PosDef := posDef_of_isSymm_of_quad_ge (by
      ext i j
      simp only [hSig, empiricalSecondMomentMatrix_def, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) (half_pos hρ2) hquad_hSig
    have hdiff_id : empW ω - wTilde D wStar SStar = hSig⁻¹.toEuclideanLin
        ((hnu - nu) + (Sig - hSig).toEuclideanLin (wTilde D wStar SStar)) := by
      conv_lhs => dsimp only [empW]; rw [olsEstimator_def, ← inv_toEuclideanLin_cancel hhSig_pd
        (wTilde D wStar SStar), ← map_sub hSig⁻¹.toEuclideanLin]
      congr 1; rw [map_sub, LinearMap.sub_apply, wTilde_def, toEuclideanLin_inv_cancel hSig_pd nu]
      abel
    have hterm_sp : Matrix.spectralNorm (Sig - hSig) * ‖wTilde D wStar SStar‖ ≤
        ρ ^ 2 / 2 + 3 * Λ / (4 * α) := by
      have hc_nn : 0 ≤ 3 * Λ / (2 * ρ ^ 2 * α) :=
        div_nonneg (mul_nonneg (by norm_num) hmom.1) (mul_nonneg (by positivity) hmass.1.le)
      have hwT : ‖wTilde D wStar SStar‖ ≤ (1 + ‖wStar‖) * (1 + 3 * Λ / (2 * ρ ^ 2 * α)) := by
        have htri := norm_add_le (wTilde D wStar SStar - wStar) wStar
        rw [sub_add_cancel] at htri
        nlinarith [norm_nonneg wStar, hc_nn, hw_tilde]
      exact (mul_le_mul ((Matrix.spectralNorm_sub_rev _ _).trans_le h2.le) hwT (norm_nonneg _)
        (by positivity)).trans_eq (by
          have h1w : 0 < 1 + ‖wStar‖ := by positivity
          field_simp [hcons.1.ne', hmass.1.ne', h1w.ne']; ring)
    have hsum : ‖(hnu - nu) + (Sig - hSig).toEuclideanLin (wTilde D wStar SStar)‖ ≤
        3 * ρ ^ 2 / 2 + 3 * Λ / (4 * α) := by
      have hlin := (Matrix.norm_toEuclideanLin_le_spectralNorm (Sig - hSig)
        (wTilde D wStar SStar)).trans hterm_sp
      linarith [norm_add_le (hnu - nu) ((Sig - hSig).toEuclideanLin (wTilde D wStar SStar)), h1]
    exact absurd hω (not_lt.mpr <| by
      rw [hdiff_id]; exact ((norm_inv_toEuclideanLin_le_of_quad_ge hhSig_pd (half_pos hρ2)
        hquad_hSig _).trans (mul_le_mul_of_nonneg_left hsum (by positivity))).trans_eq
        (by field_simp [hcons.1.ne', hmass.1.ne']; ring))
  exact measureReal_le_and_ge (((measureReal_mono hbad_sub (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)).trans (by linarith))

/-- **Lemma E.4 (`lem:wHatWTidleCloseness`, $\rho \le 1$ form, `main.tex` L3487)**:
When $\rho \le 1$, $\rho^2 \alpha \le \Lambda$ (for $d \ge 1$), giving
$\Pr(\|\widehat{w} - \tilde{w}\|_2 \le \frac{9\Lambda}{2\rho^2\alpha}) \ge 1 - \delta$. -/
theorem measureReal_norm_olsEstimator_sub_wTilde_le_of_rho_le_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ}
    {α Λ M ρ σ : ℝ} (hS : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M)
    (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ) (hρ1 : ρ ≤ 1)
    (hsg : IsSubGaussianFeature D σ) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {y : Fin n → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (x i ω, y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (x i ω, y i ω)) (truncatedModelMeasure D wStar SStar) P)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsample_vec : let μ := ∫ x', x' ∂D
      let K := 48 * (1 + ‖wStar‖) * (σ ^ 2 * (1 + Real.log (1 / α)) + ‖μ‖ ^ 2)
      ((48 * K) ^ 2 * (d : ℝ) / (ρ ^ 2) ^ 2 + 48 * K * Real.sqrt d / ρ ^ 2) *
        Real.log (2 * max (d : ℝ) 1 / (δ / 2)) ≤ (n : ℝ))
    (hsample_mat : let μ := ∫ x', x' ∂D
      let Kmat := 4 * (σ * Real.sqrt (1 + Real.log (1 / α)) + ‖μ‖) ^ 2
      let ζm := ρ ^ 2 / (2 * (1 + ‖wStar‖))
      ((96 * Kmat) ^ 2 / ζm ^ 2 + 96 * Kmat / ζm) *
        ((d : ℝ) * Real.log 81 + Real.log (2 / (δ / 2))) ≤ (n : ℝ)) :
    P.real {ω | 9 * Λ / (2 * ρ ^ 2 * α) <
        ‖olsEstimator (fun i ↦ x i ω) (fun i ↦ y i ω) - wTilde D wStar SStar‖} ≤ δ ∧
      1 - δ ≤ P.real {ω | ‖olsEstimator (fun i ↦ x i ω) (fun i ↦ y i ω) -
        wTilde D wStar SStar‖ ≤ 9 * Λ / (2 * ρ ^ 2 * α)} := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hnn : 0 ≤ 9 * Λ / (2 * ρ ^ 2 * α) :=
      div_nonneg (mul_nonneg (by norm_num) hmom.1) (mul_nonneg (by positivity) hmass.1.le)
    have h0 : ∀ ω, ‖olsEstimator (fun i ↦ x i ω) (fun i ↦ y i ω) - wTilde D wStar SStar‖ = 0 :=
      fun ω ↦ by
        rw [Subsingleton.elim (olsEstimator _ _) (wTilde D wStar SStar), sub_self, norm_zero]
    simp [h0, not_lt.mpr hnn, hnn, hδ0.le]
  · set e0 : Euc d := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    have he0 : ‖e0‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, hd⟩
    have h2 := integral_obsFeatureMeasure_bounds (wStar := wStar) hS hmass
      (hmom.2.2.1 e0).integrable_sq (fun _ ↦ sq_nonneg _)
    have hcons_e0 : ρ ^ 2 ≤ ∫ x, ⟪x, e0⟫_ℝ ^ 2 ∂(obsFeatureMeasure D wStar SStar) := by
      simpa [he0, real_inner_comm] using hcons.2 e0
    have hsq : ρ ^ 2 * α ≤ Λ ^ 2 := (le_div_iff₀ hmass.1).mp <| (hcons_e0.trans h2.2.1).trans
      ((h2.2.2.trans (mul_le_mul_of_nonneg_left (hmom.2.2.2.2 e0 he0).1
        (one_div_nonneg.mpr hmass.1.le))).trans_eq (by ring))
    have hle : ρ ^ 2 * α ≤ Λ := by
      rcases le_or_gt Λ 1 with hΛ1 | hΛ1
      · exact hsq.trans (by nlinarith [hmom.1])
      · exact (mul_le_mul (by nlinarith [hcons.1] : ρ ^ 2 ≤ 1) hmass.2.1 hmass.1.le
          zero_le_one).trans (by linarith)
    have hbound : 3 * Λ / (2 * ρ ^ 2 * α) + 3 ≤ 9 * Λ / (2 * ρ ^ 2 * α) := by
      have h3 := (le_div_iff₀ (mul_pos (sq_pos_of_pos hcons.1) hmass.1)).mpr (by linarith :
        3 * (ρ ^ 2 * α) ≤ 3 * Λ)
      linarith [h3.trans_eq (by ring : 3 * Λ / (ρ ^ 2 * α) = 6 * Λ / (2 * ρ ^ 2 * α)),
        show 3 * Λ / (2 * ρ ^ 2 * α) + 6 * Λ / (2 * ρ ^ 2 * α) = 9 * Λ / (2 * ρ ^ 2 * α) by ring]
    obtain ⟨hb, hg⟩ := measureReal_norm_olsEstimator_sub_wTilde_le hS hmass hmom hcons hsg hn
      hindep hlaw hδ0 hδ1 hsample_vec hsample_mat
    exact ⟨(measureReal_mono (fun _ hω ↦ hbound.trans_lt hω) (measure_ne_top _ _)).trans hb,
      hg.trans (measureReal_mono (fun _ hω ↦ hω.trans hbound) (measure_ne_top _ _))⟩

/-- **Lemma 3.7 (`lem:wHatWStarCloseness`, general $0 < \rho$, `main.tex` L2218)**:
Triangle inequality giving $\|\widehat{w} - w^\star\|_2 \le \frac{3\Lambda}{\rho^2 \alpha} + 3$
with probability at least $1 - \delta$. -/
theorem measureReal_norm_olsEstimator_sub_wStar_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ}
    {α Λ M ρ σ : ℝ} (hS : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M)
    (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ) (hsg : IsSubGaussianFeature D σ)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {y : Fin n → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (x i ω, y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (x i ω, y i ω)) (truncatedModelMeasure D wStar SStar) P)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsample_vec : let μ := ∫ x', x' ∂D
      let K := 48 * (1 + ‖wStar‖) * (σ ^ 2 * (1 + Real.log (1 / α)) + ‖μ‖ ^ 2)
      ((48 * K) ^ 2 * (d : ℝ) / (ρ ^ 2) ^ 2 + 48 * K * Real.sqrt d / ρ ^ 2) *
        Real.log (2 * max (d : ℝ) 1 / (δ / 2)) ≤ (n : ℝ))
    (hsample_mat : let μ := ∫ x', x' ∂D
      let Kmat := 4 * (σ * Real.sqrt (1 + Real.log (1 / α)) + ‖μ‖) ^ 2
      let ζm := ρ ^ 2 / (2 * (1 + ‖wStar‖))
      ((96 * Kmat) ^ 2 / ζm ^ 2 + 96 * Kmat / ζm) *
        ((d : ℝ) * Real.log 81 + Real.log (2 / (δ / 2))) ≤ (n : ℝ)) :
    P.real {ω | 3 * Λ / (ρ ^ 2 * α) + 3 <
        ‖olsEstimator (fun i ↦ x i ω) (fun i ↦ y i ω) - wStar‖} ≤ δ ∧
      1 - δ ≤ P.real {ω | ‖olsEstimator (fun i ↦ x i ω) (fun i ↦ y i ω) - wStar‖ ≤
        3 * Λ / (ρ ^ 2 * α) + 3} :=
  let ⟨hb, hg⟩ := measureReal_norm_olsEstimator_sub_wTilde_le hS hmass hmom hcons hsg hn
    hindep hlaw hδ0 hδ1 hsample_vec hsample_mat
  measureReal_sub_le_of_add_bound hb hg (norm_wTilde_sub_wStar_le hS hmass hmom hcons) (by ring)

/-- **Lemma 3.7 (`lem:wHatWStarCloseness`, $\rho \le 1$ form, `main.tex` L2218)**:
When $\rho \le 1$, $\Pr(\|\widehat{w} - w^\star\|_2 \le \frac{6\Lambda}{\rho^2 \alpha})
\ge 1 - \delta$. -/
theorem measureReal_norm_olsEstimator_sub_wStar_le_of_rho_le_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ}
    {α Λ M ρ σ : ℝ} (hS : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M)
    (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ) (hρ1 : ρ ≤ 1)
    (hsg : IsSubGaussianFeature D σ) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {y : Fin n → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (x i ω, y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (x i ω, y i ω)) (truncatedModelMeasure D wStar SStar) P)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsample_vec : let μ := ∫ x', x' ∂D
      let K := 48 * (1 + ‖wStar‖) * (σ ^ 2 * (1 + Real.log (1 / α)) + ‖μ‖ ^ 2)
      ((48 * K) ^ 2 * (d : ℝ) / (ρ ^ 2) ^ 2 + 48 * K * Real.sqrt d / ρ ^ 2) *
        Real.log (2 * max (d : ℝ) 1 / (δ / 2)) ≤ (n : ℝ))
    (hsample_mat : let μ := ∫ x', x' ∂D
      let Kmat := 4 * (σ * Real.sqrt (1 + Real.log (1 / α)) + ‖μ‖) ^ 2
      let ζm := ρ ^ 2 / (2 * (1 + ‖wStar‖))
      ((96 * Kmat) ^ 2 / ζm ^ 2 + 96 * Kmat / ζm) *
        ((d : ℝ) * Real.log 81 + Real.log (2 / (δ / 2))) ≤ (n : ℝ)) :
    P.real {ω | 6 * Λ / (ρ ^ 2 * α) <
        ‖olsEstimator (fun i ↦ x i ω) (fun i ↦ y i ω) - wStar‖} ≤ δ ∧
      1 - δ ≤ P.real {ω | ‖olsEstimator (fun i ↦ x i ω) (fun i ↦ y i ω) - wStar‖ ≤
        6 * Λ / (ρ ^ 2 * α)} :=
  let ⟨hb, hg⟩ := measureReal_norm_olsEstimator_sub_wTilde_le_of_rho_le_one hS hmass hmom hcons
    hρ1 hsg hn hindep hlaw hδ0 hδ1 hsample_vec hsample_mat
  measureReal_sub_le_of_add_bound hb hg (norm_wTilde_sub_wStar_le hS hmass hmom hcons) (by ring)

/-- **Projection ball coverage (general $0 < \rho$, radius $3\Lambda / (\rho^2 \alpha) + 3$)**:
The true parameter $w^\star$ lies in $\overline{B}(\widehat{w}, 3\Lambda / (\rho^2 \alpha) + 3)$
with probability at least $1 - \delta$. -/
theorem measureReal_wStar_mem_projectionBall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ}
    {α Λ M ρ σ : ℝ} (hS : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M)
    (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ) (hsg : IsSubGaussianFeature D σ)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {y : Fin n → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (x i ω, y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (x i ω, y i ω)) (truncatedModelMeasure D wStar SStar) P)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsample_vec : let μ := ∫ x', x' ∂D
      let K := 48 * (1 + ‖wStar‖) * (σ ^ 2 * (1 + Real.log (1 / α)) + ‖μ‖ ^ 2)
      ((48 * K) ^ 2 * (d : ℝ) / (ρ ^ 2) ^ 2 + 48 * K * Real.sqrt d / ρ ^ 2) *
        Real.log (2 * max (d : ℝ) 1 / (δ / 2)) ≤ (n : ℝ))
    (hsample_mat : let μ := ∫ x', x' ∂D
      let Kmat := 4 * (σ * Real.sqrt (1 + Real.log (1 / α)) + ‖μ‖) ^ 2
      let ζm := ρ ^ 2 / (2 * (1 + ‖wStar‖))
      ((96 * Kmat) ^ 2 / ζm ^ 2 + 96 * Kmat / ζm) *
        ((d : ℝ) * Real.log 81 + Real.log (2 / (δ / 2))) ≤ (n : ℝ)) :
    1 - δ ≤ P.real {ω | wStar ∈ Metric.closedBall
        (olsEstimator (fun i ↦ x i ω) (fun i ↦ y i ω)) (3 * Λ / (ρ ^ 2 * α) + 3)} :=
  (measureReal_norm_olsEstimator_sub_wStar_le hS hmass hmom hcons hsg hn hindep hlaw hδ0 hδ1
    hsample_vec hsample_mat).2.trans_eq <| congrArg P.real <| Set.ext fun _ ↦ by
      simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]

/-- **Projection ball coverage (`eq:projectionSetDefinition`, `main.tex` L2239)**:
When $\rho \le 1$, $w^\star \in \text{projectionBall}(\widehat{w}, \Lambda, \rho, \alpha)$ with
probability at least $1 - \delta$. -/
theorem measureReal_wStar_mem_projectionBall_of_rho_le_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ}
    {α Λ M ρ σ : ℝ} (hS : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M)
    (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ) (hρ1 : ρ ≤ 1)
    (hsg : IsSubGaussianFeature D σ) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {y : Fin n → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (x i ω, y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (x i ω, y i ω)) (truncatedModelMeasure D wStar SStar) P)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsample_vec : let μ := ∫ x', x' ∂D
      let K := 48 * (1 + ‖wStar‖) * (σ ^ 2 * (1 + Real.log (1 / α)) + ‖μ‖ ^ 2)
      ((48 * K) ^ 2 * (d : ℝ) / (ρ ^ 2) ^ 2 + 48 * K * Real.sqrt d / ρ ^ 2) *
        Real.log (2 * max (d : ℝ) 1 / (δ / 2)) ≤ (n : ℝ))
    (hsample_mat : let μ := ∫ x', x' ∂D
      let Kmat := 4 * (σ * Real.sqrt (1 + Real.log (1 / α)) + ‖μ‖) ^ 2
      let ζm := ρ ^ 2 / (2 * (1 + ‖wStar‖))
      ((96 * Kmat) ^ 2 / ζm ^ 2 + 96 * Kmat / ζm) *
        ((d : ℝ) * Real.log 81 + Real.log (2 / (δ / 2))) ≤ (n : ℝ)) :
    1 - δ ≤ P.real {ω | wStar ∈
        projectionBall (olsEstimator (fun i ↦ x i ω) (fun i ↦ y i ω)) Λ ρ α} :=
  (measureReal_norm_olsEstimator_sub_wStar_le_of_rho_le_one hS hmass hmom hcons hρ1 hsg hn hindep
    hlaw hδ0 hδ1 hsample_vec hsample_mat).2.trans_eq <| congrArg P.real <| Set.ext fun _ ↦ by
      simp only [Set.mem_ofPred_eq, mem_projectionBall_iff, dist_eq_norm, norm_sub_rev]

end WarmStartConcentration

end Papers.arxiv_2602_12534

end
