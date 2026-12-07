module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinglong Zhao, "Optimal Control Variates
   for Survey Sampling and Causal Inference", arXiv:2608.15333 (v2),
   https://arxiv.org/abs/2608.15333v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15333.SurveySamplingDesign

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Optimal Survey Control Variates and Connections to Classical Estimators

Optimal linear-basis control variates under superpopulation i.i.d. outcome uncertainty, quadratic
non-degeneracy of the scaled principal-eigenvector basis, algebraic equivalences with Hájek,
normalized, augmented inverse-probability-weighted (AIPW), and targeted maximum-likelihood (TMLE)
estimators via the inverse-probability-weighting (IPW) basis, asymptotic convergence of the optimal
basis to the IPW basis under Bernoulli sampling, and exact variance elimination under constant
outcomes from Jinglong Zhao, *"Optimal Control Variates for Survey Sampling and Causal Inference"*
(`arXiv:2608.15333v2`), under standard Lean axioms.

## Main declarations

- Known-outcome remark & scale invariance: `variance_surveyCV_opt_smul`,
  `variance_surveyCV_opt_piInv_mulVec_eq_zero`, `variance_surveyCV_opt_div_surveyPi_eq_zero`,
  `variance_surveyCV_opt_piInv_mulVec_le`.
- Superpopulation optimal basis: `surveyOutcomeSecondMoment`, `surveyM`, `surveyOptBasis`,
  `integral_variance_reduction_surveyCV_opt_eq`, `integral_variance_reduction_surveyCV_opt_le`,
  `integral_variance_reduction_surveyOptBasis_eq`, `integral_variance_surveyCV_surveyOptBasis_le`,
  `dotProduct_surveyOptBasis_sqrt_eq_of_eigenvalue_pos`,
  `dotProduct_surveyOptBasis_sqrt_eq_of_posDef`,
  `exists_surveyOptBasis_quad_ne_natCast_of_eigenvalue_zero`,
  `exists_surveyOptBasis_posDef_witness`.
- Connections via the IPW basis: `surveyIPWBasis`, `surveyHatOne`, `surveyHajek`,
  `surveyHajek_eq_surveyCV`, `surveyHajekFirstOrder`,
  `surveyGammaHat_bernoulli_surveyIPWBasis_eq`, `surveyGammaHat_bernoulli_const_eq_surveyHT`,
  `surveyPlugInCV_bernoulli_const_eq_surveyHajekFirstOrder`, `surveyNormalized`,
  `surveyNormalizedFirstOrder`, `surveyNormalizedFirstOrder_eq`, `surveyGammaNormalized`,
  `surveyAIPW`, `surveyAIPW_const_eq_surveyCV`, `surveyTMLEFluctuation`, `surveyTMLE`,
  `surveyTMLE_score_eq_zero`, `surveyTMLEFluctuation_hajek_eq_zero`, `surveyTMLE_hajek_eq`.
- Efficiency gains & noiseless outcomes: `surveyNormalizedConst`, `surveyNormalizedConst_spec`,
  `norm_surveyOptBasis_sub_surveyIPWBasis_le`, `tendsto_surveyOptBasis_sub_surveyIPWBasis`,
  `tendsto_surveyOptBasis_surveyNormalizedConst_sub_surveyIPWBasis`,
  `variance_surveyCV_opt_noiseless_eq_zero`, `variance_surveyCV_opt_noiseless_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.15333v2`):
- Section 2.4 (`main.tex:543–624`) and Sections EC.5.3–EC.5.4
  (`main.tex:2650–2777`): known-outcome remark (`main.tex:547–552`), Assumption 3, Theorem 2, and
  Proposition 1.
- Section 2.5 (`main.tex:634–785`) and Sections EC.5.5–EC.5.6 (`main.tex:2781–2893`): IPW basis,
  Hájek, normalized, AIPW, and TMLE estimators, Proposition 2, and Corollary 1.

## Formalization notes

- Proposition 1 (`main.tex:610`) states `a*ᵀ Σ a* = n` for
  `a* = √n Σ^{-1/2} u_1(M)` without assuming `λ_1(M) > 0` (or positive definiteness of `Σ`),
  whereas its proof (`main.tex:2766`) invokes Lemma EC.6 (`u_1(M) ∈ range(Σ)`),
  which requires `λ_1(M) > 0`. Under deterministic inclusion `π_i = 1` (satisfying Assumptions 1
  and 3 with `Σ = 0`), `λ_1(M) = 0` and `a*ᵀ Σ a* = 0 ≠ n`
  (`exists_surveyOptBasis_quad_ne_natCast_of_eigenvalue_zero`). Formalized under
  `0 < sortedEigenvalue (surveyM P W μ σ_sq) ⟨0, hn⟩`
  (`dotProduct_surveyOptBasis_sqrt_eq_of_eigenvalue_pos`) and under `(surveyCovMatrix P W).PosDef`
  (`dotProduct_surveyOptBasis_sqrt_eq_of_posDef`); see `Papers/arxiv_2608_15333/README.md`
  (`## Formalization Notes`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2608_15333

private lemma dotProduct_mulVec_left_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (x y : Fin n → ℝ) : dotProduct (A.mulVec x) y = dotProduct x (A.mulVec y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]

/-! ### 1. Scale Invariance and Infeasible Known-Outcome Zero-Variance Basis -/

section KnownOutcomes
variable {Ω : Type*} {n : ℕ} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Fin n → Ω → Bool}

/-- Scale invariance of the optimal-coefficient control variate variance under `c • a` (`c ≠ 0`). -/
theorem variance_surveyCV_opt_smul (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hπ : ∀ i, 0 < surveyPi P W i) (Y a : Fin n → ℝ) {c : ℝ} (hc : c ≠ 0) :
    variance (surveyCV P W Y (c • a) (surveyOptGamma P W Y (c • a))) P =
      variance (surveyCV P W Y a (surveyOptGamma P W Y a)) P := by
  rw [variance_surveyCV_opt_eq hn hW hπ Y (c • a), variance_surveyCV_opt_eq hn hW hπ Y a]; congr 2
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_pow, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Infeasible known-outcome variance elimination: setting `a = Π⁻¹ Y` yields
`variance (surveyCV P W Y a (surveyOptGamma P W Y a)) P = 0` unconditionally. -/
theorem variance_surveyCV_opt_piInv_mulVec_eq_zero (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hπ : ∀ i, 0 < surveyPi P W i) (Y : Fin n → ℝ) :
    variance (surveyCV P W Y ((surveyPiMatrix P W)⁻¹.mulVec Y)
      (surveyOptGamma P W Y ((surveyPiMatrix P W)⁻¹.mulVec Y))) P = 0 := by
  let a := (surveyPiMatrix P W)⁻¹.mulVec Y
  have h1 : dotProduct Y
      (((surveyPiMatrix P W)⁻¹ * surveyCovMatrix P W * (surveyPiMatrix P W)⁻¹).mulVec Y) =
      dotProduct a ((surveyCovMatrix P W).mulVec a) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← dotProduct_mulVec_left_symm (isSymm_surveyPiMatrix_inv P W)]
  have h2 : dotProduct Y (((surveyPiMatrix P W)⁻¹ * surveyCovMatrix P W).mulVec a) =
      dotProduct a ((surveyCovMatrix P W).mulVec a) := by
    rw [← Matrix.mulVec_mulVec, ← dotProduct_mulVec_left_symm (isSymm_surveyPiMatrix_inv P W)]
  rw [variance_surveyCV_opt_eq hn hW hπ Y a, h1, h2]
  by_cases hq : dotProduct a ((surveyCovMatrix P W).mulVec a) = 0
  · simp [hq]
  · field_simp [hq]; ring

/-- Coordinatewise form of known-outcome variance elimination at `fun i ↦ Y i / surveyPi P W i`. -/
theorem variance_surveyCV_opt_div_surveyPi_eq_zero (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hπ : ∀ i, 0 < surveyPi P W i) (Y : Fin n → ℝ) :
    variance (surveyCV P W Y (fun i ↦ Y i / surveyPi P W i)
      (surveyOptGamma P W Y (fun i ↦ Y i / surveyPi P W i))) P = 0 := by
  rw [← mulVec_surveyPiMatrix_inv hπ Y]; exact variance_surveyCV_opt_piInv_mulVec_eq_zero hn hW hπ Y

/-- Global variance optimality of the infeasible known-outcome basis `a = Π⁻¹ Y`. -/
theorem variance_surveyCV_opt_piInv_mulVec_le (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hπ : ∀ i, 0 < surveyPi P W i) (Y b : Fin n → ℝ) :
    variance (surveyCV P W Y ((surveyPiMatrix P W)⁻¹.mulVec Y)
      (surveyOptGamma P W Y ((surveyPiMatrix P W)⁻¹.mulVec Y))) P ≤
      variance (surveyCV P W Y b (surveyOptGamma P W Y b)) P := by
  rw [variance_surveyCV_opt_piInv_mulVec_eq_zero hn hW hπ Y]; exact variance_nonneg _ P

end KnownOutcomes

/-! ### 2. Optimal Control Variate Basis under i.i.d. Outcomes -/

section OptimalBasisDefs

/-- Superpopulation second-moment matrix $\sigma^2 I_n + \mu^2 \mathbf{1}_n \mathbf{1}_n^\top$. -/
def surveyOutcomeSecondMoment {n : ℕ} (μ σ_sq : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ (if i = j then σ_sq else 0) + μ ^ 2
theorem surveyOutcomeSecondMoment_def {n : ℕ} (μ σ_sq : ℝ) :
    surveyOutcomeSecondMoment (n := n) μ σ_sq =
      fun i j ↦ (if i = j then σ_sq else 0) + μ ^ 2 := by rfl
@[simp, grind =] theorem surveyOutcomeSecondMoment_apply {n : ℕ} (μ σ_sq : ℝ) (i j : Fin n) :
    surveyOutcomeSecondMoment μ σ_sq i j = (if i = j then σ_sq else 0) + μ ^ 2 := by rfl

/-- Decomposition `surveyOutcomeSecondMoment μ σ_sq = σ_sq • 1 + μ ^ 2 • vecMulVec 1 1`. -/
theorem surveyOutcomeSecondMoment_eq_smul_one_add {n : ℕ} (μ σ_sq : ℝ) :
    surveyOutcomeSecondMoment (n := n) μ σ_sq = σ_sq • (1 : Matrix (Fin n) (Fin n) ℝ) +
      μ ^ 2 • Matrix.vecMulVec (fun _ : Fin n ↦ (1 : ℝ)) (fun _ : Fin n ↦ (1 : ℝ)) := by
  ext i j; by_cases hij : i = j <;> simp [hij, Matrix.vecMulVec_apply]

/-- Symmetry of `surveyOutcomeSecondMoment μ σ_sq`. -/
theorem isSymm_surveyOutcomeSecondMoment {n : ℕ} (μ σ_sq : ℝ) :
    (surveyOutcomeSecondMoment (n := n) μ σ_sq).IsSymm := by ext i j; simp [eq_comm]

/-- Positive semidefiniteness of `surveyOutcomeSecondMoment μ σ_sq` when `0 ≤ σ_sq`. -/
theorem posSemidef_surveyOutcomeSecondMoment {n : ℕ} (μ : ℝ) {σ_sq : ℝ} (hσ : 0 ≤ σ_sq) :
    (surveyOutcomeSecondMoment (n := n) μ σ_sq).PosSemidef := by
  let A : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun _ _ ↦ μ
  have heq : surveyOutcomeSecondMoment (n := n) μ σ_sq =
      Matrix.diagonal (fun _ : Fin n ↦ σ_sq) + A * Aᴴ := by
    ext i j; by_cases hij : i = j <;> simp [hij, A, Matrix.mul_apply, sq]
  rw [heq]
  exact (Matrix.PosSemidef.diagonal fun _ ↦ hσ).add (Matrix.posSemidef_self_mul_conjTranspose A)

section DesignMatrices
variable {Ω : Type*} {n : ℕ} [MeasurableSpace Ω]

/-- Symmetric sandwich matrix
$M = \Sigma^{1/2} \Pi^{-1} (\sigma^2 I_n + \mu^2 \mathbf{1}_n \mathbf{1}_n^\top) \Pi^{-1}
\Sigma^{1/2}$ governing expected variance reduction. -/
noncomputable def surveyM (P : Measure Ω) (W : Fin n → Ω → Bool) (μ σ_sq : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  psdSqrt (surveyCovMatrix P W) * (surveyPiMatrix P W)⁻¹ * surveyOutcomeSecondMoment μ σ_sq *
    (surveyPiMatrix P W)⁻¹ * psdSqrt (surveyCovMatrix P W)
theorem surveyM_def (P : Measure Ω) (W : Fin n → Ω → Bool) (μ σ_sq : ℝ) :
    surveyM P W μ σ_sq =
      psdSqrt (surveyCovMatrix P W) * (surveyPiMatrix P W)⁻¹ * surveyOutcomeSecondMoment μ σ_sq *
        (surveyPiMatrix P W)⁻¹ * psdSqrt (surveyCovMatrix P W) := by rfl

private lemma surveyM_eq_sandwich (P : Measure Ω) (W : Fin n → Ω → Bool) (μ σ_sq : ℝ) :
    surveyM P W μ σ_sq = psdSqrt (surveyCovMatrix P W) *
      ((surveyPiMatrix P W)⁻¹ * surveyOutcomeSecondMoment μ σ_sq * (surveyPiMatrix P W)⁻¹) *
      psdSqrt (surveyCovMatrix P W) := by simp only [surveyM_def, Matrix.mul_assoc]

private lemma isSymm_piInv_secondMoment (P : Measure Ω) (W : Fin n → Ω → Bool) (μ σ_sq : ℝ) :
    ((surveyPiMatrix P W)⁻¹ * surveyOutcomeSecondMoment μ σ_sq *
      (surveyPiMatrix P W)⁻¹).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    (isSymm_surveyPiMatrix_inv P W).eq, (isSymm_surveyOutcomeSecondMoment μ σ_sq).eq,
    Matrix.mul_assoc]

/-- Symmetry of `surveyM P W μ σ_sq`. -/
theorem isSymm_surveyM (P : Measure Ω) (W : Fin n → Ω → Bool) (μ σ_sq : ℝ) :
    (surveyM P W μ σ_sq).IsSymm := by
  rw [surveyM_eq_sandwich P W μ σ_sq]
  exact isSymm_psdSqrt_mul_mul_psdSqrt (surveyCovMatrix P W) (isSymm_piInv_secondMoment P W μ σ_sq)

/-- Positive semidefiniteness of `surveyM P W μ σ_sq` whenever `0 ≤ σ_sq`. -/
theorem posSemidef_surveyM (P : Measure Ω) (W : Fin n → Ω → Bool) (μ : ℝ) {σ_sq : ℝ}
    (hσ : 0 ≤ σ_sq) : (surveyM P W μ σ_sq).PosSemidef := by
  rw [surveyM_eq_sandwich]; refine posSemidef_psdSqrt_mul_mul_psdSqrt (surveyCovMatrix P W) ?_
  have h1 : (surveyPiMatrix P W)⁻¹ * surveyOutcomeSecondMoment μ σ_sq * (surveyPiMatrix P W)⁻¹ =
      (surveyPiMatrix P W)⁻¹ * surveyOutcomeSecondMoment μ σ_sq * ((surveyPiMatrix P W)⁻¹)ᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_surveyPiMatrix_inv P W).eq]
  rw [h1]; exact (posSemidef_surveyOutcomeSecondMoment μ hσ).mul_mul_conjTranspose_same _

/-- Optimal linear control variate basis $a^* = c \Sigma^{-1/2} u_1(M)$. -/
noncomputable def surveyOptBasis (P : Measure Ω) (W : Fin n → Ω → Bool) (μ σ_sq c : ℝ)
    (hn : 0 < n) : Fin n → ℝ :=
  c • (psdInvSqrt (surveyCovMatrix P W)).mulVec (sortedEigenvector (surveyM P W μ σ_sq) ⟨0, hn⟩)
theorem surveyOptBasis_def (P : Measure Ω) (W : Fin n → Ω → Bool) (μ σ_sq c : ℝ) (hn : 0 < n) :
    surveyOptBasis P W μ σ_sq c hn = c • (psdInvSqrt (surveyCovMatrix P W)).mulVec
      (sortedEigenvector (surveyM P W μ σ_sq) ⟨0, hn⟩) := by rfl
@[simp, grind =] theorem surveyOptBasis_apply (P : Measure Ω) (W : Fin n → Ω → Bool)
    (μ σ_sq c : ℝ) (hn : 0 < n) (i : Fin n) :
    surveyOptBasis P W μ σ_sq c hn i = c * ((psdInvSqrt (surveyCovMatrix P W)).mulVec
      (sortedEigenvector (surveyM P W μ σ_sq) ⟨0, hn⟩)) i := by rfl

end DesignMatrices
end OptimalBasisDefs

section OptimalBasisTheorems
variable {Ω : Type*} {n : ℕ} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Fin n → Ω → Bool}

private lemma dotProduct_psdSqrt_self_eq (hW : ∀ i, Measurable (W i)) (a : Fin n → ℝ) :
    dotProduct ((psdSqrt (surveyCovMatrix P W)).mulVec a)
        ((psdSqrt (surveyCovMatrix P W)).mulVec a) =
      dotProduct a ((surveyCovMatrix P W).mulVec a) := by
  rw [dotProduct_mulVec_left_symm (isSymm_psdSqrt _), Matrix.mulVec_mulVec,
    psdSqrt_mul_self (posSemidef_surveyCovMatrix hW)]

private lemma surveyM_rayleigh_le (hn : 0 < n) (hW : ∀ i, Measurable (W i)) (μ : ℝ) {σ_sq : ℝ}
    (hσ : 0 ≤ σ_sq) (a : Fin n → ℝ) :
    (1 / (n : ℝ) ^ 2) * (dotProduct ((psdSqrt (surveyCovMatrix P W)).mulVec a)
        ((surveyM P W μ σ_sq).mulVec ((psdSqrt (surveyCovMatrix P W)).mulVec a)) /
      dotProduct a ((surveyCovMatrix P W).mulVec a)) ≤
      sortedEigenvalue (surveyM P W μ σ_sq) ⟨0, hn⟩ / (n : ℝ) ^ 2 := by
  let w := (psdSqrt (surveyCovMatrix P W)).mulVec a
  rw [← dotProduct_psdSqrt_self_eq hW a]
  have hnn_eig := sortedEigenvalue_nonneg_of_posSemidef (posSemidef_surveyM P W μ hσ) ⟨0, hn⟩
  by_cases hw : dotProduct w w = 0
  · simp only [w, hw, div_zero, mul_zero]; exact div_nonneg hnn_eig (sq_nonneg _)
  · have hw_pos := lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)) (Ne.symm hw)
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hw_pos).mpr
      (rayleighQuotient_le_sortedEigenvalue_zero (isSymm_surveyM P W μ σ_sq) hn w)) (sq_nonneg _)

private lemma surveyM_rayleigh_surveyOptBasis_eq (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (μ : ℝ) {σ_sq c : ℝ} (hσ : 0 ≤ σ_sq) (hc : c ≠ 0) :
    let aStar := surveyOptBasis P W μ σ_sq c hn
    (1 / (n : ℝ) ^ 2) * (dotProduct ((psdSqrt (surveyCovMatrix P W)).mulVec aStar)
        ((surveyM P W μ σ_sq).mulVec ((psdSqrt (surveyCovMatrix P W)).mulVec aStar)) /
      dotProduct aStar ((surveyCovMatrix P W).mulVec aStar)) =
      sortedEigenvalue (surveyM P W μ σ_sq) ⟨0, hn⟩ / (n : ℝ) ^ 2 := by
  intro aStar
  let M := surveyM P W μ σ_sq
  have hMsymm := isSymm_surveyM P W μ σ_sq
  have hMpsd := posSemidef_surveyM P W μ hσ
  have hCov : (surveyCovMatrix P W).PosSemidef := posSemidef_surveyCovMatrix hW
  rcases eq_or_lt_of_le (sortedEigenvalue_nonneg_of_posSemidef hMpsd ⟨0, hn⟩) with h0 | hpos
  · refine le_antisymm (surveyM_rayleigh_le hn hW μ hσ aStar) ?_
    rw [← h0, zero_div, ← dotProduct_psdSqrt_self_eq hW aStar]
    let w := (psdSqrt (surveyCovMatrix P W)).mulVec aStar
    have hwM : 0 ≤ dotProduct w (M.mulVec w) := by
      simpa using le_dotProduct_mulVec_of_forall_le_sortedEigenvalue hMsymm
        (sortedEigenvalue_nonneg_of_posSemidef hMpsd) w
    exact mul_nonneg (by positivity)
      (div_nonneg hwM (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)))
  · have hw_eq : (psdSqrt (surveyCovMatrix P W)).mulVec aStar =
        c • sortedEigenvector M ⟨0, hn⟩ := by
      rw [show aStar = surveyOptBasis P W μ σ_sq c hn from rfl, surveyOptBasis_def,
        Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← psdRangeProj_eq_psdSqrt_mul_psdInvSqrt hCov]
      have hpos' : 0 < sortedEigenvalue (psdSqrt (surveyCovMatrix P W) *
          ((surveyPiMatrix P W)⁻¹ * surveyOutcomeSecondMoment μ σ_sq * (surveyPiMatrix P W)⁻¹) *
          psdSqrt (surveyCovMatrix P W)) ⟨0, hn⟩ := by rwa [← surveyM_eq_sandwich]
      have hproj := psdRangeProj_mulVec_sortedEigenvector_of_pos hCov
        (isSymm_piInv_secondMoment P W μ σ_sq) hpos'
      rw [← surveyM_eq_sandwich] at hproj; rw [hproj]
    rw [← dotProduct_psdSqrt_self_eq hW aStar, hw_eq, Matrix.mulVec_smul, smul_dotProduct,
      dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    rcases rayleighQuotient_sortedEigenvector_zero hMsymm hn with ⟨hu1, huM⟩
    rw [hu1, huM, mul_one, ← mul_assoc, ← sq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hc),
      one_div_mul_eq_div]

section IIDIntegrability
variable {ΩY : Type*} [MeasurableSpace ΩY] {PY : Measure ΩY} {Y : Fin n → ΩY → ℝ}

private lemma integrable_quad_iid (hn : 0 < n)
    (hident : ∀ i, IdentDistrib (Y i) (Y ⟨0, hn⟩) PY PY) (hmem : MemLp (Y ⟨0, hn⟩) 2 PY)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun ωY ↦ dotProduct (fun i ↦ Y i ωY) (A.mulVec (fun j ↦ Y j ωY))) PY := by
  have hm : ∀ i, MemLp (Y i) 2 PY := fun i ↦ (hident i).symm.memLp_snd hmem
  have heq : (fun ωY ↦ dotProduct (fun i ↦ Y i ωY) (A.mulVec (fun j ↦ Y j ωY))) =
      fun ωY ↦ ∑ i : Fin n, ∑ j : Fin n, A i j * (Y i ωY * Y j ωY) := by
    ext ωY; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    ((hm i).integrable_mul (hm j)).const_mul (A i j)

private lemma integrable_variance_reduction_iid (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hπ : ∀ i, 0 < surveyPi P W i) (hY_ident : ∀ i, IdentDistrib (Y i) (Y ⟨0, hn⟩) PY PY)
    (hY_mem : MemLp (Y ⟨0, hn⟩) 2 PY) (a : Fin n → ℝ) :
    Integrable (fun ωY ↦ variance (surveyHT P W (fun i ↦ Y i ωY)) P -
      variance (surveyCV P W (fun i ↦ Y i ωY) a (surveyOptGamma P W (fun i ↦ Y i ωY) a)) P) PY := by
  let v := ((surveyPiMatrix P W)⁻¹ * surveyCovMatrix P W).mulVec a
  have hsq : (fun ωY ↦ (dotProduct (fun i ↦ Y i ωY) v) ^ 2) =
      fun ωY ↦ dotProduct (fun i ↦ Y i ωY) ((Matrix.vecMulVec v v).mulVec (fun j ↦ Y j ωY)) := by
    ext ωY; simp only [sq, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [variance_surveyHT_sub_variance_surveyCV_opt_eq hn hW hπ _ a]
  exact ((hsq ▸ integrable_quad_iid hn hY_ident hY_mem (Matrix.vecMulVec v v)).div_const
    _).const_mul _

/-- Integrability of `variance (surveyHT P W (Y · ωY)) P` under square-integrable outcomes. -/
theorem integrable_variance_surveyHT_iid (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hπ : ∀ i, 0 < surveyPi P W i) (hY_ident : ∀ i, IdentDistrib (Y i) (Y ⟨0, hn⟩) PY PY)
    (hY_mem : MemLp (Y ⟨0, hn⟩) 2 PY) :
    Integrable (fun ωY ↦ variance (surveyHT P W (fun i ↦ Y i ωY)) P) PY := by
  simp_rw [variance_surveyHT_eq hW hπ]; exact (integrable_quad_iid hn hY_ident hY_mem _).const_mul _

/-- Integrability of `Var(surveyCV γ*)` under square-integrable outcomes. -/
theorem integrable_variance_surveyCV_opt_iid (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hπ : ∀ i, 0 < surveyPi P W i) (hY_ident : ∀ i, IdentDistrib (Y i) (Y ⟨0, hn⟩) PY PY)
    (hY_mem : MemLp (Y ⟨0, hn⟩) 2 PY) (a : Fin n → ℝ) :
    Integrable (fun ωY ↦ variance (surveyCV P W (fun i ↦ Y i ωY) a
      (surveyOptGamma P W (fun i ↦ Y i ωY) a)) P) PY := by
  have heq : (fun ωY ↦ variance (surveyCV P W (fun i ↦ Y i ωY) a
        (surveyOptGamma P W (fun i ↦ Y i ωY) a)) P) =
      fun ωY ↦ variance (surveyHT P W (fun i ↦ Y i ωY)) P -
        (variance (surveyHT P W (fun i ↦ Y i ωY)) P - variance (surveyCV P W (fun i ↦ Y i ωY) a
          (surveyOptGamma P W (fun i ↦ Y i ωY) a)) P) := by ext ωY; ring
  rw [heq]
  exact (integrable_variance_surveyHT_iid hn hW hπ hY_ident hY_mem).sub
    (integrable_variance_reduction_iid hn hW hπ hY_ident hY_mem a)
end IIDIntegrability

section IIDSuperpopulation
variable {ΩY : Type*} [MeasurableSpace ΩY] {PY : Measure ΩY} [IsProbabilityMeasure PY]
  {Y : Fin n → ΩY → ℝ}

private lemma integral_dotProduct_sq_iid_eq (hn : 0 < n) (hY_meas : ∀ i, Measurable (Y i))
    (hY_indep : iIndepFun Y PY) (hY_ident : ∀ i, IdentDistrib (Y i) (Y ⟨0, hn⟩) PY PY)
    (hY_mem : MemLp (Y ⟨0, hn⟩) 2 PY) (v : Fin n → ℝ) :
    ∫ ωY, (dotProduct (fun i ↦ Y i ωY) v) ^ 2 ∂PY =
      dotProduct v ((surveyOutcomeSecondMoment (∫ ωY, Y ⟨0, hn⟩ ωY ∂PY)
        (variance (Y ⟨0, hn⟩) PY)).mulVec v) := by
  have hm : ∀ i, MemLp (Y i) 2 PY := fun i ↦ (hY_ident i).symm.memLp_snd hY_mem
  have hint (i j : Fin n) : Integrable (fun ωY ↦ (v i * v j) * (Y i ωY * Y j ωY)) PY :=
    ((hm i).integrable_mul (hm j)).const_mul (v i * v j)
  have heq : (fun ωY ↦ (dotProduct (fun i ↦ Y i ωY) v) ^ 2) =
      fun ωY ↦ ∑ i : Fin n, ∑ j : Fin n, (v i * v j) * (Y i ωY * Y j ωY) := by
    ext ωY; simp only [sq, dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq, integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    hint i j]
  simp only [dotProduct, Matrix.mulVec, surveyOutcomeSecondMoment_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_mul_iid_eq hn hY_meas hY_indep hY_ident hY_mem i j]; ring

/-- Exact outer expectation of the design variance reduction `Var(surveyHT) - Var(surveyCV γ*)`
under i.i.d. outcomes in terms of the matrix `surveyM`. -/
theorem integral_variance_reduction_surveyCV_opt_eq (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hπ : ∀ i, 0 < surveyPi P W i) (hY_meas : ∀ i, Measurable (Y i))
    (hY_indep : iIndepFun Y PY) (hY_ident : ∀ i, IdentDistrib (Y i) (Y ⟨0, hn⟩) PY PY)
    (hY_mem : MemLp (Y ⟨0, hn⟩) 2 PY) (a : Fin n → ℝ) :
    let μ := ∫ ωY, Y ⟨0, hn⟩ ωY ∂PY; let σ_sq := variance (Y ⟨0, hn⟩) PY
    ∫ ωY, (variance (surveyHT P W (fun i ↦ Y i ωY)) P - variance (surveyCV P W (fun i ↦ Y i ωY) a
        (surveyOptGamma P W (fun i ↦ Y i ωY) a)) P) ∂PY =
      (1 / (n : ℝ) ^ 2) * (dotProduct ((psdSqrt (surveyCovMatrix P W)).mulVec a)
        ((surveyM P W μ σ_sq).mulVec ((psdSqrt (surveyCovMatrix P W)).mulVec a)) /
        dotProduct a ((surveyCovMatrix P W).mulVec a)) := by
  intro μ σ_sq
  simp_rw [variance_surveyHT_sub_variance_surveyCV_opt_eq hn hW hπ _ a]
  rw [integral_const_mul, integral_div,
    integral_dotProduct_sq_iid_eq hn hY_meas hY_indep hY_ident hY_mem]; congr 2
  have hCov : (surveyCovMatrix P W).PosSemidef := posSemidef_surveyCovMatrix hW
  let w := (psdSqrt (surveyCovMatrix P W)).mulVec a
  have hv : ((surveyPiMatrix P W)⁻¹ * surveyCovMatrix P W).mulVec a =
      ((surveyPiMatrix P W)⁻¹ * psdSqrt (surveyCovMatrix P W)).mulVec w := by
    nth_rw 1 [← psdSqrt_mul_self hCov]; rw [← Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [hv, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm,
    Matrix.transpose_mul, (isSymm_psdSqrt _).eq, (isSymm_surveyPiMatrix_inv P W).eq,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, surveyM_def]
  simp only [Matrix.mul_assoc]; rfl

/-- Global upper bound on expected design variance reduction under i.i.d. outcomes. -/
theorem integral_variance_reduction_surveyCV_opt_le (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hπ : ∀ i, 0 < surveyPi P W i) (hY_meas : ∀ i, Measurable (Y i))
    (hY_indep : iIndepFun Y PY) (hY_ident : ∀ i, IdentDistrib (Y i) (Y ⟨0, hn⟩) PY PY)
    (hY_mem : MemLp (Y ⟨0, hn⟩) 2 PY) (a : Fin n → ℝ) :
    let μ := ∫ ωY, Y ⟨0, hn⟩ ωY ∂PY
    let σ_sq := variance (Y ⟨0, hn⟩) PY
    ∫ ωY, (variance (surveyHT P W (fun i ↦ Y i ωY)) P -
        variance (surveyCV P W (fun i ↦ Y i ωY) a
          (surveyOptGamma P W (fun i ↦ Y i ωY) a)) P) ∂PY ≤
      sortedEigenvalue (surveyM P W μ σ_sq) ⟨0, hn⟩ / (n : ℝ) ^ 2 := by
  intro μ σ_sq
  rw [integral_variance_reduction_surveyCV_opt_eq hn hW hπ hY_meas hY_indep hY_ident hY_mem a]
  exact surveyM_rayleigh_le hn hW μ (variance_nonneg _ PY) a

/-- **Expected variance reduction of `surveyOptBasis`**: under i.i.d. outcomes, for every `c ≠ 0`,
`surveyOptBasis P W μ σ_sq c hn` achieves `sortedEigenvalue (surveyM P W μ σ_sq) ⟨0, hn⟩ / n^2`. -/
theorem integral_variance_reduction_surveyOptBasis_eq (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hπ : ∀ i, 0 < surveyPi P W i) (hY_meas : ∀ i, Measurable (Y i))
    (hY_indep : iIndepFun Y PY) (hY_ident : ∀ i, IdentDistrib (Y i) (Y ⟨0, hn⟩) PY PY)
    (hY_mem : MemLp (Y ⟨0, hn⟩) 2 PY) {c : ℝ} (hc : c ≠ 0) :
    let μ := ∫ ωY, Y ⟨0, hn⟩ ωY ∂PY
    let σ_sq := variance (Y ⟨0, hn⟩) PY
    let aStar := surveyOptBasis P W μ σ_sq c hn
    ∫ ωY, (variance (surveyHT P W (fun i ↦ Y i ωY)) P -
        variance (surveyCV P W (fun i ↦ Y i ωY) aStar
          (surveyOptGamma P W (fun i ↦ Y i ωY) aStar)) P) ∂PY =
      sortedEigenvalue (surveyM P W μ σ_sq) ⟨0, hn⟩ / (n : ℝ) ^ 2 := by
  intro μ σ_sq aStar
  rw [integral_variance_reduction_surveyCV_opt_eq hn hW hπ hY_meas hY_indep hY_ident hY_mem aStar]
  exact surveyM_rayleigh_surveyOptBasis_eq hn hW μ (variance_nonneg _ PY) hc

/-- **Expected variance optimality of `surveyOptBasis`**: under i.i.d. outcomes, for any `c ≠ 0`,
`surveyOptBasis P W μ σ_sq c hn` minimizes `E_Y[Var_W(surveyCV γ*)]` over all `a : Fin n → ℝ`. -/
theorem integral_variance_surveyCV_surveyOptBasis_le (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hπ : ∀ i, 0 < surveyPi P W i) (hY_meas : ∀ i, Measurable (Y i))
    (hY_indep : iIndepFun Y PY) (hY_ident : ∀ i, IdentDistrib (Y i) (Y ⟨0, hn⟩) PY PY)
    (hY_mem : MemLp (Y ⟨0, hn⟩) 2 PY) {c : ℝ} (hc : c ≠ 0) (a : Fin n → ℝ) :
    let μ := ∫ ωY, Y ⟨0, hn⟩ ωY ∂PY
    let σ_sq := variance (Y ⟨0, hn⟩) PY
    let aStar := surveyOptBasis P W μ σ_sq c hn
    ∫ ωY, variance (surveyCV P W (fun i ↦ Y i ωY) aStar
        (surveyOptGamma P W (fun i ↦ Y i ωY) aStar)) P ∂PY ≤
      ∫ ωY, variance (surveyCV P W (fun i ↦ Y i ωY) a
        (surveyOptGamma P W (fun i ↦ Y i ωY) a)) P ∂PY := by
  intro μ σ_sq aStar
  have hint_HT := integrable_variance_surveyHT_iid (P := P) hn hW hπ hY_ident hY_mem
  have hint_a := integrable_variance_surveyCV_opt_iid (P := P) hn hW hπ hY_ident hY_mem a
  have hint_star := integrable_variance_surveyCV_opt_iid (P := P) hn hW hπ hY_ident hY_mem aStar
  have hle := integral_variance_reduction_surveyCV_opt_le (P := P) hn hW hπ hY_meas hY_indep
    hY_ident hY_mem a
  have heq := integral_variance_reduction_surveyOptBasis_eq (P := P) hn hW hπ hY_meas hY_indep
    hY_ident hY_mem hc
  dsimp only at hle heq
  rw [integral_sub hint_HT hint_a] at hle; rw [integral_sub hint_HT hint_star] at heq; linarith

end IIDSuperpopulation

/-! ### 3. Quadratic Non-Degeneracy of the Scaled Optimal Basis and Degenerate Counterexample -/

/-- When `c = √n` and `0 < sortedEigenvalue (surveyM P W μ σ_sq) ⟨0, hn⟩`, the optimal basis
`a* = surveyOptBasis P W μ σ_sq (√n) hn` satisfies `a*ᵀ Σ a* = n`. -/
theorem dotProduct_surveyOptBasis_sqrt_eq_of_eigenvalue_pos (hn : 0 < n)
    (hW : ∀ i, Measurable (W i)) {μ σ_sq : ℝ}
    (hpos : 0 < sortedEigenvalue (surveyM P W μ σ_sq) ⟨0, hn⟩) :
    let aStar := surveyOptBasis P W μ σ_sq (Real.sqrt (n : ℝ)) hn
    dotProduct aStar ((surveyCovMatrix P W).mulVec aStar) = (n : ℝ) := by
  intro aStar
  have hpos' : 0 < sortedEigenvalue (psdSqrt (surveyCovMatrix P W) *
      ((surveyPiMatrix P W)⁻¹ * surveyOutcomeSecondMoment μ σ_sq * (surveyPiMatrix P W)⁻¹) *
      psdSqrt (surveyCovMatrix P W)) ⟨0, hn⟩ := by rwa [← surveyM_eq_sandwich]
  have hunit := dotProduct_psdInvSqrt_sortedEigenvector_self_of_pos
    (posSemidef_surveyCovMatrix hW) (isSymm_piInv_secondMoment P W μ σ_sq) hpos'
  dsimp only at hunit; rw [← surveyM_eq_sandwich] at hunit
  rw [show aStar = surveyOptBasis P W μ σ_sq (Real.sqrt (n : ℝ)) hn from rfl, surveyOptBasis_def,
    Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hunit,
    mul_one, ← sq, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- When `surveyCovMatrix P W` is positive definite, `surveyOptBasis P W μ σ_sq (√n) hn` satisfies
`a*ᵀ Σ a* = n` for all `μ, σ_sq : ℝ`. -/
theorem dotProduct_surveyOptBasis_sqrt_eq_of_posDef {P : Measure Ω} {W : Fin n → Ω → Bool}
    (hn : 0 < n) (hCov : (surveyCovMatrix P W).PosDef) (μ σ_sq : ℝ) :
    let aStar := surveyOptBasis P W μ σ_sq (Real.sqrt (n : ℝ)) hn
    dotProduct aStar ((surveyCovMatrix P W).mulVec aStar) = (n : ℝ) := by
  intro aStar
  let u₀ := sortedEigenvector (surveyM P W μ σ_sq) ⟨0, hn⟩
  have hunit : dotProduct ((psdInvSqrt (surveyCovMatrix P W)).mulVec u₀)
      ((surveyCovMatrix P W).mulVec ((psdInvSqrt (surveyCovMatrix P W)).mulVec u₀)) = 1 := by
    rw [dotProduct_mulVec_left_symm (isSymm_psdInvSqrt _), Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, ← psdRangeProj_def, psdRangeProj_eq_one_of_posDef hCov,
      Matrix.one_mulVec]
    exact dotProduct_sortedEigenvector_self (isSymm_surveyM P W μ σ_sq) ⟨0, hn⟩
  rw [show aStar = surveyOptBasis P W μ σ_sq (Real.sqrt (n : ℝ)) hn from rfl, surveyOptBasis_def,
    Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hunit,
    mul_one, ← sq, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- Counterexample when `sortedEigenvalue (surveyM P W μ σ_sq) 0 = 0`: on `Fin 1` under
deterministic Bernoulli inclusion `π_0 = 1` (`IsSurveySamplingDesign ... 1 1 0 0`) and
non-degenerate i.i.d. Bernoulli outcomes (`σ_sq = 1/4 > 0`), `surveyCovMatrix P W = 0` so
`sortedEigenvalue (surveyM P W μ σ_sq) 0 = 0` and `a*ᵀ Σ a* = 0 ≠ 1`. -/
theorem exists_surveyOptBasis_quad_ne_natCast_of_eigenvalue_zero :
    let P := bernoulliDesignMeasure (fun _ : Fin 1 ↦ (1 : unitInterval))
    let W := bernoulliCoord (ι := Fin 1)
    let PY := bernoulliDesignMeasure (fun _ : Fin 1 ↦ (⟨1 / 2, by norm_num⟩ : unitInterval))
    let Y : Fin 1 → (Fin 1 → Bool) → ℝ := boolIndicator bernoulliCoord
    let μ := ∫ ωY, Y ⟨0, zero_lt_one⟩ ωY ∂PY
    let σ_sq := variance (Y ⟨0, zero_lt_one⟩) PY
    let aStar := surveyOptBasis P W μ σ_sq (Real.sqrt (1 : ℝ)) zero_lt_one
    IsSurveySamplingDesign P W (fun i ↦ {i}) 1 1 0 0 ∧ iIndepFun Y PY ∧
      (∀ i, IdentDistrib (Y i) (Y ⟨0, zero_lt_one⟩) PY PY) ∧ 0 < σ_sq ∧
      sortedEigenvalue (surveyM P W μ σ_sq) ⟨0, zero_lt_one⟩ = 0 ∧
      dotProduct aStar ((surveyCovMatrix P W).mulVec aStar) ≠ (1 : ℝ) := by
  intro P W PY Y μ σ_sq aStar
  have hdes : IsSurveySamplingDesign P W (fun i ↦ {i}) 1 1 0 0 :=
    isSurveySamplingDesign_bernoulliDesignMeasure zero_lt_one (fun _ ↦ le_rfl) le_rfl zero_lt_one
      le_rfl zero_lt_one
  have hindep : iIndepFun Y PY := by
    have heq : (fun i ↦ (fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘
        bernoulliCoord (ι := Fin 1) i) = Y := by
      ext i ω; simp [Y, boolIndicator_apply]
    exact heq ▸ (iIndepFun_bernoulliCoord _).comp
      (fun _ b ↦ if b then (1 : ℝ) else 0) (fun _ ↦ Measurable.of_discrete)
  have hident : ∀ i : Fin 1, IdentDistrib (Y i) (Y ⟨0, zero_lt_one⟩) PY PY := fun i ↦ by
    rw [Subsingleton.elim i ⟨0, zero_lt_one⟩]
    exact IdentDistrib.refl (measurable_boolIndicator measurable_bernoulliCoord _).aemeasurable
  have hσ_pos : 0 < σ_sq := by
    dsimp only [σ_sq, Y, PY]; rw [variance_boolIndicator_eq measurable_bernoulliCoord]
    simp only [bernoulliCoord_apply, bernoulliDesignMeasure_real_coord_true]; norm_num
  have hcov0 : surveyCovMatrix P W = 0 := by
    rw [surveyCovMatrix_bernoulliDesignMeasure]; ext i j; simp
  have hsqrt0 : psdSqrt (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
    rw [psdSqrt_def]
    exact ((Matrix.PosSemidef.zero.eq_covSqrt_iff Matrix.PosSemidef.zero).mpr
      (Matrix.zero_mul 0)).symm
  have hM0 : surveyM P W μ σ_sq = 0 := by rw [surveyM_def, hcov0, hsqrt0]; simp
  have heig0 : sortedEigenvalue (surveyM P W μ σ_sq) ⟨0, zero_lt_one⟩ = 0 := by
    rw [hM0]
    simpa [Fin.sum_univ_one] using
      (trace_eq_sum_sortedEigenvalue (Matrix.isSymm_zero (n := Fin 1) (α := ℝ))).symm
  exact ⟨hdes, hindep, hident, hσ_pos, heig0, by
    rw [hcov0, Matrix.zero_mulVec, dotProduct_zero]; exact zero_ne_one⟩

/-- Non-degenerate joint non-vacuity witness for Theorem 2 and Proposition 1: on `Fin 2` under
homogeneous `Bernoulli(1/2)` sampling (`IsSurveySamplingDesign ... (1/2) 1 0 0`) and i.i.d.
`Bernoulli(1/2)` outcomes (`σ_sq = 1/4 > 0`), `surveyCovMatrix P W` is positive definite,
`0 < sortedEigenvalue (surveyM P W μ σ_sq) ⟨0, hn⟩`, and `a*ᵀ Σ a* = 2`. -/
theorem exists_surveyOptBasis_posDef_witness :
    ∃ (n : ℕ) (hn : 0 < n) (Ω : Type) (_ : MeasurableSpace Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (W : Fin n → Ω → Bool)
      (N : Fin n → Finset (Fin n)) (ΩY : Type) (_ : MeasurableSpace ΩY)
      (PY : Measure ΩY) (_ : IsProbabilityMeasure PY) (Y : Fin n → ΩY → ℝ),
      (∀ i, Measurable (W i)) ∧ (∀ i, 0 < surveyPi P W i) ∧
      IsSurveySamplingDesign P W N (1 / 2) 1 0 0 ∧ (surveyCovMatrix P W).PosDef ∧
      (∀ i, Measurable (Y i)) ∧ iIndepFun Y PY ∧
      (∀ i, IdentDistrib (Y i) (Y ⟨0, hn⟩) PY PY) ∧ MemLp (Y ⟨0, hn⟩) 2 PY ∧
      (let μ := ∫ ωY, Y ⟨0, hn⟩ ωY ∂PY
       let σ_sq := variance (Y ⟨0, hn⟩) PY
       let aStar := surveyOptBasis P W μ σ_sq (Real.sqrt (n : ℝ)) hn
       0 < σ_sq ∧ 0 < sortedEigenvalue (surveyM P W μ σ_sq) ⟨0, hn⟩ ∧
         dotProduct aStar ((surveyCovMatrix P W).mulVec aStar) = (n : ℝ)) := by
  let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
  let P : Measure (Fin 2 → Bool) := bernoulliDesignMeasure (fun _ : Fin 2 ↦ pHalf)
  let W : Fin 2 → (Fin 2 → Bool) → Bool := bernoulliCoord
  let Y : Fin 2 → (Fin 2 → Bool) → ℝ := boolIndicator bernoulliCoord
  have hπ : ∀ i : Fin 2, 0 < surveyPi P W i := fun i ↦ by simp [P, W, pHalf]
  have hcov_eq : surveyCovMatrix P W = Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 4 : ℝ)) := by
    rw [show P = bernoulliDesignMeasure (fun _ : Fin 2 ↦ pHalf) from rfl,
      show W = bernoulliCoord from rfl, surveyCovMatrix_bernoulliDesignMeasure]
    ext i j; by_cases hij : i = j <;> simp [hij, pHalf]; norm_num
  have hCov : (surveyCovMatrix P W).PosDef := by
    rw [hcov_eq]; exact Matrix.PosDef.diagonal fun _ ↦ by norm_num
  have hident : ∀ i : Fin 2, IdentDistrib (Y i) (Y ⟨0, by decide⟩) P P := fun i ↦
    let g : Bool → ℝ := fun b ↦ if b then 1 else 0
    have hg : Measurable g := Measurable.of_discrete
    have hYi (j : Fin 2) : Y j = g ∘ Function.eval j := by
      ext ω; simp [Y, g, boolIndicator_apply, bernoulliCoord_apply]
    { aemeasurable_fst := (measurable_boolIndicator measurable_bernoulliCoord i).aemeasurable
      aemeasurable_snd := (measurable_boolIndicator
        measurable_bernoulliCoord (⟨0, by decide⟩ : Fin 2)).aemeasurable
      map_eq := by
        rw [hYi i, hYi (⟨0, by decide⟩ : Fin 2)]
        dsimp only [P]; rw [bernoulliDesignMeasure_def,
          ← Measure.map_map hg (measurable_pi_apply i),
          ← Measure.map_map hg (measurable_pi_apply (⟨0, by decide⟩ : Fin 2)),
          (measurePreserving_eval (fun _ : Fin 2 ↦
            (bernoulliMeasure true false pHalf : Measure Bool)) i).map_eq,
          (measurePreserving_eval (fun _ : Fin 2 ↦
            (bernoulliMeasure true false pHalf : Measure Bool))
            (⟨0, by decide⟩ : Fin 2)).map_eq] }
  have hσ_pos : 0 < variance (Y ⟨0, by decide⟩) P := by
    dsimp only [Y, P]; rw [variance_boolIndicator_eq measurable_bernoulliCoord]
    simp only [bernoulliCoord_apply, bernoulliDesignMeasure_real_coord_true]; norm_num [pHalf]
  let μ := ∫ ωY, Y ⟨0, by decide⟩ ωY ∂P
  let σ_sq := variance (Y ⟨0, by decide⟩) P
  have heig_pos : 0 < sortedEigenvalue (surveyM P W μ σ_sq) ⟨0, by decide⟩ := by
    have hsqrt : psdSqrt (surveyCovMatrix P W) =
        Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
      have h1 : (Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 4 : ℝ))).PosSemidef :=
        Matrix.PosSemidef.diagonal fun _ ↦ by norm_num
      have h2 : (Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 2 : ℝ))).PosSemidef :=
        Matrix.PosSemidef.diagonal fun _ ↦ by norm_num
      rw [hcov_eq, psdSqrt_def]; refine ((h1.eq_covSqrt_iff h2).mpr ?_).symm
      rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j <;> simp [hij]; norm_num
    have hpi_inv : (surveyPiMatrix P W)⁻¹ = Matrix.diagonal (fun _ : Fin 2 ↦ (2 : ℝ)) := by
      rw [surveyPiMatrix_inv hπ]; ext i j; by_cases hij : i = j <;> simp [hij, P, W, pHalf]
    have hM_eq : surveyM P W μ σ_sq = surveyOutcomeSecondMoment μ σ_sq := by
      rw [surveyM_def, hsqrt, hpi_inv]
      have h1 : Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) *
          Matrix.diagonal (fun _ : Fin 2 ↦ (2 : ℝ)) = 1 := by
        rw [Matrix.diagonal_mul_diagonal,
          show (fun _ : Fin 2 ↦ (1 / 2 : ℝ) * 2) = fun _ ↦ 1 by ext; norm_num,
          Matrix.diagonal_one]
      have h2 : Matrix.diagonal (fun _ : Fin 2 ↦ (2 : ℝ)) *
          Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = 1 := by
        rw [Matrix.diagonal_mul_diagonal,
          show (fun _ : Fin 2 ↦ (2 : ℝ) * (1 / 2)) = fun _ ↦ 1 by ext; norm_num,
          Matrix.diagonal_one]
      rw [Matrix.mul_assoc _ (Matrix.diagonal (fun _ ↦ (2 : ℝ))), h1, Matrix.one_mul,
        h2, Matrix.mul_one]
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    have hv_unit : dotProduct v v = 1 := by simp [v, dotProduct]
    have hray := rayleighQuotient_le_sortedEigenvalue_zero_of_norm_eq_one
      (isSymm_surveyM P W μ σ_sq) (by decide) hv_unit
    have hquad : dotProduct v ((surveyM P W μ σ_sq).mulVec v) = σ_sq + μ ^ 2 := by
      rw [hM_eq]; simp [v, dotProduct, Matrix.mulVec]
    linarith [sq_nonneg μ]
  have hindep : iIndepFun Y P := by
    have heq : (fun i ↦ (fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘
        bernoulliCoord (ι := Fin 2) i) = Y := by
      ext i ω; simp [Y, boolIndicator_apply]
    exact heq ▸ (iIndepFun_bernoulliCoord (fun _ : Fin 2 ↦ pHalf)).comp
      (fun _ b ↦ if b then (1 : ℝ) else 0) (fun _ ↦ Measurable.of_discrete)
  refine ⟨2, by decide, Fin 2 → Bool, inferInstance, P, inferInstance, W, fun i ↦ {i},
    Fin 2 → Bool, inferInstance, P, inferInstance, Y, measurable_bernoulliCoord, hπ,
    isSurveySamplingDesign_bernoulliDesignMeasure (by norm_num) (fun _ ↦ le_rfl) le_rfl
      zero_lt_one le_rfl zero_lt_one,
    hCov, fun i ↦ measurable_boolIndicator measurable_bernoulliCoord i, hindep,
    hident, memLp_two_boolIndicator measurable_bernoulliCoord (⟨0, by decide⟩ : Fin 2),
    hσ_pos, heig_pos, dotProduct_surveyOptBasis_sqrt_eq_of_posDef (by decide) hCov μ σ_sq⟩

end OptimalBasisTheorems

/-! ### 4. Connections to Hájek, Normalized, AIPW, and TMLE Estimators -/

section ClassicalConnections
variable {Ω : Type*} {n : ℕ} [MeasurableSpace Ω]

section ExplicitEstimators
variable (P : Measure Ω) (W : Fin n → Ω → Bool)

/-- Inverse-probability-weighting (IPW) control variate basis $a^\circ_i = 1 / \pi_i$. -/
noncomputable def surveyIPWBasis : Fin n → ℝ := fun i ↦ 1 / surveyPi P W i
theorem surveyIPWBasis_def : surveyIPWBasis P W = fun i ↦ 1 / surveyPi P W i := by rfl
@[simp, grind =] theorem surveyIPWBasis_apply (i : Fin n) :
    surveyIPWBasis P W i = 1 / surveyPi P W i := by rfl

/-- Sampled inverse-probability sum $\widehat{1} = \frac{1}{n} \sum_{i=1}^n \mathbb{I}\{W_i = 1\} /
\pi_i$. -/
noncomputable def surveyHatOne (ω : Ω) : ℝ := surveyBasisCV W (surveyIPWBasis P W) ω
theorem surveyHatOne_def : surveyHatOne P W = surveyBasisCV W (surveyIPWBasis P W) := by rfl
@[simp, grind =] theorem surveyHatOne_apply (ω : Ω) :
    surveyHatOne P W ω = surveyBasisCV W (surveyIPWBasis P W) ω := by rfl

/-- Direct summation formula for `surveyHatOne P W ω`. -/
theorem surveyHatOne_eq_sum (ω : Ω) :
    surveyHatOne P W ω = (1 / (n : ℝ)) * ∑ i : Fin n, boolIndicator W i ω / surveyPi P W i := by
  rw [surveyHatOne_apply, surveyBasisCV_apply]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [surveyIPWBasis_apply, one_div_mul_eq_div]

/-- Hájek (self-normalized IPW) estimator $\widehat{\mu}^{\mathrm{Hajek}} =
\widehat{\mu}^{\mathrm{HT}} / \widehat{1}$. -/
noncomputable def surveyHajek (Y : Fin n → ℝ) (ω : Ω) : ℝ :=
  surveyHT P W Y ω / surveyHatOne P W ω
theorem surveyHajek_def (Y : Fin n → ℝ) :
    surveyHajek P W Y = fun ω ↦ surveyHT P W Y ω / surveyHatOne P W ω := by rfl
@[simp, grind =] theorem surveyHajek_apply (Y : Fin n → ℝ) (ω : Ω) :
    surveyHajek P W Y ω = surveyHT P W Y ω / surveyHatOne P W ω := by rfl

/-- First-order Taylor approximation to `surveyHajek` around $\widehat{1} \approx 1$. -/
noncomputable def surveyHajekFirstOrder (Y : Fin n → ℝ) (ω : Ω) : ℝ :=
  surveyCV P W Y (surveyIPWBasis P W) (surveyHT P W Y ω) ω
theorem surveyHajekFirstOrder_def (Y : Fin n → ℝ) :
    surveyHajekFirstOrder P W Y =
      fun ω ↦ surveyCV P W Y (surveyIPWBasis P W) (surveyHT P W Y ω) ω := by rfl
@[simp, grind =] theorem surveyHajekFirstOrder_apply (Y : Fin n → ℝ) (ω : Ω) :
    surveyHajekFirstOrder P W Y ω =
      surveyCV P W Y (surveyIPWBasis P W) (surveyHT P W Y ω) ω := by rfl

/-- Tukey's family of normalized estimators $\widehat{\mu}^{\mathrm{HT}} / (\lambda \widehat{1} +
(1 - \lambda))$. -/
noncomputable def surveyNormalized (Y : Fin n → ℝ) (lam : ℝ) (ω : Ω) : ℝ :=
  surveyHT P W Y ω / (lam * surveyHatOne P W ω + (1 - lam))
theorem surveyNormalized_def (Y : Fin n → ℝ) (lam : ℝ) :
    surveyNormalized P W Y lam =
      fun ω ↦ surveyHT P W Y ω / (lam * surveyHatOne P W ω + (1 - lam)) := by rfl
@[simp, grind =] theorem surveyNormalized_apply (Y : Fin n → ℝ) (lam : ℝ) (ω : Ω) :
    surveyNormalized P W Y lam ω =
      surveyHT P W Y ω / (lam * surveyHatOne P W ω + (1 - lam)) := by rfl
/-- At `lam = 0`, `surveyNormalized` coincides with `surveyHT`. -/
theorem surveyNormalized_zero (Y : Fin n → ℝ) (ω : Ω) :
    surveyNormalized P W Y 0 ω = surveyHT P W Y ω := by simp

/-- At `lam = 1`, `surveyNormalized` coincides with `surveyHajek`. -/
theorem surveyNormalized_one (Y : Fin n → ℝ) (ω : Ω) :
    surveyNormalized P W Y 1 ω = surveyHajek P W Y ω := by simp

/-- First-order Taylor approximation to `surveyNormalized` around $\widehat{1} \approx 1$. -/
noncomputable def surveyNormalizedFirstOrder (Y : Fin n → ℝ) (lam : ℝ) (ω : Ω) : ℝ :=
  surveyHT P W Y ω - lam * surveyHT P W Y ω * (surveyHatOne P W ω - 1)
theorem surveyNormalizedFirstOrder_def (Y : Fin n → ℝ) (lam : ℝ) :
    surveyNormalizedFirstOrder P W Y lam =
      fun ω ↦ surveyHT P W Y ω - lam * surveyHT P W Y ω * (surveyHatOne P W ω - 1) := by rfl
@[simp, grind =] theorem surveyNormalizedFirstOrder_apply (Y : Fin n → ℝ) (lam : ℝ) (ω : Ω) :
    surveyNormalizedFirstOrder P W Y lam ω =
      surveyHT P W Y ω - lam * surveyHT P W Y ω * (surveyHatOne P W ω - 1) := by rfl

/-- Self-normalized adaptive coefficient $\widehat{\gamma}^{\mathrm{Normalized}}$ of Khan–Ugander.
-/
noncomputable def surveyGammaNormalized (Y : Fin n → ℝ) (ω : Ω) : ℝ :=
  (∑ i : Fin n, Y i * boolIndicator W i ω * ((1 - surveyPi P W i) / (surveyPi P W i) ^ 2)) /
    (∑ i : Fin n, boolIndicator W i ω * ((1 - surveyPi P W i) / (surveyPi P W i) ^ 2))
theorem surveyGammaNormalized_def (Y : Fin n → ℝ) :
    surveyGammaNormalized P W Y = fun ω ↦
      (∑ i : Fin n, Y i * boolIndicator W i ω * ((1 - surveyPi P W i) / (surveyPi P W i) ^ 2)) /
        (∑ i : Fin n, boolIndicator W i ω * ((1 - surveyPi P W i) / (surveyPi P W i) ^ 2)) := by
  rfl
@[simp, grind =] theorem surveyGammaNormalized_apply (Y : Fin n → ℝ) (ω : Ω) :
    surveyGammaNormalized P W Y ω =
      (∑ i : Fin n, Y i * boolIndicator W i ω * ((1 - surveyPi P W i) / (surveyPi P W i) ^ 2)) /
        (∑ i : Fin n, boolIndicator W i ω * ((1 - surveyPi P W i) / (surveyPi P W i) ^ 2)) := by
  rfl

/-- Augmented inverse-probability-weighted (AIPW) estimator with outcome model `m : Fin n → ℝ`. -/
noncomputable def surveyAIPW (Y m : Fin n → ℝ) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, (m i + boolIndicator W i ω / surveyPi P W i * (Y i - m i))
theorem surveyAIPW_def (Y m : Fin n → ℝ) :
    surveyAIPW P W Y m = fun ω ↦ (1 / (n : ℝ)) *
      ∑ i : Fin n, (m i + boolIndicator W i ω / surveyPi P W i * (Y i - m i)) := by rfl
@[simp, grind =] theorem surveyAIPW_apply (Y m : Fin n → ℝ) (ω : Ω) :
    surveyAIPW P W Y m ω =
      (1 / (n : ℝ)) * ∑ i : Fin n, (m i + boolIndicator W i ω / surveyPi P W i * (Y i - m i)) := by
  rfl

/-- Targeting fluctuation step $\widehat{\varepsilon}$ for linear-fluctuation TMLE with clever
covariate $1 / \pi_i$. -/
noncomputable def surveyTMLEFluctuation (Y m : Fin n → ℝ) (ω : Ω) : ℝ :=
  (∑ i : Fin n, boolIndicator W i ω / surveyPi P W i * (Y i - m i)) /
    (∑ i : Fin n, boolIndicator W i ω / (surveyPi P W i) ^ 2)
theorem surveyTMLEFluctuation_def (Y m : Fin n → ℝ) :
    surveyTMLEFluctuation P W Y m = fun ω ↦
      (∑ i : Fin n, boolIndicator W i ω / surveyPi P W i * (Y i - m i)) /
        (∑ i : Fin n, boolIndicator W i ω / (surveyPi P W i) ^ 2) := by rfl
@[simp, grind =] theorem surveyTMLEFluctuation_apply (Y m : Fin n → ℝ) (ω : Ω) :
    surveyTMLEFluctuation P W Y m ω =
      (∑ i : Fin n, boolIndicator W i ω / surveyPi P W i * (Y i - m i)) /
        (∑ i : Fin n, boolIndicator W i ω / (surveyPi P W i) ^ 2) := by rfl

/-- Linear-fluctuation targeted maximum-likelihood estimator (TMLE)
$\widehat{\mu}^{\mathrm{TMLE}} = \frac{1}{n} \sum_{i=1}^n (m_i + \widehat{\varepsilon} / \pi_i)$. -/
noncomputable def surveyTMLE (Y m : Fin n → ℝ) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, (m i + surveyTMLEFluctuation P W Y m ω / surveyPi P W i)
theorem surveyTMLE_def (Y m : Fin n → ℝ) :
    surveyTMLE P W Y m = fun ω ↦
      (1 / (n : ℝ)) * ∑ i : Fin n, (m i + surveyTMLEFluctuation P W Y m ω / surveyPi P W i) := by
  rfl
@[simp, grind =] theorem surveyTMLE_apply (Y m : Fin n → ℝ) (ω : Ω) :
    surveyTMLE P W Y m ω =
      (1 / (n : ℝ)) * ∑ i : Fin n, (m i + surveyTMLEFluctuation P W Y m ω / surveyPi P W i) := by
  rfl

end ExplicitEstimators

section ImplicitIdentities
variable {P : Measure Ω} {W : Fin n → Ω → Bool}

private lemma sum_surveyIPWBasis_mul_surveyPi (hπ : ∀ i, 0 < surveyPi P W i) :
    ∑ i : Fin n, surveyIPWBasis P W i * surveyPi P W i = (n : ℝ) := by
  calc ∑ i : Fin n, surveyIPWBasis P W i * surveyPi P W i
    _ = ∑ _i : Fin n, (1 : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [surveyIPWBasis_apply, one_div_mul_cancel (hπ i).ne']
    _ = (n : ℝ) := by simp

/-- Matrix-vector representation `surveyIPWBasis P W = (surveyPiMatrix P W)⁻¹ *ᵥ 1`. -/
theorem surveyIPWBasis_eq_piInv_mulVec_ones (hπ : ∀ i, 0 < surveyPi P W i) :
    surveyIPWBasis P W = (surveyPiMatrix P W)⁻¹.mulVec (fun _ ↦ 1) := by
  rw [mulVec_surveyPiMatrix_inv hπ, surveyIPWBasis_def]

/-- Unbiasedness of `surveyHatOne`: `E[surveyHatOne P W] = 1` when `0 < n` and `0 < π_i`. -/
theorem integral_surveyHatOne [IsProbabilityMeasure P] (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hπ : ∀ i, 0 < surveyPi P W i) : ∫ ω, surveyHatOne P W ω ∂P = 1 := by
  rw [surveyHatOne_def, integral_surveyBasisCV hW, sum_surveyIPWBasis_mul_surveyPi hπ,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.ne')]

/-- Control variate identity at `surveyIPWBasis`: `surveyCV = surveyHT - γ * (surveyHatOne - 1)`. -/
theorem surveyCV_surveyIPWBasis_eq (hn : 0 < n) (hπ : ∀ i, 0 < surveyPi P W i) (Y : Fin n → ℝ)
    (γ : ℝ) (ω : Ω) :
    surveyCV P W Y (surveyIPWBasis P W) γ ω =
      surveyHT P W Y ω - γ * (surveyHatOne P W ω - 1) := by
  rw [surveyCV_apply, ← surveyHatOne_apply, sum_surveyIPWBasis_mul_surveyPi hπ,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.ne')]

/-- Exact control variate representation of `surveyHajek` when `surveyHatOne P W ω ≠ 0`. -/
theorem surveyHajek_eq_surveyCV (hn : 0 < n) (hπ : ∀ i, 0 < surveyPi P W i) (Y : Fin n → ℝ)
    {ω : Ω} (hhat : surveyHatOne P W ω ≠ 0) :
    surveyHajek P W Y ω = surveyCV P W Y (surveyIPWBasis P W) (surveyHajek P W Y ω) ω := by
  rw [surveyCV_surveyIPWBasis_eq hn hπ, surveyHajek_apply]; field_simp [hhat]; ring

/-- Explicit centered-one form of `surveyHajekFirstOrder`. -/
theorem surveyHajekFirstOrder_eq (hn : 0 < n) (hπ : ∀ i, 0 < surveyPi P W i) (Y : Fin n → ℝ)
    (ω : Ω) : surveyHajekFirstOrder P W Y ω =
      surveyHT P W Y ω - surveyHT P W Y ω * (surveyHatOne P W ω - 1) := by
  rw [surveyHajekFirstOrder_apply, surveyCV_surveyIPWBasis_eq hn hπ]

/-- Exact control variate representation of the first-order Taylor approximation to
`surveyNormalized` around $\widehat{1} \approx 1$ using the IPW basis `surveyIPWBasis P W` and
coefficient `lam * surveyHT P W Y ω`. -/
theorem surveyNormalizedFirstOrder_eq (hn : 0 < n) (hπ : ∀ i, 0 < surveyPi P W i)
    (Y : Fin n → ℝ) (lam : ℝ) (ω : Ω) :
    surveyNormalizedFirstOrder P W Y lam ω =
      surveyCV P W Y (surveyIPWBasis P W) (lam * surveyHT P W Y ω) ω := by
  rw [surveyNormalizedFirstOrder_apply, surveyCV_surveyIPWBasis_eq hn hπ]

/-- Unfolded form of the first-order Taylor control variate identity for `surveyNormalized`. -/
theorem surveyNormalizedFirstOrder_eq_surveyCV (hn : 0 < n) (hπ : ∀ i, 0 < surveyPi P W i)
    (Y : Fin n → ℝ) (lam : ℝ) (ω : Ω) :
    surveyHT P W Y ω - lam * surveyHT P W Y ω * (surveyHatOne P W ω - 1) =
      surveyCV P W Y (surveyIPWBasis P W) (lam * surveyHT P W Y ω) ω := by
  rw [← surveyNormalizedFirstOrder_apply]
  exact surveyNormalizedFirstOrder_eq hn hπ Y lam ω

/-- Under a constant outcome model `m = fun _ ↦ mHat`, `surveyAIPW` coincides with `surveyCV` at
basis `surveyIPWBasis P W` and coefficient `mHat`. -/
theorem surveyAIPW_const_eq_surveyCV (hn : 0 < n) (hπ : ∀ i, 0 < surveyPi P W i) (Y : Fin n → ℝ)
    (mHat : ℝ) (ω : Ω) :
    surveyAIPW P W Y (fun _ ↦ mHat) ω = surveyCV P W Y (surveyIPWBasis P W) mHat ω := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [surveyAIPW_apply, surveyCV_surveyIPWBasis_eq hn hπ, surveyHT_apply, surveyHatOne_eq_sum]
  have hsplit : ∑ i : Fin n, (mHat + boolIndicator W i ω / surveyPi P W i * (Y i - mHat)) =
      (n : ℝ) * mHat + ∑ i : Fin n, Y i * boolIndicator W i ω / surveyPi P W i -
        mHat * ∑ i : Fin n, boolIndicator W i ω / surveyPi P W i := by
    have hconst : ∑ _i : Fin n, mHat = (n : ℝ) * mHat := by simp
    rw [← hconst, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit]; field_simp [hn_ne]; ring

/-- `surveyTMLEFluctuation` solves the TMLE targeting score equation unconditionally whenever
every `surveyPi P W i > 0`. -/
theorem surveyTMLE_score_eq_zero (hπ : ∀ i, 0 < surveyPi P W i) (Y m : Fin n → ℝ) (ω : Ω) :
    (1 / (n : ℝ)) * ∑ i : Fin n, boolIndicator W i ω / surveyPi P W i *
      (Y i - (m i + surveyTMLEFluctuation P W Y m ω / surveyPi P W i)) = 0 := by
  let S₂ := ∑ i : Fin n, boolIndicator W i ω / (surveyPi P W i) ^ 2
  by_cases hS₂ : S₂ = 0
  · have hterm0 : ∀ i : Fin n, boolIndicator W i ω = 0 := fun i ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        div_nonneg (boolIndicator_mem_Icc W j ω).1 (sq_nonneg _)).mp hS₂ i (Finset.mem_univ i)
      exact (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 2 (hπ i).ne')
    simp only [hterm0, zero_div, zero_mul, Finset.sum_const_zero, mul_zero]
  · have hlin : ∑ i : Fin n, boolIndicator W i ω / surveyPi P W i *
          (Y i - (m i + surveyTMLEFluctuation P W Y m ω / surveyPi P W i)) =
        (∑ i : Fin n, boolIndicator W i ω / surveyPi P W i * (Y i - m i)) -
          surveyTMLEFluctuation P W Y m ω * S₂ := by
      dsimp only [S₂]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne := (hπ i).ne'; field_simp [hne]; ring
    rw [hlin, surveyTMLEFluctuation_apply, div_mul_cancel₀ _ hS₂, sub_self, mul_zero]

/-- Initialized at `m = fun _ ↦ surveyHajek P W Y ω`, `surveyTMLEFluctuation` vanishes. -/
theorem surveyTMLEFluctuation_hajek_eq_zero (hn : 0 < n) (Y : Fin n → ℝ) {ω : Ω}
    (hhat : surveyHatOne P W ω ≠ 0) :
    surveyTMLEFluctuation P W Y (fun _ ↦ surveyHajek P W Y ω) ω = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [surveyTMLEFluctuation_apply]
  have hmul : (1 / (n : ℝ)) * ∑ i : Fin n, boolIndicator W i ω / surveyPi P W i *
      (Y i - surveyHajek P W Y ω) = 0 := by
    have hsplit : ∑ i : Fin n, boolIndicator W i ω / surveyPi P W i * (Y i - surveyHajek P W Y ω) =
        (∑ i : Fin n, Y i * boolIndicator W i ω / surveyPi P W i) -
          surveyHajek P W Y ω * ∑ i : Fin n, boolIndicator W i ω / surveyPi P W i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, mul_sub, ← surveyHT_apply, ← mul_left_comm, ← surveyHatOne_eq_sum,
      surveyHajek_apply, div_mul_cancel₀ _ hhat, sub_self]
  rw [(mul_eq_zero.mp hmul).resolve_left (one_div_ne_zero hn_ne), zero_div]

/-- Initialized at `m = fun _ ↦ surveyHajek P W Y ω`, `surveyTMLE` equals `surveyHajek` and the
IPW-basis control variate estimator at coefficient `surveyHajek P W Y ω`. -/
theorem surveyTMLE_hajek_eq (hn : 0 < n) (hπ : ∀ i, 0 < surveyPi P W i) (Y : Fin n → ℝ) {ω : Ω}
    (hhat : surveyHatOne P W ω ≠ 0) :
    surveyTMLE P W Y (fun _ ↦ surveyHajek P W Y ω) ω = surveyHajek P W Y ω ∧
      surveyTMLE P W Y (fun _ ↦ surveyHajek P W Y ω) ω =
        surveyCV P W Y (surveyIPWBasis P W) (surveyHajek P W Y ω) ω := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : surveyTMLE P W Y (fun _ ↦ surveyHajek P W Y ω) ω = surveyHajek P W Y ω := by
    rw [surveyTMLE_apply, surveyTMLEFluctuation_hajek_eq_zero hn Y hhat]; simp [hn_ne]
  exact ⟨h1, h1.trans (surveyHajek_eq_surveyCV hn hπ Y hhat)⟩

end ImplicitIdentities

/-- Under independent Bernoulli sampling (`(π i : ℝ) > 0`), `surveyGammaHat` at `surveyIPWBasis`
equals `(∑ i, Y_i 𝕀{W_i = true} (1 - π_i) / π_i^2) / (∑ i, (1 - π_i) / π_i)`. -/
theorem surveyGammaHat_bernoulli_surveyIPWBasis_eq {π : Fin n → unitInterval}
    (hπ : ∀ i, 0 < (π i : ℝ)) (Y : Fin n → ℝ) (ω : Fin n → Bool) :
    let P := bernoulliDesignMeasure π
    surveyGammaHat P bernoulliCoord Y (surveyIPWBasis P bernoulliCoord) ω =
      (∑ i : Fin n, Y i * boolIndicator bernoulliCoord i ω *
          ((1 - (π i : ℝ)) / (π i : ℝ) ^ 2)) /
        (∑ i : Fin n, (1 - (π i : ℝ)) / (π i : ℝ)) := by
  intro P
  have hπ' : ∀ i, 0 < surveyPi P bernoulliCoord i := fun i ↦ by simpa [P] using hπ i
  have hcov_mul : (surveyCovMatrix P bernoulliCoord).mulVec (surveyIPWBasis P bernoulliCoord) =
      fun i ↦ 1 - (π i : ℝ) := by
    ext i
    rw [show P = bernoulliDesignMeasure π from rfl, surveyCovMatrix_bernoulliDesignMeasure,
      Matrix.mulVec_diagonal, surveyIPWBasis_apply, surveyPi_bernoulliDesignMeasure]
    have hne := (hπ i).ne'; field_simp [hne]
  rw [surveyGammaHat_apply, ← Matrix.mulVec_mulVec, hcov_mul, mulVec_surveyPiMatrix_inv hπ']
  congr 1 <;> simp only [dotProduct, surveyYHat_apply, surveyIPWBasis_apply] <;>
    refine Finset.sum_congr rfl fun i _ ↦ ?_ <;>
    rw [show surveyPi P bernoulliCoord i = (π i : ℝ) from surveyPi_bernoulliDesignMeasure π i] <;>
    ring

/-- Under equal-probability Bernoulli sampling `π_i = p` (`0 < p < 1`, `0 < n`), `surveyGammaHat`
at `surveyIPWBasis` equals `surveyHT`. -/
theorem surveyGammaHat_bernoulli_const_eq_surveyHT (hn : 0 < n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (Y : Fin n → ℝ) (ω : Fin n → Bool) :
    let P := bernoulliDesignMeasure (fun _ : Fin n ↦ p)
    surveyGammaHat P bernoulliCoord Y (surveyIPWBasis P bernoulliCoord) ω =
      surveyHT P bernoulliCoord Y ω := by
  intro P
  rw [surveyGammaHat_bernoulli_surveyIPWBasis_eq (fun _ ↦ hp0) Y ω, surveyHT_apply]
  have hp_ne := hp0.ne'; have h1p_ne := (sub_pos.mpr hp1).ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnum :
      ∑ i : Fin n, Y i * boolIndicator bernoulliCoord i ω * ((1 - (p : ℝ)) / (p : ℝ) ^ 2) =
        ((1 - (p : ℝ)) / (p : ℝ)) *
          ∑ i : Fin n, Y i * boolIndicator bernoulliCoord i ω / (p : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hht : ∑ i : Fin n, Y i * boolIndicator bernoulliCoord i ω / surveyPi P bernoulliCoord i =
      ∑ i : Fin n, Y i * boolIndicator bernoulliCoord i ω / (p : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [show surveyPi P bernoulliCoord i = (p : ℝ) from surveyPi_bernoulliDesignMeasure _ i]
  rw [hnum, show ∑ _i : Fin n, (1 - (p : ℝ)) / (p : ℝ) = (n : ℝ) * ((1 - (p : ℝ)) / (p : ℝ)) by
    simp, hht]; field_simp [hp_ne, h1p_ne, hn_ne]

/-- Under equal-probability Bernoulli sampling `π_i = p` (`0 < p < 1`, `0 < n`), `surveyPlugInCV`
at `surveyIPWBasis` coincides identically with `surveyHajekFirstOrder`. -/
theorem surveyPlugInCV_bernoulli_const_eq_surveyHajekFirstOrder (hn : 0 < n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (Y : Fin n → ℝ) (ω : Fin n → Bool) :
    let P := bernoulliDesignMeasure (fun _ : Fin n ↦ p)
    surveyPlugInCV P bernoulliCoord Y (surveyIPWBasis P bernoulliCoord) ω =
      surveyHajekFirstOrder P bernoulliCoord Y ω := by
  intro P
  rw [surveyPlugInCV_apply, surveyHajekFirstOrder_apply,
    surveyGammaHat_bernoulli_const_eq_surveyHT hn hp0 hp1 Y ω]

end ClassicalConnections

/-! ### 5. Convergence of the Optimal Basis to the IPW Basis and Noiseless Outcomes -/

section EfficiencyAndNoiseless

/-- Canonical sign-aligned normalizing constant $c$ satisfying $c^2 = \sum_{i=1}^n \frac{1 - \pi_i}
{\pi_i}$ and $c \, u_1(M)^\top \Sigma^{1/2} \Pi^{-1} \mathbf{1}_n \ge 0$ under Bernoulli
sampling. -/
noncomputable def surveyNormalizedConst {n : ℕ} (π : Fin n → unitInterval) (μ σ_sq : ℝ) : ℝ :=
  if hn : 0 < n then
    let P := bernoulliDesignMeasure π
    let s := Real.sqrt (∑ i : Fin n, (1 - (π i : ℝ)) / (π i : ℝ))
    if 0 ≤ dotProduct (sortedEigenvector (surveyM P bernoulliCoord μ σ_sq) ⟨0, hn⟩)
        ((psdSqrt (surveyCovMatrix P bernoulliCoord) *
          (surveyPiMatrix P bernoulliCoord)⁻¹).mulVec (fun _ ↦ 1))
      then s else -s
  else 0
theorem surveyNormalizedConst_def {n : ℕ} (π : Fin n → unitInterval) (μ σ_sq : ℝ) :
    surveyNormalizedConst π μ σ_sq =
      if hn : 0 < n then
        let P := bernoulliDesignMeasure π
        let s := Real.sqrt (∑ i : Fin n, (1 - (π i : ℝ)) / (π i : ℝ))
        if 0 ≤ dotProduct (sortedEigenvector (surveyM P bernoulliCoord μ σ_sq) ⟨0, hn⟩)
            ((psdSqrt (surveyCovMatrix P bernoulliCoord) *
              (surveyPiMatrix P bernoulliCoord)⁻¹).mulVec (fun _ ↦ 1))
          then s else -s
      else 0 := by rfl

/-- `surveyNormalizedConst π μ σ_sq` satisfies both normalization conditions for every `0 < n`. -/
theorem surveyNormalizedConst_spec {n : ℕ} (π : Fin n → unitInterval) (μ σ_sq : ℝ) (hn : 0 < n) :
    let P := bernoulliDesignMeasure π
    (surveyNormalizedConst π μ σ_sq) ^ 2 = ∑ i : Fin n, (1 - (π i : ℝ)) / (π i : ℝ) ∧
      0 ≤ surveyNormalizedConst π μ σ_sq *
        dotProduct (sortedEigenvector (surveyM P bernoulliCoord μ σ_sq) ⟨0, hn⟩)
          ((psdSqrt (surveyCovMatrix P bernoulliCoord) *
            (surveyPiMatrix P bernoulliCoord)⁻¹).mulVec (fun _ ↦ 1)) := by
  intro P
  have hsum_nn : 0 ≤ ∑ i : Fin n, (1 - (π i : ℝ)) / (π i : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (sub_nonneg.mpr (π i).2.2) (π i).2.1
  rw [surveyNormalizedConst_def]; simp only [hn, ↓reduceDIte]
  split_ifs with hip
  · exact ⟨Real.sq_sqrt hsum_nn, mul_nonneg (Real.sqrt_nonneg _) hip⟩
  · exact ⟨by rw [neg_sq, Real.sq_sqrt hsum_nn],
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Real.sqrt_nonneg _)) (le_of_not_ge hip)⟩

private lemma psdSqrt_diagonal_of_nonneg {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    psdSqrt (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ Real.sqrt (d i)) := by
  have hD : (Matrix.diagonal d).PosSemidef := Matrix.PosSemidef.diagonal hd
  have hS : (Matrix.diagonal fun i ↦ Real.sqrt (d i)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun _ ↦ Real.sqrt_nonneg _
  rw [psdSqrt_def]; refine ((hD.eq_covSqrt_iff hS).mpr ?_).symm
  ext i j; by_cases hij : i = j
  · subst hij; simp [Real.mul_self_sqrt (hd i)]
  · simp [hij]

private lemma psdInvSqrt_diagonal_of_pos {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    psdInvSqrt (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) := by
  let s : Fin n → ℝ := fun i ↦ Real.sqrt (d i)
  have hsqrt : psdSqrt (Matrix.diagonal d) = Matrix.diagonal s :=
    psdSqrt_diagonal_of_nonneg fun i ↦ (hd i).le
  have hpos_s : ∀ i, 0 < s i := fun i ↦ Real.sqrt_pos.mpr (hd i)
  obtain ⟨u, hu⟩ := Pi.isUnit_iff.mpr fun i ↦ (hpos_s i).ne'.isUnit
  have hu_mat : IsUnit (Matrix.diagonal s) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hpos_s i).ne')
  rw [psdInvSqrt_def, ← psdSqrt_def, hsqrt, Matrix.IsUnit.pinv_eq_inv hu_mat, Matrix.inv_diagonal]
  congr 1; ext i; rw [← hu, Ring.inverse_unit]
  exact (congrFun (Units.val_inv_eq_inv_val u) i).trans (by simp [hu, s])

private def projPerp {n : ℕ} (v x : Fin n → ℝ) : Fin n → ℝ := x - (dotProduct v x) • v

private lemma dotProduct_projPerp_self {n : ℕ} {v : Fin n → ℝ} (hv : dotProduct v v = 1)
    (x : Fin n → ℝ) :
    dotProduct (projPerp v x) (projPerp v x) = dotProduct x x - (dotProduct v x) ^ 2 := by
  simp only [projPerp, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hv, dotProduct_comm x v]; ring

private lemma projPerp_smul_and_add {n : ℕ} {v : Fin n → ℝ} (hv : dotProduct v v = 1)
    (t : ℝ) (x : Fin n → ℝ) :
    projPerp v (t • x) = t • projPerp v x ∧ projPerp v (x + t • v) = projPerp v x := by
  refine ⟨by ext i; simp only [projPerp, Pi.sub_apply, Pi.smul_apply, dotProduct_smul,
    smul_eq_mul]; ring, ?_⟩
  ext i
  simp only [projPerp, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, dotProduct_add,
    dotProduct_smul, hv, smul_eq_mul]; ring

private lemma bernoulli_surveyM_mulVec {n : ℕ} {π : Fin n → unitInterval}
    (hπ_pos : ∀ i, 0 < (π i : ℝ)) (μ σ_sq : ℝ) :
    let P := bernoulliDesignMeasure π
    let w := (psdSqrt (surveyCovMatrix P bernoulliCoord) *
      (surveyPiMatrix P bernoulliCoord)⁻¹).mulVec (fun _ ↦ 1)
    (∀ i, w i = Real.sqrt ((π i : ℝ) * (1 - (π i : ℝ))) / (π i : ℝ)) ∧
      (∀ i, (w i) ^ 2 = (1 - (π i : ℝ)) / (π i : ℝ)) ∧
      ∀ x : Fin n → ℝ, (surveyM P bernoulliCoord μ σ_sq).mulVec x =
        (fun i ↦ σ_sq * ((1 - (π i : ℝ)) / (π i : ℝ)) * x i) + (μ ^ 2 * dotProduct w x) • w := by
  intro P w
  let d : Fin n → ℝ := fun i ↦ (π i : ℝ) * (1 - (π i : ℝ))
  have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ mul_nonneg (π i).2.1 (sub_nonneg.mpr (π i).2.2)
  have hπ' : ∀ i, 0 < surveyPi P bernoulliCoord i := fun i ↦ by simpa [P] using hπ_pos i
  have hsqrt : psdSqrt (surveyCovMatrix P bernoulliCoord) =
      Matrix.diagonal (fun i ↦ Real.sqrt (d i)) := by
    rw [show P = bernoulliDesignMeasure π from rfl, surveyCovMatrix_bernoulliDesignMeasure]
    exact psdSqrt_diagonal_of_nonneg hd_nn
  have hw_apply : ∀ i, w i = Real.sqrt (d i) / (π i : ℝ) := fun i ↦ by
    dsimp only [w]
    rw [← Matrix.mulVec_mulVec, mulVec_surveyPiMatrix_inv hπ', hsqrt, Matrix.mulVec_diagonal,
      show surveyPi P bernoulliCoord i = (π i : ℝ) from surveyPi_bernoulliDesignMeasure π i]; ring
  have hw_sq : ∀ i, (w i) ^ 2 = (1 - (π i : ℝ)) / (π i : ℝ) := fun i ↦ by
    rw [hw_apply i, div_pow, Real.sq_sqrt (hd_nn i)]; dsimp only [d]
    have hne := (hπ_pos i).ne'; field_simp [hne]
  refine ⟨hw_apply, hw_sq, fun x ↦ ?_⟩
  ext i
  have hz : ((surveyPiMatrix P bernoulliCoord)⁻¹ *
      psdSqrt (surveyCovMatrix P bernoulliCoord)).mulVec x = fun j ↦ w j * x j := by
    ext j; rw [← Matrix.mulVec_mulVec, mulVec_surveyPiMatrix_inv hπ']; dsimp only
    rw [hsqrt, Matrix.mulVec_diagonal, hw_apply j,
      show surveyPi P bernoulliCoord j = (π j : ℝ) from surveyPi_bernoulliDesignMeasure π j]; ring
  have he0 : (surveyOutcomeSecondMoment μ σ_sq).mulVec (fun j ↦ w j * x j) =
      fun j ↦ σ_sq * (w j * x j) + μ ^ 2 * dotProduct w x := by
    ext j; simp only [Matrix.mulVec, dotProduct, surveyOutcomeSecondMoment_apply, add_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1; simp [ite_mul]
  have hleft : ∀ z : Fin n → ℝ, ((psdSqrt (surveyCovMatrix P bernoulliCoord) *
      (surveyPiMatrix P bernoulliCoord)⁻¹).mulVec z) i = w i * z i := fun z ↦ by
    rw [← Matrix.mulVec_mulVec, hsqrt, Matrix.mulVec_diagonal, mulVec_surveyPiMatrix_inv hπ']
    dsimp only; rw [hw_apply i,
      show surveyPi P bernoulliCoord i = (π i : ℝ) from surveyPi_bernoulliDesignMeasure π i]; ring
  have hMeq : (surveyM P bernoulliCoord μ σ_sq).mulVec x =
      (psdSqrt (surveyCovMatrix P bernoulliCoord) * (surveyPiMatrix P bernoulliCoord)⁻¹).mulVec
        ((surveyOutcomeSecondMoment μ σ_sq).mulVec (((surveyPiMatrix P bernoulliCoord)⁻¹ *
          psdSqrt (surveyCovMatrix P bernoulliCoord)).mulVec x)) := by
    rw [surveyM_def]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hMeq, hz, he0, hleft]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc w i * (σ_sq * (w i * x i) + μ ^ 2 * dotProduct w x)
    _ = σ_sq * (w i) ^ 2 * x i + μ ^ 2 * dotProduct w x * w i := by ring
    _ = σ_sq * ((1 - (π i : ℝ)) / (π i : ℝ)) * x i + μ ^ 2 * dotProduct w x * w i := by
      rw [hw_sq i]

private lemma bernoulli_projPerp_u0_le {n : ℕ} (hn : 0 < n) {π : Fin n → unitInterval}
    {μ σ_sq δ c : ℝ} (hμ : μ ≠ 0) (hσ : 0 ≤ σ_sq) (hδ_pos : 0 < δ) (h1δ_pos : 0 < 1 - δ)
    (hπ : ∀ i : Fin n, δ ≤ (π i : ℝ) ∧ δ ≤ 1 - (π i : ℝ)) (hc_ne : c ≠ 0)
    (hww : dotProduct ((psdSqrt (surveyCovMatrix (bernoulliDesignMeasure π) bernoulliCoord) *
      (surveyPiMatrix (bernoulliDesignMeasure π) bernoulliCoord)⁻¹).mulVec (fun _ ↦ 1))
      ((psdSqrt (surveyCovMatrix (bernoulliDesignMeasure π) bernoulliCoord) *
      (surveyPiMatrix (bernoulliDesignMeasure π) bernoulliCoord)⁻¹).mulVec (fun _ ↦ 1)) = c ^ 2) :
    let P := bernoulliDesignMeasure π
    let w := (psdSqrt (surveyCovMatrix P bernoulliCoord) *
      (surveyPiMatrix P bernoulliCoord)⁻¹).mulVec (fun _ ↦ 1)
    let u₀ := sortedEigenvector (surveyM P bernoulliCoord μ σ_sq) ⟨0, hn⟩
    dotProduct (projPerp ((1 / c) • w) u₀) (projPerp ((1 / c) • w) u₀) ≤
      (σ_sq * ((1 - δ) / δ)) ^ 2 / (μ ^ 2 * c ^ 2) ^ 2 := by
  intro P w u₀
  have hπ_pos : ∀ i, 0 < (π i : ℝ) := fun i ↦ hδ_pos.trans_le (hπ i).1
  have h1π_nn : ∀ i, 0 ≤ 1 - (π i : ℝ) := fun i ↦ (hδ_pos.trans_le (hπ i).2).le
  rcases bernoulli_surveyM_mulVec hπ_pos μ σ_sq with ⟨_, _, hM_mulVec⟩
  let M := surveyM P bernoulliCoord μ σ_sq
  have hMsymm := isSymm_surveyM P bernoulliCoord μ σ_sq
  have hu₀_unit := dotProduct_sortedEigenvector_self hMsymm ⟨0, hn⟩
  let v : Fin n → ℝ := (1 / c) • w
  have hv_unit : dotProduct v v = 1 := by
    dsimp only [v]; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hww]
    field_simp [hc_ne]
  let lam₀ := sortedEigenvalue M ⟨0, hn⟩
  have hlam₀_ge : μ ^ 2 * c ^ 2 ≤ lam₀ := by
    refine le_trans ?_ (rayleighQuotient_le_sortedEigenvalue_zero_of_norm_eq_one hMsymm hn hv_unit)
    rw [show M.mulVec v = _ from hM_mulVec v, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hwv : dotProduct w v = c := by
      dsimp only [v]; rw [dotProduct_smul, smul_eq_mul, hww]; field_simp [hc_ne]
    have hdiag_nn : 0 ≤ dotProduct v (fun i ↦ σ_sq * ((1 - (π i : ℝ)) / (π i : ℝ)) * v i) :=
      Finset.sum_nonneg fun i _ ↦ by
        rw [show v i * (σ_sq * ((1 - (π i : ℝ)) / (π i : ℝ)) * v i) =
          σ_sq * ((1 - (π i : ℝ)) / (π i : ℝ)) * (v i) ^ 2 by ring]
        exact mul_nonneg (mul_nonneg hσ (div_nonneg (h1π_nn i) (hπ_pos i).le)) (sq_nonneg _)
    rw [dotProduct_comm v w, hwv]; nlinarith
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
  have hlam₀_pos : 0 < lam₀ := (mul_pos (sq_pos_of_ne_zero hμ) hc2_pos).trans_le hlam₀_ge
  let y : Fin n → ℝ := fun i ↦ σ_sq * ((1 - (π i : ℝ)) / (π i : ℝ)) * u₀ i
  have hproj_eq : lam₀ • projPerp v u₀ = projPerp v y := by
    have hw_cv : w = c • v := by ext i; dsimp only [v]; simp [hc_ne]
    calc lam₀ • projPerp v u₀
      _ = projPerp v (lam₀ • u₀) := (projPerp_smul_and_add hv_unit lam₀ u₀).1.symm
      _ = projPerp v (M.mulVec u₀) := by rw [mulVec_sortedEigenvector hMsymm ⟨0, hn⟩]
      _ = projPerp v (y + (μ ^ 2 * dotProduct w u₀ * c) • v) := by
        have hMu : M.mulVec u₀ = y + (μ ^ 2 * dotProduct w u₀) • w := hM_mulVec u₀
        have hvw : (μ ^ 2 * dotProduct w u₀) • w = (μ ^ 2 * dotProduct w u₀ * c) • v := by
          dsimp only [v]; rw [smul_smul]; congr 1; field_simp [hc_ne]
        rw [hMu, hvw]
      _ = projPerp v y := (projPerp_smul_and_add hv_unit _ y).2
  have hyy_le : dotProduct y y ≤ (σ_sq * ((1 - δ) / δ)) ^ 2 := by
    have hsum_u : ∑ i : Fin n, (u₀ i) ^ 2 = 1 :=
      (Finset.sum_congr rfl fun i _ ↦ sq (u₀ i)).trans hu₀_unit
    calc dotProduct y y
      _ = ∑ i : Fin n, (σ_sq * ((1 - (π i : ℝ)) / (π i : ℝ))) ^ 2 * (u₀ i) ^ 2 := by
        simp only [dotProduct, y]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i : Fin n, (σ_sq * ((1 - δ) / δ)) ^ 2 * (u₀ i) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg hσ (div_nonneg (h1π_nn i) (hπ_pos i).le))
            (mul_le_mul_of_nonneg_left
              (div_le_div₀ h1δ_pos.le (by linarith [(hπ i).1]) hδ_pos (hπ i).1) hσ) 2)
          (sq_nonneg _)
      _ = (σ_sq * ((1 - δ) / δ)) ^ 2 := by rw [← Finset.mul_sum, hsum_u, mul_one]
  have h1 : lam₀ ^ 2 * dotProduct (projPerp v u₀) (projPerp v u₀) ≤ (σ_sq * ((1 - δ) / δ)) ^ 2 := by
    have heq : lam₀ ^ 2 * dotProduct (projPerp v u₀) (projPerp v u₀) =
        dotProduct (projPerp v y) (projPerp v y) := by
      rw [← hproj_eq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    rw [heq, dotProduct_projPerp_self hv_unit y]; exact (sub_le_self _ (sq_nonneg _)).trans hyy_le
  exact ((le_div_iff₀' (sq_pos_of_pos hlam₀_pos)).mpr h1).trans
    (div_le_div_of_nonneg_left (sq_nonneg _)
      (sq_pos_of_pos (mul_pos (sq_pos_of_ne_zero hμ) hc2_pos))
      (pow_le_pow_left₀ (mul_nonneg (sq_nonneg μ) (sq_nonneg c)) hlam₀_ge 2))

/-- Explicit finite-sample Euclidean norm bound between `surveyOptBasis` and `surveyIPWBasis` under
independent Bernoulli sampling when `π_lo * n ^ (-β) ≤ π_i` and `π_lo * n ^ (-β) ≤ 1 - π_i`. -/
theorem norm_surveyOptBasis_sub_surveyIPWBasis_le {n : ℕ} (hn : 0 < n) {π : Fin n → unitInterval}
    {μ σ_sq π_lo β c : ℝ} (hμ : μ ≠ 0) (hσ : 0 ≤ σ_sq) (hπ_lo : 0 < π_lo)
    (hπ : ∀ i : Fin n, π_lo * (n : ℝ) ^ (-β) ≤ (π i : ℝ) ∧
      π_lo * (n : ℝ) ^ (-β) ≤ 1 - (π i : ℝ))
    (hc_sq : c ^ 2 = ∑ i : Fin n, (1 - (π i : ℝ)) / (π i : ℝ))
    (hc_dot : 0 ≤ c * dotProduct
      (sortedEigenvector (surveyM (bernoulliDesignMeasure π) bernoulliCoord μ σ_sq) ⟨0, hn⟩)
      ((psdSqrt (surveyCovMatrix (bernoulliDesignMeasure π) bernoulliCoord) *
        (surveyPiMatrix (bernoulliDesignMeasure π) bernoulliCoord)⁻¹).mulVec (fun _ ↦ 1))) :
    let P := bernoulliDesignMeasure π
    Real.sqrt (∑ i : Fin n, (surveyOptBasis P bernoulliCoord μ σ_sq c hn i -
        surveyIPWBasis P bernoulliCoord i) ^ 2) ≤
      (Real.sqrt 2 * σ_sq / μ ^ 2) *
        ((1 - π_lo * (n : ℝ) ^ (-β)) / (π_lo ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * β))) := by
  intro P
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let δ := π_lo * (n : ℝ) ^ (-β)
  have hδ_pos : 0 < δ := mul_pos hπ_lo (Real.rpow_pos_of_pos hn_pos (-β))
  have h1δ_pos : 0 < 1 - δ := by linarith [(hπ ⟨0, hn⟩).1, (hπ ⟨0, hn⟩).2]
  let d : Fin n → ℝ := fun i ↦ (π i : ℝ) * (1 - (π i : ℝ))
  have hπ_pos : ∀ i, 0 < (π i : ℝ) := fun i ↦ hδ_pos.trans_le (hπ i).1
  have hd_ge : ∀ i, δ * (1 - δ) ≤ d i := fun i ↦ by dsimp only [d]; nlinarith [(hπ i).1, (hπ i).2]
  have hd_pos : ∀ i, 0 < d i := fun i ↦ (mul_pos hδ_pos h1δ_pos).trans_le (hd_ge i)
  have hinvsqrt_eq : psdInvSqrt (surveyCovMatrix P bernoulliCoord) =
      Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) := by
    rw [show P = bernoulliDesignMeasure π from rfl, surveyCovMatrix_bernoulliDesignMeasure]
    exact psdInvSqrt_diagonal_of_pos hd_pos
  rcases bernoulli_surveyM_mulVec hπ_pos μ σ_sq with ⟨hw_apply, hw_sq, _⟩
  let w := (psdSqrt (surveyCovMatrix P bernoulliCoord) *
    (surveyPiMatrix P bernoulliCoord)⁻¹).mulVec (fun _ ↦ 1)
  have hww : dotProduct w w = c ^ 2 := by
    rw [hc_sq, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ (sq (w i)).symm.trans (hw_sq i)
  have hc2_ge : (n : ℝ) * (δ / (1 - δ)) ≤ c ^ 2 := by
    rw [hc_sq]
    calc (n : ℝ) * (δ / (1 - δ)) = ∑ _i : Fin n, δ / (1 - δ) := by simp
      _ ≤ ∑ i : Fin n, (1 - (π i : ℝ)) / (π i : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ div_le_div₀ (sub_nonneg.mpr (π i).2.2) (hπ i).2 (hπ_pos i)
          (by linarith [(hπ i).2])
  have hc2_pos : 0 < c ^ 2 := (mul_pos hn_pos (div_pos hδ_pos h1δ_pos)).trans_le hc2_ge
  have hc_ne : c ≠ 0 := fun h ↦ hc2_pos.ne' (by simp [h])
  let u₀ := sortedEigenvector (surveyM P bernoulliCoord μ σ_sq) ⟨0, hn⟩
  have hu₀_unit := dotProduct_sortedEigenvector_self (isSymm_surveyM P bernoulliCoord μ σ_sq)
    ⟨0, hn⟩
  let v : Fin n → ℝ := (1 / c) • w
  have hv_unit : dotProduct v v = 1 := by
    dsimp only [v]; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hww]
    field_simp [hc_ne]
  have hdiff_sq : ∑ i : Fin n,
        (surveyOptBasis P bernoulliCoord μ σ_sq c hn i - surveyIPWBasis P bernoulliCoord i) ^ 2 ≤
      (c ^ 2 / (δ * (1 - δ))) * ∑ i : Fin n, (u₀ i - v i) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hterm : surveyOptBasis P bernoulliCoord μ σ_sq c hn i -
        surveyIPWBasis P bernoulliCoord i = c * (Real.sqrt (d i))⁻¹ * (u₀ i - v i) := by
      rw [surveyOptBasis_apply, hinvsqrt_eq, Matrix.mulVec_diagonal, surveyIPWBasis_apply,
        show surveyPi P bernoulliCoord i = (π i : ℝ) from surveyPi_bernoulliDesignMeasure π i]
      have hs_ne := (Real.sqrt_pos.mpr (hd_pos i)).ne'; have hp_ne := (hπ_pos i).ne'
      dsimp only [v, u₀]; rw [Pi.smul_apply, smul_eq_mul, show w i = _ from hw_apply i]
      dsimp only [d] at hs_ne ⊢; field_simp [hs_ne, hp_ne, hc_ne]
    rw [hterm, mul_pow, mul_pow, inv_pow, Real.sq_sqrt (hd_pos i).le]
    have hinv_le : (d i)⁻¹ ≤ 1 / (δ * (1 - δ)) :=
      (one_div (d i)) ▸ one_div_le_one_div_of_le (mul_pos hδ_pos h1δ_pos) (hd_ge i)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (sq_nonneg c))
      (sq_nonneg _)).trans_eq (by ring)
  let ζ := dotProduct v u₀
  have hζ_nn : 0 ≤ ζ := by
    rw [show ζ = (c * dotProduct u₀ w) / c ^ 2 by
      dsimp only [ζ, v]
      rw [smul_dotProduct, smul_eq_mul, dotProduct_comm w u₀]; field_simp [hc_ne]]
    exact div_nonneg hc_dot hc2_pos.le
  have huv_sq : ∑ i : Fin n, (u₀ i - v i) ^ 2 = 2 * (1 - ζ) := by
    rw [show ∑ i : Fin n, (u₀ i - v i) ^ 2 = dotProduct (u₀ - v) (u₀ - v) by simp [dotProduct, sq],
      sub_dotProduct, dotProduct_sub, dotProduct_sub, hu₀_unit, hv_unit, dotProduct_comm u₀ v]
    dsimp only [ζ]; ring
  have hζ_le1 : ζ ≤ 1 := by
    have hnn : 0 ≤ ∑ i : Fin n, (u₀ i - v i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [huv_sq]
  have h1ζ_le : 2 * (1 - ζ) ≤ 2 * dotProduct (projPerp v u₀) (projPerp v u₀) := by
    rw [dotProduct_projPerp_self hv_unit u₀, hu₀_unit]; dsimp only [ζ]; nlinarith
  have hperp_le := bernoulli_projPerp_u0_le hn hμ hσ hδ_pos h1δ_pos hπ hc_ne hww
  let B := (Real.sqrt 2 * σ_sq / μ ^ 2) *
    ((1 - δ) / (π_lo ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * β)))
  have hB_nn : 0 ≤ B := mul_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hσ) (sq_nonneg μ))
    (div_nonneg h1δ_pos.le (mul_nonneg (sq_nonneg π_lo) (Real.rpow_nonneg hn_pos.le _)))
  have hrpow_id : (n : ℝ) * δ ^ 4 = (π_lo ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * β)) ^ 2 := by
    dsimp only [δ]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-β)) 4, ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 2 - 2 * β)) 2, ← Real.rpow_mul hn_pos.le]
    calc (n : ℝ) * (π_lo ^ 4 * (n : ℝ) ^ (-β * (4 : ℕ)))
      _ = π_lo ^ 4 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-β * (4 : ℕ))) := by rw [Real.rpow_one]; ring
      _ = π_lo ^ 4 * (n : ℝ) ^ (1 + -β * (4 : ℕ)) := by rw [← Real.rpow_add hn_pos]
      _ = (π_lo ^ 2) ^ 2 * (n : ℝ) ^ (((1 : ℝ) / 2 - 2 * β) * (2 : ℕ)) := by
        congr 1; · ring
        · congr 1; push_cast; ring
  have hstep1 : ∑ i : Fin n,
        (surveyOptBasis P bernoulliCoord μ σ_sq c hn i - surveyIPWBasis P bernoulliCoord i) ^ 2 ≤
      (2 * σ_sq ^ 2 / μ ^ 4) * ((1 - δ) / (δ ^ 3 * c ^ 2)) := by
    rw [huv_sq] at hdiff_sq
    exact (hdiff_sq.trans (mul_le_mul_of_nonneg_left
      (h1ζ_le.trans (mul_le_mul_of_nonneg_left hperp_le zero_le_two))
      (div_nonneg hc2_pos.le (mul_pos hδ_pos h1δ_pos).le))).trans_eq
      (by field_simp [hδ_pos.ne', h1δ_pos.ne', hμ, hc_ne])
  have hstep2 : (1 - δ) / (δ ^ 3 * c ^ 2) ≤ (1 - δ) ^ 2 / ((n : ℝ) * δ ^ 4) := by
    have hd3c2 : (n : ℝ) * δ ^ 4 / (1 - δ) ≤ δ ^ 3 * c ^ 2 :=
      (show (n : ℝ) * δ ^ 4 / (1 - δ) = δ ^ 3 * ((n : ℝ) * (δ / (1 - δ))) by
        field_simp [h1δ_pos.ne']).trans_le
        (mul_le_mul_of_nonneg_left hc2_ge (pow_nonneg hδ_pos.le 3))
    exact (div_le_div_of_nonneg_left h1δ_pos.le
      (div_pos (mul_pos hn_pos (pow_pos hδ_pos 4)) h1δ_pos) hd3c2).trans_eq
      (by field_simp [h1δ_pos.ne', hn_pos.ne', hδ_pos.ne'])
  have hB_sq : (2 * σ_sq ^ 2 / μ ^ 4) * ((1 - δ) ^ 2 / ((n : ℝ) * δ ^ 4)) = B ^ 2 := by
    rw [hrpow_id]; dsimp only [B]
    have hden_ne :=
      (mul_pos (sq_pos_of_pos hπ_lo) (Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / 2 - 2 * β))).ne'
    field_simp [hμ, hden_ne]; rw [Real.sq_sqrt zero_le_two]; ring
  exact Real.sqrt_le_iff.mpr ⟨hB_nn,
    (hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))).trans_eq hB_sq⟩

/-- **Asymptotic convergence of the optimal basis to the IPW basis under Bernoulli sampling**:
when `μ ≠ 0`, `0 ≤ σ_sq`, `β < 1 / 4`, and eventually `π_lo * n ^ (-β) ≤ π_i` and
`π_lo * n ^ (-β) ≤ 1 - π_i`, the Euclidean distance between `surveyOptBasis` (with sign-aligned
normalizing sequence `c n`) and `surveyIPWBasis` converges to `0` as `n → ∞`. -/
theorem tendsto_surveyOptBasis_sub_surveyIPWBasis {π : (n : ℕ) → Fin n → unitInterval}
    {μ σ_sq π_lo β : ℝ} {c : ℕ → ℝ} (hμ : μ ≠ 0) (hσ : 0 ≤ σ_sq) (hπ_lo : 0 < π_lo)
    (hβ : β < 1 / 4)
    (hπ : ∀ᶠ n : ℕ in atTop, ∀ i : Fin n,
      π_lo * (n : ℝ) ^ (-β) ≤ (π n i : ℝ) ∧ π_lo * (n : ℝ) ^ (-β) ≤ 1 - (π n i : ℝ))
    (hc : ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      (c n) ^ 2 = ∑ i : Fin n, (1 - (π n i : ℝ)) / (π n i : ℝ) ∧
        0 ≤ c n * dotProduct
          (sortedEigenvector
            (surveyM (bernoulliDesignMeasure (π n)) bernoulliCoord μ σ_sq) ⟨0, hn⟩)
          ((psdSqrt (surveyCovMatrix (bernoulliDesignMeasure (π n)) bernoulliCoord) *
            (surveyPiMatrix (bernoulliDesignMeasure (π n)) bernoulliCoord)⁻¹).mulVec
              (fun _ ↦ 1))) :
    Tendsto (fun n : ℕ ↦ if hn : 0 < n then
      Real.sqrt (∑ i : Fin n,
        (surveyOptBasis (bernoulliDesignMeasure (π n)) bernoulliCoord μ σ_sq (c n) hn i -
          surveyIPWBasis (bernoulliDesignMeasure (π n)) bernoulliCoord i) ^ 2)
      else 0) atTop (𝓝 0) := by
  let γ := (1 : ℝ) / 2 - 2 * β
  have hγ : 0 < γ := by dsimp only [γ]; linarith
  let C := Real.sqrt 2 * σ_sq / (μ ^ 2 * π_lo ^ 2)
  have htend_upper : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-γ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_upper
    (Eventually.of_forall fun n ↦ by split_ifs <;> positivity) ?_
  filter_upwards [eventually_gt_atTop 0, hπ, hc] with n hn hπn hcn
  simp only [hn, ↓reduceDIte]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1δ_le : 1 - π_lo * (n : ℝ) ^ (-β) ≤ 1 := by
    linarith [mul_pos hπ_lo (Real.rpow_pos_of_pos hn_pos (-β))]
  refine (norm_surveyOptBasis_sub_surveyIPWBasis_le hn hμ hσ hπ_lo hπn (hcn hn).1 (hcn hn).2).trans
    ?_
  calc (Real.sqrt 2 * σ_sq / μ ^ 2) *
        ((1 - π_lo * (n : ℝ) ^ (-β)) / (π_lo ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * β)))
    _ ≤ (Real.sqrt 2 * σ_sq / μ ^ 2) * (1 / (π_lo ^ 2 * (n : ℝ) ^ γ)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right h1δ_le
          (mul_nonneg (sq_nonneg π_lo) (Real.rpow_nonneg hn_pos.le γ)))
        (div_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hσ) (sq_nonneg μ))
    _ = C * (n : ℝ) ^ (-γ) := by
      dsimp only [C]; rw [Real.rpow_neg hn_pos.le]
      field_simp [hμ, hπ_lo.ne', (Real.rpow_pos_of_pos hn_pos γ).ne']

/-- Instantiation of `tendsto_surveyOptBasis_sub_surveyIPWBasis` at `surveyNormalizedConst`. -/
theorem tendsto_surveyOptBasis_surveyNormalizedConst_sub_surveyIPWBasis
    {π : (n : ℕ) → Fin n → unitInterval} {μ σ_sq π_lo β : ℝ} (hμ : μ ≠ 0) (hσ : 0 ≤ σ_sq)
    (hπ_lo : 0 < π_lo) (hβ : β < 1 / 4)
    (hπ : ∀ᶠ n : ℕ in atTop, ∀ i : Fin n,
      π_lo * (n : ℝ) ^ (-β) ≤ (π n i : ℝ) ∧ π_lo * (n : ℝ) ^ (-β) ≤ 1 - (π n i : ℝ)) :
    Tendsto (fun n : ℕ ↦ if hn : 0 < n then
      Real.sqrt (∑ i : Fin n,
        (surveyOptBasis (bernoulliDesignMeasure (π n)) bernoulliCoord μ σ_sq
          (surveyNormalizedConst (π n) μ σ_sq) hn i -
          surveyIPWBasis (bernoulliDesignMeasure (π n)) bernoulliCoord i) ^ 2)
      else 0) atTop (𝓝 0) :=
  tendsto_surveyOptBasis_sub_surveyIPWBasis hμ hσ hπ_lo hβ hπ
    (Eventually.of_forall fun n hn ↦ surveyNormalizedConst_spec (π n) μ σ_sq hn)

/-- Concrete non-vacuity instantiation on homogeneous Bernoulli designs `π n i = p` with
`0 < (p : ℝ) < 1`. -/
theorem tendsto_surveyOptBasis_const_bernoulli_sub_surveyIPWBasis {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {μ σ_sq : ℝ} (hμ : μ ≠ 0) (hσ : 0 ≤ σ_sq) :
    Tendsto (fun n : ℕ ↦ if hn : 0 < n then
      Real.sqrt (∑ i : Fin n,
        (surveyOptBasis (bernoulliDesignMeasure (fun _ : Fin n ↦ p)) bernoulliCoord μ σ_sq
          (surveyNormalizedConst (fun _ : Fin n ↦ p) μ σ_sq) hn i -
          surveyIPWBasis (bernoulliDesignMeasure (fun _ : Fin n ↦ p)) bernoulliCoord i) ^ 2)
      else 0) atTop (𝓝 0) :=
  tendsto_surveyOptBasis_surveyNormalizedConst_sub_surveyIPWBasis hμ hσ
    (lt_min hp0 (sub_pos.mpr hp1)) (by norm_num : (0 : ℝ) < 1 / 4)
    (Eventually.of_forall fun _ _ ↦ by
      simp only [neg_zero, Real.rpow_zero, mul_one]; exact ⟨min_le_left _ _, min_le_right _ _⟩)

section NoiselessOutcomes
variable {Ω : Type*} {n : ℕ} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Fin n → Ω → Bool}

/-- **Noiseless outcomes — zero variance at scaled IPW basis**: when `Y = fun _ ↦ y` is constant,
every nonzero scaling `a_i = c / π_i` (`c ≠ 0`) achieves
`variance (surveyCV P W Y a (surveyOptGamma P W Y a)) P = 0`. -/
theorem variance_surveyCV_opt_noiseless_eq_zero (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hπ : ∀ i, 0 < surveyPi P W i) (y : ℝ) {c : ℝ} (hc : c ≠ 0) :
    variance (surveyCV P W (fun _ ↦ y) (fun i ↦ c / surveyPi P W i)
      (surveyOptGamma P W (fun _ ↦ y) (fun i ↦ c / surveyPi P W i))) P = 0 := by
  by_cases hy : y = 0
  · subst hy; rw [variance_surveyCV_opt_eq hn hW hπ]; simp [dotProduct]
  · have hscale : (fun i : Fin n ↦ c / surveyPi P W i) =
        (c / y) • (fun i : Fin n ↦ y / surveyPi P W i) := by
      ext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hy]
    rw [hscale, variance_surveyCV_opt_smul hn hW hπ _ _ (div_ne_zero hc hy)]
    exact variance_surveyCV_opt_div_surveyPi_eq_zero hn hW hπ (fun _ ↦ y)

/-- **Noiseless outcomes — global variance optimality of scaled IPW basis**: when `Y = fun _ ↦ y`
is constant and `c ≠ 0`, `a = fun i ↦ c / surveyPi P W i` minimizes
`variance (surveyCV P W Y b (surveyOptGamma P W Y b)) P` over all `b : Fin n → ℝ`. -/
theorem variance_surveyCV_opt_noiseless_le (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hπ : ∀ i, 0 < surveyPi P W i) (y : ℝ) {c : ℝ} (hc : c ≠ 0) (b : Fin n → ℝ) :
    variance (surveyCV P W (fun _ ↦ y) (fun i ↦ c / surveyPi P W i)
      (surveyOptGamma P W (fun _ ↦ y) (fun i ↦ c / surveyPi P W i))) P ≤
      variance (surveyCV P W (fun _ ↦ y) b (surveyOptGamma P W (fun _ ↦ y) b)) P := by
  rw [variance_surveyCV_opt_noiseless_eq_zero hn hW hπ y hc]; exact variance_nonneg _ P

end NoiselessOutcomes
end EfficiencyAndNoiseless

end Papers.arxiv_2608_15333
