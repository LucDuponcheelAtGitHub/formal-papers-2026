module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiji Xiao, Yufeng Zhang, Chubo Liu, Yan
   Ding, Keqin Li, Kenli Li, "Relaxed Triangle Inequality for Kullback-Leibler Divergence
   Between Multivariate Gaussian Distributions", arXiv:2602.02577 (v2),
   https://arxiv.org/abs/2602.02577v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Papers.arxiv_2602_02577.MatrixOptimization
public import Papers.arxiv_2602_02577.MaxH

/-!
# Core Gaussian KL Supremum Relative to the Standard Normal Distribution

This module formalizes Equation (1) (`\label{eq_closedFormKLForGauss}`, `sections/intro.tex:13-18`),
Section IV.A (`sections/method.tex:6-134`), and Appendix D
(`appendix/KLSupremumForNormal.tex:1-123`) of `arXiv:2602.02577v2` on the canonical multivariate
Gaussian probability measures (`ProbabilityTheory.multivariateGaussian`,
`ProbabilityTheory.stdGaussian`) and Kullback–Leibler divergence (`InformationTheory.klDiv`):

1. **The dimension-free supremum function $H^*(\Delta_1, \Delta_2)$** (`klSupremumBound`):
   $$H^*(\Delta_1, \Delta_2) = \frac{1}{2}[w_2(2\Delta_1) - 1][w_2(2\Delta_2) - 1]
     + \Delta_1 + \Delta_2 = \frac{1}{2} F(2\Delta_1, 2\Delta_2),$$
   its symmetry in $(\Delta_1, \Delta_2)$, boundary evaluations, and strict monotonicity in each
   argument (`sections/experiment.tex:11`).
2. **Closed-form Gaussian KL identities and injectivity of parameters**:
   exact equivalence between `InformationTheory.klDiv` on `multivariateGaussian` and the
   trace-log-determinant-quadratic expression of Equation (1), forward and reverse standard-normal
   KL formulas (`appendix/KLSupremumForNormal.tex:5-22`), and parameter uniqueness
   `multivariateGaussian m₁ S₁ = multivariateGaussian m₂ S₂ ↔ m₁ = m₂ ∧ S₁ = S₂`.
3. **Subproblem decomposition and compatibility on $\Omega(\Delta_1, \Delta_2)$**
   (Steps 1–5 of Section IV.A, `sections/method.tex:42-102`,
   `appendix/KLSupremumForNormal.tex:4-84`):
   extraction of auxiliary trace-log-det excesses $(x_0, y_0) \in \Omega(\Delta_1, \Delta_2)$,
   pointwise upper bound $\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_2) \le H(x_0, y_0; \Delta_1,
   \Delta_2)$, and simultaneous compatibility of Problems $P_\mu$ and $P_\Sigma$ for every
   $(x_0, y_0) \in \Omega(\Delta_1, \Delta_2)$.
4. **Core Lemma IV.1 (`\label{lem_KLSupremumForNormal}`, `sections/method.tex:9-34`)**:
   under $\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}(0, I)) = \Delta_1$ and
   $\mathrm{KL}(\mathcal{N}(0, I) \| \mathcal{N}_2) = \Delta_2$ with $\Delta_1, \Delta_2 > 0$,
   $\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_2) \le H^*(\Delta_1, \Delta_2)$, explicit attainment by
   simultaneous rank-one spike covariances, complete necessary and sufficient equality conditions
   ($\mu_1 = \mu_2 = 0$, $\Sigma_1 = Q \mathrm{diag}(w_2(2\Delta_1), 1, \dots, 1) Q^\top$,
   $\Sigma_2 = Q \mathrm{diag}(w_2(2\Delta_2)^{-1}, 1, \dots, 1) Q^\top$), and exact dimension-free
   `sSup` evaluation.

## Main declarations

* `Papers.arxiv_2602_02577.klSupremumBound`,
  `Papers.arxiv_2602_02577.klSupremumBound_eq_half_auxF`,
  `Papers.arxiv_2602_02577.klSupremumBound_comm`,
  `Papers.arxiv_2602_02577.strictMonoOn_klSupremumBound_left`,
  `Papers.arxiv_2602_02577.strictMonoOn_klSupremumBound_right`.
* `Papers.arxiv_2602_02577.toReal_klDiv_multivariateGaussian_eq_paperForm`,
  `Papers.arxiv_2602_02577.toReal_klDiv_multivariateGaussian_stdGaussian`,
  `Papers.arxiv_2602_02577.toReal_klDiv_stdGaussian_multivariateGaussian`,
  `Papers.arxiv_2602_02577.multivariateGaussian_eq_iff`,
  `Papers.arxiv_2602_02577.toReal_klDiv_multivariateGaussian_eq_zero_iff`.
* `Papers.arxiv_2602_02577.exists_omegaDomain_coords_of_klDiv_stdGaussian`,
  `Papers.arxiv_2602_02577.exists_multivariateGaussian_eq_auxH`.
* `Papers.arxiv_2602_02577.toReal_klDiv_le_klSupremumBound_stdGaussian`,
  `Papers.arxiv_2602_02577.klDiv_le_ofReal_klSupremumBound_stdGaussian`,
  `Papers.arxiv_2602_02577.klDiv_spikeDiag_stdGaussian_attainment`,
  `Papers.arxiv_2602_02577.toReal_klDiv_eq_klSupremumBound_stdGaussian_iff`,
  `Papers.arxiv_2602_02577.toReal_klDiv_eq_klSupremumBound_stdGaussian_iff_at`,
  `Papers.arxiv_2602_02577.sSup_klDiv_stdGaussian_eq_klSupremumBound`.

## Source correspondence

* `sections/intro.tex`:
  - Equation (1) (`\label{eq_closedFormKLForGauss}`, lines 13–18):
    `toReal_klDiv_multivariateGaussian_eq_paperForm`.
* `sections/method.tex` & `appendix/KLSupremumForNormal.tex`:
  - Core Lemma IV.1 (`\label{lem_KLSupremumForNormal}`, `sections/method.tex:9-34`,
    `appendix/KLSupremumForNormal.tex:3-122`):
    `toReal_klDiv_le_klSupremumBound_stdGaussian`,
    `klDiv_le_ofReal_klSupremumBound_stdGaussian`,
    `klDiv_spikeDiag_stdGaussian_attainment`,
    `toReal_klDiv_eq_klSupremumBound_stdGaussian_iff`,
    `toReal_klDiv_eq_klSupremumBound_stdGaussian_iff_at`,
    `sSup_klDiv_stdGaussian_eq_klSupremumBound`.
  - Steps 1–5 (`\label{question_normalgaussTrans}`,
    `sections/method.tex:43-102`, `appendix/KLSupremumForNormal.tex:4-84`):
    `exists_omegaDomain_coords_of_klDiv_stdGaussian`,
    `exists_multivariateGaussian_eq_auxH`.
* `sections/experiment.tex`:
  - Monotonicity and symmetry of $H^*(\Delta_1, \Delta_2)$ (lines 11–12):
    `klSupremumBound_comm`, `strictMonoOn_klSupremumBound_left`,
    `strictMonoOn_klSupremumBound_right`.

## Formalization Notes

None.
-/

public section

noncomputable section

open InformationTheory Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2602_02577

/-! ### 1. The dimension-free supremum function $H^*(\Delta_1, \Delta_2)$ -/

/-- The tight dimension-free KL supremum bound
$H^*(\Delta_1, \Delta_2) = \frac{1}{2}(w_2(2\Delta_1) - 1)(w_2(2\Delta_2) - 1)
+ \Delta_1 + \Delta_2$ from Lemma IV.1 and Theorem IV.2 (`sections/method.tex:21, 104, 150`). -/
def klSupremumBound (Δ₁ Δ₂ : ℝ) : ℝ :=
  2⁻¹ * (w2 (2 * Δ₁) - 1) * (w2 (2 * Δ₂) - 1) + Δ₁ + Δ₂

/-- Definitional unfolding of `klSupremumBound`. -/
theorem klSupremumBound_def (Δ₁ Δ₂ : ℝ) :
    klSupremumBound Δ₁ Δ₂ = 2⁻¹ * (w2 (2 * Δ₁) - 1) * (w2 (2 * Δ₂) - 1) + Δ₁ + Δ₂ := by
  rfl

/-- Equivalence $H^*(\Delta_1, \Delta_2) = \frac{1}{2} F(2\Delta_1, 2\Delta_2)$
(`sections/method.tex:104`). -/
theorem klSupremumBound_eq_half_auxF (Δ₁ Δ₂ : ℝ) :
    klSupremumBound Δ₁ Δ₂ = 2⁻¹ * auxF (2 * Δ₁) (2 * Δ₂) := by
  rw [klSupremumBound_def, auxF_def]
  ring

@[simp, grind =]
theorem klSupremumBound_zero_left (Δ₂ : ℝ) : klSupremumBound 0 Δ₂ = Δ₂ := by
  simp [klSupremumBound]

@[simp, grind =]
theorem klSupremumBound_zero_right (Δ₁ : ℝ) : klSupremumBound Δ₁ 0 = Δ₁ := by
  simp [klSupremumBound]

/-- Symmetry $H^*(\Delta_1, \Delta_2) = H^*(\Delta_2, \Delta_1)$ (`sections/experiment.tex:11`). -/
theorem klSupremumBound_comm (Δ₁ Δ₂ : ℝ) :
    klSupremumBound Δ₁ Δ₂ = klSupremumBound Δ₂ Δ₁ := by
  rw [klSupremumBound_eq_half_auxF, klSupremumBound_eq_half_auxF, auxF_comm]

theorem klSupremumBound_nonneg {Δ₁ Δ₂ : ℝ} (hΔ₁ : 0 ≤ Δ₁) (hΔ₂ : 0 ≤ Δ₂) :
    0 ≤ klSupremumBound Δ₁ Δ₂ := by
  rw [klSupremumBound_eq_half_auxF]
  exact mul_nonneg (by norm_num) (auxF_nonneg (by positivity) (by positivity))

/-- Strict monotonicity of $\Delta_1 \mapsto H^*(\Delta_1, \Delta_2)$ on $[0, \infty)$ for every
fixed $\Delta_2 \ge 0$ (`sections/experiment.tex:11`). -/
theorem strictMonoOn_klSupremumBound_left {Δ₂ : ℝ} (hΔ₂ : 0 ≤ Δ₂) :
    StrictMonoOn (fun Δ₁ ↦ klSupremumBound Δ₁ Δ₂) (Ici 0) := by
  intro a ha b hb hab
  dsimp only
  rw [klSupremumBound_def, klSupremumBound_def]
  have hw_le : w2 (2 * a) ≤ w2 (2 * b) :=
    monotoneOn_w2 (mul_nonneg zero_le_two ha) (mul_nonneg zero_le_two hb) (by linarith)
  have hwΔ₂ : 0 ≤ w2 (2 * Δ₂) - 1 := w2_sub_one_nonneg (mul_nonneg zero_le_two hΔ₂)
  have hprod : 2⁻¹ * (w2 (2 * a) - 1) * (w2 (2 * Δ₂) - 1) ≤
      2⁻¹ * (w2 (2 * b) - 1) * (w2 (2 * Δ₂) - 1) := by
    have h1 : 2⁻¹ * (w2 (2 * a) - 1) ≤ 2⁻¹ * (w2 (2 * b) - 1) := by linarith
    exact mul_le_mul_of_nonneg_right h1 hwΔ₂
  linarith

/-- Strict monotonicity of $\Delta_2 \mapsto H^*(\Delta_1, \Delta_2)$ on $[0, \infty)$ for every
fixed $\Delta_1 \ge 0$ (`sections/experiment.tex:11`). -/
theorem strictMonoOn_klSupremumBound_right {Δ₁ : ℝ} (hΔ₁ : 0 ≤ Δ₁) :
    StrictMonoOn (fun Δ₂ ↦ klSupremumBound Δ₁ Δ₂) (Ici 0) := by
  intro a ha b hb hab
  dsimp only
  rw [klSupremumBound_comm Δ₁ a, klSupremumBound_comm Δ₁ b]
  exact strictMonoOn_klSupremumBound_left hΔ₁ ha hb hab

/-- Joint monotonicity of `klSupremumBound` on $[0, \infty)^2$. -/
theorem klSupremumBound_le_klSupremumBound {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    klSupremumBound a₁ a₂ ≤ klSupremumBound b₁ b₂ :=
  ((strictMonoOn_klSupremumBound_left ha₂).monotoneOn ha₁ (ha₁.trans h₁) h₁).trans
    ((strictMonoOn_klSupremumBound_right (ha₁.trans h₁)).monotoneOn ha₂ (ha₂.trans h₂) h₂)

/-! ### 2. Closed-form Gaussian KL identities (Equation (1)) and parameter uniqueness -/

private lemma inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) (M : Matrix ι ι ℝ) :
    ⟪v, M.toEuclideanLin v⟫ = v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

private lemma inner_self_eq_dotProduct {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    ⟪v, v⟫ = v.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- **Equation (1) (`\label{eq_closedFormKLForGauss}`, `sections/intro.tex:13-18`)**:
closed-form Kullback–Leibler divergence between two nondegenerate multivariate Gaussians
$\mathcal{N}(\mu_1, \Sigma_1)$ and $\mathcal{N}(\mu_2, \Sigma_2)$ in the exact trace-log-determinant
form used throughout `arXiv:2602.02577v2`. -/
theorem toReal_klDiv_multivariateGaussian_eq_paperForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal =
      2⁻¹ * (-Real.log ((S₂⁻¹).det * S₁.det) + (S₂⁻¹ * S₁).trace - Fintype.card ι +
        (m₂.ofLp - m₁.ofLp) ⬝ᵥ (S₂⁻¹ *ᵥ (m₂.ofLp - m₁.ofLp))) := by
  rw [toReal_klDiv_multivariateGaussian m₁ m₂ hS₁ hS₂, inner_toEuclideanLin_eq_dotProduct]
  have hdet_inv : (S₂⁻¹).det = (S₂.det)⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hlog : -Real.log ((S₂⁻¹).det * S₁.det) = Real.log (S₂.det / S₁.det) := by
    rw [hdet_inv, Real.log_mul (inv_ne_zero hS₂.det_pos.ne') hS₁.det_pos.ne', Real.log_inv,
      Real.log_div hS₂.det_pos.ne' hS₁.det_pos.ne']
    ring
  change 2⁻¹ * (Real.log (S₂.det / S₁.det) - (Fintype.card ι : ℝ) + (S₂⁻¹ * S₁).trace +
      (m₂.ofLp - m₁.ofLp) ⬝ᵥ (S₂⁻¹ *ᵥ (m₂.ofLp - m₁.ofLp))) = _
  rw [← hlog]
  ring

/-- Forward standard-normal KL identity (`appendix/KLSupremumForNormal.tex:5-7`):
$$\mathrm{KL}(\mathcal{N}(\mu_1, \Sigma_1) \| \mathcal{N}(0, I))
  = \frac{1}{2}\bigl(-\log\det\Sigma_1 + \mathrm{Tr}(\Sigma_1) - n + \mu_1^\top \mu_1\bigr).$$ -/
theorem toReal_klDiv_multivariateGaussian_stdGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ : EuclideanSpace ℝ ι) {S₁ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) :
    (klDiv (multivariateGaussian m₁ S₁) (stdGaussian (EuclideanSpace ℝ ι))).toReal =
      2⁻¹ * (-Real.log S₁.det + S₁.trace - Fintype.card ι + m₁.ofLp ⬝ᵥ m₁.ofLp) := by
  rw [← multivariateGaussian_zero_one,
    toReal_klDiv_multivariateGaussian_eq_paperForm m₁ 0 hS₁ PosDef.one]
  simp [neg_dotProduct, dotProduct_neg]

/-- Reverse standard-normal KL identity (`appendix/KLSupremumForNormal.tex:15-21`):
$$\mathrm{KL}(\mathcal{N}(0, I) \| \mathcal{N}(\mu_2, \Sigma_2))
  = \frac{1}{2}\bigl(-\log\det(\Sigma_2^{-1}) + \mathrm{Tr}(\Sigma_2^{-1}) - n
    + \mu_2^\top \Sigma_2^{-1} \mu_2\bigr).$$ -/
theorem toReal_klDiv_stdGaussian_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₂ : EuclideanSpace ℝ ι) {S₂ : Matrix ι ι ℝ} (hS₂ : S₂.PosDef) :
    (klDiv (stdGaussian (EuclideanSpace ℝ ι)) (multivariateGaussian m₂ S₂)).toReal =
      2⁻¹ * (-Real.log (S₂⁻¹).det + (S₂⁻¹).trace - Fintype.card ι +
        m₂.ofLp ⬝ᵥ (S₂⁻¹ *ᵥ m₂.ofLp)) := by
  rw [← multivariateGaussian_zero_one,
    toReal_klDiv_multivariateGaussian_eq_paperForm 0 m₂ PosDef.one hS₂]
  simp

/-- Two positive-semidefinite multivariate Gaussian measures coincide if and only if both their
means and covariance matrices coincide (used in Remark IV.3, `sections/method.tex:169`). -/
theorem multivariateGaussian_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m₁ m₂ : EuclideanSpace ℝ ι} {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    multivariateGaussian m₁ S₁ = multivariateGaussian m₂ S₂ ↔ m₁ = m₂ ∧ S₁ = S₂ := by
  constructor
  · intro heq
    have hm : m₁ = m₂ := by
      rw [← integral_id_multivariateGaussian (μ := m₁) (S := S₁),
        ← integral_id_multivariateGaussian (μ := m₂) (S := S₂), heq]
    have hS : S₁ = S₂ := by
      rw [← covMatrix_multivariateGaussian m₁ hS₁, ← covMatrix_multivariateGaussian m₂ hS₂, heq]
    exact ⟨hm, hS⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- For nondegenerate multivariate Gaussian measures, `(klDiv N₁ N₂).toReal = 0` if and only if
their means and covariance matrices agree (Remark IV.3, `sections/method.tex:169`). -/
theorem toReal_klDiv_multivariateGaussian_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m₁ m₂ : EuclideanSpace ℝ ι} {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal = 0 ↔
      m₁ = m₂ ∧ S₁ = S₂ := by
  have hfin := klDiv_multivariateGaussian_ne_top (m₁ := m₁) (m₂ := m₂) hS₁ hS₂
  rw [ENNReal.toReal_eq_zero_iff, or_iff_left hfin, klDiv_eq_zero_iff,
    multivariateGaussian_eq_iff hS₁.posSemidef hS₂.posSemidef]

/-! ### 3. Subproblem decomposition and compatibility on $\Omega(\Delta_1, \Delta_2)$ -/

/-- **Steps 1–4 of Section IV.A (`sections/method.tex:43-98`,
`appendix/KLSupremumForNormal.tex:4-81`)**:
under $\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}(0, I)) = \Delta_1$ and
$\mathrm{KL}(\mathcal{N}(0, I) \| \mathcal{N}_2) = \Delta_2$, the auxiliary variables
$x_0 = -\log\det\Sigma_1 + \mathrm{Tr}(\Sigma_1) - n$ and
$y_0 = -\log\det(\Sigma_2^{-1}) + \mathrm{Tr}(\Sigma_2^{-1}) - n$ belong to
$\Omega(\Delta_1, \Delta_2)$, bound Problems $P_\mu$ and $P_\Sigma$ by $G(x_0, y_0; \Delta_1,
\Delta_2)$ and $F(x_0, y_0)$, and satisfy
$\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_2) \le H(x_0, y_0; \Delta_1, \Delta_2)$. -/
theorem exists_omegaDomain_coords_of_klDiv_stdGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m₁ m₂ : EuclideanSpace ℝ ι} {S₁ S₂ : Matrix ι ι ℝ} {Δ₁ Δ₂ : ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hKL₁ : (klDiv (multivariateGaussian m₁ S₁) (stdGaussian (EuclideanSpace ℝ ι))).toReal = Δ₁)
    (hKL₂ : (klDiv (stdGaussian (EuclideanSpace ℝ ι)) (multivariateGaussian m₂ S₂)).toReal = Δ₂) :
    let x₀ := -Real.log S₁.det + S₁.trace - Fintype.card ι
    let y₀ := -Real.log (S₂⁻¹).det + (S₂⁻¹).trace - Fintype.card ι
    (x₀, y₀) ∈ omegaDomain Δ₁ Δ₂ ∧
      m₁.ofLp ⬝ᵥ m₁.ofLp = 2 * Δ₁ - x₀ ∧
      m₂.ofLp ⬝ᵥ (S₂⁻¹ *ᵥ m₂.ofLp) = 2 * Δ₂ - y₀ ∧
      (m₂.ofLp - m₁.ofLp) ⬝ᵥ (S₂⁻¹ *ᵥ (m₂.ofLp - m₁.ofLp)) ≤ auxG x₀ y₀ Δ₁ Δ₂ ∧
      -Real.log ((S₂⁻¹).det * S₁.det) + (S₂⁻¹ * S₁).trace - Fintype.card ι ≤ auxF x₀ y₀ ∧
      (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal ≤
        auxH x₀ y₀ Δ₁ Δ₂ := by
  intro x₀ y₀
  have hx₀_nn : 0 ≤ x₀ := sub_nonneg.mpr (card_le_neg_log_det_add_trace hS₁)
  have hy₀_nn : 0 ≤ y₀ := sub_nonneg.mpr (card_le_neg_log_det_add_trace hS₂.inv)
  have hμ₁_nn : 0 ≤ m₁.ofLp ⬝ᵥ m₁.ofLp := by
    rw [← inner_self_eq_dotProduct]
    exact real_inner_self_nonneg
  have hμ₂_nn : 0 ≤ m₂.ofLp ⬝ᵥ (S₂⁻¹ *ᵥ m₂.ofLp) := by
    by_cases hzero : m₂.ofLp = 0
    · simp [hzero]
    · exact (hS₂.inv.dotProduct_mulVec_pos hzero).le
  have h1 := toReal_klDiv_multivariateGaussian_stdGaussian m₁ hS₁
  have h2 := toReal_klDiv_stdGaussian_multivariateGaussian m₂ hS₂
  have hμ₁_eq : m₁.ofLp ⬝ᵥ m₁.ofLp = 2 * Δ₁ - x₀ := by
    dsimp [x₀]
    linarith
  have hμ₂_eq : m₂.ofLp ⬝ᵥ (S₂⁻¹ *ᵥ m₂.ofLp) = 2 * Δ₂ - y₀ := by
    dsimp [y₀]
    linarith
  have hx₀_le : x₀ ≤ 2 * Δ₁ := by linarith
  have hy₀_le : y₀ ≤ 2 * Δ₂ := by linarith
  have hmem : (x₀, y₀) ∈ omegaDomain Δ₁ Δ₂ :=
    mem_omegaDomain_iff.mpr ⟨⟨hx₀_nn, hx₀_le⟩, ⟨hy₀_nn, hy₀_le⟩⟩
  have hS₁_tr : -Real.log S₁.det + S₁.trace = Fintype.card ι + x₀ := by dsimp [x₀]; ring
  have hS₂_tr : -Real.log (S₂⁻¹).det + (S₂⁻¹).trace = Fintype.card ι + y₀ := by dsimp [y₀]; ring
  have hG : (m₂.ofLp - m₁.ofLp) ⬝ᵥ (S₂⁻¹ *ᵥ (m₂.ofLp - m₁.ofLp)) ≤ auxG x₀ y₀ Δ₁ Δ₂ := by
    rw [auxG_def]
    exact quadForm_sub_le_of_trace_log_det hS₂.inv (by linarith) (by linarith) hy₀_nn
      hS₂_tr hμ₁_eq hμ₂_eq
  have hF : -Real.log ((S₂⁻¹).det * S₁.det) + (S₂⁻¹ * S₁).trace - Fintype.card ι ≤
      auxF x₀ y₀ :=
    neg_log_det_add_trace_mul_sub_le_auxF hS₁ hS₂ hx₀_nn hy₀_nn hS₁_tr hS₂_tr
  have hH : (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal ≤
      auxH x₀ y₀ Δ₁ Δ₂ := by
    rw [toReal_klDiv_multivariateGaussian_eq_paperForm m₁ m₂ hS₁ hS₂, auxH_def]
    linarith
  exact ⟨hmem, hμ₁_eq, hμ₂_eq, hG, hF, hH⟩

/-- **Step 5 compatibility (`sections/method.tex:100-102`,
`appendix/KLSupremumForNormal.tex:73-74`)**:
for every fixed $(x_0, y_0) \in \Omega(\Delta_1, \Delta_2)$, orthogonal matrix $Q \in O(n)$, and
index $i_0 \in \iota$, the coupled rank-one spike covariances and aligned eigenvector means
simultaneously satisfy the constraints of Problem $P'_{\mathcal{N}}$, attain $G(x_0, y_0; \Delta_1,
\Delta_2)$ in Problem $P_\mu$ and $F(x_0, y_0)$ in Problem $P_\Sigma$, and achieve
$\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_2) = H(x_0, y_0; \Delta_1, \Delta_2)$. -/
theorem exists_multivariateGaussian_eq_auxH {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (i₀ : ι)
    {x₀ y₀ Δ₁ Δ₂ : ℝ} (hxy : (x₀, y₀) ∈ omegaDomain Δ₁ Δ₂) :
    let e₁ : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun j ↦ Q j i₀)
    let m₁ : EuclideanSpace ℝ ι := √(2 * Δ₁ - x₀) • e₁
    let m₂ : EuclideanSpace ℝ ι := (-√((2 * Δ₂ - y₀) / w2 y₀)) • e₁
    let S₁ : Matrix ι ι ℝ := Q * spikeDiag i₀ (w2 x₀) * Qᵀ
    let S₂ : Matrix ι ι ℝ := Q * spikeDiag i₀ (w2 y₀)⁻¹ * Qᵀ
    S₁.PosDef ∧ S₂.PosDef ∧
      (klDiv (multivariateGaussian m₁ S₁) (stdGaussian (EuclideanSpace ℝ ι))).toReal = Δ₁ ∧
      (klDiv (stdGaussian (EuclideanSpace ℝ ι)) (multivariateGaussian m₂ S₂)).toReal = Δ₂ ∧
      (m₂.ofLp - m₁.ofLp) ⬝ᵥ (S₂⁻¹ *ᵥ (m₂.ofLp - m₁.ofLp)) = auxG x₀ y₀ Δ₁ Δ₂ ∧
      -Real.log ((S₂⁻¹).det * S₁.det) + (S₂⁻¹ * S₁).trace - Fintype.card ι = auxF x₀ y₀ ∧
      (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal =
        auxH x₀ y₀ Δ₁ Δ₂ := by
  intro e₁ m₁ m₂ S₁ S₂
  rcases mem_omegaDomain_iff.mp hxy with ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩
  have hε₁ : 0 ≤ 2 * Δ₁ - x₀ := sub_nonneg.mpr hx₁
  have hε₂ : 0 ≤ 2 * Δ₂ - y₀ := sub_nonneg.mpr hy₁
  have hw2y_pos : 0 < w2 y₀ := w2_pos hy₀
  have hS₁ : S₁.PosDef := posDef_mul_spikeDiag_mul_transpose hQ i₀ hx₀
  have hS₂ : S₂.PosDef :=
    posDef_orthogonal_conj hQ (posDef_spikeDiag i₀ (inv_pos.mpr hw2y_pos))
  have hS₂_inv : S₂⁻¹ = Q * spikeDiag i₀ (w2 y₀) * Qᵀ := by
    dsimp [S₂]
    rw [inv_mul_spikeDiag_mul_transpose hQ i₀ (inv_ne_zero hw2y_pos.ne'), inv_inv]
  have hS₁_tr : -Real.log S₁.det + S₁.trace = Fintype.card ι + x₀ :=
    neg_log_det_add_trace_mul_spikeDiag_mul_transpose hQ i₀ hx₀
  have hS₂_tr : -Real.log (S₂⁻¹).det + (S₂⁻¹).trace = Fintype.card ι + y₀ := by
    rw [hS₂_inv]
    exact neg_log_det_add_trace_mul_spikeDiag_mul_transpose hQ i₀ hy₀
  have hQtQ : Qᵀ * Q = 1 := hQ.1
  have hquad := quadForm_sub_eq_of_spikeDiag hQ i₀ (s := 1) (by norm_num) hε₁ hε₂ hy₀
  rcases hquad with ⟨_, _, hm₁_dot, hm₂_dot, hsub_dot⟩
  simp only [one_mul, neg_one_mul] at hm₁_dot hm₂_dot hsub_dot
  have hm₁_ofLp : m₁.ofLp = √(2 * Δ₁ - x₀) • (fun j ↦ Q j i₀) := rfl
  have hm₂_ofLp : m₂.ofLp = (-√((2 * Δ₂ - y₀) / w2 y₀)) • (fun j ↦ Q j i₀) := rfl
  have hKL₁ : (klDiv (multivariateGaussian m₁ S₁) (stdGaussian (EuclideanSpace ℝ ι))).toReal =
      Δ₁ := by
    rw [toReal_klDiv_multivariateGaussian_stdGaussian m₁ hS₁, hm₁_ofLp, hm₁_dot, hS₁_tr]
    ring
  have hKL₂ : (klDiv (stdGaussian (EuclideanSpace ℝ ι)) (multivariateGaussian m₂ S₂)).toReal =
      Δ₂ := by
    rw [toReal_klDiv_stdGaussian_multivariateGaussian m₂ hS₂, hm₂_ofLp, hS₂_inv, hm₂_dot,
      ← hS₂_inv, hS₂_tr]
    ring
  have hG_eq : (m₂.ofLp - m₁.ofLp) ⬝ᵥ (S₂⁻¹ *ᵥ (m₂.ofLp - m₁.ofLp)) = auxG x₀ y₀ Δ₁ Δ₂ := by
    rw [hm₁_ofLp, hm₂_ofLp, hS₂_inv, hsub_dot, auxG_def]
  have hF_eq : -Real.log ((S₂⁻¹).det * S₁.det) + (S₂⁻¹ * S₁).trace - Fintype.card ι =
      auxF x₀ y₀ := by
    have hmul : S₂⁻¹ * S₁ = Q * spikeDiag i₀ (w2 y₀ * w2 x₀) * Qᵀ := by
      rw [hS₂_inv]
      dsimp [S₁]
      calc (Q * spikeDiag i₀ (w2 y₀) * Qᵀ) * (Q * spikeDiag i₀ (w2 x₀) * Qᵀ)
          = Q * spikeDiag i₀ (w2 y₀) * (Qᵀ * Q) * spikeDiag i₀ (w2 x₀) * Qᵀ := by
            simp only [mul_assoc]
        _ = Q * (spikeDiag i₀ (w2 y₀) * spikeDiag i₀ (w2 x₀)) * Qᵀ := by
            simp only [hQtQ, mul_one, mul_assoc]
        _ = Q * spikeDiag i₀ (w2 y₀ * w2 x₀) * Qᵀ := by
            rw [spikeDiag_mul_spikeDiag]
    have htr : (S₂⁻¹ * S₁).trace = (Fintype.card ι : ℝ) - 1 + w2 y₀ * w2 x₀ := by
      rw [hmul, trace_mul_cycle, hQtQ, one_mul, spikeDiag_trace]
    have hdet : (S₂⁻¹).det * S₁.det = w2 y₀ * w2 x₀ := by
      rw [hS₂_inv]
      dsimp [S₁]
      rw [det_orthogonal_conj hQ, det_orthogonal_conj hQ, spikeDiag_det, spikeDiag_det]
    have hkl_prod := klAuxFun_w2_mul_w2 hy₀ hx₀
    rw [klAuxFun_def] at hkl_prod
    rw [hdet, htr, auxF_comm x₀ y₀]
    linarith
  have hH_eq : (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal =
      auxH x₀ y₀ Δ₁ Δ₂ := by
    rw [toReal_klDiv_multivariateGaussian_eq_paperForm m₁ m₂ hS₁ hS₂, hF_eq, hG_eq, auxH_def]
  exact ⟨hS₁, hS₂, hKL₁, hKL₂, hG_eq, hF_eq, hH_eq⟩

/-! ### 4. Core Lemma IV.1 -/

/-- **Core Lemma IV.1 inequality (`\label{lem_KLSupremumForNormal}`, `sections/method.tex:9-22`)**:
for any two $n$-dimensional Gaussian distributions $\mathcal{N}_1 = \mathcal{N}(\mu_1, \Sigma_1)$
and $\mathcal{N}_2 = \mathcal{N}(\mu_2, \Sigma_2)$ satisfying
$\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}(0, I)) = \Delta_1$ and
$\mathrm{KL}(\mathcal{N}(0, I) \| \mathcal{N}_2) = \Delta_2$ with $\Delta_1, \Delta_2 > 0$,
$$\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_2) \le
  \frac{1}{2}[w_2(2\Delta_1) - 1][w_2(2\Delta_2) - 1] + \Delta_1 + \Delta_2.$$ -/
theorem toReal_klDiv_le_klSupremumBound_stdGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m₁ m₂ : EuclideanSpace ℝ ι} {S₁ S₂ : Matrix ι ι ℝ} {Δ₁ Δ₂ : ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (hKL₁ : (klDiv (multivariateGaussian m₁ S₁) (stdGaussian (EuclideanSpace ℝ ι))).toReal = Δ₁)
    (hKL₂ : (klDiv (stdGaussian (EuclideanSpace ℝ ι)) (multivariateGaussian m₂ S₂)).toReal = Δ₂) :
    (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal ≤
      klSupremumBound Δ₁ Δ₂ := by
  obtain ⟨hmem, _, _, _, _, hH⟩ :=
    exists_omegaDomain_coords_of_klDiv_stdGaussian hS₁ hS₂ hKL₁ hKL₂
  rw [klSupremumBound_eq_half_auxF]
  exact hH.trans (auxH_le_half_auxF hΔ₁ hΔ₂ hmem)

/-- Extended-nonnegative (`ℝ≥0∞`) version of Core Lemma IV.1. -/
theorem klDiv_le_ofReal_klSupremumBound_stdGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m₁ m₂ : EuclideanSpace ℝ ι} {S₁ S₂ : Matrix ι ι ℝ} {Δ₁ Δ₂ : ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (hKL₁ : klDiv (multivariateGaussian m₁ S₁) (stdGaussian (EuclideanSpace ℝ ι)) =
      ENNReal.ofReal Δ₁)
    (hKL₂ : klDiv (stdGaussian (EuclideanSpace ℝ ι)) (multivariateGaussian m₂ S₂) =
      ENNReal.ofReal Δ₂) :
    klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) ≤
      ENNReal.ofReal (klSupremumBound Δ₁ Δ₂) := by
  have hKL₁_real :
      (klDiv (multivariateGaussian m₁ S₁) (stdGaussian (EuclideanSpace ℝ ι))).toReal = Δ₁ := by
    rw [hKL₁, ENNReal.toReal_ofReal hΔ₁.le]
  have hKL₂_real :
      (klDiv (stdGaussian (EuclideanSpace ℝ ι)) (multivariateGaussian m₂ S₂)).toReal = Δ₂ := by
    rw [hKL₂, ENNReal.toReal_ofReal hΔ₂.le]
  rw [← ENNReal.ofReal_toReal (klDiv_multivariateGaussian_ne_top hS₁ hS₂)]
  exact ENNReal.ofReal_le_ofReal
    (toReal_klDiv_le_klSupremumBound_stdGaussian hS₁ hS₂ hΔ₁ hΔ₂ hKL₁_real hKL₂_real)

/-- **Attainment of Core Lemma IV.1 (`\label{lem_KLSupremumForNormal}`,
`sections/method.tex:23-33`)**:
for any orthogonal matrix $Q \in O(n)$, index $i_0 \in \iota$, and $\Delta_1, \Delta_2 \ge 0$,
the centered rank-one spike Gaussians $\mathcal{N}(0, Q \mathrm{spikeDiag}(i_0, w_2(2\Delta_1))
Q^\top)$ and $\mathcal{N}(0, Q \mathrm{spikeDiag}(i_0, w_2(2\Delta_2)^{-1}) Q^\top)$ are
nondegenerate, satisfy the standard-normal KL constraints, and attain `klSupremumBound Δ₁ Δ₂`. -/
theorem klDiv_spikeDiag_stdGaussian_attainment {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (i₀ : ι)
    {Δ₁ Δ₂ : ℝ} (hΔ₁ : 0 ≤ Δ₁) (hΔ₂ : 0 ≤ Δ₂) :
    let S₁ : Matrix ι ι ℝ := Q * spikeDiag i₀ (w2 (2 * Δ₁)) * Qᵀ
    let S₂ : Matrix ι ι ℝ := Q * spikeDiag i₀ (w2 (2 * Δ₂))⁻¹ * Qᵀ
    S₁.PosDef ∧ S₂.PosDef ∧
      (klDiv (multivariateGaussian 0 S₁) (stdGaussian (EuclideanSpace ℝ ι))).toReal = Δ₁ ∧
      (klDiv (stdGaussian (EuclideanSpace ℝ ι)) (multivariateGaussian 0 S₂)).toReal = Δ₂ ∧
      (klDiv (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₂)).toReal =
        klSupremumBound Δ₁ Δ₂ := by
  intro S₁ S₂
  have hcompat := exists_multivariateGaussian_eq_auxH hQ i₀ (corner_mem_omegaDomain hΔ₁ hΔ₂)
  dsimp only at hcompat
  simp only [sub_self, Real.sqrt_zero, zero_smul, zero_div, neg_zero, auxH_corner] at hcompat
  rcases hcompat with ⟨hS₁, hS₂, hKL₁, hKL₂, _, _, hH⟩
  rw [← klSupremumBound_eq_half_auxF] at hH
  exact ⟨hS₁, hS₂, hKL₁, hKL₂, hH⟩

/-- **Core Lemma IV.1 necessary and sufficient equality condition
(`\label{lem_KLSupremumForNormal}`, `sections/method.tex:23-33`,
`appendix/KLSupremumForNormal.tex:85-122`)**:
under $\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}(0, I)) = \Delta_1$ and
$\mathrm{KL}(\mathcal{N}(0, I) \| \mathcal{N}_2) = \Delta_2$ with $\Delta_1, \Delta_2 > 0$,
equality $\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_2) = H^*(\Delta_1, \Delta_2)$ holds if and only
if $\mu_1 = 0$, $\mu_2 = 0$, and there exist $Q \in O(n)$ and $i_0 \in \iota$ such that
$\Sigma_1 = Q \mathrm{spikeDiag}(i_0, w_2(2\Delta_1)) Q^\top$ and
$\Sigma_2 = Q \mathrm{spikeDiag}(i_0, w_2(2\Delta_2)^{-1}) Q^\top$. -/
theorem toReal_klDiv_eq_klSupremumBound_stdGaussian_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m₁ m₂ : EuclideanSpace ℝ ι} {S₁ S₂ : Matrix ι ι ℝ} {Δ₁ Δ₂ : ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (hKL₁ : (klDiv (multivariateGaussian m₁ S₁) (stdGaussian (EuclideanSpace ℝ ι))).toReal = Δ₁)
    (hKL₂ : (klDiv (stdGaussian (EuclideanSpace ℝ ι)) (multivariateGaussian m₂ S₂)).toReal = Δ₂) :
    (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal =
      klSupremumBound Δ₁ Δ₂ ↔
        m₁ = 0 ∧ m₂ = 0 ∧
        ∃ Q ∈ Matrix.orthogonalGroup ι ℝ, ∃ i₀ : ι,
          S₁ = Q * spikeDiag i₀ (w2 (2 * Δ₁)) * Qᵀ ∧
          S₂ = Q * spikeDiag i₀ (w2 (2 * Δ₂))⁻¹ * Qᵀ := by
  constructor
  · intro heq
    set x₀ := -Real.log S₁.det + S₁.trace - Fintype.card ι
    set y₀ := -Real.log (S₂⁻¹).det + (S₂⁻¹).trace - Fintype.card ι
    obtain ⟨hmem, hm₁_dot, hm₂_dot, hG_le, hF_le, hH_le⟩ :=
      exists_omegaDomain_coords_of_klDiv_stdGaussian hS₁ hS₂ hKL₁ hKL₂
    change (x₀, y₀) ∈ omegaDomain Δ₁ Δ₂ at hmem
    change m₁.ofLp ⬝ᵥ m₁.ofLp = 2 * Δ₁ - x₀ at hm₁_dot
    change m₂.ofLp ⬝ᵥ (S₂⁻¹ *ᵥ m₂.ofLp) = 2 * Δ₂ - y₀ at hm₂_dot
    change (m₂.ofLp - m₁.ofLp) ⬝ᵥ (S₂⁻¹ *ᵥ (m₂.ofLp - m₁.ofLp)) ≤ auxG x₀ y₀ Δ₁ Δ₂ at hG_le
    change -Real.log ((S₂⁻¹).det * S₁.det) + (S₂⁻¹ * S₁).trace - Fintype.card ι ≤
      auxF x₀ y₀ at hF_le
    change (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal ≤
      auxH x₀ y₀ Δ₁ Δ₂ at hH_le
    have hH_ub := auxH_le_half_auxF hΔ₁ hΔ₂ hmem
    rw [klSupremumBound_eq_half_auxF] at heq
    have hH_eq : auxH x₀ y₀ Δ₁ Δ₂ = 2⁻¹ * auxF (2 * Δ₁) (2 * Δ₂) := by linarith
    obtain ⟨hx₀_eq, hy₀_eq⟩ := (auxH_eq_half_auxF_iff hΔ₁ hΔ₂ hmem).mp hH_eq
    have hm₁_zero : m₁ = 0 := by
      have hnorm0 : ⟪m₁, m₁⟫ = 0 := by
        rw [inner_self_eq_dotProduct, hm₁_dot, hx₀_eq, sub_self]
      exact inner_self_eq_zero.mp hnorm0
    have hm₂_zero : m₂ = 0 := by
      have hdot0 : m₂.ofLp ⬝ᵥ (S₂⁻¹ *ᵥ m₂.ofLp) = 0 := by
        rw [hm₂_dot, hy₀_eq, sub_self]
      have hofLp0 : m₂.ofLp = 0 := by
        by_contra hne
        exact (hS₂.inv.dotProduct_mulVec_pos hne).ne' hdot0
      exact WithLp.ofLp_injective 2 hofLp0
    have hS₁_tr : -Real.log S₁.det + S₁.trace = Fintype.card ι + 2 * Δ₁ := by
      dsimp [x₀] at hx₀_eq
      linarith
    have hS₂_tr : -Real.log (S₂⁻¹).det + (S₂⁻¹).trace = Fintype.card ι + 2 * Δ₂ := by
      dsimp [y₀] at hy₀_eq
      linarith
    have hcov_eq : -Real.log ((S₂⁻¹).det * S₁.det) + (S₂⁻¹ * S₁).trace - Fintype.card ι =
        auxF (2 * Δ₁) (2 * Δ₂) := by
      have hkl_form := toReal_klDiv_multivariateGaussian_eq_paperForm m₁ m₂ hS₁ hS₂
      rw [hm₁_zero, hm₂_zero] at hkl_form heq
      simp only [WithLp.ofLp_zero, sub_self, zero_dotProduct, add_zero] at hkl_form
      linarith
    obtain ⟨Q, hQ, i₀, hS₁_eq, hS₂_eq⟩ :=
      (neg_log_det_add_trace_mul_sub_eq_auxF_iff_of_pos hS₁ hS₂
        (by positivity : 0 < 2 * Δ₁) (by positivity : 0 < 2 * Δ₂) hS₁_tr hS₂_tr).mp hcov_eq
    exact ⟨hm₁_zero, hm₂_zero, Q, hQ, i₀, hS₁_eq, hS₂_eq⟩
  · rintro ⟨rfl, rfl, Q, hQ, i₀, rfl, rfl⟩
    exact (klDiv_spikeDiag_stdGaussian_attainment hQ i₀ hΔ₁.le hΔ₂.le).2.2.2.2

/-- Fixed-first-index form of Core Lemma IV.1 (`\label{lem_KLSupremumForNormal}`,
`sections/method.tex:28-33`): for any distinguished coordinate `i₀ : ι` (such as `0 : Fin n`),
equality holds if and only if $\mu_1 = \mu_2 = 0$ and there exists $Q \in O(n)$ conjugating
$\mathrm{spikeDiag}(i_0, w_2(2\Delta_1))$ and $\mathrm{spikeDiag}(i_0, w_2(2\Delta_2)^{-1})$ to
$\Sigma_1$ and $\Sigma_2$. -/
theorem toReal_klDiv_eq_klSupremumBound_stdGaussian_iff_at {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) {m₁ m₂ : EuclideanSpace ℝ ι} {S₁ S₂ : Matrix ι ι ℝ} {Δ₁ Δ₂ : ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (hKL₁ : (klDiv (multivariateGaussian m₁ S₁) (stdGaussian (EuclideanSpace ℝ ι))).toReal = Δ₁)
    (hKL₂ : (klDiv (stdGaussian (EuclideanSpace ℝ ι)) (multivariateGaussian m₂ S₂)).toReal = Δ₂) :
    (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal =
      klSupremumBound Δ₁ Δ₂ ↔
        m₁ = 0 ∧ m₂ = 0 ∧
        ∃ Q ∈ Matrix.orthogonalGroup ι ℝ,
          S₁ = Q * spikeDiag i₀ (w2 (2 * Δ₁)) * Qᵀ ∧
          S₂ = Q * spikeDiag i₀ (w2 (2 * Δ₂))⁻¹ * Qᵀ := by
  rw [toReal_klDiv_eq_klSupremumBound_stdGaussian_iff hS₁ hS₂ hΔ₁ hΔ₂ hKL₁ hKL₂]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨Q, hQ, i₁, h1, h2⟩
    obtain ⟨Q', hQ', hswap⟩ := exists_orthogonal_spikeDiag_at hQ i₀ i₁
    exact ⟨Q', hQ', h1.trans (hswap (w2 (2 * Δ₁))), h2.trans (hswap (w2 (2 * Δ₂))⁻¹)⟩
  · rintro ⟨Q, hQ, h1, h2⟩
    exact ⟨Q, hQ, i₀, h1, h2⟩

/-- **Exact dimension-free supremum for Problem $P_{\mathcal{N}}$
(`sections/method.tex:45-51`, Lemma IV.1)**:
for every nonempty finite index type `ι` (`n ≥ 1`) and $\Delta_1, \Delta_2 > 0$, the supremum of
$\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_2)$ over all nondegenerate Gaussian pairs satisfying
$\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}(0, I)) = \Delta_1$ and
$\mathrm{KL}(\mathcal{N}(0, I) \| \mathcal{N}_2) = \Delta_2$ equals `klSupremumBound Δ₁ Δ₂`. -/
theorem sSup_klDiv_stdGaussian_eq_klSupremumBound (ι : Type*) [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {Δ₁ Δ₂ : ℝ} (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) :
    sSup {v : ℝ | ∃ (m₁ m₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ),
      S₁.PosDef ∧ S₂.PosDef ∧
      (klDiv (multivariateGaussian m₁ S₁) (stdGaussian (EuclideanSpace ℝ ι))).toReal = Δ₁ ∧
      (klDiv (stdGaussian (EuclideanSpace ℝ ι)) (multivariateGaussian m₂ S₂)).toReal = Δ₂ ∧
      v = (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal} =
      klSupremumBound Δ₁ Δ₂ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hQ₁ : (1 : Matrix ι ι ℝ) ∈ Matrix.orthogonalGroup ι ℝ := one_mem (Matrix.orthogonalGroup ι ℝ)
  obtain ⟨hS₁, hS₂, hKL₁, hKL₂, hEq⟩ :=
    klDiv_spikeDiag_stdGaussian_attainment hQ₁ i₀ hΔ₁.le hΔ₂.le
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨klSupremumBound Δ₁ Δ₂, 0, 0, _, _, hS₁, hS₂, hKL₁, hKL₂, hEq.symm⟩ ?_ ?_
  · rintro v ⟨m₁, m₂, T₁, T₂, hT₁, hT₂, h₁, h₂, rfl⟩
    exact toReal_klDiv_le_klSupremumBound_stdGaussian hT₁ hT₂ hΔ₁ hΔ₂ h₁ h₂
  · intro w hw
    exact ⟨klSupremumBound Δ₁ Δ₂, ⟨0, 0, _, _, hS₁, hS₂, hKL₁, hKL₂, hEq.symm⟩, hw⟩

end Papers.arxiv_2602_02577

end
