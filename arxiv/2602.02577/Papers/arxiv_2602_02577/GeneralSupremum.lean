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

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2602_02577.GaussianCore
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Dimension-Free KL Supremum for General Multivariate Gaussian Triples

This module formalizes Appendix E (`appendix/KLSupremumForGeneral.tex`, Proposition E.1,
Lemma E.2, and the whitening proof of Theorem IV.2), Section IV.B (`sections/method.tex:135-208`,
Theorem IV.2 and Remark IV.3), and the inequality-constrained extension from Section V.A
(`sections/discusion_and_applications.tex:4-6`) of `arXiv:2602.02577v2`:

1. **Diffeomorphism invariance of Kullback–Leibler divergence** (Proposition E.1,
`appendix/KLSupremumForGeneral.tex:5-7`):
   `klDiv` invariance under measurable equivalences (`klDiv_map_measurableEquiv`), smooth/manifold
   diffeomorphisms (`klDiv_map_diffeomorph`), and random-variable pushforwards via `HasLaw`
   (`klDiv_eq_of_hasLaw_diffeomorph`).
2. **Invertible affine transformations of multivariate Gaussian laws** (Lemma E.2,
`appendix/KLSupremumForGeneral.tex:9-26`):
   positive definiteness of $A \Sigma A^\top$, smooth diffeomorphism structure of
   $x \mapsto A x + b$ on `EuclideanSpace ℝ ι`, pushforward law
   $A X + b \sim \mathcal{N}(A \mu + b, A \Sigma A^\top)$, whitening reduction mapping
   $\mathcal{N}(\mu_2, \Sigma_2)$ to $\mathcal{N}(0, I)$, and a compiling counterexample for the
   intermediate covariance typo $B_2^{-1} \Sigma_i B_2^\top$ vs.\
   $B_2^{-1} \Sigma_i (B_2^{-1})^\top$.
3. **Core dimension-free supremum for three Gaussians** (Theorem IV.2,
`sections/method.tex:138-164`):
   upper bound $\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_3) \le H^*(\Delta_1, \Delta_2)$,
   necessary and sufficient equality characterization
   ($\mu_1 = \mu_2 = \mu_3$,
   $\Sigma_1 = B_2 Q \mathrm{diag}(w_2(2\Delta_1), 1, \dots, 1) Q^\top B_2^\top$,
   $\Sigma_3 = B_2 Q \mathrm{diag}(w_2(2\Delta_2)^{-1}, 1, \dots, 1) Q^\top B_2^\top$),
   and exact dimension-free `sSup` evaluation.
4. **Boundary extension $\Delta_1 \Delta_2 = 0$ and inequality constraints**
   (Remark IV.3, `sections/method.tex:168-174`; Section V.A):
   exact identity $\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_3) = \Delta_1 + \Delta_2$ when
   $\Delta_1 \Delta_2 = 0$, unified bound for all $\Delta_1, \Delta_2 \ge 0$, and monotonicity
   under $\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_2) \le \varepsilon_1$,
   $\mathrm{KL}(\mathcal{N}_2 \| \mathcal{N}_3) \le \varepsilon_2$.

## Main declarations

* `Papers.arxiv_2602_02577.klDiv_map_measurableEquiv`,
  `Papers.arxiv_2602_02577.klDiv_map_diffeomorph`,
  `Papers.arxiv_2602_02577.klDiv_eq_of_hasLaw_diffeomorph`.
* `Papers.arxiv_2602_02577.posDef_mul_transpose_of_isUnit`,
  `Papers.arxiv_2602_02577.affineDiffeomorph`,
  `Papers.arxiv_2602_02577.map_invertible_affine_multivariateGaussian`,
  `Papers.arxiv_2602_02577.hasLaw_invertible_affine_multivariateGaussian`,
  `Papers.arxiv_2602_02577.whitening_multivariateGaussian`,
  `Papers.arxiv_2602_02577.counterexample_whitening_cov_typo`.
* `Papers.arxiv_2602_02577.toReal_klDiv_le_klSupremumBound`,
  `Papers.arxiv_2602_02577.klDiv_le_ofReal_klSupremumBound`,
  `Papers.arxiv_2602_02577.klDiv_general_attainment`,
  `Papers.arxiv_2602_02577.toReal_klDiv_eq_klSupremumBound_iff`,
  `Papers.arxiv_2602_02577.toReal_klDiv_eq_klSupremumBound_iff_at`,
  `Papers.arxiv_2602_02577.sSup_klDiv_general_eq_klSupremumBound`.
* `Papers.arxiv_2602_02577.toReal_klDiv_eq_add_of_mul_eq_zero`,
  `Papers.arxiv_2602_02577.toReal_klDiv_le_klSupremumBound_of_nonneg`,
  `Papers.arxiv_2602_02577.toReal_klDiv_le_klSupremumBound_of_le`.

## Source correspondence

* `appendix/KLSupremumForGeneral.tex`:
  - Proposition E.1 (`\label{proposition_DiffPreservesKLDivergence}`, lines 5–7):
    `klDiv_map_measurableEquiv`, `klDiv_map_diffeomorph`, `klDiv_eq_of_hasLaw_diffeomorph`.
  - Lemma E.2 (`\label{lem_MultivariateNormalDistribution}`, lines 9–26):
    `posDef_mul_transpose_of_isUnit`, `affineDiffeomorph`,
    `map_invertible_affine_multivariateGaussian`,
    `hasLaw_invertible_affine_multivariateGaussian`.
  - Proof of Theorem IV.2 (`\label{eq_mu'sigma'B}`, lines 28–103):
    `whitening_multivariateGaussian`, `counterexample_whitening_cov_typo`,
    `toReal_klDiv_le_klSupremumBound`, `toReal_klDiv_eq_klSupremumBound_iff`.
* `sections/method.tex`:
  - Theorem IV.2 (`\label{theorem_KLSupremumForGeneral}`, lines 138–164):
    `toReal_klDiv_le_klSupremumBound`, `klDiv_le_ofReal_klSupremumBound`,
    `klDiv_general_attainment`, `toReal_klDiv_eq_klSupremumBound_iff`,
    `toReal_klDiv_eq_klSupremumBound_iff_at`, `sSup_klDiv_general_eq_klSupremumBound`.
  - Remark IV.3 (lines 168–174):
    `toReal_klDiv_eq_add_of_mul_eq_zero`, `toReal_klDiv_le_klSupremumBound_of_nonneg`.
* `sections/discusion_and_applications.tex`:
  - Section V.A inequality-constrained formulation (lines 4–6):
    `toReal_klDiv_le_klSupremumBound_of_le`.

## Formalization Notes

* In the intermediate whitening formulas of `sections/method.tex:196,198` and
  `appendix/KLSupremumForGeneral.tex:44,45,52,54`, the pushforward covariance of
  $X_i' = B_2^{-1}(X_i - \mu_2)$ is written $B_2^{-1} \Sigma_i B_2^\top$ rather than
  $B_2^{-1} \Sigma_i (B_2^{-1})^\top$ (as required by Lemma E.2 with $A = B_2^{-1}$); the theorem
  statement in Theorem IV.2 and its inverted conclusion `appendix/KLSupremumForGeneral.tex:96-97`
  use the correct inverse relation $\Sigma_i = B_2 \Sigma_i' B_2^\top$. See
  `counterexample_whitening_cov_typo` and `README.md#formalization-notes`.
-/

public section

noncomputable section

open InformationTheory Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Manifold ContDiff

namespace Papers.arxiv_2602_02577

/-! ### 1. Diffeomorphism invariance of KL divergence (Proposition E.1) -/

/-- Any measurable equivalence preserves Kullback–Leibler divergence between finite measures. -/
theorem klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  have h1 : klDiv (μ.map e) (ν.map e) ≤ klDiv μ ν := klDiv_map_le μ ν e.measurable
  have hμ_inv : (μ.map e).map e.symm = μ := by
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  have hν_inv : (ν.map e).map e.symm = ν := by
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  have h2 : klDiv μ ν ≤ klDiv (μ.map e) (ν.map e) := by
    calc klDiv μ ν = klDiv ((μ.map e).map e.symm) ((ν.map e).map e.symm) := by
          rw [hμ_inv, hν_inv]
      _ ≤ klDiv (μ.map e) (ν.map e) := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  exact le_antisymm h1 h2

/-- **Proposition E.1 (`\label{proposition_DiffPreservesKLDivergence}`,
`appendix/KLSupremumForGeneral.tex:5-7`, measure form)**:
every diffeomorphism `f : Diffeomorph I J M N k` between Borel manifolds preserves
Kullback–Leibler divergence between finite measures. -/
theorem klDiv_map_diffeomorph
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [MeasurableSpace N] [BorelSpace N]
    {k : WithTop ℕ∞} (f : Diffeomorph I J M N k)
    (μ ν : Measure M) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map f) (ν.map f) = klDiv μ ν := by
  have hcoe : (f.toHomeomorph.toMeasurableEquiv : M → N) = f := by
    rw [Homeomorph.toMeasurableEquiv_coe, Diffeomorph.coe_toHomeomorph]
  rw [← hcoe]
  exact klDiv_map_measurableEquiv f.toHomeomorph.toMeasurableEquiv μ ν

/-- **Proposition E.1 (`\label{proposition_DiffPreservesKLDivergence}`,
`appendix/KLSupremumForGeneral.tex:5-7`, random-variable `HasLaw` form)**:
if $f$ is a diffeomorphism, $X_1 \sim p_X$, $X_2 \sim q_X$, $Z_1 = f(X_1) \sim p_Z$, and
$Z_2 = f(X_2) \sim q_Z$, then $\mathrm{KL}(p_X \| q_X) = \mathrm{KL}(p_Z \| q_Z)$. -/
theorem klDiv_eq_of_hasLaw_diffeomorph
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [MeasurableSpace N] [BorelSpace N]
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ : Ω₁ → M} {X₂ : Ω₂ → M}
    {pX qX : Measure M} [IsFiniteMeasure pX] [IsFiniteMeasure qX]
    {pZ qZ : Measure N} {k : WithTop ℕ∞} (f : Diffeomorph I J M N k)
    (hX₁ : HasLaw X₁ pX P₁) (hX₂ : HasLaw X₂ qX P₂)
    (hZ₁ : HasLaw (fun s ↦ f (X₁ s)) pZ P₁) (hZ₂ : HasLaw (fun s ↦ f (X₂ s)) qZ P₂) :
    klDiv pX qX = klDiv pZ qZ := by
  have hf_meas : Measurable (f : M → N) := f.continuous.measurable
  have hpZ : pZ = pX.map f := by
    rw [← hZ₁.map_eq, ← hX₁.map_eq,
      AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hX₁.aemeasurable]
    rfl
  have hqZ : qZ = qX.map f := by
    rw [← hZ₂.map_eq, ← hX₂.map_eq,
      AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hX₂.aemeasurable]
    rfl
  rw [hpZ, hqZ, klDiv_map_diffeomorph f pX qX]

/-! ### 2. Invertible affine transformations of multivariate Gaussians (Lemma E.2) -/

/-- For a positive-definite real matrix $\Sigma \in \mathbb{S}^n_{++}$ and an invertible matrix
$A$, the congruent matrix $A \Sigma A^\top$ is positive definite
(`appendix/KLSupremumForGeneral.tex:25`). -/
theorem posDef_mul_transpose_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S A : Matrix ι ι ℝ} (hS : S.PosDef) (hA : IsUnit A) :
    (A * S * Aᵀ).PosDef := by
  have hdet : IsUnit Aᵀ.det := by
    rw [det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det A).mp hA
  have huT : IsUnit Aᵀ := (Matrix.isUnit_iff_isUnit_det Aᵀ).mpr hdet
  have hAt_star : star Aᵀ = A := by
    ext i j
    simp [Matrix.star_apply]
  have hconj : (star Aᵀ * S * Aᵀ).PosDef := (huT.posDef_star_left_conjugate_iff).mpr hS
  rwa [hAt_star] at hconj

private def translationDiffeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : E) : E ≃ₘ[ℝ] E where
  toFun x := x + b
  invFun y := y - b
  left_inv x := add_sub_cancel_right x b
  right_inv y := sub_add_cancel y b
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

/-- The invertible affine transformation $T(x) = A x + b$ on `EuclideanSpace ℝ ι` packaged as a
smooth diffeomorphism (`appendix/KLSupremumForGeneral.tex:16-20`). -/
def affineDiffeomorph {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) (b : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι ≃ₘ[ℝ] EuclideanSpace ℝ ι :=
  ((A.toEuclideanCLE hA).toDiffeomorph).trans (translationDiffeomorph b)

@[simp, grind =]
theorem affineDiffeomorph_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) (b x : EuclideanSpace ℝ ι) :
    affineDiffeomorph hA b x = A.toEuclideanLin x + b := by
  change translationDiffeomorph b ((A.toEuclideanCLE hA).toDiffeomorph x) = A.toEuclideanLin x + b
  rw [ContinuousLinearEquiv.coe_toDiffeomorph, toEuclideanCLE_apply]
  rfl

/-- **Lemma E.2 (`\label{lem_MultivariateNormalDistribution}`,
`appendix/KLSupremumForGeneral.tex:9-26`, measure form)**:
for $m \in \mathbb{R}^n$, positive-definite $\Sigma$, invertible $A$, and $b \in \mathbb{R}^n$,
the affine map $x \mapsto A x + b$ pushes $\mathcal{N}(m, \Sigma)$ forward to
$\mathcal{N}(A m + b, A \Sigma A^\top)$ with $A \Sigma A^\top$ positive definite. -/
theorem map_invertible_affine_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S A : Matrix ι ι ℝ} (hS : S.PosDef) (hA : IsUnit A)
    (b : EuclideanSpace ℝ ι) :
    (multivariateGaussian m S).map (fun x ↦ A.toEuclideanLin x + b) =
      multivariateGaussian (A.toEuclideanLin m + b) (A * S * Aᵀ) ∧
      (A * S * Aᵀ).PosDef :=
  ⟨map_affine_multivariateGaussian m hS.posSemidef A b, posDef_mul_transpose_of_isUnit hS hA⟩

/-- **Lemma E.2 (`\label{lem_MultivariateNormalDistribution}`,
`appendix/KLSupremumForGeneral.tex:9-26`, random-vector `HasLaw` form)**:
if $X \sim \mathcal{N}(m, \Sigma)$ with $\Sigma \succ 0$ and $A$ is invertible, then
$X' = A X + b \sim \mathcal{N}(A m + b, A \Sigma A^\top)$ and $A \Sigma A^\top \succ 0$. -/
theorem hasLaw_invertible_affine_multivariateGaussian
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι} {S A : Matrix ι ι ℝ}
    (hS : S.PosDef) (hA : IsUnit A) (b : EuclideanSpace ℝ ι)
    (hX : HasLaw X (multivariateGaussian m S) P) :
    HasLaw (fun s ↦ A.toEuclideanLin (X s) + b)
      (multivariateGaussian (A.toEuclideanLin m + b) (A * S * Aᵀ)) P ∧
      (A * S * Aᵀ).PosDef := by
  have hdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
  have hfun_eq : (fun x : EuclideanSpace ℝ ι ↦ A.toEuclideanLin x + b) =
      (affineDiffeomorph hdet b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :=
    funext fun x ↦ (affineDiffeomorph_apply hdet b x).symm
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦ A.toEuclideanLin x + b) := by
    rw [hfun_eq]
    exact (affineDiffeomorph hdet b).continuous.measurable
  have hmap : HasLaw (fun x : EuclideanSpace ℝ ι ↦ A.toEuclideanLin x + b)
      (multivariateGaussian (A.toEuclideanLin m + b) (A * S * Aᵀ))
      (multivariateGaussian m S) :=
    ⟨hmeas.aemeasurable, map_affine_multivariateGaussian m hS.posSemidef A b⟩
  exact ⟨hmap.fun_comp hX, posDef_mul_transpose_of_isUnit hS hA⟩

/-- **Whitening reduction for Theorem IV.2 (`appendix/KLSupremumForGeneral.tex:29-74`)**:
given $\Sigma_2 = B_2 B_2^\top$ with $B_2$ invertible, the smooth diffeomorphism
$T(x) = B_2^{-1}(x - \mu_2)$ maps $\mathcal{N}(\mu_2, \Sigma_2)$ to $\mathcal{N}(0, I)$, maps any
$\mathcal{N}(\mu, \Sigma)$ ($\Sigma \succ 0$) to
$\mathcal{N}(B_2^{-1}(\mu - \mu_2), B_2^{-1} \Sigma (B_2^{-1})^\top)$, and preserves `klDiv`
between any two nondegenerate Gaussians. -/
theorem whitening_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m₂ : EuclideanSpace ℝ ι} {S₂ B₂ : Matrix ι ι ℝ}
    (hB₂ : IsUnit B₂) (hB₂_eq : S₂ = B₂ * B₂ᵀ) :
    let hdet_inv : (B₂⁻¹).det ≠ 0 := by
      have hB₂_det : IsUnit B₂.det := (Matrix.isUnit_iff_isUnit_det B₂).mp hB₂
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact inv_ne_zero hB₂_det.ne_zero
    let T : EuclideanSpace ℝ ι ≃ₘ[ℝ] EuclideanSpace ℝ ι :=
      affineDiffeomorph hdet_inv (-B₂⁻¹.toEuclideanLin m₂)
    (∀ x, T x = B₂⁻¹.toEuclideanLin (x - m₂)) ∧
      (multivariateGaussian m₂ S₂).map T = stdGaussian (EuclideanSpace ℝ ι) ∧
      (∀ (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}, S.PosDef →
        (multivariateGaussian m S).map T =
          multivariateGaussian (B₂⁻¹.toEuclideanLin (m - m₂)) (B₂⁻¹ * S * (B₂⁻¹)ᵀ) ∧
          (B₂⁻¹ * S * (B₂⁻¹)ᵀ).PosDef) ∧
      (∀ (ma mb : EuclideanSpace ℝ ι) {Sa Sb : Matrix ι ι ℝ}, Sa.PosDef → Sb.PosDef →
        klDiv (multivariateGaussian (B₂⁻¹.toEuclideanLin (ma - m₂)) (B₂⁻¹ * Sa * (B₂⁻¹)ᵀ))
          (multivariateGaussian (B₂⁻¹.toEuclideanLin (mb - m₂)) (B₂⁻¹ * Sb * (B₂⁻¹)ᵀ)) =
          klDiv (multivariateGaussian ma Sa) (multivariateGaussian mb Sb)) := by
  intro hdet_inv T
  have hS₂ : S₂.PosDef := by
    simpa [hB₂_eq] using
      posDef_mul_transpose_of_isUnit (PosDef.one : (1 : Matrix ι ι ℝ).PosDef) hB₂
  have hB₂_det : IsUnit B₂.det := (Matrix.isUnit_iff_isUnit_det B₂).mp hB₂
  have hB₂_inv_unit : IsUnit B₂⁻¹ :=
    (Matrix.isUnit_iff_isUnit_det B₂⁻¹).mpr (isUnit_iff_ne_zero.mpr hdet_inv)
  have hT_raw : (T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =
      fun x ↦ B₂⁻¹.toEuclideanLin x + -B₂⁻¹.toEuclideanLin m₂ :=
    funext fun x ↦ affineDiffeomorph_apply hdet_inv (-B₂⁻¹.toEuclideanLin m₂) x
  have hT_eq : ∀ x, T x = B₂⁻¹.toEuclideanLin (x - m₂) := fun x ↦ by
    rw [congr_fun hT_raw x, map_sub, sub_eq_add_neg]
  have hmap_gen : ∀ (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}, S.PosDef →
      (multivariateGaussian m S).map T =
        multivariateGaussian (B₂⁻¹.toEuclideanLin (m - m₂)) (B₂⁻¹ * S * (B₂⁻¹)ᵀ) ∧
        (B₂⁻¹ * S * (B₂⁻¹)ᵀ).PosDef := by
    intro m S hS
    have hm_eq : B₂⁻¹.toEuclideanLin m + -B₂⁻¹.toEuclideanLin m₂ =
        B₂⁻¹.toEuclideanLin (m - m₂) := by
      rw [map_sub, sub_eq_add_neg]
    have h1 := map_affine_multivariateGaussian m hS.posSemidef B₂⁻¹ (-B₂⁻¹.toEuclideanLin m₂)
    rw [hm_eq, ← hT_raw] at h1
    exact ⟨h1, posDef_mul_transpose_of_isUnit hS hB₂_inv_unit⟩
  have hmap_S₂ : (multivariateGaussian m₂ S₂).map T = stdGaussian (EuclideanSpace ℝ ι) := by
    have h1 := (hmap_gen m₂ hS₂).1
    have hcov1 : B₂⁻¹ * S₂ * (B₂⁻¹)ᵀ = 1 := by
      have hmul : B₂⁻¹ * B₂ = 1 := Matrix.nonsing_inv_mul B₂ hB₂_det
      calc B₂⁻¹ * S₂ * (B₂⁻¹)ᵀ = (B₂⁻¹ * B₂) * (B₂⁻¹ * B₂)ᵀ := by
            rw [hB₂_eq, transpose_mul]; simp only [mul_assoc]
        _ = 1 := by rw [hmul, transpose_one, mul_one]
    rw [h1, sub_self, map_zero, hcov1, multivariateGaussian_zero_one]
  refine ⟨hT_eq, hmap_S₂, hmap_gen, fun ma mb {Sa Sb} hSa hSb ↦ ?_⟩
  rw [← (hmap_gen ma hSa).1, ← (hmap_gen mb hSb).1]
  exact klDiv_map_diffeomorph T (multivariateGaussian ma Sa) (multivariateGaussian mb Sb)

/-- **Counterexample to the intermediate whitening covariance formula
(`README.md#formalization-notes`)**:
for $n = 1$, $\Sigma_1 = \Sigma_2 = 4 I_1$, $B_2 = 2 I_1$, and $\mu_1 = \mu_2 = 0$, we have
$\Sigma_1, \Sigma_2 \succ 0$, $B_2$ invertible, and $\Sigma_2 = B_2 B_2^\top$, yet the pushforward
of $\mathcal{N}(\mu_1, \Sigma_1)$ under $T(x) = B_2^{-1}(x - \mu_2)$ is $\mathcal{N}(0, I_1)$ and
not $\mathcal{N}(0, B_2^{-1} \Sigma_1 B_2^\top) = \mathcal{N}(0, 4 I_1)$ (`sections/method.tex:196`
and `appendix/KLSupremumForGeneral.tex:44,52`). -/
theorem counterexample_whitening_cov_typo :
    ∃ (m₁ m₂ : EuclideanSpace ℝ (Fin 1)) (S₁ S₂ B₂ : Matrix (Fin 1) (Fin 1) ℝ),
      S₁.PosDef ∧ S₂.PosDef ∧ IsUnit B₂ ∧ S₂ = B₂ * B₂ᵀ ∧
      (multivariateGaussian m₁ S₁).map (fun x ↦ B₂⁻¹.toEuclideanLin (x - m₂)) ≠
        multivariateGaussian (B₂⁻¹.toEuclideanLin (m₁ - m₂)) (B₂⁻¹ * S₁ * B₂ᵀ) := by
  let S : Matrix (Fin 1) (Fin 1) ℝ := (4 : ℝ) • 1
  let B : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  have hS : S.PosDef := by
    dsimp [S]
    rw [show ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = Matrix.diagonal (fun _ ↦ (4 : ℝ)) by
      ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply], posDef_diagonal_iff]
    intro _; norm_num
  have hB_det : B.det = 2 := by dsimp [B]; simp
  have hB_unit : IsUnit B :=
    (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr (by rw [hB_det]; norm_num))
  have hSB : S = B * Bᵀ := by
    ext i j; dsimp [S, B]; simp [Matrix.one_apply]; norm_num
  obtain ⟨hT_eq, hmap_std, _, _⟩ := whitening_multivariateGaussian hB_unit hSB (m₂ := 0)
  have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦ B⁻¹.toEuclideanLin (x - 0)) =
      affineDiffeomorph (by rw [Matrix.det_nonsing_inv, hB_det]; norm_num)
        (-B⁻¹.toEuclideanLin 0) :=
    funext fun x ↦ (hT_eq x).symm
  refine ⟨0, 0, S, S, B, hS, hS, hB_unit, hSB, ?_⟩
  rw [hfun, hmap_std, ← multivariateGaussian_zero_one, sub_self, map_zero]
  have hB_inv : B⁻¹ = (2⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine inv_eq_right_inv ?_
    ext i j; dsimp [B]; simp [Matrix.one_apply]
  have htypo_cov : B⁻¹ * S * Bᵀ = S := by
    rw [hB_inv]; ext i j; dsimp [S, B]; simp [Matrix.one_apply]; norm_num
  have hpos_typo : (B⁻¹ * S * Bᵀ).PosSemidef := by rw [htypo_cov]; exact hS.posSemidef
  rw [ne_eq, multivariateGaussian_eq_iff PosDef.one.posSemidef hpos_typo]
  rintro ⟨_, h1eq⟩
  have h00 := congr_fun (congr_fun (h1eq.trans htypo_cov) 0) 0
  dsimp [S] at h00
  norm_num at h00

/-! ### 3. Core dimension-free supremum for three Gaussians (Theorem IV.2) -/

/-- **Theorem IV.2 inequality (`\label{theorem_KLSupremumForGeneral}`,
`sections/method.tex:138-151`, `appendix/KLSupremumForGeneral.tex:28-78`)**:
for any three $n$-dimensional Gaussian distributions $\mathcal{N}_i = \mathcal{N}(\mu_i, \Sigma_i)$
($i = 1, 2, 3$) satisfying $\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_2) = \Delta_1$ and
$\mathrm{KL}(\mathcal{N}_2 \| \mathcal{N}_3) = \Delta_2$ with $\Delta_1, \Delta_2 > 0$,
$$\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_3) \le
  \frac{1}{2}[w_2(2\Delta_1) - 1][w_2(2\Delta_2) - 1] + \Delta_1 + \Delta_2.$$ -/
theorem toReal_klDiv_le_klSupremumBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m₁ m₂ m₃ : EuclideanSpace ℝ ι} {S₁ S₂ S₃ : Matrix ι ι ℝ} {Δ₁ Δ₂ : ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (hS₃ : S₃.PosDef)
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (hKL₁₂ : (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal = Δ₁)
    (hKL₂₃ : (klDiv (multivariateGaussian m₂ S₂) (multivariateGaussian m₃ S₃)).toReal = Δ₂) :
    (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₃ S₃)).toReal ≤
      klSupremumBound Δ₁ Δ₂ := by
  obtain ⟨B₂, hB₂_mul⟩ := hS₂.exists_generalLinearGroup_mul_transpose_eq
  have hB₂ : IsUnit (B₂ : Matrix ι ι ℝ) := B₂.isUnit
  obtain ⟨_, hmap_S₂, hmap_gen, hkl_eq⟩ :=
    whitening_multivariateGaussian hB₂ hB₂_mul.symm (m₂ := m₂)
  have hS₁' : ((B₂ : Matrix ι ι ℝ)⁻¹ * S₁ * ((B₂ : Matrix ι ι ℝ)⁻¹)ᵀ).PosDef :=
    (hmap_gen m₁ hS₁).2
  have hS₃' : ((B₂ : Matrix ι ι ℝ)⁻¹ * S₃ * ((B₂ : Matrix ι ι ℝ)⁻¹)ᵀ).PosDef :=
    (hmap_gen m₃ hS₃).2
  have hKL₁' : (klDiv
      (multivariateGaussian ((B₂ : Matrix ι ι ℝ)⁻¹.toEuclideanLin (m₁ - m₂))
        ((B₂ : Matrix ι ι ℝ)⁻¹ * S₁ * ((B₂ : Matrix ι ι ℝ)⁻¹)ᵀ))
      (stdGaussian (EuclideanSpace ℝ ι))).toReal = Δ₁ := by
    rw [← hKL₁₂, ← hkl_eq m₁ m₂ hS₁ hS₂, ← (hmap_gen m₂ hS₂).1, hmap_S₂]
  have hKL₃' : (klDiv
      (stdGaussian (EuclideanSpace ℝ ι))
      (multivariateGaussian ((B₂ : Matrix ι ι ℝ)⁻¹.toEuclideanLin (m₃ - m₂))
        ((B₂ : Matrix ι ι ℝ)⁻¹ * S₃ * ((B₂ : Matrix ι ι ℝ)⁻¹)ᵀ))).toReal = Δ₂ := by
    rw [← hKL₂₃, ← hkl_eq m₂ m₃ hS₂ hS₃, ← (hmap_gen m₂ hS₂).1, hmap_S₂]
  rw [← hkl_eq m₁ m₃ hS₁ hS₃]
  exact toReal_klDiv_le_klSupremumBound_stdGaussian hS₁' hS₃' hΔ₁ hΔ₂ hKL₁' hKL₃'

/-- Extended-nonnegative (`ℝ≥0∞`) version of Theorem IV.2.
-/
theorem klDiv_le_ofReal_klSupremumBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m₁ m₂ m₃ : EuclideanSpace ℝ ι} {S₁ S₂ S₃ : Matrix ι ι ℝ} {Δ₁ Δ₂ : ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (hS₃ : S₃.PosDef)
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (hKL₁₂ : klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) =
      ENNReal.ofReal Δ₁)
    (hKL₂₃ : klDiv (multivariateGaussian m₂ S₂) (multivariateGaussian m₃ S₃) =
      ENNReal.ofReal Δ₂) :
    klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₃ S₃) ≤
      ENNReal.ofReal (klSupremumBound Δ₁ Δ₂) := by
  have h₁₂ : (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal = Δ₁ := by
    rw [hKL₁₂, ENNReal.toReal_ofReal hΔ₁.le]
  have h₂₃ : (klDiv (multivariateGaussian m₂ S₂) (multivariateGaussian m₃ S₃)).toReal = Δ₂ := by
    rw [hKL₂₃, ENNReal.toReal_ofReal hΔ₂.le]
  rw [← ENNReal.ofReal_toReal (klDiv_multivariateGaussian_ne_top hS₁ hS₃)]
  exact ENNReal.ofReal_le_ofReal
    (toReal_klDiv_le_klSupremumBound hS₁ hS₂ hS₃ hΔ₁ hΔ₂ h₁₂ h₂₃)

private lemma inv_mul_cancel_congruence {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B M : Matrix ι ι ℝ} (hB : IsUnit B) :
    B⁻¹ * (B * M * Bᵀ) * (B⁻¹)ᵀ = M := by
  have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hmul : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hB_det
  have hmul_t : Bᵀ * (B⁻¹)ᵀ = 1 := by rw [← transpose_mul, hmul, transpose_one]
  calc B⁻¹ * (B * M * Bᵀ) * (B⁻¹)ᵀ
      = (B⁻¹ * B) * M * (Bᵀ * (B⁻¹)ᵀ) := by simp only [mul_assoc]
    _ = M := by rw [hmul, hmul_t, one_mul, mul_one]

private lemma mul_cancel_inv_congruence {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B S M : Matrix ι ι ℝ} (hB : IsUnit B) (h : B⁻¹ * S * (B⁻¹)ᵀ = M) :
    S = B * M * Bᵀ := by
  have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hmul : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB_det
  have hmul_t : (B⁻¹)ᵀ * Bᵀ = 1 := by rw [← transpose_mul, hmul, transpose_one]
  calc S = (B * B⁻¹) * S * ((B⁻¹)ᵀ * Bᵀ) := by rw [hmul, hmul_t, one_mul, mul_one]
    _ = B * (B⁻¹ * S * (B⁻¹)ᵀ) * Bᵀ := by simp only [mul_assoc]
    _ = B * M * Bᵀ := by rw [h]

/-- **Attainment in Theorem IV.2 (`\label{theorem_KLSupremumForGeneral}`,
`sections/method.tex:152-164`)**:
for any fixed Gaussian $\mathcal{N}(\mu_2, \Sigma_2)$ with $\Sigma_2 = B_2 B_2^\top$ ($B_2$
invertible), any $Q \in O(n)$, $i_0 \in \iota$, and $\Delta_1, \Delta_2 \ge 0$, setting
$\mu_1 = \mu_3 = \mu_2$,
$\Sigma_1 = B_2 Q \mathrm{spikeDiag}(i_0, w_2(2\Delta_1)) Q^\top B_2^\top$, and
$\Sigma_3 = B_2 Q \mathrm{spikeDiag}(i_0, w_2(2\Delta_2)^{-1}) Q^\top B_2^\top$ yields positive
definite covariances satisfying $\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_2) = \Delta_1$,
$\mathrm{KL}(\mathcal{N}_2 \| \mathcal{N}_3) = \Delta_2$, and
$\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_3) = H^*(\Delta_1, \Delta_2)$. -/
theorem klDiv_general_attainment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₂ : EuclideanSpace ℝ ι) {S₂ B₂ Q : Matrix ι ι ℝ}
    (hS₂ : S₂.PosDef) (hB₂ : IsUnit B₂) (hB₂_eq : S₂ = B₂ * B₂ᵀ)
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (i₀ : ι)
    {Δ₁ Δ₂ : ℝ} (hΔ₁ : 0 ≤ Δ₁) (hΔ₂ : 0 ≤ Δ₂) :
    let S₁ : Matrix ι ι ℝ := B₂ * (Q * spikeDiag i₀ (w2 (2 * Δ₁)) * Qᵀ) * B₂ᵀ
    let S₃ : Matrix ι ι ℝ := B₂ * (Q * spikeDiag i₀ (w2 (2 * Δ₂))⁻¹ * Qᵀ) * B₂ᵀ
    S₁.PosDef ∧ S₃.PosDef ∧
      (klDiv (multivariateGaussian m₂ S₁) (multivariateGaussian m₂ S₂)).toReal = Δ₁ ∧
      (klDiv (multivariateGaussian m₂ S₂) (multivariateGaussian m₂ S₃)).toReal = Δ₂ ∧
      (klDiv (multivariateGaussian m₂ S₁) (multivariateGaussian m₂ S₃)).toReal =
        klSupremumBound Δ₁ Δ₂ := by
  intro S₁ S₃
  obtain ⟨hS₁₀, hS₃₀, hKL₁₀, hKL₃₀, hEq₀⟩ :=
    klDiv_spikeDiag_stdGaussian_attainment hQ i₀ hΔ₁ hΔ₂
  have hS₁ : S₁.PosDef := posDef_mul_transpose_of_isUnit hS₁₀ hB₂
  have hS₃ : S₃.PosDef := posDef_mul_transpose_of_isUnit hS₃₀ hB₂
  obtain ⟨_, hmap_S₂, hmap_gen, hkl_eq⟩ :=
    whitening_multivariateGaussian hB₂ hB₂_eq (m₂ := m₂)
  have hinv₁ : B₂⁻¹ * S₁ * (B₂⁻¹)ᵀ = Q * spikeDiag i₀ (w2 (2 * Δ₁)) * Qᵀ :=
    inv_mul_cancel_congruence hB₂
  have hinv₃ : B₂⁻¹ * S₃ * (B₂⁻¹)ᵀ = Q * spikeDiag i₀ (w2 (2 * Δ₂))⁻¹ * Qᵀ :=
    inv_mul_cancel_congruence hB₂
  have hKL₁₂ : (klDiv (multivariateGaussian m₂ S₁) (multivariateGaussian m₂ S₂)).toReal = Δ₁ := by
    rw [← hkl_eq m₂ m₂ hS₁ hS₂, ← (hmap_gen m₂ hS₂).1, hmap_S₂, sub_self, map_zero, hinv₁]
    exact hKL₁₀
  have hKL₂₃ : (klDiv (multivariateGaussian m₂ S₂) (multivariateGaussian m₂ S₃)).toReal = Δ₂ := by
    rw [← hkl_eq m₂ m₂ hS₂ hS₃, ← (hmap_gen m₂ hS₂).1, hmap_S₂, sub_self, map_zero, hinv₃]
    exact hKL₃₀
  have hKL₁₃ : (klDiv (multivariateGaussian m₂ S₁) (multivariateGaussian m₂ S₃)).toReal =
      klSupremumBound Δ₁ Δ₂ := by
    rw [← hkl_eq m₂ m₂ hS₁ hS₃, sub_self, map_zero, hinv₁, hinv₃]
    exact hEq₀
  exact ⟨hS₁, hS₃, hKL₁₂, hKL₂₃, hKL₁₃⟩

/-- **Theorem IV.2 necessary and sufficient equality condition
(`\label{theorem_KLSupremumForGeneral}`, `sections/method.tex:152-164`,
`appendix/KLSupremumForGeneral.tex:79-102`)**:
for any invertible $B_2$ satisfying $\Sigma_2 = B_2 B_2^\top$, under
$\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_2) = \Delta_1$ and
$\mathrm{KL}(\mathcal{N}_2 \| \mathcal{N}_3) = \Delta_2$ ($\Delta_1, \Delta_2 > 0$), equality
$\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_3) = H^*(\Delta_1, \Delta_2)$ holds if and only if
$\mu_1 = \mu_2$, $\mu_3 = \mu_2$, and there exist $Q \in O(n)$ and $i_0 \in \iota$ such that
$\Sigma_1 = B_2 Q \mathrm{spikeDiag}(i_0, w_2(2\Delta_1)) Q^\top B_2^\top$ and
$\Sigma_3 = B_2 Q \mathrm{spikeDiag}(i_0, w_2(2\Delta_2)^{-1}) Q^\top B_2^\top$. -/
theorem toReal_klDiv_eq_klSupremumBound_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m₁ m₂ m₃ : EuclideanSpace ℝ ι} {S₁ S₂ S₃ B₂ : Matrix ι ι ℝ} {Δ₁ Δ₂ : ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (hS₃ : S₃.PosDef)
    (hB₂ : IsUnit B₂) (hB₂_eq : S₂ = B₂ * B₂ᵀ)
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (hKL₁₂ : (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal = Δ₁)
    (hKL₂₃ : (klDiv (multivariateGaussian m₂ S₂) (multivariateGaussian m₃ S₃)).toReal = Δ₂) :
    (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₃ S₃)).toReal =
      klSupremumBound Δ₁ Δ₂ ↔
        m₁ = m₂ ∧ m₃ = m₂ ∧
        ∃ Q ∈ Matrix.orthogonalGroup ι ℝ, ∃ i₀ : ι,
          S₁ = B₂ * Q * spikeDiag i₀ (w2 (2 * Δ₁)) * Qᵀ * B₂ᵀ ∧
          S₃ = B₂ * Q * spikeDiag i₀ (w2 (2 * Δ₂))⁻¹ * Qᵀ * B₂ᵀ := by
  obtain ⟨_, hmap_S₂, hmap_gen, hkl_eq⟩ :=
    whitening_multivariateGaussian hB₂ hB₂_eq (m₂ := m₂)
  set m₁' := B₂⁻¹.toEuclideanLin (m₁ - m₂)
  set m₃' := B₂⁻¹.toEuclideanLin (m₃ - m₂)
  set S₁' := B₂⁻¹ * S₁ * (B₂⁻¹)ᵀ
  set S₃' := B₂⁻¹ * S₃ * (B₂⁻¹)ᵀ
  have hS₁' : S₁'.PosDef := (hmap_gen m₁ hS₁).2
  have hS₃' : S₃'.PosDef := (hmap_gen m₃ hS₃).2
  have hKL₁' : (klDiv (multivariateGaussian m₁' S₁')
      (stdGaussian (EuclideanSpace ℝ ι))).toReal = Δ₁ := by
    rw [← hKL₁₂, ← hkl_eq m₁ m₂ hS₁ hS₂, ← (hmap_gen m₂ hS₂).1, hmap_S₂]
  have hKL₃' : (klDiv (stdGaussian (EuclideanSpace ℝ ι))
      (multivariateGaussian m₃' S₃')).toReal = Δ₂ := by
    rw [← hKL₂₃, ← hkl_eq m₂ m₃ hS₂ hS₃, ← (hmap_gen m₂ hS₂).1, hmap_S₂]
  have hB₂_det : B₂.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det B₂).mp hB₂).ne_zero
  have hm_zero_iff : ∀ m : EuclideanSpace ℝ ι, B₂⁻¹.toEuclideanLin (m - m₂) = 0 ↔ m = m₂ := by
    intro m
    constructor
    · intro h0
      have hsub0 : m - m₂ = 0 := by
        calc m - m₂ = B₂.toEuclideanCLE hB₂_det ((B₂.toEuclideanCLE hB₂_det).symm (m - m₂)) :=
              ((B₂.toEuclideanCLE hB₂_det).apply_symm_apply _).symm
          _ = B₂.toEuclideanCLE hB₂_det (B₂⁻¹.toEuclideanLin (m - m₂)) := by
              rw [toEuclideanCLE_symm_apply]
          _ = 0 := by rw [h0, map_zero]
      exact sub_eq_zero.mp hsub0
    · rintro rfl
      rw [sub_self, map_zero]
  rw [← hkl_eq m₁ m₃ hS₁ hS₃,
    toReal_klDiv_eq_klSupremumBound_stdGaussian_iff hS₁' hS₃' hΔ₁ hΔ₂ hKL₁' hKL₃',
    hm_zero_iff m₁, hm_zero_iff m₃]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun Q ↦ and_congr_right fun _ ↦ exists_congr fun i₀ ↦ ?_
  have hassoc : ∀ val : ℝ,
      B₂ * (Q * spikeDiag i₀ val * Qᵀ) * B₂ᵀ = B₂ * Q * spikeDiag i₀ val * Qᵀ * B₂ᵀ :=
    fun _ ↦ by simp only [mul_assoc]
  constructor
  · rintro ⟨h1, h3⟩
    exact ⟨(mul_cancel_inv_congruence hB₂ h1).trans (hassoc _),
      (mul_cancel_inv_congruence hB₂ h3).trans (hassoc _)⟩
  · rintro ⟨h1, h3⟩
    refine ⟨?_, ?_⟩
    · dsimp [S₁']
      rw [h1, ← hassoc, inv_mul_cancel_congruence hB₂]
    · dsimp [S₃']
      rw [h3, ← hassoc, inv_mul_cancel_congruence hB₂]

/-- Fixed-first-index form of Theorem IV.2 (`\label{theorem_KLSupremumForGeneral}`,
`sections/method.tex:158-163`): for any distinguished coordinate `i₀ : ι` (such as `0 : Fin n`),
equality holds if and only if $\mu_1 = \mu_2 = \mu_3$ and there exists $Q \in O(n)$ such that
$\Sigma_1 = B_2 Q \mathrm{spikeDiag}(i_0, w_2(2\Delta_1)) Q^\top B_2^\top$ and
$\Sigma_3 = B_2 Q \mathrm{spikeDiag}(i_0, w_2(2\Delta_2)^{-1}) Q^\top B_2^\top$. -/
theorem toReal_klDiv_eq_klSupremumBound_iff_at {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) {m₁ m₂ m₃ : EuclideanSpace ℝ ι} {S₁ S₂ S₃ B₂ : Matrix ι ι ℝ} {Δ₁ Δ₂ : ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (hS₃ : S₃.PosDef)
    (hB₂ : IsUnit B₂) (hB₂_eq : S₂ = B₂ * B₂ᵀ)
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (hKL₁₂ : (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal = Δ₁)
    (hKL₂₃ : (klDiv (multivariateGaussian m₂ S₂) (multivariateGaussian m₃ S₃)).toReal = Δ₂) :
    (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₃ S₃)).toReal =
      klSupremumBound Δ₁ Δ₂ ↔
        m₁ = m₂ ∧ m₃ = m₂ ∧
        ∃ Q ∈ Matrix.orthogonalGroup ι ℝ,
          S₁ = B₂ * Q * spikeDiag i₀ (w2 (2 * Δ₁)) * Qᵀ * B₂ᵀ ∧
          S₃ = B₂ * Q * spikeDiag i₀ (w2 (2 * Δ₂))⁻¹ * Qᵀ * B₂ᵀ := by
  rw [toReal_klDiv_eq_klSupremumBound_iff hS₁ hS₂ hS₃ hB₂ hB₂_eq hΔ₁ hΔ₂ hKL₁₂ hKL₂₃]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨Q, hQ, i₁, h1, h3⟩
    obtain ⟨Q', hQ', hswap⟩ := exists_orthogonal_spikeDiag_at hQ i₀ i₁
    refine ⟨Q', hQ', ?_, ?_⟩
    · calc S₁ = B₂ * (Q * spikeDiag i₁ (w2 (2 * Δ₁)) * Qᵀ) * B₂ᵀ := by
            rw [h1]; simp only [mul_assoc]
        _ = B₂ * (Q' * spikeDiag i₀ (w2 (2 * Δ₁)) * Q'ᵀ) * B₂ᵀ := by rw [hswap]
        _ = B₂ * Q' * spikeDiag i₀ (w2 (2 * Δ₁)) * Q'ᵀ * B₂ᵀ := by simp only [mul_assoc]
    · calc S₃ = B₂ * (Q * spikeDiag i₁ (w2 (2 * Δ₂))⁻¹ * Qᵀ) * B₂ᵀ := by
            rw [h3]; simp only [mul_assoc]
        _ = B₂ * (Q' * spikeDiag i₀ (w2 (2 * Δ₂))⁻¹ * Q'ᵀ) * B₂ᵀ := by rw [hswap]
        _ = B₂ * Q' * spikeDiag i₀ (w2 (2 * Δ₂))⁻¹ * Q'ᵀ * B₂ᵀ := by simp only [mul_assoc]
  · rintro ⟨Q, hQ, h1, h3⟩
    exact ⟨Q, hQ, i₀, h1, h3⟩

/-- **Exact dimension-free `sSup` for Problem $(P)$ (Theorem IV.2, `sections/method.tex:138-164`)**:
for any nonempty finite index type `ι`, any fixed nondegenerate Gaussian $\mathcal{N}_2 =
\mathcal{N}(\mu_2, \Sigma_2)$, and any $\Delta_1, \Delta_2 > 0$, the supremum of
$\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_3)$ over all nondegenerate Gaussians $\mathcal{N}_1,
\mathcal{N}_3$ satisfying $\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_2) = \Delta_1$ and
$\mathrm{KL}(\mathcal{N}_2 \| \mathcal{N}_3) = \Delta_2$ equals `klSupremumBound Δ₁ Δ₂`. -/
theorem sSup_klDiv_general_eq_klSupremumBound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (m₂ : EuclideanSpace ℝ ι) {S₂ : Matrix ι ι ℝ} (hS₂ : S₂.PosDef)
    {Δ₁ Δ₂ : ℝ} (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) :
    sSup {v : ℝ | ∃ (m₁ m₃ : EuclideanSpace ℝ ι) (S₁ S₃ : Matrix ι ι ℝ),
      S₁.PosDef ∧ S₃.PosDef ∧
      (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal = Δ₁ ∧
      (klDiv (multivariateGaussian m₂ S₂) (multivariateGaussian m₃ S₃)).toReal = Δ₂ ∧
      v = (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₃ S₃)).toReal} =
      klSupremumBound Δ₁ Δ₂ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨B₂, hB₂_mul⟩ := hS₂.exists_generalLinearGroup_mul_transpose_eq
  have hQ₁ : (1 : Matrix ι ι ℝ) ∈ Matrix.orthogonalGroup ι ℝ := one_mem (Matrix.orthogonalGroup ι ℝ)
  obtain ⟨hS₁, hS₃, hKL₁₂, hKL₂₃, hEq⟩ :=
    klDiv_general_attainment m₂ hS₂ B₂.isUnit hB₂_mul.symm hQ₁ i₀ hΔ₁.le hΔ₂.le
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨klSupremumBound Δ₁ Δ₂, m₂, m₂, _, _, hS₁, hS₃, hKL₁₂, hKL₂₃, hEq.symm⟩ ?_ ?_
  · rintro v ⟨m₁, m₃, T₁, T₃, hT₁, hT₃, h₁₂, h₂₃, rfl⟩
    exact toReal_klDiv_le_klSupremumBound hT₁ hS₂ hT₃ hΔ₁ hΔ₂ h₁₂ h₂₃
  · intro w hw
    exact ⟨klSupremumBound Δ₁ Δ₂, ⟨m₂, m₂, _, _, hS₁, hS₃, hKL₁₂, hKL₂₃, hEq.symm⟩, hw⟩

/-! ### 4. Boundary extension $\Delta_1 \Delta_2 = 0$ (Remark IV.3) and inequality constraints -/

/-- **Remark IV.3 (`sections/method.tex:168-174`)**:
when $\Delta_1 \Delta_2 = 0$, $\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_2) = \Delta_1$ and
$\mathrm{KL}(\mathcal{N}_2 \| \mathcal{N}_3) = \Delta_2$ imply
$\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_3) = \Delta_1 + \Delta_2 = H^*(\Delta_1, \Delta_2)$. -/
theorem toReal_klDiv_eq_add_of_mul_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m₁ m₂ m₃ : EuclideanSpace ℝ ι} {S₁ S₂ S₃ : Matrix ι ι ℝ} {Δ₁ Δ₂ : ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (hS₃ : S₃.PosDef)
    (hKL₁₂ : (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal = Δ₁)
    (hKL₂₃ : (klDiv (multivariateGaussian m₂ S₂) (multivariateGaussian m₃ S₃)).toReal = Δ₂)
    (hmul : Δ₁ * Δ₂ = 0) :
    (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₃ S₃)).toReal = Δ₁ + Δ₂ ∧
      Δ₁ + Δ₂ = klSupremumBound Δ₁ Δ₂ := by
  rcases mul_eq_zero.mp hmul with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := (toReal_klDiv_multivariateGaussian_eq_zero_iff hS₁ hS₂).mp hKL₁₂
    simp [hKL₂₃]
  · obtain ⟨rfl, rfl⟩ := (toReal_klDiv_multivariateGaussian_eq_zero_iff hS₂ hS₃).mp hKL₂₃
    simp [hKL₁₂]

/-- Unified bound across all $\Delta_1, \Delta_2 \ge 0$ combining Theorem IV.2 and Remark IV.3
(`sections/method.tex:168-174`). -/
theorem toReal_klDiv_le_klSupremumBound_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m₁ m₂ m₃ : EuclideanSpace ℝ ι} {S₁ S₂ S₃ : Matrix ι ι ℝ} {Δ₁ Δ₂ : ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (hS₃ : S₃.PosDef)
    (hKL₁₂ : (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal = Δ₁)
    (hKL₂₃ : (klDiv (multivariateGaussian m₂ S₂) (multivariateGaussian m₃ S₃)).toReal = Δ₂) :
    (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₃ S₃)).toReal ≤
      klSupremumBound Δ₁ Δ₂ := by
  have hΔ₁_nn : 0 ≤ Δ₁ := hKL₁₂ ▸ ENNReal.toReal_nonneg
  have hΔ₂_nn : 0 ≤ Δ₂ := hKL₂₃ ▸ ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le hΔ₁_nn with rfl | hΔ₁_pos
  · obtain ⟨h1, h2⟩ := toReal_klDiv_eq_add_of_mul_eq_zero hS₁ hS₂ hS₃ hKL₁₂ hKL₂₃ (zero_mul Δ₂)
    linarith
  · rcases eq_or_lt_of_le hΔ₂_nn with rfl | hΔ₂_pos
    · obtain ⟨h1, h2⟩ := toReal_klDiv_eq_add_of_mul_eq_zero hS₁ hS₂ hS₃ hKL₁₂ hKL₂₃ (mul_zero Δ₁)
      linarith
    · exact toReal_klDiv_le_klSupremumBound hS₁ hS₂ hS₃ hΔ₁_pos hΔ₂_pos hKL₁₂ hKL₂₃

/-- **Inequality-constrained relaxed triangle inequality (`sections/discusion_and_applications.tex`,
lines 4–6)**:
for any three nondegenerate Gaussians $\mathcal{N}_1, \mathcal{N}_2, \mathcal{N}_3$ satisfying
$\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_2) \le \varepsilon_1$ and
$\mathrm{KL}(\mathcal{N}_2 \| \mathcal{N}_3) \le \varepsilon_2$,
$\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_3) \le H^*(\varepsilon_1, \varepsilon_2)$. -/
theorem toReal_klDiv_le_klSupremumBound_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m₁ m₂ m₃ : EuclideanSpace ℝ ι} {S₁ S₂ S₃ : Matrix ι ι ℝ} {ε₁ ε₂ : ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (hS₃ : S₃.PosDef)
    (hKL₁₂ : (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal ≤ ε₁)
    (hKL₂₃ : (klDiv (multivariateGaussian m₂ S₂) (multivariateGaussian m₃ S₃)).toReal ≤ ε₂) :
    (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₃ S₃)).toReal ≤
      klSupremumBound ε₁ ε₂ := by
  exact (toReal_klDiv_le_klSupremumBound_of_nonneg hS₁ hS₂ hS₃ rfl rfl).trans
    (klSupremumBound_le_klSupremumBound ENNReal.toReal_nonneg ENNReal.toReal_nonneg hKL₁₂ hKL₂₃)

end Papers.arxiv_2602_02577

end
