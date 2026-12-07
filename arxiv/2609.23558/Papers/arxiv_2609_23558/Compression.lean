module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Witold Bednorz, Rafał Martynek, Rafał
   Meller, "Operator-norm Sudakov minoration for Gaussian chaos of order two",
   arXiv:2609.23558 (v2), https://arxiv.org/abs/2609.23558. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23558.CompressionSubspace

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Group.Cover
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Common Gaussian Block Compression

This module completes Section 5 of `arXiv:2609.23558v2` on top of
`Papers.arxiv_2609_23558.CompressionSubspace`, proving `\label{lem:compression}` and
`\label{eq:compression-dim}`–`\label{eq:Phi-width}` (eqs. `(5.3)`–`(5.12)`):

1. **Gaussian width contraction under block compression (`\label{eq:Phi-width}`, eq. `(5.12)`)**:
   `integral_absBilinearGaussianWidth_commonBlockCompression_le`.
2. **Common Gaussian block compression (`\label{lem:compression}`,
   `\label{eq:compression-dim}`–`\label{eq:Phi-width}`, eqs. `(5.3)`–`(5.12)`)**:
   `exists_common_block_compression`, combining `\label{eq:tail-good}` (`(5.7)`),
   `\label{eq:Phi}` (`(5.8)`), `\label{eq:Phi-radius}` (`(5.9)`),
   `\label{eq:compression-identity}` (`(5.10)`), and `\label{eq:Phi-separation}` (`(5.11)`).

## Main declarations

- `Papers.arxiv_2609_23558.integral_absBilinearGaussianWidth_commonBlockCompression_le`
- `Papers.arxiv_2609_23558.exists_common_block_compression`

## Source correspondence

- `nowy_operator_sudakov_gaussian_chaos.tex`,
  `\label{sec:compression}` (lines 668–789):
  - `\label{eq:Phi-width}`, eq. `(5.12)` (lines 753–764):
    `integral_absBilinearGaussianWidth_commonBlockCompression_le`.
  - `\label{lem:compression}`, `\label{eq:compression-dim}`–`\label{eq:Phi-width}`,
    eqs. `(5.3)`–`(5.12)` (lines 668–789): `exists_common_block_compression`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2609_23558

private lemma l2_opNorm_transpose_eq {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

private def splitEucl (k d : ℕ) (g : EuclideanSpace ℝ (Fin (k + d))) :
    EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d) :=
  (WithLp.toLp 2 (fun i : Fin k ↦ g (finSumFinEquiv (Sum.inl i))),
   WithLp.toLp 2 (fun j : Fin d ↦ g (finSumFinEquiv (Sum.inr j))))

private lemma measurable_splitEucl (k d : ℕ) : Measurable (splitEucl k d) :=
  ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun _ ↦
    (PiLp.continuous_apply 2 (fun _ : Fin (k + d) ↦ ℝ) _).measurable)).prodMk
  ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun _ ↦
    (PiLp.continuous_apply 2 (fun _ : Fin (k + d) ↦ ℝ) _).measurable))

private lemma hasLaw_split_stdGaussian (k d : ℕ) :
    HasLaw (splitEucl k d) (stdGaussianPair k d)
      (stdGaussian (EuclideanSpace ℝ (Fin (k + d)))) := by
  refine ⟨(measurable_splitEucl k d).aemeasurable, MeasureTheory.charFun_eq_prod_iff.mp fun t ↦ ?_⟩
  let tLR : EuclideanSpace ℝ (Fin (k + d)) :=
    WithLp.toLp 2 (Sum.elim t.ofLp.1.ofLp t.ofLp.2.ofLp ∘ finSumFinEquiv.symm)
  have hinner : ∀ g, ⟪WithLp.toLp 2 (splitEucl k d g), t⟫ = ⟪g, tLR⟫ := fun g ↦ by
    rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
      ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp [splitEucl, tLR, RCLike.inner_apply, conj_trivial]
  have hnorm : ‖tLR‖ ^ 2 = ‖t.ofLp.1‖ ^ 2 + ‖t.ofLp.2‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp [tLR]
  rw [Measure.map_map (WithLp.measurable_toLp 2 _) (measurable_splitEucl k d), charFun_apply,
    integral_map ((WithLp.measurable_toLp 2 _).comp (measurable_splitEucl k d)).aemeasurable
      (by fun_prop)]
  simp_rw [Function.comp_apply, hinner]
  rw [← charFun_apply, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian,
    ← Complex.exp_add]
  congr 1; norm_cast; linarith

private lemma hasLaw_split_fst (k d : ℕ) :
    HasLaw (fun g ↦ (splitEucl k d g).1)
      (stdGaussian (EuclideanSpace ℝ (Fin k))) (stdGaussian (EuclideanSpace ℝ (Fin (k + d)))) :=
  ⟨(measurable_fst.comp (measurable_splitEucl k d)).aemeasurable, by
    change Measure.map (Prod.fst ∘ splitEucl k d) _ = _
    rw [← Measure.map_map measurable_fst (measurable_splitEucl k d),
      (hasLaw_split_stdGaussian k d).map_eq, stdGaussianPair_def, Measure.map_fst_prod,
      measure_univ, one_smul]⟩

private lemma hasLaw_split_snd (k d : ℕ) :
    HasLaw (fun g ↦ (splitEucl k d g).2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (stdGaussian (EuclideanSpace ℝ (Fin (k + d)))) :=
  ⟨(measurable_snd.comp (measurable_splitEucl k d)).aemeasurable, by
    change Measure.map (Prod.snd ∘ splitEucl k d) _ = _
    rw [← Measure.map_map measurable_snd (measurable_splitEucl k d),
      (hasLaw_split_stdGaussian k d).map_eq, stdGaussianPair_def, Measure.map_snd_prod,
      measure_univ, one_smul]⟩

private lemma hasLaw_prod_pair {α₁ α₂ β₁ β₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace β₁] [MeasurableSpace β₂] {μ₁ : Measure α₁} {μ₂ : Measure α₂}
    {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SigmaFinite μ₂] {f₁ : α₁ → β₁} {f₂ : α₂ → β₂}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hl₁ : HasLaw f₁ ν₁ μ₁) (hl₂ : HasLaw f₂ ν₂ μ₂) :
    HasLaw (fun p : α₁ × α₂ ↦ (f₁ p.1, f₂ p.2)) (ν₁.prod ν₂) (μ₁.prod μ₂) :=
  ⟨(hf₁.comp measurable_fst).prodMk (hf₂.comp measurable_snd) |>.aemeasurable, by
    change Measure.map (Prod.map f₁ f₂) (μ₁.prod μ₂) = ν₁.prod ν₂
    rw [← Measure.map_prod_map _ _ hf₁ hf₂, hl₁.map_eq, hl₂.map_eq]⟩

private lemma integral_add3 {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g h : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ x, (f x + g x + h x) ∂μ = (∫ x, f x ∂μ) + (∫ x, g x ∂μ) + (∫ x, h x ∂μ) :=
  (integral_add (f := fun x ↦ f x + g x) (g := h) (hf.add hg) hh).trans
    (congrArg (· + ∫ x, h x ∂μ) (integral_add (f := f) (g := g) hf hg))

private lemma absBilinearGaussianWidth_commonBlockCompression_le {k d n : ℕ}
    (P : Matrix (Fin k) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin k) ℝ)
    (T : Finset (Matrix (Fin d) (Fin n) ℝ)) :
    absBilinearGaussianWidth (T.image (commonBlockCompression P Q)) ≤
      absBilinearGaussianWidth (T.image (fun A ↦ P * A * Q)) +
        absBilinearGaussianWidth (T.image (fun A ↦ P * A)) +
        absBilinearGaussianWidth (T.image (fun A ↦ A * Q)) := by
  by_cases hT : T.Nonempty
  · rw [absBilinearGaussianWidth_of_nonempty (hT.image _),
      absBilinearGaussianWidth_of_nonempty (hT.image _),
      absBilinearGaussianWidth_of_nonempty (hT.image _),
      absBilinearGaussianWidth_of_nonempty (hT.image _)]
    let πk : ∀ a, EuclideanSpace ℝ (Fin (k + a)) → EuclideanSpace ℝ (Fin k) :=
      fun _ g ↦ (splitEucl k _ g).1
    let πr : ∀ a, EuclideanSpace ℝ (Fin (k + a)) → EuclideanSpace ℝ (Fin a) :=
      fun _ g ↦ (splitEucl k _ g).2
    have hπk_m : ∀ a, Measurable (πk a) := fun a ↦ measurable_fst.comp (measurable_splitEucl k a)
    have hπr_m : ∀ a, Measurable (πr a) := fun a ↦ measurable_snd.comp (measurable_splitEucl k a)
    have hlaw11 : HasLaw (fun gh : EuclideanSpace ℝ (Fin (k + d)) × EuclideanSpace ℝ (Fin (k + n)) ↦
        (πk d gh.1, πk n gh.2)) (stdGaussianPair k k) (stdGaussianPair (k + d) (k + n)) := by
      rw [stdGaussianPair_def, stdGaussianPair_def]
      exact hasLaw_prod_pair (hπk_m d) (hπk_m n) (hasLaw_split_fst k d) (hasLaw_split_fst k n)
    have hlaw12 : HasLaw (fun gh : EuclideanSpace ℝ (Fin (k + d)) × EuclideanSpace ℝ (Fin (k + n)) ↦
        (πk d gh.1, πr n gh.2)) (stdGaussianPair k n) (stdGaussianPair (k + d) (k + n)) := by
      rw [stdGaussianPair_def, stdGaussianPair_def]
      exact hasLaw_prod_pair (hπk_m d) (hπr_m n) (hasLaw_split_fst k d) (hasLaw_split_snd k n)
    have hlaw21 : HasLaw (fun gh : EuclideanSpace ℝ (Fin (k + d)) × EuclideanSpace ℝ (Fin (k + n)) ↦
        (πr d gh.1, πk n gh.2)) (stdGaussianPair d k) (stdGaussianPair (k + d) (k + n)) := by
      rw [stdGaussianPair_def, stdGaussianPair_def]
      exact hasLaw_prod_pair (hπr_m d) (hπk_m n) (hasLaw_split_snd k d) (hasLaw_split_fst k n)
    have hbilin : ∀ (A : Matrix (Fin d) (Fin n) ℝ)
        (gh : EuclideanSpace ℝ (Fin (k + d)) × EuclideanSpace ℝ (Fin (k + n))),
        bilinearForm (commonBlockCompression P Q A) gh.1 gh.2 =
          bilinearForm (P * A * Q) (πk d gh.1) (πk n gh.2) +
          bilinearForm (P * A) (πk d gh.1) (πr n gh.2) +
          bilinearForm (A * Q) (πr d gh.1) (πk n gh.2) := fun A gh ↦ by
      simp only [bilinearForm_apply, commonBlockCompression_def, Matrix.reindex_apply,
        Matrix.submatrix_apply]
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp_rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp [πk, πr, splitEucl, Finset.sum_add_distrib, add_assoc]
    let S0 := T.image (commonBlockCompression P Q)
    let S1 := T.image (fun A ↦ P * A * Q)
    let S2 := T.image (fun A ↦ P * A)
    let S3 := T.image (fun A ↦ A * Q)
    have hS0 : S0.Nonempty := hT.image _
    have hS1 : S1.Nonempty := hT.image _
    have hS2 : S2.Nonempty := hT.image _
    have hS3 : S3.Nonempty := hT.image _
    let F0 := fun p : EuclideanSpace ℝ (Fin (k + d)) × EuclideanSpace ℝ (Fin (k + n)) ↦
      S0.sup' hS0 (fun M ↦ |bilinearForm M p.1 p.2|)
    let F1 := fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      S1.sup' hS1 (fun M ↦ |bilinearForm M p.1 p.2|)
    let F2 := fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) ↦
      S2.sup' hS2 (fun M ↦ |bilinearForm M p.1 p.2|)
    let F3 := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k) ↦
      S3.sup' hS3 (fun M ↦ |bilinearForm M p.1 p.2|)
    have hi0 := integrable_sup'_abs_bilinearForm hS0
    have hi1 := integrable_sup'_abs_bilinearForm hS1
    have hi2 := integrable_sup'_abs_bilinearForm hS2
    have hi3 := integrable_sup'_abs_bilinearForm hS3
    have hi11 := hlaw11.integrable_comp hi1
    have hi12 := hlaw12.integrable_comp hi2
    have hi21 := hlaw21.integrable_comp hi3
    have hpt : ∀ gh, F0 gh ≤ F1 (πk d gh.1, πk n gh.2) + F2 (πk d gh.1, πr n gh.2) +
        F3 (πr d gh.1, πk n gh.2) := fun gh ↦ by
      dsimp only [F0, F1, F2, F3, S0, S1, S2, S3]; simp only [Finset.sup'_image]
      refine Finset.sup'_le hT _ fun A hA ↦ ?_
      change |bilinearForm (commonBlockCompression P Q A) gh.1 gh.2| ≤ _; rw [hbilin A gh]
      exact ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans
        (add_le_add (add_le_add
          (Finset.le_sup' (fun A ↦ |bilinearForm (P * A * Q) _ _|) hA)
          (Finset.le_sup' (fun A ↦ |bilinearForm (P * A) _ _|) hA))
          (Finset.le_sup' (fun A ↦ |bilinearForm (A * Q) _ _|) hA))
    exact (integral_mono hi0 ((hi11.add hi12).add hi21) hpt).trans_eq
      ((integral_add3 _ hi11 hi12 hi21).trans (by
        rw [hlaw11.integral_comp hi1.aestronglyMeasurable,
          hlaw12.integral_comp hi2.aestronglyMeasurable,
          hlaw21.integral_comp hi3.aestronglyMeasurable]))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]; simp

private lemma continuous_abs_bilinearForm {Ω : Type*} [TopologicalSpace Ω] {d n : ℕ}
    {M : Ω → Matrix (Fin d) (Fin n) ℝ} {u : Ω → EuclideanSpace ℝ (Fin d)}
    {v : Ω → EuclideanSpace ℝ (Fin n)}
    (hM : Continuous M) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x ↦ |bilinearForm (M x) (u x) (v x)|) := by
  simp only [bilinearForm_apply]
  refine (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_).abs
  exact (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hu).mul
    ((continuous_apply j).comp ((continuous_apply i).comp hM))).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp hv)

private lemma integrable_absBilinearGaussianWidth_image {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d n d' n' : ℕ}
    (T : Finset (Matrix (Fin d) (Fin n) ℝ))
    (Φ : Ω → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d') (Fin n') ℝ)
    (hΦ_cont : ∀ A, Continuous (fun ω ↦ Φ ω A))
    {B : Ω → ℝ} (hB_int : Integrable B μ) (hB_bound : ∀ ω, ∀ A ∈ T, ‖Φ ω A‖ ≤ B ω) :
    Integrable (fun ω ↦ absBilinearGaussianWidth (T.image (Φ ω))) μ := by
  by_cases hT : T.Nonempty
  · let μ' := stdGaussianPair d' n'
    let g := fun (ω : Ω) (gh : EuclideanSpace ℝ (Fin d') × EuclideanSpace ℝ (Fin n')) ↦
      T.sup' hT (fun A ↦ |bilinearForm (Φ ω A) gh.1 gh.2|)
    have hg_cont : Continuous
        (fun p : Ω × (EuclideanSpace ℝ (Fin d') × EuclideanSpace ℝ (Fin n')) ↦ g p.1 p.2) :=
      Continuous.finset_sup'_apply
        (f := fun A (p : Ω × (EuclideanSpace ℝ (Fin d') × EuclideanSpace ℝ (Fin n'))) ↦
          |bilinearForm (Φ p.1 A) p.2.1 p.2.2|)
        hT fun A _ ↦ continuous_abs_bilinearForm ((hΦ_cont A).comp continuous_fst)
          (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
    have hmeas : AEStronglyMeasurable (fun ω ↦ ∫ gh, g ω gh ∂μ') μ :=
      hg_cont.aestronglyMeasurable.integral_prod_right'
    have hint_gh : Integrable
        (fun gh : EuclideanSpace ℝ (Fin d') × EuclideanSpace ℝ (Fin n') ↦ ‖gh.1‖ * ‖gh.2‖)
        μ' := by
      dsimp only [μ']; rw [stdGaussianPair_def]
      exact IsGaussian.integrable_id.norm.mul_prod IsGaussian.integrable_id.norm
    rw [show (fun ω ↦ absBilinearGaussianWidth (T.image (Φ ω))) =
        fun ω ↦ ∫ gh, g ω gh ∂μ' by
      ext ω
      simp_rw [absBilinearGaussianWidth_of_nonempty (hT.image (Φ ω)), Finset.sup'_image]; rfl]
    refine (hB_int.const_mul (∫ gh : EuclideanSpace ℝ (Fin d') × EuclideanSpace ℝ (Fin n'),
      ‖gh.1‖ * ‖gh.2‖ ∂μ')).mono' hmeas (ae_of_all _ fun ω ↦ ?_)
    have hg_nn : 0 ≤ ∫ gh, g ω gh ∂μ' :=
      integral_nonneg fun gh ↦ (abs_nonneg _).trans
        (Finset.le_sup' (fun A ↦ |bilinearForm (Φ ω A) gh.1 gh.2|) hT.choose_spec)
    rw [Real.norm_of_nonneg hg_nn]
    have hint_lhs : Integrable (g ω) μ' :=
      (integrable_sup'_abs_bilinearForm (hT.image (Φ ω))).congr
        (ae_of_all _ fun gh ↦ by simp [g, Finset.sup'_image])
    exact (integral_mono hint_lhs (hint_gh.const_mul (B ω)) fun gh ↦
      Finset.sup'_le hT _ fun A hA ↦ by
        have := (abs_bilinearForm_le (Φ ω A) gh.1 gh.2).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hB_bound ω A hA) (norm_nonneg _)) (norm_nonneg _))
        linarith [show B ω * ‖gh.1‖ * ‖gh.2‖ = B ω * (‖gh.1‖ * ‖gh.2‖) by ring]).trans_eq
      (by rw [integral_const_mul, mul_comm])
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]; simp

private lemma integral_absBilinearGaussianWidth_scaledGaussian_mul_le {k d n : ℕ} (hk : 1 ≤ k)
    (T : Finset (Matrix (Fin d) (Fin n) ℝ)) :
    ∫ G, absBilinearGaussianWidth (T.image (fun A ↦ scaledGaussianMatrix k d G * A))
        ∂(jlGaussianMatrixMeasure k d) ≤
      absBilinearGaussianWidth T := by
  by_cases hT : T.Nonempty
  · let μP := jlGaussianMatrixMeasure k d
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    let φ := fun (p : (Fin k → Fin d → ℝ) × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))) ↦
      T.sup' hT (fun A ↦ |bilinearForm (scaledGaussianMatrix k d p.1 * A) p.2.1 p.2.2|)
    let C : ℝ := T.sup' hT (fun A ↦ ‖A‖)
    have hφ_int : Integrable φ (μP.prod (stdGaussianPair k n)) := by
      rw [stdGaussianPair_def]
      refine (((integrable_norm_scaledGaussian hk).const_mul C).mul_prod
        ((IsGaussian.integrable_id.norm).mul_prod IsGaussian.integrable_id.norm)).mono'
        (Continuous.finset_sup'_apply
          (f := fun A (p : (Fin k → Fin d → ℝ) × (EuclideanSpace ℝ (Fin k) ×
            EuclideanSpace ℝ (Fin n))) ↦
            |bilinearForm (scaledGaussianMatrix k d p.1 * A) p.2.1 p.2.2|)
          hT fun A _ ↦ continuous_abs_bilinearForm
            ((continuous_scaledGaussianMatrix.matrix_mul continuous_const).comp continuous_fst)
            (continuous_fst.comp continuous_snd)
            (continuous_snd.comp continuous_snd)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_of_nonneg ((abs_nonneg _).trans
        (Finset.le_sup' (fun A ↦ |bilinearForm _ _ _|) hT.choose_spec))]
      refine Finset.sup'_le hT _ fun A hA ↦ ?_
      have hopA : ‖scaledGaussianMatrix k d p.1 * A‖ ≤ ‖scaledGaussianMatrix k d p.1‖ * C :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun B ↦ ‖B‖) hA) (norm_nonneg _))
      have := (abs_bilinearForm_le (scaledGaussianMatrix k d p.1 * A) p.2.1 p.2.2).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hopA (norm_nonneg _)) (norm_nonneg _))
      have heq_id : ‖scaledGaussianMatrix k d p.1‖ * C * ‖p.2.1‖ * ‖p.2.2‖ =
          C * ‖scaledGaussianMatrix k d p.1‖ * (‖id p.2.1‖ * ‖id p.2.2‖) := by
        dsimp only [id]; ring
      linarith
    simp_rw [absBilinearGaussianWidth_of_nonempty (hT.image _), Finset.sup'_image,
      Function.comp_apply]
    rw [← integral_prod φ hφ_int, integral_prod_symm φ hφ_int,
      absBilinearGaussianWidth_of_nonempty hT]
    simp_rw [show ∀ gh : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n),
        (∫ G, φ (G, gh) ∂μP) = (‖gh.1‖ / Real.sqrt (k : ℝ)) *
          ∫ g', T.sup' hT (fun A ↦ |bilinearForm A g' gh.2|)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) from fun gh ↦ by
      by_cases hg0 : gh.1 = 0
      · simp [φ, hg0]
      · have hg_pos : 0 < ‖gh.1‖ := norm_pos_iff.mpr hg0
        let u : EuclideanSpace ℝ (Fin k) := ‖gh.1‖⁻¹ • gh.1; have hu : ‖u‖ = 1 := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hg_pos.le, inv_mul_cancel₀ hg_pos.ne']
        simp_rw [show ∀ G : Fin k → Fin d → ℝ,
            φ (G, gh) = (‖gh.1‖ / Real.sqrt (k : ℝ)) *
              T.sup' hT (fun A ↦ |bilinearForm A ((Matrix.of G)ᵀ.toEuclideanLin u) gh.2|) from
          fun G ↦ by
            dsimp only [φ]
            rw [Finset.apply_sup'_eq_sup'_comp hT (g := ((‖gh.1‖ / Real.sqrt (k : ℝ)) * ·))
              (fun x y ↦ mul_max_of_nonneg x y (by positivity))]
            refine Finset.sup'_congr hT rfl fun A _ ↦ ?_; dsimp only [Function.comp_apply]
            have hvec : (scaledGaussianMatrix k d G)ᵀ.toEuclideanLin gh.1 =
                (‖gh.1‖ / Real.sqrt (k : ℝ)) • ((Matrix.of G)ᵀ.toEuclideanLin u) := by
              conv_lhs =>
                rw [show gh.1 = ‖gh.1‖ • u by simp [u, smul_smul, mul_inv_cancel₀ hg_pos.ne']]
              rw [scaledGaussianMatrix_def, Matrix.transpose_smul, map_smul Matrix.toEuclideanLin,
                LinearMap.smul_apply, map_smul, smul_smul, div_eq_inv_mul]; ring_nf
            rw [bilinearForm_mul_left, hvec, bilinearForm_smul_left, abs_mul,
              abs_of_nonneg (by positivity)]]
        rw [integral_const_mul]; congr 1
        exact (hasLaw_transpose_toEuclideanLin_of_norm_eq_one (d := d) hu).integral_comp
          (Continuous.finset_sup'_apply
            (f := fun A (g' : EuclideanSpace ℝ (Fin d)) ↦ |bilinearForm A g' gh.2|) hT fun A _ ↦
              continuous_abs_bilinearForm continuous_const continuous_id
                continuous_const).aestronglyMeasurable]
    rw [stdGaussianPair_def,
      integral_prod (f := fun y : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) ↦
        (‖y.1‖ / Real.sqrt (k : ℝ)) *
          ∫ g', T.sup' hT (fun A ↦ |bilinearForm A g' y.2|)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d))))
        ((IsGaussian.integrable_id.norm.div_const (Real.sqrt (k : ℝ))).mul_prod
          (integrable_sup'_abs_bilinearForm hT).integral_prod_right)]
    dsimp only; simp_rw [integral_const_mul]
    rw [integral_mul_const, stdGaussianPair_def,
      integral_prod_symm
        (f := fun gh : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) ↦
          T.sup' hT (fun A ↦ |bilinearForm A gh.1 gh.2|))
        (by rw [← stdGaussianPair_def]; exact integrable_sup'_abs_bilinearForm hT)]
    dsimp only
    have hnorm_le : (∫ g : EuclideanSpace ℝ (Fin k), ‖g‖ / Real.sqrt (k : ℝ)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin k)))) ≤ 1 := by
      rw [integral_div, div_le_one (Real.sqrt_pos.mpr hk_pos)]
      have hfrob1 : Matrix.matrixFrobNorm (1 : Matrix (Fin k) (Fin k) ℝ) = Real.sqrt (k : ℝ) := by
        rw [Matrix.matrixFrobNorm_def]; congr 1; simp [Matrix.one_apply]
      simpa [hfrob1] using integral_norm_toEuclideanLin_le_frobNorm (1 : Matrix (Fin k) (Fin k) ℝ)
    exact mul_le_of_le_one_left (integral_nonneg fun y ↦ integral_nonneg fun g' ↦
      (abs_nonneg _).trans (Finset.le_sup' (fun A ↦ |bilinearForm A g' y|) hT.choose_spec)) hnorm_le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]; simp

private lemma integral_absBilinearGaussianWidth_mul_scaledGaussian_le {k d n : ℕ} (hk : 1 ≤ k)
    (T : Finset (Matrix (Fin d) (Fin n) ℝ)) :
    ∫ Q, absBilinearGaussianWidth (T.image (fun A ↦ A * rightScaledGaussianMatrix n k Q))
        ∂(jlGaussianMatrixMeasure n k) ≤
      absBilinearGaussianWidth T := by
  simp_rw [show ∀ Q : Fin n → Fin k → ℝ,
      absBilinearGaussianWidth (T.image (fun A ↦ A * rightScaledGaussianMatrix n k Q)) =
        absBilinearGaussianWidth ((T.image Matrix.transpose).image
          (fun B ↦ scaledGaussianMatrix k n (transposeMeasurableEquiv n k Q) * B)) from fun Q ↦ by
    rw [← absBilinearGaussianWidth_image_transpose
      (T.image (fun A ↦ A * rightScaledGaussianMatrix n k Q)),
      Finset.image_image, Finset.image_image]
    refine congrArg absBilinearGaussianWidth (Finset.image_congr fun A _ ↦ ?_)
    simp only [Function.comp_apply, Matrix.transpose_mul, Matrix.transpose_smul]; rfl]
  rw [(measurePreserving_transpose_jlGaussian n k).integral_comp
    (g := fun G ↦ absBilinearGaussianWidth
      ((T.image Matrix.transpose).image (fun B ↦ scaledGaussianMatrix k n G * B)))
    (transposeMeasurableEquiv n k).measurableEmbedding]
  exact (integral_absBilinearGaussianWidth_scaledGaussian_mul_le hk
    (T.image Matrix.transpose)).trans_eq (absBilinearGaussianWidth_image_transpose T)

private lemma integrable_absBilinearGaussianWidth_scaledGaussian_mul {k d n : ℕ} (hk : 1 ≤ k)
    (T : Finset (Matrix (Fin d) (Fin n) ℝ)) :
    Integrable (fun G : Fin k → Fin d → ℝ ↦
      absBilinearGaussianWidth (T.image (fun A ↦ scaledGaussianMatrix k d G * A)))
      (jlGaussianMatrixMeasure k d) := by
  by_cases hT : T.Nonempty
  · exact integrable_absBilinearGaussianWidth_image T (fun G A ↦ scaledGaussianMatrix k d G * A)
      (fun _ ↦ continuous_scaledGaussianMatrix.matrix_mul continuous_const)
      ((integrable_norm_scaledGaussian hk).const_mul (T.sup' hT fun A ↦ ‖A‖))
      fun G A hA ↦ ((Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun B ↦ ‖B‖) hA) (norm_nonneg _))).trans_eq
        (mul_comm _ _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]; simp

private lemma integrable_absBilinearGaussianWidth_mul_scaledGaussian {k d n : ℕ} (hk : 1 ≤ k)
    (T : Finset (Matrix (Fin d) (Fin n) ℝ)) :
    Integrable (fun Q : Fin n → Fin k → ℝ ↦
      absBilinearGaussianWidth (T.image (fun A ↦ A * rightScaledGaussianMatrix n k Q)))
      (jlGaussianMatrixMeasure n k) := by
  by_cases hT : T.Nonempty
  · exact integrable_absBilinearGaussianWidth_image T
      (fun Q A ↦ A * rightScaledGaussianMatrix n k Q)
      (fun _ ↦ continuous_const.matrix_mul continuous_rightScaledGaussianMatrix)
      ((integrable_norm_rightScaledGaussian hk).const_mul (T.sup' hT fun A ↦ ‖A‖))
      fun Q A hA ↦ (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Finset.le_sup' (fun B ↦ ‖B‖) hA) (norm_nonneg _))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]; simp

private lemma norm_commonBlockCompression_le {k d n : ℕ}
    (P : Matrix (Fin k) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin k) ℝ)
    (M : Matrix (Fin d) (Fin n) ℝ) :
    ‖commonBlockCompression P Q M‖ ≤ ‖P * M * Q‖ + ‖P * M‖ + ‖M * Q‖ := by
  have hop_apply : ∀ {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℝ) (v : EuclideanSpace ℝ (Fin q)),
      ‖X.toEuclideanLin v‖ ≤ ‖X‖ * ‖v‖ := fun X v ↦ by
    have h1 := ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) X).le_opNorm v
    rwa [← Matrix.l2_opNorm_def] at h1
  rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  let h₁ : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun r ↦ h (finSumFinEquiv (Sum.inl r))
  let h₂ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun r ↦ h (finSumFinEquiv (Sum.inr r))
  have hh_split : ‖h₁‖ ^ 2 + ‖h₂‖ ^ 2 = ‖h‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  have hh₁ : ‖h₁‖ ≤ ‖h‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖h₂‖])
  have hh₂ : ‖h₂‖ ≤ ‖h‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖h₁‖])
  have hsq : ‖(commonBlockCompression P Q M).toEuclideanLin h‖ ^ 2 ≤
      ((‖P * M * Q‖ + ‖P * M‖ + ‖M * Q‖) * ‖h‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    have htop : ∑ r : Fin k, ((commonBlockCompression P Q M).toEuclideanLin h
        (finSumFinEquiv (Sum.inl r))) ^ 2 =
        ‖(P * M * Q).toEuclideanLin h₁ + (P * M).toEuclideanLin h₂‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; refine Finset.sum_congr rfl fun r _ ↦ congrArg (· ^ 2) ?_
      simp [commonBlockCompression_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type,
        Matrix.mul_assoc, h₁, h₂]
    have hbot : ∑ r : Fin d, ((commonBlockCompression P Q M).toEuclideanLin h
        (finSumFinEquiv (Sum.inr r))) ^ 2 = ‖(M * Q).toEuclideanLin h₁‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; refine Finset.sum_congr rfl fun r _ ↦ congrArg (· ^ 2) ?_
      simp [commonBlockCompression_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type, h₁]
    have hb1 : ‖(P * M * Q).toEuclideanLin h₁ + (P * M).toEuclideanLin h₂‖ ≤
        (‖P * M * Q‖ + ‖P * M‖) * ‖h‖ := by
      have := (norm_add_le _ _).trans (add_le_add (hop_apply (P * M * Q) h₁) (hop_apply (P * M) h₂))
      nlinarith [norm_nonneg (P * M * Q), norm_nonneg (P * M)]
    have hb2 : ‖(M * Q).toEuclideanLin h₁‖ ≤ ‖M * Q‖ * ‖h‖ :=
      (hop_apply (M * Q) h₁).trans (mul_le_mul_of_nonneg_left hh₁ (norm_nonneg _))
    rw [htop, hbot]
    nlinarith [norm_nonneg ((P * M * Q).toEuclideanLin h₁ + (P * M).toEuclideanLin h₂),
      norm_nonneg ((M * Q).toEuclideanLin h₁), norm_nonneg h,
      norm_nonneg (P * M * Q), norm_nonneg (P * M), norm_nonneg (M * Q)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma integrable_absBilinearGaussianWidth_commonBlockCompression {k d n : ℕ}
    (hk : 1 ≤ k) (T : Finset (Matrix (Fin d) (Fin n) ℝ)) :
    Integrable (fun PQ : (Fin k → Fin d → ℝ) × (Fin n → Fin k → ℝ) ↦
      absBilinearGaussianWidth (T.image (commonBlockCompression
        (scaledGaussianMatrix k d PQ.1) (rightScaledGaussianMatrix n k PQ.2))))
      ((jlGaussianMatrixMeasure k d).prod (jlGaussianMatrixMeasure n k)) := by
  by_cases hT : T.Nonempty
  · let μP := jlGaussianMatrixMeasure k d
    let μQ := jlGaussianMatrixMeasure n k
    let C : ℝ := T.sup' hT (fun A ↦ ‖A‖)
    let P_fn : (Fin k → Fin d → ℝ) × (Fin n → Fin k → ℝ) → Matrix (Fin k) (Fin d) ℝ :=
      fun PQ ↦ scaledGaussianMatrix k d PQ.1
    let Q_fn : (Fin k → Fin d → ℝ) × (Fin n → Fin k → ℝ) → Matrix (Fin n) (Fin k) ℝ :=
      fun PQ ↦ rightScaledGaussianMatrix n k PQ.2
    have hP_c : Continuous P_fn := continuous_scaledGaussianMatrix.comp continuous_fst
    have hQ_c : Continuous Q_fn := continuous_rightScaledGaussianMatrix.comp continuous_snd
    let B : (Fin k → Fin d → ℝ) × (Fin n → Fin k → ℝ) → ℝ := fun PQ ↦
      C * (‖P_fn PQ‖ * ‖Q_fn PQ‖ + (‖P_fn PQ‖ + ‖Q_fn PQ‖))
    have hB_int : Integrable B (μP.prod μQ) :=
      (((integrable_norm_scaledGaussian hk).mul_prod (integrable_norm_rightScaledGaussian hk)).add
        (((integrable_norm_scaledGaussian hk).comp_fst μQ).add
          ((integrable_norm_rightScaledGaussian hk).comp_snd μP))).const_mul C
    refine integrable_absBilinearGaussianWidth_image T
      (fun PQ A ↦ commonBlockCompression (P_fn PQ) (Q_fn PQ) A)
      (fun A ↦ continuous_commonBlockCompression_param hP_c hQ_c A) hB_int fun PQ A hA ↦ ?_
    have hA_le : ‖A‖ ≤ C := Finset.le_sup' (fun X ↦ ‖X‖) hA
    have h3 := l2_opNorm_mul3 (P_fn PQ) A (Q_fn PQ)
    have hsum := (norm_commonBlockCompression_le (P_fn PQ) (Q_fn PQ) A).trans
      (add_le_add (add_le_add h3 (Matrix.l2_opNorm_mul _ _)) (Matrix.l2_opNorm_mul _ _))
    have hC : ‖P_fn PQ‖ * ‖A‖ * ‖Q_fn PQ‖ + ‖P_fn PQ‖ * ‖A‖ + ‖A‖ * ‖Q_fn PQ‖ ≤ B PQ := by
      dsimp only [B]
      nlinarith [norm_nonneg (P_fn PQ), norm_nonneg (Q_fn PQ), norm_nonneg A,
        mul_nonneg (norm_nonneg (P_fn PQ)) (norm_nonneg (Q_fn PQ)), hA_le]
    exact hsum.trans hC
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]; simp

/-- Expectation bound on the bilinear Gaussian width of the
compressed matrix family under independent scaled Gaussian matrices `P` and `Q`. -/
theorem integral_absBilinearGaussianWidth_commonBlockCompression_le {k d n : ℕ} (hk : 1 ≤ k)
    (T : Finset (Matrix (Fin d) (Fin n) ℝ)) :
    ∫ PQ : (Fin k → Fin d → ℝ) × (Fin n → Fin k → ℝ),
      absBilinearGaussianWidth (T.image (commonBlockCompression
        (scaledGaussianMatrix k d PQ.1) ((1 / Real.sqrt (k : ℝ)) • Matrix.of PQ.2)))
        ∂((jlGaussianMatrixMeasure k d).prod (jlGaussianMatrixMeasure n k)) ≤
      3 * absBilinearGaussianWidth T := by
  by_cases hT : T.Nonempty
  · let μP := jlGaussianMatrixMeasure k d; let μQ := jlGaussianMatrixMeasure n k
    let ΨPQ := fun (PQ : (Fin k → Fin d → ℝ) × (Fin n → Fin k → ℝ))
      (A : Matrix (Fin d) (Fin n) ℝ) ↦
      scaledGaussianMatrix k d PQ.1 * A * rightScaledGaussianMatrix n k PQ.2
    let fP := fun G ↦ absBilinearGaussianWidth (T.image (fun A ↦ scaledGaussianMatrix k d G * A))
    let fQ := fun Q ↦
      absBilinearGaussianWidth (T.image (fun A ↦ A * rightScaledGaussianMatrix n k Q))
    let fPQ := fun PQ ↦ absBilinearGaussianWidth (T.image (ΨPQ PQ))
    let fΦ := fun PQ : (Fin k → Fin d → ℝ) × (Fin n → Fin k → ℝ) ↦
      absBilinearGaussianWidth (T.image (commonBlockCompression
        (scaledGaussianMatrix k d PQ.1) (rightScaledGaussianMatrix n k PQ.2)))
    let C : ℝ := T.sup' hT (fun A ↦ ‖A‖)
    have hint_P := integrable_absBilinearGaussianWidth_scaledGaussian_mul hk T
    have hint_Q := integrable_absBilinearGaussianWidth_mul_scaledGaussian hk T
    have hint_PQ : Integrable fPQ (μP.prod μQ) := integrable_absBilinearGaussianWidth_image T ΨPQ
      (fun _ ↦ ((continuous_scaledGaussianMatrix.comp continuous_fst).matrix_mul
        continuous_const).matrix_mul (continuous_rightScaledGaussianMatrix.comp continuous_snd))
      (((integrable_norm_scaledGaussian hk).mul_prod (integrable_norm_rightScaledGaussian hk))
        |>.const_mul C)
      fun PQ A hA ↦ by
        have : ‖A‖ ≤ C := Finset.le_sup' (fun B ↦ ‖B‖) hA
        dsimp only [ΨPQ]
        have := l2_opNorm_mul3 (scaledGaussianMatrix k d PQ.1) A
          (rightScaledGaussianMatrix n k PQ.2)
        nlinarith [norm_nonneg (scaledGaussianMatrix k d PQ.1),
          norm_nonneg (rightScaledGaussianMatrix n k PQ.2), norm_nonneg A,
          mul_nonneg (norm_nonneg (scaledGaussianMatrix k d PQ.1))
            (norm_nonneg (rightScaledGaussianMatrix n k PQ.2))]
    have hPQ_le : ∫ PQ, fPQ PQ ∂(μP.prod μQ) ≤ absBilinearGaussianWidth T := by
      rw [integral_prod fPQ hint_PQ]
      calc ∫ G, (∫ Q, fPQ (G, Q) ∂μQ) ∂μP
          ≤ ∫ G, fP G ∂μP := integral_mono hint_PQ.integral_prod_left hint_P fun G ↦ by
            dsimp only
            rw [show (fun Q ↦ fPQ (G, Q)) = fun Q ↦
                absBilinearGaussianWidth ((T.image (fun A ↦ scaledGaussianMatrix k d G * A)).image
                  (fun B ↦ B * rightScaledGaussianMatrix n k Q)) from
              funext fun Q ↦ by dsimp only [fPQ, ΨPQ]; rw [Finset.image_image]; congr 1]
            exact integral_absBilinearGaussianWidth_mul_scaledGaussian_le hk _
        _ ≤ absBilinearGaussianWidth T :=
            integral_absBilinearGaussianWidth_scaledGaussian_mul_le hk T
    calc ∫ PQ, fΦ PQ ∂(μP.prod μQ)
        ≤ ∫ PQ, (fPQ PQ + fP PQ.1 + fQ PQ.2) ∂(μP.prod μQ) :=
          integral_mono (integrable_absBilinearGaussianWidth_commonBlockCompression hk T)
            ((hint_PQ.add (hint_P.comp_fst μQ)).add (hint_Q.comp_snd μP))
            (fun PQ ↦ absBilinearGaussianWidth_commonBlockCompression_le _ _ T)
      _ = (∫ PQ, fPQ PQ ∂(μP.prod μQ)) + (∫ G, fP G ∂μP) + (∫ Q, fQ Q ∂μQ) := by
          rw [integral_add3 _ hint_PQ (hint_P.comp_fst μQ) (hint_Q.comp_snd μP),
            integral_fun_fst fP, integral_fun_snd fQ, probReal_univ, probReal_univ,
            one_smul, one_smul]
      _ ≤ absBilinearGaussianWidth T + absBilinearGaussianWidth T + absBilinearGaussianWidth T :=
          add_le_add
            (add_le_add hPQ_le (integral_absBilinearGaussianWidth_scaledGaussian_mul_le hk T))
            (integral_absBilinearGaussianWidth_mul_scaledGaussian_le hk T)
      _ = 3 * absBilinearGaussianWidth T := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]; simp

private lemma exists_maximal_separated_finset {α : Type*} [PseudoMetricSpace α]
    (S : Finset α) {t : ℝ} (ht : 0 < t) :
    ∃ U ⊆ S,
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → t ≤ dist x y) ∧ (∀ z ∈ S, ∃ u ∈ U, dist z u < t) := by
  classical
  obtain ⟨U, hU_mem, hU_max⟩ := Finset.exists_max_image
    (S.powerset.filter fun U ↦ ∀ x ∈ U, ∀ y ∈ U, x ≠ y → t ≤ dist x y) Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset S, by simp⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hU_mem
  refine ⟨U, hU_mem.1, hU_mem.2, fun z hz ↦ ?_⟩; by_contra hno; push Not at hno
  have hzU : z ∉ U := fun hz' ↦ by linarith [hno z hz', dist_self z]
  have hcard := hU_max (insert z U) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset hz hU_mem.1), fun x hx y hy hxy ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hxU <;>
        rcases Finset.mem_insert.mp hy with rfl | hyU
      · exact absurd rfl hxy
      · exact hno y hyU
      · rw [dist_comm]; exact hno x hxU
      · exact hU_mem.2 x hxU y hyU hxy⟩)
  rw [Finset.card_insert_of_notMem hzU] at hcard; omega

private lemma bestRankApprox_truncation_bounds {d n : ℕ} {a L H τ : ℝ}
    (hH : 0 ≤ H) (hτ : 0 < τ) (M : Matrix (Fin d) (Fin n) ℝ)
    (hop : ‖M‖ ≤ L * a) (hfrob : Matrix.matrixFrobNorm M ≤ H) :
    let r := ⌊H ^ 2 / τ ^ 2⌋₊
    let B := Matrix.bestRankApprox r M
    let E := M - B
    Module.finrank ℝ (LinearMap.range B.toEuclideanLin) ≤ r ∧
    Module.finrank ℝ (LinearMap.range Bᵀ.toEuclideanLin) ≤ r ∧
    ‖B‖ ≤ 2 * L * a ∧
    Matrix.matrixFrobNorm E ≤ H ∧
    ‖E‖ ≤ τ := by
  intro r B E; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.rank_eq_finrank_range_toEuclideanLin]; exact Matrix.rank_bestRankApprox_le r M
  · rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, Matrix.rank_transpose]
    exact Matrix.rank_bestRankApprox_le r M
  · have h1 := Matrix.l2_opNorm_bestRankApprox_sub_le M (r := r) (X := 0) (by simp)
    rw [zero_sub, norm_neg] at h1
    have h2 := norm_add_le (B - M) M; rw [sub_add_cancel] at h2; linarith
  · have h1 := Matrix.matrixFrobNorm_bestRankApprox_sub_le M (r := r) (X := 0) (by simp)
    rw [zero_sub, Matrix.matrixFrobNorm_neg] at h1
    rw [show Matrix.matrixFrobNorm E = Matrix.matrixFrobNorm (B - M) by
      dsimp only [E]; rw [← neg_sub B M, Matrix.matrixFrobNorm_neg]]
    exact h1.trans hfrob
  · by_cases hr0 : r = 0
    · have : H ≤ τ := (sq_le_sq₀ hH hτ.le).mp
        ((div_lt_one (sq_pos_of_pos hτ)).mp (Nat.floor_eq_zero.mp hr0)).le
      rw [show E = M by simp [E, B, hr0]]
      exact (Matrix.l2_opNorm_le_matrixFrobNorm M).trans (by linarith)
    · by_cases hr_big : min d n ≤ r
      · have hrk : M.rank ≤ r := by
          rcases min_le_iff.mp hr_big with hd | hn
          · exact (M.rank_le_card_height.trans (by simp)).trans hd
          · exact (M.rank_le_card_width.trans (by simp)).trans hn
        rw [show E = 0 by simp [E, B, Matrix.bestRankApprox_eq_self_of_rank_le hrk], norm_zero]
        exact hτ.le
      · push Not at hr_big
        have hdiff : ‖E‖ = M.toEuclideanLin.singularValues r := by
          dsimp only [E]; rw [← neg_sub B M, norm_neg, Matrix.l2_opNorm_bestRankApprox_sub]
        let N := min (Fintype.card (Fin n)) (Fintype.card (Fin d))
        have hr_lt_N : r < N := by
          dsimp only [N]; simp only [Fintype.card_fin, min_comm]; exact hr_big
        let S : Finset (Fin N) := (Finset.range (r + 1)).attach.image fun x ↦
          ⟨x.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp x.2)) hr_lt_N⟩
        have hanti : ((r : ℝ) + 1) * (M.toEuclideanLin.singularValues r) ^ 2 ≤
            Matrix.matrixFrobNorm M ^ 2 := by
          calc ((r : ℝ) + 1) * (M.toEuclideanLin.singularValues r) ^ 2
              = ∑ _j ∈ S, (M.toEuclideanLin.singularValues r) ^ 2 := by
                  simp [S, Finset.card_image_of_injective _ fun a b h ↦ Subtype.ext (Fin.mk.inj h)]
            _ ≤ ∑ j ∈ S, (M.toEuclideanLin.singularValues (j : ℕ)) ^ 2 :=
                  Finset.sum_le_sum fun j hj ↦ pow_le_pow_left₀
                    (LinearMap.singularValues_nonneg _ _)
                    (LinearMap.singularValues_antitone _ (by
                      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hj
                      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp x.2))) 2
            _ ≤ ∑ j : Fin N, (M.toEuclideanLin.singularValues (j : ℕ)) ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    fun _ _ _ ↦ sq_nonneg _
            _ = Matrix.matrixFrobNorm M ^ 2 := by
                  simpa [N] using (Matrix.matrixFrobNorm_bestRankApprox_sub_sq 0 M).symm
        have := (div_lt_iff₀ (sq_pos_of_pos hτ)).mp (Nat.lt_floor_add_one (H ^ 2 / τ ^ 2))
        have := pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _) hfrob 2; rw [hdiff]
        exact (sq_le_sq₀ (LinearMap.singularValues_nonneg _ _) hτ.le).mp (by nlinarith)

private lemma exists_good_block_pair {m d n k r : ℕ} (hm : 1 ≤ m) (hk1 : 1 ≤ k)
    (hk_emb : 900 * (r + 1) ≤ k) {a H τ : ℝ} (ha : 0 < a)
    (htail_k : 28 * H / Real.sqrt (k : ℝ) ≤ a / 128000) (h24τ : 24 * τ ≤ a / 128000)
    (A B E : Fin m → Matrix (Fin d) (Fin n) ℝ)
    (hB_rank : ∀ i, Module.finrank ℝ (LinearMap.range (B i).toEuclideanLin) ≤ r)
    (hBt_rank : ∀ i, Module.finrank ℝ (LinearMap.range (B i)ᵀ.toEuclideanLin) ≤ r)
    (hE_frob : ∀ i, Matrix.matrixFrobNorm (E i) ≤ H) (hE_op : ∀ i, ‖E i‖ ≤ τ) :
    ∃ (P : Matrix (Fin k) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin k) ℝ) (Good : Finset (Fin m)),
      (m : ℝ) / 2 ≤ (Good.card : ℝ) ∧
      absBilinearGaussianWidth ((Finset.univ.image A).image (commonBlockCompression P Q)) ≤
        12 * absBilinearGaussianWidth (Finset.univ.image A) ∧
      ∀ i ∈ Good,
        (∀ v ∈ LinearMap.range (B i).toEuclideanLin,
          (1 / 2 : ℝ) * ‖v‖ ≤ ‖P.toEuclideanLin v‖ ∧ ‖P.toEuclideanLin v‖ ≤ 2 * ‖v‖) ∧
        (∀ u ∈ LinearMap.range (B i)ᵀ.toEuclideanLin,
          (1 / 2 : ℝ) * ‖u‖ ≤ ‖Qᵀ.toEuclideanLin u‖ ∧ ‖Qᵀ.toEuclideanLin u‖ ≤ 2 * ‖u‖) ∧
        ‖P * E i‖ + ‖E i * Q‖ + ‖P * E i * Q‖ < (1 / 128 : ℝ) * a := by
  classical
  let μP := jlGaussianMatrixMeasure k d; let μQ := jlGaussianMatrixMeasure n k
  let μ := μP.prod μQ; let Pmat := scaledGaussianMatrix k d
  let Qmat := rightScaledGaussianMatrix n k
  let swapQ := transposeMeasurableEquiv n k
  have hswap_mp := measurePreserving_transpose_jlGaussian n k
  have hQ_lin : ∀ Q, (Qmat Q)ᵀ.toEuclideanLin = gaussianProjectionLinearMap (swapQ Q) := fun Q ↦ by
    ext u c; rw [← scaledGaussianMatrix_toEuclideanLin]
    simp [Qmat, swapQ, scaledGaussianMatrix_apply, transposeMeasurableEquiv_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Function.swap,
      Pi.smul_apply, smul_eq_mul, mul_assoc]
  let Bad1 : Fin m → Set ((Fin k → Fin d → ℝ) × (Fin n → Fin k → ℝ)) :=
    fun i ↦ Prod.fst ⁻¹' {G : Fin k → Fin d → ℝ |
      ∀ v ∈ LinearMap.range (B i).toEuclideanLin,
        (1 / 2 : ℝ) * ‖v‖ ≤ ‖gaussianProjectionLinearMap G v‖ ∧
          ‖gaussianProjectionLinearMap G v‖ ≤ 2 * ‖v‖}ᶜ
  let Bad2 : Fin m → Set ((Fin k → Fin d → ℝ) × (Fin n → Fin k → ℝ)) :=
    fun i ↦ Prod.snd ⁻¹' (swapQ ⁻¹' {G | ∀ u ∈ LinearMap.range (B i)ᵀ.toEuclideanLin,
      (1 / 2 : ℝ) * ‖u‖ ≤ ‖gaussianProjectionLinearMap G u‖ ∧
        ‖gaussianProjectionLinearMap G u‖ ≤ 2 * ‖u‖}ᶜ)
  let tailSum := fun i (PQ : (Fin k → Fin d → ℝ) × (Fin n → Fin k → ℝ)) ↦
    ‖Pmat PQ.1 * E i‖ + ‖E i * Qmat PQ.2‖ + ‖Pmat PQ.1 * E i * Qmat PQ.2‖
  let Bad3 := fun i ↦ {PQ | (1 / 128 : ℝ) * a ≤ tailSum i PQ}
  let Bad := fun i ↦ Bad1 i ∪ Bad2 i ∪ Bad3 i
  have hBad1_le : ∀ i, μ.real (Bad1 i) ≤ 1 / 1000 := fun i ↦ by
    rw [Measure.real_def,
      ← Measure.map_apply measurable_fst (measurableSet_subspace_embedding _).compl,
      Measure.map_fst_prod, measure_univ, one_smul, ← Measure.real_def]
    exact (measureReal_bad_subspace_embedding_le (d := d) hk1 _ (hB_rank i)).trans
      (two_mul_33_pow_mul_exp_le hk_emb)
  have hBad2_le : ∀ i, μ.real (Bad2 i) ≤ 1 / 1000 := fun i ↦ by
    have hS₂ :=
      (measurableSet_subspace_embedding (k := k) (LinearMap.range (B i)ᵀ.toEuclideanLin)).compl
    rw [Measure.real_def, ← Measure.map_apply measurable_snd (hS₂.preimage hswap_mp.measurable),
      Measure.map_snd_prod, measure_univ, one_smul, ← Measure.map_apply hswap_mp.measurable hS₂,
      hswap_mp.map_eq, ← Measure.real_def]
    exact (measureReal_bad_subspace_embedding_le (d := n) hk1 _ (hBt_rank i)).trans
      (two_mul_33_pow_mul_exp_le hk_emb)
  have hBad3_le : ∀ i, μ.real (Bad3 i) ≤ 2 / 1000 := fun i ↦ by
    have hint1 := (integrable_opNorm_scaledGaussian_mul hk1 (E i)).comp_fst μQ
    have hint2 := (integrable_mul_scaledGaussian hk1 (E i)).comp_snd μP
    have hint3 := integrable_opNorm_scaledGaussian_mul_scaledGaussian (k := k) hk1 (E i)
    have hmean_le : ∫ PQ, tailSum i PQ ∂μ ≤ (2 / 1000 : ℝ) * ((1 / 128 : ℝ) * a) := by
      dsimp only [tailSum, μ]
      rw [integral_add3 _ hint1 hint2 hint3, integral_fun_fst (fun P ↦ ‖Pmat P * E i‖),
        integral_fun_snd (fun Q ↦ ‖E i * Qmat Q‖), probReal_univ, probReal_univ, one_smul, one_smul]
      have := integral_opNorm_scaledGaussian_mul_le hk1 d n (E i)
      have := integral_opNorm_mul_scaledGaussian_le hk1 d n (E i)
      have := integral_opNorm_scaledGaussian_mul_mul_scaledGaussian_le hk1 (E i)
      have := div_le_div_of_nonneg_right (hE_frob i) (Real.sqrt_nonneg (k : ℝ))
      have := div_nonneg (Matrix.matrixFrobNorm_nonneg (E i)) (Real.sqrt_nonneg (k : ℝ))
      have := hE_op i; have := norm_nonneg (E i)
      have := (mul_div_assoc 28 H (Real.sqrt (k : ℝ))).symm
      linarith
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun PQ ↦ add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
      ((hint1.add hint2).add hint3) ((1 / 128 : ℝ) * a)
    change ((1 / 128 : ℝ) * a) * μ.real (Bad3 i) ≤ ∫ PQ, tailSum i PQ ∂μ at hmarkov
    nlinarith [show (0 : ℝ) < (1 / 128 : ℝ) * a by positivity]
  have hBad_meas : ∀ i, MeasurableSet (Bad i) := fun i ↦ by
    have hP_c : Continuous (fun PQ : (Fin k → Fin d → ℝ) × (Fin n → Fin k → ℝ) ↦
        scaledGaussianMatrix k d PQ.1) :=
      continuous_scaledGaussianMatrix.comp continuous_fst
    have hQ_c : Continuous (fun PQ : (Fin k → Fin d → ℝ) × (Fin n → Fin k → ℝ) ↦
        rightScaledGaussianMatrix n k PQ.2) :=
      continuous_rightScaledGaussianMatrix.comp continuous_snd
    have hm1 : MeasurableSet (Bad1 i) :=
      (measurableSet_subspace_embedding (k := k)
        (LinearMap.range (B i).toEuclideanLin)).compl.preimage measurable_fst
    have hm2 : MeasurableSet (Bad2 i) :=
      ((measurableSet_subspace_embedding (k := k)
        (LinearMap.range (B i)ᵀ.toEuclideanLin)).compl.preimage hswap_mp.measurable).preimage
        measurable_snd
    have hm3 : MeasurableSet (Bad3 i) := by
      let toCLM := fun {a b : ℕ} ↦
        LinearMap.continuous_of_finiteDimensional
          (((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) :
            Matrix (Fin a) (Fin b) ℝ ≃ₗ[ℝ]
              EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin a)).toLinearMap)
      convert (isClosed_le (continuous_const (y := (1 / 128 : ℝ) * a))
        ((((toCLM.comp (hP_c.matrix_mul (continuous_const (y := E i)))).norm).add
          ((toCLM.comp ((continuous_const (y := E i)).matrix_mul hQ_c)).norm)).add
          ((toCLM.comp
            ((hP_c.matrix_mul (continuous_const (y := E i))).matrix_mul hQ_c)).norm))).measurableSet
      simp [tailSum, Pmat, Qmat, Matrix.l2_opNorm_def]
    exact (hm1.union hm2).union hm3
  let badCount := fun PQ : (Fin k → Fin d → ℝ) × (Fin n → Fin k → ℝ) ↦
    ∑ i : Fin m, (Bad i).indicator (fun _ ↦ (1 : ℝ)) PQ
  have hcount_mean : ∫ PQ, badCount PQ ∂μ ≤ (4 / 1000 : ℝ) * (m : ℝ) := by
    rw [integral_finsetSum _ fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hBad_meas i)]
    simp_rw [integral_indicator_const (1 : ℝ) (hBad_meas _), smul_eq_mul, mul_one]
    calc ∑ i : Fin m, μ.real (Bad i)
        ≤ ∑ _i : Fin m, (4 / 1000 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have := hBad1_le i; have := hBad2_le i; have := hBad3_le i
            have := measureReal_union_le (μ := μ) (Bad1 i ∪ Bad2 i) (Bad3 i)
            have := measureReal_union_le (μ := μ) (Bad1 i) (Bad2 i); linarith
      _ = (4 / 1000 : ℝ) * (m : ℝ) := by simp [mul_comm]
  let BadEvent1 := {PQ | (m : ℝ) / 2 ≤ badCount PQ}
  have hBE1 : μ.real BadEvent1 ≤ 8 / 1000 := by
    have := mul_meas_ge_le_integral_of_nonneg (f := badCount) (ae_of_all _ fun PQ ↦
      Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) PQ)
      (integrable_finsetSum (Finset.univ : Finset (Fin m)) fun i _ ↦
        ((integrable_const (1 : ℝ) : Integrable _ μ).indicator (hBad_meas i))) ((m : ℝ) / 2)
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm; nlinarith
  let T := Finset.univ.image A; let WΦ := fun PQ : (Fin k → Fin d → ℝ) × (Fin n → Fin k → ℝ) ↦
    absBilinearGaussianWidth (T.image (commonBlockCompression (Pmat PQ.1) (Qmat PQ.2)))
  let BadEvent2 := {PQ | 12 * absBilinearGaussianWidth T < WΦ PQ}
  have hBE2 : μ.real BadEvent2 ≤ 1 / 4 := by
    have hW_int := integral_absBilinearGaussianWidth_commonBlockCompression_le hk1 T
    have hW_intble := integrable_absBilinearGaussianWidth_commonBlockCompression hk1 T
    by_cases hWT0 : absBilinearGaussianWidth T = 0
    · have hae0 : WΦ =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun _ ↦ absBilinearGaussianWidth_nonneg _) hW_intble).mp
        (le_antisymm (hW_int.trans_eq (by simp [hWT0]))
          (integral_nonneg fun _ ↦ absBilinearGaussianWidth_nonneg _))
      have hnull : μ BadEvent2 = 0 := measure_mono_null (fun PQ (hPQ : _ < WΦ PQ) ↦ by
        simp [hWT0] at hPQ ⊢; linarith) hae0
      simp [Measure.real_def, hnull]
    · have : 0 < absBilinearGaussianWidth T :=
        lt_of_le_of_ne (absBilinearGaussianWidth_nonneg T) (Ne.symm hWT0)
      have := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun _ ↦ absBilinearGaussianWidth_nonneg _) hW_intble
        (12 * absBilinearGaussianWidth T)
      exact (measureReal_mono (s₁ := BadEvent2)
        (s₂ := {PQ | 12 * absBilinearGaussianWidth T ≤ WΦ PQ})
        (fun _ (h : _ < _) ↦ le_of_lt h) (measure_ne_top μ _)).trans (by nlinarith)
  have hex_good : ∃ PQ, PQ ∉ BadEvent1 ∧ PQ ∉ BadEvent2 := by
    by_contra hall; push Not at hall
    have h1 : (1 : ℝ) ≤ 8 / 1000 + 1 / 4 := probReal_univ.symm.trans_le ((measureReal_mono
      (fun PQ _ ↦ if h1 : PQ ∈ BadEvent1 then Or.inl h1 else Or.inr (hall PQ h1))
      (measure_ne_top μ _)).trans ((measureReal_union_le _ _).trans (add_le_add hBE1 hBE2)))
    norm_num at h1
  obtain ⟨PQ, hPQ1, hPQ2⟩ := hex_good
  simp only [BadEvent1, BadEvent2, Set.mem_ofPred_eq, not_le, not_lt] at hPQ1 hPQ2
  let Good := Finset.univ.filter fun i ↦ PQ ∉ Bad i
  refine ⟨Pmat PQ.1, Qmat PQ.2, Good, ?_, hPQ2, fun i hi ↦ ?_⟩
  · have hsum_nat : Good.card + (Finset.univ.filter fun i ↦ PQ ∈ Bad i).card = m := by
      simpa [Good] using Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (Fin m)) (fun i ↦ PQ ∉ Bad i) (fun _ ↦ (1 : ℕ))
    have hpart : (Good.card : ℝ) + ((Finset.univ.filter fun i ↦ PQ ∈ Bad i).card : ℝ) =
        (m : ℝ) := by exact_mod_cast hsum_nat
    have hbc : badCount PQ = ((Finset.univ.filter fun i ↦ PQ ∈ Bad i).card : ℝ) := by
      simp [badCount, Set.indicator_apply]
    linarith
  · have hnot : PQ ∉ Bad i := (Finset.mem_filter.mp hi).2
    simp only [Bad, Bad1, Bad2, Bad3, Set.mem_union, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_ofPred_eq, not_or, not_not, not_le] at hnot
    refine ⟨?_, ?_, hnot.2⟩
    · intro v hv; simpa only [Pmat, scaledGaussianMatrix_toEuclideanLin] using hnot.1.1 v hv
    · intro u hu; simpa only [hQ_lin] using hnot.1.2 u hu

private lemma norm_commonBlockCompression_le_of_good {k d n : ℕ} {a L : ℝ}
    (ha : 0 < a) (hL : 1 ≤ L) (P : Matrix (Fin k) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin k) ℝ)
    (Ai Bi Ei : Matrix (Fin d) (Fin n) ℝ) (hAi : Ai = Bi + Ei) (hBi_op : ‖Bi‖ ≤ 2 * L * a)
    (hP_emb : ∀ v ∈ LinearMap.range Bi.toEuclideanLin,
      (1 / 2 : ℝ) * ‖v‖ ≤ ‖P.toEuclideanLin v‖ ∧ ‖P.toEuclideanLin v‖ ≤ 2 * ‖v‖)
    (hQ_emb : ∀ u ∈ LinearMap.range Biᵀ.toEuclideanLin,
      (1 / 2 : ℝ) * ‖u‖ ≤ ‖Qᵀ.toEuclideanLin u‖ ∧ ‖Qᵀ.toEuclideanLin u‖ ≤ 2 * ‖u‖)
    (htail : ‖P * Ei‖ + ‖Ei * Q‖ + ‖P * Ei * Q‖ < (1 / 128 : ℝ) * a) :
    ‖commonBlockCompression P Q Ai‖ ≤ 17 * L * a := by
  have hmul_sub : ∀ {p q r : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (N : Matrix (Fin q) (Fin r) ℝ)
      {c : ℝ} (hc : 0 ≤ c) (hN : ‖N‖ ≤ c)
      (hM : ∀ v ∈ LinearMap.range N.toEuclideanLin, ‖M.toEuclideanLin v‖ ≤ 2 * ‖v‖),
      ‖M * N‖ ≤ 2 * c := fun {p q r} M N {c} hc hN hM ↦ by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    change ‖(M * N).toEuclideanLin u‖ ≤ 2 * c * ‖u‖; have := hM (N.toEuclideanLin u) ⟨u, rfl⟩
    have hN_u : ‖N.toEuclideanLin u‖ ≤ ‖N‖ * ‖u‖ := by
      have h1 := ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) N).le_opNorm u
      rwa [← Matrix.l2_opNorm_def] at h1
    have hNu_c : ‖N.toEuclideanLin u‖ ≤ c * ‖u‖ :=
      hN_u.trans (mul_le_mul_of_nonneg_right hN (norm_nonneg u))
    rw [show (M * N).toEuclideanLin u = M.toEuclideanLin (N.toEuclideanLin u) by
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul (q := 2) (r := 2), LinearMap.comp_apply]]
    linarith
  have hPB_op := hmul_sub P Bi (by positivity) hBi_op fun v hv ↦ (hP_emb v hv).2
  have hBQ_op : ‖Bi * Q‖ ≤ 2 * (2 * L * a) := by
    rw [← l2_opNorm_transpose_eq, Matrix.transpose_mul]
    exact hmul_sub Qᵀ Biᵀ (by positivity) ((l2_opNorm_transpose_eq Bi).le.trans hBi_op)
      fun u hu ↦ (hQ_emb u hu).2
  have hPBQ_op : ‖P * Bi * Q‖ ≤ 2 * (2 * (2 * L * a)) := by
    rw [Matrix.mul_assoc]; exact hmul_sub P (Bi * Q) (by positivity) hBQ_op fun v ⟨u, hu⟩ ↦ by
      rw [← hu, show (Bi * Q).toEuclideanLin u = Bi.toEuclideanLin (Q.toEuclideanLin u) by
        rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul (q := 2) (r := 2), LinearMap.comp_apply]]
      exact (hP_emb _ ⟨Q.toEuclideanLin u, rfl⟩).2
  have hPAQ : ‖P * Ai * Q‖ ≤ 8 * L * a + ‖P * Ei * Q‖ := by
    rw [show P * Ai * Q = P * Bi * Q + P * Ei * Q by rw [hAi, Matrix.mul_add, Matrix.add_mul]]
    exact (norm_add_le _ _).trans (by linarith)
  have hPA : ‖P * Ai‖ ≤ 4 * L * a + ‖P * Ei‖ := by
    rw [show P * Ai = P * Bi + P * Ei by rw [hAi, Matrix.mul_add]]
    exact (norm_add_le _ _).trans (by linarith)
  have hAQ : ‖Ai * Q‖ ≤ 4 * L * a + ‖Ei * Q‖ := by
    rw [show Ai * Q = Bi * Q + Ei * Q by rw [hAi, Matrix.add_mul]]
    exact (norm_add_le _ _).trans (by linarith)
  have := norm_commonBlockCompression_le P Q Ai
  have := mul_le_mul_of_nonneg_right (by linarith : (1 / 128 : ℝ) ≤ L) ha.le
  linarith [norm_nonneg (P * Ei), norm_nonneg (Ei * Q), norm_nonneg (P * Ei * Q)]

private lemma opNorm_indicator_inj_le_one {p q : ℕ} (f : Fin p → Fin q)
    (hf : Function.Injective f) :
    ‖Matrix.of (fun (i : Fin p) (j : Fin q) ↦ if f i = j then (1 : ℝ) else 0)‖ ≤ 1 := by
  let J : Matrix (Fin p) (Fin q) ℝ := Matrix.of fun i j ↦ if f i = j then 1 else 0
  rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin p, (J.toEuclideanLin v i) ^ 2
      = ∑ i : Fin p, v (f i) ^ 2 := Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) (by
          simp [J, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct])
    _ = ∑ j ∈ Finset.univ.image f, v j ^ 2 :=
          (Finset.sum_image (f := fun j : Fin q ↦ (v.ofLp j) ^ 2) (g := f)
            fun a _ b _ h ↦ hf h).symm
    _ ≤ ∑ j : Fin q, v j ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- **Common Gaussian block compression**:
given an `a`-separated family `A : Fin m → Matrix (Fin d) (Fin n) ℝ` (`m ≥ 1`, `a > 0`) with
`‖A i‖ ≤ L * a` (`L ≥ 1`) and `Matrix.matrixFrobNorm (A i) ≤ H` (`H ≥ 0`), there exist a common
row dimension `k` with `1 ≤ k ≤ 2 ^ 54 * (1 + H ^ 2 / a ^ 2)`, a column dimension `N`, and a finite
matrix family `F : Finset (Matrix (Fin k) (Fin N) ℝ)` satisfying:
1. `(m : ℝ) / 2 ≤ (F.card : ℝ) ^ 2` (and `(1 / 2) * log (m / 2) ≤ log F.card` for `m ≥ 2`);
2. `(1 / 128 : ℝ) * a ≤ ‖M₁ - M₂‖` for all distinct `M₁, M₂ ∈ F`;
3. `‖M‖ ≤ 17 * L * a` for all `M ∈ F`;
4. `absBilinearGaussianWidth F ≤ 12 * absBilinearGaussianWidth (Finset.univ.image A)`. -/
theorem exists_common_block_compression {m d n : ℕ} (hm : 1 ≤ m) {a L H : ℝ}
    (ha : 0 < a) (hL : 1 ≤ L) (hH : 0 ≤ H) (A : Fin m → Matrix (Fin d) (Fin n) ℝ)
    (hsep : ∀ i j, i ≠ j → a ≤ ‖A i - A j‖) (hop : ∀ i, ‖A i‖ ≤ L * a)
    (hfrob : ∀ i, Matrix.matrixFrobNorm (A i) ≤ H) :
    ∃ (k N : ℕ) (F : Finset (Matrix (Fin k) (Fin N) ℝ)),
      1 ≤ k ∧
      (k : ℝ) ≤ (2 : ℝ) ^ 54 * (1 + H ^ 2 / a ^ 2) ∧
      (m : ℝ) / 2 ≤ (F.card : ℝ) ^ 2 ∧
      (2 ≤ m → (1 / 2 : ℝ) * Real.log ((m : ℝ) / 2) ≤ Real.log (F.card : ℝ)) ∧
      (∀ M₁ ∈ F, ∀ M₂ ∈ F, M₁ ≠ M₂ → (1 / 128 : ℝ) * a ≤ ‖M₁ - M₂‖) ∧
      (∀ M ∈ F, ‖M‖ ≤ 17 * L * a) ∧
      absBilinearGaussianWidth F ≤ 12 * absBilinearGaussianWidth (Finset.univ.image A) := by
  let τ : ℝ := a / 4000000; have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  let r : ℕ := ⌊H ^ 2 / τ ^ 2⌋₊; let k : ℕ := ⌈(16 * 10 ^ 15 : ℝ) * (1 + H ^ 2 / a ^ 2)⌉₊
  have hk_ge : (16 * 10 ^ 15 : ℝ) * (1 + H ^ 2 / a ^ 2) ≤ (k : ℝ) := Nat.le_ceil _
  have hk1 : 1 ≤ k := by
    exact_mod_cast (show (1 : ℝ) ≤ (k : ℝ) by nlinarith [div_nonneg (sq_nonneg H) (sq_nonneg a)])
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk_ub : (k : ℝ) ≤ (2 : ℝ) ^ 54 * (1 + H ^ 2 / a ^ 2) := by
    have hk_lt : (k : ℝ) < (16 * 10 ^ 15 : ℝ) * (1 + H ^ 2 / a ^ 2) + 1 :=
      Nat.ceil_lt_add_one (a := (16 * 10 ^ 15 : ℝ) * (1 + H ^ 2 / a ^ 2)) (by positivity)
    have hpos : 0 ≤ H ^ 2 / a ^ 2 := div_nonneg (sq_nonneg H) (sq_nonneg a)
    have hge1 : 1 ≤ 1 + H ^ 2 / a ^ 2 := by linarith
    have hnum : (16 * 10 ^ 15 : ℝ) + 1 ≤ (2 : ℝ) ^ 54 := by norm_num
    have hprod : ((16 * 10 ^ 15 : ℝ) + 1) * (1 + H ^ 2 / a ^ 2) ≤
        (2 : ℝ) ^ 54 * (1 + H ^ 2 / a ^ 2) :=
      mul_le_mul_of_nonneg_right hnum (by linarith)
    nlinarith
  have hk_emb : 900 * (r + 1) ≤ k := by
    have : (r : ℝ) ≤ H ^ 2 / τ ^ 2 := Nat.floor_le (by positivity)
    have : H ^ 2 / τ ^ 2 = (16 * 10 ^ 12 : ℝ) * (H ^ 2 / a ^ 2) := by
      dsimp only [τ]; field_simp [ha.ne']; ring
    exact_mod_cast (show ((900 * (r + 1) : ℕ) : ℝ) ≤ (k : ℝ) by push_cast; linarith)
  have htail_k : 28 * H / Real.sqrt (k : ℝ) ≤ a / 128000 := by
    have hsq_le : (28 * 128000 * H) ^ 2 ≤ ((k : ℝ) * a ^ 2) := by
      rw [show (28 * 128000 * H) ^ 2 = (28 * 128000 : ℝ) ^ 2 * (H ^ 2 / a ^ 2) * a ^ 2 by
        field_simp [ha.ne']]
      nlinarith [sq_nonneg a, div_nonneg (sq_nonneg H) (sq_nonneg a)]
    have := (Real.sqrt_sq (by positivity : 0 ≤ 28 * 128000 * H)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq_le).trans_eq (by rw [Real.sqrt_mul hk_pos.le, Real.sqrt_sq ha.le]))
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hk_pos) (by norm_num)]; linarith
  have htrunc := fun i ↦ bestRankApprox_truncation_bounds (τ := τ) hH hτ_pos (A i) (hop i) (hfrob i)
  let B := fun i ↦ Matrix.bestRankApprox r (A i); let E := fun i ↦ A i - B i
  obtain ⟨P, Q, Good, hGood_card, hPQ2, hGood_props⟩ := exists_good_block_pair hm hk1 hk_emb
    ha htail_k (by dsimp only [τ]; linarith) A B E (fun i ↦ (htrunc i).1)
    (fun i ↦ (htrunc i).2.1) (fun i ↦ (htrunc i).2.2.2.1) (fun i ↦ (htrunc i).2.2.2.2)
  let Jtop := Matrix.of fun (i : Fin k) (j : Fin (k + d)) ↦
    if finSumFinEquiv (Sum.inl i) = j then (1 : ℝ) else 0
  let Jbot := Matrix.of fun (i : Fin d) (j : Fin (k + d)) ↦
    if finSumFinEquiv (Sum.inr i) = j then (1 : ℝ) else 0
  let Jleft := Matrix.of fun (j : Fin (k + n)) (l : Fin k) ↦
    if j = finSumFinEquiv (Sum.inl l) then (1 : ℝ) else 0
  let Jright := Matrix.of fun (j : Fin (k + n)) (r : Fin n) ↦
    if j = finSumFinEquiv (Sum.inr r) then (1 : ℝ) else 0
  have hJtop_le : ‖Jtop‖ ≤ 1 := opNorm_indicator_inj_le_one
    (f := fun i ↦ finSumFinEquiv (Sum.inl i)) (finSumFinEquiv.injective.comp Sum.inl_injective)
  have hJbot_le : ‖Jbot‖ ≤ 1 := opNorm_indicator_inj_le_one
    (f := fun i ↦ finSumFinEquiv (Sum.inr i)) (finSumFinEquiv.injective.comp Sum.inr_injective)
  have hJleft_le : ‖Jleft‖ ≤ 1 := by
    rw [← l2_opNorm_transpose_eq]; convert opNorm_indicator_inj_le_one
      (f := fun i ↦ finSumFinEquiv (Sum.inl i)) (finSumFinEquiv.injective.comp Sum.inl_injective)
      using 2; ext i j; exact if_congr eq_comm rfl rfl
  have hJright_le : ‖Jright‖ ≤ 1 := by
    rw [← l2_opNorm_transpose_eq]; convert opNorm_indicator_inj_le_one
      (f := fun i ↦ finSumFinEquiv (Sum.inr i)) (finSumFinEquiv.injective.comp Sum.inr_injective)
      using 2; ext i j; exact if_congr eq_comm rfl rfl
  have hnc : ∀ {a b : ℕ} (x : Fin b) (y : Fin a), Fin.natAdd a x ≠ Fin.castAdd b y :=
    fun x y h ↦ by have := congrArg Fin.val h; simp at this; omega
  have hcn : ∀ {a b : ℕ} (x : Fin a) (y : Fin b), Fin.castAdd b x ≠ Fin.natAdd a y :=
    fun x y h ↦ by have := congrArg Fin.val h; simp at this; omega
  have hblk11 : ∀ M, Jtop * commonBlockCompression P Q M * Jleft = P * M * Q := fun M ↦ by
    ext i l; simp [Jtop, Jleft, commonBlockCompression_def, Matrix.mul_apply,
      ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type, hnc, hcn]
  have hblk12 : ∀ M, Jtop * commonBlockCompression P Q M * Jright = P * M := fun M ↦ by
    ext i l; simp [Jtop, Jright, commonBlockCompression_def, Matrix.mul_apply,
      ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type, hcn]
  have hblk21 : ∀ M, Jbot * commonBlockCompression P Q M * Jleft = M * Q := fun M ↦ by
    ext i l; simp [Jbot, Jleft, commonBlockCompression_def, Matrix.mul_apply,
      ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type, hnc]
  let X := fun i ↦ Jtop * commonBlockCompression P Q (A i)
  let Y := fun i ↦ (Jbot * commonBlockCompression P Q (A i) * Jleft)ᵀ
  have hPhi_norm : ∀ i ∈ Good, ‖commonBlockCompression P Q (A i)‖ ≤ 17 * L * a := fun i hi ↦ by
    obtain ⟨hP_emb, hQ_emb, htail⟩ := hGood_props i hi
    exact norm_commonBlockCompression_le_of_good ha hL P Q (A i) (B i) (E i)
      (by dsimp only [E]; abel) (htrunc i).2.2.1 hP_emb hQ_emb htail
  have hXY_sep : ∀ i ∈ Good, ∀ j ∈ Good, i ≠ j →
      (1 / 2 : ℝ) * a ≤ 6 * ‖X i - X j‖ + 2 * ‖Y i - Y j‖ := by
    intro i hi j hj hij
    obtain ⟨hPi, _, hti⟩ := hGood_props i hi; obtain ⟨_, hQj, htj⟩ := hGood_props j hj
    obtain ⟨Li, hLi_norm, hLi_inv⟩ := exists_left_inv_of_lower_bound P (B i) fun v hv ↦ (hPi v hv).1
    obtain ⟨Rj, hRj_norm, hRj_inv⟩ :=
      exists_right_inv_of_transpose_lower_bound Q (B j) fun u hu ↦ (hQj u hu).1
    have hdiffB : a - 2 * τ ≤ ‖B i - B j‖ := by
      have : ‖A i - A j‖ ≤ ‖B i - B j‖ + (‖E i‖ + ‖E j‖) := by
        rw [show A i - A j = (B i - B j) + (E i - E j) by dsimp only [E]; abel]
        exact (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
      linarith [hsep i j hij, (htrunc i).2.2.2.2, (htrunc j).2.2.2.2]
    have hB_ub : ‖B i - B j‖ ≤
        2 * ‖P * (B i - B j)‖ + 2 * ‖(B i - B j) * Q‖ + 4 * ‖P * (B i - B j) * Q‖ := by
      conv_lhs => rw [left_right_inv_sub_identity Li P (B i) (B j) Q Rj hLi_inv hRj_inv]
      have h1 : ‖Li * P * (B i - B j)‖ ≤ 2 * ‖P * (B i - B j)‖ := by
        rw [Matrix.mul_assoc]
        exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hLi_norm (norm_nonneg _))
      have h2 : ‖(B i - B j) * Q * Rj‖ ≤ 2 * ‖(B i - B j) * Q‖ := (Matrix.l2_opNorm_mul _ _).trans
        ((mul_le_mul_of_nonneg_left hRj_norm (norm_nonneg _)).trans_eq (mul_comm _ _))
      have h3 : ‖Li * P * (B i - B j) * Q * Rj‖ ≤ 4 * ‖P * (B i - B j) * Q‖ := by
        rw [show Li * P * (B i - B j) * Q * Rj = Li * (P * (B i - B j) * Q) * Rj by
          simp [Matrix.mul_assoc]]
        have hmul := l2_opNorm_mul3 Li (P * (B i - B j) * Q) Rj
        have hLR : ‖Li‖ * ‖Rj‖ ≤ 4 := by nlinarith [norm_nonneg Li, norm_nonneg Rj]
        calc ‖Li * (P * (B i - B j) * Q) * Rj‖
            ≤ ‖Li‖ * ‖P * (B i - B j) * Q‖ * ‖Rj‖ := hmul
          _ = (‖Li‖ * ‖Rj‖) * ‖P * (B i - B j) * Q‖ := by ring
          _ ≤ 4 * ‖P * (B i - B j) * Q‖ :=
              mul_le_mul_of_nonneg_right hLR (norm_nonneg _)
      linarith [norm_sub_le (Li * P * (B i - B j) + (B i - B j) * Q * Rj)
          (Li * P * (B i - B j) * Q * Rj),
        norm_add_le (Li * P * (B i - B j)) ((B i - B j) * Q * Rj)]
    have hXdiff : X i - X j = Jtop * commonBlockCompression P Q (A i - A j) := by
      dsimp only [X]; rw [commonBlockCompression_sub, Matrix.mul_sub]
    have hYdiff : (Y i - Y j)ᵀ = Jbot * commonBlockCompression P Q (A i - A j) * Jleft := by
      dsimp only [Y]; rw [← Matrix.transpose_sub, Matrix.transpose_transpose,
        commonBlockCompression_sub, Matrix.mul_sub, Matrix.sub_mul]
    have hsub3 : ∀ {p q : ℕ} (M U V : Matrix (Fin p) (Fin q) ℝ) (c : ℝ),
        ‖M‖ ≤ c → ‖M - (U - V)‖ ≤ c + (‖U‖ + ‖V‖) := fun M U V c hc ↦
      (norm_sub_le M (U - V)).trans (add_le_add hc (norm_sub_le U V))
    have hPB_le : ‖P * (B i - B j)‖ ≤ ‖X i - X j‖ + (‖P * E i‖ + ‖P * E j‖) := by
      rw [show P * (B i - B j) = P * (A i - A j) - (P * E i - P * E j) by
        dsimp only [E]; simp [Matrix.mul_sub]; abel]
      refine hsub3 _ _ _ _ ?_; rw [← hblk12, hXdiff]; exact (Matrix.l2_opNorm_mul _ Jright).trans
        ((mul_le_mul_of_nonneg_left hJright_le (norm_nonneg _)).trans_eq (mul_one _))
    have hBQ_le : ‖(B i - B j) * Q‖ ≤ ‖Y i - Y j‖ + (‖E i * Q‖ + ‖E j * Q‖) := by
      rw [show (B i - B j) * Q = (A i - A j) * Q - (E i * Q - E j * Q) by
        dsimp only [E]; simp [Matrix.sub_mul]; abel]
      refine hsub3 _ _ _ _ ?_; rw [← hblk21, ← hYdiff, l2_opNorm_transpose_eq]
    have hPBQ_le : ‖P * (B i - B j) * Q‖ ≤ ‖X i - X j‖ + (‖P * E i * Q‖ + ‖P * E j * Q‖) := by
      rw [show P * (B i - B j) * Q = P * (A i - A j) * Q - (P * E i * Q - P * E j * Q) by
        dsimp only [E]; simp [Matrix.mul_sub, Matrix.sub_mul]; abel]
      refine hsub3 _ _ _ _ ?_; rw [← hblk11, hXdiff]; exact (Matrix.l2_opNorm_mul _ Jleft).trans
        ((mul_le_mul_of_nonneg_left hJleft_le (norm_nonneg _)).trans_eq (mul_one _))
    have : 2 * τ ≤ (1 / 16 : ℝ) * a := by dsimp only [τ]; linarith
    linarith [norm_nonneg (P * E i), norm_nonneg (E i * Q), norm_nonneg (P * E i * Q),
      norm_nonneg (P * E j), norm_nonneg (E j * Q), norm_nonneg (P * E j * Q)]
  let t : ℝ := (1 / 32 : ℝ) * a; have ht_pos : 0 < t := by dsimp only [t]; positivity
  obtain ⟨UX, hUX_sub, hUX_sep, hUX_cov⟩ := exists_maximal_separated_finset (Good.image X) ht_pos
  obtain ⟨UY, hUY_sub, hUY_sep, hUY_cov⟩ := exists_maximal_separated_finset (Good.image Y) ht_pos
  have hGood_le_prod : (Good.card : ℝ) ≤ (UX.card : ℝ) * (UY.card : ℝ) := by
    have hex : ∀ i ∈ Good, ∃ p ∈ UX ×ˢ UY, dist (X i) p.1 < t ∧ dist (Y i) p.2 < t := fun i hi ↦ by
      obtain ⟨ux, hux, hdx⟩ := hUX_cov (X i) (Finset.mem_image_of_mem X hi)
      obtain ⟨uy, huy, hdy⟩ := hUY_cov (Y i) (Finset.mem_image_of_mem Y hi)
      exact ⟨(ux, uy), Finset.mem_product.mpr ⟨hux, huy⟩, hdx, hdy⟩
    choose f hf_mem hf_dist using hex
    have hcard_le : Good.card ≤ (UX ×ˢ UY).card := Finset.card_le_card_of_injOn
      (fun i ↦ if hi : i ∈ Good then f i hi else default)
      (fun i hi ↦ by have hi' := Finset.mem_coe.mp hi; dsimp only; split_ifs; exact hf_mem i hi')
      fun i hi j hj heq ↦ by
        by_contra hij; have hi' := Finset.mem_coe.mp hi; have hj' := Finset.mem_coe.mp hj
        dsimp only at heq; split_ifs at heq; have hdx : ‖X i - X j‖ < 2 * t := by
          rw [← dist_eq_norm]; linarith [dist_triangle (X i) (f i hi').1 (X j),
            show dist (f i hi').1 (X j) = dist (X j) (f j hj').1 by rw [heq, dist_comm],
            (hf_dist i hi').1, (hf_dist j hj').1]
        have hdy : ‖Y i - Y j‖ < 2 * t := by
          rw [← dist_eq_norm]; linarith [dist_triangle (Y i) (f i hi').2 (Y j),
            show dist (f i hi').2 (Y j) = dist (Y j) (f j hj').2 by rw [heq, dist_comm],
            (hf_dist i hi').2, (hf_dist j hj').2]
        have := hXY_sep i hi' j hj' hij; dsimp only [t] at hdx hdy; linarith
    rw [Finset.card_product] at hcard_le; exact_mod_cast hcard_le
  have hlog_of_sq : ∀ {c : ℕ}, (m : ℝ) / 2 ≤ (c : ℝ) ^ 2 →
      2 ≤ m → (1 / 2 : ℝ) * Real.log ((m : ℝ) / 2) ≤ Real.log (c : ℝ) := by
    intro c hc hm2; have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hlog := Real.log_le_log (by linarith) hc; rw [Real.log_pow] at hlog; push_cast at hlog
    linarith
  by_cases hcard_cmp : UY.card ≤ UX.card
  · have hsq : (m : ℝ) / 2 ≤ (UX.card : ℝ) ^ 2 := by
      have : (UY.card : ℝ) ≤ (UX.card : ℝ) := Nat.cast_le.mpr hcard_cmp
      nlinarith [Nat.cast_nonneg (α := ℝ) UY.card]
    refine ⟨k, k + n, UX, hk1, hk_ub, hsq, hlog_of_sq hsq, ?_, ?_, ?_⟩
    · intro M₁ hM₁ M₂ hM₂ hne
      have h1 := hUX_sep M₁ hM₁ M₂ hM₂ hne; rw [dist_eq_norm] at h1; dsimp only [t] at h1; linarith
    · intro M hM; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hUX_sub hM)
      exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hJtop_le (hPhi_norm i hi) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _))
    · exact (absBilinearGaussianWidth_mono (fun M hM ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hUX_sub hM)
        exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _
          (Finset.mem_image_of_mem A (Finset.mem_univ i))))).trans
        ((absBilinearGaussianWidth_image_mul_left_le _ hJtop_le).trans hPQ2)
  · push Not at hcard_cmp
    have hsq : (m : ℝ) / 2 ≤ (UY.card : ℝ) ^ 2 := by
      have : (UX.card : ℝ) ≤ (UY.card : ℝ) := Nat.cast_le.mpr hcard_cmp.le
      nlinarith [Nat.cast_nonneg (α := ℝ) UX.card]
    refine ⟨k, d, UY, hk1, hk_ub, hsq, hlog_of_sq hsq, ?_, ?_, ?_⟩
    · intro M₁ hM₁ M₂ hM₂ hne
      have h1 := hUY_sep M₁ hM₁ M₂ hM₂ hne; rw [dist_eq_norm] at h1; dsimp only [t] at h1; linarith
    · intro M hM; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hUY_sub hM)
      dsimp only [Y]; rw [l2_opNorm_transpose_eq]
      have h3 := l2_opNorm_mul3 Jbot (commonBlockCompression P Q (A i)) Jleft
      have hn := hPhi_norm i hi
      have hb1 : ‖Jbot‖ * ‖commonBlockCompression P Q (A i)‖ ≤ 1 * (17 * L * a) :=
        mul_le_mul hJbot_le hn (norm_nonneg _) zero_le_one
      have hb2 := mul_le_mul hb1 hJleft_le (norm_nonneg _) (by positivity)
      linarith
    · exact (absBilinearGaussianWidth_mono (fun M hM ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hUY_sub hM)
        exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _
          (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem A (Finset.mem_univ i))))))).trans
        ((absBilinearGaussianWidth_image_transpose _).trans_le
          ((absBilinearGaussianWidth_image_mul_right_le _ hJleft_le).trans
            ((absBilinearGaussianWidth_image_mul_left_le _ hJbot_le).trans hPQ2)))

end Papers.arxiv_2609_23558
