module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahbod Abtahi, Hamed Rahimian, Amin
   Khademi, "A Two-Stage Stochastic Facility Location Problem with Endogenous Demand Learning",
   arXiv:2609.37489v1, https://arxiv.org/abs/2609.37489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37489.Convergence

import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# Sample Average Approximation Uniform Convergence and Subdifferential Consistency

Formalization of Lemma 11 (`lem:uniform_convergence`) and Lemma 12 (`lem:saa_subdiff_consistency`)
from Appendix EC.2.3 of Abtahi, Rahimian, and Khademi (`arXiv:2609.37489v1`):
1. `saaObj_uniform_convergence_ae` / `saaObj_uniform_convergence_finite_ae`: a.s. uniform
   convergence of `saaObj ... ζ M x n` to `abstractObj ... x n` over `n ∈ learningBox k b`.
2. `saaObj_subdiff_consistency_subseq_ae` / `saaObj_subdiff_consistency_ae`: single probability-one
   event on `N(0, 1)^{⊗ℕ}` giving closedness of `∂_n(F_M(x, ·) + i_N)` into `∂_n(F(x, ·) + i_N)`
   along convergent sequences (including extracted subsequences `φ t → ∞`).

## Main declarations

- `Papers.arxiv_2609_37489.saaObj_uniform_convergence_ae`
- `Papers.arxiv_2609_37489.saaObj_uniform_convergence_finite_ae`
- `Papers.arxiv_2609_37489.saaObj_subdiff_consistency_subseq_ae`
- `Papers.arxiv_2609_37489.saaObj_subdiff_consistency_ae`

## Source correspondence

- `lem:uniform_convergence`: `saaObj_uniform_convergence_ae`,
  `saaObj_uniform_convergence_finite_ae`.
- `lem:saa_subdiff_consistency`: `saaObj_subdiff_consistency_subseq_ae`,
  `saaObj_subdiff_consistency_ae`.

## Formalization Notes

None. (`saaObj_subdiff_consistency_ae` holds on one probability-one event without `q_{ij} > 0`.)
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal

namespace Papers.arxiv_2609_37489

/-! ### SAA Expectation, Random Lipschitz Bound, and Uniform Convergence (`lem:uniform_convergence`)
-/

private noncomputable def saaSampleTerm {m k : ℕ} (h : Fin k → ℝ → ℝ → ℝ) (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : Fin k → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (z : ℝ) (n : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∑ j : Fin k, ∑ i : Fin m, q j i * max 0 (z * h j (n j) (σ j) + g j i x)

private lemma saaNonlinearObj_eq_avg_saaSampleTerm {m k : ℕ} {b : ℝ}
    (h : Fin k → ℝ → ℝ → ℝ) (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ}
    (hh : ∀ j, IsLearningStdDev (h j)) (hσ : ∀ j, 0 < σ j)
    (ζ : ℕ → ℝ) (M : ℕ) (x : EuclideanSpace ℝ (Fin m))
    {n : EuclideanSpace ℝ (Fin k)} (hn : n ∈ learningBox k b) :
    saaNonlinearObj h q g σ ζ M x n =
      ((M : ℝ)⁻¹) * ∑ t ∈ Finset.range M, saaSampleTerm h q g σ x (ζ t) n := by
  rw [saaNonlinearObj_def]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [saaSampleTerm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hh_pos : 0 < h j (n j) (σ j) := (hh j).1 (σ j) (hσ j) (n j) (hn j).1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmax : h j (n j) (σ j) * max 0 (ζ t + g j i x / h j (n j) (σ j)) =
      max 0 (ζ t * h j (n j) (σ j) + g j i x) := by
    rw [mul_max_of_nonneg _ _ hh_pos.le, mul_zero, mul_add, mul_comm _ (ζ t),
      mul_div_cancel₀ _ hh_pos.ne']
  rw [← hmax]
  ring

private lemma integrable_mul_max_gaussianReal (c a b : ℝ) :
    Integrable (fun z : ℝ ↦ c * max 0 (z * a + b)) (gaussianReal 0 1) := by
  refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul (|c| * |a|) |>.add
    (integrable_const (|c| * |b|))).mono' ?_ (ae_of_all _ fun z ↦ ?_)
  · refine (show Continuous fun z : ℝ ↦ c * max 0 (z * a + b) from ?_).aestronglyMeasurable
    exact continuous_const.mul
      (continuous_const.max ((continuous_id.mul continuous_const).add continuous_const))
  · rw [Real.norm_eq_abs, abs_mul]
    have hm : |max 0 (z * a + b)| ≤ |a| * |z| + |b| := by
      rw [abs_of_nonneg (le_max_left _ _)]
      refine max_le (by positivity) ?_
      calc z * a + b ≤ |z * a| + |b| := add_le_add (le_abs_self _) (le_abs_self _)
        _ = |a| * |z| + |b| := by rw [abs_mul, mul_comm |z|]
    calc |c| * |max 0 (z * a + b)| ≤ |c| * (|a| * |z| + |b|) :=
          mul_le_mul_of_nonneg_left hm (abs_nonneg c)
      _ = |c| * |a| * |z| + |c| * |b| := by ring

private lemma integrable_saaSampleTerm {m k : ℕ} (h : Fin k → ℝ → ℝ → ℝ)
    (q : Fin k → Fin m → ℝ) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ)
    (σ : Fin k → ℝ) (x : EuclideanSpace ℝ (Fin m)) (n : EuclideanSpace ℝ (Fin k)) :
    Integrable (fun z : ℝ ↦ saaSampleTerm h q g σ x z n) (gaussianReal 0 1) :=
  integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦
    integrable_mul_max_gaussianReal (q j i) (h j (n j) (σ j)) (g j i x)

private lemma integral_saaSampleTerm {m k : ℕ} {b : ℝ} (h : Fin k → ℝ → ℝ → ℝ)
    (q : Fin k → Fin m → ℝ) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ)
    {σ : Fin k → ℝ} (hh : ∀ j, IsLearningStdDev (h j)) (hσ : ∀ j, 0 < σ j)
    (x : EuclideanSpace ℝ (Fin m)) {n : EuclideanSpace ℝ (Fin k)} (hn : n ∈ learningBox k b) :
    ∫ z, saaSampleTerm h q g σ x z n ∂gaussianReal 0 1 = abstractNonlinearObj h q g σ x n := by
  rw [abstractNonlinearObj_def]
  have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      Integrable (fun z : ℝ ↦
        ∑ i : Fin m, q j i * max 0 (z * h j (n j) (σ j) + g j i x)) (gaussianReal 0 1) :=
    fun j _ ↦ integrable_finsetSum _ fun i _ ↦
      integrable_mul_max_gaussianReal (q j i) (h j (n j) (σ j)) (g j i x)
  change ∫ z, ∑ j : Fin k, ∑ i : Fin m,
    q j i * max 0 (z * h j (n j) (σ j) + g j i x) ∂gaussianReal 0 1 = _
  rw [integral_finsetSum _ hint_j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [abstractNonlinearTerm_def]
  have hh_pos : 0 < h j (n j) (σ j) := (hh j).1 (σ j) (hσ j) (n j) (hn j).1
  have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      Integrable (fun z : ℝ ↦
        q j i * max 0 (z * h j (n j) (σ j) + g j i x)) (gaussianReal 0 1) :=
    fun i _ ↦ integrable_mul_max_gaussianReal (q j i) (h j (n j) (σ j)) (g j i x)
  rw [integral_finsetSum _ hint_i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmax : (fun z : ℝ ↦ q j i * max 0 (z * h j (n j) (σ j) + g j i x)) =
      fun z : ℝ ↦ (q j i * h j (n j) (σ j)) * max 0 (z + g j i x / h j (n j) (σ j)) := by
    ext z
    have h1 : h j (n j) (σ j) * max 0 (z + g j i x / h j (n j) (σ j)) =
        max 0 (z * h j (n j) (σ j) + g j i x) := by
      rw [mul_max_of_nonneg _ _ hh_pos.le, mul_zero, mul_add, mul_comm _ z,
        mul_div_cancel₀ _ hh_pos.ne']
    rw [← h1]; ring
  rw [hmax, integral_const_mul, ← normalLoss_eq_integral_max]; ring

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) :
    |max 0 a - max 0 b| ≤ |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _

private lemma lipschitz_learningStdDev_on_Icc {h : ℝ → ℝ → ℝ} {σ b : ℝ}
    (hh : IsLearningStdDev h) (hσ : 0 < σ) (hb : 0 ≤ b) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t₁ ∈ Set.Icc 0 b, ∀ t₂ ∈ Set.Icc 0 b, |h t₁ σ - h t₂ σ| ≤ L * |t₁ - t₂| := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · refine ⟨0, le_rfl, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    have h1 : t₁ = 0 := le_antisymm ht₁.2 ht₁.1
    have h2 : t₂ = 0 := le_antisymm ht₂.2 ht₂.1
    subst h1 h2; simp
  · have hcd : ContDiffOn ℝ 1 (fun t ↦ h t σ) (Set.Ici 0) := hh.2.2.2.1 σ hσ
    have hcont_d : ContinuousOn (fun t ↦ ‖derivWithin (fun u ↦ h u σ) (Set.Ici 0) t‖)
        (Set.Icc 0 b) :=
      ((hcd.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono
        Set.Icc_subset_Ici_self).norm
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), left_mem_Icc.2 hb⟩ hcont_d
    let L : ℝ := ‖derivWithin (fun u ↦ h u σ) (Set.Ici 0) t₀‖
    have hL : 0 ≤ L := norm_nonneg _
    have hdiff : DifferentiableOn ℝ (fun t ↦ h t σ) (Set.Icc 0 b) :=
      (hcd.differentiableOn one_ne_zero).mono Set.Icc_subset_Ici_self
    have hbound : ∀ t ∈ Set.Icc 0 b, ‖derivWithin (fun u ↦ h u σ) (Set.Icc 0 b) t‖₊ ≤
        ⟨L, hL⟩ := fun t ht ↦ by
      have hu1 : UniqueDiffWithinAt ℝ (Set.Icc 0 b) t := uniqueDiffOn_Icc hb_pos t ht
      have hdw : derivWithin (fun u ↦ h u σ) (Set.Icc 0 b) t =
          derivWithin (fun u ↦ h u σ) (Set.Ici 0) t :=
        derivWithin_subset Set.Icc_subset_Ici_self hu1
          ((hcd.contDiffWithinAt (Set.Icc_subset_Ici_self ht)).differentiableWithinAt one_ne_zero)
      change ‖derivWithin (fun u ↦ h u σ) (Set.Icc 0 b) t‖ ≤ L
      rw [hdw]; exact ht₀ ht
    have hlip := (convex_Icc (0 : ℝ) b).lipschitzOnWith_of_nnNorm_derivWithin_le hdiff hbound
    refine ⟨L, hL, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    have hdist := hlip.dist_le_mul t₁ ht₁ t₂ ht₂
    rw [Real.dist_eq, Real.dist_eq] at hdist; exact hdist

private lemma saaSampleTerm_lipschitz {m k : ℕ} {b : ℝ} (h : Fin k → ℝ → ℝ → ℝ)
    (q : Fin k → Fin m → ℝ) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ)
    {σ : Fin k → ℝ} (hh : ∀ j, IsLearningStdDev (h j)) (hσ : ∀ j, 0 < σ j) (hb : 0 ≤ b)
    (x : EuclideanSpace ℝ (Fin m)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, ∀ n₁ ∈ learningBox k b, ∀ n₂ ∈ learningBox k b,
      |saaSampleTerm h q g σ x z n₁ - saaSampleTerm h q g σ x z n₂| ≤ |z| * C * ‖n₁ - n₂‖ := by
  have hex : ∀ j : Fin k, ∃ L : ℝ, 0 ≤ L ∧
      ∀ t₁ ∈ Set.Icc 0 b, ∀ t₂ ∈ Set.Icc 0 b, |h j t₁ (σ j) - h j t₂ (σ j)| ≤ L * |t₁ - t₂| :=
    fun j ↦ lipschitz_learningStdDev_on_Icc (hh j) (hσ j) hb
  choose L hL_nn hL using hex
  let C : ℝ := (∑ j : Fin k, ∑ i : Fin m, |q j i| * L j) + 1
  have hC : 0 < C := by
    have hsum : 0 ≤ ∑ j : Fin k, ∑ i : Fin m, |q j i| * L j :=
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hL_nn j)
    linarith
  refine ⟨C, hC, fun z n₁ hn₁ n₂ hn₂ ↦ ?_⟩
  simp only [saaSampleTerm, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc |∑ j : Fin k, ∑ i : Fin m, q j i *
          (max 0 (z * h j (n₁ j) (σ j) + g j i x) - max 0 (z * h j (n₂ j) (σ j) + g j i x))|
      ≤ ∑ j : Fin k, |∑ i : Fin m, q j i *
          (max 0 (z * h j (n₁ j) (σ j) + g j i x) - max 0 (z * h j (n₂ j) (σ j) + g j i x))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin k, ∑ i : Fin m, |q j i *
          (max 0 (z * h j (n₁ j) (σ j) + g j i x) - max 0 (z * h j (n₂ j) (σ j) + g j i x))| :=
        Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin k, ∑ i : Fin m, |q j i| * (|z| * L j * ‖n₁ - n₂‖) := by
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
        have := hL_nn j
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hdiff : |(z * h j (n₁ j) (σ j) + g j i x) - (z * h j (n₂ j) (σ j) + g j i x)| ≤
            |z| * L j * ‖n₁ - n₂‖ := by
          rw [show (z * h j (n₁ j) (σ j) + g j i x) - (z * h j (n₂ j) (σ j) + g j i x) =
            z * (h j (n₁ j) (σ j) - h j (n₂ j) (σ j)) by ring, abs_mul]
          calc |z| * |h j (n₁ j) (σ j) - h j (n₂ j) (σ j)|
              ≤ |z| * (L j * |n₁ j - n₂ j|) :=
                mul_le_mul_of_nonneg_left (hL j (n₁ j) (hn₁ j) (n₂ j) (hn₂ j)) (abs_nonneg _)
            _ = |z| * L j * ‖(n₁ - n₂) j‖ := by
                rw [PiLp.sub_apply, Real.norm_eq_abs]; ring
            _ ≤ |z| * L j * ‖n₁ - n₂‖ :=
                mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (n₁ - n₂) j) (by positivity)
        exact (abs_max_zero_sub_max_zero_le _ _).trans hdiff
    _ = |z| * (∑ j : Fin k, ∑ i : Fin m, |q j i| * L j) * ‖n₁ - n₂‖ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ |z| * C * ‖n₁ - n₂‖ := by
        have hle : ∑ j : Fin k, ∑ i : Fin m, |q j i| * L j ≤ C := by dsimp [C]; linarith
        gcongr

/-- **Lemma 11 (`lem:uniform_convergence`)**: for fixed `x`, `saaObj ... ζ M x n` converges
uniformly over `n ∈ learningBox k b` to `abstractObj ... x n` almost surely under
`Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1`. -/
theorem saaObj_uniform_convergence_ae {m k : ℕ} (e b : ℝ) (hb : 0 ≤ b) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (hh : ∀ j, IsLearningStdDev (h j))
    (q : Fin k → Fin m → ℝ) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ)
    {σ : Fin k → ℝ} (hσ : ∀ j, 0 < σ j) (x : EuclideanSpace ℝ (Fin m)) :
    ∀ᵐ ζ ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1),
      (∀ ε > 0, ∀ᶠ M in atTop, ∀ n ∈ learningBox k b,
        |saaObj e d r h q g σ ζ M x n - abstractObj e d r h q g σ x n| < ε) ∧
      Tendsto (fun M : ℕ ↦ sSup ((fun n ↦
        |saaObj e d r h q g σ ζ M x n - abstractObj e d r h q g σ x n|) '' learningBox k b))
        atTop (𝓝 0) := by
  let P := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  obtain ⟨C, hC_pos, hLip⟩ := saaSampleTerm_lipschitz h q g hh hσ hb x
  have hnet : ∀ l : ℕ, ∃ t : Set (EuclideanSpace ℝ (Fin k)),
      t ⊆ learningBox k b ∧ t.Finite ∧
        learningBox k b ⊆ ⋃ u ∈ t, Metric.ball u (1 / ((l : ℝ) + 1)) := fun l ↦
    Metric.finite_approx_of_totallyBounded (isCompact_learningBox k b).totallyBounded
      (1 / ((l : ℝ) + 1)) (one_div_pos.2 (Nat.cast_add_one_pos l))
  choose net hnet_sub hnet_fin hnet_cov using hnet
  have hSLLN_abs : ∀ᵐ ζ ∂P,
      Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, |ζ t|) atTop
        (𝓝 (∫ z : ℝ, |z| ∂gaussianReal 0 1)) := by
    simpa [smul_eq_mul] using
      TauCeti.Probability.strong_law_ae_infinitePi (gaussianReal 0 1)
        (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
  have hSLLN_pts : ∀ᵐ ζ ∂P, ∀ p : Σ l : ℕ, (hnet_fin l).toFinset,
      Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, saaSampleTerm h q g σ x (ζ t) p.2.1)
        atTop (𝓝 (abstractNonlinearObj h q g σ x p.2.1)) := by
    rw [ae_all_iff]
    intro p
    have hmem : p.2.1 ∈ learningBox k b :=
      hnet_sub p.1 ((hnet_fin p.1).mem_toFinset.1 p.2.2)
    have hsl := TauCeti.Probability.strong_law_ae_infinitePi (gaussianReal 0 1)
      (integrable_saaSampleTerm h q g σ x p.2.1)
    rw [integral_saaSampleTerm h q g hh hσ x hmem] at hsl
    simpa [smul_eq_mul] using hsl
  filter_upwards [hSLLN_abs, hSLLN_pts] with ζ hAbs hPts
  have hunif : ∀ ε > 0, ∀ᶠ M in atTop, ∀ n ∈ learningBox k b,
      |saaObj e d r h q g σ ζ M x n - abstractObj e d r h q g σ x n| < ε := by
    intro ε hε
    let L0 : ℝ := ∫ z : ℝ, |z| ∂gaussianReal 0 1
    have hL0_pos : 0 < L0 := by
      dsimp [L0]
      rw [TauCeti.Probability.integral_abs_gaussianReal]
      positivity
    obtain ⟨l, hl⟩ : ∃ l : ℕ, 1 / ((l : ℝ) + 1) < ε / (2 * (3 * L0 * C)) :=
      exists_nat_one_div_lt (by positivity)
    let S : Finset (EuclideanSpace ℝ (Fin k)) := (hnet_fin l).toFinset
    have hM_abs : ∀ᶠ (M : ℕ) in atTop,
        (M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, |ζ t| ≤ 2 * L0 :=
      hAbs.eventually (Iic_mem_nhds (by linarith))
    have hM_pts : ∀ᶠ (M : ℕ) in atTop, ∀ u ∈ S,
        |(M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, saaSampleTerm h q g σ x (ζ t) u -
          abstractNonlinearObj h q g σ x u| < ε / 2 := by
      rw [Finset.eventually_all]
      intro u hu
      exact (hPts ⟨l, u, hu⟩).eventually (Metric.ball_mem_nhds _ (half_pos hε))
    filter_upwards [hM_abs, hM_pts] with M hAbsM hPtsM
    intro n hn
    obtain ⟨u, hu_net, hnu⟩ := Set.mem_iUnion₂.1 (hnet_cov l hn)
    have hu_S : u ∈ S := (hnet_fin l).mem_toFinset.2 hu_net
    have hu_N : u ∈ learningBox k b := hnet_sub l hu_net
    have hdiff_F : ∀ w ∈ learningBox k b,
        saaObj e d r h q g σ ζ M x w - abstractObj e d r h q g σ x w =
          (M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, saaSampleTerm h q g σ x (ζ t) w -
            abstractNonlinearObj h q g σ x w := fun w hw ↦ by
      rw [saaObj_def, abstractObj_def, saaNonlinearObj_eq_avg_saaSampleTerm h q g hh hσ ζ M x hw]
      ring
    have h_FM : |(M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, saaSampleTerm h q g σ x (ζ t) n -
        (M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, saaSampleTerm h q g σ x (ζ t) u| ≤
        2 * L0 * C * ‖n - u‖ := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg M))]
      calc (M : ℝ)⁻¹ * |∑ t ∈ Finset.range M,
            (saaSampleTerm h q g σ x (ζ t) n - saaSampleTerm h q g σ x (ζ t) u)|
          ≤ (M : ℝ)⁻¹ * ∑ t ∈ Finset.range M,
              |saaSampleTerm h q g σ x (ζ t) n - saaSampleTerm h q g σ x (ζ t) u| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (inv_nonneg.2 (Nat.cast_nonneg M))
        _ ≤ (M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, |ζ t| * C * ‖n - u‖ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hLip (ζ t) n hn u hu_N)
              (inv_nonneg.2 (Nat.cast_nonneg M))
        _ = ((M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, |ζ t|) * C * ‖n - u‖ := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
        _ ≤ (2 * L0) * C * ‖n - u‖ := by gcongr
    have h_F : |abstractNonlinearObj h q g σ x n - abstractNonlinearObj h q g σ x u| ≤
        L0 * C * ‖n - u‖ := by
      rw [← integral_saaSampleTerm h q g hh hσ x hn, ← integral_saaSampleTerm h q g hh hσ x hu_N,
        ← integral_sub (integrable_saaSampleTerm h q g σ x n)
          (integrable_saaSampleTerm h q g σ x u)]
      calc |∫ z, (saaSampleTerm h q g σ x z n - saaSampleTerm h q g σ x z u) ∂gaussianReal 0 1|
          ≤ ∫ z, |saaSampleTerm h q g σ x z n - saaSampleTerm h q g σ x z u| ∂gaussianReal 0 1 :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z, |z| * C * ‖n - u‖ ∂gaussianReal 0 1 := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) ?_
              (ae_of_all _ fun z ↦ hLip z n hn u hu_N)
            exact ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).mul_const C).mul_const
              ‖n - u‖
        _ = L0 * C * ‖n - u‖ := by
            simp_rw [mul_assoc]
            rw [integral_mul_const]
    have hnu_lt : ‖n - u‖ < ε / (2 * (3 * L0 * C)) := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.1 hnu).trans hl
    have hlip_tot : (3 * L0 * C) * ‖n - u‖ < ε / 2 := by
      have hpos3 : 0 < 3 * L0 * C := by positivity
      calc (3 * L0 * C) * ‖n - u‖ < (3 * L0 * C) * (ε / (2 * (3 * L0 * C))) :=
            mul_lt_mul_of_pos_left hnu_lt hpos3
        _ = ε / 2 := by field_simp [hpos3.ne']
    rw [hdiff_F n hn]
    calc |(M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, saaSampleTerm h q g σ x (ζ t) n -
            abstractNonlinearObj h q g σ x n|
        ≤ |(M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, saaSampleTerm h q g σ x (ζ t) n -
              (M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, saaSampleTerm h q g σ x (ζ t) u| +
            |(M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, saaSampleTerm h q g σ x (ζ t) u -
              abstractNonlinearObj h q g σ x u| +
            |abstractNonlinearObj h q g σ x u - abstractNonlinearObj h q g σ x n| := by
          linarith [abs_sub_le ((M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, saaSampleTerm h q g σ x (ζ t) n)
              ((M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, saaSampleTerm h q g σ x (ζ t) u)
              (abstractNonlinearObj h q g σ x n),
            abs_sub_le ((M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, saaSampleTerm h q g σ x (ζ t) u)
              (abstractNonlinearObj h q g σ x u) (abstractNonlinearObj h q g σ x n)]
      _ ≤ 2 * L0 * C * ‖n - u‖ +
            |(M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, saaSampleTerm h q g σ x (ζ t) u -
              abstractNonlinearObj h q g σ x u| + L0 * C * ‖n - u‖ := by
          rw [abs_sub_comm (abstractNonlinearObj h q g σ x u) (abstractNonlinearObj h q g σ x n)]
          linarith
      _ < ε / 2 + ε / 2 := by linarith [hPtsM u hu_S]
      _ = ε := add_halves ε
  refine ⟨hunif, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hunif (ε / 2) (half_pos hε))
  refine ⟨M₀, fun M hM ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hne : ((fun n ↦ |saaObj e d r h q g σ ζ M x n - abstractObj e d r h q g σ x n|) ''
      learningBox k b).Nonempty := (nonempty_learningBox hb).image _
  have hnn : 0 ≤ sSup ((fun n ↦ |saaObj e d r h q g σ ζ M x n - abstractObj e d r h q g σ x n|) ''
      learningBox k b) := by
    obtain ⟨n₀, hn₀⟩ := nonempty_learningBox hb
    exact le_trans (abs_nonneg _) (le_csSup ⟨ε / 2, fun _ ⟨n, hn, hy⟩ ↦
      hy ▸ (hM₀ M hM n hn).le⟩ ⟨n₀, hn₀, rfl⟩)
  rw [abs_of_nonneg hnn]
  exact (csSup_le hne fun y ⟨n, hn, hy⟩ ↦ hy ▸ (hM₀ M hM n hn).le).trans_lt (half_lt_self hε)

/-- Simultaneous almost-sure uniform convergence of `saaObj ... ζ M x n` to `abstractObj ... x n`
over finite `X × learningBox k b`. -/
theorem saaObj_uniform_convergence_finite_ae {m k : ℕ} (e b : ℝ) (hb : 0 ≤ b) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (hh : ∀ j, IsLearningStdDev (h j))
    (q : Fin k → Fin m → ℝ) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ)
    {σ : Fin k → ℝ} (hσ : ∀ j, 0 < σ j) {X : Set (EuclideanSpace ℝ (Fin m))} (hX_fin : X.Finite) :
    ∀ᵐ ζ ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1),
      ∀ ε > 0, ∀ᶠ M in atTop, ∀ x ∈ X, ∀ n ∈ learningBox k b,
        |saaObj e d r h q g σ ζ M x n - abstractObj e d r h q g σ x n| < ε := by
  have hall : ∀ x : hX_fin.toFinset,
      ∀ᵐ ζ ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1),
        ∀ ε > 0, ∀ᶠ M in atTop, ∀ n ∈ learningBox k b,
          |saaObj e d r h q g σ ζ M x.1 n - abstractObj e d r h q g σ x.1 n| < ε :=
    fun x ↦ (saaObj_uniform_convergence_ae e b hb d r hh q g hσ x.1).mono fun _ hζ ↦ hζ.1
  rw [← ae_all_iff] at hall
  refine hall.mono fun ζ hζ ε hε ↦ ?_
  have hev : ∀ x ∈ hX_fin.toFinset, ∀ᶠ M in atTop, ∀ n ∈ learningBox k b,
      |saaObj e d r h q g σ ζ M x n - abstractObj e d r h q g σ x n| < ε :=
    fun x hx ↦ hζ ⟨x, hx⟩ ε hε
  rw [← Finset.eventually_all] at hev
  exact hev.mono fun M hM x hx n hn ↦ hM x (hX_fin.mem_toFinset.2 hx) n hn

/-! ### Probability-One Events for Subdifferential Consistency (`lem:saa_subdiff_consistency`) -/

private noncomputable def maxAbsPrefix (ζ : ℕ → ℝ) (M : ℕ) : ℝ :=
  if h : M = 0 then 0 else
    (Finset.range M).sup' ⟨0, Finset.mem_range.2 (Nat.pos_of_ne_zero h)⟩ fun t ↦ |ζ t|

private lemma abs_le_maxAbsPrefix {ζ : ℕ → ℝ} {M t : ℕ} (ht : t < M) :
    |ζ t| ≤ maxAbsPrefix ζ M := by
  have hM : M ≠ 0 := by omega
  simp only [maxAbsPrefix, hM, ↓reduceDIte]
  exact Finset.le_sup' (fun s ↦ |ζ s|) (Finset.mem_range.2 ht)

private lemma ae_pairwise_ne_and_ne_zero_gaussianPi :
    ∀ᵐ ζ ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1),
      (∀ t : ℕ, ζ t ≠ 0) ∧ (∀ t₁ t₂ : ℕ, t₁ ≠ t₂ → ζ t₁ ≠ ζ t₂) := by
  let P := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  have hns : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h0 : ∀ᵐ ζ ∂P, ∀ t : ℕ, ζ t ≠ 0 := by
    rw [ae_all_iff]; intro t
    have hset : {ζ : ℕ → ℝ | ¬ ζ t ≠ 0} = (fun ζ : ℕ → ℝ ↦ ζ t) ⁻¹' {0} := by ext ζ; simp
    rw [ae_iff, hset, ← Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton 0),
      Measure.infinitePi_map_eval]
    exact @measure_singleton _ _ (gaussianReal 0 1) hns 0
  have hne : ∀ᵐ ζ ∂P, ∀ p : ℕ × ℕ, p.1 ≠ p.2 → ζ p.1 ≠ ζ p.2 := by
    rw [ae_all_iff]; intro p
    by_cases hp : p.1 ≠ p.2
    · exact (TauCeti.Probability.ae_eval_ne_eval_infinitePi
        (fun _ : ℕ ↦ gaussianReal 0 1) hp).mono fun _ h _ ↦ h
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hp
  exact h0.and (hne.mono fun _ h t₁ t₂ hne ↦ h (t₁, t₂) hne)

private lemma tendsto_maxAbsPrefix_div_zero_ae :
    ∀ᵐ ζ ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1),
      Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * maxAbsPrefix ζ M) atTop (𝓝 0) := by
  have hSLLN : ∀ᵐ ζ ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1),
      Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, |ζ t|) atTop
        (𝓝 (∫ z : ℝ, |z| ∂gaussianReal 0 1)) := by
    simpa [smul_eq_mul] using
      TauCeti.Probability.strong_law_ae_infinitePi (gaussianReal 0 1)
        (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
  refine hSLLN.mono fun ζ hζ ↦ ?_
  let μ : ℝ := ∫ z : ℝ, |z| ∂gaussianReal 0 1
  have htail : Tendsto (fun t : ℕ ↦ |ζ t| / ((t : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℕ ↦ ((t + 1 : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), |ζ s|)
        atTop (𝓝 μ) := hζ.comp (tendsto_add_atTop_nat 1)
    have hratio : Tendsto (fun t : ℕ ↦ (t : ℝ) / ((t : ℝ) + 1)) atTop (𝓝 1) := by
      have hdiv : (fun t : ℕ ↦ (t : ℝ) / ((t : ℝ) + 1)) = fun t : ℕ ↦ 1 - ((t : ℝ) + 1)⁻¹ := by
        ext t
        field_simp [(Nat.cast_add_one_pos t).ne']
        ring
      rw [hdiv]
      have ht1 : Tendsto (fun t : ℕ ↦ (t : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp ht1)
    have h2 : Tendsto (fun t : ℕ ↦
        ((t : ℝ) / ((t : ℝ) + 1)) * ((t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, |ζ s|)) atTop (𝓝 (1 * μ)) :=
      hratio.mul hζ
    rw [one_mul] at h2
    have hsub : Tendsto (fun t : ℕ ↦
        (((t + 1 : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), |ζ s|) -
          ((t : ℝ) / ((t : ℝ) + 1)) * ((t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, |ζ s|))
        atTop (𝓝 (μ - μ)) := h1.sub h2
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.2 ht
    have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    rw [Finset.sum_range_succ, Nat.cast_add_one]
    field_simp [ht_pos.ne', ht1_pos.ne']
    ring
  rw [Metric.tendsto_atTop] at htail ⊢
  intro ε hε
  obtain ⟨T, hT⟩ := htail (ε / 2) (half_pos hε)
  let C : ℝ := ∑ t ∈ Finset.range T, |ζ t|
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C / (ε / 2))
  refine ⟨max (max T 1) N₀, fun M hM ↦ ?_⟩
  have hM_pos_nat : 0 < M := (le_max_right T 1).trans ((le_max_left _ _).trans hM)
  have hMN₀ : N₀ ≤ M := (le_max_right _ _).trans hM
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 hM_pos_nat
  have hM_ne : M ≠ 0 := by omega
  have hne_M : (Finset.range M).Nonempty := ⟨0, Finset.mem_range.2 hM_pos_nat⟩
  have hC_lt : C / (M : ℝ) < ε / 2 := by
    have hN₀_lt : C / (ε / 2) < M := hN₀.trans_le (Nat.cast_le.2 hMN₀)
    have h1 : C < (M : ℝ) * (ε / 2) := (div_lt_iff₀ (half_pos hε)).1 hN₀_lt
    exact (div_lt_iff₀ hM_pos).2 (by linarith)
  have hsup_lt : (M : ℝ)⁻¹ * maxAbsPrefix ζ M < ε := by
    simp only [maxAbsPrefix, hM_ne, ↓reduceDIte]
    have hsup_lt' : (Finset.range M).sup' hne_M (fun t ↦ |ζ t|) < (M : ℝ) * ε := by
      rw [Finset.sup'_lt_iff]
      intro s hs
      have hs_lt : s < M := Finset.mem_range.1 hs
      by_cases hsT : s < T
      · have hs_le : |ζ s| ≤ C :=
          Finset.single_le_sum (f := fun t ↦ |ζ t|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_range.2 hsT)
        have hlt : |ζ s| / M < ε :=
          (div_le_div_of_nonneg_right hs_le hM_pos.le).trans_lt (hC_lt.trans (half_lt_self hε))
        exact ((div_lt_iff₀ hM_pos).1 hlt).trans_eq (mul_comm _ _)
      · push Not at hsT
        have hs1 : |ζ s| / ((s : ℝ) + 1) < ε / 2 := by
          have hts := hT s hsT
          rwa [Real.dist_eq, sub_zero,
            abs_of_nonneg (div_nonneg (abs_nonneg _) (Nat.cast_add_one_pos s).le)] at hts
        have hs1_mul : |ζ s| < (ε / 2) * ((s : ℝ) + 1) :=
          (div_lt_iff₀ (Nat.cast_add_one_pos s)).1 hs1
        have hsM : (s : ℝ) + 1 ≤ M := by exact_mod_cast hs_lt
        calc |ζ s| < (ε / 2) * ((s : ℝ) + 1) := hs1_mul
          _ ≤ (ε / 2) * M := mul_le_mul_of_nonneg_left hsM (half_pos hε).le
          _ < ε * M := mul_lt_mul_of_pos_right (half_lt_self hε) hM_pos
          _ = M * ε := mul_comm _ _
    calc (M : ℝ)⁻¹ * (Finset.range M).sup' _ (fun t ↦ |ζ t|) < (M : ℝ)⁻¹ * ((M : ℝ) * ε) := by
          convert mul_lt_mul_of_pos_left hsup_lt' (inv_pos.2 hM_pos)
      _ = ε := by field_simp [hM_pos.ne']
  have hnn : 0 ≤ (M : ℝ)⁻¹ * maxAbsPrefix ζ M := by
    simp only [maxAbsPrefix, hM_ne, ↓reduceDIte]
    exact mul_nonneg (inv_nonneg.2 hM_pos.le)
      (Finset.le_sup'_of_le (fun t ↦ |ζ t|) (Finset.mem_range.2 hM_pos_nat) (abs_nonneg _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact hsup_lt

private noncomputable def posIndSum (ζ : ℕ → ℝ) (M : ℕ) (z : ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, if 0 < ζ t + z then max 0 (ζ t) else 0

private noncomputable def negIndSum (ζ : ℕ → ℝ) (M : ℕ) (z : ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, if 0 < ζ t + z then max 0 (-ζ t) else 0

private noncomputable def posIndExp (z : ℝ) : ℝ :=
  if z ≤ 0 then gaussianPDFReal 0 1 z else gaussianPDFReal 0 1 0

private noncomputable def negIndExp (z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else gaussianPDFReal 0 1 0 - gaussianPDFReal 0 1 z

private lemma monotone_ite_add_pos (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t) (ζ : ℕ → ℝ) (M : ℕ) :
    Monotone fun z : ℝ ↦ (M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, if 0 < ζ t + z then f t else 0 := by
  intro z₁ z₂ hz
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_)
    (inv_nonneg.2 (Nat.cast_nonneg M))
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 (by linarith)) h2
  · exact hf t
  · exact le_rfl

private lemma monotone_posIndSum (ζ : ℕ → ℝ) (M : ℕ) : Monotone (posIndSum ζ M) :=
  monotone_ite_add_pos (fun t ↦ max 0 (ζ t)) (fun _ ↦ le_max_left _ _) ζ M

private lemma monotone_negIndSum (ζ : ℕ → ℝ) (M : ℕ) : Monotone (negIndSum ζ M) :=
  monotone_ite_add_pos (fun t ↦ max 0 (-ζ t)) (fun _ ↦ le_max_left _ _) ζ M

private lemma continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  rw [show gaussianPDFReal 0 1 = fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) from
    funext TauCeti.Probability.gaussianPDFReal_zero_one]
  fun_prop

private lemma continuous_posIndExp : Continuous posIndExp :=
  continuous_if_le continuous_id continuous_const
    continuous_gaussianPDFReal_zero_one.continuousOn continuousOn_const fun _ hx ↦ by subst hx; rfl

private lemma continuous_negIndExp : Continuous negIndExp := by
  have heq : negIndExp = fun z ↦ posIndExp z - gaussianPDFReal 0 1 z := by
    ext z; dsimp [negIndExp, posIndExp]; split_ifs <;> ring
  rw [heq]; exact continuous_posIndExp.sub continuous_gaussianPDFReal_zero_one

private lemma monotone_posIndExp : Monotone posIndExp := by
  intro z₁ z₂ hz
  have hanti := TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1
  dsimp [posIndExp]
  split_ifs with h1 h2 h2
  · rw [← TauCeti.Probability.gaussianPDFReal_zero_neg 1 z₁,
      ← TauCeti.Probability.gaussianPDFReal_zero_neg 1 z₂]
    exact hanti (show (0 : ℝ) ≤ -z₂ by linarith) (show (0 : ℝ) ≤ -z₁ by linarith) (by linarith)
  · rw [← TauCeti.Probability.gaussianPDFReal_zero_neg 1 z₁]
    exact hanti le_rfl (show (0 : ℝ) ≤ -z₁ by linarith) (by linarith)
  · exact absurd (hz.trans h2) h1
  · exact le_rfl

private lemma monotone_negIndExp : Monotone negIndExp := by
  intro z₁ z₂ hz
  have hanti := TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1
  dsimp [negIndExp]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact sub_nonneg.2 (hanti le_rfl (by linarith : (0 : ℝ) ≤ z₂) (by linarith))
  · exact absurd (hz.trans h2) h1
  · exact sub_le_sub_left (hanti (by linarith : (0 : ℝ) ≤ z₁) (by linarith : (0 : ℝ) ≤ z₂) hz) _

private lemma integrable_ite_add_pos {f : ℝ → ℝ} (hf_m : Measurable f)
    (hf_bd : ∀ ζ, |f ζ| ≤ |ζ|) (z : ℝ) :
    Integrable (fun ζ : ℝ ↦ if 0 < ζ + z then f ζ else 0) (gaussianReal 0 1) := by
  refine (TauCeti.Probability.integrable_abs_gaussianReal 0 1).mono'
    (Measurable.ite (measurableSet_lt measurable_const (measurable_id.add_const z))
      hf_m measurable_const).aestronglyMeasurable
    (ae_of_all _ fun ζ ↦ ?_)
  rw [Real.norm_eq_abs]; split_ifs
  · exact hf_bd ζ
  · simp

private lemma integrable_posInd_gaussianReal (z : ℝ) :
    Integrable (fun ζ : ℝ ↦ if 0 < ζ + z then max 0 ζ else 0) (gaussianReal 0 1) :=
  integrable_ite_add_pos (measurable_const.max measurable_id) (fun ζ ↦ by
    rw [abs_of_nonneg (le_max_left _ _)]; exact max_le (abs_nonneg _) (le_abs_self _)) z

private lemma integrable_negInd_gaussianReal (z : ℝ) :
    Integrable (fun ζ : ℝ ↦ if 0 < ζ + z then max 0 (-ζ) else 0) (gaussianReal 0 1) :=
  integrable_ite_add_pos (measurable_const.max measurable_id.neg) (fun ζ ↦ by
    rw [abs_of_nonneg (le_max_left _ _)]; exact max_le (abs_nonneg _) (neg_le_abs _)) z

private lemma integral_posInd_gaussianReal (z : ℝ) :
    ∫ ζ : ℝ, (if 0 < ζ + z then max 0 ζ else 0) ∂gaussianReal 0 1 = posIndExp z := by
  dsimp [posIndExp]
  split_ifs with hz
  · have heq : (fun ζ : ℝ ↦ if 0 < ζ + z then max 0 ζ else 0) =
        fun ζ : ℝ ↦ if 0 < ζ + z then ζ else 0 := by
      ext ζ; split_ifs with h
      · exact max_eq_right (by linarith)
      · rfl
    rw [heq, ← gaussianPDFReal_eq_integral_indicator_mul z]
  · push Not at hz
    have heq : (fun ζ : ℝ ↦ if 0 < ζ + z then max 0 ζ else 0) =
        fun ζ : ℝ ↦ if 0 < ζ + 0 then ζ else 0 := by
      ext ζ
      by_cases h0 : 0 < ζ
      · have h1 : 0 < ζ + z := by linarith
        have h2 : 0 < ζ + 0 := by linarith
        simp only [h1, h2, ↓reduceIte, max_eq_right h0.le]
      · have hle : ζ ≤ 0 := not_lt.1 h0
        have h2 : ¬ 0 < ζ + 0 := by linarith
        by_cases h1 : 0 < ζ + z <;> simp only [h1, h2, ↓reduceIte, max_eq_left hle]
    rw [heq, ← gaussianPDFReal_eq_integral_indicator_mul 0]

private lemma integral_negInd_gaussianReal (z : ℝ) :
    ∫ ζ : ℝ, (if 0 < ζ + z then max 0 (-ζ) else 0) ∂gaussianReal 0 1 = negIndExp z := by
  have heq : (fun ζ : ℝ ↦ if 0 < ζ + z then max 0 (-ζ) else 0) =
      fun ζ : ℝ ↦ (if 0 < ζ + z then max 0 ζ else 0) - (if 0 < ζ + z then ζ else 0) := by
    ext ζ; split_ifs with h
    · rcases le_total 0 ζ with h0 | h0
      · rw [max_eq_right h0, max_eq_left (by linarith : -ζ ≤ 0)]; ring
      · rw [max_eq_left h0, max_eq_right (by linarith : 0 ≤ -ζ)]; ring
    · ring
  have hint0 : Integrable (fun ζ : ℝ ↦ if 0 < ζ + z then ζ else 0) (gaussianReal 0 1) :=
    integrable_ite_add_pos measurable_id (fun _ ↦ le_rfl) z
  rw [heq, integral_sub (integrable_posInd_gaussianReal z) hint0,
    integral_posInd_gaussianReal z, ← gaussianPDFReal_eq_integral_indicator_mul z]
  dsimp [negIndExp, posIndExp]
  split_ifs <;> ring

private lemma tendsto_uniform_on_Icc_of_monotone_rat {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf_mono : ∀ M, Monotone (f M)) (hg_cont : Continuous g) (hg_mono : Monotone g)
    (hconv : ∀ r : ℚ, Tendsto (fun M ↦ f M (r : ℝ)) atTop (𝓝 (g (r : ℝ)))) (R : ℝ) :
    ∀ ε > 0, ∀ᶠ M in atTop, ∀ z ∈ Set.Icc (-R) R, |f M z - g z| < ε := by
  intro ε hε
  by_cases hR : 0 ≤ R
  · have huc : UniformContinuousOn g (Set.Icc (-R - 1) (R + 1)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (half_pos hε)
    obtain ⟨K, hK⟩ : ∃ K : ℕ, 1 ≤ K ∧ (1 : ℝ) / K < min 1 δ := by
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt (lt_min one_pos hδ_pos)
      exact ⟨K + 1, Nat.succ_le_succ (Nat.zero_le _), by simpa [Nat.cast_add_one] using hK⟩
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK.1
    let lo : ℤ := ⌊-R * K⌋
    let hi : ℤ := ⌈R * K⌉ + 1
    let pts : Finset ℤ := Finset.Icc lo hi
    have hM_pts : ∀ᶠ M in atTop, ∀ j ∈ pts,
        |f M (((j : ℚ) / (K : ℚ) : ℚ) : ℝ) - g (((j : ℚ) / (K : ℚ) : ℚ) : ℝ)| < ε / 2 := by
      rw [Finset.eventually_all]
      intro j _
      exact (hconv ((j : ℚ) / (K : ℚ))).eventually (Metric.ball_mem_nhds _ (half_pos hε))
    refine hM_pts.mono fun M hM z hz ↦ ?_
    let j₀ : ℤ := ⌊z * K⌋
    have hj₀_lo : lo ≤ j₀ := Int.floor_mono (mul_le_mul_of_nonneg_right hz.1 hK_pos.le)
    have hj₀_hi : j₀ ≤ ⌈R * K⌉ :=
      (Int.floor_le_ceil _).trans (Int.ceil_mono (mul_le_mul_of_nonneg_right hz.2 hK_pos.le))
    have hj₀_mem : j₀ ∈ pts := Finset.mem_Icc.2 ⟨hj₀_lo, hj₀_hi.trans (by omega)⟩
    have hj1_mem : j₀ + 1 ∈ pts := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    let q₁ : ℝ := (((j₀ : ℚ) / (K : ℚ) : ℚ) : ℝ)
    let q₂ : ℝ := ((((j₀ + 1 : ℤ) : ℚ) / (K : ℚ) : ℚ) : ℝ)
    have hq1_eq : q₁ = (j₀ : ℝ) / K := by push_cast [q₁]; rfl
    have hq2_eq : q₂ = ((j₀ : ℝ) + 1) / K := by push_cast [q₂]; rfl
    have hq1_le : q₁ ≤ z := by
      rw [hq1_eq, div_le_iff₀ hK_pos]
      exact Int.floor_le (z * K)
    have hq2_ge : z ≤ q₂ := by
      rw [hq2_eq, le_div_iff₀ hK_pos]
      exact (Int.lt_floor_add_one (z * K)).le
    have hq2_sub_q1 : q₂ - q₁ = 1 / K := by
      rw [hq1_eq, hq2_eq]
      ring
    have hq1_mem : q₁ ∈ Set.Icc (-R - 1) (R + 1) := by
      refine ⟨?_, ?_⟩
      · have h1 : -R - 1 ≤ z - 1 / K := by linarith [hz.1, hK.2, lt_min_iff.1 hK.2 |>.1]
        have h2 : z - 1 / K ≤ q₁ := by linarith [hq2_sub_q1, hq2_ge]
        linarith
      · exact hq1_le.trans (by linarith [hz.2])
    have hq2_mem : q₂ ∈ Set.Icc (-R - 1) (R + 1) := by
      refine ⟨?_, ?_⟩
      · exact (by linarith [hz.1] : -R - 1 ≤ z).trans hq2_ge
      · have h1 : z + 1 / K ≤ R + 1 := by linarith [hz.2, hK.2, lt_min_iff.1 hK.2 |>.1]
        have h2 : q₂ ≤ z + 1 / K := by linarith [hq2_sub_q1, hq1_le]
        linarith
    have hdist_q : dist q₂ q₁ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hq1_le, hq2_ge]), hq2_sub_q1]
      exact lt_of_lt_of_le hK.2 (min_le_right _ _)
    have hg_diff : |g q₂ - g q₁| < ε / 2 := hδ q₂ hq2_mem q₁ hq1_mem hdist_q
    have hg_1 : g q₁ ≤ g z := hg_mono hq1_le
    have hg_2 : g z ≤ g q₂ := hg_mono hq2_ge
    have hf_1 : f M q₁ ≤ f M z := hf_mono M hq1_le
    have hf_2 : f M z ≤ f M q₂ := hf_mono M hq2_ge
    have h_m1 := abs_lt.1 (hM j₀ hj₀_mem)
    have h_m2 := abs_lt.1 (hM (j₀ + 1) hj1_mem)
    have h_g_nonneg : 0 ≤ g q₂ - g q₁ := sub_nonneg.2 (hg_mono (hq1_le.trans hq2_ge))
    rw [abs_of_nonneg h_g_nonneg] at hg_diff
    rw [abs_lt]
    constructor <;> linarith
  · push Not at hR
    refine Filter.Eventually.of_forall fun M z hz ↦ ?_
    linarith [hz.1, hz.2]

private lemma tendsto_indMul_uniform_Icc_ae :
    ∀ᵐ ζ ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1),
      ∀ R : ℝ, ∀ ε > 0, ∀ᶠ (M : ℕ) in atTop, ∀ z ∈ Set.Icc (-R) R,
        |(M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, (if 0 < ζ t + z then ζ t else 0) -
          gaussianPDFReal 0 1 z| < ε := by
  let P := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  have hpos_rat : ∀ᵐ ζ ∂P, ∀ r : ℚ,
      Tendsto (fun M ↦ posIndSum ζ M (r : ℝ)) atTop (𝓝 (posIndExp (r : ℝ))) := by
    rw [ae_all_iff]
    intro r
    have hsl := TauCeti.Probability.strong_law_ae_infinitePi (gaussianReal 0 1)
      (integrable_posInd_gaussianReal (r : ℝ))
    rw [integral_posInd_gaussianReal (r : ℝ)] at hsl
    simpa [posIndSum, smul_eq_mul] using hsl
  have hneg_rat : ∀ᵐ ζ ∂P, ∀ r : ℚ,
      Tendsto (fun M ↦ negIndSum ζ M (r : ℝ)) atTop (𝓝 (negIndExp (r : ℝ))) := by
    rw [ae_all_iff]
    intro r
    have hsl := TauCeti.Probability.strong_law_ae_infinitePi (gaussianReal 0 1)
      (integrable_negInd_gaussianReal (r : ℝ))
    rw [integral_negInd_gaussianReal (r : ℝ)] at hsl
    simpa [negIndSum, smul_eq_mul] using hsl
  filter_upwards [hpos_rat, hneg_rat] with ζ hpos hneg R ε hε
  have hp := tendsto_uniform_on_Icc_of_monotone_rat (monotone_posIndSum ζ) continuous_posIndExp
    monotone_posIndExp hpos R (ε / 2) (half_pos hε)
  have hn := tendsto_uniform_on_Icc_of_monotone_rat (monotone_negIndSum ζ) continuous_negIndExp
    monotone_negIndExp hneg R (ε / 2) (half_pos hε)
  filter_upwards [hp, hn] with M hpM hnM z hz
  have hsum_eq : (M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, (if 0 < ζ t + z then ζ t else 0) =
      posIndSum ζ M z - negIndSum ζ M z := by
    dsimp [posIndSum, negIndSum]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs with h
    · rcases le_total 0 (ζ t) with ht | ht
      · rw [max_eq_right ht, max_eq_left (by linarith : -ζ t ≤ 0)]; ring
      · rw [max_eq_left ht, max_eq_right (by linarith : 0 ≤ -ζ t)]; ring
    · ring
  have hexp_eq : gaussianPDFReal 0 1 z = posIndExp z - negIndExp z := by
    dsimp [posIndExp, negIndExp]
    split_ifs <;> ring
  rw [hsum_eq, hexp_eq]
  have h1 := hpM z hz
  have h2 := hnM z hz
  calc |(posIndSum ζ M z - negIndSum ζ M z) - (posIndExp z - negIndExp z)|
      = |(posIndSum ζ M z - posIndExp z) - (negIndSum ζ M z - negIndExp z)| := by ring_nf
    _ ≤ |posIndSum ζ M z - posIndExp z| + |negIndSum ζ M z - negIndExp z| := abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-! ### Smooth Extension & Subdifferential Consistency (`lem:saa_subdiff_consistency`) -/

private noncomputable def subproblemSmoothExt {m : ℕ} (d : ℝ) (h : ℝ → ℝ → ℝ) (q : Fin m → ℝ)
    (g : Fin m → ℝ) (σ t : ℝ) : ℝ :=
  if 0 ≤ t then customerSubproblemObj d h q g σ t
  else customerSubproblemObj d h q g σ 0 +
    (d + derivWithin (fun u ↦ h u σ) (Set.Ici 0) 0 * customerSumA h q g σ 0) * t

private noncomputable def subproblemSmoothExtDeriv {m : ℕ} (d : ℝ) (h : ℝ → ℝ → ℝ)
    (q : Fin m → ℝ) (g : Fin m → ℝ) (σ t : ℝ) : ℝ :=
  if 0 ≤ t then d + derivWithin (fun u ↦ h u σ) (Set.Ici 0) t * customerSumA h q g σ t
  else d + derivWithin (fun u ↦ h u σ) (Set.Ici 0) 0 * customerSumA h q g σ 0

private lemma continuous_subproblemSmoothExtDeriv {m : ℕ} (d : ℝ) {h : ℝ → ℝ → ℝ}
    (q : Fin m → ℝ) (g : Fin m → ℝ) {σ : ℝ} (hh : IsLearningStdDev h) (hσ : 0 < σ) :
    Continuous (subproblemSmoothExtDeriv d h q g σ) := by
  have hcont_d : ContinuousOn (derivWithin (fun u ↦ h u σ) (Set.Ici 0)) (Set.Ici 0) :=
    (hh.2.2.2.1 σ hσ).continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  have hcont_h : ContinuousOn (fun u ↦ h u σ) (Set.Ici 0) := (hh.2.2.2.1 σ hσ).continuousOn
  have hcont_A : ContinuousOn (fun t ↦ customerSumA h q g σ t) (Set.Ici 0) := by
    change ContinuousOn (fun t ↦ ∑ i : Fin m, q i * gaussianPDFReal 0 1 (g i / h t σ)) (Set.Ici 0)
    refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul ?_
    exact continuous_gaussianPDFReal_zero_one.continuousOn.comp
      (continuousOn_const.div hcont_h fun t ht ↦ (hh.1 σ hσ t ht).ne')
      fun _ _ ↦ Set.mem_univ _
  have hcont_Ici : ContinuousOn
      (fun t ↦ d + derivWithin (fun u ↦ h u σ) (Set.Ici 0) t * customerSumA h q g σ t)
      (Set.Ici 0) := continuousOn_const.add (hcont_d.mul hcont_A)
  have heq : subproblemSmoothExtDeriv d h q g σ = fun t ↦ if t ≤ 0 then
      d + derivWithin (fun u ↦ h u σ) (Set.Ici 0) 0 * customerSumA h q g σ 0
      else d + derivWithin (fun u ↦ h u σ) (Set.Ici 0) t * customerSumA h q g σ t := by
    ext t
    dsimp [subproblemSmoothExtDeriv]
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · simp [hlt.le, not_le.2 hlt]
    · simp
    · simp [not_le.2 hgt, hgt.le]
  rw [heq]
  refine continuous_if_le continuous_id continuous_const continuousOn_const hcont_Ici
    fun t ht ↦ ?_
  subst ht; rfl

private lemma hasDerivAt_subproblemSmoothExt {m : ℕ} (d : ℝ) {h : ℝ → ℝ → ℝ} (q : Fin m → ℝ)
    (g : Fin m → ℝ) {σ : ℝ} (hh : IsLearningStdDev h) (hσ : 0 < σ) (t : ℝ) :
    HasDerivAt (subproblemSmoothExt d h q g σ) (subproblemSmoothExtDeriv d h q g σ t) t := by
  let c0 := customerSubproblemObj d h q g σ 0
  let m0 := d + derivWithin (fun u ↦ h u σ) (Set.Ici 0) 0 * customerSumA h q g σ 0
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have haff : HasDerivAt (fun u ↦ c0 + m0 * u) m0 t := by
      simpa using ((hasDerivAt_id t).const_mul m0).const_add c0
    have hev : (fun u ↦ c0 + m0 * u) =ᶠ[𝓝 t] subproblemSmoothExt d h q g σ :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun u (hu : u < 0) ↦ by
        simp [subproblemSmoothExt, c0, m0, not_le.2 hu]
    simpa [subproblemSmoothExtDeriv, not_le.2 hlt, m0] using haff.congr_of_eventuallyEq hev.symm
  · have hright : HasDerivWithinAt (subproblemSmoothExt d h q g σ) m0 (Set.Ici 0) 0 :=
      (hasDerivWithinAt_customerSubproblemObj d q g hh hσ le_rfl).congr
        (fun u hu ↦ by simp [subproblemSmoothExt, Set.mem_Ici.1 hu])
        (by simp [subproblemSmoothExt])
    have hleft : HasDerivWithinAt (subproblemSmoothExt d h q g σ) m0 (Set.Iic 0) 0 := by
      have hl0 : HasDerivWithinAt (fun u ↦ c0 + m0 * u) m0 (Set.Iic 0) 0 := by
        simpa using ((hasDerivWithinAt_id (0 : ℝ) (Set.Iic 0)).const_mul m0).const_add c0
      refine hl0.congr (fun u hu ↦ ?_) (by simp [subproblemSmoothExt, c0])
      rcases eq_or_lt_of_le (Set.mem_Iic.1 hu) with rfl | hu_lt
      · simp [subproblemSmoothExt, c0]
      · simp [subproblemSmoothExt, c0, m0, not_le.2 hu_lt]
    have hu := hleft.union hright
    rw [Set.Iic_union_Ici] at hu
    simpa [subproblemSmoothExtDeriv, m0] using hasDerivWithinAt_univ.1 hu
  · have hr := (hasDerivWithinAt_customerSubproblemObj d q g hh hσ hgt.le).hasDerivAt
      (Ici_mem_nhds hgt)
    have hev : customerSubproblemObj d h q g σ =ᶠ[𝓝 t] subproblemSmoothExt d h q g σ :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun u (hu : 0 < u) ↦ by
        simp [subproblemSmoothExt, hu.le]
    simpa [subproblemSmoothExtDeriv, hgt.le] using hr.congr_of_eventuallyEq hev.symm

private lemma contDiff_subproblemSmoothExt {m : ℕ} (d : ℝ) {h : ℝ → ℝ → ℝ} (q : Fin m → ℝ)
    (g : Fin m → ℝ) {σ : ℝ} (hh : IsLearningStdDev h) (hσ : 0 < σ) :
    ContDiff ℝ 1 (subproblemSmoothExt d h q g σ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_subproblemSmoothExt d q g hh hσ t).differentiableAt, ?_⟩
  rw [show deriv (subproblemSmoothExt d h q g σ) = subproblemSmoothExtDeriv d h q g σ from
    funext fun t ↦ (hasDerivAt_subproblemSmoothExt d q g hh hσ t).deriv]
  exact continuous_subproblemSmoothExtDeriv d q g hh hσ

private lemma frechet_1d_subgradient_bound {m k : ℕ} {b : ℝ} (e : ℝ) (_hb_pos : 0 < b)
    (d : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ}
    (hh : ∀ j, IsLearningStdDev (h j)) (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ} (hσ : ∀ j, 0 < σ j)
    (ζ : ℕ → ℝ) (hζ_inj : ∀ t₁ t₂ : ℕ, t₁ ≠ t₂ → ζ t₁ ≠ ζ t₂)
    (M : ℕ) (x : EuclideanSpace ℝ (Fin m))
    (L : Fin k → ℝ) (hL : ∀ j, 0 ≤ L j ∧ ∀ t₁ ∈ Set.Icc 0 b, ∀ t₂ ∈ Set.Icc 0 b,
      |h j t₁ (σ j) - h j t₂ (σ j)| ≤ L j * |t₁ - t₂|)
    {u : EuclideanSpace ℝ (Fin k)} {w : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ}
    (hw : w ∈ VariationalAnalysis.frechetSubdiff
      (fun n ↦ (saaObj e d r h q g σ ζ M x n : EReal) +
        VariationalAnalysis.charIndicator (learningBox k b) n) u)
    (j : Fin k) :
    ∃ η ∈ VariationalAnalysis.innerFrechetNormalCone (Set.Icc 0 b) (u j),
      |w (EuclideanSpace.single j 1) - (d j + (M : ℝ)⁻¹ * ∑ t ∈ Finset.range M,
          ∑ i : Fin m, q j i * derivWithin (fun τ ↦ h j τ (σ j)) (Set.Ici 0) (u j) *
            (if 0 < ζ t + g j i x / h j (u j) (σ j) then ζ t else 0)) - η| ≤
        (M : ℝ)⁻¹ * maxAbsPrefix ζ M * (∑ i : Fin m, |q j i|) * L j := by
  have hu_mem : u ∈ learningBox k b := by
    by_contra hnot
    exact hw.2.1 (by simp [VariationalAnalysis.charIndicator_of_notMem hnot])
  have huj : u j ∈ Set.Icc 0 b := hu_mem j
  have hhj_pos : 0 < h j (u j) (σ j) := (hh j).1 (σ j) (hσ j) (u j) huj.1
  let H' : ℝ := derivWithin (fun τ ↦ h j τ (σ j)) (Set.Ici 0) (u j)
  let Sj : ℝ := d j + (M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, ∑ i : Fin m,
    q j i * H' * (if 0 < ζ t + g j i x / h j (u j) (σ j) then ζ t else 0)
  let Ej : ℝ := (M : ℝ)⁻¹ * maxAbsPrefix ζ M * (∑ i : Fin m, |q j i|) * L j
  let ej : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single j 1
  have hej_norm : ‖ej‖ = 1 := by simp [ej, PiLp.norm_single]
  have hF_diff : ∀ t ∈ Set.Icc (0 : ℝ) b,
      saaObj e d r h q g σ ζ M x (u + (t - u j) • ej) - saaObj e d r h q g σ ζ M x u =
        d j * (t - u j) + (M : ℝ)⁻¹ * ∑ s ∈ Finset.range M, ∑ i : Fin m,
          q j i * (max 0 (ζ s * h j t (σ j) + g j i x) -
            max 0 (ζ s * h j (u j) (σ j) + g j i x)) := by
    intro t ht
    let y := u + (t - u j) • ej
    have hy_mem : y ∈ learningBox k b := fun l ↦ by
      by_cases hlj : l = j
      · subst hlj; simpa [y, ej] using ht
      · simpa [y, ej, hlj] using hu_mem l
    have hyj : y j = t := by simp [y, ej]
    have hyl : ∀ l ≠ j, y l = u l := fun l hlj ↦ by simp [y, ej, hlj]
    rw [saaObj_def, saaObj_def,
      saaNonlinearObj_eq_avg_saaSampleTerm h q g hh hσ ζ M x hy_mem,
      saaNonlinearObj_eq_avg_saaSampleTerm h q g hh hσ ζ M x hu_mem]
    have hlin : (∑ l : Fin k, d l * y l) - ∑ l : Fin k, d l * u l = d j * (t - u j) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j
        (fun l _ hlj ↦ by rw [hyl l hlj, sub_self])
        (fun hj' ↦ absurd (Finset.mem_univ j) hj')]
      rw [hyj]; ring
    have hnonlin : ∑ s ∈ Finset.range M, saaSampleTerm h q g σ x (ζ s) y -
        ∑ s ∈ Finset.range M, saaSampleTerm h q g σ x (ζ s) u =
        ∑ s ∈ Finset.range M, ∑ i : Fin m, q j i *
          (max 0 (ζ s * h j t (σ j) + g j i x) - max 0 (ζ s * h j (u j) (σ j) + g j i x)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [saaSampleTerm]
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j
        (fun l _ hlj ↦ by rw [hyl l hlj, sub_self])
        (fun hj' ↦ absurd (Finset.mem_univ j) hj')]
      rw [hyj, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hmul : (M : ℝ)⁻¹ * ∑ s ∈ Finset.range M, saaSampleTerm h q g σ x (ζ s) y -
        (M : ℝ)⁻¹ * ∑ s ∈ Finset.range M, saaSampleTerm h q g σ x (ζ s) u =
        (M : ℝ)⁻¹ * ∑ s ∈ Finset.range M, ∑ i : Fin m, q j i *
          (max 0 (ζ s * h j t (σ j) + g j i x) - max 0 (ζ s * h j (u j) (σ j) + g j i x)) := by
      rw [← mul_sub, hnonlin]
    change (e + ∑ l : Fin k, d l * y l + inner ℝ r x + _) -
      (e + ∑ l : Fin k, d l * u l + inner ℝ r x + _) = _
    linarith [hlin, hmul]
  let isKink (s : ℕ) (i : Fin m) : Prop := ζ s * h j (u j) (σ j) + g j i x = 0
  have hhd_h : HasDerivWithinAt (fun τ ↦ h j τ (σ j)) H' (Set.Icc 0 b) (u j) :=
    (((hh j).2.2.2.1 (σ j) (hσ j)).contDiffWithinAt huj.1).differentiableWithinAt
      one_ne_zero |>.hasDerivWithinAt.mono Set.Icc_subset_Ici_self
  let nonKink (t : ℝ) : ℝ := d j * (t - u j) + (M : ℝ)⁻¹ * ∑ s ∈ Finset.range M, ∑ i : Fin m,
    if isKink s i then 0 else q j i * (max 0 (ζ s * h j t (σ j) + g j i x) -
      max 0 (ζ s * h j (u j) (σ j) + g j i x))
  let kink (t : ℝ) : ℝ := (M : ℝ)⁻¹ * ∑ s ∈ Finset.range M, ∑ i : Fin m,
    if isKink s i then q j i * (max 0 (ζ s * h j t (σ j) + g j i x) -
      max 0 (ζ s * h j (u j) (σ j) + g j i x)) else 0
  have hnk_deriv : HasDerivWithinAt nonKink Sj (Set.Icc 0 b) (u j) := by
    have hterm : ∀ s ∈ Finset.range M, ∀ i ∈ (Finset.univ : Finset (Fin m)),
        HasDerivWithinAt (fun t : ℝ ↦ if isKink s i then 0 else q j i *
            (max 0 (ζ s * h j t (σ j) + g j i x) - max 0 (ζ s * h j (u j) (σ j) + g j i x)))
          (q j i * H' * (if 0 < ζ s + g j i x / h j (u j) (σ j) then ζ s else 0))
          (Set.Icc 0 b) (u j) := by
      intro s _ i _
      by_cases hk : isKink s i
      · have h0 : (0 < ζ s + g j i x / h j (u j) (σ j)) ↔ False := by
          rw [iff_false, not_lt]
          have hval : ζ s + g j i x / h j (u j) (σ j) = 0 := by
            have hk' : ζ s * h j (u j) (σ j) + g j i x = 0 := hk
            field_simp [hhj_pos.ne']
            rw [hk', mul_zero]
          linarith
        simp only [hk, ↓reduceIte, h0, mul_zero]
        exact hasDerivWithinAt_const (u j) (Set.Icc 0 b) 0
      · have hcont_j : ContinuousWithinAt (fun τ ↦ ζ s * h j τ (σ j) + g j i x)
            (Set.Icc 0 b) (u j) :=
          (continuousWithinAt_const.mul hhd_h.continuousWithinAt).add continuousWithinAt_const
        rcases lt_or_gt_of_ne hk with hneg | hpos
        · have h0 : ¬ 0 < ζ s + g j i x / h j (u j) (σ j) := by
            rw [not_lt, ← mul_le_mul_iff_left₀ hhj_pos]
            calc (ζ s + g j i x / h j (u j) (σ j)) * h j (u j) (σ j) =
                  ζ s * h j (u j) (σ j) + g j i x := by field_simp [hhj_pos.ne']
              _ ≤ 0 * h j (u j) (σ j) := by linarith
          simp only [hk, ↓reduceIte, h0, mul_zero]
          have hev : (fun t : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝[Set.Icc 0 b] (u j)]
              fun t ↦ q j i * (max 0 (ζ s * h j t (σ j) + g j i x) -
                max 0 (ζ s * h j (u j) (σ j) + g j i x)) := by
            refine (hcont_j.eventually (Iio_mem_nhds hneg)).mono fun t (ht : _ < 0) ↦ ?_
            simp [max_eq_left ht.le, max_eq_left hneg.le]
          exact (hasDerivWithinAt_const (u j) (Set.Icc 0 b) 0).congr_of_eventuallyEq
            hev.symm (by simp)
        · have h0 : 0 < ζ s + g j i x / h j (u j) (σ j) := by
            rw [← mul_lt_mul_iff_left₀ hhj_pos]
            calc 0 * h j (u j) (σ j) = 0 := zero_mul _
              _ < ζ s * h j (u j) (σ j) + g j i x := hpos
              _ = (ζ s + g j i x / h j (u j) (σ j)) * h j (u j) (σ j) := by
                  field_simp [hhj_pos.ne']
          simp only [hk, ↓reduceIte, h0]
          have hd_pos : HasDerivWithinAt (fun t ↦ q j i * (ζ s * (h j t (σ j) - h j (u j) (σ j))))
              (q j i * H' * ζ s) (Set.Icc 0 b) (u j) :=
            (((hhd_h.sub_const _).const_mul (ζ s)).const_mul (q j i)).congr_deriv (by ring)
          have hev : (fun t ↦ q j i * (ζ s * (h j t (σ j) - h j (u j) (σ j)))) =ᶠ[
                𝓝[Set.Icc 0 b] (u j)]
              fun t ↦ q j i * (max 0 (ζ s * h j t (σ j) + g j i x) -
                max 0 (ζ s * h j (u j) (σ j) + g j i x)) := by
            refine (hcont_j.eventually (Ioi_mem_nhds hpos)).mono fun t (ht : 0 < _) ↦ ?_
            dsimp only
            rw [max_eq_right ht.le, max_eq_right hpos.le]
            ring
          exact hd_pos.congr_of_eventuallyEq hev.symm (by simp)
    have hsum_d := (HasDerivWithinAt.fun_sum fun s hs ↦ HasDerivWithinAt.fun_sum fun i hi ↦
      hterm s hs i hi).const_mul ((M : ℝ)⁻¹)
    have hlin_d : HasDerivWithinAt (fun t : ℝ ↦ d j * (t - u j)) (d j) (Set.Icc 0 b) (u j) := by
      simpa using ((hasDerivWithinAt_id (u j) (Set.Icc 0 b)).sub_const _).const_mul (d j)
    exact hlin_d.add hsum_d
  have hL_nn : 0 ≤ L j := (hL j).1
  have hmax_nn : 0 ≤ maxAbsPrefix ζ M := by
    by_cases hM0 : M = 0
    · simp [maxAbsPrefix, hM0]
    · exact (abs_nonneg _).trans (abs_le_maxAbsPrefix (Nat.pos_of_ne_zero hM0))
  have hkink_bd : ∀ t ∈ Set.Icc (0 : ℝ) b, |kink t| ≤ Ej * |t - u j| := by
    intro t ht
    dsimp [kink]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg M)), Finset.sum_comm]
    calc (M : ℝ)⁻¹ * |∑ i : Fin m, ∑ s ∈ Finset.range M,
          if isKink s i then q j i * (max 0 (ζ s * h j t (σ j) + g j i x) -
            max 0 (ζ s * h j (u j) (σ j) + g j i x)) else 0|
        ≤ (M : ℝ)⁻¹ * ∑ i : Fin m, |∑ s ∈ Finset.range M,
            if isKink s i then q j i * (max 0 (ζ s * h j t (σ j) + g j i x) -
              max 0 (ζ s * h j (u j) (σ j) + g j i x)) else 0| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (inv_nonneg.2 (Nat.cast_nonneg M))
      _ ≤ (M : ℝ)⁻¹ * ∑ i : Fin m, maxAbsPrefix ζ M * |q j i| * L j * |t - u j| := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
            (inv_nonneg.2 (Nat.cast_nonneg M))
          let F_i := (Finset.range M).filter fun s ↦ isKink s i
          have hcard : F_i.card ≤ 1 := Finset.card_le_one.2 fun s₁ hs₁ s₂ hs₂ ↦ by
            have hk1 : isKink s₁ i := (Finset.mem_filter.1 hs₁).2
            have hk2 : isKink s₂ i := (Finset.mem_filter.1 hs₂).2
            by_contra hne
            have heq_mul : ζ s₁ * h j (u j) (σ j) = ζ s₂ * h j (u j) (σ j) := by
              dsimp [isKink] at hk1 hk2; linarith
            exact hζ_inj s₁ s₂ hne (mul_right_cancel₀ hhj_pos.ne' heq_mul)
          rw [show (∑ s ∈ Finset.range M,
              if isKink s i then q j i * (max 0 (ζ s * h j t (σ j) + g j i x) -
                max 0 (ζ s * h j (u j) (σ j) + g j i x)) else 0) =
              ∑ s ∈ F_i, q j i * (max 0 (ζ s * h j t (σ j) + g j i x) -
                max 0 (ζ s * h j (u j) (σ j) + g j i x)) from (Finset.sum_filter _ _).symm]
          calc |∑ s ∈ F_i, q j i * (max 0 (ζ s * h j t (σ j) + g j i x) -
                  max 0 (ζ s * h j (u j) (σ j) + g j i x))|
              ≤ ∑ s ∈ F_i, |q j i * (max 0 (ζ s * h j t (σ j) + g j i x) -
                  max 0 (ζ s * h j (u j) (σ j) + g j i x))| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _s ∈ F_i, maxAbsPrefix ζ M * |q j i| * L j * |t - u j| := by
                refine Finset.sum_le_sum fun s hs ↦ ?_
                have hsM : s < M := Finset.mem_range.1 (Finset.mem_filter.1 hs).1
                rw [abs_mul]
                have hm : |max 0 (ζ s * h j t (σ j) + g j i x) -
                    max 0 (ζ s * h j (u j) (σ j) + g j i x)| ≤
                    maxAbsPrefix ζ M * L j * |t - u j| := by
                  refine (abs_max_zero_sub_max_zero_le _ _).trans ?_
                  rw [show (ζ s * h j t (σ j) + g j i x) - (ζ s * h j (u j) (σ j) + g j i x) =
                    ζ s * (h j t (σ j) - h j (u j) (σ j)) by ring, abs_mul]
                  calc |ζ s| * |h j t (σ j) - h j (u j) (σ j)|
                      ≤ maxAbsPrefix ζ M * (L j * |t - u j|) :=
                        mul_le_mul (abs_le_maxAbsPrefix hsM) ((hL j).2 t ht (u j) huj)
                          (abs_nonneg _) hmax_nn
                    _ = _ := by ring
                exact (mul_le_mul_of_nonneg_left hm (abs_nonneg _)).trans_eq (by ring)
            _ = (F_i.card : ℝ) * (maxAbsPrefix ζ M * |q j i| * L j * |t - u j|) := by simp
            _ ≤ 1 * (maxAbsPrefix ζ M * |q j i| * L j * |t - u j|) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
            _ = maxAbsPrefix ζ M * |q j i| * L j * |t - u j| := one_mul _
      _ = Ej * |t - u j| := by
          dsimp [Ej]
          simp_rw [← Finset.sum_mul]
          rw [← Finset.mul_sum]
          ring
  have hsum_split : ∀ t ∈ Set.Icc (0 : ℝ) b,
      saaObj e d r h q g σ ζ M x (u + (t - u j) • ej) - saaObj e d r h q g σ ζ M x u =
        nonKink t + kink t := fun t ht ↦ by
    rw [hF_diff t ht]
    dsimp [nonKink, kink]
    rw [show (∑ s ∈ Finset.range M, ∑ i : Fin m, q j i *
          (max 0 (ζ s * h j t (σ j) + g j i x) - max 0 (ζ s * h j (u j) (σ j) + g j i x))) =
        (∑ s ∈ Finset.range M, ∑ i : Fin m, if isKink s i then 0 else q j i *
          (max 0 (ζ s * h j t (σ j) + g j i x) - max 0 (ζ s * h j (u j) (σ j) + g j i x))) +
        (∑ s ∈ Finset.range M, ∑ i : Fin m, if isKink s i then q j i *
          (max 0 (ζ s * h j t (σ j) + g j i x) - max 0 (ζ s * h j (u j) (σ j) + g j i x))
          else 0) by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hsi : isKink s i <;> simp [hsi]]
    ring
  have hnk_0 : nonKink (u j) = 0 := by simp [nonKink]
  have hsl' : Tendsto (fun t ↦ (t - u j)⁻¹ * nonKink t) (𝓝[Set.Icc 0 b \ {u j}] (u j))
      (𝓝 Sj) :=
    (hasDerivWithinAt_iff_tendsto_slope.1 hnk_deriv).congr'
      (Eventually.of_forall fun t ↦ by simp [slope_def_field, hnk_0, div_eq_inv_mul])
  have hr_bound : u j < b → w ej - Sj ≤ Ej := fun hlt_b ↦ by
    rw [le_iff_forall_pos_lt_add]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hsub₁⟩ := (VariationalAnalysis.mem_frechetSubdiff_iff_exists_pos.1 hw).2.2
      (ε / 4) (by positivity)
    obtain ⟨δ₂, hδ₂, hslope₂⟩ := Metric.tendsto_nhdsWithin_nhds.1 hsl' (ε / 4) (by positivity)
    let δ : ℝ := min (min δ₁ δ₂) (b - u j)
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (sub_pos.2 hlt_b)
    have ⟨hδ₁', hδ₂', hδb'⟩ : δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ b - u j :=
      ⟨(min_le_left _ _).trans (min_le_left _ _),
        (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
    let t : ℝ := u j + δ / 2
    have ht_eq : t = u j + δ / 2 := rfl
    have ht_mem : t ∈ Set.Icc (0 : ℝ) b := ⟨by linarith [huj.1], by linarith⟩
    have ht_gt : u j < t := by linarith
    have ht_dist : dist t (u j) < δ₂ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht_gt)]; linarith
    have hnk_lt := abs_lt.1 (by simpa [Real.dist_eq] using hslope₂ ⟨ht_mem, ht_gt.ne'⟩ ht_dist)
    have hnorm_y : ‖(u + (t - u j) • ej) - u‖ < δ₁ := by
      rw [add_sub_cancel_left, norm_smul, hej_norm, mul_one, Real.norm_eq_abs,
        abs_of_pos (sub_pos.2 ht_gt)]
      linarith
    have hy_mem : u + (t - u j) • ej ∈ learningBox k b := fun l ↦ by
      by_cases hlj : l = j
      · subst hlj; simpa [ej] using ht_mem
      · simpa [ej, hlj] using hu_mem l
    have hfq := hsub₁ (u + (t - u j) • ej) hnorm_y
    simp only [VariationalAnalysis.charIndicator_of_mem hu_mem,
      VariationalAnalysis.charIndicator_of_mem hy_mem, add_zero,
      EReal.toReal_coe, EReal.coe_le_coe_iff] at hfq
    rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, hej_norm, mul_one, Real.norm_eq_abs,
      abs_of_pos (sub_pos.2 ht_gt)] at hfq
    have hsplit := hsum_split t ht_mem
    have hk_le : kink t ≤ Ej * (t - u j) :=
      (le_abs_self _).trans ((hkink_bd t ht_mem).trans (by rw [abs_of_pos (sub_pos.2 ht_gt)]))
    have hnk_le : nonKink t ≤ (Sj + ε / 4) * (t - u j) := by
      have hpos_tu : 0 < t - u j := sub_pos.2 ht_gt
      have h := mul_lt_mul_of_pos_left (show (t - u j)⁻¹ * nonKink t < Sj + ε / 4 by
        linarith [hnk_lt.2]) hpos_tu
      rw [← mul_assoc, mul_inv_cancel₀ hpos_tu.ne', one_mul] at h
      linarith [h]
    have hmul_le : (t - u j) * w ej - (ε / 4) * (t - u j) ≤ (Sj + ε / 4 + Ej) * (t - u j) := by
      linarith
    have htu_ne : t - u j ≠ 0 := (sub_pos.2 ht_gt).ne'
    have hw_le : w ej - ε / 4 ≤ Sj + ε / 4 + Ej := by
      simpa [mul_div_cancel_right₀ _ htu_ne, sub_div, mul_div_cancel_left₀ _ htu_ne] using
        div_le_div_of_nonneg_right hmul_le (sub_pos.2 ht_gt).le
    linarith
  have hl_bound : 0 < u j → -Ej ≤ w ej - Sj := fun hgt_0 ↦ by
    rw [show -Ej ≤ w ej - Sj ↔ Sj - w ej ≤ Ej by constructor <;> intro h <;> linarith,
      le_iff_forall_pos_lt_add]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hsub₁⟩ := (VariationalAnalysis.mem_frechetSubdiff_iff_exists_pos.1 hw).2.2
      (ε / 4) (by positivity)
    obtain ⟨δ₂, hδ₂, hslope₂⟩ := Metric.tendsto_nhdsWithin_nhds.1 hsl' (ε / 4) (by positivity)
    let δ : ℝ := min (min δ₁ δ₂) (u j)
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hgt_0
    have ⟨hδ₁', hδ₂', hδu'⟩ : δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ u j :=
      ⟨(min_le_left _ _).trans (min_le_left _ _),
        (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
    let t : ℝ := u j - δ / 2
    have ht_eq : t = u j - δ / 2 := rfl
    have ht_mem : t ∈ Set.Icc (0 : ℝ) b := ⟨by linarith, by linarith [huj.2]⟩
    have ht_lt : t < u j := by linarith
    have ht_dist : dist t (u j) < δ₂ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 ht_lt)]; linarith
    have hnk_lt := abs_lt.1 (by simpa [Real.dist_eq] using hslope₂ ⟨ht_mem, ht_lt.ne⟩ ht_dist)
    have hnorm_y : ‖(u + (t - u j) • ej) - u‖ < δ₁ := by
      rw [add_sub_cancel_left, norm_smul, hej_norm, mul_one, Real.norm_eq_abs,
        abs_of_neg (sub_neg.2 ht_lt)]
      linarith
    have hy_mem : u + (t - u j) • ej ∈ learningBox k b := fun l ↦ by
      by_cases hlj : l = j
      · subst hlj; simpa [ej] using ht_mem
      · simpa [ej, hlj] using hu_mem l
    have hfq := hsub₁ (u + (t - u j) • ej) hnorm_y
    simp only [VariationalAnalysis.charIndicator_of_mem hu_mem,
      VariationalAnalysis.charIndicator_of_mem hy_mem, add_zero,
      EReal.toReal_coe, EReal.coe_le_coe_iff] at hfq
    rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, hej_norm, mul_one, Real.norm_eq_abs,
      abs_of_neg (sub_neg.2 ht_lt)] at hfq
    have hsplit := hsum_split t ht_mem
    have hk_le : kink t ≤ Ej * (u j - t) :=
      (le_abs_self _).trans ((hkink_bd t ht_mem).trans
        (by rw [abs_of_neg (sub_neg.2 ht_lt), neg_sub]))
    have hnk_le : nonKink t ≤ -(Sj - ε / 4) * (u j - t) := by
      have h1 : Sj - ε / 4 < (t - u j)⁻¹ * nonKink t := by linarith [hnk_lt.1]
      have hneg_tu : t - u j < 0 := sub_neg.2 ht_lt
      have h2 := mul_lt_mul_of_neg_left h1 hneg_tu
      rw [← mul_assoc, mul_inv_cancel₀ hneg_tu.ne, one_mul] at h2
      linarith
    have hmul_le : (u j - t) * (Sj - w ej - ε / 2) ≤ (u j - t) * Ej := by linarith
    have hut_pos : 0 < u j - t := sub_pos.2 ht_lt
    have h1 : Sj - w ej - ε / 2 ≤ Ej := by
      simpa [mul_div_cancel_left₀ _ hut_pos.ne'] using
        div_le_div_of_nonneg_right hmul_le hut_pos.le
    linarith
  have hEj_nn : 0 ≤ Ej :=
    mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg M)) hmax_nn)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) hL_nn
  by_cases hu0 : u j = 0
  · refine ⟨min (w ej - Sj) 0, ?_, ?_⟩
    · rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
      refine ⟨huj, fun ε hε ↦ ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩⟩
      simp only [RCLike.inner_apply, conj_trivial]
      have h1 : (y - u j) * min (w ej - Sj) 0 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith [hy.1, hu0]) (min_le_right _ _)
      exact h1.trans (mul_nonneg hε.le (norm_nonneg _))
    · have hle : w ej - Sj ≤ Ej := hr_bound (by linarith)
      have heq_min : w ej - Sj - min (w ej - Sj) 0 = max 0 (w ej - Sj) := by
        rcases le_total (w ej - Sj) 0 with hle0 | hge0
        · rw [min_eq_left hle0, max_eq_left hle0, sub_self]
        · rw [min_eq_right hge0, max_eq_right hge0, sub_zero]
      rw [heq_min, abs_of_nonneg (le_max_left _ _)]
      exact max_le hEj_nn hle
  · have hu_pos : 0 < u j := lt_of_le_of_ne huj.1 (Ne.symm hu0)
    by_cases hub : u j = b
    · refine ⟨max (w ej - Sj) 0, ?_, ?_⟩
      · rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
        refine ⟨huj, fun ε hε ↦ ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩⟩
        simp only [RCLike.inner_apply, conj_trivial]
        have h1 : (y - u j) * max (w ej - Sj) 0 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith [hy.2, hub]) (le_max_right _ _)
        exact h1.trans (mul_nonneg hε.le (norm_nonneg _))
      · have hge : -Ej ≤ w ej - Sj := hl_bound hu_pos
        have heq_max : w ej - Sj - max (w ej - Sj) 0 = min (w ej - Sj) 0 := by
          rcases le_total (w ej - Sj) 0 with hle0 | hge0
          · rw [max_eq_right hle0, sub_zero, min_eq_left hle0]
          · rw [max_eq_left hge0, sub_self, min_eq_right hge0]
        rw [heq_max, abs_of_nonpos (min_le_right _ _)]
        exact neg_le.2 (le_min hge (by linarith))
    · refine ⟨0, VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff.2 huj, ?_⟩
      rw [sub_zero, abs_le]
      exact ⟨hl_bound hu_pos, hr_bound (lt_of_le_of_ne huj.2 hub)⟩

private lemma tendsto_of_dist_lt_one_div_add_one {E : Type*} [PseudoMetricSpace E]
    {a b : ℕ → E} {l : E} (hb : Tendsto b atTop (𝓝 l))
    (hdist : ∀ᶠ M in atTop, dist (a M) (b M) < 1 / ((M : ℝ) + 1)) :
    Tendsto a atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop] at hb ⊢
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨K₂, hK₂⟩ := hb (ε / 2) (half_pos hε)
  obtain ⟨K₃, hK₃⟩ := eventually_atTop.1 hdist
  refine ⟨max (max K₁ K₂) K₃, fun M hM ↦ ?_⟩
  have h1 : dist (a M) (b M) < ε / 2 := (hK₃ M ((le_max_right _ _).trans hM)).trans
    ((by gcongr; exact (le_max_left K₁ K₂).trans ((le_max_left _ _).trans hM) :
      (1 : ℝ) / ((M : ℝ) + 1) ≤ 1 / ((K₁ : ℝ) + 1)).trans_lt hK₁)
  have h2 : dist (b M) l < ε / 2 := hK₂ M ((le_max_right K₁ K₂).trans ((le_max_left _ _).trans hM))
  exact ((dist_triangle _ _ _).trans_lt (add_lt_add h1 h2)).trans_eq (add_halves ε)

/-- **Lemma 12 (`lem:saa_subdiff_consistency`, subsequence form)**: on a single probability-one
event under `Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1`, for every `φ : ℕ → ℕ` with
`φ t → ∞` and every convergent sequence `(nSeq, vSeq)` with
`vSeq t ∈ ∂_n(F_{φ t}(x, ·) + i_N)(nSeq t)` eventually, the limit satisfies
`vBar ∈ ∂_n(F(x, ·) + i_N)(nBar)`. -/
theorem saaObj_subdiff_consistency_subseq_ae {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (hh : ∀ j, IsLearningStdDev (h j))
    (q : Fin k → Fin m → ℝ) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ)
    {σ : Fin k → ℝ} (hσ : ∀ j, 0 < σ j) (x : EuclideanSpace ℝ (Fin m)) :
    ∀ᵐ ζ ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1),
      ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ (nSeq : ℕ → EuclideanSpace ℝ (Fin k)) (vSeq : ℕ → EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)
        (nBar : EuclideanSpace ℝ (Fin k)) (vBar : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ),
        (∀ᶠ t in atTop, vSeq t ∈ VariationalAnalysis.limitingSubdiff
          (fun n ↦ (saaObj e d r h q g σ ζ (φ t) x n : EReal) +
            VariationalAnalysis.charIndicator (learningBox k b) n) (nSeq t)) →
        Tendsto nSeq atTop (𝓝 nBar) →
        Tendsto vSeq atTop (𝓝 vBar) →
        vBar ∈ VariationalAnalysis.limitingSubdiff
          (fun n ↦ (abstractObj e d r h q g σ x n : EReal) +
            VariationalAnalysis.charIndicator (learningBox k b) n) nBar := by
  filter_upwards [ae_pairwise_ne_and_ne_zero_gaussianPi, tendsto_maxAbsPrefix_div_zero_ae,
    tendsto_indMul_uniform_Icc_ae] with
      ζ ⟨_, hζ_inj⟩ hMax hInd φ hφ nSeq vSeq nBar vBar hev hn_lim hv_lim
  let N := learningBox k b
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hev
  have hn_mem : ∀ t ≥ M₀, nSeq t ∈ N := fun t ht ↦ by
    by_contra hnot
    exact (hM₀ t ht).2.1 (by simp [N, VariationalAnalysis.charIndicator_of_notMem hnot])
  have hnBar_mem : nBar ∈ N :=
    (isClosed_learningBox k b).mem_of_tendsto hn_lim (eventually_atTop.2 ⟨M₀, hn_mem⟩)
  have hb : 0 ≤ b ∨ k = 0 := if hk : k = 0 then Or.inr hk else
    Or.inl (let j0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩; (hnBar_mem j0).1.trans (hnBar_mem j0).2)
  let proj : Fin k → (EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) := fun j ↦ EuclideanSpace.proj j
  let Ftilde : EuclideanSpace ℝ (Fin k) → ℝ := fun n ↦
    e + inner ℝ r x +
      ∑ j : Fin k, subproblemSmoothExt (d j) (h j) (q j) (fun i ↦ g j i x) (σ j) (n j)
  have hF_tilde_cont : ContDiff ℝ 1 Ftilde :=
    contDiff_const.add (ContDiff.sum fun j _ ↦
      (contDiff_subproblemSmoothExt (d j) (q j) (fun i ↦ g j i x) (hh j) (hσ j)).comp
        (proj j).contDiff)
  have hF_eq : (fun n ↦ (abstractObj e d r h q g σ x n : EReal) +
        VariationalAnalysis.charIndicator N n) =
      fun n ↦ VariationalAnalysis.charIndicator N n + (Ftilde n : EReal) := by
    ext n; rw [add_comm]
    by_cases hn : n ∈ N
    · simp only [VariationalAnalysis.charIndicator_of_mem hn, zero_add, EReal.coe_eq_coe_iff]
      rw [abstractObj_eq_sum_customerSubproblemObj]; dsimp [Ftilde]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by simp [subproblemSmoothExt, (hn j).1]
    · rw [VariationalAnalysis.charIndicator_of_notMem hn]; simp
  have hderiv_Ftilde : ∀ j : Fin k, fderiv ℝ Ftilde nBar (EuclideanSpace.single j 1) =
      subproblemSmoothExtDeriv (d j) (h j) (q j) (fun i ↦ g j i x) (σ j) (nBar j) := by
    intro j
    have hfd_sum := (HasFDerivAt.fun_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin k))) ↦
      ((hasDerivAt_subproblemSmoothExt (d l) (q l) (fun i ↦ g l i x)
        (hh l) (hσ l) (nBar l)).hasFDerivAt).comp nBar (proj l).hasFDerivAt).const_add
      (e + inner ℝ r x)
    change HasFDerivAt Ftilde _ nBar at hfd_sum
    rw [hfd_sum.fderiv]
    simp only [sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    refine (Finset.sum_eq_single j (fun l _ hlj ↦ by simp [proj, EuclideanSpace.proj, hlj])
      (fun hj' ↦ absurd (Finset.mem_univ j) hj')).trans ?_
    simp [proj, EuclideanSpace.proj]
  rw [hF_eq, VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt
    hF_tilde_cont.contDiffAt,
    VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hnBar_mem]
  let grad : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun j ↦
    subproblemSmoothExtDeriv (d j) (h j) (q j) (fun i ↦ g j i x) (σ j) (nBar j)
  let vVec : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun j ↦ vBar (EuclideanSpace.single j 1)
  have hinner_eq : innerSL ℝ (vVec - grad) = vBar - fderiv ℝ Ftilde nBar := by
    ext u
    have hu_sum : u = ∑ j : Fin k, (u j) • EuclideanSpace.single j (1 : ℝ) := by
      ext l; rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply]
      rw [Finset.sum_eq_single l (fun j _ hjl ↦ by simp [Ne.symm hjl])
        (fun hl ↦ absurd (Finset.mem_univ l) hl)]; simp
    conv_rhs => rw [hu_sum]
    simp only [innerSL_apply_apply, sub_apply, map_sum, map_smul, smul_eq_mul,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, hderiv_Ftilde]
    refine Finset.sum_congr rfl fun j _ ↦ by dsimp [vVec, grad]
  rw [← hinner_eq, ← VariationalAnalysis.mem_innerLimitingNormalCone_iff]
  have hbox_eq : N = WithLp.ofLp ⁻¹' (Set.univ.pi fun _ : Fin k ↦ Set.Icc 0 b) := by
    ext n; simp [N, learningBox_def, Pi.le_def, forall_and]
  rw [hbox_eq, VariationalAnalysis.mem_innerLimitingNormalCone_piLp_iff]
  intro j
  have hbj : 0 ≤ b := hb.elim id fun hk ↦ absurd j.isLt (by omega)
  rcases eq_or_lt_of_le hbj with rfl | hb_pos
  · have hn0 : nBar j = 0 := le_antisymm (hnBar_mem j).2 (hnBar_mem j).1
    rw [Set.Icc_self 0, hn0, VariationalAnalysis.innerLimitingNormalCone_singleton_self]; trivial
  · have hex_uw : ∀ t : ℕ, ∃ (uM : EuclideanSpace ℝ (Fin k))
        (wM : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ),
        (M₀ ≤ t → wM ∈ VariationalAnalysis.frechetSubdiff
          (fun n ↦ (saaObj e d r h q g σ ζ (φ t) x n : EReal) +
            VariationalAnalysis.charIndicator N n) uM ∧
          dist uM (nSeq t) < 1 / ((t : ℝ) + 1) ∧ dist wM (vSeq t) < 1 / ((t : ℝ) + 1)) := by
      intro t
      by_cases ht : M₀ ≤ t
      · obtain ⟨_, _, u_seq, w_seq, hmem_seq, hu_seq, _, hw_seq⟩ := hM₀ t ht
        have hpos : (0 : ℝ) < 1 / ((t : ℝ) + 1) := by positivity
        obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 (hu_seq.eventually (Metric.ball_mem_nhds _ hpos))
        obtain ⟨K₂, hK₂⟩ := eventually_atTop.1 (hw_seq.eventually (Metric.ball_mem_nhds _ hpos))
        exact ⟨u_seq (max K₁ K₂), w_seq (max K₁ K₂),
          fun _ ↦ ⟨hmem_seq _, hK₁ _ (le_max_left _ _), hK₂ _ (le_max_right _ _)⟩⟩
      · exact ⟨0, 0, fun h ↦ absurd h ht⟩
    choose uSeq wSeq huw using hex_uw
    have hu_lim : Tendsto uSeq atTop (𝓝 nBar) := tendsto_of_dist_lt_one_div_add_one hn_lim
      (eventually_atTop.2 ⟨M₀, fun t ht ↦ (huw t ht).2.1⟩)
    have hw_lim : Tendsto wSeq atTop (𝓝 vBar) := tendsto_of_dist_lt_one_div_add_one hv_lim
      (eventually_atTop.2 ⟨M₀, fun t ht ↦ (huw t ht).2.2⟩)
    choose L hL using fun l : Fin k ↦ lipschitz_learningStdDev_on_Icc (hh l) (hσ l) hb_pos.le
    have hex_η : ∀ t : ℕ, ∃ η : ℝ, M₀ ≤ t →
        η ∈ VariationalAnalysis.innerFrechetNormalCone (Set.Icc 0 b) (uSeq t j) ∧
        |wSeq t (EuclideanSpace.single j 1) - (d j + (φ t : ℝ)⁻¹ * ∑ s ∈ Finset.range (φ t),
            ∑ i : Fin m, q j i * derivWithin (fun τ ↦ h j τ (σ j)) (Set.Ici 0) (uSeq t j) *
              (if 0 < ζ s + g j i x / h j (uSeq t j) (σ j) then ζ s else 0)) - η| ≤
          (φ t : ℝ)⁻¹ * maxAbsPrefix ζ (φ t) * (∑ i : Fin m, |q j i|) * L j := fun t ↦ by
      by_cases ht : M₀ ≤ t
      · obtain ⟨η, hη1, hη2⟩ := frechet_1d_subgradient_bound e hb_pos d r hh q g hσ ζ hζ_inj (φ t)
          x L hL (huw t ht).1 j
        exact ⟨η, fun _ ↦ ⟨hη1, hη2⟩⟩
      · exact ⟨0, fun h ↦ absurd h ht⟩
    choose ηSeq hηSeq using hex_η
    let R : ℝ := (∑ i : Fin m, |g j i x|) / h j b (σ j) + 1
    have hhb_pos : 0 < h j b (σ j) := (hh j).1 (σ j) (hσ j) b hb_pos.le
    have hR_mem : ∀ u : ℝ, u ∈ Set.Icc 0 b → ∀ i : Fin m,
        g j i x / h j u (σ j) ∈ Set.Icc (-R) R := fun u hu i ↦ by
      have hhu_ge : h j b (σ j) ≤ h j u (σ j) := (hh j).2.2.1 (σ j) (hσ j) hu.1 hb_pos.le hu.2
      refine abs_le.1 ?_
      rw [abs_div, abs_of_pos ((hh j).1 (σ j) (hσ j) u hu.1)]
      calc |g j i x| / h j u (σ j) ≤ |g j i x| / h j b (σ j) :=
            div_le_div_of_nonneg_left (abs_nonneg _) hhb_pos hhu_ge
        _ ≤ (∑ i' : Fin m, |g j i' x|) / h j b (σ j) :=
            div_le_div_of_nonneg_right
              (Finset.single_le_sum (f := fun i' ↦ |g j i' x|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)) hhb_pos.le
        _ ≤ R := by dsimp [R]; linarith
    let Sj (M : ℕ) (u : ℝ) : ℝ := d j + (M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, ∑ i : Fin m,
      q j i * derivWithin (fun τ ↦ h j τ (σ j)) (Set.Ici 0) u *
        (if 0 < ζ t + g j i x / h j u (σ j) then ζ t else 0)
    have hu_mem : ∀ t ≥ M₀, uSeq t ∈ N := fun t ht ↦ by
      by_contra hnot
      exact (huw t ht).1.2.1 (by simp [VariationalAnalysis.charIndicator_of_notMem hnot])
    have huj_ev : ∀ᶠ t in atTop, uSeq t j ∈ Set.Icc 0 b :=
      eventually_atTop.2 ⟨M₀, fun t ht ↦ hu_mem t ht j⟩
    have hS_lim : Tendsto (fun t ↦ Sj (φ t) (uSeq t j)) atTop
        (𝓝 (subproblemSmoothExtDeriv (d j) (h j) (q j) (fun i ↦ g j i x) (σ j) (nBar j))) := by
      have huj_lim : Tendsto (fun t ↦ uSeq t j) atTop (𝓝 (nBar j)) :=
        (proj j).continuous.tendsto _ |>.comp hu_lim
      have hcd_h : ContDiffOn ℝ 1 (fun τ ↦ h j τ (σ j)) (Set.Ici 0) := (hh j).2.2.2.1 (σ j) (hσ j)
      have hhd_lim : Tendsto (fun t ↦ derivWithin (fun τ ↦ h j τ (σ j)) (Set.Ici 0) (uSeq t j))
          atTop (𝓝 (derivWithin (fun τ ↦ h j τ (σ j)) (Set.Ici 0) (nBar j))) :=
        ((hcd_h.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl) (nBar j)
          (hnBar_mem j).1).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ huj_lim
            (huj_ev.mono fun _ h ↦ h.1))
      have hh_lim : Tendsto (fun t ↦ h j (uSeq t j) (σ j)) atTop (𝓝 (h j (nBar j) (σ j))) :=
        (hcd_h.continuousOn (nBar j) (hnBar_mem j).1).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ huj_lim
            (huj_ev.mono fun _ h ↦ h.1))
      have hhn_ne : h j (nBar j) (σ j) ≠ 0 :=
        ((hh j).1 (σ j) (hσ j) (nBar j) (hnBar_mem j).1).ne'
      have hterm_lim : ∀ i : Fin m, Tendsto (fun t ↦
          q j i * derivWithin (fun τ ↦ h j τ (σ j)) (Set.Ici 0) (uSeq t j) *
            ((φ t : ℝ)⁻¹ * ∑ s ∈ Finset.range (φ t),
              (if 0 < ζ s + g j i x / h j (uSeq t j) (σ j) then ζ s else 0))) atTop
          (𝓝 (q j i * derivWithin (fun τ ↦ h j τ (σ j)) (Set.Ici 0) (nBar j) *
            gaussianPDFReal 0 1 (g j i x / h j (nBar j) (σ j)))) := fun i ↦ by
        have hpdf_lim : Tendsto (fun t ↦ gaussianPDFReal 0 1 (g j i x / h j (uSeq t j) (σ j)))
            atTop (𝓝 (gaussianPDFReal 0 1 (g j i x / h j (nBar j) (σ j)))) :=
          (continuous_gaussianPDFReal_zero_one.tendsto _).comp
            (tendsto_const_nhds.div hh_lim hhn_ne)
        have hind_lim : Tendsto (fun t : ℕ ↦ (φ t : ℝ)⁻¹ * ∑ s ∈ Finset.range (φ t),
            (if 0 < ζ s + g j i x / h j (uSeq t j) (σ j) then ζ s else 0)) atTop
            (𝓝 (gaussianPDFReal 0 1 (g j i x / h j (nBar j) (σ j)))) := by
          rw [Metric.tendsto_atTop]; intro ε hε
          obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 ((hφ.eventually (hInd R (ε / 2) (half_pos hε))).and
            ((hpdf_lim.eventually (Metric.ball_mem_nhds _ (half_pos hε))).and huj_ev))
          refine ⟨T₁, fun t ht ↦ ?_⟩
          rcases hT₁ t ht with ⟨hI, hP, huI⟩
          have h1 := hI (g j i x / h j (uSeq t j) (σ j)) (hR_mem (uSeq t j) huI i)
          have h2 : |gaussianPDFReal 0 1 (g j i x / h j (uSeq t j) (σ j)) -
              gaussianPDFReal 0 1 (g j i x / h j (nBar j) (σ j))| < ε / 2 := by
            simpa [Real.dist_eq] using hP
          rw [Real.dist_eq]
          exact (abs_sub_le _ (gaussianPDFReal 0 1 (g j i x / h j (uSeq t j) (σ j))) _).trans_lt
            (by linarith)
        exact (tendsto_const_nhds.mul hhd_lim).mul hind_lim
      have hSj_lim : Tendsto (fun t ↦ Sj (φ t) (uSeq t j)) atTop
          (𝓝 (d j + ∑ i : Fin m, q j i *
            derivWithin (fun τ ↦ h j τ (σ j)) (Set.Ici 0) (nBar j) *
            gaussianPDFReal 0 1 (g j i x / h j (nBar j) (σ j)))) := by
        refine (tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ ↦ hterm_lim i)).congr
          fun t ↦ ?_
        dsimp [Sj]; rw [Finset.sum_comm, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]; ring
      refine hSj_lim.trans_eq ?_; congr 1
      simp only [subproblemSmoothExtDeriv, (hnBar_mem j).1, ↓reduceIte, customerSumA_def,
        Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hwj_lim : Tendsto (fun t ↦ wSeq t (EuclideanSpace.single j 1)) atTop
        (𝓝 (vBar (EuclideanSpace.single j 1))) :=
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.tendsto
        _).comp hw_lim
    have hη_lim : Tendsto ηSeq atTop (𝓝 (vBar (EuclideanSpace.single j 1) -
        subproblemSmoothExtDeriv (d j) (h j) (q j) (fun i ↦ g j i x) (σ j) (nBar j))) := by
      have hdiff_lim := hwj_lim.sub hS_lim
      have herr_lim : Tendsto (fun t : ℕ ↦
          (φ t : ℝ)⁻¹ * maxAbsPrefix ζ (φ t) * (∑ i : Fin m, |q j i|) * L j) atTop (𝓝 0) := by
        simpa using ((hMax.comp hφ).mul_const (∑ i : Fin m, |q j i|)).mul_const (L j)
      rw [Metric.tendsto_atTop] at hdiff_lim herr_lim ⊢
      intro ε hε
      obtain ⟨K₁, hK₁⟩ := hdiff_lim (ε / 2) (half_pos hε)
      obtain ⟨K₂, hK₂⟩ := herr_lim (ε / 2) (half_pos hε)
      refine ⟨max (max K₁ K₂) M₀, fun t ht ↦ ?_⟩
      have h1 := hK₁ t ((le_max_left K₁ K₂).trans ((le_max_left _ _).trans ht))
      have h2 : (φ t : ℝ)⁻¹ * maxAbsPrefix ζ (φ t) * (∑ i : Fin m, |q j i|) * L j < ε / 2 := by
        simpa [Real.dist_eq] using
          (le_abs_self _).trans_lt (hK₂ t ((le_max_right K₁ K₂).trans ((le_max_left _ _).trans ht)))
      have h4 : dist (ηSeq t) (wSeq t (EuclideanSpace.single j 1) - Sj (φ t) (uSeq t j)) <
          ε / 2 := by
        rw [Real.dist_eq, abs_sub_comm]
        exact (hηSeq t ((le_max_right _ _).trans ht)).2.trans_lt h2
      exact ((dist_triangle _ _ _).trans_lt (add_lt_add h4 h1)).trans_eq (add_halves ε)
    exact VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq.2
      ⟨fun t ↦ uSeq (t + M₀) j, fun t ↦ ηSeq (t + M₀),
        fun t ↦ hu_mem (t + M₀) (Nat.le_add_left _ _) j,
        ((proj j).continuous.tendsto _ |>.comp hu_lim).comp (tendsto_add_atTop_nat M₀),
        hη_lim.comp (tendsto_add_atTop_nat M₀),
        fun t ↦ (hηSeq (t + M₀) (Nat.le_add_left _ _)).1⟩

/-- **Lemma 12 (`lem:saa_subdiff_consistency`)**: on a single probability-one event under
`Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1`, for every convergent sequence `(nSeq, vSeq)`
with `vSeq M ∈ ∂_n(F_M(x, ·) + i_N)(nSeq M)` eventually, the limit satisfies
`vBar ∈ ∂_n(F(x, ·) + i_N)(nBar)`. -/
theorem saaObj_subdiff_consistency_ae {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (hh : ∀ j, IsLearningStdDev (h j))
    (q : Fin k → Fin m → ℝ) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ)
    {σ : Fin k → ℝ} (hσ : ∀ j, 0 < σ j) (x : EuclideanSpace ℝ (Fin m)) :
    ∀ᵐ ζ ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1),
      ∀ (nSeq : ℕ → EuclideanSpace ℝ (Fin k)) (vSeq : ℕ → EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)
        (nBar : EuclideanSpace ℝ (Fin k)) (vBar : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ),
        (∀ᶠ M in atTop, vSeq M ∈ VariationalAnalysis.limitingSubdiff
          (fun n ↦ (saaObj e d r h q g σ ζ M x n : EReal) +
            VariationalAnalysis.charIndicator (learningBox k b) n) (nSeq M)) →
        Tendsto nSeq atTop (𝓝 nBar) →
        Tendsto vSeq atTop (𝓝 vBar) →
        vBar ∈ VariationalAnalysis.limitingSubdiff
          (fun n ↦ (abstractObj e d r h q g σ x n : EReal) +
            VariationalAnalysis.charIndicator (learningBox k b) n) nBar :=
  (saaObj_subdiff_consistency_subseq_ae e b d r hh q g hσ x).mono fun _ hζ ↦ hζ id tendsto_id

end Papers.arxiv_2609_37489
