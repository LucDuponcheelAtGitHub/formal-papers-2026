module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Xiong, Nianqiao Phyllis Ju, Vinayak
   Rao, "Statistical Properties of Nonparametric MLE under Laplace Noise", arXiv:2608.25997,
   https://arxiv.org/abs/2608.25997. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25997.HellingerBasic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Countable Rational Mixture Net and Dudley Entropy Bounds

Formalizes the countable rational mixture reduction, Dudley entropy integral estimate, and
elementary Young/algebraic helper inequalities used in the empirical peeling step of
Theorem 5.1 (`main.tex` L1399–1445).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MeasureTheory NNReal Topology

namespace Papers.arxiv_2608_25997

section RationalMixtureNet

private def ratMixIndex : Type := Σ m : ℕ, (Fin m → ℚ) × (Fin m → ℚ)

private instance : Countable ratMixIndex := by
  dsimp only [ratMixIndex]
  infer_instance

private def ratPsiSet {a : ℝ} (b : ℝ) (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (R : ℝ) :
    Set (ℝ → ℝ) :=
  insert 0 <| Set.range (fun idx : {idx : {idx : ratMixIndex //
      (∀ j, (idx.2.1 j : ℝ) ∈ Set.Icc (-a) a) ∧
      (∀ j, 0 ≤ (idx.2.2 j : ℝ)) ∧
      (∑ j, (idx.2.2 j : ℝ) = 1)} //
      hellingerDist (mixtureMeasure b
        (finsetMixture (fun j ↦ ⟨(idx.1.2.1 j : ℝ), idx.2.1 j⟩)
          (fun j ↦ (idx.1.2.2 j : ℝ)) idx.2.2.1 idx.2.2.2)) (mixtureMeasure b g₀) ≤ R} ↦
    mixtureHellingerTransform b
      (finsetMixture (fun j ↦ ⟨(idx.1.1.2.1 j : ℝ), idx.1.2.1 j⟩)
        (fun j ↦ (idx.1.1.2.2 j : ℝ)) idx.1.2.2.1 idx.1.2.2.2) g₀)

/-- Countable set of clamped Hellinger-score functions indexed by rational discrete mixtures within
Hellinger radius `R` of `g₀`. -/
def ratPhiSet {a : ℝ} (b : ℝ) (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (R : ℝ) :
    Set (ℝ → ℝ) :=
  (fun ψ x ↦ clampedHellingerPhi (ψ x)) '' ratPsiSet b g₀ R

/-- Any rational discrete mixture within Hellinger distance `R` induces a member of `ratPhiSet`. -/
theorem ratMixToPhi_mem {a : ℝ} (b : ℝ) (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a)
    (R : ℝ) {m : ℕ} (q w : Fin m → ℚ) (hq : ∀ j, (q j : ℝ) ∈ Set.Icc (-a) a)
    (hw0 : ∀ j, 0 ≤ (w j : ℝ)) (hw1 : ∑ j, (w j : ℝ) = 1)
    (hdist : hellingerDist (mixtureMeasure b (finsetMixture (fun j ↦ ⟨(q j : ℝ), hq j⟩)
      (fun j ↦ (w j : ℝ)) hw0 hw1)) (mixtureMeasure b g₀) ≤ R) :
    (fun x ↦ clampedHellingerPhi (mixtureHellingerTransform b
      (finsetMixture (fun j ↦ ⟨(q j : ℝ), hq j⟩) (fun j ↦ (w j : ℝ)) hw0 hw1) g₀ x)) ∈
      ratPhiSet b g₀ R :=
  ⟨_, Set.mem_insert_of_mem _ ⟨⟨⟨⟨m, q, w⟩, hq, hw0, hw1⟩, hdist⟩, rfl⟩, rfl⟩

/-- Countability of `ratPhiSet`. -/
theorem countable_ratPhiSet {a : ℝ} (b : ℝ) (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a)
    (R : ℝ) : (ratPhiSet b g₀ R).Countable := by
  unfold ratPhiSet ratPsiSet
  exact ((Set.countable_range _).insert 0).image _

/-- Structural characterization of `ratPhiSet` as the image of a countable measurable subset of
`hellingerTransformClass a b g₀` under `clampedHellingerPhi`. -/
theorem exists_ratPsi_for_ratPhiSet {a b : ℝ} (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (R : ℝ) :
    ∃ Ψ_set : Set (ℝ → ℝ),
      Ψ_set.Countable ∧ (0 : ℝ → ℝ) ∈ Ψ_set ∧
      Ψ_set ⊆ hellingerTransformClass a b g₀ ∧
      (∀ ψ ∈ Ψ_set, Measurable ψ) ∧
      (∀ ψ ∈ Ψ_set, ∀ x : ℝ, |clampedHellingerPhi (ψ x)| ≤ 5 / 4) ∧
      (0 ≤ R → ∀ ψ ∈ Ψ_set,
        ∫ x : ℝ, (clampedHellingerPhi (ψ x)) ^ 2 ∂mixtureMeasure b g₀ ≤ (25 / 4) * R ^ 2) ∧
      ratPhiSet b g₀ R = (fun ψ x ↦ clampedHellingerPhi (ψ x)) '' Ψ_set := by
  refine ⟨ratPsiSet b g₀ R, (Set.countable_range _).insert 0,
    by unfold ratPsiSet; exact Set.mem_insert _ _,
    ?_, ?_, fun _ _ _ ↦ abs_clampedHellingerPhi_le _, ?_, rfl⟩
  · rintro ψ hψ
    simp only [ratPsiSet, Set.mem_insert_iff, Set.mem_range] at hψ
    rcases hψ with rfl | ⟨idx, rfl⟩
    · exact mem_hellingerTransformClass_iff.mpr ⟨g₀, funext fun x ↦ by
        simp [mixtureHellingerTransform_def]⟩
    · exact mem_hellingerTransformClass_iff.mpr ⟨_, rfl⟩
  · rintro ψ hψ
    simp only [ratPsiSet, Set.mem_insert_iff, Set.mem_range] at hψ
    rcases hψ with rfl | ⟨idx, rfl⟩
    · exact measurable_const
    · have hmeas_num : Measurable (fun x ↦ mixtureDensity b
          (finsetMixture (fun j ↦ ⟨(idx.1.1.2.1 j : ℝ), idx.1.2.1 j⟩)
            (fun j ↦ (idx.1.1.2.2 j : ℝ)) idx.1.2.2.1 idx.1.2.2.2) x -
          mixtureDensity b g₀ x) :=
        ((continuous_mixtureDensity b _).sub (continuous_mixtureDensity b g₀)).measurable
      have hmeas_den : Measurable (fun x ↦ mixtureDensity b
          (finsetMixture (fun j ↦ ⟨(idx.1.1.2.1 j : ℝ), idx.1.2.1 j⟩)
            (fun j ↦ (idx.1.1.2.2 j : ℝ)) idx.1.2.2.1 idx.1.2.2.2) x +
          mixtureDensity b g₀ x) :=
        ((continuous_mixtureDensity b _).add (continuous_mixtureDensity b g₀)).measurable
      have heq : mixtureHellingerTransform b
          (finsetMixture (fun j ↦ ⟨(idx.1.1.2.1 j : ℝ), idx.1.2.1 j⟩)
            (fun j ↦ (idx.1.1.2.2 j : ℝ)) idx.1.2.2.1 idx.1.2.2.2) g₀ =
          fun x ↦ (mixtureDensity b _ x - mixtureDensity b g₀ x) /
            (mixtureDensity b _ x + mixtureDensity b g₀ x) :=
        funext fun x ↦ mixtureHellingerTransform_def _ _ _ x
      rw [heq]; exact hmeas_num.div hmeas_den
  · intro hR ψ hψ
    simp only [ratPsiSet, Set.mem_insert_iff, Set.mem_range] at hψ
    rcases hψ with rfl | ⟨idx, rfl⟩
    · simp only [Pi.zero_apply, clampedHellingerPhi_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, integral_zero]
      positivity
    · refine (integral_clampedHellingerPhi_sq_le hb
          (finsetMixture (fun j ↦ ⟨(idx.1.1.2.1 j : ℝ), idx.1.2.1 j⟩)
            (fun j ↦ (idx.1.1.2.2 j : ℝ)) idx.1.2.2.1 idx.1.2.2.2) g₀).trans ?_
      have hsq : hellingerSqPaper (mixtureMeasure b
          (finsetMixture (fun j ↦ ⟨(idx.1.1.2.1 j : ℝ), idx.1.2.1 j⟩)
            (fun j ↦ (idx.1.1.2.2 j : ℝ)) idx.1.2.2.1 idx.1.2.2.2))
          (mixtureMeasure b g₀) ≤ R ^ 2 := by
        have h1 := idx.2
        have := pow_le_pow_left₀ (hellingerDist_nonneg _ _) h1 2
        rwa [hellingerDist_def, Real.sq_sqrt (hellingerSqPaper_nonneg _ _)] at this
      exact mul_le_mul_of_nonneg_left hsq (by norm_num)

/-- Measurability of every member of `ratPhiSet`. -/
theorem measurable_ratPhiSet {a b : ℝ} (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (R : ℝ) :
    ∀ f ∈ ratPhiSet b g₀ R, Measurable f := by
  obtain ⟨Ψ_set, _, _, _, hmeas, _, _, heq⟩ := exists_ratPsi_for_ratPhiSet hb g₀ R
  rw [heq]
  rintro _ ⟨ψ, hψ, rfl⟩
  exact continuous_clampedHellingerPhi.measurable.comp (hmeas ψ hψ)

/-- Uniform `L^∞` bound `|f x| ≤ 5 / 4` for `f ∈ ratPhiSet`. -/
theorem abs_le_ratPhiSet {a : ℝ} (b : ℝ) (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a)
    (R : ℝ) : ∀ f ∈ ratPhiSet b g₀ R, ∀ x : ℝ, |f x| ≤ 5 / 4 := by
  rintro _ ⟨ψ, _, rfl⟩ x
  exact abs_clampedHellingerPhi_le (ψ x)

/-- Uniform `L^∞` approximation of `clampedHellingerPhi ∘ ψ_g` by `ratPhiSet b g₀ (3 * δ)`. -/
theorem exists_rat_approx_phi {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hg : hellingerDist (mixtureMeasure b g) (mixtureMeasure b g₀) ≤ 2 * δ) :
    ∃ f ∈ ratPhiSet b g₀ (3 * δ),
      ∀ x : ℝ, |clampedHellingerPhi (mixtureHellingerTransform b g g₀ x) - f x| ≤ ε := by
  let η : ℝ := min (ε / 3) (2 * δ ^ 2)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨m, q, w, hq, hw0, hw1, happrox⟩ := exists_rational_approx_mixtureRatio ha hb g g₀ hη
  have hw0_r : ∀ j, 0 ≤ (w j : ℝ) := fun j ↦ by exact_mod_cast hw0 j
  have hw1_r : ∑ j, (w j : ℝ) = 1 := by exact_mod_cast hw1
  let gq := finsetMixture (fun j ↦ ⟨(q j : ℝ), hq j⟩) (fun j ↦ (w j : ℝ)) hw0_r hw1_r
  have hrat_eq : ∀ x : ℝ, mixtureDensity b gq x / mixtureDensity b g₀ x =
      ∑ j : Fin m, (w j : ℝ) * kernelRatio b g₀ (q j : ℝ) x := fun x ↦ by
    rw [mixtureDensity_finsetMixture, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_div_assoc, kernelRatio_def]
  have hl1_le : l1DensityDist b g gq ≤ η := by
    rw [l1DensityDist_def]
    have hpt : ∀ x : ℝ,
        |mixtureDensity b g x - mixtureDensity b gq x| ≤ η * mixtureDensity b g₀ x := fun x ↦ by
      have h0 := mixtureDensity_pos hb g₀ x
      have h1 := happrox x
      rw [← hrat_eq x, ← sub_div, abs_div, abs_of_pos h0, div_le_iff₀ h0] at h1
      exact h1
    refine (integral_mono (integrable_abs_mixtureDensity_sub b g gq)
      ((integrable_mixtureDensity b g₀).const_mul η) hpt).trans_eq ?_
    rw [integral_const_mul, integral_mixtureDensity hb g₀, mul_one]
  have hh_gq : hellingerDist (mixtureMeasure b gq) (mixtureMeasure b g) ≤ δ := by
    have hh2 : hellingerSqPaper (mixtureMeasure b gq) (mixtureMeasure b g) ≤ δ ^ 2 := by
      rw [hellingerSqPaper_eq hb gq g]
      have hpt : ∀ x : ℝ,
          (Real.sqrt (mixtureDensity b gq x) - Real.sqrt (mixtureDensity b g x)) ^ 2 ≤
            |mixtureDensity b g x - mixtureDensity b gq x| := fun x ↦ by
        have s1 := Real.sqrt_nonneg (mixtureDensity b gq x)
        have s2 := Real.sqrt_nonneg (mixtureDensity b g x)
        have hsq1 := Real.sq_sqrt (mixtureDensity_nonneg b gq x)
        have hsq2 := Real.sq_sqrt (mixtureDensity_nonneg b g x)
        have hmul : mixtureDensity b g x - mixtureDensity b gq x =
            (Real.sqrt (mixtureDensity b g x) - Real.sqrt (mixtureDensity b gq x)) *
              (Real.sqrt (mixtureDensity b g x) + Real.sqrt (mixtureDensity b gq x)) := by nlinarith
        rw [hmul, abs_mul, abs_of_nonneg (add_nonneg s2 s1)]
        have habs_le : |Real.sqrt (mixtureDensity b g x) - Real.sqrt (mixtureDensity b gq x)| ≤
            Real.sqrt (mixtureDensity b g x) + Real.sqrt (mixtureDensity b gq x) :=
          abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        calc (Real.sqrt (mixtureDensity b gq x) - Real.sqrt (mixtureDensity b g x)) ^ 2
            = |Real.sqrt (mixtureDensity b g x) - Real.sqrt (mixtureDensity b gq x)| *
                |Real.sqrt (mixtureDensity b g x) - Real.sqrt (mixtureDensity b gq x)| := by
              rw [← sq_abs, abs_sub_comm, sq]
          _ ≤ |Real.sqrt (mixtureDensity b g x) - Real.sqrt (mixtureDensity b gq x)| *
                (Real.sqrt (mixtureDensity b g x) + Real.sqrt (mixtureDensity b gq x)) :=
              mul_le_mul_of_nonneg_left habs_le (abs_nonneg _)
      have hint_sub := integral_mono (integrable_sq_sqrt_mixtureDensity_sub gq g)
        (integrable_abs_mixtureDensity_sub b g gq) hpt
      rw [← l1DensityDist_def b g gq] at hint_sub
      calc 2⁻¹ *
              ∫ x : ℝ, (Real.sqrt (mixtureDensity b gq x) - Real.sqrt (mixtureDensity b g x)) ^ 2
          ≤ 2⁻¹ * η := mul_le_mul_of_nonneg_left (hint_sub.trans hl1_le) (by norm_num)
        _ ≤ 2⁻¹ * (2 * δ ^ 2) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
        _ = δ ^ 2 := by ring
    rw [hellingerDist_def]
    exact (Real.sqrt_le_sqrt hh2).trans_eq (Real.sqrt_sq hδ.le)
  have hh_g₀ : hellingerDist (mixtureMeasure b gq) (mixtureMeasure b g₀) ≤ 3 * δ := by
    calc hellingerDist (mixtureMeasure b gq) (mixtureMeasure b g₀)
        ≤ hellingerDist (mixtureMeasure b gq) (mixtureMeasure b g) +
            hellingerDist (mixtureMeasure b g) (mixtureMeasure b g₀) :=
          hellingerDist_triangle hb gq g g₀
      _ ≤ δ + 2 * δ := add_le_add hh_gq hg
      _ = 3 * δ := by ring
  refine ⟨_, ratMixToPhi_mem b g₀ (3 * δ) q w hq hw0_r hw1_r hh_g₀, fun x ↦ ?_⟩
  have h1 := clampedHellingerPhi_lipschitz (mixtureHellingerTransform b g g₀ x)
    (mixtureHellingerTransform b gq g₀ x)
  have h2 := abs_mixtureHellingerTransform_sub_le hb g gq g₀ x
  have h3 := happrox x
  rw [← hrat_eq x] at h3
  calc |clampedHellingerPhi (mixtureHellingerTransform b g g₀ x) -
          clampedHellingerPhi (mixtureHellingerTransform b gq g₀ x)|
      ≤ (3 / 2) * |mixtureHellingerTransform b g g₀ x -
          mixtureHellingerTransform b gq g₀ x| := h1
    _ ≤ (3 / 2) * (2 * |mixtureDensity b g x / mixtureDensity b g₀ x -
          mixtureDensity b gq x / mixtureDensity b g₀ x|) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ ≤ (3 / 2) * (2 * η) := by gcongr
    _ ≤ (3 / 2) * (2 * (ε / 3)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two) (by norm_num)
    _ = ε := by ring

end RationalMixtureNet

section EntropyAndYoungHelpers

private lemma coveringNumber_image_lipschitz_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {T : X → Y} {L : ℝ} (hL : 0 < L) {S : Set X}
    (hT : ∀ x ∈ S, ∀ y ∈ S, dist (T x) (T y) ≤ L * dist x y) {r : ℝ} (hr : 0 < r) :
    Metric.coveringNumber (Real.toNNReal (L * r)) (T '' S) ≤
      Metric.coveringNumber (Real.toNNReal r) S := by
  refine le_iInf₂ fun C hCsub ↦ le_iInf fun hCcov ↦ ?_
  have hsub' : T '' C ⊆ T '' S := Set.image_mono hCsub
  have hcov' : Metric.IsCover (Real.toNNReal (L * r)) (T '' S) (T '' C) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall] at hCcov ⊢
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hcC, hxc⟩ := Set.mem_iUnion₂.mp (hCcov hx)
    refine Set.mem_iUnion₂.mpr ⟨T c, ⟨c, hcC, rfl⟩, Metric.mem_closedBall.mpr ?_⟩
    rw [Real.coe_toNNReal _ (mul_pos hL hr).le]
    have hxc' : dist x c ≤ r := by
      simpa [Real.coe_toNNReal r hr.le] using Metric.mem_closedBall.mp hxc
    exact (hT x hx c (hCsub hcC)).trans (mul_le_mul_of_nonneg_left hxc' hL.le)
  exact (hcov'.coveringNumber_le_encard hsub').trans (Set.encard_image_le T C)

/-- Elementary Young bound `β u^{1/3} ≤ u / 4 + 2 β^{3/2}` for `β, u ≥ 0`. -/
theorem mul_rpow_one_third_le {β u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u) :
    β * u ^ (1 / 3 : ℝ) ≤ u / 4 + 2 * β ^ (3 / 2 : ℝ) := by
  let x : ℝ := (u / 4) ^ (1 / 3 : ℝ)
  let y : ℝ := β ^ (1 / 2 : ℝ)
  have hx0 : 0 ≤ x := Real.rpow_nonneg (by positivity) _
  have hx3 : x ^ 3 = u / 4 := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hy2 : y ^ 2 = β := by
    dsimp only [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ]
    norm_num
  have hy3 : y ^ 3 = β ^ (3 / 2 : ℝ) := by
    dsimp only [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ]
    norm_num
  have hcubic : 3 * x * y ^ 2 ≤ x ^ 3 + 2 * y ^ 3 := by
    have h1 : 0 ≤ (x - y) ^ 2 * (x + 2 * y) := mul_nonneg (sq_nonneg _) (by positivity)
    linarith [show (x - y) ^ 2 * (x + 2 * y) = x ^ 3 - 3 * x * y ^ 2 + 2 * y ^ 3 by ring]
  have h4_le : (4 : ℝ) ^ (1 / 3 : ℝ) ≤ 3 := by
    have hpow : ((4 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 ≤ (3 : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_four]; norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
  have hprod : β * u ^ (1 / 3 : ℝ) = (4 : ℝ) ^ (1 / 3 : ℝ) * (x * y ^ 2) := by
    dsimp only [x]
    rw [Real.div_rpow hu zero_le_four, hy2]
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos zero_lt_four _
    field_simp [h4pos.ne']
  have hxy_nn : 0 ≤ x * y ^ 2 := mul_nonneg hx0 (sq_nonneg y)
  calc β * u ^ (1 / 3 : ℝ)
      = (4 : ℝ) ^ (1 / 3 : ℝ) * (x * y ^ 2) := hprod
    _ ≤ 3 * (x * y ^ 2) := mul_le_mul_of_nonneg_right h4_le hxy_nn
    _ = 3 * x * y ^ 2 := by ring
    _ ≤ x ^ 3 + 2 * y ^ 3 := hcubic
    _ = u / 4 + 2 * β ^ (3 / 2 : ℝ) := by rw [hx3, hy3]

/-- Tangent upper bound `√u ≤ u / (2 √M) + √M / 2` for `u ≥ 0`, `M > 0`. -/
theorem sqrt_le_div_add {u M : ℝ} (hu : 0 ≤ u) (hM : 0 < M) :
    Real.sqrt u ≤ u / (2 * Real.sqrt M) + Real.sqrt M / 2 := by
  have hsq : 0 ≤ (Real.sqrt u - Real.sqrt M) ^ 2 := sq_nonneg _
  have hu2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  have hm : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM.le
  have hrm : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have h2rm : 0 < 2 * Real.sqrt M := by positivity
  have hmul : Real.sqrt u * (2 * Real.sqrt M) ≤ u + M := by nlinarith
  calc Real.sqrt u
      = (Real.sqrt u * (2 * Real.sqrt M)) / (2 * Real.sqrt M) := by field_simp [hrm.ne']
    _ ≤ (u + M) / (2 * Real.sqrt M) := div_le_div_of_nonneg_right hmul h2rm.le
    _ = u / (2 * Real.sqrt M) + Real.sqrt M / 2 := by
        rw [add_div]; congr 1; nth_rw 1 [← hm]; rw [sq]; field_simp [hrm.ne']

/-- Tangent upper bound `u^{1/3} ≤ u / (3 M^{2/3}) + (2 / 3) M^{1/3}` for `u ≥ 0`, `M > 0`. -/
theorem rpow_one_third_le_div_add {u M : ℝ} (hu : 0 ≤ u) (hM : 0 < M) :
    u ^ (1 / 3 : ℝ) ≤ u / (3 * M ^ (2 / 3 : ℝ)) + (2 / 3) * M ^ (1 / 3 : ℝ) := by
  let x : ℝ := u ^ (1 / 3 : ℝ)
  let y : ℝ := M ^ (1 / 3 : ℝ)
  have hx3 : x ^ 3 = u := by
    dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num
  have hy2 : y ^ 2 = M ^ (2 / 3 : ℝ) := by
    dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]; norm_num
  have hy3 : y ^ 3 = M := by
    dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]; norm_num
  have hcubic : 3 * x * y ^ 2 ≤ x ^ 3 + 2 * y ^ 3 := by
    have h1 : 0 ≤ (x - y) ^ 2 * (x + 2 * y) := mul_nonneg (sq_nonneg _) (by positivity)
    have h2 : (x - y) ^ 2 * (x + 2 * y) = x ^ 3 - 3 * x * y ^ 2 + 2 * y ^ 3 := by ring
    linarith
  have hy_ne : y ≠ 0 := (Real.rpow_pos_of_pos hM _).ne'
  have h3y2 : 0 < 3 * y ^ 2 := by positivity
  have h4 : x * (3 * y ^ 2) ≤ (u / (3 * y ^ 2) + 2 / 3 * y) * (3 * y ^ 2) := by
    calc x * (3 * y ^ 2) = 3 * x * y ^ 2 := by ring
      _ ≤ x ^ 3 + 2 * y ^ 3 := hcubic
      _ = u + 2 * y ^ 3 := by rw [hx3]
      _ = (u / (3 * y ^ 2) + 2 / 3 * y) * (3 * y ^ 2) := by field_simp [hy_ne]
  have h5 : x ≤ u / (3 * y ^ 2) + 2 / 3 * y := le_of_mul_le_mul_right h4 h3y2
  simpa only [x, y, hy2] using h5

private lemma nonneg_of_wassersteinIcc {a : ℝ} (g : MeasureTheory.WassersteinIcc 1 (-a) a) :
    0 ≤ a := by
  by_contra hlt
  have h1 : g.toMeasure (Set.Icc (-a) a)ᶜ = 0 := ae_iff.mp g.ae_mem_Icc
  rw [Set.Icc_eq_empty (by linarith), Set.compl_empty, measure_univ] at h1
  exact one_ne_zero h1

/-- Dudley entropy integral bound on `clampedHellingerPhi ∘ S_ψ` for any finite `S_ψ ⊆ Ψ_{a,b}`
containing `0`. -/
theorem absDudleyEntropyIntegral_phi_le :
    ∃ C_dud : ℝ, 0 < C_dud ∧ ∀ {a b : ℝ}, 0 < b →
      ∀ (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) {n : ℕ} (X : Fin n → ℝ)
      {S_ψ : Finset (ℝ → ℝ)}, (0 : ℝ → ℝ) ∈ S_ψ →
      (S_ψ : Set (ℝ → ℝ)) ⊆ hellingerTransformClass a b g₀ → ∀ {D : ℝ}, 0 ≤ D →
      let S_φ_set : Set (ℝ → ℝ) := (fun ψ x ↦ clampedHellingerPhi (ψ x)) '' (S_ψ : Set (ℝ → ℝ))
      absDudleyEntropyIntegral D (toEmpiricalL2 X '' S_φ_set) ≤
        C_dud * (D + (entropyScale a b) ^ (1 / 3 : ℝ) * D ^ (2 / 3 : ℝ)) := by
  classical
  obtain ⟨C_ent, hC_ent, hcov_psi⟩ := prop_entropy_bound_hellingerTransform_empirical
  let K_ent : ℝ := Real.sqrt (C_ent * (3 : ℝ) ^ (2 / 3 : ℝ))
  let C_dud : ℝ := max (Real.sqrt (Real.log 2)) ((3 / 2 : ℝ) * K_ent) + 1
  refine ⟨C_dud, by positivity, fun {a b} hb g₀ {n} X {S_ψ} h0_ψ hsub_ψ {D} hD ↦ ?_⟩
  have ha : 0 ≤ a := nonneg_of_wassersteinIcc g₀
  intro S_φ_set
  rcases eq_or_lt_of_le hD with rfl | hD_pos
  · simp [absDudleyEntropyIntegral_of_nonpos]
  rw [absDudleyEntropyIntegral_eq_intervalIntegral hD, intervalIntegral.integral_of_le hD_pos.le]
  let S_φ_L2 : Set (EmpiricalL2 X) := toEmpiricalL2 X '' S_φ_set
  let S_ψ_L2 : Set (EmpiricalL2 X) := toEmpiricalL2 X '' (S_ψ : Set (ℝ → ℝ))
  let T : EmpiricalL2 X → EmpiricalL2 X :=
    fun u ↦ toEmpiricalL2 X (fun x ↦ clampedHellingerPhi ((toEmpiricalL2 X).symm u x))
  have himg_eq : T '' S_ψ_L2 = S_φ_L2 := by
    ext u
    simp only [Set.mem_image, Finset.mem_coe, S_ψ_L2, S_φ_L2, S_φ_set, T]
    constructor
    · rintro ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
      exact ⟨fun x ↦ clampedHellingerPhi (ψ x), ⟨ψ, hψ, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
      exact ⟨toEmpiricalL2 X ψ, ⟨ψ, hψ, rfl⟩, rfl⟩
  have hT_lip : ∀ u ∈ S_ψ_L2, ∀ v ∈ S_ψ_L2, dist (T u) (T v) ≤ (3 / 2) * dist u v := by
    intro u _ v _
    change empiricalL2Dist X (fun x ↦ clampedHellingerPhi ((toEmpiricalL2 X).symm u x))
      (fun x ↦ clampedHellingerPhi ((toEmpiricalL2 X).symm v x)) ≤ (3 / 2) * dist u v
    rw [empiricalL2Dist_def,
      show dist u v = empiricalL2Dist X ((toEmpiricalL2 X).symm u) ((toEmpiricalL2 X).symm v) from
        rfl, empiricalL2Dist_def]
    have hsq : empiricalExpectation X (fun x ↦ (clampedHellingerPhi ((toEmpiricalL2 X).symm u x) -
          clampedHellingerPhi ((toEmpiricalL2 X).symm v x)) ^ 2) ≤
        (3 / 2 : ℝ) ^ 2 * empiricalExpectation X (fun x ↦ ((toEmpiricalL2 X).symm u x -
          (toEmpiricalL2 X).symm v x) ^ 2) := by
      rw [← empiricalExpectation_const_mul]
      exact empiricalExpectation_mono fun i ↦ by
        have h1 := clampedHellingerPhi_lipschitz ((toEmpiricalL2 X).symm u (X i))
          ((toEmpiricalL2 X).symm v (X i))
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rwa [mul_pow, sq_abs, sq_abs] at h2
    calc Real.sqrt (empiricalExpectation X _)
        ≤ Real.sqrt ((3 / 2 : ℝ) ^ 2 * empiricalExpectation X _) := Real.sqrt_le_sqrt hsq
      _ = (3 / 2) * Real.sqrt (empiricalExpectation X _) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  have hpt : ∀ γ ∈ Set.Ioc 0 D,
      Real.sqrt (Real.log (2 * ((Metric.coveringNumber (Real.toNNReal γ) S_φ_L2).toNat : ℝ))) ≤
        Real.sqrt (Real.log 2) + K_ent * (entropyScale a b) ^ (1 / 3 : ℝ) * γ ^ (-1 / 3 : ℝ) := by
    intro γ hγ
    have hγ_pos : 0 < γ := hγ.1
    have hcov_1 : Metric.coveringNumber (Real.toNNReal γ) S_φ_L2 ≤
        Metric.coveringNumber (Real.toNNReal (γ * (2 / 3))) S_ψ_L2 := by
      have hnn : Real.toNNReal ((3 / 2 : ℝ) * (γ * (2 / 3))) = Real.toNNReal γ := by
        congr 1; ring
      have hcov := coveringNumber_image_lipschitz_le (by norm_num : (0 : ℝ) < 3 / 2) hT_lip
        (mul_pos hγ_pos (by norm_num : (0 : ℝ) < 2 / 3))
      rwa [himg_eq, hnn] at hcov
    have hcov_2 : Metric.coveringNumber (Real.toNNReal (γ * (2 / 3))) S_ψ_L2 ≤
        Metric.coveringNumber (Real.toNNReal (γ / 3))
          (toEmpiricalL2 X '' hellingerTransformClass a b g₀) := by
      have hhalf : Real.toNNReal (γ * (2 / 3)) / 2 = Real.toNNReal (γ / 3) := by
        ext; change max (γ * (2 / 3)) 0 / 2 = max (γ / 3) 0
        rw [max_eq_left (by positivity), max_eq_left (by positivity)]; ring
      simpa only [hhalf] using
        Metric.coveringNumber_subset_le (ε := Real.toNNReal (γ * (2 / 3))) (Set.image_mono hsub_ψ)
    obtain ⟨hne_ψ, hlog_ψ⟩ := hcov_psi hb g₀ X (γ := γ / 3) (by positivity)
    have hcov_le := hcov_1.trans hcov_2
    have hne_φ : Metric.coveringNumber (Real.toNNReal γ) S_φ_L2 ≠ ⊤ :=
      ne_top_of_le_ne_top hne_ψ hcov_le
    have hφ_ne : S_φ_L2.Nonempty := ⟨toEmpiricalL2 X 0, 0,
      ⟨0, Finset.mem_coe.mpr h0_ψ, by ext x; simp [clampedHellingerPhi_zero]⟩, rfl⟩
    have hpos_φ : (0 : ℝ) < (Metric.coveringNumber (Real.toNNReal γ) S_φ_L2).toNat :=
      Nat.cast_pos.mpr (Nat.cast_lt.mp (ENat.natCast_toNat hne_φ ▸
        Metric.coveringNumber_pos_iff.mpr hφ_ne))
    have htoNat : ((Metric.coveringNumber (Real.toNNReal γ) S_φ_L2).toNat : ℝ) ≤
        ((Metric.coveringNumber (Real.toNNReal (γ / 3))
          (toEmpiricalL2 X '' hellingerTransformClass a b g₀)).toNat : ℝ) := by
      exact_mod_cast ENat.natCast_le_natCast.mp
        (by rw [ENat.natCast_toNat hne_φ, ENat.natCast_toNat hne_ψ]; exact hcov_le)
    have hA_pos : 0 < entropyScale a b := entropyScale_pos ha hb
    have hlog_eq : Real.log (2 * ((Metric.coveringNumber (Real.toNNReal γ) S_φ_L2).toNat : ℝ)) ≤
        Real.log 2 + C_ent * (3 : ℝ) ^ (2 / 3 : ℝ) * (entropyScale a b) ^ (2 / 3 : ℝ) *
          γ ^ (-2 / 3 : ℝ) := by
      have h1 : Real.log (2 * ((Metric.coveringNumber (Real.toNNReal γ) S_φ_L2).toNat : ℝ)) =
          Real.log 2 + Real.log ((Metric.coveringNumber (Real.toNNReal γ) S_φ_L2).toNat : ℝ) :=
        Real.log_mul two_ne_zero hpos_φ.ne'
      have h2 : Real.log ((Metric.coveringNumber (Real.toNNReal γ) S_φ_L2).toNat : ℝ) ≤
          Real.log ((Metric.coveringNumber (Real.toNNReal (γ / 3))
            (toEmpiricalL2 X '' hellingerTransformClass a b g₀)).toNat : ℝ) :=
        Real.log_le_log hpos_φ htoNat
      have hrpow : (entropyScale a b / (γ / 3)) ^ (2 / 3 : ℝ) =
          (3 : ℝ) ^ (2 / 3 : ℝ) * (entropyScale a b) ^ (2 / 3 : ℝ) * γ ^ (-2 / 3 : ℝ) := by
        rw [show entropyScale a b / (γ / 3) = 3 * (entropyScale a b * γ⁻¹) by ring,
          Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow hA_pos.le (by positivity),
          Real.inv_rpow hγ_pos.le, ← Real.rpow_neg hγ_pos.le,
          show -((2 / 3 : ℝ)) = -2 / 3 by norm_num]
        ring
      rw [hrpow] at hlog_ψ
      linarith [h1, h2, hlog_ψ]
    have hsqrt_add : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v :=
      fun u v hu hv ↦ Real.sqrt_le_iff.mpr ⟨by positivity, by
        nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sqrt_nonneg u, Real.sqrt_nonneg v]⟩
    have hsqrt_rhs : Real.sqrt (C_ent * (3 : ℝ) ^ (2 / 3 : ℝ) *
          (entropyScale a b) ^ (2 / 3 : ℝ) * γ ^ (-2 / 3 : ℝ)) =
        K_ent * (entropyScale a b) ^ (1 / 3 : ℝ) * γ ^ (-1 / 3 : ℝ) := by
      have hsq_A : (entropyScale a b) ^ (2 / 3 : ℝ) = ((entropyScale a b) ^ (1 / 3 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le]; norm_num
      have hsq_g : γ ^ (-2 / 3 : ℝ) = (γ ^ (-1 / 3 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hγ_pos.le]; norm_num
      rw [mul_assoc, hsq_A, hsq_g, ← mul_pow,
        Real.sqrt_mul (mul_nonneg hC_ent.le (Real.rpow_nonneg (by norm_num) _)),
        Real.sqrt_sq (by positivity)]
      dsimp only [K_ent]; ring
    exact (Real.sqrt_le_sqrt hlog_eq).trans ((hsqrt_add _ _ (Real.log_nonneg one_le_two)
      (by positivity)).trans_eq (by rw [hsqrt_rhs]))
  have hint_lhs : IntegrableOn (fun γ : ℝ ↦
      Real.sqrt (Real.log (2 * ((Metric.coveringNumber (Real.toNNReal γ) S_φ_L2).toNat : ℝ))))
      (Set.Ioc 0 D) :=
    integrableOn_absDudleyEntropyIntegrand_of_finite
      ((S_ψ.finite_toSet.image _).image _) D
  have hint_rpow : IntegrableOn (fun γ : ℝ ↦ γ ^ (-1 / 3 : ℝ)) (Set.Ioc 0 D) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := D)
      (by norm_num : (-1 : ℝ) < -1 / 3)).1.mono_set (by simp)
  have hint_rhs : IntegrableOn (fun γ : ℝ ↦
      Real.sqrt (Real.log 2) + K_ent * (entropyScale a b) ^ (1 / 3 : ℝ) * γ ^ (-1 / 3 : ℝ))
      (Set.Ioc 0 D) :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).add (hint_rpow.const_mul _)
  have hmono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc hpt
  have hrpow_val : ∫ γ in Set.Ioc 0 D, γ ^ (-1 / 3 : ℝ) = (3 / 2) * D ^ (2 / 3 : ℝ) := by
    rw [← intervalIntegral.integral_of_le hD_pos.le,
      integral_rpow (Or.inl (by norm_num))]
    have h0 : (0 : ℝ) ^ ((-1 / 3 : ℝ) + 1) = 0 := Real.zero_rpow (by norm_num)
    rw [h0, sub_zero]
    norm_num; ring
  rw [integral_add (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (hint_rpow.const_mul _),
    setIntegral_const, Real.volume_real_Ioc_of_le hD_pos.le, sub_zero, smul_eq_mul,
    integral_const_mul, hrpow_val] at hmono
  refine hmono.trans ?_
  have hD_nn : 0 ≤ D := hD_pos.le
  have hA_nn : 0 ≤ (entropyScale a b) ^ (1 / 3 : ℝ) :=
    Real.rpow_nonneg (entropyScale_pos ha hb).le _
  have hD23_nn : 0 ≤ D ^ (2 / 3 : ℝ) := Real.rpow_nonneg hD_nn _
  have hc1 : Real.sqrt (Real.log 2) ≤ C_dud :=
    (le_max_left _ _).trans (by dsimp only [C_dud]; linarith)
  have hc2 : (3 / 2 : ℝ) * K_ent ≤ C_dud :=
    (le_max_right _ _).trans (by dsimp only [C_dud]; linarith)
  calc D * Real.sqrt (Real.log 2) +
        K_ent * (entropyScale a b) ^ (1 / 3 : ℝ) * ((3 / 2) * D ^ (2 / 3 : ℝ))
      = Real.sqrt (Real.log 2) * D +
          ((3 / 2) * K_ent) * ((entropyScale a b) ^ (1 / 3 : ℝ) * D ^ (2 / 3 : ℝ)) := by ring
    _ ≤ C_dud * D + C_dud * ((entropyScale a b) ^ (1 / 3 : ℝ) * D ^ (2 / 3 : ℝ)) := by gcongr
    _ = C_dud * (D + (entropyScale a b) ^ (1 / 3 : ℝ) * D ^ (2 / 3 : ℝ)) := by ring

/-- Measurability of finite `Finset.sup'` of measurable real-valued functions. -/
theorem measurable_finset_sup' {β ι : Type*} [MeasurableSpace β] (S : Finset ι)
    (hS : S.Nonempty) (g : ι → β → ℝ) (hg : ∀ j ∈ S, Measurable (g j)) :
    Measurable (fun x ↦ S.sup' hS fun j ↦ g j x) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a s _ hs ih =>
    simp_rw [Finset.sup'_cons hs]
    exact (hg a (Finset.mem_cons_self a s)).max (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))

end EntropyAndYoungHelpers

end Papers.arxiv_2608_25997
