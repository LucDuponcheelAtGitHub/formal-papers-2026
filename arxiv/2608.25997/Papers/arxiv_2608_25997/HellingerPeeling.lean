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

public import Papers.arxiv_2608_25997.HellingerRationalNet

import PaperLib.Probability.EmpiricalProcess.Symmetrization

/-!
# Empirical Peeling and Uniform Hellinger Tail Bound for the Laplace NPMLE

Formalizes the localized Rademacher fixed-point bound (`integral_empiricalSupDiscrepancy_phi_le`)
and the uniform non-asymptotic Markov peeling tail bound (`hellingerDist_npmle_tail_le`) for
Theorem 5.1 (`main.tex` L1399–1445)
under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MeasureTheory NNReal Topology

namespace Papers.arxiv_2608_25997

section PeelingBound

private lemma nonneg_of_wassersteinIcc {a : ℝ} (g : MeasureTheory.WassersteinIcc 1 (-a) a) :
    0 ≤ a := by
  by_contra hlt
  have h1 : g.toMeasure (Set.Icc (-a) a)ᶜ = 0 := ae_iff.mp g.ae_mem_Icc
  rw [Set.Icc_eq_empty (by linarith), Set.compl_empty, measure_univ] at h1
  exact one_ne_zero h1

private lemma integral_empiricalSupDiscrepancy_phi_le :
    ∃ C_peel : ℝ, 0 < C_peel ∧ ∀ {n : ℕ}, 0 < n → ∀ {a b : ℝ}, 0 < b →
      ∀ (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) {R : ℝ},
      let r_n : ℝ := (entropyScale a b) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-3 / 8 : ℝ)
      r_n ≤ R →
      ∫ X : Fin n → ℝ,
        empiricalSupDiscrepancy (mixtureMeasure b g₀) (ratPhiSet b g₀ R) X
          ∂Measure.pi (fun _ : Fin n ↦ mixtureMeasure b g₀) ≤
        C_peel * (r_n * R + r_n ^ (4 / 3 : ℝ) * R ^ (2 / 3 : ℝ)) := by
  classical
  obtain ⟨C_dud, hC_dud, hdud⟩ := absDudleyEntropyIntegral_phi_le
  let C_rad : ℝ := 12 * C_dud * 2
  let C_aux : ℝ := 2 * ((16 * C_rad) ^ 2 + 2 * (16 * C_rad) ^ (3 / 2 : ℝ))
  let C_U : ℝ := 50 + C_aux
  let C_peel : ℝ := 2 * C_rad * (Real.sqrt C_U + C_U ^ (1 / 3 : ℝ)) + 1
  refine ⟨C_peel, by positivity, ?_⟩
  intro n hn a b hb g₀ R r_n hrR
  have ha : 0 ≤ a := nonneg_of_wassersteinIcc g₀
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let P : Measure ℝ := mixtureMeasure b g₀
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_mixtureMeasure hb g₀
  let μ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ P)
  have hA_ge1 : 1 ≤ entropyScale a b := by
    rw [entropyScale_def]
    exact one_le_mul_of_one_le_of_one_le (by linarith [div_nonneg ha hb.le])
      (Real.one_le_exp (div_nonneg (mul_nonneg zero_le_two ha) hb.le))
  have hA_pos : 0 < entropyScale a b := lt_of_lt_of_le zero_lt_one hA_ge1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr_pos : 0 < r_n := by dsimp only [r_n]; positivity
  have hR_pos : 0 < R := lt_of_lt_of_le hr_pos hrR
  have hinv_n_le : (n : ℝ)⁻¹ ≤ r_n ^ 2 := by
    have h1 : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-3 / 4 : ℝ) := by
      rw [← Real.rpow_neg_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    have h2 : 1 ≤ (entropyScale a b) ^ (1 / 2 : ℝ) := Real.one_le_rpow hA_ge1 (by norm_num)
    have hr2 : r_n ^ 2 = (entropyScale a b) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-3 / 4 : ℝ) := by
      dsimp only [r_n]
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le,
        ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      norm_num
    rw [hr2]
    nlinarith [Real.rpow_nonneg hn_pos.le (-3 / 4 : ℝ)]
  have hinv_sqrt_n_le : (Real.sqrt (n : ℝ))⁻¹ ≤ r_n := by
    have h1 : (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ) ^ (-1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]; norm_num
    have h2 : (n : ℝ) ^ (-1 / 2 : ℝ) ≤ (n : ℝ) ^ (-3 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    have h3 : 1 ≤ (entropyScale a b) ^ (1 / 4 : ℝ) := Real.one_le_rpow hA_ge1 (by norm_num)
    rw [h1]
    dsimp only [r_n]
    nlinarith [Real.rpow_nonneg hn_pos.le (-3 / 8 : ℝ)]
  have hA_r_pow : (entropyScale a b) ^ (1 / 3 : ℝ) * (Real.sqrt (n : ℝ))⁻¹ =
      r_n ^ (4 / 3 : ℝ) := by
    dsimp only [r_n]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le,
      Real.mul_rpow (Real.rpow_nonneg hA_pos.le _) (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hA_pos.le, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hA_r_32 : ((entropyScale a b) ^ (1 / 3 : ℝ) * (Real.sqrt (n : ℝ))⁻¹) ^ (3 / 2 : ℝ) =
      r_n ^ 2 := by
    rw [hA_r_pow, ← Real.rpow_mul hr_pos.le, show (4 / 3 : ℝ) * (3 / 2 : ℝ) = 2 by norm_num,
      Real.rpow_two]
  have hfin_bound : ∀ {S_ψ : Finset (ℝ → ℝ)}, (0 : ℝ → ℝ) ∈ S_ψ →
      (S_ψ : Set (ℝ → ℝ)) ⊆ hellingerTransformClass a b g₀ →
      (∀ ψ ∈ S_ψ, Measurable ψ) →
      (∀ ψ ∈ S_ψ, ∀ x : ℝ, |clampedHellingerPhi (ψ x)| ≤ 5 / 4) →
      (∀ ψ ∈ S_ψ, ∫ x : ℝ, (clampedHellingerPhi (ψ x)) ^ 2 ∂P ≤ (25 / 4) * R ^ 2) →
      ∫ X : Fin n → ℝ,
        empiricalSupDiscrepancy P ((S_ψ.image (fun ψ x ↦ clampedHellingerPhi (ψ x)) :
          Finset (ℝ → ℝ)) : Set (ℝ → ℝ)) X ∂μ ≤
        C_peel * (r_n * R + r_n ^ (4 / 3 : ℝ) * R ^ (2 / 3 : ℝ)) := by
    intro S_ψ h0_ψ hsub_ψ hmeas_ψ hbdd_ψ hL2_ψ
    let S_φ : Finset (ℝ → ℝ) := S_ψ.image (fun ψ x ↦ clampedHellingerPhi (ψ x))
    have h0_φ : (0 : ℝ → ℝ) ∈ S_φ :=
      Finset.mem_image.mpr ⟨0, h0_ψ, by ext x; simp [clampedHellingerPhi_zero]⟩
    have hmeas_φ : ∀ f ∈ S_φ, Measurable f := by
      intro f hf; obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hf
      exact continuous_clampedHellingerPhi.measurable.comp (hmeas_ψ ψ hψ)
    have hint_φ : ∀ f ∈ S_φ, Integrable f P := fun f hf ↦ by
      obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hf
      exact Integrable.of_bound (hmeas_φ _ hf).aestronglyMeasurable (5 / 4)
        (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hbdd_ψ ψ hψ x))
    have hbdd_φ : ∀ f ∈ S_φ, ∀ x : ℝ, |f x| ≤ 5 / 4 := by
      intro f hf x; obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hf; exact hbdd_ψ ψ hψ x
    have hL2_φ : ∀ f ∈ S_φ, ∫ x : ℝ, (f x) ^ 2 ∂P ≤ (25 / 4) * R ^ 2 := by
      intro f hf; obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hf; exact hL2_ψ ψ hψ
    let U : (Fin n → ℝ) → ℝ :=
      fun X ↦ S_φ.sup' ⟨0, h0_φ⟩ (fun f ↦ empiricalExpectation X (fun x ↦ (f x) ^ 2))
    have hU_nn : ∀ X, 0 ≤ U X := fun X ↦
      (show empiricalExpectation X (fun x ↦ ((0 : ℝ → ℝ) x) ^ 2) = 0 by simp).symm.trans_le
        (Finset.le_sup' (fun f ↦ empiricalExpectation X (fun x ↦ (f x) ^ 2)) h0_φ)
    have hU_le_bd : ∀ X, U X ≤ (5 / 4 : ℝ) ^ 2 := fun X ↦
      Finset.sup'_le ⟨0, h0_φ⟩ _ fun f hf ↦ by
        rw [← empiricalExpectation_const (κ := Fin n) X ((5 / 4 : ℝ) ^ 2)]
        exact empiricalExpectation_mono fun i ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbdd_φ f hf (X i)) 2
    have hU_meas : Measurable U :=
      measurable_finset_sup' S_φ ⟨0, h0_φ⟩ _ fun f hf ↦
        measurable_empiricalExpectation ((hmeas_φ f hf).pow_const 2)
    have hU_int : Integrable U μ :=
      Integrable.of_bound hU_meas.aestronglyMeasurable ((5 / 4 : ℝ) ^ 2)
        (ae_of_all _ fun X ↦ (Real.norm_of_nonneg (hU_nn X)).trans_le (hU_le_bd X))
    have hRad_phi : ∀ X : Fin n → ℝ,
        absEmpiricalRademacherComplexity (S_φ : Set (ℝ → ℝ)) X ≤
          C_rad * (Real.sqrt (n : ℝ))⁻¹ *
            (Real.sqrt (U X) + (entropyScale a b) ^ (1 / 3 : ℝ) * (U X) ^ (1 / 3 : ℝ)) := by
      intro X
      let D : ℝ := 2 * Real.sqrt (U X)
      have hD_nn : 0 ≤ D := by positivity
      have hdiam : ∀ f ∈ S_φ, ∀ g ∈ S_φ, empiricalL2Dist X f g ≤ D := fun f hf g hg ↦ by
        have hf0 : empiricalL2Dist X f 0 ≤ Real.sqrt (U X) := by
          rw [empiricalL2Dist_def]
          refine Real.sqrt_le_sqrt ?_
          simpa using Finset.le_sup' (fun h ↦ empiricalExpectation X (fun x ↦ (h x) ^ 2)) hf
        have hg0 : empiricalL2Dist X 0 g ≤ Real.sqrt (U X) := by
          rw [empiricalL2Dist_comm, empiricalL2Dist_def]
          refine Real.sqrt_le_sqrt ?_
          simpa using Finset.le_sup' (fun h ↦ empiricalExpectation X (fun x ↦ (h x) ^ 2)) hg
        exact (empiricalL2Dist_triangle X f 0 g).trans (by linarith)
      have hch := absEmpiricalRademacherComplexity_finset_le_absDudleyEntropyIntegral X h0_φ hD_nn
        hdiam
      have hd : absDudleyEntropyIntegral D (toEmpiricalL2 X '' (S_φ : Set (ℝ → ℝ))) ≤
          C_dud * (D + (entropyScale a b) ^ (1 / 3 : ℝ) * D ^ (2 / 3 : ℝ)) := by
        have hd' := hdud hb g₀ X h0_ψ hsub_ψ hD_nn
        rwa [← Finset.coe_image] at hd'
      have hD23 : D ^ (2 / 3 : ℝ) = 2 ^ (2 / 3 : ℝ) * (U X) ^ (1 / 3 : ℝ) := by
        dsimp only [D]
        rw [Real.mul_rpow zero_le_two (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
          ← Real.rpow_mul (hU_nn X)]
        norm_num
      have h2_le : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)).trans_eq
          (Real.rpow_one 2)
      have hd_simp : D + (entropyScale a b) ^ (1 / 3 : ℝ) * D ^ (2 / 3 : ℝ) ≤
          2 * (Real.sqrt (U X) + (entropyScale a b) ^ (1 / 3 : ℝ) * (U X) ^ (1 / 3 : ℝ)) := by
        rw [hD23]
        have hA_nn : 0 ≤ (entropyScale a b) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hA_pos.le _
        have hU13_nn : 0 ≤ (U X) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (hU_nn X) _
        calc D + (entropyScale a b) ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ (2 / 3 : ℝ) * (U X) ^ (1 / 3 : ℝ))
            ≤ 2 * Real.sqrt (U X) + (entropyScale a b) ^ (1 / 3 : ℝ) *
                (2 * (U X) ^ (1 / 3 : ℝ)) := by gcongr
          _ = 2 * (Real.sqrt (U X) + (entropyScale a b) ^ (1 / 3 : ℝ) * (U X) ^ (1 / 3 : ℝ)) := by
              ring
      calc absEmpiricalRademacherComplexity (S_φ : Set (ℝ → ℝ)) X
          ≤ 12 / Real.sqrt (Fintype.card (Fin n) : ℝ) *
              absDudleyEntropyIntegral D (toEmpiricalL2 X '' (S_φ : Set (ℝ → ℝ))) := hch
        _ ≤ 12 / Real.sqrt (n : ℝ) *
              (C_dud * (2 * (Real.sqrt (U X) +
                (entropyScale a b) ^ (1 / 3 : ℝ) * (U X) ^ (1 / 3 : ℝ)))) := by
            rw [Fintype.card_fin]
            exact mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left hd_simp hC_dud.le))
              (by positivity)
        _ = C_rad * (Real.sqrt (n : ℝ))⁻¹ *
              (Real.sqrt (U X) + (entropyScale a b) ^ (1 / 3 : ℝ) * (U X) ^ (1 / 3 : ℝ)) := by
            dsimp only [C_rad]; rw [div_eq_mul_inv]; ring
    let S_φ2 : Finset (ℝ → ℝ) := S_φ.image (fun f x ↦ (f x) ^ 2)
    have h0_φ2 : (0 : ℝ → ℝ) ∈ S_φ2 :=
      Finset.mem_image.mpr ⟨0, h0_φ, by ext x; simp⟩
    have hmeas_φ2 : ∀ g ∈ S_φ2, Measurable g := by
      intro g hg; obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg; exact (hmeas_φ f hf).pow_const 2
    have hint_φ2 : ∀ g ∈ S_φ2, Integrable g P := by
      intro g hg; obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
      refine Integrable.of_bound (hmeas_φ2 _ hg).aestronglyMeasurable ((5 / 4 : ℝ) ^ 2)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbdd_φ f hf x) 2)
    have hS_φ2_eq :
        (S_φ2 : Set (ℝ → ℝ)) = (fun f x ↦ clampedSq2 (f x)) '' (S_φ : Set (ℝ → ℝ)) := by
      ext g
      simp only [Finset.mem_coe, Finset.mem_image, Set.mem_image, S_φ2]
      constructor
      · rintro ⟨f, hf, rfl⟩
        refine ⟨f, hf, funext fun x ↦ ?_⟩
        exact clampedSq2_eq_of_abs_le_two ((hbdd_φ f hf x).trans (by norm_num))
      · rintro ⟨f, hf, rfl⟩
        refine ⟨f, hf, funext fun x ↦ ?_⟩
        exact (clampedSq2_eq_of_abs_le_two ((hbdd_φ f hf x).trans (by norm_num))).symm
    have hRad_φ2 : ∀ X : Fin n → ℝ,
        absEmpiricalRademacherComplexity (S_φ2 : Set (ℝ → ℝ)) X ≤
          8 * absEmpiricalRademacherComplexity (S_φ : Set (ℝ → ℝ)) X := by
      intro X
      rw [hS_φ2_eq]
      have hlip := absEmpiricalRademacherComplexity_comp_lipschitz_le (ℱ := (S_φ : Set (ℝ → ℝ)))
        (x := X) ⟨5 / 4, fun f hf i ↦ hbdd_φ f hf (X i)⟩ (by norm_num : (0 : ℝ) ≤ 4) clampedSq2
        clampedSq2_lipschitz clampedSq2_zero
      simpa [show (2 : ℝ) * 4 = 8 by norm_num] using hlip
    have hU_pointwise : ∀ X : Fin n → ℝ,
        U X ≤ empiricalSupDiscrepancy P (S_φ2 : Set (ℝ → ℝ)) X + (25 / 4) * R ^ 2 := fun X ↦ by
      refine Finset.sup'_le ⟨0, h0_φ⟩ _ fun f hf ↦ ?_
      let g : ℝ → ℝ := fun x ↦ (f x) ^ 2
      have hg : g ∈ (S_φ2 : Set (ℝ → ℝ)) := Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨f, hf, rfl⟩)
      have hbdd_disc : BddAbove ((fun h ↦ |empiricalExpectation X h - ∫ x, h x ∂P|) ''
          (S_φ2 : Set (ℝ → ℝ))) := (S_φ2.finite_toSet.image _).bddAbove
      have h1 := (le_abs_self (empiricalExpectation X g - ∫ x, g x ∂P)).trans
        (abs_sub_le_empiricalSupDiscrepancy hbdd_disc hg)
      have h2 := hL2_φ f hf
      linarith
    have hdisc_φ2_int : Integrable (empiricalSupDiscrepancy P (S_φ2 : Set (ℝ → ℝ))) μ :=
      integrable_empiricalSupDiscrepancy_finset P hmeas_φ2 hint_φ2
    have hsym_φ2 := integral_empiricalSupDiscrepancy_finset_le (κ := Fin n) P ⟨0, h0_φ2⟩ hmeas_φ2
      hint_φ2
    have hRad_int_φ2 : Integrable (fun X : Fin n → ℝ ↦
        absEmpiricalRademacherComplexity (S_φ2 : Set (ℝ → ℝ)) X) μ :=
      integrable_absEmpiricalRademacherComplexity_finset P hmeas_φ2 hint_φ2
    have hRad_int_φ : Integrable (fun X : Fin n → ℝ ↦
        absEmpiricalRademacherComplexity (S_φ : Set (ℝ → ℝ)) X) μ :=
      integrable_absEmpiricalRademacherComplexity_finset P hmeas_φ hint_φ
    have hU_rad_pt : ∀ X : Fin n → ℝ,
        16 * absEmpiricalRademacherComplexity (S_φ : Set (ℝ → ℝ)) X ≤
          U X / 2 + ((16 * C_rad) ^ 2 / n + 2 * (16 * C_rad) ^ (3 / 2 : ℝ) * r_n ^ 2) := fun X ↦ by
      have h1 := mul_le_mul_of_nonneg_left (hRad_phi X) (by norm_num : (0 : ℝ) ≤ 16)
      have h2 : 16 * (C_rad * (Real.sqrt (n : ℝ))⁻¹ *
            (Real.sqrt (U X) + (entropyScale a b) ^ (1 / 3 : ℝ) * (U X) ^ (1 / 3 : ℝ))) =
          (16 * C_rad * (Real.sqrt (n : ℝ))⁻¹) * Real.sqrt (U X) +
          (16 * C_rad * ((entropyScale a b) ^ (1 / 3 : ℝ) * (Real.sqrt (n : ℝ))⁻¹)) *
            (U X) ^ (1 / 3 : ℝ) := by ring
      have ha1 : (16 * C_rad * (Real.sqrt (n : ℝ))⁻¹) * Real.sqrt (U X) ≤
          U X / 4 + (16 * C_rad * (Real.sqrt (n : ℝ))⁻¹) ^ 2 := by
        nlinarith [sq_nonneg (Real.sqrt (U X) / 2 - 16 * C_rad * (Real.sqrt (n : ℝ))⁻¹),
          Real.sq_sqrt (hU_nn X)]
      have ha2 := mul_rpow_one_third_le (by positivity) (hU_nn X)
        (β := 16 * C_rad * ((entropyScale a b) ^ (1 / 3 : ℝ) * (Real.sqrt (n : ℝ))⁻¹))
      have hsq1 : (16 * C_rad * (Real.sqrt (n : ℝ))⁻¹) ^ 2 = (16 * C_rad) ^ 2 / n := by
        rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le, div_eq_mul_inv]
      have hpow2 : 2 * (16 * C_rad *
            ((entropyScale a b) ^ (1 / 3 : ℝ) * (Real.sqrt (n : ℝ))⁻¹)) ^ (3 / 2 : ℝ) =
          2 * (16 * C_rad) ^ (3 / 2 : ℝ) * r_n ^ 2 := by
        rw [Real.mul_rpow (by positivity) (by positivity), hA_r_32]; ring
      rw [hsq1] at ha1
      rw [hpow2] at ha2
      have hlin : (16 * C_rad) ^ 2 / n ≤ (16 * C_rad) ^ 2 * r_n ^ 2 := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv_n_le (sq_nonneg _)
      linarith [h1, h2, ha1, ha2, hlin]
    have hEU_le : ∫ X : Fin n → ℝ, U X ∂μ ≤ C_U * R ^ 2 := by
      have h1 : ∫ X : Fin n → ℝ, U X ∂μ ≤
          ∫ X : Fin n → ℝ, empiricalSupDiscrepancy P (S_φ2 : Set (ℝ → ℝ)) X ∂μ +
            (25 / 4) * R ^ 2 := by
        have hsum_int : Integrable (fun X : Fin n → ℝ ↦
            empiricalSupDiscrepancy P (S_φ2 : Set (ℝ → ℝ)) X + (25 / 4) * R ^ 2) μ :=
          hdisc_φ2_int.add (integrable_const _)
        have hi := integral_mono hU_int hsum_int hU_pointwise
        rwa [integral_add hdisc_φ2_int (integrable_const _), integral_const,
          probReal_univ, one_smul] at hi
      have h2 : ∫ X : Fin n → ℝ, empiricalSupDiscrepancy P (S_φ2 : Set (ℝ → ℝ)) X ∂μ ≤
          ∫ X : Fin n → ℝ, 16 * absEmpiricalRademacherComplexity (S_φ : Set (ℝ → ℝ)) X ∂μ := by
        rw [absPopulationRademacherComplexity_def] at hsym_φ2
        have h3 : 2 * ∫ X : Fin n → ℝ,
              absEmpiricalRademacherComplexity (S_φ2 : Set (ℝ → ℝ)) X ∂μ ≤
            ∫ X : Fin n → ℝ, 16 * absEmpiricalRademacherComplexity (S_φ : Set (ℝ → ℝ)) X ∂μ := by
          rw [← integral_const_mul (μ := μ) 2]
          exact integral_mono (hRad_int_φ2.const_mul 2) (hRad_int_φ.const_mul 16) fun X ↦
            (mul_le_mul_of_nonneg_left (hRad_φ2 X) zero_le_two).trans_eq (by ring)
        exact hsym_φ2.trans h3
      have h3 : ∫ X : Fin n → ℝ, 16 * absEmpiricalRademacherComplexity (S_φ : Set (ℝ → ℝ)) X ∂μ ≤
          (∫ X : Fin n → ℝ, U X ∂μ) / 2 +
            ((16 * C_rad) ^ 2 * r_n ^ 2 + 2 * (16 * C_rad) ^ (3 / 2 : ℝ) * r_n ^ 2) := by
        have hpt : ∀ X : Fin n → ℝ,
            16 * absEmpiricalRademacherComplexity (S_φ : Set (ℝ → ℝ)) X ≤
              U X / 2 + ((16 * C_rad) ^ 2 * r_n ^ 2 +
                2 * (16 * C_rad) ^ (3 / 2 : ℝ) * r_n ^ 2) := fun X ↦ by
          have hinv : (16 * C_rad) ^ 2 / (n : ℝ) ≤ (16 * C_rad) ^ 2 * r_n ^ 2 := by
            rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv_n_le (sq_nonneg _)
          linarith [hU_rad_pt X, hinv]
        have hsum_int : Integrable (fun X : Fin n → ℝ ↦
            U X / 2 + ((16 * C_rad) ^ 2 * r_n ^ 2 +
              2 * (16 * C_rad) ^ (3 / 2 : ℝ) * r_n ^ 2)) μ :=
          (hU_int.div_const 2).add (integrable_const _)
        have hi := integral_mono (hRad_int_φ.const_mul 16) hsum_int hpt
        rwa [integral_add (hU_int.div_const 2) (integrable_const _), integral_div,
          integral_const, probReal_univ, one_smul] at hi
      have hr2_R2 : r_n ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr_pos.le hrR 2
      have hC_aux_nn : 0 ≤ C_aux := by dsimp only [C_aux]; positivity
      have h_half : (∫ X : Fin n → ℝ, U X ∂μ) / 2 ≤
          (25 / 4) * R ^ 2 + (C_aux / 2) * r_n ^ 2 := by
        have hsum : ((16 * C_rad) ^ 2 * r_n ^ 2 + 2 * (16 * C_rad) ^ (3 / 2 : ℝ) * r_n ^ 2) =
            (C_aux / 2) * r_n ^ 2 := by
          dsimp only [C_aux]; ring
        linarith [h1, h2, h3, hsum]
      calc ∫ X : Fin n → ℝ, U X ∂μ
          ≤ (25 / 2) * R ^ 2 + C_aux * r_n ^ 2 := by linarith
        _ ≤ 50 * R ^ 2 + C_aux * R ^ 2 := by gcongr; norm_num
        _ = C_U * R ^ 2 := by dsimp only [C_U]; ring
    let M_bd : ℝ := C_U * R ^ 2
    have hM_pos : 0 < M_bd := by dsimp only [M_bd, C_U, C_aux]; positivity
    have hE_sqrt : ∫ X : Fin n → ℝ, Real.sqrt (U X) ∂μ ≤ Real.sqrt M_bd := by
      have hi_sqrt : Integrable (fun X : Fin n → ℝ ↦ Real.sqrt (U X)) μ :=
        Integrable.of_bound hU_meas.sqrt.aestronglyMeasurable (5 / 4)
          (ae_of_all _ fun X ↦ by
            rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            exact (Real.sqrt_le_sqrt (hU_le_bd X)).trans_eq (Real.sqrt_sq (by norm_num)))
      have hsum_int : Integrable (fun X : Fin n → ℝ ↦
          U X / (2 * Real.sqrt M_bd) + Real.sqrt M_bd / 2) μ :=
        (hU_int.div_const (2 * Real.sqrt M_bd)).add (integrable_const _)
      have hi := integral_mono hi_sqrt hsum_int (fun X ↦ sqrt_le_div_add (hU_nn X) hM_pos)
      rw [integral_add (hU_int.div_const _) (integrable_const _), integral_div, integral_const,
        probReal_univ, one_smul] at hi
      have hrm : 0 < Real.sqrt M_bd := Real.sqrt_pos.mpr hM_pos
      have hm2 : M_bd = Real.sqrt M_bd * Real.sqrt M_bd := (Real.mul_self_sqrt hM_pos.le).symm
      calc ∫ X : Fin n → ℝ, Real.sqrt (U X) ∂μ
          ≤ M_bd / (2 * Real.sqrt M_bd) + Real.sqrt M_bd / 2 :=
            hi.trans (add_le_add
              (div_le_div_of_nonneg_right hEU_le (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt M_bd))
              le_rfl)
        _ = Real.sqrt M_bd := by nth_rw 1 [hm2]; field_simp [hrm.ne']; ring
    have hE_13 : ∫ X : Fin n → ℝ, (U X) ^ (1 / 3 : ℝ) ∂μ ≤ M_bd ^ (1 / 3 : ℝ) := by
      have hi_13 : Integrable (fun X : Fin n → ℝ ↦ (U X) ^ (1 / 3 : ℝ)) μ :=
        Integrable.of_bound (hU_meas.pow_const _).aestronglyMeasurable ((5 / 4 : ℝ) ^ (2 / 3 : ℝ))
          (ae_of_all _ fun X ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (hU_nn X) _)]
            calc (U X) ^ (1 / 3 : ℝ)
                ≤ ((5 / 4 : ℝ) ^ 2) ^ (1 / 3 : ℝ) :=
                  Real.rpow_le_rpow (hU_nn X) (hU_le_bd X) (by norm_num)
              _ = (5 / 4 : ℝ) ^ (2 / 3 : ℝ) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num)
      have hsum_int : Integrable (fun X : Fin n → ℝ ↦
          U X / (3 * M_bd ^ (2 / 3 : ℝ)) + 2 / 3 * M_bd ^ (1 / 3 : ℝ)) μ :=
        (hU_int.div_const (3 * M_bd ^ (2 / 3 : ℝ))).add (integrable_const _)
      have hi := integral_mono hi_13 hsum_int
        (fun X ↦ rpow_one_third_le_div_add (hU_nn X) hM_pos)
      rw [integral_add (hU_int.div_const _) (integrable_const _), integral_div, integral_const,
        probReal_univ, one_smul] at hi
      have hm_eq : M_bd / (3 * M_bd ^ (2 / 3 : ℝ)) + 2 / 3 * M_bd ^ (1 / 3 : ℝ) =
          M_bd ^ (1 / 3 : ℝ) := by
        have hmul : M_bd ^ (1 / 3 : ℝ) * M_bd ^ (2 / 3 : ℝ) = M_bd := by
          rw [← Real.rpow_add hM_pos]; norm_num
        have h23_pos : 0 < M_bd ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hM_pos _
        calc M_bd / (3 * M_bd ^ (2 / 3 : ℝ)) + 2 / 3 * M_bd ^ (1 / 3 : ℝ)
            = (M_bd ^ (1 / 3 : ℝ) * M_bd ^ (2 / 3 : ℝ)) / (3 * M_bd ^ (2 / 3 : ℝ)) +
                2 / 3 * M_bd ^ (1 / 3 : ℝ) := by rw [hmul]
          _ = M_bd ^ (1 / 3 : ℝ) := by field_simp [h23_pos.ne']; ring
      calc ∫ X : Fin n → ℝ, (U X) ^ (1 / 3 : ℝ) ∂μ
          ≤ M_bd / (3 * M_bd ^ (2 / 3 : ℝ)) + 2 / 3 * M_bd ^ (1 / 3 : ℝ) :=
            hi.trans (add_le_add
              (div_le_div_of_nonneg_right hEU_le (by positivity : (0 : ℝ) ≤ 3 * M_bd ^ (2 / 3 : ℝ)))
              le_rfl)
        _ = M_bd ^ (1 / 3 : ℝ) := hm_eq
    have hM_sqrt : Real.sqrt M_bd = Real.sqrt C_U * R := by
      dsimp only [M_bd]
      rw [Real.sqrt_mul (by dsimp only [C_U, C_aux]; positivity), Real.sqrt_sq hR_pos.le]
    have hM_13 : M_bd ^ (1 / 3 : ℝ) = C_U ^ (1 / 3 : ℝ) * R ^ (2 / 3 : ℝ) := by
      dsimp only [M_bd]
      rw [Real.mul_rpow (by dsimp only [C_U, C_aux]; positivity) (sq_nonneg R),
        ← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
      norm_num
    have hdisc_int : ∫ X : Fin n → ℝ, empiricalSupDiscrepancy P (S_φ : Set (ℝ → ℝ)) X ∂μ ≤
        2 * ∫ X : Fin n → ℝ, absEmpiricalRademacherComplexity (S_φ : Set (ℝ → ℝ)) X ∂μ := by
      rw [← absPopulationRademacherComplexity_def]
      exact integral_empiricalSupDiscrepancy_finset_le P ⟨0, h0_φ⟩ hmeas_φ hint_φ
    have hE_rad : ∫ X : Fin n → ℝ, absEmpiricalRademacherComplexity (S_φ : Set (ℝ → ℝ)) X ∂μ ≤
        C_rad * (Real.sqrt (n : ℝ))⁻¹ *
          (Real.sqrt C_U * R + (entropyScale a b) ^ (1 / 3 : ℝ) *
            (C_U ^ (1 / 3 : ℝ) * R ^ (2 / 3 : ℝ))) := by
      have h_sq := Integrable.of_bound (hU_meas.sqrt.aestronglyMeasurable (μ := μ)) (5 / 4)
        (ae_of_all _ fun X ↦ by
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact (Real.sqrt_le_sqrt (hU_le_bd X)).trans_eq (Real.sqrt_sq (by norm_num)))
      have h_13 := Integrable.of_bound ((hU_meas.pow_const (1 / 3 : ℝ)).aestronglyMeasurable
          (μ := μ))
        ((5 / 4 : ℝ) ^ (2 / 3 : ℝ)) (ae_of_all _ fun X ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (hU_nn X) (1 / 3 : ℝ))]
          calc (U X) ^ (1 / 3 : ℝ)
              ≤ ((5 / 4 : ℝ) ^ 2) ^ (1 / 3 : ℝ) :=
                Real.rpow_le_rpow (hU_nn X) (hU_le_bd X) (by norm_num)
            _ = (5 / 4 : ℝ) ^ (2 / 3 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num)
      have hi_sum : Integrable (fun X : Fin n → ℝ ↦
          Real.sqrt (U X) + (entropyScale a b) ^ (1 / 3 : ℝ) * (U X) ^ (1 / 3 : ℝ)) μ :=
        h_sq.add (h_13.const_mul ((entropyScale a b) ^ (1 / 3 : ℝ)))
      have h_int_mono := integral_mono hRad_int_φ
        (hi_sum.const_mul (C_rad * (Real.sqrt (n : ℝ))⁻¹)) hRad_phi
      rw [integral_const_mul, integral_add h_sq (h_13.const_mul _),
        integral_const_mul] at h_int_mono
      refine h_int_mono.trans ?_
      refine mul_le_mul_of_nonneg_left (add_le_add (hE_sqrt.trans_eq hM_sqrt)
        (mul_le_mul_of_nonneg_left (hE_13.trans_eq hM_13) (Real.rpow_nonneg hA_pos.le _)))
        (by positivity)
    calc ∫ X : Fin n → ℝ, empiricalSupDiscrepancy P (S_φ : Set (ℝ → ℝ)) X ∂μ
        ≤ 2 * (C_rad * (Real.sqrt (n : ℝ))⁻¹ *
            (Real.sqrt C_U * R + (entropyScale a b) ^ (1 / 3 : ℝ) *
              (C_U ^ (1 / 3 : ℝ) * R ^ (2 / 3 : ℝ)))) :=
          hdisc_int.trans (mul_le_mul_of_nonneg_left hE_rad zero_le_two)
      _ = 2 * C_rad * Real.sqrt C_U * ((Real.sqrt (n : ℝ))⁻¹ * R) +
            2 * C_rad * C_U ^ (1 / 3 : ℝ) *
              (((entropyScale a b) ^ (1 / 3 : ℝ) * (Real.sqrt (n : ℝ))⁻¹) * R ^ (2 / 3 : ℝ)) := by
          ring
      _ ≤ 2 * C_rad * Real.sqrt C_U * (r_n * R) +
            2 * C_rad * C_U ^ (1 / 3 : ℝ) * (r_n ^ (4 / 3 : ℝ) * R ^ (2 / 3 : ℝ)) := by
          rw [hA_r_pow]; gcongr
      _ ≤ C_peel * (r_n * R + r_n ^ (4 / 3 : ℝ) * R ^ (2 / 3 : ℝ)) := by
          have hC_rad_nn : 0 ≤ C_rad := by dsimp only [C_rad]; positivity
          have hC_expand : C_peel =
              2 * C_rad * Real.sqrt C_U + 2 * C_rad * C_U ^ (1 / 3 : ℝ) + 1 := by
            dsimp only [C_peel]; ring
          have hCU13 : 0 ≤ C_U ^ (1 / 3 : ℝ) :=
            Real.rpow_nonneg (by dsimp only [C_U, C_aux]; positivity) _
          have hc1 : 2 * C_rad * Real.sqrt C_U ≤ C_peel := by
            rw [hC_expand]; linarith [mul_nonneg (by positivity : 0 ≤ 2 * C_rad) hCU13]
          have hc2 : 2 * C_rad * C_U ^ (1 / 3 : ℝ) ≤ C_peel := by
            rw [hC_expand]
            linarith [mul_nonneg (by positivity : 0 ≤ 2 * C_rad) (Real.sqrt_nonneg C_U)]
          have ht1 : 0 ≤ r_n * R := mul_nonneg hr_pos.le hR_pos.le
          have ht2 : 0 ≤ r_n ^ (4 / 3 : ℝ) * R ^ (2 / 3 : ℝ) :=
            mul_nonneg (Real.rpow_nonneg hr_pos.le _) (Real.rpow_nonneg hR_pos.le _)
          calc 2 * C_rad * Real.sqrt C_U * (r_n * R) +
                2 * C_rad * C_U ^ (1 / 3 : ℝ) * (r_n ^ (4 / 3 : ℝ) * R ^ (2 / 3 : ℝ))
              ≤ C_peel * (r_n * R) + C_peel * (r_n ^ (4 / 3 : ℝ) * R ^ (2 / 3 : ℝ)) := by gcongr
            _ = C_peel * (r_n * R + r_n ^ (4 / 3 : ℝ) * R ^ (2 / 3 : ℝ)) := by ring
  obtain ⟨Ψ_set, hΨ_count, h0_Ψ, hΨ_sub, hΨ_meas, hΨ_bd, hΨ_L2, hΦ_eq⟩ :=
    exists_ratPsi_for_ratPhiSet hb g₀ R
  obtain ⟨u_raw, hu_raw⟩ := hΨ_count.exists_eq_range ⟨0, h0_Ψ⟩
  let u₀ : ℕ → (ℝ → ℝ) := fun k ↦ Nat.casesOn k 0 u_raw
  have hu₀_mem : ∀ k : ℕ, u₀ k ∈ Ψ_set := fun k ↦ by
    cases k with
    | zero => exact h0_Ψ
    | succ m => exact hu_raw ▸ Set.mem_range_self m
  have hrange_u₀ : Set.range u₀ = Ψ_set := by
    ext ψ
    simp only [Set.mem_range]
    constructor
    · rintro ⟨k, rfl⟩; exact hu₀_mem k
    · intro hψ
      have hmem : ψ ∈ Set.range u_raw := hu_raw.symm ▸ hψ
      obtain ⟨m, rfl⟩ := hmem
      exact ⟨m + 1, rfl⟩
  let S_ψ : ℕ → Finset (ℝ → ℝ) := fun k ↦ (Finset.range (k + 1)).image u₀
  let S_φ : ℕ → Finset (ℝ → ℝ) := fun k ↦ (S_ψ k).image (fun ψ x ↦ clampedHellingerPhi (ψ x))
  have hstep : ∀ k : ℕ,
      ∫ X : Fin n → ℝ, empiricalSupDiscrepancy P (S_φ k : Set (ℝ → ℝ)) X ∂μ ≤
        C_peel * (r_n * R + r_n ^ (4 / 3 : ℝ) * R ^ (2 / 3 : ℝ)) := fun k ↦
    hfin_bound (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), rfl⟩)
      (fun ψ hψ ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hψ)
        exact hΨ_sub (hu₀_mem j))
      (fun ψ hψ ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hψ)
        exact hΨ_meas _ (hu₀_mem j))
      (fun ψ hψ x ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hψ)
        exact hΨ_bd _ (hu₀_mem j) x)
      (fun ψ hψ ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hψ)
        exact hΨ_L2 hR_pos.le _ (hu₀_mem j))
  let φ₀ : ℕ → (ℝ → ℝ) := fun j x ↦ clampedHellingerPhi (u₀ j x)
  have hrange_φ : ratPhiSet b g₀ R = Set.range φ₀ := by
    rw [hΦ_eq, ← hrange_u₀, ← Set.range_comp]; rfl
  have hS_φ_eq : ∀ k : ℕ, (S_φ k : Set (ℝ → ℝ)) = φ₀ '' (Finset.range (k + 1) : Set ℕ) :=
    fun k ↦ by
      ext f
      simp only [Finset.mem_coe, Set.mem_image, Finset.mem_image, Finset.mem_range, S_φ, S_ψ, φ₀]
      constructor
      · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨u₀ j, ⟨j, hj, rfl⟩, rfl⟩
  have hmeas_φ₀ : ∀ j : ℕ, Measurable (φ₀ j) := fun j ↦
    continuous_clampedHellingerPhi.measurable.comp (hΨ_meas _ (hu₀_mem j))
  have hint_φ₀ : ∀ j : ℕ, Integrable (φ₀ j) P := fun j ↦
    Integrable.of_bound (hmeas_φ₀ j).aestronglyMeasurable (5 / 4) (ae_of_all _ fun x ↦
      (Real.norm_eq_abs _).trans_le (abs_clampedHellingerPhi_le _))
  have hdev_bd : ∀ (X : Fin n → ℝ) (j : ℕ),
      |empiricalExpectation X (φ₀ j) - ∫ x, φ₀ j x ∂P| ≤ 5 / 2 := fun X j ↦ by
    have h1 : |empiricalExpectation X (φ₀ j)| ≤ 5 / 4 := by
      rw [empiricalExpectation_def, Fintype.card_fin, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      have hsum : |∑ i : Fin n, φ₀ j (X i)| ≤ ∑ _i : Fin n, (5 / 4 : ℝ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
          abs_clampedHellingerPhi_le _)
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
      calc (n : ℝ)⁻¹ * |∑ i : Fin n, φ₀ j (X i)|
          ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (5 / 4)) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 5 / 4 := by field_simp [hn_pos.ne']
    have h2 : |∫ x, φ₀ j x ∂P| ≤ 5 / 4 := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hi : Integrable (fun x : ℝ ↦ ‖φ₀ j x‖) P := (hint_φ₀ j).norm
      refine (integral_mono hi (integrable_const (5 / 4 : ℝ)) fun x ↦
        (Real.norm_eq_abs _).trans_le (abs_clampedHellingerPhi_le _)).trans_eq ?_
      simp
    exact (abs_sub _ _).trans (by linarith)
  have htend : Filter.Tendsto (fun k : ℕ ↦
        ∫ X : Fin n → ℝ, empiricalSupDiscrepancy P (S_φ k : Set (ℝ → ℝ)) X ∂μ)
      Filter.atTop
      (𝓝 (∫ X : Fin n → ℝ, empiricalSupDiscrepancy P (ratPhiSet b g₀ R) X ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 5 / 2)
      (fun k ↦ (measurable_empiricalSupDiscrepancy P (S_φ k).finite_toSet.countable
        (fun f hf ↦ by
          obtain ⟨j, _, rfl⟩ := (hS_φ_eq k).subset hf
          exact hmeas_φ₀ j)).aestronglyMeasurable)
      (integrable_const (5 / 2 : ℝ))
      (fun k ↦ ae_of_all _ fun X ↦ by
        rw [Real.norm_of_nonneg (empiricalSupDiscrepancy_nonneg P _ X)]
        have hbdd_k : BddAbove ((fun f ↦ |empiricalExpectation X f - ∫ x, f x ∂P|) ''
            (S_φ k : Set (ℝ → ℝ))) := ((S_φ k).finite_toSet.image _).bddAbove
        refine (empiricalSupDiscrepancy_le_iff (by norm_num) hbdd_k).mpr fun f hf ↦ ?_
        obtain ⟨j, _, rfl⟩ := (hS_φ_eq k).subset hf
        exact hdev_bd X j)
      (ae_of_all _ fun X ↦ ?_)
    have hsup_eq : ∀ k : ℕ, empiricalSupDiscrepancy P (S_φ k : Set (ℝ → ℝ)) X =
        (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one
          (fun j ↦ |empiricalExpectation X (φ₀ j) - ∫ x, φ₀ j x ∂P|) := fun k ↦ by
      rw [hS_φ_eq k, ← Finset.coe_image,
        empiricalSupDiscrepancy_coe_finset_eq_sup' P
          (Finset.nonempty_range_add_one.image φ₀), Finset.sup'_image]
      rfl
    simp_rw [hsup_eq]
    rw [hrange_φ, empiricalSupDiscrepancy_def, ← Set.range_comp]
    have hbdd_all :
        BddAbove (Set.range (fun j ↦ |empiricalExpectation X (φ₀ j) - ∫ x, φ₀ j x ∂P|)) :=
      ⟨5 / 2, by rintro _ ⟨j, rfl⟩; exact hdev_bd X j⟩
    refine tendsto_atTop_isLUB (fun m n hmn ↦ Finset.sup'_mono _ (Finset.range_mono
      (Nat.add_le_add_right hmn 1)) Finset.nonempty_range_add_one)
      ⟨by
        rintro _ ⟨k, rfl⟩
        exact (Finset.sup'_le_iff _ _).mpr fun j _ ↦ le_csSup hbdd_all ⟨j, rfl⟩,
       fun _ hb ↦ csSup_le (Set.range_nonempty _) fun _ ⟨j, hj⟩ ↦
        hj ▸ (Finset.le_sup' (fun m ↦ |empiricalExpectation X (φ₀ m) - ∫ x, φ₀ m x ∂P|)
          (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans (hb ⟨j, rfl⟩)⟩
  exact le_of_tendsto htend (Filter.Eventually.of_forall hstep)

/-- **Non-asymptotic uniform Hellinger peeling tail bound** (Theorem 5.1):
there exists a universal constant `C_rate > 0` independent of `(n, a, b, g₀, t)` such that for
every `n ≥ 1`, `a ≥ 0`, `b > 0`, `g₀ : WassersteinIcc 1 (-a) a`, and `t ≥ 1`:
`P(H(m_{npmle(X)}, m_{g₀}) ≥ t · (1 + a/b)^{1/4} e^{a/(2b)} n^{-3/8}) ≤ C_rate / t`. -/
theorem hellingerDist_npmle_tail_le :
    ∃ C_rate : ℝ, 0 < C_rate ∧ ∀ {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
      (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) {t : ℝ}, 1 ≤ t →
      let r_n : ℝ := (1 + a / b) ^ (1 / 4 : ℝ) * Real.exp (a / (2 * b)) * (n : ℝ) ^ (-3 / 8 : ℝ)
      (Measure.pi (fun _ : Fin n ↦ mixtureMeasure b g₀)).real
        {X : Fin n → ℝ | t * r_n ≤
          hellingerDist (mixtureMeasure b (npmle hn ha hb X)) (mixtureMeasure b g₀)} ≤
        C_rate * t⁻¹ := by
  obtain ⟨C_peel, hC_peel, hpeel⟩ := integral_empiricalSupDiscrepancy_phi_le
  refine ⟨24 * C_peel, by positivity, ?_⟩
  intro n hn a b ha hb g₀ t ht r_n
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let P : Measure ℝ := mixtureMeasure b g₀
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_mixtureMeasure hb g₀
  let μ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ P)
  have hr_eq : r_n = (entropyScale a b) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-3 / 8 : ℝ) := by
    dsimp only [r_n]
    rw [entropyScale_def, Real.mul_rpow (by linarith [div_nonneg ha hb.le]) (Real.exp_nonneg _),
      ← Real.exp_mul, show (2 * a / b) * (1 / 4 : ℝ) = a / (2 * b) by ring]
  have hA_pos : 0 < entropyScale a b := entropyScale_pos ha hb
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_pos : 0 < r_n := by rw [hr_eq]; positivity
  let H : (Fin n → ℝ) → ℝ :=
    fun X ↦ hellingerDist (mixtureMeasure b (npmle hn ha hb X)) (mixtureMeasure b g₀)
  let δ : ℕ → ℝ := fun k ↦ t * (2 : ℝ) ^ k * r_n
  let E : ℕ → Set (Fin n → ℝ) := fun k ↦ {X : Fin n → ℝ | δ k ≤ H X ∧ H X < 2 * δ k}
  have hsub_union : {X : Fin n → ℝ | t * r_n ≤ H X} ⊆ ⋃ k : ℕ, E k := by
    intro X hX
    have htr_pos : 0 < t * r_n := mul_pos (by linarith) hr_pos
    obtain ⟨m, hm_nat⟩ := exists_nat_gt (H X / (t * r_n))
    have hm : H X / (t * r_n) < (2 : ℝ) ^ m := by
      have hm2 : (m : ℝ) < ((2 ^ m : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 2)
      exact_mod_cast hm_nat.trans hm2
    have hex : ∃ m : ℕ, H X < (2 : ℝ) ^ m * (t * r_n) := ⟨m, (div_lt_iff₀ htr_pos).mp hm⟩
    let m₀ : ℕ := Nat.find hex
    have hm₀_lt : H X < (2 : ℝ) ^ m₀ * (t * r_n) := Nat.find_spec hex
    have hm₀_ne : m₀ ≠ 0 := fun h0 ↦ by
      rw [h0, pow_zero, one_mul] at hm₀_lt
      exact not_lt_of_ge hX hm₀_lt
    rcases Nat.exists_eq_succ_of_ne_zero hm₀_ne with ⟨k, hk⟩
    have hk_not : ¬ (H X < (2 : ℝ) ^ k * (t * r_n)) :=
      Nat.find_min hex (show k < m₀ by rw [hk]; omega)
    refine Set.mem_iUnion.mpr ⟨k, ?_, ?_⟩
    · dsimp only [δ]
      linarith [not_lt.mp hk_not, show t * (2 : ℝ) ^ k * r_n = (2 : ℝ) ^ k * (t * r_n) by ring]
    · dsimp only [δ]
      rw [hk, pow_succ] at hm₀_lt
      linarith [hm₀_lt, show (2 : ℝ) ^ k * 2 * (t * r_n) = 2 * (t * (2 : ℝ) ^ k * r_n) by ring]
  have hE_bound : ∀ k : ℕ, μ.real (E k) ≤ 12 * C_peel * t⁻¹ * (2⁻¹ : ℝ) ^ k := by
    intro k
    have hk_ge1 : 1 ≤ t * (2 : ℝ) ^ k := by
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    have hδ_pos : 0 < δ k := by dsimp only [δ]; positivity
    have hr_le_3δ : r_n ≤ 3 * δ k := by
      dsimp only [δ]
      nlinarith [show r_n ≤ t * (2 : ℝ) ^ k * r_n from by nlinarith]
    have hE_sub : E k ⊆ {X : Fin n → ℝ | (δ k) ^ 2 / 2 ≤
        empiricalSupDiscrepancy P (ratPhiSet b g₀ (3 * δ k)) X} := by
      intro X hX
      have hH_ge : δ k ≤ H X := hX.1
      have hH_le : H X ≤ 2 * δ k := hX.2.le
      have hH2_ge : (δ k) ^ 2 ≤ hellingerSqPaper (mixtureMeasure b (npmle hn ha hb X))
          (mixtureMeasure b g₀) := by
        have hsq := pow_le_pow_left₀ hδ_pos.le hH_ge 2
        dsimp only [H] at hsq
        rwa [hellingerDist_def, Real.sq_sqrt (hellingerSqPaper_nonneg _ _)] at hsq
      have hbasic := hellingerSqPaper_npmle_le_empirical_diff hn ha hb g₀ X
      obtain ⟨f, hf_mem, hf_app⟩ := exists_rat_approx_phi ha hb (npmle hn ha hb X) g₀ hδ_pos
        (by positivity : 0 < (δ k) ^ 2 / 4) hH_le
      have hbdd : BddAbove ((fun h ↦ |empiricalExpectation X h - ∫ x, h x ∂P|) ''
          ratPhiSet b g₀ (3 * δ k)) := by
        refine ⟨5 / 2, ?_⟩
        rintro _ ⟨h, hh, rfl⟩
        have h1 : |empiricalExpectation X h| ≤ 5 / 4 := by
          rw [empiricalExpectation_def, Fintype.card_fin, abs_mul,
            abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
          have hs : |∑ i : Fin n, h (X i)| ≤ ∑ _i : Fin n, (5 / 4 : ℝ) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
              abs_le_ratPhiSet b g₀ (3 * δ k) h hh (X i))
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hs
          calc (n : ℝ)⁻¹ * |∑ i : Fin n, h (X i)|
              ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (5 / 4)) := mul_le_mul_of_nonneg_left hs (by positivity)
            _ = 5 / 4 := by field_simp [hn_pos.ne']
        have h2 : |∫ x, h x ∂P| ≤ 5 / 4 := by
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans ?_
          have hm := (measurable_ratPhiSet hb g₀ (3 * δ k) h hh).norm.aestronglyMeasurable
            (μ := P)
          have hi : Integrable (fun x : ℝ ↦ ‖h x‖) P :=
            Integrable.of_bound hm (5 / 4) (ae_of_all _ fun x ↦ by
              rw [norm_norm, Real.norm_eq_abs]; exact abs_le_ratPhiSet b g₀ (3 * δ k) h hh x)
          refine (integral_mono hi (integrable_const (5 / 4 : ℝ)) fun x ↦
            (Real.norm_eq_abs _).trans_le (abs_le_ratPhiSet b g₀ (3 * δ k) h hh x)).trans_eq ?_
          simp
        exact (abs_sub _ _).trans (by linarith)
      let fHat : ℝ → ℝ := fun x ↦ clampedHellingerPhi (mixtureHellingerTransform b
        (npmle hn ha hb X) g₀ x)
      have hemp_diff : |empiricalExpectation X fHat - empiricalExpectation X f| ≤
          (δ k) ^ 2 / 4 := by
        rw [← empiricalExpectation_sub, empiricalExpectation_def, Fintype.card_fin, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
        have hs : |∑ i : Fin n, (fHat (X i) - f (X i))| ≤ ∑ _i : Fin n, ((δ k) ^ 2 / 4) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hf_app (X i))
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hs
        calc (n : ℝ)⁻¹ * |∑ i : Fin n, (fHat (X i) - f (X i))|
            ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ((δ k) ^ 2 / 4)) :=
              mul_le_mul_of_nonneg_left hs (by positivity)
          _ = (δ k) ^ 2 / 4 := by field_simp [hn_pos.ne']
      have hint_diff : |∫ x, fHat x ∂P - ∫ x, f x ∂P| ≤ (δ k) ^ 2 / 4 := by
        have hpsi_meas : Measurable (mixtureHellingerTransform b (npmle hn ha hb X) g₀) := by
          have heq : mixtureHellingerTransform b (npmle hn ha hb X) g₀ =
              fun x ↦ (mixtureDensity b (npmle hn ha hb X) x - mixtureDensity b g₀ x) /
                (mixtureDensity b (npmle hn ha hb X) x + mixtureDensity b g₀ x) :=
            funext fun x ↦ mixtureHellingerTransform_def _ _ _ x
          rw [heq]
          exact ((continuous_mixtureDensity b _).sub
            (continuous_mixtureDensity b g₀)).measurable.div
            ((continuous_mixtureDensity b _).add (continuous_mixtureDensity b g₀)).measurable
        have hfHat_int : Integrable fHat P :=
          Integrable.of_bound
            (continuous_clampedHellingerPhi.measurable.comp hpsi_meas).aestronglyMeasurable
            (5 / 4) (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le
              (abs_clampedHellingerPhi_le _))
        have hf_int : Integrable f P :=
          Integrable.of_bound (measurable_ratPhiSet hb g₀ (3 * δ k) f hf_mem).aestronglyMeasurable
            (5 / 4) (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le
              (abs_le_ratPhiSet b g₀ (3 * δ k) f hf_mem x))
        rw [← integral_sub hfHat_int hf_int, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        refine (integral_mono (hfHat_int.sub hf_int).norm (integrable_const ((δ k) ^ 2 / 4))
          fun x ↦ (Real.norm_eq_abs _).trans_le (hf_app x)).trans_eq ?_
        simp
      have hsup : |empiricalExpectation X f - ∫ x, f x ∂P| ≤
          empiricalSupDiscrepancy P (ratPhiSet b g₀ (3 * δ k)) X :=
        abs_sub_le_empiricalSupDiscrepancy hbdd hf_mem
      have hemp_f : empiricalExpectation X fHat - ∫ x, fHat x ∂P ≤
          empiricalSupDiscrepancy P (ratPhiSet b g₀ (3 * δ k)) X + (δ k) ^ 2 / 2 := by
        have h1 := (abs_le.mp hemp_diff).2
        have h2 := (abs_le.mp hint_diff).1
        have h3 := (abs_le.mp hsup).2
        linarith
      change (δ k) ^ 2 / 2 ≤ empiricalSupDiscrepancy P (ratPhiSet b g₀ (3 * δ k)) X
      linarith [hH2_ge, hbasic, hemp_f]
    have hmeas_disc : Measurable (empiricalSupDiscrepancy P (ratPhiSet b g₀ (3 * δ k)) :
        (Fin n → ℝ) → ℝ) :=
      measurable_empiricalSupDiscrepancy P (countable_ratPhiSet b g₀ (3 * δ k))
        (measurable_ratPhiSet hb g₀ (3 * δ k))
    have hint_disc : Integrable (empiricalSupDiscrepancy P (ratPhiSet b g₀ (3 * δ k))) μ :=
      integrable_empiricalSupDiscrepancy_of_bdd P (countable_ratPhiSet b g₀ (3 * δ k))
        (measurable_ratPhiSet hb g₀ (3 * δ k)) (by norm_num) (abs_le_ratPhiSet b g₀ (3 * δ k))
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun X ↦ empiricalSupDiscrepancy_nonneg P (ratPhiSet b g₀ (3 * δ k)) X)
      hint_disc ((δ k) ^ 2 / 2)
    have hint_peel := hpeel hn hb g₀ (hr_eq ▸ hr_le_3δ)
    rw [← hr_eq] at hint_peel
    have h_meas_mono : μ.real (E k) ≤
        μ.real {X : Fin n → ℝ | (δ k) ^ 2 / 2 ≤
          empiricalSupDiscrepancy P (ratPhiSet b g₀ (3 * δ k)) X} :=
      measureReal_mono hE_sub
    have h_markov_div : μ.real {X : Fin n → ℝ | (δ k) ^ 2 / 2 ≤
          empiricalSupDiscrepancy P (ratPhiSet b g₀ (3 * δ k)) X} ≤
        2 / (δ k) ^ 2 *
          (C_peel * (r_n * (3 * δ k) + r_n ^ (4 / 3 : ℝ) * (3 * δ k) ^ (2 / 3 : ℝ))) := by
      have h1 : (δ k) ^ 2 / 2 * μ.real {X : Fin n → ℝ | (δ k) ^ 2 / 2 ≤
            empiricalSupDiscrepancy P (ratPhiSet b g₀ (3 * δ k)) X} ≤
          C_peel * (r_n * (3 * δ k) + r_n ^ (4 / 3 : ℝ) * (3 * δ k) ^ (2 / 3 : ℝ)) := by
        simpa only [Measure.real_def] using hmarkov.trans hint_peel
      rw [div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos hδ_pos)]
      linarith
    have h_alg : 2 / (δ k) ^ 2 *
          (C_peel * (r_n * (3 * δ k) + r_n ^ (4 / 3 : ℝ) * (3 * δ k) ^ (2 / 3 : ℝ))) ≤
        12 * C_peel * t⁻¹ * (2⁻¹ : ℝ) ^ k := by
      have h3_23 : (3 : ℝ) ^ (2 / 3 : ℝ) ≤ 3 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (by norm_num)).trans_eq
          (Real.rpow_one 3)
      have hrδ_eq : r_n / δ k = t⁻¹ * (2⁻¹ : ℝ) ^ k := by
        dsimp only [δ]; field_simp [hr_pos.ne', hδ_pos.ne']
        rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
      have hrδ_le1 : r_n / δ k ≤ 1 := by
        rw [hrδ_eq]
        exact (mul_le_mul (inv_le_one_of_one_le₀ ht) (pow_le_one₀ (by norm_num) (by norm_num))
          (by positivity) zero_le_one).trans_eq (one_mul 1)
      have hrδ_43 : (r_n / δ k) ^ (4 / 3 : ℝ) ≤ r_n / δ k := by
        have hpos_ratio : 0 < r_n / δ k := div_pos hr_pos hδ_pos
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos_ratio hrδ_le1
          (by norm_num : (1 : ℝ) ≤ 4 / 3)
      have hterm2 : r_n ^ (4 / 3 : ℝ) * (3 * δ k) ^ (2 / 3 : ℝ) / (δ k) ^ 2 ≤
          3 * (r_n / δ k) := by
        rw [Real.mul_rpow (by norm_num) hδ_pos.le]
        have hsplit : r_n ^ (4 / 3 : ℝ) * ((3 : ℝ) ^ (2 / 3 : ℝ) * (δ k) ^ (2 / 3 : ℝ)) /
              (δ k) ^ 2 =
            (3 : ℝ) ^ (2 / 3 : ℝ) * (r_n / δ k) ^ (4 / 3 : ℝ) := by
          have h43 : (δ k) ^ (4 / 3 : ℝ) * (δ k) ^ (2 / 3 : ℝ) = (δ k) ^ 2 := by
            rw [← Real.rpow_add hδ_pos]; norm_num
          rw [Real.div_rpow hr_pos.le hδ_pos.le]
          conv_lhs => rw [← h43]
          have h43_ne : (δ k) ^ (4 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hδ_pos _).ne'
          field_simp [h43_ne]
        rw [hsplit]
        exact mul_le_mul h3_23 hrδ_43 (Real.rpow_nonneg (div_nonneg hr_pos.le hδ_pos.le) _)
          (by norm_num)
      have hterm1 : r_n * (3 * δ k) / (δ k) ^ 2 = 3 * (r_n / δ k) := by
        field_simp [hδ_pos.ne']
      calc 2 / (δ k) ^ 2 *
            (C_peel * (r_n * (3 * δ k) + r_n ^ (4 / 3 : ℝ) * (3 * δ k) ^ (2 / 3 : ℝ)))
          = 2 * C_peel * (r_n * (3 * δ k) / (δ k) ^ 2 +
              r_n ^ (4 / 3 : ℝ) * (3 * δ k) ^ (2 / 3 : ℝ) / (δ k) ^ 2) := by ring
        _ ≤ 2 * C_peel * (3 * (r_n / δ k) + 3 * (r_n / δ k)) := by
            rw [hterm1]; gcongr
        _ = 12 * C_peel * (r_n / δ k) := by ring
        _ = 12 * C_peel * t⁻¹ * (2⁻¹ : ℝ) ^ k := by rw [hrδ_eq]; ring
    exact h_meas_mono.trans (h_markov_div.trans h_alg)
  have hsumm : Summable (fun k : ℕ ↦ 12 * C_peel * t⁻¹ * (2⁻¹ : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htsum_val : ∑' k : ℕ, 12 * C_peel * t⁻¹ * (2⁻¹ : ℝ) ^ k = 24 * C_peel * t⁻¹ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num; ring
  have henn : μ {X : Fin n → ℝ | t * r_n ≤ H X} ≤
      ENNReal.ofReal (∑' k : ℕ, 12 * C_peel * t⁻¹ * (2⁻¹ : ℝ) ^ k) := by
    refine (measure_mono hsub_union).trans ((measure_iUnion_le E).trans ?_)
    have hts : ∑' k : ℕ, μ (E k) ≤
        ∑' k : ℕ, ENNReal.ofReal (12 * C_peel * t⁻¹ * (2⁻¹ : ℝ) ^ k) :=
      tsum_le_tsum fun k ↦ by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E k))]
        exact ENNReal.ofReal_le_ofReal (hE_bound k)
    exact hts.trans_eq (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsumm).symm
  rw [htsum_val] at henn
  rw [Measure.real_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) henn

end PeelingBound

end Papers.arxiv_2608_25997
