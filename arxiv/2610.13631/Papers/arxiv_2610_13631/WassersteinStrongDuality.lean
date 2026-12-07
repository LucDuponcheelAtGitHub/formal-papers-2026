module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea P. Hernandez, Michael Ibrahim, Nagi
   Gebraeel, "Private and Distributionally Robust Federated Multiclass Classification",
   arXiv:2610.13631 (v1), https://arxiv.org/abs/2610.13631v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13631.WassersteinWeakDuality

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Exact Wasserstein DRO Strong Duality for Multiclass Crammer–Singer Loss

Formalizes the constructive KKT optimality conditions and exact 1-Wasserstein DRO strong duality
theorem for the multiclass Crammer–Singer loss under the separable feature–label transportation
metric (Appendix A.1, of `arXiv:2610.13631v1`, *"Private and
Distributionally Robust Federated Multiclass Classification"*):

1. **Dual slope optimality conditions**: right-derivative and left-derivative slope bounds
   (`droDualMin_right_slope_le`, `droDualMin_left_slope_ge`) characterizing dual minimizers
   `lam_star ≥ dualNormPenalty e M_g`.
2. **Continuous perturbation attainment on the boundary `λ* = φ(M_g)`**: three-branch transport
   construction (`continuousPerturbation_attains_sup`) approaching the dual objective when
   `r_rem > 0` and `φ(M_g) > 0`.
3. **Exact Wasserstein DRO strong duality**:
   `sSup_crammerSingerLoss_wassersteinAmbiguitySet_eq_inf`, establishing zero duality gap across all
   boundary and interior regimes (`r_g = 0`, `λ* = φ(M_g)`, and `λ* > φ(M_g)`).

## Main declarations

- `Papers.arxiv_2610_13631.sSup_crammerSingerLoss_wassersteinAmbiguitySet_eq_inf`.

## Source correspondence

- `main.tex`, Section 3 (lines 250–285) and Appendix A.1 (lines 880–925).

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_13631

section WassersteinDROStrongDuality

private lemma droDualMin_right_slope_le {K P N_g : ℕ} [NeZero K] [NeZero N_g] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    {r_g κ : ℝ} (hr : 0 ≤ r_g) (hκ : 0 < κ)
    {samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)}
    (hy : ∀ n : Fin N_g, (samples n).2 ∈ oneHotLabelSet K)
    (M_g : Matrix (Fin K) (Fin P) ℝ) {lam_star : ℝ}
    (hlam_ge : dualNormPenalty e M_g ≤ lam_star)
    (hmin : ∀ lam, dualNormPenalty e M_g ≤ lam →
      droDualObj e r_g κ samples M_g lam_star ≤ droDualObj e r_g κ samples M_g lam) :
    let I_gt : Finset (Fin N_g) := by
      classical
      exact Finset.univ.filter fun n ↦
        ∃ h : (flipIndexSet (samples n).2).Nonempty,
          crammerSingerLoss M_g (e (samples n).1) (samples n).2 <
            crammerSingerLoss M_g (e (samples n).1)
              (oneHotLabel (optimalFlipIdx e M_g (samples n).1 h)) - κ * lam_star
    (κ / N_g) * (I_gt.card : ℝ) ≤ r_g := by
  classical
  intro I_gt
  have hNpos : (0 : ℝ) < N_g := Nat.cast_pos.mpr (NeZero.pos N_g)
  by_cases hI : I_gt.Nonempty
  · let gap : Fin N_g → ℝ := fun n ↦
      if h : (flipIndexSet (samples n).2).Nonempty then
        let d := (crammerSingerLoss M_g (e (samples n).1)
          (oneHotLabel (optimalFlipIdx e M_g (samples n).1 h)) - κ * lam_star) -
          crammerSingerLoss M_g (e (samples n).1) (samples n).2
        if 0 < d then d / κ else 1
      else 1
    have hgap_pos : ∀ n : Fin N_g, 0 < gap n := fun n ↦ by
      dsimp [gap]
      by_cases h1 : (flipIndexSet (samples n).2).Nonempty
      · simp only [h1, dite_true]
        by_cases h2 : 0 < (crammerSingerLoss M_g (e (samples n).1)
            (oneHotLabel (optimalFlipIdx e M_g (samples n).1 h1)) - κ * lam_star) -
            crammerSingerLoss M_g (e (samples n).1) (samples n).2
        · simp only [h2, ite_true]
          exact div_pos h2 hκ
        · simp only [h2, ite_false]
          exact zero_lt_one
      · simp only [h1, dite_false]
        exact zero_lt_one
    let δ : ℝ := I_gt.inf' hI gap
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hI).mpr fun n _ ↦ hgap_pos n
    have hmin' := hmin (lam_star + δ) (by linarith)
    have hsum_le : ∑ n : Fin N_g,
        localRobustLoss e κ M_g (samples n).1 (samples n).2 (lam_star + δ) ≤
        (∑ n : Fin N_g, localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star) -
          (I_gt.card : ℝ) * (κ * δ) := by
      have hterm : ∀ n : Fin N_g,
          localRobustLoss e κ M_g (samples n).1 (samples n).2 (lam_star + δ) ≤
            localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star -
              if n ∈ I_gt then κ * δ else 0 := fun n ↦ by
        by_cases hn : n ∈ I_gt
        · simp only [hn, ite_true]
          obtain ⟨h, hlt⟩ := (Finset.mem_filter.mp hn).2
          have hδ_le : δ ≤ gap n := Finset.inf'_le gap hn
          have hgap_eq : gap n = ((crammerSingerLoss M_g (e (samples n).1)
              (oneHotLabel (optimalFlipIdx e M_g (samples n).1 h)) - κ * lam_star) -
              crammerSingerLoss M_g (e (samples n).1) (samples n).2) / κ := by
            dsimp [gap]
            simp only [h, dite_true, sub_pos.mpr hlt, ite_true]
          rw [hgap_eq, le_div_iff₀ hκ] at hδ_le
          rw [localRobustLoss_eq_max_of_nonempty e κ M_g (samples n).1 (hy n) h (lam_star + δ),
            localRobustLoss_eq_max_of_nonempty e κ M_g (samples n).1 (hy n) h lam_star,
            max_eq_right hlt.le, max_eq_right (by linarith)]
          linarith
        · simp only [hn, ite_false, sub_zero]
          exact localRobustLoss_antitone e hκ M_g (samples n).1 (samples n).2 (by linarith)
      calc
        ∑ n : Fin N_g, localRobustLoss e κ M_g (samples n).1 (samples n).2 (lam_star + δ)
            ≤ ∑ n : Fin N_g, (localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star -
                if n ∈ I_gt then κ * δ else 0) := Finset.sum_le_sum fun n _ ↦ hterm n
        _ = (∑ n : Fin N_g, localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star) -
              ∑ n : Fin N_g, (if n ∈ I_gt then κ * δ else 0) :=
            Finset.sum_sub_distrib (f := fun n ↦
              localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star)
              (g := fun n ↦ if n ∈ I_gt then κ * δ else 0)
        _ = (∑ n : Fin N_g, localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star) -
              (I_gt.card : ℝ) * (κ * δ) := by rw [sum_ite_mem_const]
    rw [droDualObj_def, droDualObj_def] at hmin'
    have hmul_sum : (N_g : ℝ)⁻¹ * ∑ n : Fin N_g,
        localRobustLoss e κ M_g (samples n).1 (samples n).2 (lam_star + δ) ≤
        (N_g : ℝ)⁻¹ * (∑ n : Fin N_g,
          localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star) -
        ((κ / N_g) * (I_gt.card : ℝ)) * δ := by
      calc
        (N_g : ℝ)⁻¹ * ∑ n : Fin N_g,
            localRobustLoss e κ M_g (samples n).1 (samples n).2 (lam_star + δ)
            ≤ (N_g : ℝ)⁻¹ * ((∑ n : Fin N_g,
                localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star) -
                (I_gt.card : ℝ) * (κ * δ)) :=
              mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hNpos.le)
        _ = (N_g : ℝ)⁻¹ * (∑ n : Fin N_g,
                localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star) -
              ((κ / N_g) * (I_gt.card : ℝ)) * δ := by ring
    have hdiff_nonneg : 0 ≤ δ * (r_g - (κ / N_g) * (I_gt.card : ℝ)) := by linarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hdiff_nonneg hδ_pos)
  · rw [Finset.not_nonempty_iff_eq_empty] at hI
    simp [hI, hr]

private lemma droDualMin_left_slope_ge {K P N_g : ℕ} [NeZero K] [NeZero N_g] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    {r_g κ : ℝ} (hκ : 0 < κ)
    {samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)}
    (hy : ∀ n : Fin N_g, (samples n).2 ∈ oneHotLabelSet K)
    (M_g : Matrix (Fin K) (Fin P) ℝ) {lam_star : ℝ}
    (hlam_gt : dualNormPenalty e M_g < lam_star)
    (hmin : ∀ lam, dualNormPenalty e M_g ≤ lam →
      droDualObj e r_g κ samples M_g lam_star ≤ droDualObj e r_g κ samples M_g lam) :
    let I_gt : Finset (Fin N_g) := by
      classical
      exact Finset.univ.filter fun n ↦
        ∃ h : (flipIndexSet (samples n).2).Nonempty,
          crammerSingerLoss M_g (e (samples n).1) (samples n).2 <
            crammerSingerLoss M_g (e (samples n).1)
              (oneHotLabel (optimalFlipIdx e M_g (samples n).1 h)) - κ * lam_star
    let I_eq : Finset (Fin N_g) := by
      classical
      exact Finset.univ.filter fun n ↦
        ∃ h : (flipIndexSet (samples n).2).Nonempty,
          crammerSingerLoss M_g (e (samples n).1) (samples n).2 =
            crammerSingerLoss M_g (e (samples n).1)
              (oneHotLabel (optimalFlipIdx e M_g (samples n).1 h)) - κ * lam_star
    r_g ≤ (κ / N_g) * ((I_gt.card : ℝ) + (I_eq.card : ℝ)) := by
  classical
  intro I_gt I_eq
  have hNpos : (0 : ℝ) < N_g := Nat.cast_pos.mpr (NeZero.pos N_g)
  let δ_n : Fin N_g → ℝ := fun n ↦
    if h : (flipIndexSet (samples n).2).Nonempty then
      let d := crammerSingerLoss M_g (e (samples n).1) (samples n).2 -
        (crammerSingerLoss M_g (e (samples n).1)
          (oneHotLabel (optimalFlipIdx e M_g (samples n).1 h)) - κ * lam_star)
      if 0 < d then d / κ else 1
    else 1
  have hδ_n_pos : ∀ n : Fin N_g, 0 < δ_n n := fun n ↦ by
    dsimp [δ_n]
    by_cases h1 : (flipIndexSet (samples n).2).Nonempty
    · simp only [h1, dite_true]
      by_cases h2 : 0 < crammerSingerLoss M_g (e (samples n).1) (samples n).2 -
          (crammerSingerLoss M_g (e (samples n).1)
            (oneHotLabel (optimalFlipIdx e M_g (samples n).1 h1)) - κ * lam_star)
      · simp only [h2, ite_true]
        exact div_pos h2 hκ
      · simp only [h2, ite_false]
        exact zero_lt_one
    · simp only [h1, dite_false]
      exact zero_lt_one
  let δ : ℝ := min (lam_star - dualNormPenalty e M_g)
    (Finset.univ.inf' Finset.univ_nonempty δ_n)
  have hδ_pos : 0 < δ :=
    lt_min (sub_pos.mpr hlam_gt) ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr
      fun n _ ↦ hδ_n_pos n)
  have hle_min : δ ≤ lam_star - dualNormPenalty e M_g := min_le_left _ _
  have hmin' := hmin (lam_star - δ) (by linarith)
  have hsum_le : ∑ n : Fin N_g,
      localRobustLoss e κ M_g (samples n).1 (samples n).2 (lam_star - δ) ≤
      (∑ n : Fin N_g, localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star) +
        ((I_gt ∪ I_eq).card : ℝ) * (κ * δ) := by
    have hterm : ∀ n : Fin N_g,
        localRobustLoss e κ M_g (samples n).1 (samples n).2 (lam_star - δ) ≤
          localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star +
            if n ∈ I_gt ∪ I_eq then κ * δ else 0 := fun n ↦ by
      by_cases hn : n ∈ I_gt ∪ I_eq
      · simp only [hn, ite_true]
        rcases Finset.mem_union.mp hn with hn_gt | hn_eq
        · obtain ⟨h, hlt⟩ := (Finset.mem_filter.mp hn_gt).2
          rw [localRobustLoss_eq_max_of_nonempty e κ M_g (samples n).1 (hy n) h (lam_star - δ),
            localRobustLoss_eq_max_of_nonempty e κ M_g (samples n).1 (hy n) h lam_star,
            max_eq_right hlt.le, max_eq_right (by linarith [mul_pos hκ hδ_pos])]
          linarith
        · obtain ⟨h, heq⟩ := (Finset.mem_filter.mp hn_eq).2
          rw [localRobustLoss_eq_max_of_nonempty e κ M_g (samples n).1 (hy n) h (lam_star - δ),
            localRobustLoss_eq_max_of_nonempty e κ M_g (samples n).1 (hy n) h lam_star,
            max_eq_left heq.ge, max_eq_right (by linarith [mul_pos hκ hδ_pos])]
          linarith
      · simp only [hn, ite_false, add_zero]
        have hn_gt : n ∉ I_gt := fun h ↦ hn (Finset.mem_union_left _ h)
        have hn_eq : n ∉ I_eq := fun h ↦ hn (Finset.mem_union_right _ h)
        by_cases hne : (flipIndexSet (samples n).2).Nonempty
        · have hlt : crammerSingerLoss M_g (e (samples n).1)
              (oneHotLabel (optimalFlipIdx e M_g (samples n).1 hne)) - κ * lam_star <
              crammerSingerLoss M_g (e (samples n).1) (samples n).2 := by
            have hle : crammerSingerLoss M_g (e (samples n).1)
                (oneHotLabel (optimalFlipIdx e M_g (samples n).1 hne)) - κ * lam_star ≤
                crammerSingerLoss M_g (e (samples n).1) (samples n).2 :=
              le_of_not_gt fun h ↦ hn_gt (Finset.mem_filter.mpr ⟨Finset.mem_univ n, hne, h⟩)
            refine lt_of_le_of_ne hle fun heq ↦ hn_eq
              (Finset.mem_filter.mpr ⟨Finset.mem_univ n, hne, heq.symm⟩)
          have hδ_le : δ ≤ δ_n n :=
            (min_le_right _ _).trans (Finset.inf'_le δ_n (Finset.mem_univ n))
          have hδ_eq : δ_n n = (crammerSingerLoss M_g (e (samples n).1) (samples n).2 -
              (crammerSingerLoss M_g (e (samples n).1)
                (oneHotLabel (optimalFlipIdx e M_g (samples n).1 hne)) - κ * lam_star)) / κ := by
            dsimp [δ_n]
            simp only [hne, dite_true, sub_pos.mpr hlt, ite_true]
          rw [hδ_eq, le_div_iff₀ hκ] at hδ_le
          rw [localRobustLoss_eq_max_of_nonempty e κ M_g (samples n).1 (hy n) hne (lam_star - δ),
            localRobustLoss_eq_max_of_nonempty e κ M_g (samples n).1 (hy n) hne lam_star,
            max_eq_left hlt.le, max_eq_left (by linarith)]
        · rw [localRobustLoss_eq_self_of_empty e κ M_g (samples n).1 (hy n) hne (lam_star - δ),
            localRobustLoss_eq_self_of_empty e κ M_g (samples n).1 (hy n) hne lam_star]
    calc
      ∑ n : Fin N_g, localRobustLoss e κ M_g (samples n).1 (samples n).2 (lam_star - δ)
          ≤ ∑ n : Fin N_g, (localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star +
              if n ∈ I_gt ∪ I_eq then κ * δ else 0) := Finset.sum_le_sum fun n _ ↦ hterm n
      _ = (∑ n : Fin N_g, localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star) +
            ∑ n : Fin N_g, (if n ∈ I_gt ∪ I_eq then κ * δ else 0) :=
          Finset.sum_add_distrib (f := fun n ↦
            localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star)
            (g := fun n ↦ if n ∈ I_gt ∪ I_eq then κ * δ else 0)
      _ = (∑ n : Fin N_g, localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star) +
            ((I_gt ∪ I_eq).card : ℝ) * (κ * δ) := by rw [sum_ite_mem_const]
  have hdisj : Disjoint I_gt I_eq := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    obtain ⟨h1, hlt⟩ := (Finset.mem_filter.mp hn1).2
    obtain ⟨h2, heq⟩ := (Finset.mem_filter.mp hn2).2
    have hsub : optimalFlipIdx e M_g (samples n).1 h1 =
        optimalFlipIdx e M_g (samples n).1 h2 := rfl
    rw [hsub] at hlt
    linarith
  have hcard_union : ((I_gt ∪ I_eq).card : ℝ) = (I_gt.card : ℝ) + (I_eq.card : ℝ) := by
    rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  rw [hcard_union] at hsum_le
  rw [droDualObj_def, droDualObj_def] at hmin'
  have hmul_sum : (N_g : ℝ)⁻¹ * ∑ n : Fin N_g,
      localRobustLoss e κ M_g (samples n).1 (samples n).2 (lam_star - δ) ≤
      (N_g : ℝ)⁻¹ * (∑ n : Fin N_g,
        localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star) +
      ((κ / N_g) * ((I_gt.card : ℝ) + (I_eq.card : ℝ))) * δ := by
    calc
      (N_g : ℝ)⁻¹ * ∑ n : Fin N_g,
          localRobustLoss e κ M_g (samples n).1 (samples n).2 (lam_star - δ)
          ≤ (N_g : ℝ)⁻¹ * ((∑ n : Fin N_g,
              localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star) +
              ((I_gt.card : ℝ) + (I_eq.card : ℝ)) * (κ * δ)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hNpos.le)
      _ = (N_g : ℝ)⁻¹ * (∑ n : Fin N_g,
              localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star) +
            ((κ / N_g) * ((I_gt.card : ℝ) + (I_eq.card : ℝ))) * δ := by ring
  have hdiff_nonneg : 0 ≤ δ * ((κ / N_g) * ((I_gt.card : ℝ) + (I_eq.card : ℝ)) - r_g) := by
    linarith
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hdiff_nonneg hδ_pos)

private lemma continuousPerturbation_attains_sup {K P N_g : ℕ} [NeZero K] [NeZero N_g]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (Fin P → ℝ)) {r_g κ : ℝ} (hκ : 0 < κ)
    {samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)}
    (hy : ∀ n : Fin N_g, (samples n).2 ∈ oneHotLabelSet K)
    (M_g : Matrix (Fin K) (Fin P) ℝ)
    {I_gt : Finset (Fin N_g)} {yFlip : Fin N_g → EuclideanSpace ℝ (Fin K)}
    (hyFlip : ∀ n : Fin N_g, yFlip n ∈ oneHotLabelSet K)
    (hgt_spec : ∀ n ∈ I_gt, yFlip n ≠ (samples n).2 ∧
      crammerSingerLoss M_g (e (samples n).1) (yFlip n) =
        localRobustLoss e κ M_g (samples n).1 (samples n).2 (dualNormPenalty e M_g) +
          κ * dualNormPenalty e M_g)
    (hnot_gt_stay : ∀ n ∉ I_gt, crammerSingerLoss M_g (e (samples n).1) (samples n).2 =
      localRobustLoss e κ M_g (samples n).1 (samples n).2 (dualNormPenalty e M_g))
    (hr_rem_pos : 0 < r_g - (κ / N_g) * (I_gt.card : ℝ))
    (hφ_pos : 0 < dualNormPenalty e M_g) :
    droDualObj e r_g κ samples M_g (dualNormPenalty e M_g) ≤
      sSup ((fun Q ↦ ∫ ξ, crammerSingerLoss M_g (e ξ.1) ξ.2 ∂Q) ''
        wassersteinAmbiguitySet r_g κ (uniformProbMeasure samples)) := by
  classical
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  have hNpos : (0 : ℝ) < N_g := Nat.cast_pos.mpr (NeZero.pos N_g)
  let P₀ := uniformProbMeasure samples
  let primalSet := (fun Q ↦ ∫ ξ, crammerSingerLoss M_g (e ξ.1) ξ.2 ∂Q) ''
    wassersteinAmbiguitySet r_g κ P₀
  let φ := dualNormPenalty e M_g
  let r_rem : ℝ := r_g - (κ / N_g) * (I_gt.card : ℝ)
  have hprimal_bdd : BddAbove primalSet := by
    refine ⟨droDualObj e r_g κ samples M_g φ, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    exact integral_crammerSingerLoss_le_dualObj e
      (by
        have hnonneg : 0 ≤ (κ / N_g) * (I_gt.card : ℝ) := by positivity
        linarith [hr_rem_pos])
      hκ M_g hQ le_rfl
  obtain ⟨i_star, j_star, u_star, hu_norm, hu_attain⟩ :=
    exists_unit_vec_attain_dualNormPenalty e M_g hφ_pos
  let n₀ : Fin N_g := ⟨0, NeZero.pos N_g⟩
  let x₀ := (samples n₀).1
  let y₀ := (samples n₀).2
  let w : Fin N_g → ℝ := fun n ↦ if n ∈ I_gt then 1 else 0
  have hw0 : ∀ n, 0 ≤ w n := fun n ↦ by dsimp [w]; split_ifs <;> norm_num
  have hw1 : ∀ n, w n ≤ 1 := fun n ↦ by dsimp [w]; split_ifs <;> norm_num
  have hsum_ind : ∑ n : Fin N_g, (w n / N_g) * κ = (κ / N_g) * (I_gt.card : ℝ) := by
    have hterm : ∀ n : Fin N_g, (w n / N_g) * κ = if n ∈ I_gt then κ / N_g else 0 := fun n ↦ by
      dsimp [w]; split_ifs <;> ring
    simp_rw [hterm, sum_ite_mem_const, mul_comm]
  let c₀ : ℝ := if oneHotLabel j_star = y₀ then 0 else κ
  have hc₀ : 0 ≤ c₀ := by dsimp [c₀]; split_ifs <;> [exact le_rfl; exact hκ.le]
  let ε₀ : ℝ := min (1 / 2) ((r_rem * N_g) / (c₀ + 1))
  have hε₀_pos : 0 < ε₀ :=
    lt_min (by norm_num) (div_pos (mul_pos hr_rem_pos hNpos) (by linarith))
  have hε₀_le : ε₀ ≤ 1 / 2 := min_le_left _ _
  let C_const : ℝ := (M_g *ᵥ e x₀) i_star - (M_g *ᵥ e x₀) j_star +
    if i_star = j_star then 0 else 1
  let L₀ := localRobustLoss e κ M_g x₀ y₀ φ
  let K_err : ℝ := (C_const + (w n₀ * κ - c₀) * φ - (L₀ + w n₀ * κ * φ)) / N_g
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let ε : ℝ := min (ε₀ / 2) (η / (|K_err| + 1))
  have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hη (by positivity))
  have hε_lt : ε < ε₀ := (min_le_left _ _).trans_lt (by linarith)
  have hε_le1 : ε ≤ 1 := hε_lt.le.trans (hε₀_le.trans (by norm_num))
  let t_ε : ℝ := (r_rem * N_g + w n₀ * ε * κ) / ε - c₀
  have ht_pos : 0 < t_ε := by
    have h1 : (r_rem * N_g) / ε₀ ≤ (r_rem * N_g) / ε :=
      div_le_div_of_nonneg_left (mul_nonneg hr_rem_pos.le hNpos.le) hε_pos hε_lt.le
    have h2 : c₀ + 1 ≤ (r_rem * N_g) / ε₀ := by
      have hε₀_r : ε₀ ≤ (r_rem * N_g) / (c₀ + 1) := min_le_right _ _
      rw [le_div_iff₀ hε₀_pos]
      rw [le_div_iff₀ (by linarith : 0 < c₀ + 1)] at hε₀_r
      linarith
    have h3 : 0 ≤ (w n₀ * ε * κ) / ε :=
      div_nonneg (mul_nonneg (mul_nonneg (hw0 n₀) hε_pos.le) hκ.le) hε_pos.le
    have h4 : (r_rem * N_g + w n₀ * ε * κ) / ε =
        (r_rem * N_g) / ε + (w n₀ * ε * κ) / ε := add_div _ _ _
    linarith
  let zExtra : E × EuclideanSpace ℝ (Fin K) := (x₀ + t_ε • u_star, oneHotLabel j_star)
  let Q_ε := finiteProbMeasure (threeBranchPts samples yFlip zExtra) (threeBranchWeights N_g w ε)
  have hQε_mem : Q_ε ∈ wassersteinAmbiguitySet r_g κ P₀ := by
    refine threeBranchMeasure_mem_wassersteinAmbiguitySet e hκ hy hw0 hw1 hyFlip
      hε_pos.le hε_le1 (oneHotLabel_mem_oneHotLabelSet j_star) ?_
    have hcost_n : ∀ n : Fin N_g,
        threeBranchWeights N_g w ε (n, 1) * (if (samples n).2 = yFlip n then 0 else κ) +
          threeBranchWeights N_g w ε (n, 2) * separableTransportCost κ (samples n) zExtra ≤
          (w n / N_g) * κ + if n = n₀ then r_rem else 0 := fun n ↦ by
      by_cases hn : n = n₀
      · have hn0 : n = ⟨0, NeZero.pos N_g⟩ := hn
        have hw1_eq : threeBranchWeights N_g w ε (n, 1) = w n * (1 - ε) / N_g :=
          threeBranchWeights_apply_one_eq N_g w ε hn0
        have hw2_eq : threeBranchWeights N_g w ε (n, 2) = ε / N_g :=
          threeBranchWeights_apply_two_eq N_g w ε hn0
        have hd_extra : separableTransportCost κ (samples n) zExtra = t_ε + c₀ := by
          rw [separableTransportCost_def]
          have hnorm : ‖(samples n).1 - (x₀ + t_ε • u_star)‖ = t_ε := by
            rw [hn]
            change ‖x₀ - (x₀ + t_ε • u_star)‖ = t_ε
            rw [sub_add_cancel_left, norm_neg, norm_smul,
              Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one]
          have hlab : (if (samples n).2 = oneHotLabel j_star then (0 : ℝ) else κ) = c₀ := by
            rw [hn]
            change (if y₀ = oneHotLabel j_star then (0 : ℝ) else κ) = c₀
            dsimp [c₀]
            by_cases h : y₀ = oneHotLabel j_star <;> simp [h, eq_comm]
          rw [hnorm, hlab]
        rw [hw1_eq, hw2_eq, hd_extra]
        simp only [hn, ite_true]
        have h1 : (w n * (1 - ε) / N_g) * (if (samples n).2 = yFlip n then 0 else κ) ≤
            (w n * (1 - ε) / N_g) * κ := by
          refine mul_le_mul_of_nonneg_left ?_
            (div_nonneg (mul_nonneg (hw0 n) (by linarith)) hNpos.le)
          split_ifs <;> [exact hκ.le; exact le_rfl]
        have h2 : (ε / N_g) * (t_ε + c₀) = r_rem + (w n * ε / N_g) * κ := by
          rw [hn]
          dsimp [t_ε]
          have hε_ne : ε ≠ 0 := hε_pos.ne'
          have hN_ne : (N_g : ℝ) ≠ 0 := hNpos.ne'
          field_simp
          ring
        have hcomb1 : (w n * (1 - ε) / N_g) * κ + (r_rem + (w n * ε / N_g) * κ) =
            (w n / N_g) * κ + r_rem := by ring
        rw [hn] at h1 h2 hcomb1
        linarith
      · have hn0 : n ≠ ⟨0, NeZero.pos N_g⟩ := hn
        have hw1_eq : threeBranchWeights N_g w ε (n, 1) = w n / N_g :=
          threeBranchWeights_apply_one_ne N_g w ε hn0
        have hw2_eq : threeBranchWeights N_g w ε (n, 2) = 0 :=
          threeBranchWeights_apply_two_ne N_g w ε hn0
        rw [hw1_eq, hw2_eq, zero_mul, add_zero]
        simp only [hn, ite_false, add_zero]
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hw0 n) hNpos.le)
        split_ifs <;> [exact hκ.le; exact le_rfl]
    calc
      ∑ n : Fin N_g,
          (threeBranchWeights N_g w ε (n, 1) * (if (samples n).2 = yFlip n then 0 else κ) +
            threeBranchWeights N_g w ε (n, 2) * separableTransportCost κ (samples n) zExtra)
          ≤ ∑ n : Fin N_g, ((w n / N_g) * κ + if n = n₀ then r_rem else 0) :=
            Finset.sum_le_sum fun n _ ↦ hcost_n n
      _ = (∑ n : Fin N_g, (w n / N_g) * κ) + r_rem := by simp [Finset.sum_add_distrib]
      _ = r_g := by rw [hsum_ind]; ring
  have hloss_extra : C_const + t_ε * φ ≤ crammerSingerLoss M_g (e zExtra.1) zExtra.2 := by
    dsimp [zExtra]
    rw [crammerSingerLoss_oneHotLabel]
    have hle := Finset.le_sup' (fun k : Fin K ↦
      (M_g *ᵥ e (x₀ + t_ε • u_star)) k -
        (M_g *ᵥ e (x₀ + t_ε • u_star)) j_star + if k = j_star then 0 else 1)
      (Finset.mem_univ i_star)
    have hlin : (M_g *ᵥ e (x₀ + t_ε • u_star)) i_star -
        (M_g *ᵥ e (x₀ + t_ε • u_star)) j_star + (if i_star = j_star then 0 else 1) =
        C_const + t_ε * Optimization.coordDotFunctional e
          (Matrix.vecMul (oneHotLabel i_star - oneHotLabel j_star) M_g) u_star := by
      rw [coordDotFunctional_oneHotLabel_sub, map_add, map_smul,
        Matrix.mulVec_add, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, C_const]
      ring
    rw [hlin, hu_attain] at hle
    exact hle
  have hint_Qε : droDualObj e r_g κ samples M_g φ + ε * K_err ≤
      ∫ ξ, crammerSingerLoss M_g (e ξ.1) ξ.2 ∂Q_ε := by
    rw [integral_crammerSingerLoss_threeBranchMeasure e samples M_g hw0 hw1 yFlip
      hε_pos.le hε_le1]
    have hterm_ge : ∀ n : Fin N_g,
        (N_g : ℝ)⁻¹ * localRobustLoss e κ M_g (samples n).1 (samples n).2 φ +
          ((w n / N_g) * κ) * φ + (if n = n₀ then r_rem * φ + ε * K_err else 0) ≤
        threeBranchWeights N_g w ε (n, 0) * crammerSingerLoss M_g (e (samples n).1) (samples n).2 +
          threeBranchWeights N_g w ε (n, 1) * crammerSingerLoss M_g (e (samples n).1) (yFlip n) +
          threeBranchWeights N_g w ε (n, 2) * crammerSingerLoss M_g (e zExtra.1) zExtra.2 := by
      intro n
      let L_n := localRobustLoss e κ M_g (samples n).1 (samples n).2 φ
      have hstay_n : (1 - w n) * crammerSingerLoss M_g (e (samples n).1) (samples n).2 =
          (1 - w n) * L_n := by
        by_cases hn_gt : n ∈ I_gt
        · simp [w, hn_gt]
        · rw [hnot_gt_stay n hn_gt]
      have hflip_n : w n * crammerSingerLoss M_g (e (samples n).1) (yFlip n) =
          w n * (L_n + κ * φ) := by
        by_cases hn_gt : n ∈ I_gt
        · rw [(hgt_spec n hn_gt).2]
        · simp [w, hn_gt]
      by_cases hn : n = n₀
      · have hn0 : n = ⟨0, NeZero.pos N_g⟩ := hn
        have hw0_eq : threeBranchWeights N_g w ε (n, 0) = (1 - w n) * (1 - ε) / N_g :=
          threeBranchWeights_apply_zero_eq N_g w ε hn0
        have hw1_eq : threeBranchWeights N_g w ε (n, 1) = w n * (1 - ε) / N_g :=
          threeBranchWeights_apply_one_eq N_g w ε hn0
        have hw2_eq : threeBranchWeights N_g w ε (n, 2) = ε / N_g :=
          threeBranchWeights_apply_two_eq N_g w ε hn0
        rw [hw0_eq, hw1_eq, hw2_eq]
        simp only [hn, ite_true]
        have h12 : (1 - w n) * (1 - ε) / N_g *
            crammerSingerLoss M_g (e (samples n).1) (samples n).2 +
            w n * (1 - ε) / N_g * crammerSingerLoss M_g (e (samples n).1) (yFlip n) =
            ((1 - ε) / N_g) * (L_n + w n * κ * φ) := by
          calc
            (1 - w n) * (1 - ε) / N_g *
                crammerSingerLoss M_g (e (samples n).1) (samples n).2 +
                w n * (1 - ε) / N_g * crammerSingerLoss M_g (e (samples n).1) (yFlip n)
                = ((1 - ε) / N_g) * ((1 - w n) *
                    crammerSingerLoss M_g (e (samples n).1) (samples n).2 +
                    w n * crammerSingerLoss M_g (e (samples n).1) (yFlip n)) := by ring
            _ = ((1 - ε) / N_g) * ((1 - w n) * L_n + w n * (L_n + κ * φ)) := by
                  rw [hstay_n, hflip_n]
            _ = ((1 - ε) / N_g) * (L_n + w n * κ * φ) := by ring
        have h3 : (ε / N_g) * (C_const + t_ε * φ) ≤
            (ε / N_g) * crammerSingerLoss M_g (e zExtra.1) zExtra.2 :=
          mul_le_mul_of_nonneg_left hloss_extra (div_nonneg hε_pos.le hNpos.le)
        have h3_eq : (ε / N_g) * (C_const + t_ε * φ) =
            r_rem * φ + ε * ((C_const + (w n * κ - c₀) * φ) / N_g) := by
          rw [hn]
          dsimp [t_ε]
          have hε_ne : ε ≠ 0 := hε_pos.ne'
          have hN_ne : (N_g : ℝ) ≠ 0 := hNpos.ne'
          field_simp
          ring
        have hK_eq : K_err = (C_const + (w n * κ - c₀) * φ - (L_n + w n * κ * φ)) / N_g := by
          dsimp [K_err, L₀, L_n]
          rw [hn]
        have hcomb : ((1 - ε) / N_g) * (L_n + w n * κ * φ) +
            (r_rem * φ + ε * ((C_const + (w n * κ - c₀) * φ) / N_g)) =
            (N_g : ℝ)⁻¹ * L_n + ((w n / N_g) * κ) * φ + (r_rem * φ + ε * K_err) := by
          rw [hK_eq]
          ring
        dsimp only [L_n] at h12 hcomb
        rw [hn] at h12 h3_eq hcomb
        linarith
      · have hn0 : n ≠ ⟨0, NeZero.pos N_g⟩ := hn
        have hw0_eq : threeBranchWeights N_g w ε (n, 0) = (1 - w n) / N_g :=
          threeBranchWeights_apply_zero_ne N_g w ε hn0
        have hw1_eq : threeBranchWeights N_g w ε (n, 1) = w n / N_g :=
          threeBranchWeights_apply_one_ne N_g w ε hn0
        have hw2_eq : threeBranchWeights N_g w ε (n, 2) = 0 :=
          threeBranchWeights_apply_two_ne N_g w ε hn0
        rw [hw0_eq, hw1_eq, hw2_eq, zero_mul, add_zero]
        simp only [hn, ite_false, add_zero]
        have heq_n : (1 - w n) / N_g *
            crammerSingerLoss M_g (e (samples n).1) (samples n).2 +
            w n / N_g * crammerSingerLoss M_g (e (samples n).1) (yFlip n) =
            (N_g : ℝ)⁻¹ * L_n + ((w n / N_g) * κ) * φ := by
          calc
            (1 - w n) / N_g * crammerSingerLoss M_g (e (samples n).1) (samples n).2 +
                w n / N_g * crammerSingerLoss M_g (e (samples n).1) (yFlip n)
                = ((1 - w n) * crammerSingerLoss M_g (e (samples n).1) (samples n).2 +
                    w n * crammerSingerLoss M_g (e (samples n).1) (yFlip n)) / N_g := by ring
            _ = ((1 - w n) * L_n + w n * (L_n + κ * φ)) / N_g := by
                  rw [hstay_n, hflip_n]
            _ = (N_g : ℝ)⁻¹ * L_n + ((w n / N_g) * κ) * φ := by ring
        exact heq_n.ge
    have hsum_ge := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N_g)))
      fun n _ ↦ hterm_ge n
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum_ge
    have hsum_n : ∑ n : Fin N_g, (N_g : ℝ)⁻¹ *
        localRobustLoss e κ M_g (samples n).1 (samples n).2 φ =
        (N_g : ℝ)⁻¹ * ∑ n : Fin N_g,
          localRobustLoss e κ M_g (samples n).1 (samples n).2 φ :=
      (Finset.mul_sum Finset.univ _ _).symm
    have hsum_w2 : ∑ n : Fin N_g, (w n / N_g) * κ * φ =
        (∑ n : Fin N_g, (w n / N_g) * κ) * φ :=
      (Finset.sum_mul Finset.univ _ _).symm
    rw [hsum_n, hsum_w2] at hsum_ge
    have hdual_eq : droDualObj e r_g κ samples M_g φ + ε * K_err =
        (N_g : ℝ)⁻¹ * ∑ n : Fin N_g,
          localRobustLoss e κ M_g (samples n).1 (samples n).2 φ +
        (∑ n : Fin N_g, (w n / N_g) * κ) * φ + (r_rem * φ + ε * K_err) := by
      rw [droDualObj_def, hsum_ind]
      ring
    simp only [Finset.sum_add_distrib]
    linarith
  have hle_sup : droDualObj e r_g κ samples M_g φ + ε * K_err ≤ sSup primalSet :=
    hint_Qε.trans (le_csSup hprimal_bdd ⟨Q_ε, hQε_mem, rfl⟩)
  have herr_lt : -(ε * K_err) ≤ η := by
    have h1 : -(ε * K_err) ≤ |ε * K_err| := neg_le_abs _
    have h2 : |ε * K_err| = ε * |K_err| := by rw [abs_mul, abs_of_pos hε_pos]
    have h3 : ε * |K_err| ≤ (η / (|K_err| + 1)) * |K_err| :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg K_err)
    have h4 : (η / (|K_err| + 1)) * |K_err| ≤ η := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg K_err]
    linarith
  linarith

/-- **Exact Wasserstein DRO strong duality** for the multiclass Crammer–Singer loss under the
separable feature–label transportation metric: for all `K ≥ 1`, `N_g ≥ 1`, any finite-dimensional
normed space `E` identified via `e : E ≃ₗ[ℝ] (Fin P → ℝ)`, `0 ≤ r_g`, `0 < κ`, and `M_g`,
`sSup_{Q ∈ A_{r_g, 1, d}} ∫ ℓ_CS(M_g; e ξ.1, ξ.2) dQ` equals
`inf_{λ ≥ φ(M_g)} { λ r_g + (1/N_g) ∑_n L_n(M_g, λ) }`. -/
theorem sSup_crammerSingerLoss_wassersteinAmbiguitySet_eq_inf {K P N_g : ℕ}
    [NeZero K] [NeZero N_g] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    {r_g κ : ℝ} (hr : 0 ≤ r_g) (hκ : 0 < κ)
    {samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)}
    (hy : ∀ n : Fin N_g, (samples n).2 ∈ oneHotLabelSet K)
    (M_g : Matrix (Fin K) (Fin P) ℝ) :
    sSup ((fun Q ↦ ∫ ξ, crammerSingerLoss M_g (e ξ.1) ξ.2 ∂Q) ''
        wassersteinAmbiguitySet r_g κ (uniformProbMeasure samples)) =
      sInf ((fun lam : ℝ ↦ lam * r_g +
        (N_g : ℝ)⁻¹ * ∑ n : Fin N_g,
          localRobustLoss e κ M_g (samples n).1 (samples n).2 lam) ''
        {lam : ℝ | dualNormPenalty e M_g ≤ lam}) := by
  classical
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  let P₀ := uniformProbMeasure samples
  let primalSet := (fun Q ↦ ∫ ξ, crammerSingerLoss M_g (e ξ.1) ξ.2 ∂Q) ''
    wassersteinAmbiguitySet r_g κ P₀
  let dualObj := droDualObj e r_g κ samples M_g
  obtain ⟨lam_star, hlam_ge, hleast⟩ :=
    exists_dualMin_wassersteinDRO e hr hκ hy M_g
  have hP0_mem : P₀ ∈ wassersteinAmbiguitySet r_g κ P₀ :=
    uniformProbMeasure_mem_wassersteinAmbiguitySet hr hκ.le hy
  have hprimal_ne : primalSet.Nonempty := ⟨_, P₀, hP0_mem, rfl⟩
  have hprimal_bdd : BddAbove primalSet := by
    refine ⟨dualObj (dualNormPenalty e M_g), ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    exact integral_crammerSingerLoss_le_dualObj e hr hκ M_g hQ le_rfl
  have hle_dual : sSup primalSet ≤ dualObj lam_star := by
    refine csSup_le hprimal_ne ?_
    rintro _ ⟨Q, hQ, rfl⟩
    exact integral_crammerSingerLoss_le_dualObj e hr hκ M_g hQ hlam_ge
  have hge_dual : dualObj lam_star ≤ sSup primalSet := by
    have hNpos : (0 : ℝ) < N_g := Nat.cast_pos.mpr (NeZero.pos N_g)
    let yFlip : Fin N_g → EuclideanSpace ℝ (Fin K) := fun n ↦
      if h : (flipIndexSet (samples n).2).Nonempty then
        oneHotLabel (optimalFlipIdx e M_g (samples n).1 h)
      else
        (samples n).2
    have hyFlip : ∀ n : Fin N_g, yFlip n ∈ oneHotLabelSet K := fun n ↦ by
      dsimp [yFlip]
      split_ifs
      · exact oneHotLabel_mem_oneHotLabelSet _
      · exact hy n
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · have hstay0 : ∀ n : Fin N_g, (0 : ℝ) ≠ 1 →
          crammerSingerLoss M_g (e (samples n).1) (samples n).2 =
            localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star := fun n _ ↦ by
        refine le_antisymm
          (crammerSingerLoss_le_localRobustLoss e κ M_g (samples n).1 (hy n) lam_star) ?_
        by_contra hlt
        push Not at hlt
        let lam' := lam_star + (localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star -
          crammerSingerLoss M_g (e (samples n).1) (samples n).2) / κ + 1
        have hpos_step : 0 < (localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star -
            crammerSingerLoss M_g (e (samples n).1) (samples n).2) / κ + 1 :=
          add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.mpr hlt.le) hκ.le) zero_lt_one
        have hlam'_ge : dualNormPenalty e M_g ≤ lam' := by linarith
        have hmin' := hleast.2 ⟨lam', hlam'_ge, rfl⟩
        have hLn_lt : localRobustLoss e κ M_g (samples n).1 (samples n).2 lam' <
            localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star := by
          by_cases hne : (flipIndexSet (samples n).2).Nonempty
          · rw [localRobustLoss_eq_max_of_nonempty e κ M_g (samples n).1 (hy n) hne lam',
              localRobustLoss_eq_max_of_nonempty e κ M_g (samples n).1 (hy n) hne lam_star]
            rw [localRobustLoss_eq_max_of_nonempty e κ M_g (samples n).1 (hy n) hne lam_star] at hlt
            have hlt_max : crammerSingerLoss M_g (e (samples n).1) (samples n).2 <
                crammerSingerLoss M_g (e (samples n).1)
                  (oneHotLabel (optimalFlipIdx e M_g (samples n).1 hne)) - κ * lam_star :=
              (lt_max_iff.mp hlt).resolve_left (lt_irrefl _)
            have hle_other : crammerSingerLoss M_g (e (samples n).1)
                (oneHotLabel (optimalFlipIdx e M_g (samples n).1 hne)) - κ * lam' <
                crammerSingerLoss M_g (e (samples n).1)
                  (oneHotLabel (optimalFlipIdx e M_g (samples n).1 hne)) - κ * lam_star := by
              have hlam_lt : lam_star < lam' := by linarith
              linarith [mul_lt_mul_of_pos_left hlam_lt hκ]
            exact max_lt (lt_max_of_lt_right hlt_max) (lt_max_of_lt_right hle_other)
          · rw [localRobustLoss_eq_self_of_empty e κ M_g (samples n).1 (hy n) hne lam_star] at hlt
            exact absurd rfl hlt.ne
        have hsum_lt : ∑ m : Fin N_g, localRobustLoss e κ M_g (samples m).1 (samples m).2 lam' <
            ∑ m : Fin N_g, localRobustLoss e κ M_g (samples m).1 (samples m).2 lam_star :=
          Finset.sum_lt_sum (fun m _ ↦
            localRobustLoss_antitone e hκ M_g (samples m).1 (samples m).2 (by linarith))
            ⟨n, Finset.mem_univ n, hLn_lt⟩
        simp only [mul_zero, zero_add] at hmin'
        linarith [mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hNpos)]
      obtain ⟨Q, hQ_mem, hQ_int⟩ := twoBranch_attains_dualObj (r_g := 0) e hκ hy M_g lam_star
        (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one) hyFlip
        (fun _ h0 ↦ absurd rfl h0) hstay0 (by simp) (by simp)
      dsimp only [dualObj]
      rw [droDualObj_def, ← hQ_int]
      exact le_csSup hprimal_bdd ⟨Q, hQ_mem, rfl⟩
    · let isStrict : Fin N_g → Prop := fun n ↦
        ∃ h : (flipIndexSet (samples n).2).Nonempty,
          crammerSingerLoss M_g (e (samples n).1) (samples n).2 <
            crammerSingerLoss M_g (e (samples n).1)
              (oneHotLabel (optimalFlipIdx e M_g (samples n).1 h)) - κ * lam_star
      let isTie : Fin N_g → Prop := fun n ↦
        ∃ h : (flipIndexSet (samples n).2).Nonempty,
          crammerSingerLoss M_g (e (samples n).1) (samples n).2 =
            crammerSingerLoss M_g (e (samples n).1)
              (oneHotLabel (optimalFlipIdx e M_g (samples n).1 h)) - κ * lam_star
      let I_gt : Finset (Fin N_g) := Finset.univ.filter isStrict
      let I_eq : Finset (Fin N_g) := Finset.univ.filter isTie
      have hgt_spec : ∀ n ∈ I_gt,
          yFlip n ≠ (samples n).2 ∧
          crammerSingerLoss M_g (e (samples n).1) (yFlip n) =
            localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star + κ * lam_star := by
        intro n hn
        obtain ⟨h, hlt⟩ := (Finset.mem_filter.mp hn).2
        have hyF : yFlip n = oneHotLabel (optimalFlipIdx e M_g (samples n).1 h) := by
          dsimp [yFlip]; simp only [h, ↓reduceDIte]
        rw [hyF, localRobustLoss_eq_max_of_nonempty e κ M_g (samples n).1 (hy n) h lam_star,
          max_eq_right hlt.le]
        exact ⟨optimalFlipIdx_ne e M_g (samples n).1 h, by ring⟩
      have heq_spec : ∀ n ∈ I_eq,
          yFlip n ≠ (samples n).2 ∧
          crammerSingerLoss M_g (e (samples n).1) (yFlip n) =
            localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star + κ * lam_star ∧
          crammerSingerLoss M_g (e (samples n).1) (samples n).2 =
            localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star := by
        intro n hn
        obtain ⟨h, heq⟩ := (Finset.mem_filter.mp hn).2
        have hyF : yFlip n = oneHotLabel (optimalFlipIdx e M_g (samples n).1 h) := by
          dsimp [yFlip]; simp only [h, ↓reduceDIte]
        rw [hyF, localRobustLoss_eq_max_of_nonempty e κ M_g (samples n).1 (hy n) h lam_star,
          max_eq_left heq.ge]
        exact ⟨optimalFlipIdx_ne e M_g (samples n).1 h, by linarith, rfl⟩
      have hnot_gt_stay : ∀ n ∉ I_gt,
          crammerSingerLoss M_g (e (samples n).1) (samples n).2 =
            localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star := by
        intro n hn
        have hnot : ¬ isStrict n := fun h ↦ hn (Finset.mem_filter.mpr ⟨Finset.mem_univ n, h⟩)
        by_cases hne : (flipIndexSet (samples n).2).Nonempty
        · have hle : crammerSingerLoss M_g (e (samples n).1)
              (oneHotLabel (optimalFlipIdx e M_g (samples n).1 hne)) - κ * lam_star ≤
              crammerSingerLoss M_g (e (samples n).1) (samples n).2 :=
            le_of_not_gt fun hlt ↦ hnot ⟨hne, hlt⟩
          rw [localRobustLoss_eq_max_of_nonempty e κ M_g (samples n).1 (hy n) hne lam_star,
            max_eq_left hle]
        · rw [localRobustLoss_eq_self_of_empty e κ M_g (samples n).1 (hy n) hne lam_star]
      have hright_opt : (κ / N_g) * (I_gt.card : ℝ) ≤ r_g :=
        droDualMin_right_slope_le e hr_pos.le hκ hy M_g hlam_ge
          (fun lam hlam ↦ hleast.2 ⟨lam, hlam, rfl⟩)
      have hsum_ind : ∀ (w : Fin N_g → ℝ), (∀ n, w n = if n ∈ I_gt then 1 else 0) →
          ∑ n : Fin N_g, (w n / N_g) * κ = (κ / N_g) * (I_gt.card : ℝ) := fun w hw ↦ by
        have hterm : ∀ n : Fin N_g, (w n / N_g) * κ =
            if n ∈ I_gt then κ / N_g else 0 := fun n ↦ by
          rw [hw n]
          split_ifs <;> ring
        simp_rw [hterm, sum_ite_mem_const, mul_comm]
      rcases eq_or_lt_of_le hlam_ge with hlam_eq | hlam_gt
      · let r_rem : ℝ := r_g - (κ / N_g) * (I_gt.card : ℝ)
        have hr_rem0 : 0 ≤ r_rem := sub_nonneg.mpr hright_opt
        rcases eq_or_lt_of_le hr_rem0 with hr_rem_eq | hr_rem_pos
        · let w : Fin N_g → ℝ := fun n ↦ if n ∈ I_gt then 1 else 0
          have hw0 : ∀ n, 0 ≤ w n := fun n ↦ by dsimp [w]; split_ifs <;> norm_num
          have hw1 : ∀ n, w n ≤ 1 := fun n ↦ by dsimp [w]; split_ifs <;> norm_num
          have hsum_w : ∑ n : Fin N_g, (w n / N_g) * κ = r_g := by
            rw [hsum_ind w (fun _ ↦ rfl)]
            linarith
          obtain ⟨Q, hQ_mem, hQ_int⟩ := twoBranch_attains_dualObj (r_g := r_g) e hκ hy M_g lam_star
            hw0 hw1 hyFlip
            (fun n hwn ↦ hgt_spec n (by by_contra hn; simp [w, hn] at hwn))
            (fun n hwn ↦ hnot_gt_stay n (fun hn ↦ hwn (by simp [w, hn])))
            hsum_w.le (by rw [hsum_w, sub_self, zero_mul])
          dsimp only [dualObj]
          rw [droDualObj_def, ← hQ_int]
          exact le_csSup hprimal_bdd ⟨Q, hQ_mem, rfl⟩
        · rcases eq_or_lt_of_le (dualNormPenalty_nonneg e M_g) with hφ0 | hφ_pos
          · let w : Fin N_g → ℝ := fun n ↦ if n ∈ I_gt then 1 else 0
            have hw0 : ∀ n, 0 ≤ w n := fun n ↦ by dsimp [w]; split_ifs <;> norm_num
            have hw1 : ∀ n, w n ≤ 1 := fun n ↦ by dsimp [w]; split_ifs <;> norm_num
            have hsum_w : ∑ n : Fin N_g, (w n / N_g) * κ ≤ r_g := by
              rw [hsum_ind w (fun _ ↦ rfl)]
              linarith
            obtain ⟨Q, hQ_mem, hQ_int⟩ :=
              twoBranch_attains_dualObj (r_g := r_g) e hκ hy M_g lam_star
              hw0 hw1 hyFlip
              (fun n hwn ↦ hgt_spec n (by by_contra hn; simp [w, hn] at hwn))
              (fun n hwn ↦ hnot_gt_stay n (fun hn ↦ hwn (by simp [w, hn])))
              hsum_w (by rw [← hlam_eq, ← hφ0, mul_zero])
            dsimp only [dualObj]
            rw [droDualObj_def, ← hQ_int]
            exact le_csSup hprimal_bdd ⟨Q, hQ_mem, rfl⟩
          · subst hlam_eq
            exact continuousPerturbation_attains_sup e hκ hy M_g hyFlip
              hgt_spec hnot_gt_stay hr_rem_pos hφ_pos
      · have hleft_opt : r_g ≤ (κ / N_g) * ((I_gt.card : ℝ) + (I_eq.card : ℝ)) :=
          droDualMin_left_slope_ge e hκ hy M_g hlam_gt
            (fun lam hlam ↦ hleast.2 ⟨lam, hlam, rfl⟩)
        have hdisj : Disjoint I_gt I_eq := by
          rw [Finset.disjoint_left]
          intro n hn1 hn2
          obtain ⟨h1, hlt⟩ := (Finset.mem_filter.mp hn1).2
          obtain ⟨h2, heq⟩ := (Finset.mem_filter.mp hn2).2
          have hsub : optimalFlipIdx e M_g (samples n).1 h1 =
              optimalFlipIdx e M_g (samples n).1 h2 := rfl
          rw [hsub] at hlt
          linarith
        let r_rem : ℝ := r_g - (κ / N_g) * (I_gt.card : ℝ)
        have hr_rem0 : 0 ≤ r_rem := sub_nonneg.mpr hright_opt
        have hr_rem_le : r_rem ≤ (κ / N_g) * (I_eq.card : ℝ) := by linarith
        let θ : ℝ := if I_eq.card = 0 then 0 else r_rem / ((κ / N_g) * (I_eq.card : ℝ))
        have hθ0 : 0 ≤ θ := by
          dsimp [θ]
          split_ifs
          · exact le_rfl
          · exact div_nonneg hr_rem0 (mul_nonneg (div_nonneg hκ.le hNpos.le) (Nat.cast_nonneg _))
        have hθ1 : θ ≤ 1 := by
          dsimp [θ]
          split_ifs with hcard
          · exact zero_le_one
          · have hpos : 0 < (κ / N_g) * (I_eq.card : ℝ) :=
              mul_pos (div_pos hκ hNpos) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard))
            exact (div_le_one hpos).mpr hr_rem_le
        let w : Fin N_g → ℝ := fun n ↦ if n ∈ I_gt then 1 else if n ∈ I_eq then θ else 0
        have hw0 : ∀ n, 0 ≤ w n := fun n ↦ by
          dsimp [w]
          split_ifs <;> [exact zero_le_one; exact hθ0; exact le_rfl]
        have hw1 : ∀ n, w n ≤ 1 := fun n ↦ by
          dsimp [w]
          split_ifs <;> [exact le_rfl; exact hθ1; exact zero_le_one]
        have hsum_w : ∑ n : Fin N_g, (w n / N_g) * κ = r_g := by
          have hterm : ∀ n : Fin N_g, (w n / N_g) * κ =
              (if n ∈ I_gt then κ / N_g else 0) + (if n ∈ I_eq then θ * (κ / N_g) else 0) := by
            intro n
            have hnot_both : ¬ (n ∈ I_gt ∧ n ∈ I_eq) :=
              fun ⟨h1, h2⟩ ↦ Finset.disjoint_left.mp hdisj h1 h2
            dsimp [w]
            by_cases h1 : n ∈ I_gt
            · have h2 : n ∉ I_eq := fun h2 ↦ hnot_both ⟨h1, h2⟩
              simp [h1, h2]
              ring
            · by_cases h2 : n ∈ I_eq
              · simp [h1, h2]
                ring
              · simp [h1, h2]
          simp_rw [hterm, Finset.sum_add_distrib, sum_ite_mem_const]
          by_cases hcard : I_eq.card = 0
          · have hr0 : r_rem = 0 := le_antisymm (by simpa [hcard] using hr_rem_le) hr_rem0
            simp only [hcard, CharP.cast_eq_zero, zero_mul, add_zero]
            linarith
          · have hpos : (κ / N_g) * (I_eq.card : ℝ) ≠ 0 :=
              (mul_pos (div_pos hκ hNpos) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard))).ne'
            have hθ_eq : (I_eq.card : ℝ) * (θ * (κ / N_g)) = r_rem := by
              dsimp [θ]
              simp only [hcard, ite_false]
              calc
                (I_eq.card : ℝ) * (r_rem / ((κ / N_g) * (I_eq.card : ℝ)) * (κ / N_g))
                    = r_rem * (((κ / N_g) * (I_eq.card : ℝ)) /
                        ((κ / N_g) * (I_eq.card : ℝ))) := by ring
                _ = r_rem * 1 := by rw [div_self hpos]
                _ = r_rem := mul_one r_rem
            rw [hθ_eq]
            linarith
        obtain ⟨Q, hQ_mem, hQ_int⟩ := twoBranch_attains_dualObj (r_g := r_g) e hκ hy M_g lam_star
          hw0 hw1 hyFlip
          (fun n hwn ↦ by
            by_cases hn_gt : n ∈ I_gt
            · exact hgt_spec n hn_gt
            · by_cases hn_eq : n ∈ I_eq
              · exact ⟨(heq_spec n hn_eq).1, (heq_spec n hn_eq).2.1⟩
              · exact absurd (by simp [w, hn_gt, hn_eq]) hwn)
          (fun n hwn ↦ by
            by_cases hn_gt : n ∈ I_gt
            · exact absurd (by simp [w, hn_gt]) hwn
            · exact hnot_gt_stay n hn_gt)
          hsum_w.le (by rw [hsum_w, sub_self, zero_mul])
        dsimp only [dualObj]
        rw [droDualObj_def, ← hQ_int]
        exact le_csSup hprimal_bdd ⟨Q, hQ_mem, rfl⟩
  exact (le_antisymm hle_dual hge_dual).trans hleast.csInf_eq.symm

end WassersteinDROStrongDuality

end Papers.arxiv_2610_13631
