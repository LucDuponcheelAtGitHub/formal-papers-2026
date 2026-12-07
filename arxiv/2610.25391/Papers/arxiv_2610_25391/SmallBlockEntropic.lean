module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25391.BufferedPercolation
public import Papers.arxiv_2610_25391.BlockEntropic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.Perm.Basic

/-!
# Small-Block Component Tail Bound (`lem:small-block`)

Defines the uniform `r`-subset failure probability `smallBlockFailProb` on `bufU G D` with
`r = ⌊ζ |bufU G D|⌋`, proves the permutation–binomial coupling and Chernoff conditional tail bound
`small_block_cond_tail_bound`, and deduces the high-probability `G(n, d/n)` bound
`small_block_size_bound` (`lem:small-block`, `arXiv:2610.25391v2`, `section/rapid-mixing.tex`,
lines 495--546).

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

- `Papers.arxiv_2610_25391.smallBlockFailProb`
- `Papers.arxiv_2610_25391.small_block_cond_tail_bound`
- `Papers.arxiv_2610_25391.small_block_size_bound`

## Source correspondence

`section/rapid-mixing.tex`, lines 495--546 (`arXiv:2610.25391v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25391

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Uniform `r`-Subset Failure Probability and Conditional Tail Bound -/

section SmallBlockCoupling

/-- Fraction of `r`-subsets `T ⊆ bufU G D` (with `r = ⌊ζ * |bufU G D|⌋`) for which
`G[bufS G D ∪ T]` contains an induced connected component of size strictly greater than
`K * Real.log n`. -/
noncomputable def smallBlockFailProb {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : ℕ) (ζ K : ℝ) : ℝ :=
  let r := Nat.floor (ζ * ((bufU G D).card : ℝ))
  (((@Finset.filter (Finset (Fin n))
      (fun T ↦ ∃ R : Finset (Fin n), IsInducedComponent G (bufS G D ∪ T) R ∧
        K * Real.log n < (R.card : ℝ))
      (Classical.decPred _) ((bufU G D).powersetCard r)).card : ℝ) /
    (((bufU G D).card.choose r : ℕ) : ℝ))

lemma smallBlockFailProb_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : ℕ) (ζ K : ℝ) :
    smallBlockFailProb G D ζ K =
      let r := Nat.floor (ζ * ((bufU G D).card : ℝ))
      (((@Finset.filter (Finset (Fin n))
          (fun T ↦ ∃ R : Finset (Fin n), IsInducedComponent G (bufS G D ∪ T) R ∧
            K * Real.log n < (R.card : ℝ))
          (Classical.decPred _) ((bufU G D).powersetCard r)).card : ℝ) /
        (((bufU G D).card.choose r : ℕ) : ℝ)) := by rfl

lemma smallBlockFailProb_congr_decidable {n : ℕ} (G : SimpleGraph (Fin n))
    (d₁ d₂ : DecidableRel G.Adj) (D : ℕ) (ζ K : ℝ) :
    @smallBlockFailProb n G d₁ D ζ K = @smallBlockFailProb n G d₂ D ζ K := by
  have hd : d₁ = d₂ := funext fun a ↦ funext fun b ↦ Subsingleton.elim (d₁ a b) (d₂ a b)
  subst hd; rfl

private lemma smallBlockFailProb_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : ℕ) (ζ K : ℝ) : 0 ≤ smallBlockFailProb G D ζ K := by
  rw [smallBlockFailProb_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma smallBlockFailProb_le_one {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : ℕ) {ζ : ℝ} (hζ1 : ζ ≤ 1) (K : ℝ) :
    smallBlockFailProb G D ζ K ≤ 1 := by
  rw [smallBlockFailProb_def]
  dsimp only
  set r := Nat.floor (ζ * ((bufU G D).card : ℝ))
  have hrm : r ≤ (bufU G D).card := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _)
    hζ1)
  have hpos : (0 : ℝ) < ((bufU G D).card.choose r : ℕ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hrm)
  rw [div_le_one hpos]
  exact_mod_cast (@Finset.card_filter_le (Finset (Fin n)) ((bufU G D).powersetCard r)
    (fun T ↦ ∃ R : Finset (Fin n), IsInducedComponent G (bufS G D ∪ T) R ∧
      K * Real.log n < (R.card : ℝ)) (Classical.decPred _)).trans_eq
    (Finset.card_powersetCard r (bufU G D))

private lemma binom_sum_eq_one (m : ℕ) (p : unitInterval) :
    ∑ k : Fin (m + 1), (m.choose k.1 : ℝ) * (p : ℝ) ^ k.1 * (1 - (p : ℝ)) ^ (m - k.1) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k))]
  have h := (add_pow (p : ℝ) (1 - (p : ℝ)) m).symm
  rw [add_sub_cancel, one_pow] at h
  refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) h
  ring

private lemma binom_tail_chernoff_le (m : ℕ) (p : unitInterval) :
    let r := Nat.floor (((p : ℝ) / 4) * (m : ℝ))
    ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ k.1 < r),
        (m.choose k.1 : ℝ) * (p : ℝ) ^ k.1 * (1 - (p : ℝ)) ^ (m - k.1) ≤
      Real.exp (-9 * (p : ℝ) * (m : ℝ) / 32) := by
  intro r
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · simp only [hr0, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty]
    exact (Real.exp_pos _).le
  · have hhalf_r_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ r := by positivity
    have hmarkov :
        (∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ k.1 < r),
          (m.choose k.1 : ℝ) * (p : ℝ) ^ k.1 * (1 - (p : ℝ)) ^ (m - k.1)) * (1 / 2 : ℝ) ^ r ≤
          ∑ k : Fin (m + 1), (m.choose k.1 : ℝ) * ((p : ℝ) / 2) ^ k.1 *
            (1 - (p : ℝ)) ^ (m - k.1) := by
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
        (Finset.sum_le_univ_sum_of_nonneg fun k ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) _))
            (pow_nonneg (sub_nonneg.mpr hp1) _))
      have hkr : k.1 ≤ r := (Finset.mem_filter.mp hk).2.le
      have hpow : (1 / 2 : ℝ) ^ r ≤ (1 / 2 : ℝ) ^ k.1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hkr
      have hterm : (m.choose k.1 : ℝ) * (p : ℝ) ^ k.1 * (1 - (p : ℝ)) ^ (m - k.1) *
          (1 / 2 : ℝ) ^ k.1 =
          (m.choose k.1 : ℝ) * ((p : ℝ) / 2) ^ k.1 * (1 - (p : ℝ)) ^ (m - k.1) := by
        rw [div_pow, div_pow, one_pow]; ring
      rw [← hterm]
      exact mul_le_mul_of_nonneg_left hpow
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
          (pow_nonneg (sub_nonneg.mpr hp1) _))
    have hmgf :
        ∑ k : Fin (m + 1), (m.choose k.1 : ℝ) * ((p : ℝ) / 2) ^ k.1 *
            (1 - (p : ℝ)) ^ (m - k.1) =
          (1 - (p : ℝ) / 2) ^ m := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
        (m.choose k : ℝ) * ((p : ℝ) / 2) ^ k * (1 - (p : ℝ)) ^ (m - k))]
      have h := (add_pow ((p : ℝ) / 2) (1 - (p : ℝ)) m).symm
      have hsub : (p : ℝ) / 2 + (1 - (p : ℝ)) = 1 - (p : ℝ) / 2 := by ring
      rw [hsub] at h
      refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) h
      ring
    have hmgf_le : (1 - (p : ℝ) / 2) ^ m ≤ Real.exp (-(p : ℝ) * (m : ℝ) / 2) := by
      have h1 : 1 - (p : ℝ) / 2 ≤ Real.exp (-((p : ℝ) / 2)) := by
        linarith [Real.add_one_le_exp (-((p : ℝ) / 2))]
      have h2 := pow_le_pow_left₀ (by linarith) h1 m
      refine h2.trans_eq ?_
      rw [← Real.exp_nat_mul]
      congr 1; ring
    have hdiv :
        ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ k.1 < r),
            (m.choose k.1 : ℝ) * (p : ℝ) ^ k.1 * (1 - (p : ℝ)) ^ (m - k.1) ≤
          Real.exp (-(p : ℝ) * (m : ℝ) / 2) / (1 / 2 : ℝ) ^ r :=
      (le_div_iff₀ hhalf_r_pos).mpr (hmarkov.trans (hmgf ▸ hmgf_le))
    refine hdiv.trans ?_
    have hpow_exp : (1 / 2 : ℝ) ^ r = Real.exp (-(r : ℝ) * Real.log 2) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num),
        ← Real.exp_neg]
      congr 1; ring
    rw [hpow_exp, ← Real.exp_sub]
    refine Real.exp_le_exp.mpr ?_
    have hr_le : (r : ℝ) ≤ ((p : ℝ) / 4) * (m : ℝ) := Nat.floor_le (by positivity)
    have hlog2 : Real.log 2 ≤ 7 / 8 := (Real.log_two_lt_d9.le).trans (by norm_num)
    have hmul : (r : ℝ) * Real.log 2 ≤ ((p : ℝ) / 4 * (m : ℝ)) * (7 / 8) :=
      mul_le_mul hr_le hlog2 (Real.log_nonneg (by norm_num)) (by positivity)
    linarith

private lemma vertexMarkMeasure_filter_eq {n : ℕ} (p : unitInterval) (U A : Finset (Fin n))
    (hAU : A ⊆ U) :
    (vertexMarkMeasure n p).real {Z : Fin n → Bool | U.filter (fun u ↦ Z u = true) = A} =
      (p : ℝ) ^ A.card * (1 - (p : ℝ)) ^ (U.card - A.card) := by
  let s : Fin n → Set Bool := fun v ↦
    if v ∈ U then (if v ∈ A then {true} else {false}) else Set.univ
  have heq : {Z : Fin n → Bool | U.filter (fun u ↦ Z u = true) = A} =
      (Set.univ : Set (Fin n)).pi s := by
    ext Z
    simp only [Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter, Set.mem_pi, Set.mem_univ,
      true_implies, s]
    constructor
    · intro h v
      split_ifs with hvU hvA
      · exact Set.mem_singleton_iff.mpr ((h v).mpr hvA).2
      · rw [Set.mem_singleton_iff, Bool.eq_false_iff]
        intro htrue
        exact hvA ((h v).mp ⟨hvU, htrue⟩)
      · exact Set.mem_univ _
    · intro h v
      refine ⟨fun ⟨hvU, htrue⟩ ↦ ?_, fun hvA ↦ ⟨hAU hvA, ?_⟩⟩
      · have hv := h v
        simp only [hvU, ↓reduceIte] at hv
        by_contra hvA
        simp only [hvA, ↓reduceIte, Set.mem_singleton_iff] at hv
        simp [htrue] at hv
      · have hv := h v
        simp only [hAU hvA, ↓reduceIte, hvA, Set.mem_singleton_iff] at hv
        exact hv
  rw [vertexMarkMeasure_def, measureReal_def, heq, Measure.pi_pi]
  rw [ENNReal.toReal_prod]
  have hprod : ∀ v : Fin n,
      (bernoulliMeasure true false p (s v)).toReal =
        if v ∈ U then (if v ∈ A then (p : ℝ) else 1 - (p : ℝ)) else 1 := fun v ↦ by
    by_cases hvU : v ∈ U
    · by_cases hvA : v ∈ A
      · simp only [s, hvU, hvA, ↓reduceIte, ← measureReal_def]
        exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl
          (by simp)
      · simp only [s, hvU, hvA, ↓reduceIte, ← measureReal_def]
        exact bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false)
          (by simp) rfl
    · simp only [s, hvU, ↓reduceIte, measure_univ, ENNReal.toReal_one]
  simp_rw [hprod]
  have hU_split :
      (∏ v : Fin n, if v ∈ U then (if v ∈ A then (p : ℝ) else 1 - (p : ℝ)) else 1) =
        ∏ v ∈ U, if v ∈ A then (p : ℝ) else 1 - (p : ℝ) := by
    rw [← Finset.prod_filter (p := (· ∈ U))]
    simp
  rw [hU_split, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : U.filter (· ∈ A) = A := by
    ext v; simp only [Finset.mem_filter]; exact ⟨(·.2), fun h ↦ ⟨hAU h, h⟩⟩
  have h2 : U.filter (· ∉ A) = U \ A := by
    ext v; simp only [Finset.mem_filter, Finset.mem_sdiff]
  rw [h1, h2, Finset.card_sdiff_of_subset hAU]

private noncomputable def prefixSubset {n : ℕ} (U : Finset (Fin n)) (e₀ : Fin U.card ≃ U)
    (ρ : Equiv.Perm U) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin U.card ↦ i.1 < k).image fun i ↦ (ρ (e₀ i)).1

private lemma prefixSubset_mem_powersetCard {n : ℕ} (U : Finset (Fin n)) (e₀ : Fin U.card ≃ U)
    (ρ : Equiv.Perm U) {k : ℕ} (hk : k ≤ U.card) :
    prefixSubset U e₀ ρ k ∈ U.powersetCard k := by
  refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (ρ (e₀ i)).2
  · rw [prefixSubset, Finset.card_image_of_injective _
      (fun a b h ↦ e₀.injective (ρ.injective (Subtype.ext h)))]
    have hbij :
        (Finset.univ.filter fun i : Fin U.card ↦ i.1 < k).card =
          (Finset.univ : Finset (Fin k)).card :=
      Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := k)) h))
        (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
    rwa [Finset.card_univ, Fintype.card_fin] at hbij

private lemma prefixSubset_mono {n : ℕ} (U : Finset (Fin n)) (e₀ : Fin U.card ≃ U)
    (ρ : Equiv.Perm U) {r k : ℕ} (hrk : r ≤ k) :
    prefixSubset U e₀ ρ r ⊆ prefixSubset U e₀ ρ k := fun x hx ↦ by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans_le hrk⟩, rfl⟩

private lemma exists_perm_map_powersetCard {n : ℕ} (U : Finset (Fin n)) {k : ℕ}
    {A B : Finset (Fin n)} (hA : A ∈ U.powersetCard k) (hB : B ∈ U.powersetCard k) :
    ∃ σ : Equiv.Perm U, ∀ u : U, (σ u).1 ∈ B ↔ u.1 ∈ A := by
  classical
  obtain ⟨hAU, hAk⟩ := Finset.mem_powersetCard.mp hA
  obtain ⟨hBU, hBk⟩ := Finset.mem_powersetCard.mp hB
  let AU : Finset U := U.attach.filter fun u ↦ u.1 ∈ A
  let BU : Finset U := U.attach.filter fun u ↦ u.1 ∈ B
  have hAU_card : AU.card = k := by
    rw [← hAk]
    refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ⟨⟨x, hAU hx⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx⟩, rfl⟩)
  have hBU_card : BU.card = k := by
    rw [← hBk]
    refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ⟨⟨x, hBU hx⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx⟩, rfl⟩)
  have heq1 : Fintype.card AU = Fintype.card BU := by
    rw [Fintype.card_coe, Fintype.card_coe, hAU_card, hBU_card]
  have heq2 : Fintype.card (AUᶜ : Finset U) = Fintype.card (BUᶜ : Finset U) := by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Finset.card_compl,
      hAU_card, hBU_card]
  let e1 := Fintype.equivOfCardEq heq1
  let e2 := Fintype.equivOfCardEq heq2
  let fwd : U → U := fun u ↦ if hu : u ∈ AU then (e1 ⟨u, hu⟩).1 else
    (e2 ⟨u, Finset.mem_compl.mpr hu⟩).1
  let inv : U → U := fun v ↦ if hv : v ∈ BU then (e1.symm ⟨v, hv⟩).1 else
    (e2.symm ⟨v, Finset.mem_compl.mpr hv⟩).1
  have hfwd_mem : ∀ u : U, fwd u ∈ BU ↔ u ∈ AU := fun u ↦ by
    by_cases hu : u ∈ AU
    · refine ⟨fun _ ↦ hu, fun _ ↦ ?_⟩
      dsimp only [fwd]
      simp only [hu, ↓reduceDIte]
      exact (e1 ⟨u, hu⟩).2
    · refine ⟨fun h ↦ ?_, fun h ↦ absurd h hu⟩
      dsimp only [fwd] at h
      simp only [hu, ↓reduceDIte] at h
      exact absurd h (Finset.mem_compl.mp (e2 ⟨u, Finset.mem_compl.mpr hu⟩).2)
  have hinv_fwd : Function.LeftInverse inv fwd := fun u ↦ by
    by_cases hu : u ∈ AU
    · have hbu : fwd u ∈ BU := (hfwd_mem u).mpr hu
      have hfe : (⟨fwd u, hbu⟩ : BU) = e1 ⟨u, hu⟩ := Subtype.ext (by simp [fwd, hu])
      simp only [inv, hbu, ↓reduceDIte]
      rw [hfe, e1.symm_apply_apply]
    · have hnbu : fwd u ∉ BU := fun h ↦ hu ((hfwd_mem u).mp h)
      have hfe : (⟨fwd u, Finset.mem_compl.mpr hnbu⟩ : (BUᶜ : Finset U)) =
          e2 ⟨u, Finset.mem_compl.mpr hu⟩ := Subtype.ext (by simp [fwd, hu])
      simp only [inv, hnbu, ↓reduceDIte]
      rw [hfe, e2.symm_apply_apply]
  have hfwd_inv : Function.RightInverse inv fwd := fun v ↦ by
    by_cases hv : v ∈ BU
    · have hau : inv v ∈ AU := by
        simp only [inv, hv, ↓reduceDIte]
        exact (e1.symm ⟨v, hv⟩).2
      have hie : (⟨inv v, hau⟩ : AU) = e1.symm ⟨v, hv⟩ := Subtype.ext (by simp [inv, hv])
      simp only [fwd, hau, ↓reduceDIte]
      rw [hie, e1.apply_symm_apply]
    · have hnau : inv v ∉ AU := by
        simp only [inv, hv, ↓reduceDIte]
        exact Finset.mem_compl.mp (e2.symm ⟨v, Finset.mem_compl.mpr hv⟩).2
      have hie : (⟨inv v, Finset.mem_compl.mpr hnau⟩ : (AUᶜ : Finset U)) =
          e2.symm ⟨v, Finset.mem_compl.mpr hv⟩ := Subtype.ext (by simp [inv, hv])
      simp only [fwd, hnau, ↓reduceDIte]
      rw [hie, e2.apply_symm_apply]
  refine ⟨⟨fwd, inv, hinv_fwd, hfwd_inv⟩, fun u ↦ ?_⟩
  have h := hfwd_mem u
  simpa [AU, BU] using h

private lemma sum_perm_prefixSubset {n : ℕ} (U : Finset (Fin n)) (e₀ : Fin U.card ≃ U)
    {k : ℕ} (hk : k ≤ U.card) (g : Finset (Fin n) → ℝ) :
    ∑ ρ : Equiv.Perm U, g (prefixSubset U e₀ ρ k) =
      (((Fintype.card (Equiv.Perm U) : ℕ) : ℝ) / ((U.card.choose k : ℕ) : ℝ)) *
        ∑ A ∈ U.powersetCard k, g A := by
  classical
  let A₀ := prefixSubset U e₀ 1 k
  have hA₀ : A₀ ∈ U.powersetCard k := prefixSubset_mem_powersetCard U e₀ 1 hk
  have hfiber_card : ∀ A ∈ U.powersetCard k,
      (Finset.univ.filter fun ρ : Equiv.Perm U ↦ prefixSubset U e₀ ρ k = A).card =
        (Finset.univ.filter fun ρ : Equiv.Perm U ↦ prefixSubset U e₀ ρ k = A₀).card := by
    intro A hA
    obtain ⟨σ, hσ⟩ := exists_perm_map_powersetCard U hA hA₀
    refine Finset.card_bij (fun ρ _ ↦ σ * ρ) (fun ρ hρ ↦ ?_)
      (fun _ _ _ _ h ↦ mul_left_cancel h) (fun ρ' hρ' ↦ ⟨σ⁻¹ * ρ', ?_, mul_inv_cancel_left σ ρ'⟩)
    · rw [Finset.mem_filter] at hρ ⊢
      refine ⟨Finset.mem_univ _, Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        change (σ (ρ (e₀ i))).1 ∈ A₀
        refine (hσ (ρ (e₀ i))).mpr ?_
        rw [← hρ.2]
        exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
      · have hc1 := (Finset.mem_powersetCard.mp (prefixSubset_mem_powersetCard U e₀ (σ * ρ) hk)).2
        have hc2 := (Finset.mem_powersetCard.mp hA₀).2
        linarith
    · rw [Finset.mem_filter] at hρ' ⊢
      refine ⟨Finset.mem_univ _, Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        change (σ⁻¹ (ρ' (e₀ i))).1 ∈ A
        rw [← hσ (σ⁻¹ (ρ' (e₀ i)))]
        change (σ (σ.symm (ρ' (e₀ i)))).1 ∈ A₀
        rw [σ.apply_symm_apply, ← hρ'.2]
        exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
      · have hc1 :=
          (Finset.mem_powersetCard.mp (prefixSubset_mem_powersetCard U e₀ (σ⁻¹ * ρ') hk)).2
        have hc2 := (Finset.mem_powersetCard.mp hA).2
        linarith
  set c := (Finset.univ.filter fun ρ : Equiv.Perm U ↦ prefixSubset U e₀ ρ k = A₀).card
  have hc_mul : (U.card.choose k : ℝ) * (c : ℝ) = (Fintype.card (Equiv.Perm U) : ℝ) := by
    have hsum : ∑ A ∈ U.powersetCard k,
        (Finset.univ.filter fun ρ : Equiv.Perm U ↦ prefixSubset U e₀ ρ k = A).card =
        Fintype.card (Equiv.Perm U) := by
      have hf := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Equiv.Perm U))) (t := U.powersetCard k)
        (g := fun ρ ↦ prefixSubset U e₀ ρ k)
        (fun ρ _ ↦ prefixSubset_mem_powersetCard U e₀ ρ hk) (fun _ ↦ (1 : ℕ))
      simpa using hf
    have hconst : ∑ A ∈ U.powersetCard k,
        (Finset.univ.filter fun ρ : Equiv.Perm U ↦ prefixSubset U e₀ ρ k = A).card =
        U.card.choose k * c := by
      rw [Finset.sum_congr rfl fun A hA ↦ hfiber_card A hA, Finset.sum_const,
        Finset.card_powersetCard, smul_eq_mul]
    exact_mod_cast hconst.symm.trans hsum
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Equiv.Perm U))) (t := U.powersetCard k)
    (g := fun ρ ↦ prefixSubset U e₀ ρ k)
    (fun ρ _ ↦ prefixSubset_mem_powersetCard U e₀ ρ hk) (fun ρ ↦ g (prefixSubset U e₀ ρ k))
  rw [← hfib]
  have hterm : ∀ A ∈ U.powersetCard k,
      (∑ ρ ∈ Finset.univ.filter (fun ρ : Equiv.Perm U ↦ prefixSubset U e₀ ρ k = A),
        g (prefixSubset U e₀ ρ k)) = (c : ℝ) * g A := fun A hA ↦ by
    rw [Finset.sum_congr rfl fun ρ hρ ↦ by rw [(Finset.mem_filter.mp hρ).2],
      Finset.sum_const, hfiber_card A hA, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  have hch_ne : ((U.card.choose k : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  exact eq_div_of_mul_eq hch_ne (by linarith)

/-- **Conditional tail bound for small-block subsets (`lem:small-block`, coupling step)**: for every
graph `G : SimpleGraph (Fin n)` with `[DecidableRel G.Adj]`, `p : unitInterval` (`0 < p`), `D`, and
`K`, the failure fraction `smallBlockFailProb G D ((p : ℝ) / 4) K` is bounded by the vertex-marking
percolation failure probability under `vertexMarkMeasure n p` plus the binomial Chernoff error
`Real.exp (-9 * (p : ℝ) * (bufU G D).card / 32)`. -/
theorem small_block_cond_tail_bound {n D : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : unitInterval) (hp : 0 < (p : ℝ)) (K : ℝ) :
    smallBlockFailProb G D ((p : ℝ) / 4) K ≤
      (vertexMarkMeasure n p).real
        {Z : Fin n → Bool | ∃ R : Finset (Fin n),
          IsInducedComponent G (closedNeighborFinset G (bufSeeds G D Z)) R ∧
            K * Real.log n < (R.card : ℝ)} +
      Real.exp (-9 * (p : ℝ) * ((bufU G D).card : ℝ) / 32) := by
  classical
  let S := bufS G D
  let U := bufU G D
  let m := U.card
  let ζ := (p : ℝ) / 4
  let r := Nat.floor (ζ * (m : ℝ))
  have hζ0 : 0 ≤ ζ := div_nonneg p.2.1 (by norm_num)
  have hζ1 : ζ ≤ 1 := by dsimp [ζ]; linarith [p.2.2]
  have hrm : r ≤ m := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hζ1)
  let e₁ : Fin U.card ≃ U :=
    (Fin.castOrderIso (Fintype.card_coe U).symm).toEquiv.trans (Fintype.equivFin U).symm
  let BadT (T : Finset (Fin n)) : Prop :=
    ∃ R : Finset (Fin n), IsInducedComponent G (S ∪ T) R ∧ K * Real.log n < (R.card : ℝ)
  let pbinom (k : ℕ) : ℝ :=
    (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k)
  let w (ρ : Equiv.Perm U) (k : Fin (m + 1)) : ℝ :=
    ((Fintype.card (Equiv.Perm U) : ℕ) : ℝ)⁻¹ * pbinom k.1
  have hpbinom_nn (k : ℕ) : 0 ≤ pbinom k :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p.2.1 _))
      (pow_nonneg (sub_nonneg.mpr p.2.2) _)
  have hw_nn (ρ : Equiv.Perm U) (k : Fin (m + 1)) : 0 ≤ w ρ k :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hpbinom_nn k.1)
  have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm U) : ℕ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hLHS_eq :
      smallBlockFailProb G D ζ K =
        ∑ k : Fin (m + 1), ∑ ρ : Equiv.Perm U,
          if BadT (prefixSubset U e₁ ρ r) then w ρ k else 0 := by
    have hsum_k : (∑ k : Fin (m + 1), pbinom k.1) = 1 := binom_sum_eq_one m p
    have hsum_perm :
        (∑ ρ : Equiv.Perm U, if BadT (prefixSubset U e₁ ρ r) then
            ((Fintype.card (Equiv.Perm U) : ℕ) : ℝ)⁻¹ else 0) =
          smallBlockFailProb G D ζ K := by
      have hg := sum_perm_prefixSubset U e₁ hrm
        (fun T ↦ if BadT T then ((Fintype.card (Equiv.Perm U) : ℕ) : ℝ)⁻¹ else 0)
      have hlhs :
          (∑ ρ : Equiv.Perm U, if BadT (prefixSubset U e₁ ρ r) then
              ((Fintype.card (Equiv.Perm U) : ℕ) : ℝ)⁻¹ else 0) =
            ∑ ρ : Equiv.Perm U, (fun T ↦ if BadT T then
              ((Fintype.card (Equiv.Perm U) : ℕ) : ℝ)⁻¹ else 0) (prefixSubset U e₁ ρ r) := rfl
      rw [hlhs, hg, Finset.mul_sum]
      simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
      rw [Finset.sum_const, nsmul_eq_mul, smallBlockFailProb_def]
      dsimp only [U, S]
      have hfilt_eq :
          ((bufU G D).powersetCard r).filter BadT =
          @Finset.filter (Finset (Fin n))
            (fun T ↦ ∃ R : Finset (Fin n), IsInducedComponent G (bufS G D ∪ T) R ∧
              K * Real.log n < (R.card : ℝ))
            (Classical.decPred _) ((bufU G D).powersetCard r) := by
        ext T; simp [BadT, S]
      rw [hfilt_eq]
      have hne : ((Fintype.card (Equiv.Perm (bufU G D)) : ℕ) : ℝ) ≠ 0 := hperm_pos.ne'
      have hr_eq : r = Nat.floor (ζ * ((bufU G D).card : ℝ)) := rfl
      rw [← hr_eq]
      set cnt : ℝ := ((@Finset.filter (Finset (Fin n))
        (fun T ↦ ∃ R : Finset (Fin n), IsInducedComponent G (bufS G D ∪ T) R ∧
          K * Real.log n < (R.card : ℝ))
        (Classical.decPred _) ((bufU G D).powersetCard r)).card : ℝ)
      have hch_ne : (((bufU G D).card.choose r : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hrm).ne'
      field_simp [hne, hch_ne]
    rw [← hsum_perm]
    have hsplit (k : Fin (m + 1)) :
        (∑ ρ : Equiv.Perm U, if BadT (prefixSubset U e₁ ρ r) then w ρ k else 0) =
          pbinom k.1 * ∑ ρ : Equiv.Perm U,
            if BadT (prefixSubset U e₁ ρ r) then
              ((Fintype.card (Equiv.Perm U) : ℕ) : ℝ)⁻¹ else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      dsimp only [w]
      split_ifs <;> ring
    simp_rw [hsplit, ← Finset.sum_mul, hsum_k, one_mul]
  have hsplit_rk :
      (∑ k : Fin (m + 1), ∑ ρ : Equiv.Perm U,
          if BadT (prefixSubset U e₁ ρ r) then w ρ k else 0) ≤
        (∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ r ≤ k.1), ∑ ρ : Equiv.Perm U,
          if BadT (prefixSubset U e₁ ρ k.1) then w ρ k else 0) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ k.1 < r), ∑ ρ : Equiv.Perm U, w ρ k := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (m + 1) ↦ r ≤ k.1)]
    refine add_le_add (Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun ρ _ ↦ ?_) ?_
    · split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        obtain ⟨R, hR, hRgt⟩ := h1
        have hsub : S ∪ prefixSubset U e₁ ρ r ⊆ S ∪ prefixSubset U e₁ ρ k.1 :=
          Finset.union_subset_union_right (prefixSubset_mono U e₁ ρ (Finset.mem_filter.mp hk).2)
        obtain ⟨R', hR', hRR'⟩ := exists_isInducedComponent_superset_of_connected G
          (S ∪ prefixSubset U e₁ ρ k.1) R (hR.1.trans hsub) hR.2.1 hR.2.2.1
        have hcard : (R.card : ℝ) ≤ (R'.card : ℝ) := by exact_mod_cast Finset.card_le_card hRR'
        exact h2 ⟨R', hR', lt_of_lt_of_le hRgt hcard⟩
      · exact hw_nn ρ k
      · exact le_rfl
    · refine (Finset.sum_congr (by ext k; simp [not_le]) fun _ _ ↦ rfl).le.trans
        (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun ρ _ ↦ ?_)
      split_ifs <;> [exact le_rfl; exact hw_nn ρ k]
  have hpart_ge_r :
      (∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ r ≤ k.1), ∑ ρ : Equiv.Perm U,
          if BadT (prefixSubset U e₁ ρ k.1) then w ρ k else 0) ≤
        (vertexMarkMeasure n p).real
          {Z : Fin n → Bool | ∃ R : Finset (Fin n),
            IsInducedComponent G (closedNeighborFinset G (bufSeeds G D Z)) R ∧
              K * Real.log n < (R.card : ℝ)} := by
    have hinner (k : Fin (m + 1)) :
        (∑ ρ : Equiv.Perm U, if BadT (prefixSubset U e₁ ρ k.1) then w ρ k else 0) =
          ∑ A ∈ (U.powersetCard k.1).filter BadT,
            (p : ℝ) ^ A.card * (1 - (p : ℝ)) ^ (m - A.card) := by
      have hk_le : k.1 ≤ U.card := Nat.lt_succ_iff.mp k.2
      have hg := sum_perm_prefixSubset U e₁ hk_le
        (fun A ↦ if BadT A then w 1 k else 0)
      have heq1 :
          (∑ ρ : Equiv.Perm U, if BadT (prefixSubset U e₁ ρ k.1) then w ρ k else 0) =
            ∑ ρ : Equiv.Perm U,
              (fun A ↦ if BadT A then w 1 k else 0) (prefixSubset U e₁ ρ k.1) := rfl
      rw [heq1, hg, Finset.mul_sum]
      simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hAk : A.card = k.1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
      dsimp only [w, pbinom, m]
      rw [hAk]
      have hch_ne : ((U.card.choose k.1 : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le).ne'
      have hperm_ne : ((Fintype.card (Equiv.Perm U) : ℕ) : ℝ) ≠ 0 := hperm_pos.ne'
      field_simp [hch_ne, hperm_ne]
    have hsub_sum :
        (∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ r ≤ k.1), ∑ ρ : Equiv.Perm U,
            if BadT (prefixSubset U e₁ ρ k.1) then w ρ k else 0) ≤
          ∑ k : Fin (m + 1), ∑ A ∈ (U.powersetCard k.1).filter BadT,
            (p : ℝ) ^ A.card * (1 - (p : ℝ)) ^ (m - A.card) := by
      simp_rw [hinner]
      exact Finset.sum_le_univ_sum_of_nonneg fun k ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _)
    have hpow_sum :
        (∑ k : Fin (m + 1), ∑ A ∈ (U.powersetCard k.1).filter BadT,
            (p : ℝ) ^ A.card * (1 - (p : ℝ)) ^ (m - A.card)) =
          ∑ A ∈ U.powerset.filter BadT,
            (p : ℝ) ^ A.card * (1 - (p : ℝ)) ^ (m - A.card) := by
      have hf := Finset.sum_fiberwise_of_maps_to
        (s := U.powerset.filter BadT) (t := (Finset.univ : Finset (Fin (m + 1))))
        (g := fun A : Finset (Fin n) ↦
          (⟨min A.card m, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (m + 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun A ↦ (p : ℝ) ^ A.card * (1 - (p : ℝ)) ^ (m - A.card))
      rw [← hf]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext A
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powerset, Fin.ext_iff]
      refine ⟨fun ⟨⟨hAU, hAk⟩, hBad⟩ ↦ ⟨⟨hAU, hBad⟩,
          (min_eq_left (hAk ▸ Nat.lt_succ_iff.mp k.2)).trans hAk⟩,
        fun ⟨⟨hAU, hBad⟩, hmin⟩ ↦ ?_⟩
      have hAm : A.card ≤ m := Finset.card_le_card hAU
      rw [min_eq_left hAm] at hmin
      exact ⟨⟨hAU, hmin⟩, hBad⟩
    let EZ := {Z : Fin n → Bool | ∃ R : Finset (Fin n),
      IsInducedComponent G (closedNeighborFinset G (bufSeeds G D Z)) R ∧
        K * Real.log n < (R.card : ℝ)}
    let EA (A : Finset (Fin n)) : Set (Fin n → Bool) :=
      {Z : Fin n → Bool | U.filter (fun u ↦ Z u = true) = A}
    have hEA_meas (A : Finset (Fin n)) : MeasurableSet (EA A) := (Set.toFinite _).measurableSet
    have hEA_disj : Set.PairwiseDisjoint ↑(U.powerset.filter BadT) EA := by
      intro A _ B _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro Z hZA hZB
      exact hne (hZA.symm.trans hZB)
    have hEA_sub : (⋃ A ∈ U.powerset.filter BadT, EA A) ⊆ EZ := by
      intro Z hZ
      obtain ⟨A, hA, hZA⟩ := Set.mem_iUnion₂.mp hZ
      obtain ⟨hAU, R, hR, hRgt⟩ := Finset.mem_filter.mp hA
      have hS_sub : S ⊆ closedNeighborFinset G (bufSeeds G D Z) :=
        bufS_subset_closedNeighborFinset_bufSeeds G D Z
      have hA_sub : A ⊆ closedNeighborFinset G (bufSeeds G D Z) := fun u hu ↦ by
        have hZu : u ∈ U.filter (fun v ↦ Z v = true) := hZA ▸ hu
        exact subset_closedNeighborFinset G (bufSeeds G D Z)
          (mem_bufSeeds.mpr (Or.inr (Finset.mem_filter.mp hZu).2))
      obtain ⟨R', hR', hRR'⟩ := exists_isInducedComponent_superset_of_connected G
        (closedNeighborFinset G (bufSeeds G D Z)) R
        (hR.1.trans (Finset.union_subset hS_sub hA_sub)) hR.2.1 hR.2.2.1
      have hcard : (R.card : ℝ) ≤ (R'.card : ℝ) := by exact_mod_cast Finset.card_le_card hRR'
      exact ⟨R', hR', lt_of_lt_of_le hRgt hcard⟩
    have hmeas_sum :
        ∑ A ∈ U.powerset.filter BadT, (vertexMarkMeasure n p).real (EA A) =
          (vertexMarkMeasure n p).real (⋃ A ∈ U.powerset.filter BadT, EA A) :=
      (measureReal_biUnion_finset hEA_disj (fun A _ ↦ hEA_meas A)).symm
    have hval_sum :
        ∑ A ∈ U.powerset.filter BadT,
            (p : ℝ) ^ A.card * (1 - (p : ℝ)) ^ (m - A.card) =
          ∑ A ∈ U.powerset.filter BadT, (vertexMarkMeasure n p).real (EA A) :=
      Finset.sum_congr rfl fun A hA ↦
        (vertexMarkMeasure_filter_eq p U A
          (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1)).symm
    exact (hsub_sum.trans_eq hpow_sum).trans
      ((hval_sum.trans hmeas_sum).trans_le (measureReal_mono hEA_sub (measure_ne_top _ _)))
  have hpart_lt_r :
      (∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ k.1 < r), ∑ ρ : Equiv.Perm U, w ρ k) ≤
        Real.exp (-9 * (p : ℝ) * (m : ℝ) / 32) := by
    have hinner (k : Fin (m + 1)) : (∑ ρ : Equiv.Perm U, w ρ k) = pbinom k.1 := by
      dsimp only [w]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hperm_pos.ne', one_mul]
    rw [Finset.sum_congr rfl fun k _ ↦ hinner k]
    exact binom_tail_chernoff_le m p
  exact hLHS_eq.trans_le (hsplit_rk.trans (add_le_add hpart_ge_r hpart_lt_r))

end SmallBlockCoupling

/-! ### 2. High-Probability Small-Block Lemma on `G(n, d/n)` (`lem:small-block`) -/

section SmallBlockMain

private lemma measureReal_prod_eq_sum {n : ℕ} (d : ℝ) (p : unitInterval)
    (E : Set (SimpleGraph (Fin n) × (Fin n → Bool))) :
    (bufferedJointMeasure n d p).real E =
      ∑ G : SimpleGraph (Fin n),
        (G(Fin n, erEdgeProb d n)).real {G} *
          (vertexMarkMeasure n p).real {Z : Fin n → Bool | (G, Z) ∈ E} := by
  classical
  have hE_eq :
      E = ⋃ x ∈ Finset.univ.filter (fun x : SimpleGraph (Fin n) × (Fin n → Bool) ↦ x ∈ E),
        ({x} : Set _) := by
    ext x; simp
  nth_rw 1 [hE_eq]
  rw [measureReal_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
    (fun _ _ ↦ measurableSet_singleton _)]
  have hpt (G : SimpleGraph (Fin n)) (Z : Fin n → Bool) :
      (bufferedJointMeasure n d p).real {(G, Z)} =
        (G(Fin n, erEdgeProb d n)).real {G} * (vertexMarkMeasure n p).real {Z} := by
    rw [bufferedJointMeasure_def, measureReal_def, measureReal_def, measureReal_def,
      ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul]
  rw [Finset.sum_filter]
  have hprod_sum :
      (∑ x : SimpleGraph (Fin n) × (Fin n → Bool),
          if x ∈ E then (bufferedJointMeasure n d p).real {x} else 0) =
        ∑ G : SimpleGraph (Fin n), ∑ Z : Fin n → Bool,
          if (G, Z) ∈ E then
            (G(Fin n, erEdgeProb d n)).real {G} * (vertexMarkMeasure n p).real {Z} else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun G _ ↦ Finset.sum_congr rfl fun Z _ ↦ ?_
    split_ifs <;> [exact hpt G Z; rfl]
  rw [hprod_sum]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  have hZ : {Z : Fin n → Bool | (G, Z) ∈ E} =
      ⋃ Z ∈ Finset.univ.filter (fun Z : Fin n → Bool ↦ (G, Z) ∈ E), ({Z} : Set _) := by
    ext Z; simp
  rw [hZ, measureReal_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
    (fun _ _ ↦ measurableSet_singleton _), Finset.mul_sum, Finset.sum_filter]

private lemma tendsto_rpow_mul_exp_neg_mul_atTop {c a : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ a * Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
  let k : ℕ := Nat.ceil (max 0 a)
  have h_isO := isLittleO_pow_exp_pos_mul_atTop k hc
  have ht_pow : Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-c * x)) atTop (𝓝 0) := by
    have h0 := h_isO.tendsto_div_nhds_zero
    refine h0.congr fun x ↦ ?_
    rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul]
  have ht_nat := ht_pow.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_nat
    (Eventually.of_forall fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (Real.exp_pos _).le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hak : a ≤ (k : ℝ) := (le_max_right 0 a).trans (Nat.le_ceil _)
  have hrpow : (n : ℝ) ^ a ≤ (n : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hn hak
  rw [Real.rpow_natCast] at hrpow
  exact mul_le_mul_of_nonneg_right hrpow (Real.exp_pos _).le

/-- **Small-block lemma (`lem:small-block`)**: given `0 < (p : ℝ)`, `0 < c_d`, `a + 2 < J`,
`K : ℝ`, and `D : ℕ` such that:
1. `(bufferedJointMeasure n d p).real {q | ∃ R component of q.1[N[bufSeeds]], K log n < |R|}` is
   at most `n ^ (-J)` eventually as `n → ∞`, and
2. `G ~ G(n, d/n)` satisfies `c_d * n ≤ |bufU G D|` with probability tending to `1`,
the uniform `r`-subset failure probability `smallBlockFailProb G D ((p : ℝ) / 4) K` exceeds
`n ^ (-(a + 2))` with probability bounded by
`o(1) + n^{a+2-J} + n^{a+2} * exp(-9 p c_d n / 32) → 0`. -/
theorem small_block_size_bound {D : ℕ} {d : ℝ} (p : unitInterval) (hp : 0 < (p : ℝ))
    {c_d a J K : ℝ} (hcd : 0 < c_d) (hJ : a + 2 < J)
    (hjoint : ∀ᶠ n : ℕ in atTop,
      (bufferedJointMeasure n d p).real
        {q : SimpleGraph (Fin n) × (Fin n → Bool) | ∀ [DecidableRel q.1.Adj],
          ∃ R : Finset (Fin n),
            IsInducedComponent q.1 (closedNeighborFinset q.1 (bufSeeds q.1 D q.2)) R ∧
            K * Real.log n < (R.card : ℝ)} ≤ (n : ℝ) ^ (-J))
    (hmarg : Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real
      {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
        c_d * (n : ℝ) ≤ ((bufU G D).card : ℝ)}) atTop (𝓝 1)) :
    (∀ᶠ n : ℕ in atTop,
      (G(Fin n, erEdgeProb d n)).real
        {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
          (n : ℝ) ^ (-(a + 2)) < smallBlockFailProb G D ((p : ℝ) / 4) K} ≤
        (G(Fin n, erEdgeProb d n)).real
          {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
            c_d * (n : ℝ) ≤ ((bufU G D).card : ℝ)}ᶜ +
          (n : ℝ) ^ (a + 2 - J) +
          (n : ℝ) ^ (a + 2) * Real.exp (-9 * (p : ℝ) * c_d * (n : ℝ) / 32)) ∧
      Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real
        {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
          (n : ℝ) ^ (-(a + 2)) < smallBlockFailProb G D ((p : ℝ) / 4) K}) atTop (𝓝 0) := by
  classical
  let E_joint (n : ℕ) : Set (SimpleGraph (Fin n) × (Fin n → Bool)) :=
    {q | ∀ [DecidableRel q.1.Adj], ∃ R : Finset (Fin n),
      IsInducedComponent q.1 (closedNeighborFinset q.1 (bufSeeds q.1 D q.2)) R ∧
      K * Real.log n < (R.card : ℝ)}
  let GoodU (n : ℕ) : Set (SimpleGraph (Fin n)) :=
    {G | ∀ [DecidableRel G.Adj], c_d * (n : ℝ) ≤ ((bufU G D).card : ℝ)}
  let BadFail (n : ℕ) : Set (SimpleGraph (Fin n)) :=
    {G | ∀ [DecidableRel G.Adj], (n : ℝ) ^ (-(a + 2)) < smallBlockFailProb G D ((p : ℝ) / 4) K}
  have hev : ∀ᶠ n : ℕ in atTop,
      (G(Fin n, erEdgeProb d n)).real (BadFail n) ≤
        (G(Fin n, erEdgeProb d n)).real (GoodU n)ᶜ +
          (n : ℝ) ^ (a + 2 - J) +
          (n : ℝ) ^ (a + 2) * Real.exp (-9 * (p : ℝ) * c_d * (n : ℝ) / 32) := by
    filter_upwards [hjoint, eventually_ge_atTop 1] with n hn_joint hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hfail_prob (G : SimpleGraph (Fin n)) [inst0 : DecidableRel G.Adj] (hU : G ∈ GoodU n) :
        smallBlockFailProb G D ((p : ℝ) / 4) K ≤
          (vertexMarkMeasure n p).real {Z : Fin n → Bool | (G, Z) ∈ E_joint n} +
            Real.exp (-9 * (p : ℝ) * c_d * (n : ℝ) / 32) := by
      have hcond := small_block_cond_tail_bound (D := D) G p hp K
      have hU_le : c_d * (n : ℝ) ≤ ((bufU G D).card : ℝ) := hU
      have hexp_le :
          Real.exp (-9 * (p : ℝ) * ((bufU G D).card : ℝ) / 32) ≤
            Real.exp (-9 * (p : ℝ) * c_d * (n : ℝ) / 32) := by
        refine Real.exp_le_exp.mpr ?_
        have hmul : 9 * (p : ℝ) * (c_d * (n : ℝ)) ≤ 9 * (p : ℝ) * ((bufU G D).card : ℝ) :=
          mul_le_mul_of_nonneg_left hU_le (by positivity)
        linarith
      have hZ_sub :
          {Z : Fin n → Bool | ∃ R : Finset (Fin n),
              IsInducedComponent G (closedNeighborFinset G (bufSeeds G D Z)) R ∧
                K * Real.log n < (R.card : ℝ)} ⊆
            {Z : Fin n → Bool | (G, Z) ∈ E_joint n} := fun Z hZ inst ↦ by
        obtain ⟨R, hR, hRgt⟩ := hZ
        have hinst : inst = inst0 := Subsingleton.elim inst inst0
        subst hinst
        exact ⟨R, hR, hRgt⟩
      exact hcond.trans (add_le_add (measureReal_mono hZ_sub (measure_ne_top _ _)) hexp_le)
    have hsum_G1 :
        (G(Fin n, erEdgeProb d n)).real (Set.univ : Set (SimpleGraph (Fin n))) = 1 := by
      rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    have hsum_unit : ∑ G : SimpleGraph (Fin n), (G(Fin n, erEdgeProb d n)).real {G} = 1 := by
      rw [← measureReal_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
        (fun _ _ ↦ measurableSet_singleton _)]
      have huni : (⋃ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))),
          ({G} : Set (SimpleGraph (Fin n)))) = Set.univ := by
        ext G; simp
      rw [huni, hsum_G1]
    have h_markov :
        (G(Fin n, erEdgeProb d n)).real (BadFail n ∩ GoodU n) * (n : ℝ) ^ (-(a + 2)) ≤
          (n : ℝ) ^ (-J) + Real.exp (-9 * (p : ℝ) * c_d * (n : ℝ) / 32) := by
      let S_BG := Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ G ∈ BadFail n ∩ GoodU n)
      have hBG_eq :
          (G(Fin n, erEdgeProb d n)).real (BadFail n ∩ GoodU n) =
            ∑ G ∈ S_BG, (G(Fin n, erEdgeProb d n)).real {G} := by
        rw [← measureReal_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
          (fun _ _ ↦ measurableSet_singleton _)]
        congr 1; ext G; simp [S_BG]
      rw [hBG_eq, Finset.sum_mul]
      have hle1 :
          ∑ G ∈ S_BG, (G(Fin n, erEdgeProb d n)).real {G} * (n : ℝ) ^ (-(a + 2)) ≤
            ∑ G ∈ S_BG, (G(Fin n, erEdgeProb d n)).real {G} *
              @smallBlockFailProb n G (Classical.decRel G.Adj) D ((p : ℝ) / 4) K := by
        refine Finset.sum_le_sum fun G hG ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
        exact ((Finset.mem_filter.mp hG).2.1).le
      have hle2 :
          (∑ G ∈ S_BG, (G(Fin n, erEdgeProb d n)).real {G} *
              @smallBlockFailProb n G (Classical.decRel G.Adj) D ((p : ℝ) / 4) K) ≤
            ∑ G ∈ S_BG, (G(Fin n, erEdgeProb d n)).real {G} *
              ((vertexMarkMeasure n p).real {Z : Fin n → Bool | (G, Z) ∈ E_joint n} +
                Real.exp (-9 * (p : ℝ) * c_d * (n : ℝ) / 32)) :=
        Finset.sum_le_sum fun G hG ↦ mul_le_mul_of_nonneg_left
          (@hfail_prob G (Classical.decRel G.Adj) (Finset.mem_filter.mp hG).2.2)
          measureReal_nonneg
      have hle3 :
          (∑ G ∈ S_BG, (G(Fin n, erEdgeProb d n)).real {G} *
              ((vertexMarkMeasure n p).real {Z : Fin n → Bool | (G, Z) ∈ E_joint n} +
                Real.exp (-9 * (p : ℝ) * c_d * (n : ℝ) / 32))) ≤
            ∑ G : SimpleGraph (Fin n), (G(Fin n, erEdgeProb d n)).real {G} *
              ((vertexMarkMeasure n p).real {Z : Fin n → Bool | (G, Z) ∈ E_joint n} +
                Real.exp (-9 * (p : ℝ) * c_d * (n : ℝ) / 32)) :=
        Finset.sum_le_univ_sum_of_nonneg fun G ↦ mul_nonneg measureReal_nonneg (by positivity)
      have hsum_all :
          (∑ G : SimpleGraph (Fin n), (G(Fin n, erEdgeProb d n)).real {G} *
              ((vertexMarkMeasure n p).real {Z : Fin n → Bool | (G, Z) ∈ E_joint n} +
                Real.exp (-9 * (p : ℝ) * c_d * (n : ℝ) / 32))) =
            (bufferedJointMeasure n d p).real (E_joint n) +
              Real.exp (-9 * (p : ℝ) * c_d * (n : ℝ) / 32) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_unit, one_mul,
          ← measureReal_prod_eq_sum]
      exact hle1.trans (hle2.trans (hle3.trans (hsum_all ▸ add_le_add hn_joint le_rfl)))
    have hrpow_pos : 0 < (n : ℝ) ^ (-(a + 2)) := Real.rpow_pos_of_pos hn0 _
    have hBG_bound :
        (G(Fin n, erEdgeProb d n)).real (BadFail n ∩ GoodU n) ≤
          (n : ℝ) ^ (a + 2 - J) +
            (n : ℝ) ^ (a + 2) * Real.exp (-9 * (p : ℝ) * c_d * (n : ℝ) / 32) := by
      have h1 := (le_div_iff₀ hrpow_pos).mpr h_markov
      refine h1.trans_eq ?_
      rw [add_div, div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hn0.le, neg_neg,
        ← Real.rpow_add hn0, mul_comm _ ((n : ℝ) ^ (a + 2))]
      congr 2; ring
    have hsub : BadFail n ⊆ (GoodU n)ᶜ ∪ (BadFail n ∩ GoodU n) := fun G hG ↦ by
      by_cases hU : G ∈ GoodU n
      · exact Or.inr ⟨hG, hU⟩
      · exact Or.inl hU
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (by linarith))
  refine ⟨hev, ?_⟩
  have hcompl : Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real (GoodU n)ᶜ) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (G(Fin n, erEdgeProb d n)).real (GoodU n))
        atTop (𝓝 0) := by
      have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hmarg
      simpa [sub_self] using ht
    exact hsub.congr fun n ↦ (probReal_compl_eq_one_sub ((Set.toFinite _).measurableSet)).symm
  have hrpow_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (a + 2 - J)) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_neg_atTop (by linarith : 0 < J - (a + 2))).comp
      tendsto_natCast_atTop_atTop
    exact h0.congr fun n ↦ by simp [show -(J - (a + 2)) = a + 2 - J by ring]
  have hexp_zero :
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (a + 2) * Real.exp (-9 * (p : ℝ) * c_d * (n : ℝ) / 32))
        atTop (𝓝 0) := by
    have h0 := tendsto_rpow_mul_exp_neg_mul_atTop (a := a + 2)
      (by positivity : 0 < 9 * (p : ℝ) * c_d / 32)
    exact h0.congr fun n ↦ by congr 2; ring
  have hbound_zero :
      Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real (GoodU n)ᶜ +
          (n : ℝ) ^ (a + 2 - J) +
          (n : ℝ) ^ (a + 2) * Real.exp (-9 * (p : ℝ) * c_d * (n : ℝ) / 32))
        atTop (𝓝 0) := by
    simpa using (hcompl.add hrpow_zero).add hexp_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hev

end SmallBlockMain

end Papers.arxiv_2610_25391
