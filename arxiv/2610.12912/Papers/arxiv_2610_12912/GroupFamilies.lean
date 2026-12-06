module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Amit, Lucas Chen, Christopher
   Housholder, Joshua Im, Joshua Khan, Steven J. Miller, Mateo Palomares, Devayani Pradhan,
   "Product and Quotient Set Dominance in Finite Groups", arXiv:2610.12912v1,
   https://arxiv.org/abs/2610.12912v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder
public import Papers.arxiv_2610_12912.AsymptoticCriteria

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Product and Quotient Dominance of Major Finite Group Families

Formalization of Section 6 applications of Amit et al., *Product and Quotient Set Dominance in
Finite Groups* (`arXiv:2610.12912v1`), establishing product dominance for symmetric groups and
non-abelian finite simple groups, quotient dominance for finite groups of odd order, and difference
dominance for finite abelian groups with `|2G| ≥ 6` and `|G| ≥ 171`. Note that the non-abelian
finite simple group theorem relies on `Group.IsNonabelianSimple.exists_orderOf_eq_two`, a corollary
of the Feit–Thompson Odd Order theorem `Group.isSolvable_of_odd_natCard` (derived from the
`PaperLib` `@[megatheorem]`
`PaperLib.GroupTheory.FiniteSimpleGroup.finite_isSimpleGroup_and_natCard_eq_iff`).

## Main declarations

- Quantitative error-decay threshold: `err_threshold_lt_of_ge_1024`.
- Symmetric groups: `centerCard_perm_fin`,
  `choose_two_le_involutionCount_perm_fin`, `isProductDominant_perm_fin_of_ge_six`,
  `isProductDominant_eventually_perm_fin`.
- Non-abelian finite simple groups:
  `centerCard_of_isNonabelianSimple`,
  `card_le_factorial_involutionCount_of_isNonabelianSimple`,
  `isProductDominant_of_isNonabelianSimple_of_card_ge`,
  `exists_card_le_isProductDominant_of_isNonabelianSimple`,
  `isProductDominant_eventually_of_isNonabelianSimple`.
- Odd-order groups: `involutionCount_eq_zero_of_odd_card`,
  `isQuotientDominant_of_odd_card_ge`, `exists_card_le_isQuotientDominant_of_odd_card`,
  `isQuotientDominant_eventually_of_odd_card`.
- Finite abelian groups:
  `card_eq_card_range_sq_mul_involutionCount_add_one`, `forbProdSum_eq_of_commGroup`,
  `forbQuotSum_le_involutionCount_add`, `forbPPSum_add_forbQQSum_le_of_commGroup`,
  `forbQuotSum_lt_forbProdSum_of_six_le_card_range_sq`,
  `abelian_uvCriterionPoly_pos_of_ge_171`, `isQuotientDominant_of_six_le_card_range_sq`,
  `isDiffDominant_of_six_le_card_two_smul`,
  `isDiffDominant_of_six_le_card_add_self`.
- Concrete witnesses: `perm_fin_seven_isProductDominant_witness`,
  `isNonabelianSimple_alternatingGroup_fin`,
  `alternatingGroup_fin_13_isProductDominant_witness`,
  `multiplicative_zmod_1025_isQuotientDominant_witness`,
  `zmod_171_isDiffDominant_witness`, `zmod_172_isDiffDominant_witness`.

## Source correspondence

`main.tex` (`arXiv:2610.12912v1`), Section 6:
- `\label{thm:symmetricgroups}`: `centerCard_perm_fin`,
  `choose_two_le_involutionCount_perm_fin`, `isProductDominant_perm_fin_of_ge_six`,
  `isProductDominant_eventually_perm_fin`.
- `\label{thm:simplegroups}`: `centerCard_of_isNonabelianSimple`,
  `card_le_factorial_involutionCount_of_isNonabelianSimple`,
  `isProductDominant_of_isNonabelianSimple_of_card_ge`,
  `exists_card_le_isProductDominant_of_isNonabelianSimple`,
  `isProductDominant_eventually_of_isNonabelianSimple`.
- `\label{thm:oddgroups}`: `involutionCount_eq_zero_of_odd_card`,
  `isQuotientDominant_of_odd_card_ge`, `exists_card_le_isQuotientDominant_of_odd_card`,
  `isQuotientDominant_eventually_of_odd_card`.
- `\label{thm:abeliangroups}`: `card_eq_card_range_sq_mul_involutionCount_add_one`,
  `forbProdSum_eq_of_commGroup`, `forbQuotSum_le_involutionCount_add`,
  `forbPPSum_add_forbQQSum_le_of_commGroup`,
  `forbQuotSum_lt_forbProdSum_of_six_le_card_range_sq`,
  `abelian_uvCriterionPoly_pos_of_ge_171`, `isQuotientDominant_of_six_le_card_range_sq`,
  `isDiffDominant_of_six_le_card_two_smul`,
  `isDiffDominant_of_six_le_card_add_self`.

## Formalization Notes

None.
-/

@[expose] public section


namespace Papers.arxiv_2610_12912
open scoped Finset Nat

universe u


section ErrorThreshold

/-- Quantitative uniform bound on the exponential error term: for every `N ≥ 1024`,
`20 * (N ^ 3 * (1.68 / √3) ^ N) < 1`. -/
theorem err_threshold_lt_of_ge_1024 {N : ℕ} (hN : 1024 ≤ N) :
    20 * ((N : ℝ) ^ 3 * ((1.68 : ℝ) / Real.sqrt 3) ^ N) < 1 := by
  set r : ℝ := (1.68 : ℝ) / Real.sqrt 3
  have hr_pos : 0 < r := div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have hr_sq : r ^ 2 = (0.9408 : ℝ) := by
    dsimp only [r]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h1024_r : r ^ 1024 < (0.021 : ℝ) ^ 8 := by
    have h1 : r ^ 1024 < (0.38 : ℝ) ^ 32 := by
      rw [show (1024 : ℕ) = 2 * (16 * 32) by decide, pow_mul, hr_sq, pow_mul]
      exact pow_lt_pow_left₀ (by norm_num : (0.9408 : ℝ) ^ 16 < 0.38) (by positivity) (by decide)
    have h2 : (0.38 : ℝ) ^ 32 < (0.021 : ℝ) ^ 8 := by
      rw [show (32 : ℕ) = 4 * 8 by decide, pow_mul]
      exact pow_lt_pow_left₀ (by norm_num) (by positivity) (by decide)
    exact h1.trans h2
  have hbase : 20 * ((1024 : ℝ) ^ 3 * r ^ 1024) < 1 :=
    (by gcongr : 20 * ((1024 : ℝ) ^ 3 * r ^ 1024) < 20 * ((1024 : ℝ) ^ 3 * (0.021 : ℝ) ^ 8)).trans
      (by norm_num)
  have hmono : (N : ℝ) ^ 3 * r ^ N ≤ (1024 : ℝ) ^ 3 * r ^ 1024 := by
    refine Nat.le_induction le_rfl (fun k hk ih ↦ ?_) N hN
    have hk_ge : (1024 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hfrac_le : ((k : ℝ) + 1) / (k : ℝ) ≤ 1025 / 1024 := by
      have h1 : ((k : ℝ) + 1) / (k : ℝ) = 1 + 1 / (k : ℝ) := by rw [add_div, div_self hk_pos.ne']
      have h2 : 1 / (k : ℝ) ≤ 1 / 1024 := one_div_le_one_div_of_le (by norm_num) hk_ge
      linarith
    have hsq_le : ((((k : ℝ) + 1) / (k : ℝ)) ^ 3 * r) ^ 2 ≤ 1 ^ 2 := by
      have hpow6 : (((k : ℝ) + 1) / (k : ℝ)) ^ 6 ≤ (1025 / 1024 : ℝ) ^ 6 :=
        pow_le_pow_left₀ (by positivity) hfrac_le 6
      calc
        ((((k : ℝ) + 1) / (k : ℝ)) ^ 3 * r) ^ 2
          = (((k : ℝ) + 1) / (k : ℝ)) ^ 6 * (0.9408 : ℝ) := by rw [mul_pow, ← pow_mul, hr_sq]
        _ ≤ (1025 / 1024 : ℝ) ^ 6 * (0.9408 : ℝ) := mul_le_mul_of_nonneg_right hpow6 (by norm_num)
        _ ≤ 1 ^ 2 := by norm_num
    have hstep_rat : (((k : ℝ) + 1) / (k : ℝ)) ^ 3 * r ≤ 1 :=
      le_of_pow_le_pow_left₀ (by decide) (by norm_num) hsq_le
    have hstep_cub : ((k : ℝ) + 1) ^ 3 * r ≤ (k : ℝ) ^ 3 := by
      have hid : ((k : ℝ) + 1) ^ 3 * r = ((((k : ℝ) + 1) / (k : ℝ)) ^ 3 * r) * (k : ℝ) ^ 3 := by
        rw [div_pow]; field_simp [hk_pos.ne']
      rw [hid]; simpa using mul_le_mul_of_nonneg_right hstep_rat (by positivity)
    have hstep : ((k + 1 : ℕ) : ℝ) ^ 3 * r ^ (k + 1) ≤ (k : ℝ) ^ 3 * r ^ k := by
      rw [Nat.cast_add_one, pow_succ' r k, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hstep_cub (pow_nonneg hr_pos.le k)
    exact hstep.trans ih
  exact (mul_le_mul_of_nonneg_left hmono (by norm_num)).trans_lt hbase
end ErrorThreshold

/-! ### 1. Symmetric groups -/
section SymmetricGroups

/-- For `k ≥ 3`, the symmetric group `Equiv.Perm (Fin k)` has trivial center (`centerCard = 1`). -/
theorem centerCard_perm_fin {k : ℕ} (hk : 3 ≤ k) :
    centerCard (Equiv.Perm (Fin k)) = 1 := by
  have hbot : Subgroup.center (Equiv.Perm (Fin k)) = ⊥ := by
    rw [eq_bot_iff]; intro σ hσ; rw [Subgroup.mem_center_iff] at hσ; rw [Subgroup.mem_bot]
    refine Equiv.ext fun a ↦ ?_; change σ a = a; by_contra hne
    let S : Finset (Fin k) := {a, σ a}
    have hS_le : S.card ≤ 2 := Finset.card_le_two
    have hdiff_pos : 0 < ((Finset.univ : Finset (Fin k)) \ S).card := by
      have hle := Finset.le_card_sdiff S (Finset.univ : Finset (Fin k))
      rw [Finset.card_univ, Fintype.card_fin] at hle; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hdiff_pos
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    obtain ⟨_, hb_ne_a, hb_ne_sa⟩ := hb
    have hcomm := Equiv.congr_fun (hσ (Equiv.swap (σ a) b)) a
    simp only [Equiv.Perm.coe_mul, Function.comp_apply] at hcomm
    rw [Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hne) (Ne.symm hb_ne_a)] at hcomm
    exact hb_ne_sa hcomm
  rw [centerCard_def, hbot, Subgroup.card_bot]

/-- Every `2`-element subset of `Fin k` determines a distinct transposition in `Equiv.Perm (Fin k)`,
so `k.choose 2 ≤ involutionCount (Equiv.Perm (Fin k))`. -/
theorem choose_two_le_involutionCount_perm_fin (k : ℕ) :
    k.choose 2 ≤ involutionCount (Equiv.Perm (Fin k)) := by
  classical
  rw [involutionCount_def]
  let P : Finset (Finset (Fin k)) := (Finset.univ : Finset (Fin k)).powersetCard 2
  let f : Finset (Fin k) → Equiv.Perm (Fin k) :=
    fun s ↦ if h : s.Nonempty then Equiv.swap (s.min' h) (s.max' h) else 1
  have hs_pair : ∀ {s : Finset (Fin k)}, s ∈ P →
      ∃ h : s.Nonempty, s.min' h ≠ s.max' h ∧ s = {s.min' h, s.max' h} := fun {s} hs ↦ by
    have hcard : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    have hmin_ne_max : s.min' hne ≠ s.max' hne := fun heq ↦ by
      have hsub : s ⊆ {s.min' hne} := fun x hx ↦ Finset.mem_singleton.mpr
        (le_antisymm (heq ▸ Finset.le_max' s x hx) (Finset.min'_le s x hx))
      have hle1 := Finset.card_le_card hsub; rw [Finset.card_singleton, hcard] at hle1; omega
    have hpair_sub : ({s.min' hne, s.max' hne} : Finset (Fin k)) ⊆ s := fun x hx ↦
      (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ Finset.min'_mem s hne)
        (fun h ↦ Finset.mem_singleton.mp h ▸ Finset.max'_mem s hne)
    exact ⟨hne, hmin_ne_max,
      (Finset.eq_of_subset_of_card_le hpair_sub (by rw [hcard, Finset.card_pair hmin_ne_max])).symm⟩
  have hmaps : ∀ s ∈ P, f s ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).filter
      (fun g ↦ orderOf g = 2) := fun s hs ↦ by
    obtain ⟨hne, hmin_ne, _⟩ := hs_pair hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hf : f s = Equiv.swap (s.min' hne) (s.max' hne) := by simp [f, hne]
    rw [hf]; refine orderOf_eq_prime (by rw [sq, Equiv.swap_mul_self]) fun h1 ↦ hmin_ne ?_
    simpa [Equiv.swap_apply_left] using (Equiv.congr_fun h1 (s.min' hne)).symm
  have hsupp : ∀ {s : Finset (Fin k)}, s ∈ P → ∀ x : Fin k, f s x ≠ x ↔ x ∈ s := fun {s} hs x ↦ by
    obtain ⟨hne, hmin_ne, hs_eq⟩ := hs_pair hs
    let a := s.min' hne; let b := s.max' hne
    have hfab : f s = Equiv.swap a b := by simp [f, hne, a, b]
    have hsab : s = {a, b} := hs_eq
    have hab : a ≠ b := hmin_ne
    rw [hfab, hsab, Finset.mem_insert, Finset.mem_singleton]
    by_cases hxa : x = a
    · subst hxa; simp [Equiv.swap_apply_left, hab.symm]
    · by_cases hxb : x = b
      · subst hxb; simp [Equiv.swap_apply_right, hab]
      · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb, hxa, hxb]
  have hinj : Set.InjOn f (P : Set (Finset (Fin k))) := fun s₁ hs₁ s₂ hs₂ hfeq ↦ by
    ext x; rw [← hsupp (Finset.mem_coe.mp hs₁) x, ← hsupp (Finset.mem_coe.mp hs₂) x, hfeq]
  have hcard_le := Finset.card_le_card_of_injOn f (fun s hs ↦ hmaps s (Finset.mem_coe.mp hs)) hinj
  rwa [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hcard_le

private lemma isProductDominant_perm_fin_six : IsProductDominant (Equiv.Perm (Fin 6)) := by
  let G := Equiv.Perm (Fin 6)
  have hN : Fintype.card G = 720 := by
    dsimp only [G]; rw [Fintype.card_perm, Fintype.card_fin]; decide
  have hZ : centerCard G = 1 := centerCard_perm_fin (by decide)
  have hT : 15 ≤ involutionCount G :=
    (by decide : (6 : ℕ).choose 2 = 15) ▸ choose_two_le_involutionCount_perm_fin 6
  have hT_r : (15 : ℝ) ≤ (involutionCount G : ℝ) := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < (involutionCount G : ℝ) := by linarith
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_pow_pos : 0 < (Real.sqrt 3) ^ Fintype.card G := pow_pos hsqrt_pos _
  have hr720 : ((1.68 : ℝ) / Real.sqrt 3) ^ 720 < (1 / 2 : ℝ) ^ 30 := by
    have hr2 : ((1.68 : ℝ) / Real.sqrt 3) ^ 2 = (0.9408 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [show (720 : ℕ) = 2 * (12 * 30) by decide, pow_mul, hr2, pow_mul]
    exact pow_lt_pow_left₀ (by norm_num : (0.9408 : ℝ) ^ 12 < 1 / 2) (by positivity) (by decide)
  obtain ⟨hQ_low, _⟩ := forbQuotSum_explicit_bounds G
  obtain ⟨_, hP_up⟩ := forbProdSum_explicit_bounds G
  have hPPQQ := forbPPSum_add_forbQQSum_le G
  have hQ_pos : 0 < forbQuotSum G := lt_of_lt_of_le (mul_pos hT_pos hsqrt_pow_pos) hQ_low
  have hQ_low15 : 15 * (Real.sqrt 3) ^ Fintype.card G ≤ forbQuotSum G :=
    (mul_le_mul_of_nonneg_right hT_r hsqrt_pow_pos.le).trans hQ_low
  have hp720 : (0 : ℝ) < (Real.sqrt 3) ^ 720 := pow_pos hsqrt_pos 720
  have hu : forbProdSum G / forbQuotSum G ≤ (1 + 720 * (1 / 2 : ℝ) ^ 30) / 15 := by
    calc
      forbProdSum G / forbQuotSum G
        ≤ ((centerCard G : ℝ) * (Real.sqrt 3) ^ Fintype.card G +
            (Fintype.card G : ℝ) * (1.68 : ℝ) ^ Fintype.card G) /
          (15 * (Real.sqrt 3) ^ Fintype.card G) :=
          div_le_div₀ (by positivity) hP_up (by positivity) hQ_low15
      _ = (1 + 720 * ((1.68 : ℝ) / Real.sqrt 3) ^ 720) / 15 := by
          rw [hZ, hN]; push_cast
          rw [add_div, add_div, mul_div_mul_right _ _ hp720.ne',
            show 720 * (1.68 : ℝ) ^ 720 / (15 * (Real.sqrt 3) ^ 720) =
              (720 * ((1.68 : ℝ) / Real.sqrt 3) ^ 720) / 15 by
              rw [div_pow]; field_simp [hp720.ne']]
      _ ≤ (1 + 720 * (1 / 2 : ℝ) ^ 30) / 15 := by gcongr
  have hv : (forbPPSum G + forbQQSum G) / forbQuotSum G ≤
      (2 * (720 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 30) / 15 := by
    calc
      (forbPPSum G + forbQQSum G) / forbQuotSum G
        ≤ (2 * (Fintype.card G : ℝ) ^ 2 * (1.68 : ℝ) ^ Fintype.card G) /
          (15 * (Real.sqrt 3) ^ Fintype.card G) :=
          div_le_div₀ (by positivity) hPPQQ (by positivity) hQ_low15
      _ = (2 * (720 : ℝ) ^ 2 * ((1.68 : ℝ) / Real.sqrt 3) ^ 720) / 15 := by
          rw [hN]; push_cast; rw [div_pow]; field_simp [hp720.ne']
      _ ≤ (2 * (720 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 30) / 15 := by gcongr
  have hlin : 6 * (forbProdSum G / forbQuotSum G) +
      2 * ((forbPPSum G + forbQQSum G) / forbQuotSum G) < 1 := by
    have : 6 * ((1 + 720 * (1 / 2 : ℝ) ^ 30) / 15) +
        2 * ((2 * (720 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 30) / 15) < 1 := by norm_num
    linarith
  have hv_nonneg : 0 ≤ (forbPPSum G + forbQQSum G) / forbQuotSum G :=
    div_nonneg (add_nonneg (forbPPSum_nonneg G) (forbQQSum_nonneg G)) hQ_pos.le
  have hu_lt_one : forbProdSum G / forbQuotSum G < 1 := by linarith
  have hPQ : forbProdSum G < forbQuotSum G := (div_lt_one hQ_pos).mp hu_lt_one
  refine isProductDominant_of_uvCriterion hPQ ?_
  rw [min_eq_left hPQ.le, max_eq_right hPQ.le]
  exact uvCriterionPoly_pos_of_six_mul_add_two_mul_lt_one hu_lt_one.le hv_nonneg hlin

/-- Every symmetric group `Equiv.Perm (Fin k)` with `k ≥ 6` is product-dominant. -/
theorem isProductDominant_perm_fin_of_ge_six {k : ℕ} (hk : 6 ≤ k) :
    IsProductDominant (Equiv.Perm (Fin k)) := by
  rcases eq_or_lt_of_le hk with rfl | hk7
  · exact isProductDominant_perm_fin_six
  · have hT : 21 ≤ involutionCount (Equiv.Perm (Fin k)) :=
      ((by decide : 21 = (7 : ℕ).choose 2).trans_le (Nat.choose_le_choose 2 hk7)).trans
        (choose_two_le_involutionCount_perm_fin k)
    have hZT : 12 * (centerCard (Equiv.Perm (Fin k)) : ℝ) ≤
        (involutionCount (Equiv.Perm (Fin k)) : ℝ) := by
      rw [centerCard_perm_fin (by omega), Nat.cast_one]
      have : (21 : ℝ) ≤ (involutionCount (Equiv.Perm (Fin k)) : ℝ) := by exact_mod_cast hT
      linarith
    have hcard_ge : 1024 ≤ Fintype.card (Equiv.Perm (Fin k)) := by
      rw [Fintype.card_perm, Fintype.card_fin]
      exact (by decide : (1024 : ℕ) ≤ (7)!).trans (Nat.factorial_le hk7)
    exact isProductDominant_of_ratio_threshold hZT (err_threshold_lt_of_ge_1024 hcard_ge)

/-- Along any sequence `k_n → ∞`, the symmetric groups `Equiv.Perm (Fin (k n))` are eventually
product-dominant via `Z_{k_n} = o(T_{k_n})`. -/
theorem isProductDominant_eventually_perm_fin {k : ℕ → ℕ}
    (hk : Filter.Tendsto k Filter.atTop Filter.atTop) :
    ∀ᶠ n in Filter.atTop, IsProductDominant (Equiv.Perm (Fin (k n))) := by
  let G : ℕ → Type := fun n ↦ Equiv.Perm (Fin (k n))
  have hcard : Filter.Tendsto (fun n ↦ Fintype.card (G n)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      let ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hk b
      ⟨N, fun n hn ↦ by
        dsimp only [G]; rw [Fintype.card_perm, Fintype.card_fin]
        exact (hN n hn).trans (Nat.self_le_factorial _)⟩
  refine (mptq_asymptotic_criteria hcard).1 (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / c)
  refine Filter.Eventually.mono (hk (Filter.Ici_mem_atTop (max 3 M))) fun n hn ↦ ?_
  have hk3 : 3 ≤ k n := (le_max_left 3 M).trans hn
  have hkn_le_choose : k n ≤ (k n).choose 2 := by
    rw [Nat.choose_two_right]
    have := Nat.mul_comm 2 (k n) ▸ Nat.mul_le_mul_left (k n) (by omega : 2 ≤ k n - 1)
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have hT : M ≤ involutionCount (G n) := ((le_max_right 3 M).trans hn).trans
    (hkn_le_choose.trans (choose_two_le_involutionCount_perm_fin (k n)))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
    centerCard_perm_fin hk3, Nat.cast_one]
  have hT_r : (M : ℝ) ≤ (involutionCount (G n) : ℝ) := by exact_mod_cast hT
  exact ((div_lt_iff₀' hc).mp hM).le.trans (mul_le_mul_of_nonneg_left hT_r hc.le)
end SymmetricGroups

/-! ### 2. Non-abelian finite simple groups -/
section NonabelianSimpleGroups

/-- Every non-abelian simple group has center of cardinality `1`. -/
theorem centerCard_of_isNonabelianSimple (G : Type*) [Group G] [Group.IsNonabelianSimple G] :
    centerCard G = 1 := by
  rw [centerCard_def, Group.IsNonabelianSimple.center_eq_bot, Subgroup.card_bot]

/-- By the Feit–Thompson theorem (`Group.IsNonabelianSimple.exists_orderOf_eq_two`) and the
faithful conjugation action on the conjugacy class of an involution, every non-abelian finite
simple group satisfies `Fintype.card G ≤ (involutionCount G)!`. -/
theorem card_le_factorial_involutionCount_of_isNonabelianSimple (G : Type*) [Group G] [Fintype G]
    [Group.IsNonabelianSimple G] :
    Fintype.card G ≤ (involutionCount G)! := by
  classical
  obtain ⟨g, hg⟩ := Group.IsNonabelianSimple.exists_orderOf_eq_two G
  let C : Set G := (ConjClasses.mk g).carrier
  have hgC : g ∈ C := ConjClasses.mem_carrier_iff_mk_eq.mpr rfl
  have hconj : ∀ (a : G) {x : G}, x ∈ C → a * x * a⁻¹ ∈ C := fun a {x} hx ↦ by
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hx ⊢
    exact (isConj_iff.mpr ⟨a, rfl⟩).symm.trans hx
  let conjHom : G →* Equiv.Perm C :=
    { toFun := fun a ↦
        { toFun := fun x ↦ ⟨a * x.1 * a⁻¹, hconj a x.2⟩
          invFun := fun x ↦ ⟨a⁻¹ * x.1 * a, by simpa using hconj a⁻¹ x.2⟩
          left_inv := fun x ↦ Subtype.ext (by group)
          right_inv := fun x ↦ Subtype.ext (by group) }
      map_one' := by ext x; simp
      map_mul' := fun a b ↦ by ext x; simp [mul_assoc] }
  have hker_ne_top : conjHom.ker ≠ ⊤ := fun htop ↦ by
    have hg_cent : g ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun a ↦ by
      have ha : a ∈ conjHom.ker := htop ▸ Subgroup.mem_top a
      have happ := congrArg Subtype.val (Equiv.congr_fun (MonoidHom.mem_ker.mp ha) ⟨g, hgC⟩)
      exact mul_inv_eq_iff_eq_mul.mp happ
    rw [Group.IsNonabelianSimple.center_eq_bot, Subgroup.mem_bot] at hg_cent
    rw [hg_cent, orderOf_one] at hg; omega
  have hφ_inj : Function.Injective conjHom := conjHom.ker_eq_bot_iff.mp
    ((Subgroup.Normal.eq_bot_or_eq_top conjHom.ker).resolve_right hker_ne_top)
  have hcard_le_perm : Fintype.card G ≤ (Fintype.card C)! := by
    have hle := Fintype.card_le_of_injective conjHom hφ_inj; rwa [Fintype.card_perm] at hle
  have hC_le_T : Fintype.card C ≤ involutionCount G := by
    rw [involutionCount_def, Fintype.card_subtype]
    refine Finset.card_le_card fun x hx ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hx
    obtain ⟨u, hu⟩ := hx
    exact (MulAut.conj u).orderOf_eq x ▸ (by simpa [MulAut.conj_apply, hu] using hg)
  exact hcard_le_perm.trans (Nat.factorial_le hC_le_T)

/-- Explicit quantitative threshold for non-abelian finite simple groups: if
`max (12)! 1024 ≤ Fintype.card G`, then `G` is product-dominant. -/
theorem isProductDominant_of_isNonabelianSimple_of_card_ge {G : Type*} [Group G] [Fintype G]
    [Group.IsNonabelianSimple G] (hcard : max (12)! 1024 ≤ Fintype.card G) :
    IsProductDominant G := by
  have h12 : (12)! ≤ Fintype.card G := (le_max_left _ _).trans hcard
  have hfact := card_le_factorial_involutionCount_of_isNonabelianSimple G
  have hT12 : 12 ≤ involutionCount G := by
    by_contra hlt
    have hf11 : (involutionCount G)! ≤ (11)! := Nat.factorial_le (by omega)
    have hlt12 : (11)! < (12)! := by decide
    omega
  have hZT : 12 * (centerCard G : ℝ) ≤ (involutionCount G : ℝ) := by
    rw [centerCard_of_isNonabelianSimple, Nat.cast_one, mul_one]; exact_mod_cast hT12
  exact isProductDominant_of_ratio_threshold hZT
    (err_threshold_lt_of_ge_1024 ((le_max_right _ _).trans hcard))

/-- Uniform order threshold for non-abelian finite simple groups: there exists `N₀ : ℕ` such that
every non-abelian finite simple group of order at least `N₀` is product-dominant. -/
theorem exists_card_le_isProductDominant_of_isNonabelianSimple :
    ∃ N₀ : ℕ, ∀ (G : Type u) [Group G] [Fintype G] [Group.IsNonabelianSimple G],
      N₀ ≤ Fintype.card G → IsProductDominant G :=
  ⟨max (12)! 1024, fun _ _ _ _ h ↦ isProductDominant_of_isNonabelianSimple_of_card_ge h⟩

/-- Sequential product dominance for non-abelian finite simple groups: for any sequence `G_k` with
`|G_k| → ∞`, `G_k` is eventually product-dominant. -/
theorem isProductDominant_eventually_of_isNonabelianSimple {G : ℕ → Type u}
    [∀ k, Group (G k)] [∀ k, Fintype (G k)] [∀ k, Group.IsNonabelianSimple (G k)]
    (hcard : Filter.Tendsto (fun k ↦ Fintype.card (G k)) Filter.atTop Filter.atTop) :
    ∀ᶠ k in Filter.atTop, IsProductDominant (G k) := by
  refine (mptq_asymptotic_criteria hcard).1 (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / c)
  refine Filter.Eventually.mono (hcard (Filter.Ici_mem_atTop ((M)! + 1))) fun k hk ↦ ?_
  have hfact := card_le_factorial_involutionCount_of_isNonabelianSimple (G k)
  have hhk : (M)! + 1 ≤ Fintype.card (G k) := hk
  have hM_le_T : M ≤ involutionCount (G k) := by
    by_contra hlt; have := Nat.factorial_le (m := involutionCount (G k)) (n := M) (by omega); omega
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
    centerCard_of_isNonabelianSimple (G k), Nat.cast_one]
  have hT_r : (M : ℝ) ≤ (involutionCount (G k) : ℝ) := by exact_mod_cast hM_le_T
  exact ((div_lt_iff₀' hc).mp hM).le.trans (mul_le_mul_of_nonneg_left hT_r hc.le)
end NonabelianSimpleGroups

/-! ### 3. Finite groups of odd order -/
section OddOrderGroups

/-- Every finite group of odd order has zero involutions (`involutionCount G = 0`). -/
theorem involutionCount_eq_zero_of_odd_card {G : Type*} [Group G] [Fintype G]
    (hodd : Odd (Fintype.card G)) : involutionCount G = 0 := by
  classical
  rw [involutionCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun g _ hg ↦ (Nat.not_odd_iff_even.mpr
    (even_iff_two_dvd.mpr (hg ▸ orderOf_dvd_card (x := g)))) hodd

/-- Explicit quantitative threshold for odd-order groups: every finite group of odd order
`|G| ≥ 1024` is quotient-dominant. -/
theorem isQuotientDominant_of_odd_card_ge {G : Type*} [Group G] [Fintype G]
    (hN : 1024 ≤ Fintype.card G) (hodd : Odd (Fintype.card G)) : IsQuotientDominant G := by
  have hTZ : 12 * ((involutionCount G : ℝ) *
      (Real.sqrt 3) ^ ((squareCentralCount G : ℝ) / (centerCard G : ℝ))) ≤ (centerCard G : ℝ) := by
    rw [involutionCount_eq_zero_of_odd_card hodd]; simp [Nat.cast_nonneg]
  exact isQuotientDominant_of_ratio_threshold (by omega) hTZ (err_threshold_lt_of_ge_1024 hN)

/-- Uniform order threshold for odd-order groups: there exists `N₀ : ℕ` such that every finite
group of odd order at least `N₀` is quotient-dominant. -/
theorem exists_card_le_isQuotientDominant_of_odd_card :
    ∃ N₀ : ℕ, ∀ (G : Type u) [Group G] [Fintype G],
      N₀ ≤ Fintype.card G → Odd (Fintype.card G) → IsQuotientDominant G :=
  ⟨1024, fun _ _ _ hN hodd ↦ isQuotientDominant_of_odd_card_ge hN hodd⟩

/-- Sequential quotient dominance for odd-order groups: for any sequence of finite odd-order groups
`G_k` with `|G_k| → ∞`, `G_k` is eventually quotient-dominant. -/
theorem isQuotientDominant_eventually_of_odd_card {G : ℕ → Type u}
    [∀ k, Group (G k)] [∀ k, Fintype (G k)]
    (hcard : Filter.Tendsto (fun k ↦ Fintype.card (G k)) Filter.atTop Filter.atTop)
    (hodd : ∀ k, Odd (Fintype.card (G k))) : ∀ᶠ k in Filter.atTop, IsQuotientDominant (G k) := by
  refine (mptq_asymptotic_criteria hcard).2 (Asymptotics.isLittleO_iff.mpr fun c hc ↦
    Filter.Eventually.of_forall fun k ↦ ?_)
  rw [involutionCount_eq_zero_of_odd_card (hodd k)]
  simp only [Nat.cast_zero, zero_mul, norm_zero]; exact mul_nonneg hc.le (norm_nonneg _)

end OddOrderGroups

/-! ### 4. Finite abelian groups -/

section AbelianGroups

private lemma sq_eq_one_iff_eq_one_or_orderOf_eq_two {G : Type*} [Group G] (x : G) :
    x ^ 2 = 1 ↔ x = 1 ∨ orderOf x = 2 := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_iff_pow_eq_one.mpr hx) with h1 | h2
    exacts [.inl (orderOf_eq_one_iff.mp h1), .inr h2]
  · rintro (rfl | h2); exacts [one_pow 2, h2 ▸ pow_orderOf_eq_one x]

private lemma squareRootCount_one_eq {G : Type*} [Group G] [Fintype G] :
    squareRootCount G 1 = involutionCount G + 1 := by
  classical
  rw [squareRootCount_def, involutionCount_def]
  have hfilt : (Finset.univ.filter fun x : G ↦ x ^ 2 = 1) =
      insert (1 : G) (Finset.univ.filter fun x : G ↦ orderOf x = 2) := by
    ext x; simp [sq_eq_one_iff_eq_one_or_orderOf_eq_two]
  rw [hfilt, Finset.card_insert_of_notMem (by simp), add_comm]

private lemma squareRootCount_of_commGroup {H : Type*} [CommGroup H] [Fintype H] (g : H) :
    (g ∈ Set.range (fun h : H ↦ h ^ 2) → squareRootCount H g = involutionCount H + 1) ∧
      (g ∉ Set.range (fun h : H ↦ h ^ 2) → squareRootCount H g = 0) := by
  classical
  refine ⟨?_, fun hnot ↦ by
    rw [squareRootCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun x _ hx ↦ hnot ⟨x, hx⟩⟩
  rintro ⟨x₀, rfl⟩
  rw [← squareRootCount_one_eq, squareRootCount_def, squareRootCount_def]
  refine Finset.card_bij (fun x _ ↦ x * x₀⁻¹) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ mul_right_cancel h) (fun y hy ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [mul_pow, inv_pow, hx, mul_inv_cancel]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact ⟨y * x₀, by rw [mul_pow, hy, one_mul], mul_inv_cancel_right y x₀⟩

/-- First-isomorphism-theorem order identity for the squaring map `h ↦ h ^ 2` on a finite
commutative group: `Fintype.card H = |{h ^ 2 : h ∈ H}| * (involutionCount H + 1)`. -/
theorem card_eq_card_range_sq_mul_involutionCount_add_one (H : Type*) [CommGroup H] [Fintype H] :
    Fintype.card H = Nat.card (Set.range (fun h : H ↦ h ^ 2)) * (involutionCount H + 1) := by
  classical
  let sqHom : H →* H := powMonoidHom 2
  have hker_card : Nat.card sqHom.ker = involutionCount H + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← squareRootCount_one_eq,
      squareRootCount_def]; rfl
  have hquot_card : sqHom.ker.index = Nat.card (Set.range (fun h : H ↦ h ^ 2)) := by
    rw [sqHom.ker.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv]
    rfl
  rw [← Nat.card_eq_fintype_card, ← sqHom.ker.index_mul_card, hquot_card, hker_card]

/-- Exact formula for the product forbiddance sum of a finite commutative group `H` in terms of
`m := |{h ^ 2 : h ∈ H}|` and `T := involutionCount H`. -/
theorem forbProdSum_eq_of_commGroup (H : Type*) [CommGroup H] [Fintype H] :
    let m := Nat.card (Set.range (fun h : H ↦ h ^ 2))
    forbProdSum H =
      ((Fintype.card H : ℝ) - (m : ℝ)) * (Real.sqrt 3) ^ Fintype.card H +
        (m : ℝ) * (Real.sqrt 3) ^ (Fintype.card H - (involutionCount H + 1)) ∧
    forbProdSum H =
      (m : ℝ) * (involutionCount H : ℝ) * (Real.sqrt 3) ^ Fintype.card H +
        (m : ℝ) * (Real.sqrt 3) ^ (Fintype.card H - (involutionCount H + 1)) := by
  classical
  intro m
  have hcent : ∀ g : H, g ∈ Subgroup.center H := fun g ↦ Subgroup.mem_center_iff.mpr (mul_comm · g)
  have hsum := sum_forbProdDigraph_merrifieldSimmonsIndex_eq_center_add H
  rw [← forbProdSum_def] at hsum
  have hnoncent_zero : ∑ g ∈ Finset.univ.filter (· ∉ Subgroup.center H),
      ((forbProdDigraph H g).merrifieldSimmonsIndex : ℝ) = 0 :=
    Finset.sum_eq_zero fun g hg ↦ False.elim ((Finset.mem_filter.mp hg).2 (hcent g))
  have hcent_univ : Finset.univ.filter (· ∈ Subgroup.center H) = (Finset.univ : Finset H) := by
    ext g; simp [hcent g]
  rw [hnoncent_zero, add_zero, hcent_univ] at hsum
  let Sq := (Finset.univ : Finset H).filter (fun g ↦ g ∈ Set.range (fun h : H ↦ h ^ 2))
  let NonSq := (Finset.univ : Finset H).filter (fun g ↦ g ∉ Set.range (fun h : H ↦ h ^ 2))
  have hSq_card : Sq.card = m := by
    dsimp only [m, Sq]; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hm_le : m ≤ Fintype.card H := by
    rw [← hSq_card, ← Finset.card_univ]; exact Finset.card_filter_le _ _
  have hNonSq_card : NonSq.card = Fintype.card H - m := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset H))
      (p := fun g : H ↦ g ∈ Set.range (fun h : H ↦ h ^ 2))
    rw [Finset.card_univ, hSq_card] at hpart
    change m + NonSq.card = Fintype.card H at hpart; omega
  have hsplit : ∑ g : H, (Real.sqrt 3) ^ (Fintype.card H - squareRootCount H g) =
      ∑ g ∈ NonSq, (Real.sqrt 3) ^ (Fintype.card H - squareRootCount H g) +
        ∑ g ∈ Sq, (Real.sqrt 3) ^ (Fintype.card H - squareRootCount H g) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun g : H ↦ g ∈ Set.range (fun h : H ↦ h ^ 2))
      (fun g ↦ (Real.sqrt 3) ^ (Fintype.card H - squareRootCount H g))).symm
  have hSq_sum : ∑ g ∈ Sq, (Real.sqrt 3) ^ (Fintype.card H - squareRootCount H g) =
      (m : ℝ) * (Real.sqrt 3) ^ (Fintype.card H - (involutionCount H + 1)) := by
    rw [Finset.sum_congr rfl fun g hg ↦ by
      rw [(squareRootCount_of_commGroup g).1 (Finset.mem_filter.mp hg).2],
      Finset.sum_const, nsmul_eq_mul, hSq_card]
  have hNonSq_sum : ∑ g ∈ NonSq, (Real.sqrt 3) ^ (Fintype.card H - squareRootCount H g) =
      ((Fintype.card H : ℝ) - (m : ℝ)) * (Real.sqrt 3) ^ Fintype.card H := by
    rw [Finset.sum_congr rfl fun g hg ↦ by
      rw [(squareRootCount_of_commGroup g).2 (Finset.mem_filter.mp hg).2, Nat.sub_zero],
      Finset.sum_const, nsmul_eq_mul, hNonSq_card, Nat.cast_sub hm_le]
  have h1 : forbProdSum H =
      ((Fintype.card H : ℝ) - (m : ℝ)) * (Real.sqrt 3) ^ Fintype.card H +
        (m : ℝ) * (Real.sqrt 3) ^ (Fintype.card H - (involutionCount H + 1)) := by
    rw [hsum, hsplit, hNonSq_sum, hSq_sum]
  have hN_eq : (Fintype.card H : ℝ) = (m : ℝ) * ((involutionCount H : ℝ) + 1) := by
    have hnat := card_eq_card_range_sq_mul_involutionCount_add_one H
    dsimp only [m]; exact_mod_cast hnat
  exact ⟨h1, by rw [h1, hN_eq]; ring⟩

/-- Upper bound on `forbQuotSum`: `Q(G) ≤ T * √3 ^ |G| + (|G| - T) * 7 ^ (|G| / 4)`. -/
theorem forbQuotSum_le_involutionCount_add (G : Type*) [Group G] [Fintype G] :
    forbQuotSum G ≤
      (involutionCount G : ℝ) * (Real.sqrt 3) ^ Fintype.card G +
        ((Fintype.card G : ℝ) - (involutionCount G : ℝ)) *
          (7 : ℝ) ^ ((Fintype.card G : ℝ) / 4) := by
  rw [forbQuotSum_def]; exact (sum_forbQuotDigraph_merrifieldSimmonsIndex_bounds G).2

/-- Sharp double-forbiddance sum upper bound for finite commutative groups:
`PP(H) + QQ(H) ≤ |H| * (|H| - 1) * (19 ^ (|H| / 6) + 7 ^ (|H| / 4))`. -/
theorem forbPPSum_add_forbQQSum_le_of_commGroup (H : Type*) [CommGroup H] [Fintype H] :
    forbPPSum H + forbQQSum H ≤
      (Fintype.card H : ℝ) * ((Fintype.card H : ℝ) - 1) *
        ((19 : ℝ) ^ ((Fintype.card H : ℝ) / 6) + (7 : ℝ) ^ ((Fintype.card H : ℝ) / 4)) := by
  have hoff_card : ((Finset.univ : Finset H).offDiag.card : ℝ) =
      (Fintype.card H : ℝ) * ((Fintype.card H : ℝ) - 1) := by
    have h1 : 1 ≤ Fintype.card H := Fintype.card_pos
    have hnat : (Finset.univ : Finset H).offDiag.card = Fintype.card H * (Fintype.card H - 1) := by
      rw [Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_left_distrib, mul_one]
    rw [hnat, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one]
  have hPP : forbPPSum H ≤
      (Fintype.card H : ℝ) * ((Fintype.card H : ℝ) - 1) *
        (7 : ℝ) ^ ((Fintype.card H : ℝ) / 4) := by
    rw [forbPPSum_def]
    refine (Finset.sum_le_sum fun p hp ↦
      forbPPDigraph_merrifieldSimmonsIndex_le_of_commGroup (Finset.mem_offDiag.mp hp).2.2).trans_eq
        ?_
    rw [Finset.sum_const, nsmul_eq_mul, hoff_card]
  have hQQ : forbQQSum H ≤
      (Fintype.card H : ℝ) * ((Fintype.card H : ℝ) - 1) *
        (19 : ℝ) ^ ((Fintype.card H : ℝ) / 6) := by
    rw [forbQQSum_def]
    refine (Finset.sum_le_sum fun p hp ↦
      forbQQDigraph_merrifieldSimmonsIndex_le (Finset.mem_offDiag.mp hp).2.2).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, hoff_card]
  linarith

private lemma seven_rpow_div_sqrt_three_pow (N : ℕ) :
    (7 : ℝ) ^ ((N : ℝ) / 4) / (Real.sqrt 3) ^ N = (7 / 9 : ℝ) ^ ((N : ℝ) / 4) := by
  have h9 : (Real.sqrt 3) ^ N = (9 : ℝ) ^ ((N : ℝ) / 4) := by
    rw [sqrt_three_pow_eq_rpow, show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]; congr 1; ring
  rw [h9, ← Real.div_rpow (by norm_num) (by norm_num)]

private lemma nineteen_rpow_div_sqrt_three_pow (N : ℕ) :
    (19 : ℝ) ^ ((N : ℝ) / 6) / (Real.sqrt 3) ^ N = (19 / 27 : ℝ) ^ ((N : ℝ) / 6) := by
  have h27 : (Real.sqrt 3) ^ N = (27 : ℝ) ^ ((N : ℝ) / 6) := by
    rw [sqrt_three_pow_eq_rpow, show (27 : ℝ) = (3 : ℝ) ^ (3 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]; congr 1; ring
  rw [h27, ← Real.div_rpow (by norm_num) (by norm_num)]

private lemma rpow_seven_ninths_171_lt :
    (7 / 9 : ℝ) ^ ((171 : ℝ) / 4) < 22 / 10 ^ 6 := by
  refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
  rw [← Real.rpow_natCast ((7 / 9 : ℝ) ^ ((171 : ℝ) / 4)) 4, ← Real.rpow_mul (by norm_num),
    show ((171 : ℝ) / 4) * (4 : ℕ) = (171 : ℕ) by push_cast; ring, Real.rpow_natCast]
  norm_num

private lemma rpow_nineteen_twentysevenths_171_lt :
    (19 / 27 : ℝ) ^ ((171 : ℝ) / 6) < 45 / 10 ^ 6 := by
  refine lt_of_pow_lt_pow_left₀ 6 (by norm_num) ?_
  rw [← Real.rpow_natCast ((19 / 27 : ℝ) ^ ((171 : ℝ) / 6)) 6, ← Real.rpow_mul (by norm_num),
    show ((171 : ℝ) / 6) * (6 : ℕ) = (171 : ℕ) by push_cast; ring, Real.rpow_natCast]
  norm_num

private lemma abelian_u_v_antitone_of_ge_18 {N₁ N₂ : ℕ} (h18 : 18 ≤ N₁) (hle : N₁ ≤ N₂) :
    (7 / 9 : ℝ) ^ ((N₂ : ℝ) / 4) ≤ (7 / 9 : ℝ) ^ ((N₁ : ℝ) / 4) ∧
      ((N₂ : ℝ) - 1) * ((19 / 27 : ℝ) ^ ((N₂ : ℝ) / 6) + (7 / 9 : ℝ) ^ ((N₂ : ℝ) / 4)) ≤
        ((N₁ : ℝ) - 1) * ((19 / 27 : ℝ) ^ ((N₁ : ℝ) / 6) + (7 / 9 : ℝ) ^ ((N₁ : ℝ) / 4)) := by
  have hu : (7 / 9 : ℝ) ^ ((N₂ : ℝ) / 4) ≤ (7 / 9 : ℝ) ^ ((N₁ : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (by have : (N₁ : ℝ) ≤ (N₂ : ℝ) := by { exact_mod_cast hle }; linarith)
  refine ⟨hu, ?_⟩
  have hr19 : (19 / 27 : ℝ) ^ ((1 : ℝ) / 6) ≤ 17 / 18 := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by decide) (by norm_num) ?_
    rw [← Real.rpow_natCast ((19 / 27 : ℝ) ^ ((1 : ℝ) / 6)) 6, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hr7 : (7 / 9 : ℝ) ^ ((1 : ℝ) / 4) ≤ 17 / 18 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by decide) (by norm_num) ?_
    rw [← Real.rpow_natCast ((7 / 9 : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul (by norm_num)]
    norm_num
  refine Nat.le_induction le_rfl (fun k hk ih ↦ ?_) N₂ hle
  have hk_r : (18 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (h18.trans hk)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hrat : (17 : ℝ) / 18 ≤ ((k : ℝ) - 1) / (k : ℝ) := by
    have hid : ((k : ℝ) - 1) / (k : ℝ) = 1 - 1 / (k : ℝ) := by rw [sub_div, div_self hk_pos.ne']
    have hinv : 1 / (k : ℝ) ≤ 1 / 18 := one_div_le_one_div_of_le (by norm_num) hk_r
    linarith
  have hk_19 : (k : ℝ) * (19 / 27 : ℝ) ^ ((1 : ℝ) / 6) ≤ (k : ℝ) - 1 := by
    rw [mul_comm]; exact (le_div_iff₀ hk_pos).mp (hr19.trans hrat)
  have hk_7 : (k : ℝ) * (7 / 9 : ℝ) ^ ((1 : ℝ) / 4) ≤ (k : ℝ) - 1 := by
    rw [mul_comm]; exact (le_div_iff₀ hk_pos).mp (hr7.trans hrat)
  have hterm1 : (k : ℝ) * (19 / 27 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 6) ≤
      ((k : ℝ) - 1) * (19 / 27 : ℝ) ^ ((k : ℝ) / 6) := by
    rw [show ((k + 1 : ℕ) : ℝ) / 6 = (k : ℝ) / 6 + (1 : ℝ) / 6 by push_cast; ring,
      Real.rpow_add (by norm_num), mul_comm ((19 / 27 : ℝ) ^ ((k : ℝ) / 6)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hk_19 (by positivity)
  have hterm2 : (k : ℝ) * (7 / 9 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 4) ≤
      ((k : ℝ) - 1) * (7 / 9 : ℝ) ^ ((k : ℝ) / 4) := by
    rw [show ((k + 1 : ℕ) : ℝ) / 4 = (k : ℝ) / 4 + (1 : ℝ) / 4 by push_cast; ring,
      Real.rpow_add (by norm_num), mul_comm ((7 / 9 : ℝ) ^ ((k : ℝ) / 4)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hk_7 (by positivity)
  refine (?_ : (((k + 1 : ℕ) : ℝ) - 1) * _ ≤ _).trans ih
  rw [show ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) by push_cast; ring]; linarith

/-- First-moment sign inequality (`Q < P`, i.e. `M_1(H) < 0`) for finite commutative groups with
`|{h ^ 2 : h ∈ H}| ≥ 6` and `|H| ≥ 171`, via `5 * T + 6 * 3 ^ (-(T + 1) / 2) ≥ 3` and
`N * (7 / 9) ^ (N / 4) < 3`. -/
theorem forbQuotSum_lt_forbProdSum_of_six_le_card_range_sq {H : Type*} [CommGroup H] [Fintype H]
    (hm : 6 ≤ Nat.card (Set.range (fun h : H ↦ h ^ 2)))
    (hN : 171 ≤ Fintype.card H) :
    forbQuotSum H < forbProdSum H := by
  let N := Fintype.card H; let T := involutionCount H
  let m := Nat.card (Set.range (fun h : H ↦ h ^ 2))
  have hm_r : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hP := (forbProdSum_eq_of_commGroup H).2
  have hQ := forbQuotSum_le_involutionCount_add H
  change forbProdSum H =
      (m : ℝ) * (T : ℝ) * (Real.sqrt 3) ^ N + (m : ℝ) * (Real.sqrt 3) ^ (N - (T + 1)) at hP
  change forbQuotSum H ≤
      (T : ℝ) * (Real.sqrt 3) ^ N + ((N : ℝ) - (T : ℝ)) * (7 : ℝ) ^ ((N : ℝ) / 4) at hQ
  have hT1_le_N : T + 1 ≤ N := by
    have hcard := card_eq_card_range_sq_mul_involutionCount_add_one H
    change N = m * (T + 1) at hcard
    exact (one_mul (T + 1)).symm.trans_le ((Nat.mul_le_mul_right _ (by omega)).trans_eq hcard.symm)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrtN_pos : 0 < (Real.sqrt 3) ^ N := pow_pos hsqrt_pos N
  have hpow_sub : (Real.sqrt 3) ^ (N - (T + 1)) = (Real.sqrt 3) ^ N / (Real.sqrt 3) ^ (T + 1) := by
    conv_rhs => rw [← Nat.sub_add_cancel hT1_le_N, pow_add,
      mul_div_cancel_right₀ _ (pow_pos hsqrt_pos (T + 1)).ne']
  have h5T_ge_3 : (3 : ℝ) ≤ 5 * (T : ℝ) + 6 / (Real.sqrt 3) ^ (T + 1) := by
    rcases Nat.eq_zero_or_pos T with hT0 | hTpos
    · rw [hT0]; simp only [Nat.cast_zero, mul_zero, zero_add, pow_one]; rw [le_div_iff₀ hsqrt_pos]
      refine le_of_pow_le_pow_left₀ (n := 2) (by decide) (by norm_num) ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    · have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hTpos
      have : 0 ≤ 6 / (Real.sqrt 3) ^ (T + 1) := by positivity
      linarith
  have hP_gap : 3 * (Real.sqrt 3) ^ N ≤ forbProdSum H - (T : ℝ) * (Real.sqrt 3) ^ N := by
    rw [hP, hpow_sub]
    have hm_div : 6 / (Real.sqrt 3) ^ (T + 1) ≤ (m : ℝ) / (Real.sqrt 3) ^ (T + 1) :=
      div_le_div_of_nonneg_right hm_r (by positivity)
    have hmT : 5 * (T : ℝ) ≤ ((m : ℝ) - 1) * (T : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg T)
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith : (3 : ℝ) ≤ ((m : ℝ) - 1) * (T : ℝ) + (m : ℝ) / (Real.sqrt 3) ^ (T + 1))
      hsqrtN_pos.le
    exact hmul.trans_eq (by ring)
  have hN79_lt_3 : (N : ℝ) * (7 / 9 : ℝ) ^ ((N : ℝ) / 4) < 3 := by
    have hmono := (abelian_u_v_antitone_of_ge_18 (by decide : 18 ≤ 171) hN).2
    have h1 : ((N : ℝ) - 1) * (7 / 9 : ℝ) ^ ((N : ℝ) / 4) ≤
        ((171 : ℝ) - 1) * ((19 / 27 : ℝ) ^ ((171 : ℝ) / 6) + (7 / 9 : ℝ) ^ ((171 : ℝ) / 4)) := by
      have hN171 : (171 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hnn : 0 ≤ ((N : ℝ) - 1) * (19 / 27 : ℝ) ^ ((N : ℝ) / 6) :=
        mul_nonneg (by linarith) (by positivity)
      dsimp only [N] at hnn ⊢; linarith
    have h2 := (abelian_u_v_antitone_of_ge_18 (by decide : 18 ≤ 171) hN).1
    have h45 := rpow_nineteen_twentysevenths_171_lt; have h22 := rpow_seven_ninths_171_lt; linarith
  have hQ_gap : forbQuotSum H - (T : ℝ) * (Real.sqrt 3) ^ N < 3 * (Real.sqrt 3) ^ N := by
    have h7_eq : (7 : ℝ) ^ ((N : ℝ) / 4) = (7 / 9 : ℝ) ^ ((N : ℝ) / 4) * (Real.sqrt 3) ^ N := by
      rw [← seven_rpow_div_sqrt_three_pow N, div_mul_cancel₀ _ hsqrtN_pos.ne']
    calc
      forbQuotSum H - (T : ℝ) * (Real.sqrt 3) ^ N
        ≤ (N : ℝ) * (7 : ℝ) ^ ((N : ℝ) / 4) :=
          (by linarith : _ ≤ ((N : ℝ) - (T : ℝ)) * _).trans
            (mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg T)) (by positivity))
      _ = ((N : ℝ) * (7 / 9 : ℝ) ^ ((N : ℝ) / 4)) * (Real.sqrt 3) ^ N := by rw [h7_eq, mul_assoc]
      _ < 3 * (Real.sqrt 3) ^ N := mul_lt_mul_of_pos_right hN79_lt_3 hsqrtN_pos
  linarith

/-- Positivity of the explicit abelian `(u, v)` criterion bound for all `N ≥ 171`. -/
theorem abelian_uvCriterionPoly_pos_of_ge_171 {N : ℕ} (hN : 171 ≤ N) :
    0 < uvCriterionPoly
      ((1 : ℝ) / 6 + 2 * (7 / 9 : ℝ) ^ ((N : ℝ) / 4))
      (2 * ((N : ℝ) - 1) *
        ((19 / 27 : ℝ) ^ ((N : ℝ) / 6) + (7 / 9 : ℝ) ^ ((N : ℝ) / 4))) := by
  set uN : ℝ := (1 : ℝ) / 6 + 2 * (7 / 9 : ℝ) ^ ((N : ℝ) / 4)
  set vN : ℝ := 2 * ((N : ℝ) - 1) *
    ((19 / 27 : ℝ) ^ ((N : ℝ) / 6) + (7 / 9 : ℝ) ^ ((N : ℝ) / 4))
  set u0 : ℝ := (1 : ℝ) / 6 + 2 * (22 / 10 ^ 6 : ℝ)
  set v0 : ℝ := 2 * (170 : ℝ) * ((45 / 10 ^ 6 : ℝ) + (22 / 10 ^ 6 : ℝ))
  obtain ⟨hu_dec, hv_dec⟩ := abelian_u_v_antitone_of_ge_18 (by decide : 18 ≤ 171) hN
  have h22 := rpow_seven_ninths_171_lt; have h45 := rpow_nineteen_twentysevenths_171_lt
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : (171 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hvN_nn : 0 ≤ vN := by dsimp only [vN]; exact mul_nonneg (by linarith) (by positivity)
  have hf0_pos : 0 < uvCriterionPoly u0 v0 := by rw [uvCriterionPoly_def]; dsimp [u0, v0]; norm_num
  exact hf0_pos.trans_le (uvCriterionPoly_antitone (by dsimp [uN]; positivity)
    (by dsimp [uN, u0]; linarith) (by dsimp [u0]; norm_num) hvN_nn (by dsimp [vN, v0]; linarith))

private lemma abelian_uv_bounds_of_commGroup {H : Type*} [CommGroup H] [Fintype H]
    (hm : 6 ≤ Nat.card (Set.range (fun h : H ↦ h ^ 2))) (hN : 171 ≤ Fintype.card H) :
    forbQuotSum H / forbProdSum H ≤
      (1 : ℝ) / 6 + 2 * (7 / 9 : ℝ) ^ ((Fintype.card H : ℝ) / 4) ∧
    (forbPPSum H + forbQQSum H) / forbProdSum H ≤
      2 * ((Fintype.card H : ℝ) - 1) *
        ((19 / 27 : ℝ) ^ ((Fintype.card H : ℝ) / 6) +
          (7 / 9 : ℝ) ^ ((Fintype.card H : ℝ) / 4)) := by
  let N := Fintype.card H; let T := involutionCount H
  let m := Nat.card (Set.range (fun h : H ↦ h ^ 2))
  have hP_pos : 0 < forbProdSum H := forbProdSum_pos H
  have hP_eq : forbProdSum H =
      (m : ℝ) * (T : ℝ) * (Real.sqrt 3) ^ N + (m : ℝ) * (Real.sqrt 3) ^ (N - (T + 1)) :=
    (forbProdSum_eq_of_commGroup H).2
  have hQ_le : forbQuotSum H ≤
      (T : ℝ) * (Real.sqrt 3) ^ N + ((N : ℝ) - (T : ℝ)) * (7 : ℝ) ^ ((N : ℝ) / 4) :=
    forbQuotSum_le_involutionCount_add H
  have hPPQQ_le : forbPPSum H + forbQQSum H ≤
      (N : ℝ) * ((N : ℝ) - 1) * ((19 : ℝ) ^ ((N : ℝ) / 6) + (7 : ℝ) ^ ((N : ℝ) / 4)) :=
    forbPPSum_add_forbQQSum_le_of_commGroup H
  set uN : ℝ := (1 : ℝ) / 6 + 2 * (7 / 9 : ℝ) ^ ((N : ℝ) / 4)
  set vN : ℝ := 2 * ((N : ℝ) - 1) *
    ((19 / 27 : ℝ) ^ ((N : ℝ) / 6) + (7 / 9 : ℝ) ^ ((N : ℝ) / 4))
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrtN_pos : 0 < (Real.sqrt 3) ^ N := pow_pos hsqrt_pos N
  have hsqrt_le2 : Real.sqrt 3 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hN_card : N = m * (T + 1) := card_eq_card_range_sq_mul_involutionCount_add_one H
  have hN171 : (171 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1_nn : 0 ≤ (N : ℝ) - 1 := by linarith
  rcases Nat.eq_zero_or_pos T with hT0 | hTpos
  · have hm_eq_N : m = N := by have hc := hN_card; rw [hT0, zero_add, mul_one] at hc; exact hc.symm
    have hpow_N1 : (Real.sqrt 3) ^ (N - 1) = (Real.sqrt 3) ^ N / Real.sqrt 3 := by
      conv_rhs => rw [show N = (N - 1) + 1 by dsimp only [N]; omega, pow_add, pow_one,
        mul_div_cancel_right₀ _ hsqrt_pos.ne']
    have hP_T0 : forbProdSum H = (N : ℝ) * ((Real.sqrt 3) ^ N / Real.sqrt 3) := by
      rw [hP_eq, hT0, hm_eq_N]; simp [hpow_N1]
    refine ⟨?_, ?_⟩
    · calc
        forbQuotSum H / forbProdSum H
          ≤ ((N : ℝ) * (7 : ℝ) ^ ((N : ℝ) / 4)) / forbProdSum H :=
            div_le_div_of_nonneg_right (by simpa [hT0] using hQ_le) hP_pos.le
        _ = Real.sqrt 3 * (7 / 9 : ℝ) ^ ((N : ℝ) / 4) := by
            rw [hP_T0, ← seven_rpow_div_sqrt_three_pow]
            field_simp [hN_pos.ne', hsqrtN_pos.ne', hsqrt_pos.ne']
        _ ≤ 2 * (7 / 9 : ℝ) ^ ((N : ℝ) / 4) := mul_le_mul_of_nonneg_right hsqrt_le2 (by positivity)
        _ ≤ uN := by dsimp only [uN]; linarith
    · calc
        (forbPPSum H + forbQQSum H) / forbProdSum H
          ≤ ((N : ℝ) * ((N : ℝ) - 1) *
              ((19 : ℝ) ^ ((N : ℝ) / 6) + (7 : ℝ) ^ ((N : ℝ) / 4))) / forbProdSum H :=
            div_le_div_of_nonneg_right hPPQQ_le hP_pos.le
        _ = Real.sqrt 3 * ((N : ℝ) - 1) *
              ((19 / 27 : ℝ) ^ ((N : ℝ) / 6) + (7 / 9 : ℝ) ^ ((N : ℝ) / 4)) := by
            rw [hP_T0, ← nineteen_rpow_div_sqrt_three_pow, ← seven_rpow_div_sqrt_three_pow]
            field_simp [hN_pos.ne', hsqrtN_pos.ne', hsqrt_pos.ne']
        _ ≤ vN := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsqrt_le2 hN1_nn) (by positivity)
  · have hm_r : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hT_r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hTpos
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
    have hP_low : (m : ℝ) * (T : ℝ) * (Real.sqrt 3) ^ N ≤ forbProdSum H := by
      rw [hP_eq]; exact le_add_of_nonneg_right (by positivity)
    have hmT_sqrt_pos : 0 < (m : ℝ) * (T : ℝ) * (Real.sqrt 3) ^ N := by positivity
    have hN_div_mT : (N : ℝ) / ((m : ℝ) * (T : ℝ)) ≤ 2 := by
      have hN_r : (N : ℝ) = (m : ℝ) * ((T : ℝ) + 1) := by exact_mod_cast hN_card
      rw [hN_r, mul_div_mul_left _ _ hm_pos.ne', div_le_iff₀ hT_pos]; linarith
    have hNT_div_mT : ((N : ℝ) - (T : ℝ)) / ((m : ℝ) * (T : ℝ)) ≤ 2 :=
      (div_le_div_of_nonneg_right (sub_le_self _ hT_pos.le) (by positivity)).trans hN_div_mT
    have hNT_nn : 0 ≤ (N : ℝ) - (T : ℝ) := by
      have : (T : ℝ) ≤ (N : ℝ) := by exact_mod_cast (involutionCount_lt_card H).le
      linarith
    have hQ_up_nn : 0 ≤ (T : ℝ) * (Real.sqrt 3) ^ N +
        ((N : ℝ) - (T : ℝ)) * (7 : ℝ) ^ ((N : ℝ) / 4) :=
      add_nonneg (by positivity) (mul_nonneg hNT_nn (by positivity))
    have hPPQQ_up_nn : 0 ≤ (N : ℝ) * ((N : ℝ) - 1) *
        ((19 : ℝ) ^ ((N : ℝ) / 6) + (7 : ℝ) ^ ((N : ℝ) / 4)) :=
      mul_nonneg (mul_nonneg hN_pos.le hN1_nn) (by positivity)
    refine ⟨?_, ?_⟩
    · calc
        forbQuotSum H / forbProdSum H
          ≤ ((T : ℝ) * (Real.sqrt 3) ^ N + ((N : ℝ) - (T : ℝ)) * (7 : ℝ) ^ ((N : ℝ) / 4)) /
              ((m : ℝ) * (T : ℝ) * (Real.sqrt 3) ^ N) :=
            div_le_div₀ hQ_up_nn hQ_le hmT_sqrt_pos hP_low
        _ = 1 / (m : ℝ) + (((N : ℝ) - (T : ℝ)) / ((m : ℝ) * (T : ℝ))) *
              (7 / 9 : ℝ) ^ ((N : ℝ) / 4) := by
            rw [← seven_rpow_div_sqrt_three_pow, add_div]; congr 1
            · field_simp [hm_pos.ne', hT_pos.ne', hsqrtN_pos.ne']
            · rw [mul_div_mul_comm]
        _ ≤ uN := add_le_add (one_div_le_one_div_of_le (by norm_num) hm_r)
            (mul_le_mul_of_nonneg_right hNT_div_mT (by positivity))
    · calc
        (forbPPSum H + forbQQSum H) / forbProdSum H
          ≤ ((N : ℝ) * ((N : ℝ) - 1) *
              ((19 : ℝ) ^ ((N : ℝ) / 6) + (7 : ℝ) ^ ((N : ℝ) / 4))) /
            ((m : ℝ) * (T : ℝ) * (Real.sqrt 3) ^ N) :=
            div_le_div₀ hPPQQ_up_nn hPPQQ_le hmT_sqrt_pos hP_low
        _ = ((N : ℝ) / ((m : ℝ) * (T : ℝ))) * ((N : ℝ) - 1) *
              ((19 / 27 : ℝ) ^ ((N : ℝ) / 6) + (7 / 9 : ℝ) ^ ((N : ℝ) / 4)) := by
            rw [← nineteen_rpow_div_sqrt_three_pow, ← seven_rpow_div_sqrt_three_pow, ← add_div]
            field_simp [hm_pos.ne', hT_pos.ne', hsqrtN_pos.ne']
        _ ≤ vN := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hN_div_mT hN1_nn) (by positivity)

/-- Multiplicative abelian quotient-dominance theorem: every finite commutative group `H` with
`|{h ^ 2 : h ∈ H}| ≥ 6` and `|H| ≥ 171` is quotient-dominant. -/
theorem isQuotientDominant_of_six_le_card_range_sq {H : Type*} [CommGroup H] [Fintype H]
    (hm : 6 ≤ Nat.card (Set.range (fun h : H ↦ h ^ 2))) (hN : 171 ≤ Fintype.card H) :
    IsQuotientDominant H := by
  have hQP := forbQuotSum_lt_forbProdSum_of_six_le_card_range_sq hm hN
  have hP_pos : 0 < forbProdSum H := forbProdSum_pos H
  obtain ⟨hu, hv⟩ := abelian_uv_bounds_of_commGroup hm hN
  have huN_lt3 : (1 : ℝ) / 6 + 2 * (7 / 9 : ℝ) ^ ((Fintype.card H : ℝ) / 4) < 3 := by
    have := (abelian_u_v_antitone_of_ge_18 (by decide : 18 ≤ 171) hN).1
    have := rpow_seven_ninths_171_lt; linarith
  refine isQuotientDominant_of_uvCriterion hQP ?_
  rw [min_eq_right hQP.le, max_eq_left hQP.le]
  exact (abelian_uvCriterionPoly_pos_of_ge_171 hN).trans_le (uvCriterionPoly_antitone
    (div_nonneg (forbQuotSum_nonneg H) hP_pos.le) hu huN_lt3
    (div_nonneg (add_nonneg (forbPPSum_nonneg H) (forbQQSum_nonneg H)) hP_pos.le) hv)

end AbelianGroups



/-- **Abelian Difference-Dominance Theorem**: let `G` be a finite abelian group written additively,
and let `m := |{2 • g : g ∈ G}|`. If `m ≥ 6` and `|G| ≥ 171`, then `G` is difference-dominant
(`IsDiffDominant G`). -/
theorem isDiffDominant_of_six_le_card_two_smul {G : Type*} [AddCommGroup G] [Fintype G]
    (hm : 6 ≤ Nat.card (Set.range (fun g : G ↦ (2 : ℕ) • g))) (hN : 171 ≤ Fintype.card G) :
    IsDiffDominant G := by
  rw [isDiffDominant_iff_multiplicative]
  have herange : Nat.card (Set.range (fun h : Multiplicative G ↦ h ^ 2)) =
      Nat.card (Set.range (fun g : G ↦ (2 : ℕ) • g)) := by
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨Multiplicative.toAdd x.1, ?_⟩
        invFun := fun y ↦ ⟨Multiplicative.ofAdd y.1, ?_⟩
        left_inv := fun x ↦ Subtype.ext (ofAdd_toAdd x.1)
        right_inv := fun y ↦ Subtype.ext (toAdd_ofAdd y.1) }
    · obtain ⟨h, hh⟩ := x.2; exact ⟨Multiplicative.toAdd h, by dsimp only; rw [← hh, toAdd_pow]⟩
    · obtain ⟨g, hg⟩ := y.2; exact ⟨Multiplicative.ofAdd g, by dsimp only; rw [← hg, ofAdd_nsmul]⟩
  exact isQuotientDominant_of_six_le_card_range_sq
    (by rwa [herange]) (by rwa [Fintype.card_multiplicative])

/-- Variant of `isDiffDominant_of_six_le_card_two_smul` phrased via `{g + g : g ∈ G}`: if
`6 ≤ |{g + g : g ∈ G}|` and `171 ≤ |G|`, then `G` is difference-dominant. -/
theorem isDiffDominant_of_six_le_card_add_self {G : Type*} [AddCommGroup G] [Fintype G]
    (hm : 6 ≤ Nat.card (Set.range (fun g : G ↦ g + g))) (hN : 171 ≤ Fintype.card G) :
    IsDiffDominant G :=
  isDiffDominant_of_six_le_card_two_smul
    ((funext two_nsmul : (fun g : G ↦ (2 : ℕ) • g) = fun g : G ↦ g + g) ▸ hm) hN


/-! ### 5. Concrete witnesses across all four group families -/


section Witnesses

/-- Concrete symmetric-group witness on `Equiv.Perm (Fin 7)` (and `Equiv.Perm (Fin 6)`): `S_7` has
trivial center, at least `21` involutions, and is product-dominant. -/
theorem perm_fin_seven_isProductDominant_witness :
    centerCard (Equiv.Perm (Fin 7)) = 1 ∧ 21 ≤ involutionCount (Equiv.Perm (Fin 7)) ∧
      IsProductDominant (Equiv.Perm (Fin 6)) ∧ IsProductDominant (Equiv.Perm (Fin 7)) :=
  ⟨centerCard_perm_fin (by decide),
    (by decide : (7 : ℕ).choose 2 = 21) ▸ choose_two_le_involutionCount_perm_fin 7,
    isProductDominant_perm_fin_of_ge_six (by decide),
    isProductDominant_perm_fin_of_ge_six (by decide)⟩

/-- Every alternating group `alternatingGroup (Fin n)` with `n ≥ 5` is a non-abelian simple
group. -/
theorem isNonabelianSimple_alternatingGroup_fin {n : ℕ} (hn : 5 ≤ n) :
    Group.IsNonabelianSimple (alternatingGroup (Fin n)) := by
  have : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup (by rwa [Nat.card_fin])
  refine ⟨fun hc ↦ ?_⟩
  have hle := alternatingGroup.isMulCommutative_iff_card_le_three.mp hc
  rw [Nat.card_fin] at hle; omega

/-- Concrete non-abelian simple witness on `alternatingGroup (Fin 13)`: `A_{13}` is a non-abelian
finite simple group satisfying `max (12)! 1024 ≤ |A_{13}|`, hence is product-dominant. -/
theorem alternatingGroup_fin_13_isProductDominant_witness :
    Group.IsNonabelianSimple (alternatingGroup (Fin 13)) ∧
      max (12)! 1024 ≤ Fintype.card (alternatingGroup (Fin 13)) ∧
      IsProductDominant (alternatingGroup (Fin 13)) := by
  have : Group.IsNonabelianSimple (alternatingGroup (Fin 13)) :=
    isNonabelianSimple_alternatingGroup_fin (by decide)
  have hcard : max (12)! 1024 ≤ Fintype.card (alternatingGroup (Fin 13)) := by
    have hmul := (alternatingGroup (Fin 13)).card_mul_index
    rw [alternatingGroup.index_eq_two, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin] at hmul
    have : max (12)! 1024 * 2 ≤ (13)! := by decide
    omega
  exact ⟨inferInstance, hcard, isProductDominant_of_isNonabelianSimple_of_card_ge hcard⟩

/-- Concrete odd-order witness on `Multiplicative (ZMod 1025)`: it has odd order `1025 ≥ 1024`,
zero involutions, and is quotient-dominant. -/
theorem multiplicative_zmod_1025_isQuotientDominant_witness :
    1024 ≤ Fintype.card (Multiplicative (ZMod 1025)) ∧
      Odd (Fintype.card (Multiplicative (ZMod 1025))) ∧
      involutionCount (Multiplicative (ZMod 1025)) = 0 ∧
      IsQuotientDominant (Multiplicative (ZMod 1025)) := by
  have hcard : Fintype.card (Multiplicative (ZMod 1025)) = 1025 := by
    rw [Fintype.card_multiplicative, ZMod.card]
  have hodd : Odd (Fintype.card (Multiplicative (ZMod 1025))) := by rw [hcard]; exact ⟨512, rfl⟩
  exact ⟨by omega, hodd, involutionCount_eq_zero_of_odd_card hodd,
    isQuotientDominant_of_odd_card_ge (by omega) hodd⟩

end Witnesses

/-- Concrete abelian witness at the sharp order threshold `|G| = 171`: `ZMod 171` satisfies
`|{2 • g : g ∈ ZMod 171}| = 171 ≥ 6` and is difference-dominant. -/
theorem zmod_171_isDiffDominant_witness :
    Nat.card (Set.range (fun g : ZMod 171 ↦ (2 : ℕ) • g)) = 171 ∧
      Fintype.card (ZMod 171) = 171 ∧ IsDiffDominant (ZMod 171) := by
  obtain ⟨u, hu⟩ : IsUnit (2 : ZMod 171) := (ZMod.isUnit_iff_coprime 2 171).mpr (by decide)
  have hsurj : Set.range (fun g : ZMod 171 ↦ (2 : ℕ) • g) = Set.univ :=
    Set.eq_univ_of_forall fun y ↦ ⟨↑u⁻¹ * y, by
      dsimp only; rw [nsmul_eq_mul, Nat.cast_ofNat, ← hu, ← mul_assoc, Units.mul_inv, one_mul]⟩
  have hm : Nat.card (Set.range (fun g : ZMod 171 ↦ (2 : ℕ) • g)) = 171 := by
    rw [hsurj, Nat.card_univ, Nat.card_zmod]
  exact ⟨hm, ZMod.card 171,
    isDiffDominant_of_six_le_card_two_smul (by omega) (by rw [ZMod.card])⟩

/-- Even-order abelian witness (`T = 1 > 0`, outside the odd-order regime): `ZMod 172` satisfies
`|{2 • g : g ∈ ZMod 172}| ≥ 86 ≥ 6` and is difference-dominant. -/
theorem zmod_172_isDiffDominant_witness :
    86 ≤ Nat.card (Set.range (fun g : ZMod 172 ↦ (2 : ℕ) • g)) ∧
      Even (Fintype.card (ZMod 172)) ∧ IsDiffDominant (ZMod 172) := by
  let f : Fin 86 → Set.range (fun g : ZMod 172 ↦ (2 : ℕ) • g) :=
    fun k ↦ ⟨(2 : ℕ) • (k.1 : ZMod 172), ⟨(k.1 : ZMod 172), rfl⟩⟩
  have hfinj : Function.Injective f := fun a b hab ↦ by
    have hval := congrArg (fun z : Set.range (fun g : ZMod 172 ↦ (2 : ℕ) • g) ↦ z.1.val) hab
    have h2v : ∀ x : Fin 86, ((2 : ℕ) • (x.1 : ZMod 172)).val = 2 * x.1 := fun x ↦ by
      rw [nsmul_eq_mul, ← Nat.cast_ofNat, ← Nat.cast_mul, ZMod.val_natCast_of_lt (by omega)]
    dsimp only [f] at hval; rw [h2v a, h2v b] at hval; exact Fin.ext (by omega)
  have hm : 86 ≤ Nat.card (Set.range (fun g : ZMod 172 ↦ (2 : ℕ) • g)) := by
    have hle := Nat.card_le_card_of_injective f hfinj; rwa [Nat.card_fin] at hle
  have hcard : Fintype.card (ZMod 172) = 172 := ZMod.card 172
  exact ⟨hm, by rw [hcard]; exact ⟨86, rfl⟩,
    isDiffDominant_of_six_le_card_two_smul (by omega) (by omega)⟩

end Papers.arxiv_2610_12912
