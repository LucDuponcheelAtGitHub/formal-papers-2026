module

public import Papers.arxiv_2602_11796.SpreadLemma
public import Papers.arxiv_2602_11796.Defs

import Mathlib.Analysis.Complex.ExponentialBounds

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Inozemtsev, Andrey Kupavskii,
   "Frankl's diversity theorem for permutations", arXiv:2602.11796,
   https://arxiv.org/abs/2602.11796. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-! # Homogeneous Spread Approximation and Cross-Intersecting Cores

Formalization of the spread-approximation step in Section 3 of Inozemtsev and Kupavskii
("Frankl's diversity theorem for permutations"):

1. **Ambient `(m - 1)`-partial permutations and top-left embedding**:
   `partialPermsCard`, `card_starAt_partialPermsCard_pred`, `card_partialPermsCard_pred`,
   `isRQSpread_partialPermsCard_pred`, and `embedTopLeft`.
2. **Numeric and logarithmic estimates** for base-`1.01` logarithms under `2 ^ 1000 ≤ n`.
3. **Homogeneous spread approximation** (`homogeneous_spread_approx`, `thmapprox`), together with
   `thmapprox_literal_counterexample` refuting the literal `(t - 1)!` bound in `thmapprox`.
4. **Cross-intersection of cores** (`leminters`) and **remainder bounds** (`rem₁_card_le`,
   `rem₂_card_le`).
-/

public section

namespace Papers.arxiv_2602_11796

open scoped Finset

/-! ### 1. Ambient `(m - 1)`-Partial Permutations and Top-Left Embedding -/

section PartialPermsCard

/-- All partial permutations on `Fin m` of cardinality `s`. -/
@[nolint defsWithUnderscore]
def partialPermsCard (m s : ℕ) : Finset (Finset (Fin m × Fin m)) :=
  ((Finset.univ : Finset (Fin m × Fin m)).powersetCard s).filter fun S ↦
    (∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p.2 = q.2) ∧
      (∀ p ∈ S, ∀ q ∈ S, p.2 = q.2 → p.1 = q.1)

/-- Definitional unfolding of `partialPermsCard`. -/
theorem partialPermsCard_def (m s : ℕ) : partialPermsCard m s =
    ((Finset.univ : Finset (Fin m × Fin m)).powersetCard s).filter fun S ↦
      (∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p.2 = q.2) ∧
        (∀ p ∈ S, ∀ q ∈ S, p.2 = q.2 → p.1 = q.1) := by rfl

/-- Membership characterization for `partialPermsCard`. -/
@[simp, grind =] theorem mem_partialPermsCard {m s : ℕ} {S : Finset (Fin m × Fin m)} :
    S ∈ partialPermsCard m s ↔ #S = s ∧ IsPartialPerm m S := by
  rw [partialPermsCard_def, Finset.mem_filter, Finset.mem_powersetCard, isPartialPerm_iff]
  simp only [Finset.subset_univ, true_and]

/-- Coordinatewise top-left embedding from `Fin m × Fin m` into `Fin n × Fin n` for `m ≤ n`. -/
@[nolint defsWithUnderscore]
def embedTopLeft {m n : ℕ} (hmn : m ≤ n) : (Fin m × Fin m) ↪ (Fin n × Fin n) where
  toFun p := (Fin.castLE hmn p.1, Fin.castLE hmn p.2)
  inj' _ _ h := Prod.ext (Fin.castLE_injective hmn (congrArg Prod.fst h))
    (Fin.castLE_injective hmn (congrArg Prod.snd h))

/-- Definitional unfolding of `embedTopLeft`. -/
theorem embedTopLeft_def {m n : ℕ} (hmn : m ≤ n) :
    embedTopLeft hmn = ⟨fun p ↦ (Fin.castLE hmn p.1, Fin.castLE hmn p.2),
      fun _ _ h ↦ Prod.ext (Fin.castLE_injective hmn (congrArg Prod.fst h))
        (Fin.castLE_injective hmn (congrArg Prod.snd h))⟩ := by rfl

/-- Pointwise evaluation of `embedTopLeft`. -/
@[simp, grind =] theorem embedTopLeft_apply {m n : ℕ} (hmn : m ≤ n) (p : Fin m × Fin m) :
    embedTopLeft hmn p = (Fin.castLE hmn p.1, Fin.castLE hmn p.2) := by rfl

private lemma isPartialPerm_subset {m : ℕ} {S T : Finset (Fin m × Fin m)}
    (hST : S ⊆ T) (hT : IsPartialPerm m T) : IsPartialPerm m S := by
  rw [isPartialPerm_iff] at hT ⊢
  exact ⟨fun _ hp _ hq ↦ hT.1 _ (hST hp) _ (hST hq),
    fun _ hp _ hq ↦ hT.2 _ (hST hp) _ (hST hq)⟩

/-- Number of `(m - 1)`-partial permutations on `Fin m` extending a partial permutation `S` of
size at most `m - 1`. -/
theorem card_starAt_partialPermsCard_pred {m : ℕ} (hm : 1 ≤ m) {S : Finset (Fin m × Fin m)}
    (hS : IsPartialPerm m S) (hSm : #S ≤ m - 1) :
    #((partialPermsCard m (m - 1)).starAt S) = (m - #S) * (m - #S).factorial := by
  classical
  let D : Finset (Fin m) := S.image Prod.fst
  let U : Finset (Fin m) := Finset.univ.filter (· ∉ D)
  have hU_card : #U = m - #S := by
    rw [show U = Finset.univ \ D by ext; simp [U],
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hS.card_image_fst]
  have hcard_prod : #((permWith m S) ×ˢ U) = (m - #S) * (m - #S).factorial := by
    rw [Finset.card_product, card_permWith_eq_factorial hS, hU_card, mul_comm]
  rw [← hcard_prod]; symm
  refine Finset.card_bij (fun p _ ↦ (BooleanFunction.permGraph m p.1).erase (p.2, p.1 p.2))
    ?_ ?_ ?_
  · rintro ⟨σ, i₀⟩ hp
    obtain ⟨hσ, hi₀⟩ := Finset.mem_product.mp hp
    have hi₀D : i₀ ∉ D := (Finset.mem_filter.mp hi₀).2
    have hmem : (i₀, σ i₀) ∈ BooleanFunction.permGraph m σ :=
      BooleanFunction.mem_permGraph_iff.mpr rfl
    rw [Finset.mem_starAt, mem_partialPermsCard]
    refine ⟨⟨?_, isPartialPerm_subset (Finset.erase_subset _ _) (isPartialPerm_permGraph m σ)⟩,
      fun q hqS ↦ Finset.mem_erase.mpr ⟨fun hEq ↦ hi₀D ?_, mem_permWith.mp hσ hqS⟩⟩
    · rw [Finset.card_erase_of_mem hmem, BooleanFunction.card_permGraph]
    · have hq1 : q.1 = i₀ := congrArg Prod.fst hEq
      rw [← hq1]; exact Finset.mem_image_of_mem _ hqS
  · rintro ⟨σ₁, i₁⟩ _ ⟨σ₂, i₂⟩ _ hEq
    have hfst : ∀ (σ : Equiv.Perm (Fin m)) (i₀ : Fin m),
        ((BooleanFunction.permGraph m σ).erase (i₀, σ i₀)).image Prod.fst =
          Finset.univ.erase i₀ := fun σ i₀ ↦ by
      ext j
      simp only [Finset.mem_image, Finset.mem_erase, BooleanFunction.mem_permGraph_iff,
        Finset.mem_univ, and_true]
      refine ⟨?_, fun hj ↦ ⟨(j, σ j), ⟨fun h ↦ hj (congrArg Prod.fst h), rfl⟩, rfl⟩⟩
      rintro ⟨p, ⟨hpne, hpσ⟩, rfl⟩ hjeq
      exact hpne (Prod.ext hjeq (by rw [hjeq] at hpσ; exact hpσ.symm))
    have her : Finset.univ.erase i₁ = Finset.univ.erase i₂ := by
      rw [← hfst σ₁ i₁, ← hfst σ₂ i₂, hEq]
    have hi : i₁ = i₂ := by_contra fun hne ↦ by
      have hm1 : i₁ ∈ Finset.univ.erase i₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      rw [← her] at hm1; exact (Finset.notMem_erase i₁ _) hm1
    subst hi
    have hσ_ne : ∀ j : Fin m, j ≠ i₁ → σ₁ j = σ₂ j := fun j hj ↦ by
      have hm1 : (j, σ₁ j) ∈ (BooleanFunction.permGraph m σ₁).erase (i₁, σ₁ i₁) :=
        Finset.mem_erase.mpr ⟨fun h ↦ hj (congrArg Prod.fst h),
          BooleanFunction.mem_permGraph_iff.mpr rfl⟩
      rw [hEq] at hm1
      exact (BooleanFunction.mem_permGraph_iff.mp (Finset.mem_erase.mp hm1).2).symm
    have hσ : σ₁ = σ₂ := Equiv.ext fun j ↦ by
      by_cases hj : j = i₁
      · subst hj; by_contra hne
        obtain ⟨k, hk⟩ := σ₁.surjective (σ₂ j)
        have hkj : k ≠ j := fun h ↦ hne (h ▸ hk)
        exact hkj (σ₂.injective ((hσ_ne k hkj).symm.trans hk))
      · exact hσ_ne j hj
    exact Prod.ext hσ rfl
  · intro A hA
    obtain ⟨hAm, hSA⟩ := Finset.mem_starAt.mp hA
    obtain ⟨hA_card, hA_pp⟩ := mem_partialPermsCard.mp hAm
    let DA := A.image Prod.fst; let RA := A.image Prod.snd
    have hDA_diff : #(Finset.univ \ DA) = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hA_pp.card_image_fst, hA_card]; omega
    have hRA_diff : #(Finset.univ \ RA) = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hA_pp.card_image_snd, hA_card]; omega
    obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hDA_diff
    obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hRA_diff
    have hi₀_nDA : i₀ ∉ DA :=
      (Finset.mem_sdiff.mp (hi₀_eq ▸ Finset.mem_singleton_self i₀)).2
    have hj₀_nRA : j₀ ∉ RA :=
      (Finset.mem_sdiff.mp (hj₀_eq ▸ Finset.mem_singleton_self j₀)).2
    have hij_nA : (i₀, j₀) ∉ A := fun h ↦ hi₀_nDA (Finset.mem_image_of_mem _ h)
    let A' := insert (i₀, j₀) A
    have hA'_pp : IsPartialPerm m A' := by
      rw [isPartialPerm_iff]; simp only [A', Finset.mem_insert]
      refine ⟨?_, ?_⟩ <;> rintro p (rfl | hp) q (rfl | hq) hpq
      · rfl
      · dsimp only at hpq
        exact absurd (by rw [hpq]; exact Finset.mem_image_of_mem _ hq) hi₀_nDA
      · dsimp only at hpq
        exact absurd (by rw [← hpq]; exact Finset.mem_image_of_mem _ hp) hi₀_nDA
      · exact (isPartialPerm_iff.mp hA_pp).1 p hp q hq hpq
      · rfl
      · dsimp only at hpq
        exact absurd (by rw [hpq]; exact Finset.mem_image_of_mem _ hq) hj₀_nRA
      · dsimp only at hpq
        exact absurd (by rw [← hpq]; exact Finset.mem_image_of_mem _ hp) hj₀_nRA
      · exact (isPartialPerm_iff.mp hA_pp).2 p hp q hq hpq
    obtain ⟨σ, hσ⟩ := permWith_nonempty_of_isPartialPerm hA'_pp
    have hA'_card : #A' = m := by rw [Finset.card_insert_of_notMem hij_nA, hA_card]; omega
    have hA'_eq : A' = BooleanFunction.permGraph m σ :=
      Finset.eq_of_subset_of_card_le (mem_permWith.mp hσ)
        (by rw [BooleanFunction.card_permGraph, hA'_card])
    have hmem' : (i₀, j₀) ∈ BooleanFunction.permGraph m σ := by
      rw [← hA'_eq]; exact Finset.mem_insert_self (i₀, j₀) A
    have hσi : σ i₀ = j₀ := BooleanFunction.mem_permGraph_iff.mp hmem'
    refine ⟨(σ, i₀), Finset.mem_product.mpr ⟨mem_permWith.mpr
      (hSA.trans (by rw [← hA'_eq]; exact Finset.subset_insert _ _)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦
        hi₀_nDA (Finset.image_subset_image hSA h)⟩⟩, ?_⟩
    rw [hσi, ← hA'_eq, Finset.erase_insert hij_nA]

/-- Total number of `(m - 1)`-partial permutations on `Fin m` (`1 ≤ m`): `m * m!`. -/
theorem card_partialPermsCard_pred {m : ℕ} (hm : 1 ≤ m) :
    #(partialPermsCard m (m - 1)) = m * m.factorial := by
  have h0 : IsPartialPerm m (∅ : Finset (Fin m × Fin m)) := by rw [isPartialPerm_iff]; simp
  simpa [Finset.starAt_empty] using card_starAt_partialPermsCard_pred hm h0 (Nat.zero_le _)

private lemma falling_factorial_ge_div_exp' {m d : ℕ} (hm : 1 ≤ m) (hd : d ≤ m) :
    ((m : ℝ) / Real.exp 1) ^ d * ((m - d).factorial : ℝ) ≤ (m.factorial : ℝ) := by
  let F : ℕ := m.descFactorial d
  have hF_eq : m.factorial = (m - d).factorial * F := (Nat.factorial_mul_descFactorial hd).symm
  have hfac_pow : ∀ k : ℕ, k.factorial ≤ k ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k))
  have hNat : m.factorial ^ d ≤ F ^ m := by
    rw [hF_eq, mul_pow, ← Nat.sub_add_cancel hd, pow_add _ (m - d) d, Nat.sub_add_cancel hd]
    exact Nat.mul_le_mul_right _ (((Nat.pow_le_pow_left (hfac_pow (m - d)) d).trans_eq
      (by rw [← pow_mul, mul_comm (m - d) d, pow_mul])).trans (Nat.pow_le_pow_left
      ((Nat.pow_le_pow_left (by omega : m - d ≤ m + 1 - d) d).trans
        (Nat.pow_sub_le_descFactorial m d)) _))
  have hexp_bound : (m : ℝ) ^ m / Real.exp 1 ^ m ≤ (m.factorial : ℝ) := by
    rw [div_le_iff₀ (pow_pos (Real.exp_pos 1) m), mul_comm,
      ← div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m)), ← Real.exp_nat_mul, mul_one]
    exact (Finset.single_le_sum (f := fun j : ℕ ↦ (m : ℝ) ^ j / (j.factorial : ℝ))
      (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans
      (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1))
  have hpow_m : (((m : ℝ) / Real.exp 1) ^ d) ^ m ≤ (F : ℝ) ^ m := by
    rw [show (((m : ℝ) / Real.exp 1) ^ d) ^ m = ((m : ℝ) ^ m / Real.exp 1 ^ m) ^ d by
      simp only [div_pow, ← pow_mul, mul_comm d m]]
    exact (pow_le_pow_left₀ (by positivity) hexp_bound d).trans (by exact_mod_cast hNat)
  exact (mul_le_mul_of_nonneg_right (le_of_pow_le_pow_left₀ (by omega) (Nat.cast_nonneg F)
    hpow_m) (Nat.cast_nonneg _)).trans_eq (by rw [mul_comm]; exact_mod_cast hF_eq.symm)

private lemma isRSpread_linkAt_partialPermsCard_pred {m : ℕ} (hm : 1 ≤ m)
    {S : Finset (Fin m × Fin m)} (hne : ((partialPermsCard m (m - 1)).linkAt S).Nonempty) :
    ((partialPermsCard m (m - 1)).linkAt S).IsRSpread (((m : ℝ) - #S) / Real.exp 1) ∧
      IsPartialPerm m S ∧ #S ≤ m - 1 := by
  set 𝒜 := partialPermsCard m (m - 1)
  obtain ⟨Q, hQ⟩ := hne
  obtain ⟨_, hQS_mem⟩ := Finset.mem_linkAt.mp hQ
  obtain ⟨hQS_card, hQS_pp⟩ := mem_partialPermsCard.mp hQS_mem
  have hS_pp : IsPartialPerm m S := isPartialPerm_subset Finset.subset_union_right hQS_pp
  have hS_le : #S ≤ m - 1 := hQS_card ▸ Finset.card_le_card Finset.subset_union_right
  have hmS_pos : (0 : ℝ) < ((m : ℝ) - #S) / Real.exp 1 := by
    have : (#S : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : #S < m)
    exact div_pos (sub_pos.mpr this) (Real.exp_pos 1)
  refine ⟨Finset.isRSpread_iff.mpr ⟨hmS_pos, ⟨Q, hQ⟩, fun T ↦ ?_⟩, hS_pp, hS_le⟩
  by_cases hTne : ((𝒜.linkAt S).starAt T).Nonempty
  · obtain ⟨P, hP⟩ := hTne
    obtain ⟨hPS, hTP⟩ := Finset.mem_starAt.mp hP
    obtain ⟨hPS_disj, hPS_mem⟩ := Finset.mem_linkAt.mp hPS
    obtain ⟨hPS_card, hPS_pp⟩ := mem_partialPermsCard.mp hPS_mem
    have hST_disj : Disjoint S T := hPS_disj.symm.mono_right hTP
    have hST_sub : S ∪ T ⊆ P ∪ S :=
      Finset.union_subset Finset.subset_union_right (hTP.trans Finset.subset_union_left)
    have hST_pp : IsPartialPerm m (S ∪ T) := isPartialPerm_subset hST_sub hPS_pp
    have hST_le : #(S ∪ T) ≤ m - 1 := hPS_card ▸ Finset.card_le_card hST_sub
    have hST_card : #(S ∪ T) = #S + #T := Finset.card_union_of_disjoint hST_disj
    rw [Finset.card_linkAt, card_starAt_partialPermsCard_pred hm hS_pp hS_le,
      Finset.card_starAt_linkAt_of_disjoint 𝒜 hST_disj,
      card_starAt_partialPermsCard_pred hm hST_pp hST_le, hST_card]
    set k : ℕ := m - #S; set d : ℕ := #T
    rw [show m - (#S + #T) = k - d by omega]
    have hkd_le : ((k - d : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.sub_le k d)
    have hfall := falling_factorial_ge_div_exp' (m := k) (d := d) (by omega) (by omega)
    have hr_eq : ((m : ℝ) - #S) / Real.exp 1 = (k : ℝ) / Real.exp 1 := by
      rw [Nat.cast_sub (by omega : #S ≤ m)]
    have hk_exp_pos : 0 < ((k : ℝ) / Real.exp 1) ^ d :=
      pow_pos (div_pos (Nat.cast_pos.mpr (by omega)) (Real.exp_pos 1)) d
    rw [hr_eq, inv_pow, ← div_eq_inv_mul, le_div_iff₀ hk_exp_pos, mul_comm]
    push_cast
    calc ((k : ℝ) / Real.exp 1) ^ d * (((k - d : ℕ) : ℝ) * ((k - d).factorial : ℝ))
        ≤ ((k : ℝ) / Real.exp 1) ^ d * ((k : ℝ) * ((k - d).factorial : ℝ)) := by gcongr
      _ = (k : ℝ) * (((k : ℝ) / Real.exp 1) ^ d * ((k - d).factorial : ℝ)) := by ring
      _ ≤ (k : ℝ) * (k.factorial : ℝ) := by gcongr
  · rw [Finset.not_nonempty_iff_eq_empty.mp hTne, Finset.card_empty, Nat.cast_zero]; positivity

/-- For `m ≥ 16`, the `(m - 1)`-partial permutations on `Fin m` form an `(m / 4, ⌊m / 4⌋)`-spread
family. -/
theorem isRQSpread_partialPermsCard_pred {m : ℕ} (hm : 16 ≤ m) :
    IsRQSpread ((m : ℝ) / 4) (m / 4) (partialPermsCard m (m - 1)) := by
  have hmR : (16 : ℝ) ≤ m := by exact_mod_cast hm
  have hr4_pos : (0 : ℝ) < (m : ℝ) / 4 := by linarith
  rw [isRQSpread_iff]
  refine ⟨by linarith, fun S hS hne ↦ ?_⟩
  obtain ⟨hsp, _, _⟩ := isRSpread_linkAt_partialPermsCard_pred (by omega) hne
  have hSn : (#S : ℝ) ≤ (m : ℝ) / 4 := by
    have : ((m / 4 : ℕ) : ℝ) * 4 ≤ m := by exact_mod_cast Nat.div_mul_le_self m 4
    linarith [(by exact_mod_cast hS : (#S : ℝ) ≤ ((m / 4 : ℕ) : ℝ))]
  have hm_ge : (m : ℝ) / 4 ≤ ((m : ℝ) - #S) / Real.exp 1 := by
    rw [le_div_iff₀ (Real.exp_pos 1)]; nlinarith [Real.exp_one_lt_three]
  exact hsp.of_le hr4_pos hm_ge

private lemma card_starAt_perfectMatchingGraphs {m : ℕ} (U : Finset (Fin m × Fin m))
    (hne : ((BooleanFunction.perfectMatchingGraphs m).starAt U).Nonempty) :
    #((BooleanFunction.perfectMatchingGraphs m).starAt U) = (m - #U).factorial ∧
      IsPartialPerm m U ∧ #U ≤ m := by
  obtain ⟨A₀, hA₀⟩ := hne
  obtain ⟨hA₀_mem, hUA₀⟩ := Finset.mem_starAt.mp hA₀
  obtain ⟨σ₀, rfl⟩ := BooleanFunction.mem_perfectMatchingGraphs_iff.mp hA₀_mem
  have hU_pp : IsPartialPerm m U := isPartialPerm_subset hUA₀ (isPartialPerm_permGraph m σ₀)
  have hU_le : #U ≤ m :=
    (Finset.card_le_card hUA₀).trans_eq (BooleanFunction.card_permGraph m σ₀)
  have hcard : #((BooleanFunction.perfectMatchingGraphs m).starAt U) = #(permWith m U) := by
    refine Finset.card_bij (fun A hA ↦ (BooleanFunction.mem_perfectMatchingGraphs_iff.mp
        (Finset.mem_starAt.mp hA).1).choose) ?_ ?_ ?_
    · exact fun A hA ↦ mem_permWith.mpr <| by
        have hch := (BooleanFunction.mem_perfectMatchingGraphs_iff.mp
          (Finset.mem_starAt.mp hA).1).choose_spec
        rw [hch]; exact (Finset.mem_starAt.mp hA).2
    · intro A₁ hA₁ A₂ hA₂ hEq
      have h1 := (BooleanFunction.mem_perfectMatchingGraphs_iff.mp
        (Finset.mem_starAt.mp hA₁).1).choose_spec
      have h2 := (BooleanFunction.mem_perfectMatchingGraphs_iff.mp
        (Finset.mem_starAt.mp hA₂).1).choose_spec
      rw [← h1, ← h2, hEq]
    · intro σ hσ
      refine ⟨BooleanFunction.permGraph m σ, Finset.mem_starAt.mpr
        ⟨BooleanFunction.mem_perfectMatchingGraphs_iff.mpr ⟨σ, rfl⟩, mem_permWith.mp hσ⟩, ?_⟩
      exact BooleanFunction.permGraph_injective m
        (BooleanFunction.mem_perfectMatchingGraphs_iff.mp
          (BooleanFunction.mem_perfectMatchingGraphs_iff.mpr ⟨σ, rfl⟩)).choose_spec
  rw [hcard, card_permWith_eq_factorial hU_pp]
  exact ⟨rfl, hU_pp, hU_le⟩

private lemma linkAt_perfectMatchingGraphs_singleton_ratio {m : ℕ} {A : Finset (Fin m × Fin m)}
    (hne : ((BooleanFunction.perfectMatchingGraphs m).linkAt A).Nonempty) (x : Fin m × Fin m) :
    (#(((BooleanFunction.perfectMatchingGraphs m).linkAt A).starAt {x}) : ℝ) /
      (#((BooleanFunction.perfectMatchingGraphs m).linkAt A) : ℝ) ≤ 1 / ((m : ℝ) - #A) := by
  set 𝒜 := BooleanFunction.perfectMatchingGraphs m
  by_cases hxne : ((𝒜.linkAt A).starAt {x}).Nonempty
  · obtain ⟨P, hP⟩ := hxne
    obtain ⟨hPA, hxP⟩ := Finset.mem_starAt.mp hP
    have hdisj : Disjoint A {x} := (Finset.disjoint_of_mem_linkAt hPA).symm.mono_right hxP
    rw [Finset.card_starAt_linkAt_of_disjoint 𝒜 hdisj, Finset.card_linkAt]
    obtain ⟨hAc, _, hA_le⟩ := card_starAt_perfectMatchingGraphs A (by
      rw [← Finset.card_pos, ← Finset.card_linkAt]; exact hne.card_pos)
    obtain ⟨hAxc, _, hAx_le⟩ := card_starAt_perfectMatchingGraphs (A ∪ {x}) ⟨P ∪ A,
      Finset.mem_starAt.mpr ⟨(Finset.mem_linkAt.mp hPA).2, Finset.union_subset
        Finset.subset_union_right (hxP.trans Finset.subset_union_left)⟩⟩
    have hcardU : #(A ∪ {x}) = #A + 1 := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    rw [hAxc, hAc, hcardU]
    have hmA_pos : 0 < m - #A := by omega
    have hfac : (m - #A).factorial = (m - #A) * (m - (#A + 1)).factorial := by
      rw [← Nat.mul_factorial_pred hmA_pos.ne', show m - #A - 1 = m - (#A + 1) by omega]
    have hsub_eq : ((m : ℝ) - #A) = ((m - #A : ℕ) : ℝ) := (Nat.cast_sub hA_le).symm
    rw [hfac, hsub_eq, Nat.cast_mul, div_le_div_iff₀
      (by exact_mod_cast Nat.mul_pos hmA_pos (Nat.factorial_pos _)) (by exact_mod_cast hmA_pos)]
    exact le_of_eq (by ring)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hxne, Finset.card_empty, Nat.cast_zero, zero_div]
    obtain ⟨_, _, hA_le⟩ := card_starAt_perfectMatchingGraphs A (by
      rw [← Finset.card_pos, ← Finset.card_linkAt]; exact hne.card_pos)
    have : (#A : ℝ) ≤ m := by exact_mod_cast hA_le
    exact one_div_nonneg.mpr (by linarith)

private lemma linkAt_partialPermsCard_singleton_ratio {m : ℕ} (hm : 1 ≤ m)
    {A : Finset (Fin m × Fin m)} (hne : ((partialPermsCard m (m - 1)).linkAt A).Nonempty)
    (y : Fin m × Fin m) :
    (#(((partialPermsCard m (m - 1)).linkAt A).starAt {y}) : ℝ) /
      (#((partialPermsCard m (m - 1)).linkAt A) : ℝ) ≤ 1 / ((m : ℝ) - #A) := by
  set 𝒜 := partialPermsCard m (m - 1)
  obtain ⟨_, hA_pp, hA_le⟩ := isRSpread_linkAt_partialPermsCard_pred hm hne
  by_cases hyne : ((𝒜.linkAt A).starAt {y}).Nonempty
  · obtain ⟨P, hP⟩ := hyne
    obtain ⟨hPA, hyP⟩ := Finset.mem_starAt.mp hP
    obtain ⟨_, hPA_mem⟩ := Finset.mem_linkAt.mp hPA
    obtain ⟨hPA_card, hPA_pp⟩ := mem_partialPermsCard.mp hPA_mem
    have hdisj : Disjoint A {y} := (Finset.disjoint_of_mem_linkAt hPA).symm.mono_right hyP
    have hAy_sub : A ∪ {y} ⊆ P ∪ A :=
      Finset.union_subset Finset.subset_union_right (hyP.trans Finset.subset_union_left)
    have hAy_pp : IsPartialPerm m (A ∪ {y}) := isPartialPerm_subset hAy_sub hPA_pp
    have hAy_le : #(A ∪ {y}) ≤ m - 1 := hPA_card ▸ Finset.card_le_card hAy_sub
    have hcardU : #(A ∪ {y}) = #A + 1 := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    rw [Finset.card_starAt_linkAt_of_disjoint 𝒜 hdisj, Finset.card_linkAt,
      card_starAt_partialPermsCard_pred hm hA_pp hA_le,
      card_starAt_partialPermsCard_pred hm hAy_pp hAy_le, hcardU]
    set a : ℕ := m - #A
    have ha_pos : 0 < a := by omega
    have hfac : a.factorial = a * (a - 1).factorial := (Nat.mul_factorial_pred ha_pos.ne').symm
    have hsub_eq : ((m : ℝ) - #A) = (a : ℝ) := (Nat.cast_sub (by omega : #A ≤ m)).symm
    rw [show m - (#A + 1) = a - 1 by omega, hfac, hsub_eq]; push_cast
    have ha1 : ((a - 1 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.sub_le a 1
    have hnum : ((a - 1 : ℕ) : ℝ) * ((a - 1).factorial : ℝ) ≤ (a : ℝ) * ((a - 1).factorial : ℝ) :=
      by gcongr
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (((a - 1 : ℕ) : ℝ) * ((a - 1).factorial : ℝ)) * (a : ℝ)
        ≤ ((a : ℝ) * ((a - 1).factorial : ℝ)) * (a : ℝ) := by gcongr
      _ = (a : ℝ) * ((a : ℝ) * ((a - 1).factorial : ℝ)) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hyne, Finset.card_empty, Nat.cast_zero, zero_div]
    have : (#A : ℝ) ≤ m := by exact_mod_cast (by omega : #A ≤ m)
    exact one_div_nonneg.mpr (by linarith)

end PartialPermsCard

/-! ### 2. Numeric and Logarithmic Estimates -/

section NumericBounds

private lemma two_pow_ge_of_1000 {n : ℕ} (hn : 2 ^ 1000 ≤ n) {k : ℕ} (hk : k ≤ 1000) :
    2 ^ k ≤ n := (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) hk).trans hn

private lemma nat_log_two_ge_1000 {n : ℕ} (hn : 2 ^ 1000 ≤ n) : 1000 ≤ Nat.log 2 n := by
  have h := Nat.log_mono_right (b := 2) hn
  rwa [Nat.log_pow (by decide : 1 < 2)] at h

private lemma log_one_point_zero_one_ge : (1 / 101 : ℝ) ≤ Real.log 1.01 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1.01 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h; linarith

private lemma log_one_point_zero_one_le : Real.log 1.01 ≤ (1 / 100 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1.01 by norm_num)
  linarith

private lemma logb_upper_bound {n : ℕ} (hn : 2 ^ 1000 ≤ n) :
    Real.logb 1.01 n ≤ 100 * (Nat.log 2 n : ℝ) + 100 := by
  have hn_pos : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2 ^ 10)
      (two_pow_ge_of_1000 hn (by norm_num)))
  have hlt : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have hlog_n : Real.log n ≤ ((Nat.log 2 n : ℝ) + 1) * Real.log 2 := by
    have := Real.log_lt_log hn_pos hlt; rw [Real.log_pow] at this
    push_cast at this; exact this.le
  have hlog_n' : Real.log n ≤ ((Nat.log 2 n : ℝ) + 1) * (7 / 10 : ℝ) :=
    hlog_n.trans (mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by positivity) |>.trans
      (mul_le_mul_of_nonneg_left (by norm_num) (by positivity)))
  rw [Real.logb, div_le_iff₀ (by linarith [log_one_point_zero_one_ge])]
  have h1 : Real.log n ≤ (1 / 101 : ℝ) * (100 * (Nat.log 2 n : ℝ) + 100) := by
    nlinarith [hlog_n', show (0 : ℝ) ≤ Nat.log 2 n from Nat.cast_nonneg _]
  have h2 : (1 / 101 : ℝ) * (100 * (Nat.log 2 n : ℝ) + 100) ≤
      Real.log 1.01 * (100 * (Nat.log 2 n : ℝ) + 100) :=
    mul_le_mul_of_nonneg_right log_one_point_zero_one_ge (by positivity)
  linarith

private lemma logb_lower_bound {n : ℕ} (hn : 2 ^ 1000 ≤ n) :
    (69000 : ℝ) ≤ Real.logb 1.01 n := by
  have hpow : (2 : ℝ) ^ 1000 ≤ n := by exact_mod_cast hn
  have hlog_n : (1000 : ℝ) * Real.log 2 ≤ Real.log n := by
    have := Real.log_le_log (pow_pos (by norm_num) 1000) hpow
    rw [Real.log_pow] at this; simpa using this
  have hlog_pos : 0 < Real.log 1.01 := by linarith [log_one_point_zero_one_ge]
  rw [Real.logb, le_div_iff₀ hlog_pos]
  nlinarith [hlog_n, Real.log_two_gt_d9, log_one_point_zero_one_le]

private lemma logb_ge_69_nat_log {n : ℕ} (hn : 2 ^ 1000 ≤ n) :
    69 * (Nat.log 2 n : ℝ) ≤ Real.logb 1.01 n := by
  have hn0 : n ≠ 0 := by have := two_pow_ge_of_1000 hn (by norm_num : 10 ≤ 1000); omega
  have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn0
  have hlog_n : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have := Real.log_le_log (pow_pos (by norm_num) _) hpow
    rw [Real.log_pow] at this; simpa using this
  have hlog_pos : 0 < Real.log 1.01 := by linarith [log_one_point_zero_one_ge]
  rw [Real.logb, le_div_iff₀ hlog_pos]
  nlinarith [hlog_n, Real.log_two_gt_d9, log_one_point_zero_one_le,
    show (0 : ℝ) ≤ Nat.log 2 n from Nat.cast_nonneg _]

private lemma nat_poly_le_two_pow_half :
    ∀ j : ℕ, 500 ≤ j → 4 ^ 11 * (200 * (j + 1)) ^ 26 * 100 ≤ 2 ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    have h2 : (200 * (500 + 1)) ^ 26 ≤ (2 ^ 17) ^ 26 :=
      Nat.pow_le_pow_left (by norm_num) 26
    have h3 : (2 ^ 17) ^ 26 = 2 ^ 442 := by rw [← pow_mul]
    have h4 : 4 ^ 11 * 100 ≤ 2 ^ 29 := by norm_num
    calc 4 ^ 11 * (200 * (500 + 1)) ^ 26 * 100
        = (4 ^ 11 * 100) * (200 * (500 + 1)) ^ 26 := by ring
      _ ≤ 2 ^ 29 * 2 ^ 442 := Nat.mul_le_mul h4 (h2.trans_eq h3)
      _ = 2 ^ 471 := by rw [← pow_add]
      _ ≤ 2 ^ 500 := pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (by decide)
  | succ j hj ih =>
    have hstep : (j + 2) ^ 26 ≤ 2 * (j + 1) ^ 26 := by
      have hmul : ((j + 2) * 501) ^ 26 ≤ (502 * (j + 1)) ^ 26 :=
        Nat.pow_le_pow_left (by nlinarith) 26
      have hconst : 502 ^ 26 ≤ 2 * 501 ^ 26 := by norm_num
      have hpow : (j + 2) ^ 26 * 501 ^ 26 ≤ 2 * (j + 1) ^ 26 * 501 ^ 26 :=
        (mul_pow _ _ _).symm.le.trans (hmul.trans ((mul_pow _ _ _).le.trans
          ((Nat.mul_le_mul_right _ hconst).trans_eq (by ring))))
      exact Nat.le_of_mul_le_mul_right hpow (by positivity)
    calc 4 ^ 11 * (200 * (j + 1 + 1)) ^ 26 * 100
        = 4 ^ 11 * 200 ^ 26 * (j + 2) ^ 26 * 100 := by ring
      _ ≤ 4 ^ 11 * 200 ^ 26 * (2 * (j + 1) ^ 26) * 100 := by gcongr
      _ = 2 * (4 ^ 11 * (200 * (j + 1)) ^ 26 * 100) := by ring
      _ ≤ 2 * 2 ^ j := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (j + 1) := by rw [pow_succ']

private lemma master_poly_logb_le_k {n k : ℕ} (hn : 2 ^ 1000 ≤ n) (hkn_sq : n ≤ 10000 * k ^ 2) :
    (4 : ℝ) ^ 11 * (Real.logb 1.01 n) ^ 26 ≤ (k : ℝ) := by
  set m : ℕ := Nat.log 2 n; set j : ℕ := m / 2
  have hm : 1000 ≤ m := nat_log_two_ge_1000 hn
  have hj : 500 ≤ j := by omega
  have h2jm : 2 * j ≤ m := by omega
  have hn0 : n ≠ 0 := by have := two_pow_ge_of_1000 hn (by norm_num : 10 ≤ 1000); omega
  have h2j_sq : (2 ^ j) ^ 2 ≤ n := by
    calc (2 ^ j) ^ 2 = 2 ^ (j * 2) := by rw [← pow_mul]
      _ = 2 ^ (2 * j) := by rw [mul_comm]
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) h2jm
      _ ≤ n := Nat.pow_log_le_self 2 hn0
  have h2j_le_k : 2 ^ j ≤ 100 * k := by
    have : (2 ^ j) ^ 2 ≤ (100 * k) ^ 2 := h2j_sq.trans (by nlinarith)
    nlinarith
  have hnat : 4 ^ 11 * (100 * (m + 1)) ^ 26 ≤ k := by
    have hm2 : 100 * (m + 1) ≤ 200 * (j + 1) := by omega
    have h1 : 4 ^ 11 * (100 * (m + 1)) ^ 26 * 100 ≤ 4 ^ 11 * (200 * (j + 1)) ^ 26 * 100 := by
      gcongr
    have h2 : 4 ^ 11 * (100 * (m + 1)) ^ 26 * 100 ≤ 100 * k :=
      h1.trans ((nat_poly_le_two_pow_half j hj).trans h2j_le_k)
    omega
  have hL_nonneg : 0 ≤ Real.logb 1.01 n := by linarith [logb_lower_bound hn]
  have hL_le : Real.logb 1.01 n ≤ ((100 * (m + 1) : ℕ) : ℝ) := by
    push_cast; linarith [logb_upper_bound hn]
  calc (4 : ℝ) ^ 11 * (Real.logb 1.01 n) ^ 26
      ≤ (4 : ℝ) ^ 11 * (((100 * (m + 1) : ℕ) : ℝ)) ^ 26 := by gcongr
    _ = ((4 ^ 11 * (100 * (m + 1)) ^ 26 : ℕ) : ℝ) := by push_cast; ring
    _ ≤ (k : ℝ) := by exact_mod_cast hnat

private lemma two_pow_990_mul_log_le {n : ℕ} (hn : 2 ^ 1000 ≤ n) :
    2 ^ 990 * (Nat.log 2 n + 2) ≤ n := by
  set m : ℕ := Nat.log 2 n
  have hm : 1000 ≤ m := nat_log_two_ge_1000 hn
  have hn0 : n ≠ 0 := by have := two_pow_ge_of_1000 hn (by norm_num : 10 ≤ 1000); omega
  have hind : ∀ r : ℕ, 1000 ≤ r → 2 ^ 990 * (r + 2) ≤ 2 ^ r := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base =>
      have h1002 : 1002 ≤ 2 ^ 10 := by norm_num
      calc 2 ^ 990 * (1000 + 2) ≤ 2 ^ 990 * 2 ^ 10 := Nat.mul_le_mul_left _ h1002
        _ = 2 ^ 1000 := by rw [← pow_add]
    | succ r hr ih =>
      have : 2 ^ 990 * (r + 1 + 2) ≤ 2 * (2 ^ 990 * (r + 2)) := by
        calc 2 ^ 990 * (r + 1 + 2) ≤ 2 ^ 990 * (2 * (r + 2)) := by gcongr; omega
          _ = 2 * (2 ^ 990 * (r + 2)) := by rw [mul_left_comm]
      exact this.trans ((Nat.mul_le_mul_left 2 ih).trans_eq (pow_succ' 2 r).symm)
  exact (hind m hm).trans (Nat.pow_log_le_self 2 hn0)

end NumericBounds

/-! ### 3. Homogeneous Spread Approximation and Literal Counterexample -/

section HomogeneousSpreadApprox

private lemma homogeneous_spread_approx_aux {α : Type*} [DecidableEq α]
    {𝒜 : Finset (Finset α)} {τ : ℝ} (hτ : 1 < τ) (q : ℕ) :
    ∀ m : ℕ, ∀ ℱ : Finset (Finset α), ℱ ⊆ 𝒜 → #ℱ ≤ m →
      ∃ 𝒮 ℱ' : Finset (Finset α),
        (∀ S ∈ 𝒮, #S ≤ q) ∧ ℱ' ⊆ ℱ ∧ ℱ \ ℱ' ⊆ 𝒜.starUnion 𝒮 ∧
        (∀ B ∈ 𝒮, ∃ ℱ_B : Finset (Finset α),
          ℱ_B ⊆ ℱ ∧ ℱ_B.Nonempty ∧ ℱ_B.starAt B = ℱ_B ∧
            IsHomogeneous (𝒜.linkAt B) τ (ℱ_B.linkAt B)) ∧
        (#ℱ' : ℝ) ≤ τ ^ (- ((q : ℝ) + 1)) * (#𝒜 : ℝ)
  | m, ℱ, hsub, hcard => by
    by_cases hne : ℱ.Nonempty
    · obtain ⟨X, hX_ineq, hX_hom⟩ := exists_maximal_isHomogeneous hsub hne hτ
      by_cases hXq : q < #X
      · refine ⟨∅, ℱ, fun _ h ↦ absurd h (Finset.notMem_empty _), Finset.Subset.rfl,
          by rw [Finset.sdiff_self]; exact Finset.empty_subset _,
          fun _ h ↦ absurd h (Finset.notMem_empty _), ?_⟩
        have h𝒜X_ne : (𝒜.linkAt X).Nonempty := (isHomogeneous_iff.mp hX_hom).2.2.2.1
        have h𝒜X_pos : (0 : ℝ) < (#(𝒜.linkAt X) : ℝ) := Nat.cast_pos.mpr h𝒜X_ne.card_pos
        have h𝒜_pos : (0 : ℝ) < (#𝒜 : ℝ) := Nat.cast_pos.mpr (hne.mono hsub).card_pos
        have hFX_le : (#(ℱ.linkAt X) : ℝ) ≤ (#(𝒜.linkAt X) : ℝ) := by
          rw [Finset.card_linkAt, Finset.card_linkAt]
          exact_mod_cast Finset.card_le_card (Finset.starAt_mono hsub X)
        have hτ_le : τ ^ #X * ((#ℱ : ℝ) / (#𝒜 : ℝ)) ≤ 1 := by
          have h1 : τ ^ #X * ((#(𝒜.linkAt X) : ℝ) / (#𝒜 : ℝ)) * (#ℱ : ℝ) ≤
              (#(𝒜.linkAt X) : ℝ) := hX_ineq.trans hFX_le
          have h2 : (#(𝒜.linkAt X) : ℝ) * (τ ^ #X * ((#ℱ : ℝ) / (#𝒜 : ℝ))) ≤
              (#(𝒜.linkAt X) : ℝ) * 1 := by
            have heq : (#(𝒜.linkAt X) : ℝ) * (τ ^ #X * ((#ℱ : ℝ) / (#𝒜 : ℝ))) =
                τ ^ #X * ((#(𝒜.linkAt X) : ℝ) / (#𝒜 : ℝ)) * (#ℱ : ℝ) := by ring
            linarith
          exact le_of_mul_le_mul_left h2 h𝒜X_pos
        have hτ_pos : 0 < τ := by linarith
        have hF_le_X : (#ℱ : ℝ) ≤ τ ^ (- (#X : ℝ)) * (#𝒜 : ℝ) := by
          rw [Real.rpow_neg hτ_pos.le, Real.rpow_natCast, inv_mul_eq_div,
            le_div_iff₀ (pow_pos hτ_pos #X)]
          have h3 : (#ℱ : ℝ) * τ ^ #X / (#𝒜 : ℝ) ≤ 1 := by
            calc (#ℱ : ℝ) * τ ^ #X / (#𝒜 : ℝ) = τ ^ #X * ((#ℱ : ℝ) / (#𝒜 : ℝ)) := by ring
              _ ≤ 1 := hτ_le
          exact (div_le_one h𝒜_pos).mp h3
        have hexp_le : - (#X : ℝ) ≤ - ((q : ℝ) + 1) := by
          have : (q : ℝ) + 1 ≤ (#X : ℝ) := by exact_mod_cast hXq
          linarith
        exact hF_le_X.trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hτ.le hexp_le) (Nat.cast_nonneg _))
      · push Not at hXq
        let ℱ₀ := ℱ \ ℱ.starAt X
        have hℱX_ne : (ℱ.linkAt X).Nonempty := (isHomogeneous_iff.mp hX_hom).2.2.1
        have hstar_pos : 0 < #(ℱ.starAt X) := by
          rw [← Finset.card_linkAt]; exact hℱX_ne.card_pos
        have hm_pos : 1 ≤ m := by have : 0 < #ℱ := hne.card_pos; omega
        have hℱ₀_card : #ℱ₀ ≤ m - 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.starAt_subset ℱ X)]; omega
        obtain ⟨𝒮', ℱ', h𝒮'_sz, hℱ'_sub, hdiff_cov, h𝒮'_hom, hℱ'_bd⟩ :=
          homogeneous_spread_approx_aux hτ q (m - 1) ℱ₀ (Finset.sdiff_subset.trans hsub) hℱ₀_card
        refine ⟨insert X 𝒮', ℱ', ?_, hℱ'_sub.trans Finset.sdiff_subset, ?_, ?_, hℱ'_bd⟩
        · intro S hS; rcases Finset.mem_insert.mp hS with rfl | hS'
          · exact hXq
          · exact h𝒮'_sz S hS'
        · intro A hA
          obtain ⟨hAℱ, hAnℱ'⟩ := Finset.mem_sdiff.mp hA
          by_cases hAX : A ∈ ℱ.starAt X
          · exact Finset.mem_starUnion.mpr ⟨hsub hAℱ, X, Finset.mem_insert_self X 𝒮',
              (Finset.mem_starAt.mp hAX).2⟩
          · exact Finset.starUnion_mono_right 𝒜 (Finset.subset_insert X 𝒮')
              (hdiff_cov (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hAℱ, hAX⟩, hAnℱ'⟩))
        · intro B hB; rcases Finset.mem_insert.mp hB with rfl | hB'
          · refine ⟨ℱ.starAt B, Finset.starAt_subset ℱ B, ?_, ?_, ?_⟩
            · rw [← Finset.card_pos, ← Finset.card_linkAt]; exact hℱX_ne.card_pos
            · rw [← Finset.starAt_union_eq_starAt_starAt, Finset.union_self]
            · have hlink_eq : (ℱ.starAt B).linkAt B = ℱ.linkAt B := by
                ext P; simp only [Finset.mem_linkAt, Finset.mem_starAt, Finset.subset_union_right,
                  and_true]
              rwa [hlink_eq]
          · obtain ⟨ℱ_B, h1, h2, h3, h4⟩ := h𝒮'_hom B hB'
            exact ⟨ℱ_B, h1.trans Finset.sdiff_subset, h2, h3, h4⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      refine ⟨∅, ∅, fun _ h ↦ absurd h (Finset.notMem_empty _), Finset.Subset.rfl, by simp,
        fun _ h ↦ absurd h (Finset.notMem_empty _), by
          rw [Finset.card_empty, Nat.cast_zero]; positivity⟩

/-- **General homogeneous spread approximation**: any subfamily `ℱ ⊆ 𝒜` decomposes via a core
family `𝒮` of sets of size at most `q` with `(𝒜.linkAt B, τ)`-homogeneous links and a remainder
`ℱ'` of size at most `τ ^ (-(q + 1)) * #𝒜`. -/
theorem homogeneous_spread_approx {α : Type*} [DecidableEq α] {𝒜 ℱ : Finset (Finset α)}
    (hsub : ℱ ⊆ 𝒜) {τ : ℝ} (hτ : 1 < τ) (q : ℕ) :
    ∃ 𝒮 : Finset (Finset α), ∃ ℱ' : Finset (Finset α),
      (∀ S ∈ 𝒮, #S ≤ q) ∧ ℱ' ⊆ ℱ ∧ ℱ \ ℱ' ⊆ 𝒜.starUnion 𝒮 ∧
      (∀ B ∈ 𝒮, ∃ ℱ_B : Finset (Finset α),
        ℱ_B ⊆ ℱ ∧ ℱ_B.Nonempty ∧ ℱ_B.starAt B = ℱ_B ∧
          IsHomogeneous (𝒜.linkAt B) τ (ℱ_B.linkAt B)) ∧
      (#ℱ' : ℝ) ≤ τ ^ (- ((q : ℝ) + 1)) * (#𝒜 : ℝ) :=
  homogeneous_spread_approx_aux hτ q (#ℱ) ℱ hsub le_rfl

/-- Homogeneous spread approximation specialized to `perfectMatchingGraphs (n - 1)` and
`partialPermsCard (t - 1) (t - 2)` with parameters `τ₁ = 1.01`, `τ₂ = k / (log_{1.01} n)^2`,
`q₁ = ⌈10 * log_{1.01} n⌉`, and `q₂ = ⌈1.1 * (t - k)⌉`. -/
theorem thmapprox {n k t : ℕ} (hn : 2 ^ 1000 ≤ n) (hkn_sq : n ≤ 10000 * k ^ 2) (hkt : k < t)
    {ℱ₁ : Finset (Finset (Fin (n - 1) × Fin (n - 1)))}
    (hℱ₁_sub : ℱ₁ ⊆ BooleanFunction.perfectMatchingGraphs (n - 1))
    {ℱ₂ : Finset (Finset (Fin (t - 1) × Fin (t - 1)))}
    (hℱ₂_sub : ℱ₂ ⊆ partialPermsCard (t - 1) (t - 2)) :
    let τ₁ : ℝ := 1.01
    let τ₂ : ℝ := (k : ℝ) / (Real.logb 1.01 n) ^ 2
    let q₁ : ℕ := Nat.ceil (10 * Real.logb 1.01 n)
    let q₂ : ℕ := Nat.ceil (1.1 * ((t : ℝ) - k))
    (∃ 𝒮₁ ℱ'₁ : Finset (Finset (Fin (n - 1) × Fin (n - 1))),
      (∀ S ∈ 𝒮₁, #S ≤ q₁) ∧ ℱ'₁ ⊆ ℱ₁ ∧
      ℱ₁ \ ℱ'₁ ⊆ (BooleanFunction.perfectMatchingGraphs (n - 1)).starUnion 𝒮₁ ∧
      (∀ B ∈ 𝒮₁, ∃ ℱ_B ⊆ ℱ₁, ℱ_B.Nonempty ∧ ℱ_B.starAt B = ℱ_B ∧
        IsHomogeneous ((BooleanFunction.perfectMatchingGraphs (n - 1)).linkAt B) τ₁
          (ℱ_B.linkAt B)) ∧
      (#ℱ'₁ : ℝ) ≤ τ₁ ^ (- ((q₁ : ℝ) + 1)) * ((n - 1).factorial : ℝ)) ∧
    (∃ 𝒮₂ ℱ'₂ : Finset (Finset (Fin (t - 1) × Fin (t - 1))),
      (∀ S ∈ 𝒮₂, #S ≤ q₂) ∧ ℱ'₂ ⊆ ℱ₂ ∧
      ℱ₂ \ ℱ'₂ ⊆ (partialPermsCard (t - 1) (t - 2)).starUnion 𝒮₂ ∧
      (∀ B ∈ 𝒮₂, ∃ ℱ_B ⊆ ℱ₂, ℱ_B.Nonempty ∧ ℱ_B.starAt B = ℱ_B ∧
        IsHomogeneous ((partialPermsCard (t - 1) (t - 2)).linkAt B) τ₂ (ℱ_B.linkAt B)) ∧
      (#ℱ'₂ : ℝ) ≤ τ₂ ^ (- ((q₂ : ℝ) + 1)) * (((t - 1 : ℕ) : ℝ) * ((t - 1).factorial : ℝ))) := by
  have hk_pos : 0 < k := by
    by_contra hk0; have : k = 0 := by omega
    rw [this] at hkn_sq; norm_num at hkn_sq
    have := two_pow_ge_of_1000 hn (by norm_num : 10 ≤ 1000); omega
  have ht2 : 2 ≤ t := by omega
  have hL_ge : (69000 : ℝ) ≤ Real.logb 1.01 n := logb_lower_bound hn
  have hL_pos : 0 < Real.logb 1.01 n := by linarith
  have hL2_lt_k : (Real.logb 1.01 n) ^ 2 < (k : ℝ) := by
    have hmaster := master_poly_logb_le_k hn hkn_sq
    have hpow : (Real.logb 1.01 n) ^ 2 ≤ (Real.logb 1.01 n) ^ 26 :=
      pow_le_pow_right₀ (by linarith) (by omega)
    nlinarith [pow_pos hL_pos 2]
  have hτ₂ : 1 < (k : ℝ) / (Real.logb 1.01 n) ^ 2 :=
    (one_lt_div (pow_pos hL_pos 2)).mpr hL2_lt_k
  constructor
  · have h := homogeneous_spread_approx hℱ₁_sub (by norm_num : (1 : ℝ) < 1.01)
      (Nat.ceil (10 * Real.logb 1.01 n))
    rw [BooleanFunction.card_perfectMatchingGraphs] at h; exact h
  · have h𝒜_eq : partialPermsCard (t - 1) (t - 2) = partialPermsCard (t - 1) (t - 1 - 1) := by
      rw [Nat.sub_sub]
    have hcard₂ : #(partialPermsCard (t - 1) (t - 2)) = (t - 1) * (t - 1).factorial := by
      rw [h𝒜_eq]; exact card_partialPermsCard_pred (m := t - 1) (by omega)
    have h := homogeneous_spread_approx hℱ₂_sub hτ₂ (Nat.ceil (1.1 * ((t : ℝ) - k)))
    rw [hcard₂, Nat.cast_mul] at h; exact h

/-- Counterexample showing that the literal `(t - 1)!` remainder bound (missing the factor
`(t - 1)` from `#(partialPermsCard (t - 1) (t - 2)) = (t - 1) * (t - 1)!`) fails for every
`n ≥ 2 ^ 1000` with `k = n / 2` and `t = k + 1`. -/
theorem thmapprox_literal_counterexample {n : ℕ} (hn : 2 ^ 1000 ≤ n) :
    let k := n / 2
    let t := k + 1
    let τ₂ : ℝ := (k : ℝ) / (Real.logb 1.01 n) ^ 2
    let q₂ : ℕ := Nat.ceil (1.1 * ((t : ℝ) - k))
    let S : Finset (Fin (t - 1) × Fin (t - 1)) :=
      {(⟨0, by have := two_pow_ge_of_1000 hn (by norm_num : 10 ≤ 1000); omega⟩,
        ⟨0, by have := two_pow_ge_of_1000 hn (by norm_num : 10 ≤ 1000); omega⟩),
       (⟨1, by have := two_pow_ge_of_1000 hn (by norm_num : 10 ≤ 1000); omega⟩,
        ⟨1, by have := two_pow_ge_of_1000 hn (by norm_num : 10 ≤ 1000); omega⟩),
       (⟨2, by have := two_pow_ge_of_1000 hn (by norm_num : 10 ≤ 1000); omega⟩,
        ⟨2, by have := two_pow_ge_of_1000 hn (by norm_num : 10 ≤ 1000); omega⟩)}
    let ℱ₁ := (BooleanFunction.perfectMatchingGraphs (n - 1)).starAt
      {(⟨0, by have := two_pow_ge_of_1000 hn (by norm_num : 10 ≤ 1000); omega⟩,
        ⟨0, by have := two_pow_ge_of_1000 hn (by norm_num : 10 ≤ 1000); omega⟩)}
    let ℱ₂ := (partialPermsCard (t - 1) (t - 2)).starAt S
    n ≤ 10000 * k ^ 2 ∧ k ≤ n - 3 ∧ k < t ∧ t ≤ 4 * k ∧ t ≤ n ∧ q₂ = 2 ∧
      ℱ₁ ⊆ BooleanFunction.perfectMatchingGraphs (n - 1) ∧
      ℱ₂ ⊆ partialPermsCard (t - 1) (t - 2) ∧
      (∀ A₁ ∈ ℱ₁, ∀ A₂ ∈ ℱ₂, ¬ Disjoint A₁
        (A₂.map (embedTopLeft (by
          have := two_pow_ge_of_1000 hn (by norm_num : 10 ≤ 1000); omega : t - 1 ≤ n - 1)))) ∧
      ¬ ∃ 𝒮₂ ℱ'₂ : Finset (Finset (Fin (t - 1) × Fin (t - 1))),
        (∀ B ∈ 𝒮₂, #B ≤ q₂) ∧ ℱ'₂ ⊆ ℱ₂ ∧
        ℱ₂ \ ℱ'₂ ⊆ (partialPermsCard (t - 1) (t - 2)).starUnion 𝒮₂ ∧
        (∀ B ∈ 𝒮₂, ∃ ℱ_B ⊆ ℱ₂, ℱ_B.Nonempty ∧ ℱ_B.starAt B = ℱ_B ∧
          IsHomogeneous ((partialPermsCard (t - 1) (t - 2)).linkAt B) τ₂ (ℱ_B.linkAt B)) ∧
        (#ℱ'₂ : ℝ) ≤ τ₂ ^ (- ((q₂ : ℝ) + 1)) * ((t - 1).factorial : ℝ) := by
  intro k t τ₂ q₂ S ℱ₁ ℱ₂
  have hn_10 : 2 ^ 10 ≤ n := two_pow_ge_of_1000 hn (by norm_num)
  have hk_100 : 100 ≤ k := by dsimp [k]; omega
  have hkn_sq : n ≤ 10000 * k ^ 2 := by
    have h2k : n ≤ 2 * k + 1 := by dsimp [k]; omega
    calc n ≤ 2 * k + 1 := h2k
      _ ≤ 100 * k := by omega
      _ ≤ k * k := Nat.mul_le_mul_right k hk_100
      _ ≤ 10000 * (k * k) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = 10000 * k ^ 2 := by rw [pow_two]
  have hk_le : k ≤ n - 3 := by dsimp [k]; omega
  have hkt : k < t := by dsimp [t]; omega
  have htk : t ≤ 4 * k := by dsimp [t]; omega
  have htn : t ≤ n := by dsimp [t, k]; omega
  have hq₂ : q₂ = 2 := by
    dsimp [q₂, t]
    rw [show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring, mul_one]
    exact (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hcross : ∀ A₁ ∈ ℱ₁, ∀ A₂ ∈ ℱ₂,
      ¬ Disjoint A₁ (A₂.map (embedTopLeft (by omega : t - 1 ≤ n - 1))) := by
    intro A₁ hA₁ A₂ hA₂ hdisj
    have h0_A₁ : (⟨0, by omega⟩, ⟨0, by omega⟩) ∈ A₁ :=
      Finset.singleton_subset_iff.mp (Finset.mem_starAt.mp hA₁).2
    have h0_A₂ : (⟨0, by omega⟩, ⟨0, by omega⟩) ∈ A₂ :=
      (Finset.mem_starAt.mp hA₂).2 (Finset.mem_insert_self _ _)
    have hmap : (⟨0, by omega⟩, ⟨0, by omega⟩) ∈
        A₂.map (embedTopLeft (by omega : t - 1 ≤ n - 1)) := by
      refine Finset.mem_map.mpr ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), h0_A₂, ?_⟩
      ext <;> simp [embedTopLeft_apply]
    exact Finset.disjoint_left.mp hdisj h0_A₁ hmap
  refine ⟨hkn_sq, hk_le, hkt, htk, htn, hq₂, Finset.starAt_subset _ _, Finset.starAt_subset _ _,
    hcross, ?_⟩
  rintro ⟨𝒮₂, ℱ'₂, h𝒮₂_sz, hℱ'₂_sub, hdiff_cov, h𝒮₂_hom, hℱ'₂_bd⟩
  have hm_eq : t - 1 = k := Nat.add_sub_cancel k 1
  have hS_pp : IsPartialPerm (t - 1) S := by
    rw [isPartialPerm_iff]; dsimp [S]; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩ <;> rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl) h <;>
      first | rfl | (exfalso; have := congrArg Fin.val h; simp at this)
  have hS_card : #S = 3 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · rw [Finset.mem_singleton]; intro h
      have := congrArg (fun p : Fin (t - 1) × Fin (t - 1) ↦ p.1.val) h; simp at this
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> have := congrArg (fun p : Fin (t - 1) × Fin (t - 1) ↦ p.1.val) h <;>
        simp at this
  have h𝒜_eq : partialPermsCard (t - 1) (t - 2) = partialPermsCard (t - 1) (t - 1 - 1) := by
    rw [Nat.sub_sub]
  have hℱ₂_card : #ℱ₂ = (k - 3) * (k - 3).factorial := by
    have h := card_starAt_partialPermsCard_pred (m := t - 1) (by omega) hS_pp
      (by rw [hS_card]; omega)
    have hsub3 : t - 1 - #S = k - 3 := by rw [hS_card, hm_eq]
    dsimp only [ℱ₂]; rw [h𝒜_eq, h, hsub3]
  have hL_ge : (69000 : ℝ) ≤ Real.logb 1.01 n := logb_lower_bound hn
  have hL_pos : 0 < Real.logb 1.01 n := by linarith
  have hmaster := master_poly_logb_le_k hn hkn_sq
  have hL6_lt : (Real.logb 1.01 n) ^ 6 < (k : ℝ) - 3 := by
    have hpow : (Real.logb 1.01 n) ^ 6 ≤ (Real.logb 1.01 n) ^ 26 :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hL26_ge : (3 : ℝ) ≤ (Real.logb 1.01 n) ^ 26 := by
      have : (3 : ℝ) ≤ Real.logb 1.01 n := by linarith
      exact this.trans (le_self_pow₀ (by linarith) (by omega))
    have h4 : (Real.logb 1.01 n) ^ 6 + 3 < (4 : ℝ) ^ 11 * (Real.logb 1.01 n) ^ 26 := by
      have : (4 : ℝ) ^ 11 ≥ 4 := by norm_num
      nlinarith
    linarith
  have hτ₂_pos : 0 < τ₂ := div_pos (by exact_mod_cast (by omega : 0 < k)) (pow_pos hL_pos 2)
  have hfac_le : (k.factorial : ℝ) ≤ (k : ℝ) ^ 3 * ((k - 3).factorial : ℝ) := by
    have hnat : k.factorial = k * (k - 1) * (k - 2) * (k - 3).factorial := by
      have h1 : k.factorial = k * (k - 1).factorial :=
        (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
      have h2 : (k - 1).factorial = (k - 1) * (k - 2).factorial := by
        rw [← Nat.mul_factorial_pred (by omega : k - 1 ≠ 0), show k - 1 - 1 = k - 2 by omega]
      have h3 : (k - 2).factorial = (k - 2) * (k - 3).factorial := by
        rw [← Nat.mul_factorial_pred (by omega : k - 2 ≠ 0), show k - 2 - 1 = k - 3 by omega]
      rw [h1, h2, h3]; ring
    have hnat_le : k.factorial ≤ k ^ 3 * (k - 3).factorial := by
      rw [hnat]
      have ha : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
      have hb : k * (k - 1) * (k - 2) ≤ k * k * k := Nat.mul_le_mul ha (Nat.sub_le k 2)
      exact (Nat.mul_le_mul_right _ hb).trans_eq (by ring)
    exact_mod_cast hnat_le
  have hℱ'₂_lt : (#ℱ'₂ : ℝ) < (#ℱ₂ : ℝ) := by
    rw [hq₂] at hℱ'₂_bd
    push_cast at hℱ'₂_bd
    have hrpow : τ₂ ^ (- ((2 : ℝ) + 1)) = (Real.logb 1.01 n) ^ 6 / (k : ℝ) ^ 3 := by
      rw [show - ((2 : ℝ) + 1) = - ((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hτ₂_pos.le,
        Real.rpow_natCast]
      dsimp [τ₂]; rw [div_pow, inv_div]; ring
    rw [hrpow] at hℱ'₂_bd
    conv_rhs at hℱ'₂_bd => rw [hm_eq]
    have h1 : (Real.logb 1.01 n) ^ 6 / (k : ℝ) ^ 3 * (k.factorial : ℝ) ≤
        (Real.logb 1.01 n) ^ 6 * ((k - 3).factorial : ℝ) := by
      calc (Real.logb 1.01 n) ^ 6 / (k : ℝ) ^ 3 * (k.factorial : ℝ)
          ≤ (Real.logb 1.01 n) ^ 6 / (k : ℝ) ^ 3 * ((k : ℝ) ^ 3 * ((k - 3).factorial : ℝ)) :=
            by gcongr
        _ = (Real.logb 1.01 n) ^ 6 * ((k - 3).factorial : ℝ) := by
            have hk_ne : (k : ℝ) ≠ 0 := by positivity
            field_simp
    have h2 : (Real.logb 1.01 n) ^ 6 * ((k - 3).factorial : ℝ) <
        ((k : ℝ) - 3) * ((k - 3).factorial : ℝ) :=
      mul_lt_mul_of_pos_right hL6_lt (by positivity)
    have h3 : (#ℱ₂ : ℝ) = ((k : ℝ) - 3) * ((k - 3).factorial : ℝ) := by
      rw [hℱ₂_card]; push_cast [show 3 ≤ k by omega]; ring
    linarith
  have hdiff_ne : (ℱ₂ \ ℱ'₂).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    exact absurd (Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card
      (Finset.sdiff_eq_empty_iff_subset.mp hemp))) (not_le_of_gt hℱ'₂_lt)
  obtain ⟨A, hA⟩ := hdiff_ne
  obtain ⟨_, B, hB𝒮₂, _⟩ := Finset.mem_starUnion.mp (hdiff_cov hA)
  have hB_sz : #B ≤ 2 := hq₂ ▸ h𝒮₂_sz B hB𝒮₂
  obtain ⟨ℱ_B, hℱ_B_sub, hℱ_B_ne, hℱ_B_star, hℱ_B_hom⟩ := h𝒮₂_hom B hB𝒮₂
  set 𝒜₂ := partialPermsCard (t - 1) (t - 2)
  let T : Finset (Fin (t - 1) × Fin (t - 1)) := S \ B
  have hT_pos : 1 ≤ #T := by
    have : #S ≤ #B + #T := (Finset.card_le_card fun x hx ↦ by
      by_cases hxB : x ∈ B <;> simp [T, hxB, hx]).trans (Finset.card_union_le B T)
    omega
  have hT_le : #T ≤ 3 := (Finset.card_le_card Finset.sdiff_subset).trans hS_card.le
  have hLHS_one : (#((ℱ_B.linkAt B).linkAt T) : ℝ) / (#(ℱ_B.linkAt B) : ℝ) = 1 := by
    have hlink_sub : ∀ P ∈ ℱ_B.linkAt B, T ⊆ P := fun P hP ↦ by
      obtain ⟨_, hPB_mem⟩ := Finset.mem_linkAt.mp hP
      have hS_sub : S ⊆ P ∪ B := (Finset.mem_starAt.mp (hℱ_B_sub hPB_mem)).2
      intro x hx; obtain ⟨hxS, hxnB⟩ := Finset.mem_sdiff.mp hx
      exact (Finset.mem_union.mp (hS_sub hxS)).resolve_right hxnB
    have heq : (ℱ_B.linkAt B).starAt T = ℱ_B.linkAt B := by
      ext P; simp only [Finset.mem_starAt]; exact ⟨And.left, fun hP ↦ ⟨hP, hlink_sub P hP⟩⟩
    rw [Finset.card_linkAt, heq]
    exact div_self (Nat.cast_pos.mpr ((isHomogeneous_iff.mp hℱ_B_hom).2.2.1.card_pos)).ne'
  have hhom_T := (isHomogeneous_iff.mp hℱ_B_hom).2.2.2.2 T
  rw [hLHS_one] at hhom_T
  obtain ⟨Q₀, hQ₀⟩ := hℱ_B_ne
  obtain ⟨_, hQ₀_pp⟩ := mem_partialPermsCard.mp (Finset.starAt_subset _ _ (hℱ_B_sub hQ₀))
  have hBQ₀ : B ⊆ Q₀ := (Finset.mem_starAt.mp (hℱ_B_star ▸ hQ₀)).2
  have hSQ₀ : S ⊆ Q₀ := (Finset.mem_starAt.mp (hℱ_B_sub hQ₀)).2
  have hBT_disj : Disjoint B T := disjoint_sdiff_self_right
  have hBT_card : #(B ∪ T) = #B + #T := Finset.card_union_of_disjoint hBT_disj
  have hcard_B : #(𝒜₂.linkAt B) = (k - #B) * (k - #B).factorial := by
    rw [Finset.card_linkAt]
    have h := card_starAt_partialPermsCard_pred (m := t - 1) (by omega)
      (isPartialPerm_subset hBQ₀ hQ₀_pp) (by omega)
    have hsub : t - 1 - #B = k - #B := by omega
    rw [show 𝒜₂ = partialPermsCard (t - 1) (t - 1 - 1) from h𝒜_eq, h, hsub]
  have hcard_BT : #((𝒜₂.linkAt B).linkAt T) = (k - (#B + #T)) * (k - (#B + #T)).factorial := by
    rw [Finset.card_linkAt, Finset.card_starAt_linkAt_of_disjoint 𝒜₂ hBT_disj]
    have h := card_starAt_partialPermsCard_pred (m := t - 1) (by omega)
      (isPartialPerm_subset (Finset.union_subset hBQ₀ (Finset.sdiff_subset.trans hSQ₀)) hQ₀_pp)
      (by rw [hBT_card]; omega)
    have hsub : t - 1 - #(B ∪ T) = k - (#B + #T) := by rw [hBT_card]; omega
    rw [show 𝒜₂ = partialPermsCard (t - 1) (t - 1 - 1) from h𝒜_eq, h, hsub]
  have hfac_pow : (k / 2) ^ #T * (k - (#B + #T)).factorial ≤ (k - #B).factorial := by
    have hstep : ∀ d : ℕ, d ≤ #T → (k / 2) ^ d * (k - (#B + d)).factorial ≤ (k - #B).factorial :=
      fun d hd ↦ by
        induction d with
        | zero => simp
        | succ d ih =>
          have hfac : (k - (#B + d)).factorial =
              (k - (#B + d)) * (k - (#B + (d + 1))).factorial := by
            rw [← Nat.mul_factorial_pred (by omega : k - (#B + d) ≠ 0),
              show k - (#B + d) - 1 = k - (#B + (d + 1)) by omega]
          have hkm : k / 2 ≤ k - (#B + d) := by omega
          calc (k / 2) ^ (d + 1) * (k - (#B + (d + 1))).factorial
              = (k / 2) ^ d * ((k / 2) * (k - (#B + (d + 1))).factorial) := by
                  rw [pow_succ]; ring
            _ ≤ (k / 2) ^ d * ((k - (#B + d)) * (k - (#B + (d + 1))).factorial) := by gcongr
            _ = (k / 2) ^ d * (k - (#B + d)).factorial := by rw [hfac]
            _ ≤ (k - #B).factorial := ih (by omega)
    exact hstep #T le_rfl
  have hmul_nat :
      (k / 2) ^ #T * ((k - (#B + #T)) * (k - (#B + #T)).factorial) ≤
        (k - #B) * (k - #B).factorial := by
    calc (k / 2) ^ #T * ((k - (#B + #T)) * (k - (#B + #T)).factorial)
        = (k - (#B + #T)) * ((k / 2) ^ #T * (k - (#B + #T)).factorial) := by ring
      _ ≤ (k - #B) * (k - #B).factorial := Nat.mul_le_mul (by omega) hfac_pow
  have hratio_le : (#((𝒜₂.linkAt B).linkAt T) : ℝ) / (#(𝒜₂.linkAt B) : ℝ) ≤
      ((k / 2 : ℕ) : ℝ)⁻¹ ^ #T := by
    rw [hcard_BT, hcard_B, inv_pow, inv_eq_one_div, div_le_div_iff₀
      (by exact_mod_cast Nat.mul_pos (by omega : 0 < k - #B) (Nat.factorial_pos _))
      (by exact_mod_cast pow_pos (by omega : 0 < k / 2) #T), one_mul, mul_comm]
    exact_mod_cast hmul_nat
  have hk_half_pos : (0 : ℝ) < ((k / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k / 2)
  have hτ₂_lt : τ₂ < ((k / 2 : ℕ) : ℝ) := by
    have hk_div : (k : ℝ) ≤ 3 * ((k / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k ≤ 3 * (k / 2))
    have hL2_gt : (3 : ℝ) < (Real.logb 1.01 n) ^ 2 := by nlinarith
    dsimp [τ₂]; rw [div_lt_iff₀ (pow_pos hL_pos 2)]; nlinarith
  have hpow_lt : (τ₂ * ((k / 2 : ℕ) : ℝ)⁻¹) ^ #T < 1 :=
    pow_lt_one₀ (by positivity) (by rw [← div_eq_mul_inv, div_lt_one hk_half_pos]; exact hτ₂_lt)
      (by omega)
  have hcontr : (1 : ℝ) < 1 := by
    calc (1 : ℝ) ≤ τ₂ ^ #T * ((#((𝒜₂.linkAt B).linkAt T) : ℝ) / (#(𝒜₂.linkAt B) : ℝ)) := hhom_T
      _ ≤ τ₂ ^ #T * ((k / 2 : ℕ) : ℝ)⁻¹ ^ #T := by gcongr
      _ = (τ₂ * ((k / 2 : ℕ) : ℝ)⁻¹) ^ #T := (mul_pow _ _ _).symm
      _ < 1 := hpow_lt
  exact lt_irrefl 1 hcontr

end HomogeneousSpreadApprox

/-! ### 4. Cross-Intersection of Cores and Remainder Bounds -/

section CrossIntersectingCores

private lemma card_sdiff_biUnion_starAt_le {α β : Type*} [DecidableEq α]
    {𝒜 𝒢 𝒢' : Finset (Finset α)} {τ ratio : ℝ} (h𝒢_pos : 0 < (#𝒢 : ℝ))
    (hhom : IsHomogeneous 𝒜 τ 𝒢) {S : Finset β} (g : β → α)
    (hcov : 𝒢 \ 𝒢' ⊆ S.biUnion fun b ↦ 𝒢.starAt {g b})
    (hratio : ∀ b ∈ S, (#(𝒜.starAt {g b}) : ℝ) / (#𝒜 : ℝ) ≤ ratio) :
    (#(𝒢 \ 𝒢') : ℝ) ≤ (#S : ℝ) * (τ * ratio) * (#𝒢 : ℝ) := by
  have hτ_nn : 0 ≤ τ := by linarith [(isHomogeneous_iff.mp hhom).2.1]
  have hstar_le : ∀ b ∈ S, (#(𝒢.starAt {g b}) : ℝ) ≤ τ * ratio * (#𝒢 : ℝ) := fun b hb ↦ by
    have h1 := (isHomogeneous_iff.mp hhom).2.2.2.2 {g b}
    rw [Finset.card_linkAt, Finset.card_linkAt, Finset.card_singleton, pow_one,
      div_le_iff₀ h𝒢_pos] at h1
    calc (#(𝒢.starAt {g b}) : ℝ)
        ≤ τ * ((#(𝒜.starAt {g b}) : ℝ) / (#𝒜 : ℝ)) * (#𝒢 : ℝ) := h1
      _ ≤ τ * ratio * (#𝒢 : ℝ) := by gcongr; exact hratio b hb
  have hcard : (#(𝒢 \ 𝒢') : ℝ) ≤ ∑ b ∈ S, (#(𝒢.starAt {g b}) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  exact hcard.trans ((Finset.sum_le_sum hstar_le).trans_eq (by
    rw [Finset.sum_const, nsmul_eq_mul]; ring))

private lemma isRSpread_of_homogeneous_filter {α : Type*} [DecidableEq α]
    {𝒜 𝒢 𝒢' : Finset (Finset α)} {τ R c : ℝ} (h𝒜 : 𝒜.IsRSpread R)
    (h𝒢 : IsHomogeneous 𝒜 τ 𝒢) (hsub : 𝒢' ⊆ 𝒢) (hne : 𝒢'.Nonempty) (hc : 1 ≤ c)
    (hcard : (#𝒢 : ℝ) ≤ c * (#𝒢' : ℝ)) : 𝒢'.IsRSpread (R / (c * τ)) := by
  have hR : 0 < R := h𝒜.1
  have hτ : 1 < τ := (isHomogeneous_iff.mp h𝒢).2.1
  have h𝒢_pos : (0 : ℝ) < (#𝒢 : ℝ) := Nat.cast_pos.mpr (isHomogeneous_iff.mp h𝒢).2.2.1.card_pos
  have h𝒜_pos : (0 : ℝ) < (#𝒜 : ℝ) := Nat.cast_pos.mpr (isHomogeneous_iff.mp h𝒢).2.2.2.1.card_pos
  have hcτ : 0 < c * τ := by positivity
  rw [Finset.isRSpread_iff]
  refine ⟨div_pos hR hcτ, hne, fun X ↦ ?_⟩
  by_cases hX0 : X = ∅
  · subst hX0; simp
  · have hX_pos : 1 ≤ #X := Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr
      (Finset.nonempty_iff_ne_empty.mpr hX0))
    have hc_pow : c ≤ c ^ #X := le_self_pow₀ hc (by omega)
    have hG'_le : (#(𝒢'.starAt X) : ℝ) ≤ (#(𝒢.starAt X) : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.starAt_mono hsub X)
    have hG_bound : (#(𝒢.starAt X) : ℝ) ≤ τ ^ #X * R⁻¹ ^ #X * (#𝒢 : ℝ) := by
      have h1 := (isHomogeneous_iff.mp h𝒢).2.2.2.2 X
      rw [Finset.card_linkAt, Finset.card_linkAt, div_le_iff₀ h𝒢_pos] at h1
      have h3 : (#(𝒜.starAt X) : ℝ) / (#𝒜 : ℝ) ≤ R⁻¹ ^ #X := by
        rw [div_le_iff₀ h𝒜_pos]; exact h𝒜.2.2 X
      calc (#(𝒢.starAt X) : ℝ) ≤ τ ^ #X * ((#(𝒜.starAt X) : ℝ) / (#𝒜 : ℝ)) * (#𝒢 : ℝ) := h1
        _ ≤ τ ^ #X * R⁻¹ ^ #X * (#𝒢 : ℝ) := by gcongr
    have hinv_eq : (R / (c * τ))⁻¹ ^ #X = c ^ #X * τ ^ #X * R⁻¹ ^ #X := by
      rw [inv_div, div_eq_mul_inv, mul_pow, mul_pow]
    calc (#(𝒢'.starAt X) : ℝ) ≤ (#(𝒢.starAt X) : ℝ) := hG'_le
      _ ≤ τ ^ #X * R⁻¹ ^ #X * (#𝒢 : ℝ) := hG_bound
      _ ≤ τ ^ #X * R⁻¹ ^ #X * (c * (#𝒢' : ℝ)) := by gcongr
      _ ≤ τ ^ #X * R⁻¹ ^ #X * (c ^ #X * (#𝒢' : ℝ)) := by gcongr
      _ = (R / (c * τ))⁻¹ ^ #X * (#𝒢' : ℝ) := by rw [hinv_eq]; ring

private lemma isRSpread_image_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) {r : ℝ} {ℱ : Finset (Finset α)} (hℱ : ℱ.IsRSpread r) :
    (ℱ.image (Finset.map f)).IsRSpread r := by
  rw [Finset.isRSpread_iff] at hℱ ⊢
  refine ⟨hℱ.1, hℱ.2.1.image _, fun Y ↦ ?_⟩
  by_cases hYne : ((ℱ.image (Finset.map f)).starAt Y).Nonempty
  · obtain ⟨Z, hZ⟩ := hYne
    obtain ⟨hZ_mem, hYZ⟩ := Finset.mem_starAt.mp hZ
    obtain ⟨B₀, _, rfl⟩ := Finset.mem_image.mp hZ_mem
    let Y₀ : Finset α := B₀.filter fun x ↦ f x ∈ Y
    have hY_eq : Y = Y₀.map f := by
      ext y; simp only [Finset.mem_map, Y₀, Finset.mem_filter]
      refine ⟨fun hy ↦ ?_, fun ⟨x, ⟨_, hxY⟩, hfx⟩ ↦ hfx ▸ hxY⟩
      obtain ⟨x, hxB, hfx⟩ := Finset.mem_map.mp (hYZ hy)
      exact ⟨x, ⟨hxB, hfx.symm ▸ hy⟩, hfx⟩
    have hcardY : #Y₀ = #Y := by rw [hY_eq, Finset.card_map]
    have hsub_star : (ℱ.image (Finset.map f)).starAt Y ⊆ (ℱ.starAt Y₀).image (Finset.map f) := by
      intro W hW
      obtain ⟨hWm, hYW⟩ := Finset.mem_starAt.mp hW
      obtain ⟨B, hBF, rfl⟩ := Finset.mem_image.mp hWm
      rw [hY_eq, Finset.map_subset_map] at hYW
      exact Finset.mem_image_of_mem _ (Finset.mem_starAt.mpr ⟨hBF, hYW⟩)
    calc (#((ℱ.image (Finset.map f)).starAt Y) : ℝ)
        ≤ (#((ℱ.starAt Y₀).image (Finset.map f)) : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub_star
      _ = (#(ℱ.starAt Y₀) : ℝ) := by
          rw [Finset.card_image_of_injective _ (Finset.map_injective f)]
      _ ≤ r⁻¹ ^ #Y₀ * (#ℱ : ℝ) := hℱ.2.2 Y₀
      _ = r⁻¹ ^ #Y * (#(ℱ.image (Finset.map f)) : ℝ) := by
          rw [hcardY, Finset.card_image_of_injective _ (Finset.map_injective f)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hYne, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hℱ.1.le) #Y) (Nat.cast_nonneg _)

private lemma stoeckl_half_gt_half {X : Type*} [Fintype X] [DecidableEq X]
    {k_bd N : ℕ} {r : ℝ} {ℱ : Finset (Finset X)} (hk : 1 ≤ k_bd) (hkN : k_bd < N)
    (hr : 256 * (2 * ((Nat.log 2 N + 2 : ℕ) : ℝ)) ≤ r)
    (hℱ_sp : ℱ.IsRSpread r) (hℱ_bd : ∀ F ∈ ℱ, #F ≤ k_bd) :
    (1 / 2 : ℝ) <
      BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) {W : Finset X | ∃ F ∈ ℱ, F ⊆ W} := by
  let m : ℕ := Nat.log 2 N + 2
  let δ : ℝ := 1 / (2 * (m : ℝ))
  have hm : 1 ≤ m := by omega
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hmδ_eq : (m : ℝ) * δ = 1 / 2 := by dsimp [δ]; field_simp
  have hrδ_ge : 256 ≤ r * δ := by
    rw [show r * δ = r / (2 * (m : ℝ)) by dsimp [δ]; ring, le_div_iff₀ (by positivity)]
    exact hr
  have hlog_ge : 8 ≤ Real.logb 2 (r * δ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    have h28 : (2 : ℝ) ^ (8 : ℝ) = 256 := by norm_num
    linarith
  have hbase_le : 2 / Real.logb 2 (r * δ) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hN_lt : (k_bd : ℝ) < (2 : ℝ) ^ (Nat.log 2 N + 1) := by
    exact_mod_cast hkN.trans (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N)
  have hpow_le : (1 / 4 : ℝ) ^ (Nat.log 2 N + 2) * (2 : ℝ) ^ (Nat.log 2 N + 1) ≤ 1 / 8 := by
    induction Nat.log 2 N with
    | zero => norm_num
    | succ a ih =>
      calc (1 / 4 : ℝ) ^ (a + 1 + 2) * (2 : ℝ) ^ (a + 1 + 1)
          = (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ (a + 2) * (2 : ℝ) ^ (a + 1)) := by
            rw [show a + 1 + 2 = (a + 2) + 1 by omega, show a + 1 + 1 = (a + 1) + 1 by omega,
              pow_succ, pow_succ]; ring
        _ ≤ (1 / 2 : ℝ) * (1 / 8 : ℝ) := by gcongr
        _ ≤ 1 / 8 := by norm_num
  have hterm_lt : (2 / Real.logb 2 (r * δ)) ^ m * (k_bd : ℝ) < 1 / 2 := by
    have h0 : 0 ≤ 2 / Real.logb 2 (r * δ) := div_nonneg (by norm_num) (by linarith)
    calc (2 / Real.logb 2 (r * δ)) ^ m * (k_bd : ℝ)
        ≤ (1 / 4 : ℝ) ^ m * (k_bd : ℝ) := by gcongr
      _ < (1 / 4 : ℝ) ^ (Nat.log 2 N + 2) * (2 : ℝ) ^ (Nat.log 2 N + 1) := by gcongr
      _ ≤ 1 / 8 := hpow_le
      _ < 1 / 2 := by norm_num
  have hst := stoeckl_spread_lemma hk hm hδ (by linarith) (by linarith) hℱ_sp hℱ_bd
  rw [hmδ_eq] at hst; linarith

private lemma exists_disjoint_of_pBiasedMeasure_half_gt {X : Type*} [Fintype X]
    {ℱ₁ ℱ₂ : Finset (Finset X)}
    (h₁ : (1 / 2 : ℝ) < BooleanFunction.pBiasedMeasure (1 / 2 : ℝ)
      {W : Finset X | ∃ F ∈ ℱ₁, F ⊆ W})
    (h₂ : (1 / 2 : ℝ) < BooleanFunction.pBiasedMeasure (1 / 2 : ℝ)
      {W : Finset X | ∃ F ∈ ℱ₂, F ⊆ W}) :
    ∃ F₁ ∈ ℱ₁, ∃ F₂ ∈ ℱ₂, Disjoint F₁ F₂ := by
  classical
  let 𝒰₁ : Set (Finset X) := {W : Finset X | ∃ F ∈ ℱ₁, F ⊆ W}
  let 𝒰₂ : Set (Finset X) := {W : Finset X | ∃ F ∈ ℱ₂, F ⊆ W}
  let 𝒰₂' : Set (Finset X) := {W : Finset X | Wᶜ ∈ 𝒰₂}
  have hcompl_eq : BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) 𝒰₂' =
      BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) 𝒰₂ := by
    rw [BooleanFunction.pBiasedMeasure_half, BooleanFunction.pBiasedMeasure_half]
    congr 1
    exact congrArg Nat.cast (Finset.card_bij (fun W _ ↦ Wᶜ)
      (fun W hW ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hW).2⟩)
      (fun _ _ _ _ h ↦ compl_inj_iff.mp h)
      fun W hW ↦ ⟨Wᶜ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change (Wᶜ)ᶜ ∈ 𝒰₂; rw [compl_compl]; exact (Finset.mem_filter.mp hW).2⟩, compl_compl W⟩)
  have hsum := BooleanFunction.pBiasedMeasure_union_add_inter (1 / 2 : ℝ) 𝒰₁ 𝒰₂'
  have hle1 := BooleanFunction.pBiasedMeasure_le_one (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
    (𝒰₁ ∪ 𝒰₂')
  have hinter_pos : 0 < BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) (𝒰₁ ∩ 𝒰₂') := by linarith
  have hinter_ne : (𝒰₁ ∩ 𝒰₂').Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, BooleanFunction.pBiasedMeasure_empty] at hinter_pos
    exact lt_irrefl 0 hinter_pos
  obtain ⟨W, ⟨F₁, hF₁, hF₁W⟩, ⟨F₂, hF₂, hF₂W⟩⟩ := hinter_ne
  exact ⟨F₁, hF₁, F₂, hF₂, disjoint_compl_right.mono hF₁W hF₂W⟩

/-- **Cross-intersection of cores**: any `𝒮₁` and `𝒮₂` satisfying the size and
link-homogeneity conditions of `thmapprox` for cross-intersecting families `ℱ₁, ℱ₂` must
themselves be cross-intersecting. -/
theorem leminters {n k t : ℕ} (hn : 2 ^ 1000 ≤ n) (hkn_sq : n ≤ 10000 * k ^ 2)
    (hk_le : k ≤ n - 3) (hkt : k < t) (htk : t ≤ 4 * k) (htn : t ≤ n)
    {ℱ₁ : Finset (Finset (Fin (n - 1) × Fin (n - 1)))}
    (hℱ₁_sub : ℱ₁ ⊆ BooleanFunction.perfectMatchingGraphs (n - 1))
    {ℱ₂ : Finset (Finset (Fin (t - 1) × Fin (t - 1)))}
    (hℱ₂_sub : ℱ₂ ⊆ partialPermsCard (t - 1) (t - 2))
    (hcross : ∀ A₁ ∈ ℱ₁, ∀ A₂ ∈ ℱ₂,
      ¬ Disjoint A₁ (A₂.map (embedTopLeft (by omega : t - 1 ≤ n - 1))))
    {𝒮₁ : Finset (Finset (Fin (n - 1) × Fin (n - 1)))}
    {𝒮₂ : Finset (Finset (Fin (t - 1) × Fin (t - 1)))}
    (h𝒮₁_sz : ∀ B ∈ 𝒮₁, #B ≤ Nat.ceil (10 * Real.logb 1.01 n))
    (h𝒮₂_sz : ∀ B ∈ 𝒮₂, #B ≤ Nat.ceil (1.1 * ((t : ℝ) - k)))
    (h𝒮₁_hom : ∀ B ∈ 𝒮₁, ∃ ℱ_B ⊆ ℱ₁, ℱ_B.Nonempty ∧ ℱ_B.starAt B = ℱ_B ∧
      IsHomogeneous ((BooleanFunction.perfectMatchingGraphs (n - 1)).linkAt B) 1.01
        (ℱ_B.linkAt B))
    (h𝒮₂_hom : ∀ B ∈ 𝒮₂, ∃ ℱ_B ⊆ ℱ₂, ℱ_B.Nonempty ∧ ℱ_B.starAt B = ℱ_B ∧
      IsHomogeneous ((partialPermsCard (t - 1) (t - 2)).linkAt B)
        ((k : ℝ) / (Real.logb 1.01 n) ^ 2) (ℱ_B.linkAt B)) :
    ∀ A₁ ∈ 𝒮₁, ∀ A₂ ∈ 𝒮₂,
      ¬ Disjoint A₁ (A₂.map (embedTopLeft (by omega : t - 1 ≤ n - 1))) := by
  intro A₁ hA₁ A₂ hA₂ hdisj
  classical
  let emb := embedTopLeft (by omega : t - 1 ≤ n - 1)
  let A₂_lift : Finset (Fin (n - 1) × Fin (n - 1)) := A₂.map emb
  obtain ⟨ℱ_A₁, hℱ₁_B, hℱ₁_ne, hℱ₁_star, hℱ₁_hom⟩ := h𝒮₁_hom A₁ hA₁
  obtain ⟨ℱ_A₂, hℱ₂_B, hℱ₂_ne, hℱ₂_star, hℱ₂_hom⟩ := h𝒮₂_hom A₂ hA₂
  set 𝒜₁ := BooleanFunction.perfectMatchingGraphs (n - 1)
  set 𝒜₂ := partialPermsCard (t - 1) (t - 2)
  let 𝒢₁ := ℱ_A₁.linkAt A₁; let 𝒢₂ := ℱ_A₂.linkAt A₂
  let 𝒢'₁ := 𝒢₁.filter fun B ↦ Disjoint B A₂_lift
  let 𝒢'₂ := 𝒢₂.filter fun B ↦ Disjoint (B.map emb) A₁
  have hn_10 : 2 ^ 10 ≤ n := two_pow_ge_of_1000 hn (by norm_num)
  have hL_ge : (69000 : ℝ) ≤ Real.logb 1.01 n := logb_lower_bound hn
  have hL_pos : 0 < Real.logb 1.01 n := by linarith
  have hmaster := master_poly_logb_le_k hn hkn_sq
  have hk_ge_100 : 100 ≤ k := by
    have hL26 : (1 : ℝ) ≤ (Real.logb 1.01 n) ^ 26 := one_le_pow₀ (by linarith)
    have h411 : (100 : ℝ) ≤ (4 : ℝ) ^ 11 := by norm_num
    have hkR : (100 : ℝ) ≤ (k : ℝ) := by nlinarith
    exact_mod_cast hkR
  have hk_real : (100 : ℝ) ≤ k := by exact_mod_cast hk_ge_100
  have h10L_le : 10 * Real.logb 1.01 n + 2 ≤ 0.01 * (n : ℝ) := by
    have hpow : Real.logb 1.01 n ≤ (Real.logb 1.01 n) ^ 26 :=
      le_self_pow₀ (by linarith) (by omega)
    have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le.trans (Nat.sub_le n 3)
    nlinarith
  have hA₁_sz : (#A₁ : ℝ) ≤ 10 * Real.logb 1.01 n + 1 :=
    (Nat.cast_le (α := ℝ) |>.mpr (h𝒮₁_sz A₁ hA₁)).trans
      (Nat.ceil_lt_add_one (by positivity)).le
  have hA₂_sz : (#A₂ : ℝ) ≤ 1.1 * ((t : ℝ) - k) + 1 := by
    have hsub_nn : 0 ≤ 1.1 * ((t : ℝ) - k) := by
      have : (k : ℝ) ≤ t := by exact_mod_cast hkt.le
      linarith
    exact (Nat.cast_le (α := ℝ) |>.mpr (h𝒮₂_sz A₂ hA₂)).trans
      (Nat.ceil_lt_add_one hsub_nn).le
  have hA₂_le_083n : (#A₂ : ℝ) ≤ 0.83 * (n : ℝ) := by
    have h4tk : 4 * (t - k) ≤ 3 * n := by omega
    have h4R : (4 : ℝ) * ((t - k : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast h4tk
    rw [Nat.cast_sub hkt.le] at h4R
    have hnR : (200 : ℝ) ≤ n := by exact_mod_cast (by omega : 200 ≤ n)
    linarith
  have h𝒢₁_pos : (0 : ℝ) < (#𝒢₁ : ℝ) :=
    Nat.cast_pos.mpr (isHomogeneous_iff.mp hℱ₁_hom).2.2.1.card_pos
  have h𝒜₁_ne : (𝒜₁.linkAt A₁).Nonempty := (isHomogeneous_iff.mp hℱ₁_hom).2.2.2.1
  have hnA₁_ge : 0.99 * (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) - #A₁ := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; linarith
  have hnA₁_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) - #A₁ := by
    have : (200 : ℝ) ≤ n := by exact_mod_cast (by omega : 200 ≤ n)
    linarith
  have h𝒢₁_diff : (#(𝒢₁ \ 𝒢'₁) : ℝ) ≤ (17 / 20 : ℝ) * (#𝒢₁ : ℝ) := by
    have hcov : 𝒢₁ \ 𝒢'₁ ⊆ A₂_lift.biUnion fun x ↦ 𝒢₁.starAt {x} := by
      intro B hB; obtain ⟨hB₁, hBn⟩ := Finset.mem_sdiff.mp hB
      obtain ⟨x, hxB, hxA₂⟩ := Finset.not_disjoint_iff.mp
        (fun hd ↦ hBn (Finset.mem_filter.mpr ⟨hB₁, hd⟩))
      exact Finset.mem_biUnion.mpr ⟨x, hxA₂, Finset.mem_starAt.mpr
        ⟨hB₁, Finset.singleton_subset_iff.mpr hxB⟩⟩
    have hbd := card_sdiff_biUnion_starAt_le h𝒢₁_pos hℱ₁_hom
      (fun x : Fin (n - 1) × Fin (n - 1) ↦ x) hcov
      (fun x _ ↦ linkAt_perfectMatchingGraphs_singleton_ratio h𝒜₁_ne x)
    have hA₂_lift_card : (#A₂_lift : ℝ) = (#A₂ : ℝ) := by dsimp [A₂_lift]; rw [Finset.card_map]
    have hfrac : (#A₂_lift : ℝ) * (1.01 * (1 / (((n - 1 : ℕ) : ℝ) - #A₁))) ≤ 17 / 20 := by
      rw [hA₂_lift_card]
      calc (#A₂ : ℝ) * (1.01 * (1 / (((n - 1 : ℕ) : ℝ) - #A₁)))
          ≤ (0.83 * (n : ℝ)) * (1.01 * (1 / (0.99 * (n : ℝ)))) := by gcongr
        _ = (0.83 * 1.01 / 0.99 : ℝ) := by
            have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
            field_simp
        _ ≤ 17 / 20 := by norm_num
    exact hbd.trans (mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _))
  have h𝒢'₁_card : (#𝒢₁ : ℝ) ≤ (20 / 3 : ℝ) * (#𝒢'₁ : ℝ) := by
    have hsplit : (#𝒢'₁ : ℝ) + (#(𝒢₁ \ 𝒢'₁) : ℝ) = (#𝒢₁ : ℝ) := by
      exact_mod_cast (add_comm (#𝒢'₁) #(𝒢₁ \ 𝒢'₁) ▸
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _))
    linarith
  have h𝒢'₁_ne : 𝒢'₁.Nonempty := by
    rw [← Finset.card_pos]; by_contra h0; have : #𝒢'₁ = 0 := by omega
    rw [this, Nat.cast_zero, mul_zero] at h𝒢'₁_card; linarith
  have h𝒜₂_eq : partialPermsCard (t - 1) (t - 2) = partialPermsCard (t - 1) (t - 1 - 1) := by
    rw [Nat.sub_sub]
  have h𝒢₂_pos : (0 : ℝ) < (#𝒢₂ : ℝ) :=
    Nat.cast_pos.mpr (isHomogeneous_iff.mp hℱ₂_hom).2.2.1.card_pos
  have h𝒜₂_ne : ((partialPermsCard (t - 1) (t - 1 - 1)).linkAt A₂).Nonempty := by
    have := (isHomogeneous_iff.mp hℱ₂_hom).2.2.2.1; rwa [← h𝒜₂_eq]
  have h𝒜₂_link_sp := isRSpread_linkAt_partialPermsCard_pred (m := t - 1) (by omega) h𝒜₂_ne
  have htA₂_ge : 0.7 * (k : ℝ) - 2 ≤ ((t - 1 : ℕ) : ℝ) - #A₂ := by
    have ht1 : (t : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast htk
    rw [Nat.cast_sub (by omega : 1 ≤ t)]; push_cast; linarith
  have htA₂_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) - #A₂ := by linarith
  let S_pre : Finset (Fin (t - 1) × Fin (t - 1)) := Finset.univ.filter fun y ↦ emb y ∈ A₁
  have hS_pre_le : #S_pre ≤ #A₁ := by
    rw [← Finset.card_image_of_injective S_pre emb.injective]
    exact Finset.card_le_card fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hy).2
  have h𝒢₂_diff : (#(𝒢₂ \ 𝒢'₂) : ℝ) ≤ (1 / 2 : ℝ) * (#𝒢₂ : ℝ) := by
    have hcov : 𝒢₂ \ 𝒢'₂ ⊆ S_pre.biUnion fun y ↦ 𝒢₂.starAt {y} := by
      intro B hB; obtain ⟨hB₂, hBn⟩ := Finset.mem_sdiff.mp hB
      obtain ⟨x, hxB, hxA₁⟩ := Finset.not_disjoint_iff.mp
        (fun hd ↦ hBn (Finset.mem_filter.mpr ⟨hB₂, hd⟩))
      obtain ⟨y, hyB, rfl⟩ := Finset.mem_map.mp hxB
      exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA₁⟩,
        Finset.mem_starAt.mpr ⟨hB₂, Finset.singleton_subset_iff.mpr hyB⟩⟩
    have hratio_y : ∀ y ∈ S_pre, (#(𝒜₂.linkAt A₂ |>.starAt {y}) : ℝ) / (#(𝒜₂.linkAt A₂) : ℝ) ≤
        1 / (((t - 1 : ℕ) : ℝ) - #A₂) := fun y _ ↦ by
      have h := linkAt_partialPermsCard_singleton_ratio (m := t - 1) (by omega) h𝒜₂_ne y
      rwa [← h𝒜₂_eq] at h
    have hbd := card_sdiff_biUnion_starAt_le h𝒢₂_pos hℱ₂_hom
      (fun y : Fin (t - 1) × Fin (t - 1) ↦ y) hcov hratio_y
    have hS_le_R : (#S_pre : ℝ) ≤ 10 * Real.logb 1.01 n + 1 :=
      (Nat.cast_le (α := ℝ) |>.mpr hS_pre_le).trans hA₁_sz
    have hfrac : (#S_pre : ℝ) * ((k : ℝ) / (Real.logb 1.01 n) ^ 2 *
        (1 / (((t - 1 : ℕ) : ℝ) - #A₂))) ≤ 1 / 2 := by
      have h1 : (10 * Real.logb 1.01 n + 1) / (Real.logb 1.01 n) ^ 2 ≤ 1 / 4 := by
        rw [div_le_iff₀ (pow_pos hL_pos 2)]; nlinarith
      have h2 : (#S_pre : ℝ) * ((k : ℝ) / (Real.logb 1.01 n) ^ 2) ≤ (1 / 4 : ℝ) * (k : ℝ) := by
        calc (#S_pre : ℝ) * ((k : ℝ) / (Real.logb 1.01 n) ^ 2)
            ≤ (10 * Real.logb 1.01 n + 1) * ((k : ℝ) / (Real.logb 1.01 n) ^ 2) := by gcongr
          _ = ((10 * Real.logb 1.01 n + 1) / (Real.logb 1.01 n) ^ 2) * (k : ℝ) := by ring
          _ ≤ (1 / 4 : ℝ) * (k : ℝ) := by gcongr
      rw [← mul_assoc, ← mul_div_assoc, mul_one, div_le_iff₀ htA₂_pos]; linarith
    exact hbd.trans (mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _))
  have h𝒢'₂_card : (#𝒢₂ : ℝ) ≤ 2 * (#𝒢'₂ : ℝ) := by
    have hsplit : (#𝒢'₂ : ℝ) + (#(𝒢₂ \ 𝒢'₂) : ℝ) = (#𝒢₂ : ℝ) := by
      exact_mod_cast (add_comm (#𝒢'₂) #(𝒢₂ \ 𝒢'₂) ▸
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _))
    linarith
  have h𝒢'₂_ne : 𝒢'₂.Nonempty := by
    rw [← Finset.card_pos]; by_contra h0; have : #𝒢'₂ = 0 := by omega
    rw [this, Nat.cast_zero, mul_zero] at h𝒢'₂_card; linarith
  have hA₁_quarter : #A₁ ≤ (n - 1) / 4 := by
    have h1 : (4 : ℝ) * (#A₁ : ℝ) ≤ (n - 1 : ℕ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; linarith
    have h2 : 4 * #A₁ ≤ n - 1 := by exact_mod_cast h1
    omega
  have h𝒜₁_link_sp : (𝒜₁.linkAt A₁).IsRSpread (((n - 1 : ℕ) : ℝ) / 4) :=
    (isRQSpread_iff.mp (isRQSpread_perfectMatchingGraphs (n := n - 1) (by omega))).2
      A₁ hA₁_quarter h𝒜₁_ne
  have h𝒢'₁_sp : 𝒢'₁.IsRSpread ((((n - 1 : ℕ) : ℝ) / 4) / ((20 / 3 : ℝ) * 1.01)) :=
    isRSpread_of_homogeneous_filter h𝒜₁_link_sp hℱ₁_hom (Finset.filter_subset _ _) h𝒢'₁_ne
      (by norm_num) h𝒢'₁_card
  have h𝒜₂_link_sp' : (𝒜₂.linkAt A₂).IsRSpread (0.25 * (k : ℝ)) := by
    have hsp := h𝒜₂_link_sp.1
    rw [← h𝒜₂_eq] at hsp
    have he_le : 0.25 * (k : ℝ) ≤ (((t - 1 : ℕ) : ℝ) - #A₂) / Real.exp 1 := by
      rw [le_div_iff₀ (Real.exp_pos 1)]; nlinarith [Real.exp_one_lt_d9, htA₂_ge, hk_real]
    exact hsp.of_le (by positivity) he_le
  have h𝒢'₂_sp : 𝒢'₂.IsRSpread ((1 / 8 : ℝ) * (Real.logb 1.01 n) ^ 2) := by
    have hsp := isRSpread_of_homogeneous_filter h𝒜₂_link_sp' hℱ₂_hom (Finset.filter_subset _ _)
      h𝒢'₂_ne (by norm_num) h𝒢'₂_card
    have heq : (0.25 * (k : ℝ)) / (2 * ((k : ℝ) / (Real.logb 1.01 n) ^ 2)) =
        (1 / 8 : ℝ) * (Real.logb 1.01 n) ^ 2 := by
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      have hL_ne : Real.logb 1.01 n ≠ 0 := by linarith
      field_simp; ring
    rwa [heq] at hsp
  let 𝒢'₂_lift := 𝒢'₂.image (Finset.map emb)
  have h1_gt : (1 / 2 : ℝ) < BooleanFunction.pBiasedMeasure (1 / 2 : ℝ)
      {W : Finset (Fin (n - 1) × Fin (n - 1)) | ∃ F ∈ 𝒢'₁, F ⊆ W} := by
    refine stoeckl_half_gt_half (k_bd := n - 1) (N := n) (by omega) (by omega) ?_ h𝒢'₁_sp ?_
    · have hn_sub : (1 / 2 : ℝ) * (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; linarith
      have h990 : (512 : ℝ) ≤ (2 : ℝ) ^ 990 * ((3 / 80.8 : ℝ) * (1 / 2 : ℝ)) := by
        have h20 : (1048576 : ℝ) ≤ (2 : ℝ) ^ 990 :=
          (by norm_num : (1048576 : ℝ) ≤ (2 : ℝ) ^ 20).trans
            (pow_le_pow_right₀ (by norm_num) (by decide))
        calc (512 : ℝ) ≤ (1048576 : ℝ) * ((3 / 80.8 : ℝ) * (1 / 2 : ℝ)) := by norm_num
          _ ≤ (2 : ℝ) ^ 990 * ((3 / 80.8 : ℝ) * (1 / 2 : ℝ)) := by gcongr
      have hlog_R : ((2 : ℝ) ^ 990) * ((Nat.log 2 n + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
        have hnat := two_pow_990_mul_log_le hn
        have hR : ((2 ^ 990 * (Nat.log 2 n + 2) : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnat
        rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR
      calc 256 * (2 * ((Nat.log 2 n + 2 : ℕ) : ℝ))
          = 512 * ((Nat.log 2 n + 2 : ℕ) : ℝ) := by ring
        _ ≤ ((2 : ℝ) ^ 990 * ((3 / 80.8 : ℝ) * (1 / 2 : ℝ))) *
              ((Nat.log 2 n + 2 : ℕ) : ℝ) := by gcongr
        _ = (3 / 80.8 : ℝ) * ((1 / 2 : ℝ) *
              (((2 : ℝ) ^ 990) * ((Nat.log 2 n + 2 : ℕ) : ℝ))) := by
            rw [mul_comm ((2 : ℝ) ^ 990), mul_assoc ((3 / 80.8 : ℝ) * (1 / 2 : ℝ)), mul_assoc]
        _ ≤ (3 / 80.8 : ℝ) * ((1 / 2 : ℝ) * (n : ℝ)) := by gcongr
        _ ≤ (3 / 80.8 : ℝ) * ((n - 1 : ℕ) : ℝ) := by gcongr
        _ = (((n - 1 : ℕ) : ℝ) / 4) / ((20 / 3 : ℝ) * 1.01) := by ring
    · intro F hF
      have hFA := (Finset.mem_linkAt.mp ((Finset.mem_filter.mp hF).1)).2
      obtain ⟨σ, hσ⟩ := BooleanFunction.mem_perfectMatchingGraphs_iff.mp (hℱ₁_sub (hℱ₁_B hFA))
      calc #F ≤ #(F ∪ A₁) := Finset.card_le_card Finset.subset_union_left
        _ = #(BooleanFunction.permGraph (n - 1) σ) := by rw [hσ]
        _ = n - 1 := BooleanFunction.card_permGraph (n - 1) σ
  have h2_gt : (1 / 2 : ℝ) < BooleanFunction.pBiasedMeasure (1 / 2 : ℝ)
      {W : Finset (Fin (n - 1) × Fin (n - 1)) | ∃ F ∈ 𝒢'₂_lift, F ⊆ W} := by
    refine stoeckl_half_gt_half (k_bd := t - 1) (N := t) (by omega) (by omega) ?_
      (isRSpread_image_map emb h𝒢'₂_sp) ?_
    · have hm_le : Nat.log 2 t + 2 ≤ Nat.log 2 n + 2 :=
        Nat.add_le_add_right (Nat.log_mono_right htn) 2
      have hlog_ge := logb_ge_69_nat_log hn
      have hm_R : (1000 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast nat_log_two_ge_1000 hn
      have hm2_le : ((Nat.log 2 t + 2 : ℕ) : ℝ) ≤ 2 * (Nat.log 2 n : ℝ) := by
        have h1 : ((Nat.log 2 t + 2 : ℕ) : ℝ) ≤ ((Nat.log 2 n + 2 : ℕ) : ℝ) := by
          exact_mod_cast hm_le
        push_cast at h1 ⊢; linarith
      calc 256 * (2 * ((Nat.log 2 t + 2 : ℕ) : ℝ))
          = 512 * ((Nat.log 2 t + 2 : ℕ) : ℝ) := by ring
        _ ≤ 512 * (2 * (Nat.log 2 n : ℝ)) := by gcongr
        _ = 1024 * (Nat.log 2 n : ℝ) := by ring
        _ ≤ (1 / 8 : ℝ) * (69 * (Nat.log 2 n : ℝ)) ^ 2 := by nlinarith
        _ ≤ (1 / 8 : ℝ) * (Real.logb 1.01 n) ^ 2 := by gcongr
    · intro F hF
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hF
      have hBA := (Finset.mem_linkAt.mp ((Finset.mem_filter.mp hB).1)).2
      obtain ⟨hcard, _⟩ := mem_partialPermsCard.mp (hℱ₂_sub (hℱ₂_B hBA))
      rw [Finset.card_map]
      calc #B ≤ #(B ∪ A₂) := Finset.card_le_card Finset.subset_union_left
        _ = t - 2 := hcard
        _ ≤ t - 1 := by omega
  obtain ⟨B₁, hB₁, F₂, hF₂, hdisjB⟩ := exists_disjoint_of_pBiasedMeasure_half_gt h1_gt h2_gt
  obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hF₂
  obtain ⟨hB₁_mem, hB₁_disj⟩ := Finset.mem_filter.mp hB₁
  obtain ⟨hB₂_mem, hB₂_disj⟩ := Finset.mem_filter.mp hB₂
  have hfull_disj : Disjoint (B₁ ∪ A₁) ((B₂ ∪ A₂).map emb) := by
    rw [Finset.map_union, Finset.disjoint_union_left, Finset.disjoint_union_right,
      Finset.disjoint_union_right]
    exact ⟨⟨hdisjB, hB₁_disj⟩, ⟨hB₂_disj.symm, hdisj⟩⟩
  exact hcross (B₁ ∪ A₁) (hℱ₁_B (Finset.mem_linkAt.mp hB₁_mem).2)
    (B₂ ∪ A₂) (hℱ₂_B (Finset.mem_linkAt.mp hB₂_mem).2) hfull_disj

/-- First remainder bound: `1.01 ^ (-(⌈10 * log_{1.01} n⌉ + 1)) * (n - 1)! ≤ (n - 11)!` for
`n ≥ 2 ^ 1000`. -/
theorem rem₁_card_le {n : ℕ} (hn : 2 ^ 1000 ≤ n) :
    (1.01 : ℝ) ^ (- ((Nat.ceil (10 * Real.logb 1.01 n) : ℝ) + 1)) * ((n - 1).factorial : ℝ) ≤
      ((n - 11).factorial : ℝ) := by
  have hn_11 : 11 ≤ n := by have := two_pow_ge_of_1000 hn (by norm_num : 4 ≤ 1000); omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpow_le : (1.01 : ℝ) ^ (- ((Nat.ceil (10 * Real.logb 1.01 n) : ℝ) + 1)) ≤
      (n : ℝ) ^ (- (10 : ℝ)) := by
    have hceil : 10 * Real.logb 1.01 n ≤ (Nat.ceil (10 * Real.logb 1.01 n) : ℝ) + 1 :=
      (Nat.le_ceil _).trans (by linarith)
    calc (1.01 : ℝ) ^ (- ((Nat.ceil (10 * Real.logb 1.01 n) : ℝ) + 1))
        ≤ (1.01 : ℝ) ^ (- (10 * Real.logb 1.01 n)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = ((1.01 : ℝ) ^ Real.logb 1.01 n) ^ (- (10 : ℝ)) := by
          rw [← Real.rpow_mul (by norm_num)]; ring_nf
      _ = (n : ℝ) ^ (- (10 : ℝ)) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
  have hfac_nat : (n - 1).factorial ≤ n ^ 10 * (n - 11).factorial := by
    have hstep : ∀ d : ℕ, d ≤ 10 → (n - 1).factorial ≤ n ^ d * (n - 1 - d).factorial := by
      intro d hd; induction d with
      | zero => simp
      | succ d ih =>
        have hfac : (n - 1 - d).factorial = (n - 1 - d) * (n - 1 - (d + 1)).factorial := by
          rw [← Nat.mul_factorial_pred (by omega : n - 1 - d ≠ 0),
            show n - 1 - d - 1 = n - 1 - (d + 1) by omega]
        calc (n - 1).factorial ≤ n ^ d * (n - 1 - d).factorial := ih (by omega)
          _ = n ^ d * ((n - 1 - d) * (n - 1 - (d + 1)).factorial) := by rw [hfac]
          _ ≤ n ^ d * (n * (n - 1 - (d + 1)).factorial) := by gcongr; omega
          _ = n ^ (d + 1) * (n - 1 - (d + 1)).factorial := by rw [pow_succ]; ring
    simpa [show n - 1 - 10 = n - 11 by omega] using hstep 10 le_rfl
  have hfac_R : ((n - 1).factorial : ℝ) ≤ (n : ℝ) ^ 10 * ((n - 11).factorial : ℝ) := by
    exact_mod_cast hfac_nat
  have hn10_pos : (0 : ℝ) < (n : ℝ) ^ 10 := pow_pos hn_pos 10
  calc (1.01 : ℝ) ^ (- ((Nat.ceil (10 * Real.logb 1.01 n) : ℝ) + 1)) * ((n - 1).factorial : ℝ)
      ≤ (n : ℝ) ^ (- (10 : ℝ)) * ((n - 1).factorial : ℝ) := by gcongr
    _ = ((n - 1).factorial : ℝ) / (n : ℝ) ^ 10 := by
        rw [show (- (10 : ℝ)) = - ((10 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
          Real.rpow_natCast, inv_mul_eq_div]
    _ ≤ ((n : ℝ) ^ 10 * ((n - 11).factorial : ℝ)) / (n : ℝ) ^ 10 := by gcongr
    _ = ((n - 11).factorial : ℝ) := by field_simp

/-- Second remainder bound:
`(k / (log_{1.01} n)^2) ^ (-(⌈1.1 * (t - k)⌉ + 1)) * ((t - 1) * (t - 1)!) ≤ (k - 1)!`. -/
theorem rem₂_card_le {n k t : ℕ} (hn : 2 ^ 1000 ≤ n) (hkn_sq : n ≤ 10000 * k ^ 2)
    (hkt : k < t) (htk : t ≤ 4 * k) :
    ((k : ℝ) / (Real.logb 1.01 n) ^ 2) ^ (- ((Nat.ceil (1.1 * ((t : ℝ) - k)) : ℝ) + 1)) *
        (((t - 1 : ℕ) : ℝ) * ((t - 1).factorial : ℝ)) ≤
      ((k - 1).factorial : ℝ) := by
  let c : ℕ := t - k
  let q₂ : ℕ := Nat.ceil (1.1 * ((t : ℝ) - k))
  let L : ℝ := Real.logb 1.01 n
  have hL_ge : (69000 : ℝ) ≤ L := logb_lower_bound hn
  have hL_pos : 0 < L := by linarith
  have hmaster : (4 : ℝ) ^ 11 * L ^ 26 ≤ (k : ℝ) := master_poly_logb_le_k hn hkn_sq
  have hk_pos : 1 ≤ k := by
    have : (1 : ℝ) ≤ (4 : ℝ) ^ 11 * L ^ 26 := by
      have : (1 : ℝ) ≤ L ^ 26 := one_le_pow₀ (by linarith)
      nlinarith
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (k : ℝ))
  have hc_pos : 1 ≤ c := by dsimp [c]; omega
  have hq₂_ge : c + 1 ≤ q₂ := by
    have hcR : ((t : ℝ) - k) = (c : ℝ) := by dsimp [c]; rw [Nat.cast_sub hkt.le]
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos
    have : (c : ℝ) < (q₂ : ℝ) := (by linarith : (c : ℝ) < 1.1 * ((t : ℝ) - k)).trans_le
      (Nat.le_ceil _)
    exact_mod_cast (by exact_mod_cast this : c < q₂)
  have hpow_d : (4 : ℝ) ^ (c + 1) * L ^ (2 * (q₂ + 1)) ≤ (k : ℝ) ^ (q₂ - c) := by
    have hL1 : 1 ≤ L := by linarith
    by_cases hc10 : c ≤ 10
    · have hq11 : q₂ ≤ 11 := by
        dsimp [q₂]; rw [Nat.ceil_le]
        have hcR : (t : ℝ) - k ≤ 10 := by
          have : (c : ℝ) ≤ 10 := by exact_mod_cast hc10
          dsimp [c] at this; rwa [Nat.cast_sub hkt.le] at this
        linarith
      calc (4 : ℝ) ^ (c + 1) * L ^ (2 * (q₂ + 1))
          ≤ (4 : ℝ) ^ 11 * L ^ 26 := mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
              (pow_le_pow_right₀ hL1 (by omega)) (by positivity) (by positivity)
        _ ≤ (k : ℝ) := hmaster
        _ ≤ (k : ℝ) ^ (q₂ - c) := le_self_pow₀ (by exact_mod_cast hk_pos) (by omega)
    · push Not at hc10
      have h10q : 11 * c ≤ 10 * q₂ := by
        have hceil := Nat.le_ceil (1.1 * ((t : ℝ) - k))
        have hq₂_eq : q₂ = Nat.ceil (1.1 * (c : ℝ)) := by
          dsimp [q₂, c]; rw [Nat.cast_sub hkt.le]
        rw [show (t : ℝ) - k = (c : ℝ) by dsimp [c]; rw [Nat.cast_sub hkt.le], ← hq₂_eq] at hceil
        exact_mod_cast (by linarith : (11 : ℝ) * (c : ℝ) ≤ 10 * (q₂ : ℝ))
      set d : ℕ := q₂ - c
      have h4_le : (4 : ℝ) ^ (c + 1) ≤ (4 : ℝ) ^ (11 * d) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hL_le : L ^ (2 * (q₂ + 1)) ≤ L ^ (26 * d) := pow_le_pow_right₀ hL1 (by omega)
      calc (4 : ℝ) ^ (c + 1) * L ^ (2 * (q₂ + 1))
          ≤ (4 : ℝ) ^ (11 * d) * L ^ (26 * d) := by gcongr
        _ = ((4 : ℝ) ^ 11 * L ^ 26) ^ d := by rw [pow_mul, pow_mul, ← mul_pow]
        _ ≤ (k : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hmaster d
  have hfac_nat : (t - 1) * (t - 1).factorial ≤ (4 * k) ^ (c + 1) * (k - 1).factorial := by
    have hstep : ∀ d : ℕ, d ≤ c → (k - 1 + d).factorial ≤ (4 * k) ^ d * (k - 1).factorial := by
      intro d hd; induction d with
      | zero => simp
      | succ d ih =>
        have hfac : (k - 1 + (d + 1)).factorial = (k - 1 + (d + 1)) * (k - 1 + d).factorial := by
          rw [show k - 1 + (d + 1) = (k - 1 + d) + 1 by omega, Nat.factorial_succ]
        calc (k - 1 + (d + 1)).factorial
            = (k - 1 + (d + 1)) * (k - 1 + d).factorial := hfac
          _ ≤ (4 * k) * ((4 * k) ^ d * (k - 1).factorial) :=
              Nat.mul_le_mul (by omega) (ih (by omega))
          _ = (4 * k) ^ (d + 1) * (k - 1).factorial := by rw [pow_succ]; ring
    have h1 : (t - 1).factorial ≤ (4 * k) ^ c * (k - 1).factorial := by
      simpa [show k - 1 + c = t - 1 by dsimp [c]; omega] using hstep c le_rfl
    calc (t - 1) * (t - 1).factorial
        ≤ (4 * k) * ((4 * k) ^ c * (k - 1).factorial) := Nat.mul_le_mul (by omega) h1
      _ = (4 * k) ^ (c + 1) * (k - 1).factorial := by rw [pow_succ]; ring
  have hfac_R : ((t - 1 : ℕ) : ℝ) * ((t - 1).factorial : ℝ) ≤
      ((4 : ℝ) * (k : ℝ)) ^ (c + 1) * ((k - 1).factorial : ℝ) := by exact_mod_cast hfac_nat
  have hτ_pos : 0 < (k : ℝ) / L ^ 2 := div_pos (by exact_mod_cast hk_pos) (pow_pos hL_pos 2)
  have hpow_comp : ((4 : ℝ) * (k : ℝ)) ^ (c + 1) ≤ ((k : ℝ) / L ^ 2) ^ (q₂ + 1) := by
    have hq_split : q₂ + 1 = (c + 1) + (q₂ - c) := by omega
    rw [div_pow, le_div_iff₀ (pow_pos (pow_pos hL_pos 2) _), ← pow_mul, mul_pow]
    calc ((4 : ℝ) ^ (c + 1) * (k : ℝ) ^ (c + 1)) * L ^ (2 * (q₂ + 1))
        = ((4 : ℝ) ^ (c + 1) * L ^ (2 * (q₂ + 1))) * (k : ℝ) ^ (c + 1) := by ring
      _ ≤ (k : ℝ) ^ (q₂ - c) * (k : ℝ) ^ (c + 1) := by gcongr
      _ = (k : ℝ) ^ (c + 1) * (k : ℝ) ^ (q₂ - c) := by ring
      _ = (k : ℝ) ^ (q₂ + 1) := by rw [← pow_add, ← hq_split]
  have hrpow_eq : ((k : ℝ) / L ^ 2) ^ (- ((q₂ : ℝ) + 1)) =
      (((k : ℝ) / L ^ 2) ^ (q₂ + 1))⁻¹ := by
    rw [show - ((q₂ : ℝ) + 1) = - (((q₂ + 1 : ℕ) : ℝ)) by push_cast; ring,
      Real.rpow_neg hτ_pos.le, Real.rpow_natCast]
  rw [show Real.logb 1.01 n = L by rfl, show Nat.ceil (1.1 * ((t : ℝ) - k)) = q₂ by rfl,
    hrpow_eq, inv_mul_eq_div, div_le_iff₀ (pow_pos hτ_pos _)]
  calc ((t - 1 : ℕ) : ℝ) * ((t - 1).factorial : ℝ)
      ≤ ((4 : ℝ) * (k : ℝ)) ^ (c + 1) * ((k - 1).factorial : ℝ) := hfac_R
    _ ≤ ((k : ℝ) / L ^ 2) ^ (q₂ + 1) * ((k - 1).factorial : ℝ) := by gcongr
    _ = ((k - 1).factorial : ℝ) * ((k : ℝ) / L ^ 2) ^ (q₂ + 1) := by ring

end CrossIntersectingCores

end Papers.arxiv_2602_11796
