module

public import Papers.arxiv_2602_11796.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Exp

import PaperLib.Combinatorics.Derangements.Rencontre

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Inozemtsev, Andrey Kupavskii,
   "Frankl's diversity theorem for permutations", arXiv:2602.11796,
   https://arxiv.org/abs/2602.11796. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-! # Exact and Asymptotic Sizes of Extremal Families
Exact counting formulas for `permWithAvoid`, `hittingPermFamily n (HFamily n k)`, and `EFamily n k`,
monotonicity in `k` with the `n = 6` counterexamples to `diversity.tex:145`, quantitative
derangement approximation `abs_numDerangements_sub_div_exp_le`, and asymptotic bounds
`hittingPermFamily_asymptotic_high_k`, `hittingPermFamily_asymptotic_mid_k`, and
`sum_choose_mul_numDerangements_div_factorial_le` (standard Lean axioms).
-/

public section

namespace Papers.arxiv_2602_11796

open scoped Finset Topology

/-! ### 1. General Partial-Permutation Avoidance Counting -/

section PartialPermAvoid

private lemma disjoint_of_disjoint_image_fst {n : ℕ} {B F : Finset (Fin n × Fin n)}
    (hd : Disjoint (B.image Prod.fst) (F.image Prod.fst)) : Disjoint B F :=
  Finset.disjoint_left.mpr fun _ hpB hpF ↦ Finset.disjoint_left.mp hd
    (Finset.mem_image_of_mem _ hpB) (Finset.mem_image_of_mem _ hpF)

private lemma isPartialPerm_union {n : ℕ} {B F : Finset (Fin n × Fin n)}
    (hB : IsPartialPerm n B) (hF : IsPartialPerm n F)
    (hd1 : Disjoint (B.image Prod.fst) (F.image Prod.fst))
    (hd2 : Disjoint (B.image Prod.snd) (F.image Prod.snd)) : IsPartialPerm n (B ∪ F) := by
  rw [isPartialPerm_iff] at hB hF ⊢
  refine ⟨?_, ?_⟩ <;> intro p hp q hq hpq <;>
    rcases Finset.mem_union.mp hp with hp' | hp' <;>
    rcases Finset.mem_union.mp hq with hq' | hq'
  · exact hB.1 p hp' q hq' hpq
  · exact absurd (hpq ▸ Finset.mem_image_of_mem _ hq')
      (Finset.disjoint_left.mp hd1 (Finset.mem_image_of_mem _ hp'))
  · exact absurd (Finset.mem_image_of_mem _ hp')
      (Finset.disjoint_left.mp hd1 (hpq ▸ Finset.mem_image_of_mem _ hq'))
  · exact hF.1 p hp' q hq' hpq
  · exact hB.2 p hp' q hq' hpq
  · exact absurd (hpq ▸ Finset.mem_image_of_mem _ hq')
      (Finset.disjoint_left.mp hd2 (Finset.mem_image_of_mem _ hp'))
  · exact absurd (Finset.mem_image_of_mem _ hp')
      (Finset.disjoint_left.mp hd2 (hpq ▸ Finset.mem_image_of_mem _ hq'))
  · exact hF.2 p hp' q hq' hpq

/-- Counting permutations extending `B` and avoiding `F` by partitioning on fixed points outside
`B ∪ F`. -/
theorem card_permWithAvoid_eq_sum_derangements {n : ℕ} {B F : Finset (Fin n × Fin n)}
    (hB : IsPartialPerm n B) (hF : IsPartialPerm n F)
    (hd1 : Disjoint (B.image Prod.fst) (F.image Prod.fst))
    (hd2 : Disjoint (B.image Prod.snd) (F.image Prod.snd)) :
    #(permWithAvoid n B F) =
      ∑ s ∈ Finset.range (n - #B - #F + 1),
        (n - #B - #F).choose s * numDerangements (n - #B - s) := by
  classical
  obtain ⟨σ₀, hσ₀⟩ := permWith_nonempty_of_isPartialPerm (isPartialPerm_union hB hF hd1 hd2)
  have hσ₀B : ∀ p ∈ B, σ₀ p.1 = p.2 := fun p hp ↦
    mem_permWith_iff_forall.mp hσ₀ p (Finset.mem_union_left F hp)
  have hσ₀F : ∀ q ∈ F, σ₀ q.1 = q.2 := fun q hq ↦
    mem_permWith_iff_forall.mp hσ₀ q (Finset.mem_union_right B hq)
  let DB := B.image Prod.fst
  let DF := F.image Prod.fst
  let α := {i : Fin n // i ∉ DB}
  let Fsub : Finset α := Finset.univ.filter fun i : α ↦ i.1 ∈ DF
  let Asub : Finset α := Finset.univ.filter fun i : α ↦ i.1 ∉ DF
  have hcardα : Fintype.card α = n - #B := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hB.card_image_fst]
  have hcardF : #Fsub = #F := by
    rw [← hF.card_image_fst]
    refine Finset.card_bij (fun i _ ↦ i.1) (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun x hx ↦
        ⟨⟨x, Finset.disjoint_left.mp hd1.symm hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
          rfl⟩
  have hcardA : #Asub = n - #B - #F := by
    have hA : Asub = Finset.univ \ Fsub := by
      ext i; simp only [Asub, Fsub, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
        true_and]
    rw [hA, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcardα, hcardF]
  have hfix : ∀ {σ}, σ ∈ permWithAvoid n B F → ∀ i ∈ DB, (σ₀⁻¹ * σ) i = i := fun hσ i hi ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    simp [(mem_permWithAvoid_iff_forall.mp hσ).1 p hp, ← hσ₀B p hp]
  have hmem : ∀ {σ}, σ ∈ permWithAvoid n B F → ∀ i, (σ₀⁻¹ * σ) i ∉ DB ↔ i ∉ DB := fun hσ i ↦
    ⟨fun hi hm ↦ hi ((hfix hσ i hm).symm ▸ hm),
      fun hi hm ↦ hi (((σ₀⁻¹ * _).injective (hfix hσ _ hm)) ▸ hm)⟩
  let 𝒯 : Finset (Equiv.Perm α) := Finset.univ.filter fun τ ↦ τ.fixedPointFinset ⊆ Asub
  have hbij : #𝒯 = #(permWithAvoid n B F) :=
    Finset.card_bij (fun τ _ ↦ σ₀ * Equiv.Perm.ofSubtype τ)
      (fun τ hτ ↦ mem_permWithAvoid_iff_forall.mpr ⟨fun p hp ↦ by
          have hpDB : p.1 ∈ DB := Finset.mem_image_of_mem _ hp
          simp [Equiv.Perm.ofSubtype_apply_of_not_mem τ (not_not.mpr hpDB), hσ₀B p hp],
        fun q hq heq ↦ by
          have hqB : q.1 ∉ DB := Finset.disjoint_left.mp hd1.symm (Finset.mem_image_of_mem _ hq)
          have h2 : Equiv.Perm.ofSubtype τ q.1 = q.1 := σ₀.injective (heq.trans (hσ₀F q hq).symm)
          have hτq : τ ⟨q.1, hqB⟩ = ⟨q.1, hqB⟩ := Subtype.ext <|
            (Equiv.Perm.ofSubtype_apply_of_mem τ hqB ▸ h2 : (τ ⟨q.1, hqB⟩ : Fin n) = q.1)
          exact (Finset.mem_filter.mp ((Finset.mem_filter.mp hτ).2
            (Equiv.Perm.mem_fixedPointFinset_iff.mpr hτq))).2 (Finset.mem_image_of_mem _ hq)⟩)
      (fun τ₁ _ τ₂ _ h ↦ Equiv.Perm.ext fun ⟨i, hi⟩ ↦ Subtype.ext <| by
        have h' := Equiv.Perm.congr_fun (mul_left_cancel h) i
        rwa [Equiv.Perm.ofSubtype_apply_of_mem τ₁ hi,
          Equiv.Perm.ofSubtype_apply_of_mem τ₂ hi] at h')
      (fun σ hσ ↦ by
        refine ⟨(σ₀⁻¹ * σ).subtypePerm (hmem hσ), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun ⟨x, hx⟩ hfp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hxF ↦ ?_⟩⟩,
          (congrArg (σ₀ * ·) (Equiv.Perm.ext fun i ↦ by
            by_cases hi : i ∈ DB
            · rw [Equiv.Perm.ofSubtype_apply_of_not_mem (a := i) _ (not_not.mpr hi), hfix hσ i hi]
            · rw [Equiv.Perm.ofSubtype_apply_of_mem (a := i) _ hi]; rfl)).trans
            (mul_inv_cancel_left σ₀ σ)⟩
        obtain ⟨q, hqF, hqx⟩ := Finset.mem_image.mp hxF
        have hqx' : q.1 = x := hqx
        have hfp' : (σ₀⁻¹ * σ) x = x :=
          congrArg Subtype.val (Equiv.Perm.mem_fixedPointFinset_iff.mp hfp)
        have hσx : σ x = σ₀ x := by simpa [Equiv.Perm.mul_apply] using congrArg σ₀ hfp'
        exact (mem_permWithAvoid_iff_forall.mp hσ).2 q hqF
          (by rw [hqx', hσx, ← hqx']; exact hσ₀F q hqF))
  rw [← hbij, Finset.card_eq_sum_card_fiberwise (f := fun τ : Equiv.Perm α ↦ τ.fixedPointFinset)
    (t := Asub.powerset) fun _ hτ ↦ Finset.mem_powerset.mpr (Finset.mem_filter.mp hτ).2]
  have hcongr : ∀ S ∈ Asub.powerset, #{τ ∈ 𝒯 | τ.fixedPointFinset = S} =
      numDerangements (Fintype.card α - #S) := fun S hS ↦ by
    rw [show (𝒯.filter fun τ ↦ τ.fixedPointFinset = S) =
        Finset.univ.filter fun τ : Equiv.Perm α ↦ τ.fixedPointFinset = S from by
      ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, 𝒯]
      exact ⟨And.right, fun h ↦ ⟨h ▸ Finset.mem_powerset.mp hS, h⟩⟩,
      Equiv.Perm.card_filter_fixedPointFinset_eq]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_powerset_apply_card (fun s ↦ numDerangements
    (Fintype.card α - s)), hcardA, hcardα]
  simp only [smul_eq_mul]

/-- Inclusion-exclusion alternating sum for `#(permWithAvoid n B F)`. -/
theorem card_permWithAvoid_eq_inex {n : ℕ} {B F : Finset (Fin n × Fin n)}
    (hB : IsPartialPerm n B) (hF : IsPartialPerm n F)
    (hd1 : Disjoint (B.image Prod.fst) (F.image Prod.fst))
    (hd2 : Disjoint (B.image Prod.snd) (F.image Prod.snd)) :
    (#(permWithAvoid n B F) : ℤ) =
      ∑ j ∈ Finset.range (#F + 1),
        (-1 : ℤ) ^ j * ((#F).choose j : ℤ) * ((n - #B - j).factorial : ℤ) := by
  classical
  have hcard : (#(permWithAvoid n B F) : ℤ) = ∑ σ ∈ permWith n B,
      if Disjoint (BooleanFunction.permGraph n σ) F then (1 : ℤ) else 0 := by
    rw [show permWithAvoid n B F =
        (permWith n B).filter (fun σ ↦ Disjoint (BooleanFunction.permGraph n σ) F) from by
      ext σ; simp only [Finset.mem_filter, mem_permWith, mem_permWithAvoid],
      Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hinner : ∀ σ ∈ permWith n B,
      (if Disjoint (BooleanFunction.permGraph n σ) F then (1 : ℤ) else 0) =
        ∑ S ∈ F.powerset, if S ⊆ BooleanFunction.permGraph n σ then (-1 : ℤ) ^ #S else 0 :=
    fun σ _ ↦ by
      have hpow : (F ∩ BooleanFunction.permGraph n σ).powerset =
          F.powerset.filter (fun S ↦ S ⊆ BooleanFunction.permGraph n σ) := by
        ext S; simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_inter_iff]
      rw [← Finset.sum_filter, ← hpow, Finset.sum_powerset_neg_one_pow_card]
      have hdisj : Disjoint (BooleanFunction.permGraph n σ) F ↔
          F ∩ BooleanFunction.permGraph n σ = ∅ := by
        rw [disjoint_comm, Finset.disjoint_iff_inter_eq_empty]
      simp [hdisj]
  rw [hcard, Finset.sum_congr rfl hinner, Finset.sum_comm]
  have hterm : ∀ S ∈ F.powerset,
      (∑ σ ∈ permWith n B, if S ⊆ BooleanFunction.permGraph n σ then (-1 : ℤ) ^ #S else 0) =
        (-1 : ℤ) ^ #S * ((n - #B - #S).factorial : ℤ) := fun S hS ↦ by
    have hSF : S ⊆ F := Finset.mem_powerset.mp hS
    have hSpp : IsPartialPerm n S := isPartialPerm_iff.mpr
      ⟨fun p hp q hq ↦ (isPartialPerm_iff.mp hF).1 p (hSF hp) q (hSF hq),
       fun p hp q hq ↦ (isPartialPerm_iff.mp hF).2 p (hSF hp) q (hSF hq)⟩
    have hd1S := hd1.mono_right (Finset.image_subset_image hSF)
    have hd2S := hd2.mono_right (Finset.image_subset_image hSF)
    have hfilt : (permWith n B).filter (fun σ ↦ S ⊆ BooleanFunction.permGraph n σ) =
        permWith n (B ∪ S) := by
      ext σ; simp only [Finset.mem_filter, mem_permWith, Finset.union_subset_iff]
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm,
      card_permWith_eq_factorial (isPartialPerm_union hB hSpp hd1S hd2S),
      Finset.card_union_of_disjoint (disjoint_of_disjoint_image_fst hd1S), Nat.sub_add_eq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_powerset_apply_card
    (fun j ↦ (-1 : ℤ) ^ j * ((n - #B - j).factorial : ℤ))]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [nsmul_eq_mul]; ring

end PartialPermAvoid

/-! ### 2. Exact Cardinalities of `𝒩(ℋ_k)` and `E_k` -/

section ExactCardinalities

private lemma hittingPermFamily_hFamily_eq_sdiff {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    hittingPermFamily n (HFamily n k) =
      permWith n {(⟨0, by omega⟩, ⟨0, by omega⟩)} \
        permWithAvoid n {(⟨0, by omega⟩, ⟨0, by omega⟩)} (diagInterval n k n) := by
  have : NeZero n := ⟨by omega⟩
  ext π
  simp only [Finset.mem_sdiff, mem_hittingPermFamily_hFamily_iff hk hkn, mem_permWith_iff_forall,
    Finset.mem_singleton, forall_eq, mem_permWithAvoid_iff_forall, mem_diagInterval]
  refine ⟨fun ⟨hπ0, i, hik, hii⟩ ↦ ⟨by simpa using hπ0, fun ⟨_, h⟩ ↦ h (i, i) ⟨rfl, hik, i.isLt⟩
    hii⟩, fun ⟨hπ0, hnot⟩ ↦ ⟨by simpa using hπ0, ?_⟩⟩
  by_contra hnone; push Not at hnone
  exact hnot ⟨by simpa using hπ0, fun q ⟨hq, hqk, _⟩ heq ↦ hnone q.1 hqk (hq ▸ heq)⟩

private lemma permWithAvoid_singleton_diagInterval_subset {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    permWithAvoid n {(⟨0, by omega⟩, ⟨0, by omega⟩)} (diagInterval n k n) ⊆
      permWith n {(⟨0, by omega⟩, ⟨0, by omega⟩)} :=
  fun _ hσ ↦ mem_permWith.mpr (mem_permWithAvoid.mp hσ).1

private lemma isPartialPerm_singleton {n : ℕ} (p : Fin n × Fin n) : IsPartialPerm n {p} :=
  isPartialPerm_iff.mpr (by simp)

private lemma disjoint_singleton_diagInterval_fst {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    Disjoint (({(⟨0, by omega⟩, ⟨0, by omega⟩)} : Finset (Fin n × Fin n)).image Prod.fst)
      ((diagInterval n k n).image Prod.fst) := by
  rw [Finset.image_singleton, Finset.disjoint_singleton_left, Finset.mem_image]
  rintro ⟨p, hp, h0⟩
  have hpk := (mem_diagInterval.mp hp).2.1
  have hval := congrArg Fin.val h0; simp only at hval; omega

private lemma disjoint_singleton_diagInterval_snd {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    Disjoint (({(⟨0, by omega⟩, ⟨0, by omega⟩)} : Finset (Fin n × Fin n)).image Prod.snd)
      ((diagInterval n k n).image Prod.snd) := by
  rw [Finset.image_singleton, Finset.disjoint_singleton_left, Finset.mem_image]
  rintro ⟨p, hp, h0⟩
  have hmem := mem_diagInterval.mp hp
  have hval := congrArg Fin.val h0; simp only at hval; have := hmem.1; omega

/-- Lemma 3, Eq. (2.1) (`diversity.tex:176-182`): exact cardinality of `𝒩(ℋ_k)`. -/
theorem card_hittingPermFamily_hFamily {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    #(hittingPermFamily n (HFamily n k)) =
      (n - 1).factorial -
        ∑ i ∈ Finset.range k, (k - 1).choose i * numDerangements (n - 1 - i) := by
  let z : Fin n := ⟨0, by omega⟩
  have hB : IsPartialPerm n {(z, z)} := isPartialPerm_singleton (z, z)
  have havoid := card_permWithAvoid_eq_sum_derangements hB (isPartialPerm_diagInterval n k n)
    (disjoint_singleton_diagInterval_fst hk hkn) (disjoint_singleton_diagInterval_snd hk hkn)
  have hcB : #({(z, z)} : Finset (Fin n × Fin n)) = 1 := Finset.card_singleton _
  rw [hcB, card_diagInterval hkn le_rfl, show n - 1 - (n - k) = k - 1 by omega,
    show k - 1 + 1 = k by omega] at havoid
  rw [hittingPermFamily_hFamily_eq_sdiff hk hkn,
    Finset.card_sdiff_of_subset (permWithAvoid_singleton_diagInterval_subset hk hkn),
    card_permWith_eq_factorial hB, hcB, havoid]

/-- Lemma 3, Eq. (2.2) (`diversity.tex:176-182`): exact cardinality of `E_k`. -/
theorem card_eFamily_eq {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    #(EFamily n k) = (n - 1).factorial -
      ∑ i ∈ Finset.range k, (k - 1).choose i * numDerangements (n - 1 - i) +
      k.factorial - (k - 1).factorial := by
  rw [card_eFamily, add_comm, card_hittingPermFamily_hFamily hk hkn,
    card_hFamily (by omega) hkn, Nat.add_sub_assoc (Nat.factorial_le (by omega))]

/-- Eq. (2.6) (`diversity.tex:212`): inclusion-exclusion formula for `|𝒩(ℋ_k)|`. -/
theorem card_hittingPermFamily_hFamily_eq_inex {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    (#(hittingPermFamily n (HFamily n k)) : ℤ) =
      ∑ i ∈ Finset.Ico 1 (n - k + 1),
        (-1 : ℤ) ^ (i + 1) * ((n - k).choose i : ℤ) * ((n - 1 - i).factorial : ℤ) := by
  let z : Fin n := ⟨0, by omega⟩
  have hB : IsPartialPerm n {(z, z)} := isPartialPerm_singleton (z, z)
  have hinex := card_permWithAvoid_eq_inex hB (isPartialPerm_diagInterval n k n)
    (disjoint_singleton_diagInterval_fst hk hkn) (disjoint_singleton_diagInterval_snd hk hkn)
  have hcB : #({(z, z)} : Finset (Fin n × Fin n)) = 1 := Finset.card_singleton _
  rw [hcB, card_diagInterval hkn le_rfl] at hinex
  have hle : #(permWithAvoid n {(z, z)} (diagInterval n k n)) ≤ #(permWith n {(z, z)}) :=
    Finset.card_le_card (permWithAvoid_singleton_diagInterval_subset hk hkn)
  rw [hittingPermFamily_hFamily_eq_sdiff hk hkn,
    Finset.card_sdiff_of_subset (permWithAvoid_singleton_diagInterval_subset hk hkn),
    Int.ofNat_sub hle, card_permWith_eq_factorial hB, hcB, hinex, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ _)]
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one, tsub_zero]
  rw [sub_add_cancel_left, ← Finset.sum_neg_distrib,
    show Finset.Ico (0 + 1) (n - k).succ = Finset.Ico 1 (n - k + 1) from rfl]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ', neg_one_mul]; ring

end ExactCardinalities

/-! ### 3. Monotonicity of `|E_k|`, `n - 3` vs `n - 2`, and `diversity.tex:145` Counterexamples -/

section Monotonicity

/-- Exact size of `E_{n - 2}` for `4 ≤ n`. -/
theorem card_eFamily_n_sub_two {n : ℕ} (hn : 4 ≤ n) :
    #(EFamily n (n - 2)) = 3 * (n - 2).factorial - 2 * (n - 3).factorial := by
  have hinex := card_hittingPermFamily_hFamily_eq_inex (n := n) (k := n - 2) (by omega) (by omega)
  rw [show n - (n - 2) = 2 by omega, show Finset.Ico 1 3 = {1, 2} from rfl,
    Finset.sum_pair (by norm_num)] at hinex
  norm_num [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega] at hinex
  have hle1 : (n - 3).factorial ≤ 2 * (n - 2).factorial :=
    (Nat.factorial_le (by omega)).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have hN : #(hittingPermFamily n (HFamily n (n - 2))) =
      2 * (n - 2).factorial - (n - 3).factorial := by zify [hle1]; linarith
  have hH := card_hFamily (n := n) (k := n - 2) (by omega) (by omega)
  have hle2 : (n - 3).factorial ≤ (n - 2).factorial := Nat.factorial_le (by omega)
  rw [card_eFamily, hH, hN, show n - 2 - 1 = n - 3 by omega]; omega

/-- Exact size of `E_{n - 3}` for `5 ≤ n`. -/
theorem card_eFamily_n_sub_three {n : ℕ} (hn : 5 ≤ n) :
    #(EFamily n (n - 3)) = 3 * (n - 2).factorial - 2 * (n - 3).factorial := by
  have hinex := card_hittingPermFamily_hFamily_eq_inex (n := n) (k := n - 3) (by omega) (by omega)
  rw [show n - (n - 3) = 3 by omega, show Finset.Ico 1 4 = {1, 2, 3} from rfl,
    Finset.sum_insert (by norm_num), Finset.sum_pair (by norm_num)] at hinex
  norm_num [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega,
    show n - 1 - 3 = n - 4 by omega] at hinex
  have hle : 3 * (n - 3).factorial ≤ 3 * (n - 2).factorial :=
    Nat.mul_le_mul_left 3 (Nat.factorial_le (by omega))
  have hN : #(hittingPermFamily n (HFamily n (n - 3))) =
      3 * (n - 2).factorial - 3 * (n - 3).factorial + (n - 4).factorial := by zify [hle]; linarith
  have hH := card_hFamily (n := n) (k := n - 3) (by omega) (by omega)
  have hle4 : (n - 4).factorial ≤ (n - 3).factorial := Nat.factorial_le (by omega)
  rw [card_eFamily, hH, hN, show n - 3 - 1 = n - 4 by omega]; omega

/-- Equality `#(EFamily n (n - 3)) = #(EFamily n (n - 2))` for `5 ≤ n`. -/
theorem card_eFamily_n_sub_three_eq_n_sub_two {n : ℕ} (hn : 5 ≤ n) :
    #(EFamily n (n - 3)) = #(EFamily n (n - 2)) := by
  rw [card_eFamily_n_sub_three hn, card_eFamily_n_sub_two (by omega)]

private lemma numDerangements_two : numDerangements 2 = 1 := by
  simpa [numDerangements_zero, numDerangements_one] using numDerangements_add_two 0
private lemma numDerangements_three : numDerangements 3 = 2 := by
  simpa [numDerangements_one, numDerangements_two] using numDerangements_add_two 1
private lemma numDerangements_four : numDerangements 4 = 9 := by
  simpa [numDerangements_two, numDerangements_three] using numDerangements_add_two 2
private lemma numDerangements_five : numDerangements 5 = 44 := by
  simpa [numDerangements_three, numDerangements_four] using numDerangements_add_two 3

private lemma sum_choose_mul_numDerangements_le {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∑ i ∈ Finset.range k, (k - 1).choose i * numDerangements (n - 1 - i) ≤ (n - 1).factorial := by
  let z : Fin n := ⟨0, by omega⟩
  have hB : IsPartialPerm n {(z, z)} := isPartialPerm_singleton (z, z)
  have havoid := card_permWithAvoid_eq_sum_derangements hB (isPartialPerm_diagInterval n k n)
    (disjoint_singleton_diagInterval_fst hk hkn) (disjoint_singleton_diagInterval_snd hk hkn)
  have hcw := card_permWith_eq_factorial hB; rw [Finset.card_singleton] at hcw
  rw [Finset.card_singleton, card_diagInterval hkn le_rfl,
    show n - 1 - (n - k) = k - 1 by omega, show k - 1 + 1 = k by omega] at havoid
  rw [← havoid, ← hcw]
  exact Finset.card_le_card (permWithAvoid_singleton_diagInterval_subset hk hkn)

private lemma sum_choose_succ_sub {n k : ℕ} (hk : 2 ≤ k) :
    ∑ i ∈ Finset.range k, (k - 1).choose i * numDerangements (n - 1 - i) =
      ∑ i ∈ Finset.range (k - 1), (k - 2).choose i * numDerangements (n - 1 - i) +
        ∑ j ∈ Finset.range (k - 1), (k - 2).choose j * numDerangements (n - 2 - j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
    Finset.sum_range_succ' (fun i ↦ (m + 1).choose i * numDerangements (n - 1 - i)),
    Finset.sum_range_succ' (fun i ↦ m.choose i * numDerangements (n - 1 - i))]
  simp only [Nat.choose_zero_right, Nat.choose_succ_succ', Nat.add_mul,
    show ∀ i, n - 1 - (i + 1) = n - 2 - i by intro i; omega]
  rw [Finset.sum_add_distrib, Finset.sum_range_succ (fun i ↦ m.choose (i + 1) * _),
    Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), zero_mul, add_zero]
  ring

private lemma three_mul_numDerangements_ge_factorial_add {m : ℕ} (hm : 4 ≤ m) :
    m.factorial + 3 ≤ 3 * numDerangements m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [numDerangements_four, Nat.factorial]
  | succ k hk ih =>
    have hrec := numDerangements_succ k
    have hk_eq : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    zify at ih ⊢; rcases neg_one_pow_eq_or ℤ k with h | h <;> rw [h] at hrec <;> nlinarith

private lemma numDerangements_mono_of_four_le {a b : ℕ} (ha : 4 ≤ a) (hab : a ≤ b) :
    numDerangements a ≤ numDerangements b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have hrec := numDerangements_succ m; have hm1 : 1 ≤ m := by omega
    zify at ih ⊢; rcases neg_one_pow_eq_or ℤ m with h | h <;> rw [h] at hrec <;> nlinarith

private lemma numDerangements_pos_of_two_le' {m : ℕ} (hm : 2 ≤ m) : 0 < numDerangements m := by
  by_cases hm4 : 4 ≤ m
  · have := three_mul_numDerangements_ge_factorial_add hm4; have := Nat.factorial_pos m; omega
  · interval_cases m <;> simp [numDerangements_two, numDerangements_three]

/-- For `7 ≤ n` and `3 ≤ k ≤ n - 3`, `|E_{k-1}| - |E_k| ≥ d_{n-2}`. -/
theorem card_eFamily_pred_sub_ge {n k : ℕ} (hn : 7 ≤ n) (hk : 3 ≤ k) (hkn : k ≤ n - 3) :
    numDerangements (n - 2) + #(EFamily n k) ≤ #(EFamily n (k - 1)) := by
  have h1 : #(hittingPermFamily n (HFamily n k)) +
      ∑ j ∈ Finset.range (k - 1), (k - 2).choose j * numDerangements (n - 2 - j) =
      #(hittingPermFamily n (HFamily n (k - 1))) := by
    rw [card_hittingPermFamily_hFamily (by omega : 2 ≤ k) (by omega),
      card_hittingPermFamily_hFamily (n := n) (k := k - 1) (by omega) (by omega),
      show k - 1 - 1 = k - 2 by omega, sum_choose_succ_sub (by omega)]
    have hle1 := sum_choose_mul_numDerangements_le (n := n) (k := k) (by omega) (by omega)
    have hle2 := sum_choose_mul_numDerangements_le (n := n) (k := k - 1) (by omega) (by omega)
    rw [sum_choose_succ_sub (by omega)] at hle1
    rw [show k - 1 - 1 = k - 2 by omega] at hle2; omega
  have hsum_ge : numDerangements (n - 2) + (k - 2) * numDerangements (n - 3) ≤
      ∑ j ∈ Finset.range (k - 1), (k - 2).choose j * numDerangements (n - 2 - j) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [show m + 3 - 1 = (m + 1) + 1 by omega, show m + 3 - 2 = m + 1 by omega,
      Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, one_mul, tsub_zero,
      show ∀ x, n - 2 - (x + 1) = n - 3 - x by intro x; omega]
    rw [show (m + 1).choose (0 + 1) = m + 1 by simp]; omega
  have hH_le : #(HFamily n k) - #(HFamily n (k - 1)) ≤ (k - 2) * numDerangements (n - 3) := by
    rw [card_hFamily (by omega) (by omega), card_hFamily (by omega) (by omega)]
    have hd9 : 9 ≤ numDerangements (n - 3) :=
      numDerangements_four ▸ numDerangements_mono_of_four_le le_rfl (by omega)
    by_cases hk5 : 5 ≤ k
    · have h3d : k.factorial ≤ 3 * numDerangements (n - 3) :=
        (Nat.factorial_le hkn).trans
          ((three_mul_numDerangements_ge_factorial_add (by omega)).trans' (by omega))
      have hkfact : k.factorial = k * (k - 1).factorial := by
        cases k with | zero => omega | succ m => exact Nat.factorial_succ m
      have hle_kf : (k - 1).factorial ≤ k * (k - 1).factorial :=
        Nat.le_mul_of_pos_left _ (by omega)
      have hsub : k.factorial - (k - 1).factorial = (k - 1) * (k - 1).factorial := by
        rw [hkfact]; zify [hle_kf, show 1 ≤ k by omega]; ring
      have hq : 3 * (k - 1) ≤ (k - 2) * k := by
        zify [show 2 ≤ k by omega, show 1 ≤ k by omega]; nlinarith
      have hmul : 3 * (k.factorial - (k - 1).factorial) ≤ 3 * ((k - 2) * numDerangements (n - 3)) :=
        calc 3 * (k.factorial - (k - 1).factorial)
            = 3 * (k - 1) * (k - 1).factorial := by rw [hsub]; ring
          _ ≤ (k - 2) * k * (k - 1).factorial := Nat.mul_le_mul_right _ hq
          _ = (k - 2) * k.factorial := by rw [hkfact]; ring
          _ ≤ (k - 2) * (3 * numDerangements (n - 3)) := Nat.mul_le_mul_left _ h3d
          _ = 3 * ((k - 2) * numDerangements (n - 3)) := by ring
      omega
    · interval_cases k <;> norm_num [Nat.factorial] at * <;> omega
  rw [card_eFamily, card_eFamily]; omega

private lemma card_eFamily_six_three : #(EFamily 6 3) = 60 := by
  have h := card_eFamily_n_sub_three (n := 6) (by norm_num); norm_num [Nat.factorial] at h; exact h

private lemma card_eFamily_six_two : #(EFamily 6 2) = 68 := by
  rw [card_eFamily_eq (by norm_num) (by norm_num), Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.factorial, numDerangements_four, numDerangements_five]

/-- For `6 ≤ n` and `2 ≤ k ≤ n - 4`, `#(EFamily n (n - 3)) < #(EFamily n k)`. -/
theorem card_eFamily_n_sub_three_lt {n k : ℕ} (hn : 6 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n - 4) :
    #(EFamily n (n - 3)) < #(EFamily n k) := by
  by_cases hn6 : n = 6
  · subst hn6; obtain rfl : k = 2 := by omega
    rw [show (6 : ℕ) - 3 = 3 from rfl, card_eFamily_six_three, card_eFamily_six_two]; omega
  · have hn7 : 7 ≤ n := by omega
    have hstep : ∀ j, 2 ≤ j → j ≤ n - 4 → #(EFamily n (j + 1)) < #(EFamily n j) := fun j hj hj4 ↦ by
      have hge := card_eFamily_pred_sub_ge hn7 (k := j + 1) (by omega) (by omega)
      have hpos := numDerangements_pos_of_two_le' (m := n - 2) (by omega)
      rw [add_tsub_cancel_right] at hge; omega
    have hdesc : ∀ r, k + r ≤ n - 3 → #(EFamily n (k + r)) ≤ #(EFamily n k) := fun r hr ↦ by
      induction r with
      | zero => simp
      | succ r ih => exact (ih (by omega)).trans' (hstep (k + r) (by omega) (by omega)).le
    have h1 := hstep (n - 4) (by omega) le_rfl; have h2 := hdesc (n - 4 - k) (by omega)
    rw [show n - 4 + 1 = n - 3 by omega] at h1; rw [show k + (n - 4 - k) = n - 4 by omega] at h2
    exact lt_of_lt_of_le h1 h2

/-- For `5 ≤ n` and `2 ≤ k ≤ n - 3`, `#(EFamily n (n - 3)) ≤ #(EFamily n k)`. -/
theorem card_eFamily_n_sub_three_le {n k : ℕ} (hn : 5 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n - 3) :
    #(EFamily n (n - 3)) ≤ #(EFamily n k) := by
  by_cases heq : k = n - 3
  · rw [heq]
  · exact (card_eFamily_n_sub_three_lt (by omega) hk (by omega)).le

/-- Counterexample at `n = 6, k = 3` showing `|E_{k-1}| - |E_k| ≥ d_{n-2}` fails for `n = 6`. -/
theorem card_eFamily_pred_sub_counterexample_fin_six :
    ∃ n k, 3 ≤ k ∧ k ≤ n - 3 ∧
      ¬ (numDerangements (n - 2) ≤ #(EFamily n (k - 1)) - #(EFamily n k)) := by
  refine ⟨6, 3, le_rfl, by norm_num, ?_⟩
  norm_num [card_eFamily_six_three, card_eFamily_six_two, numDerangements_four]

/-- Literal counterexample at `n = 6, k = 3` refuting the `diversity.tex:145` inverted sign
`|E_k| - |E_{k-1}| ≥ d_{n-2}`. -/
theorem card_eFamily_l145_literal_counterexample : (EFamily 6 3).card < (EFamily 6 2).card :=
  card_eFamily_n_sub_three_lt le_rfl le_rfl (by norm_num)

end Monotonicity

/-! ### 4. Derangement Approximation and Asymptotics of `𝒩(ℋ_k)` -/

section Asymptotics

private lemma sum_neg_one_pow_mul_antitone_bounds {r : ℕ} {a : ℕ → ℝ}
    (hnonneg : ∀ j, j < r → 0 ≤ a j) (hanti : ∀ j, j + 1 < r → a (j + 1) ≤ a j) :
    0 ≤ ∑ j ∈ Finset.range r, (-1 : ℝ) ^ j * a j ∧
      (0 < r → ∑ j ∈ Finset.range r, (-1 : ℝ) ^ j * a j ≤ a 0) := by
  induction r using Nat.strong_induction_on generalizing a with
  | ind r ih =>
    match r with
    | 0 => simp
    | 1 =>
      rw [Finset.sum_range_one, pow_zero, one_mul]
      exact ⟨hnonneg 0 Nat.one_pos, fun _ ↦ le_rfl⟩
    | r + 2 =>
      have ih' := ih r (by omega) (a := fun j ↦ a (j + 2))
        (fun j hj ↦ hnonneg (j + 2) (by omega)) (fun j hj ↦ hanti (j + 2) (by omega))
      have hsplit : ∑ j ∈ Finset.range (r + 2), (-1 : ℝ) ^ j * a j =
          a 0 - a 1 + ∑ j ∈ Finset.range r, (-1 : ℝ) ^ j * a (j + 2) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [pow_zero, one_mul, zero_add, pow_one, neg_one_mul]
        have hcong : ∑ j ∈ Finset.range r, (-1 : ℝ) ^ (j + 1 + 1) * a (j + 1 + 1) =
            ∑ j ∈ Finset.range r, (-1 : ℝ) ^ j * a (j + 2) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [pow_add, pow_add]; ring
        rw [hcong]
        ring
      have h01 : 0 ≤ a 0 - a 1 := sub_nonneg.mpr (hanti 0 (by omega))
      refine ⟨by rw [hsplit]; linarith [ih'.1], fun _ ↦ ?_⟩
      have ih1 := ih (r + 1) (by omega) (a := fun j ↦ a (j + 1))
        (fun j hj ↦ hnonneg (j + 1) (by omega)) (fun j hj ↦ hanti (j + 1) (by omega))
      have hsplit1 : ∑ j ∈ Finset.range (r + 2), (-1 : ℝ) ^ j * a j =
          a 0 - ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * a (j + 1) := by
        rw [Finset.sum_range_succ']; simp only [pow_zero, one_mul]
        have hcong : ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ (j + 1) * a (j + 1) =
            ∑ j ∈ Finset.range (r + 1), -((-1 : ℝ) ^ j * a (j + 1)) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
        rw [hcong, Finset.sum_neg_distrib]
        ring
      rw [hsplit1]; linarith [ih1.1]

/-- Quantitative derangement approximation: `|d_m - m!/e| ≤ 1/(m + 1)`. -/
theorem abs_numDerangements_sub_div_exp_le (m : ℕ) :
    |(numDerangements m : ℝ) - (m.factorial : ℝ) / Real.exp 1| ≤ 1 / ((m : ℝ) + 1) := by
  let s : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / (k.factorial : ℝ)
  have hsum : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k / (k.factorial : ℝ)) (Real.exp (-1)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (-1 : ℝ)
  have hshift : Filter.Tendsto (fun r ↦ s (m + 1 + r)) Filter.atTop (𝓝 (Real.exp (-1))) := by
    simpa [add_comm] using (Filter.tendsto_add_atTop_iff_nat (m + 1)).mpr hsum.tendsto_sum_nat
  have htend : Filter.Tendsto (fun r ↦ (-1 : ℝ) ^ (m + 1) * (s (m + 1 + r) - s (m + 1)))
      Filter.atTop (𝓝 ((-1 : ℝ) ^ (m + 1) * (Real.exp (-1) - s (m + 1)))) :=
    tendsto_const_nhds.mul (hshift.sub tendsto_const_nhds)
  have hrem : ∀ r : ℕ, 0 ≤ (-1 : ℝ) ^ (m + 1) * (s (m + 1 + r) - s (m + 1)) ∧
      (-1 : ℝ) ^ (m + 1) * (s (m + 1 + r) - s (m + 1)) ≤ 1 / ((m + 1).factorial : ℝ) := fun r ↦ by
    have heq : (-1 : ℝ) ^ (m + 1) * (s (m + 1 + r) - s (m + 1)) =
        ∑ j ∈ Finset.range r, (-1 : ℝ) ^ j * (1 / ((m + 1 + j).factorial : ℝ)) := by
      simp only [s, Finset.sum_range_add, add_sub_cancel_left, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add (-1 : ℝ) (m + 1) j, ← mul_div_assoc, ← mul_assoc, ← pow_add, ← two_mul,
        (even_two_mul _).neg_one_pow, one_mul, mul_one_div]
    rw [heq]
    have hb := sum_neg_one_pow_mul_antitone_bounds (r := r)
      (a := fun j ↦ 1 / ((m + 1 + j).factorial : ℝ)) (fun j _ ↦ by positivity)
      (fun j _ ↦ one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (Nat.factorial_le
        (by omega))))
    refine ⟨hb.1, ?_⟩; rcases r with _ | r <;> [simp; simpa using hb.2 (Nat.succ_pos r)]
  have hlim0 := ge_of_tendsto htend (Filter.Eventually.of_forall fun r ↦ (hrem r).1)
  have hlim1 := le_of_tendsto htend (Filter.Eventually.of_forall fun r ↦ (hrem r).2)
  have habs_s : |s (m + 1) - Real.exp (-1)| ≤ 1 / ((m + 1).factorial : ℝ) := by
    have : |s (m + 1) - Real.exp (-1)| = |(-1 : ℝ) ^ (m + 1) * (Real.exp (-1) - s (m + 1))| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_sub_comm]
    rwa [this, abs_of_nonneg hlim0]
  rw [Nat.numDerangements_eq_factorial_mul_altSum_real m,
    show (m.factorial : ℝ) / Real.exp 1 = (m.factorial : ℝ) * Real.exp (-1) by
      rw [Real.exp_neg, div_eq_mul_inv], ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left habs_s (by positivity)).trans_eq ?_
  rw [Nat.factorial_succ]; push_cast
  have : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  field_simp

/-- Eq. (2.4) (`diversity.tex:204`): explicit upper and lower bounds for `|𝒩(ℋ_k)|` when `k` is
close to `n`. -/
theorem hittingPermFamily_asymptotic_high_k {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k)
    (hkn : k ≤ n - 2) :
    ((n - 2).factorial : ℝ) * ((n - k : ℝ) - (n - k : ℝ) ^ 2 / (2 * (n - 2 : ℝ))) ≤
      (#(hittingPermFamily n (HFamily n k)) : ℝ) ∧
    (#(hittingPermFamily n (HFamily n k)) : ℝ) ≤ ((n - 2).factorial : ℝ) * (n - k : ℝ) := by
  let m := n - k; have hm2 : 2 ≤ m := by omega
  let T : ℕ → ℝ := fun j ↦ ((m.choose (j + 1) : ℝ) * ((n - 2 - j).factorial : ℝ))
  have hinex : (#(hittingPermFamily n (HFamily n k)) : ℝ) =
      ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * T j := by
    have hR := congrArg (Int.cast (R := ℝ))
      (card_hittingPermFamily_hFamily_eq_inex (n := n) hk (by omega))
    rw [Int.cast_natCast] at hR; rw [hR, Finset.sum_Ico_eq_sum_range]; push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show 1 + j = j + 1 by omega, show n - 1 - (j + 1) = n - 2 - j by omega,
      show (-1 : ℝ) ^ (j + 1 + 1) = (-1 : ℝ) ^ j by rw [pow_succ, pow_succ]; ring]
    dsimp [T]; ring
  have hT_anti : ∀ j, j + 1 < m → T (j + 1) ≤ T j := fun j hj ↦ by
    dsimp [T]
    have hch : ((j + 2 : ℕ) : ℝ) * (m.choose (j + 2) : ℝ) =
        ((m - (j + 1) : ℕ) : ℝ) * (m.choose (j + 1) : ℝ) := by
      exact_mod_cast (by rw [mul_comm, Nat.choose_succ_right_eq m (j + 1), mul_comm] :
        (j + 2) * m.choose (j + 2) = (m - (j + 1)) * m.choose (j + 1))
    have hfact : ((n - 2 - j).factorial : ℝ) =
        ((n - 2 - j : ℕ) : ℝ) * ((n - 2 - (j + 1)).factorial : ℝ) := by
      rw [show n - 2 - j = (n - 2 - (j + 1)) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hmul_le : ((m - (j + 1) : ℕ) : ℝ) ≤ ((j + 2 : ℕ) : ℝ) * ((n - 2 - j : ℕ) : ℝ) := by
      exact_mod_cast (show m - (j + 1) ≤ n - 2 - j by omega).trans
        (Nat.le_mul_of_pos_left _ (by omega))
    have hle1 : ((j + 2 : ℕ) : ℝ) * T (j + 1) ≤ ((j + 2 : ℕ) : ℝ) * T j := by
      dsimp [T]
      calc ((j + 2 : ℕ) : ℝ) * ((m.choose (j + 2) : ℝ) * ((n - 2 - (j + 1)).factorial : ℝ))
          = (((m - (j + 1) : ℕ) : ℝ) * (m.choose (j + 1) : ℝ)) *
              ((n - 2 - (j + 1)).factorial : ℝ) := by rw [← hch]; ring
        _ ≤ (((j + 2 : ℕ) : ℝ) * ((n - 2 - j : ℕ) : ℝ)) * (m.choose (j + 1) : ℝ) *
              ((n - 2 - (j + 1)).factorial : ℝ) := by gcongr
        _ = ((j + 2 : ℕ) : ℝ) * ((m.choose (j + 1) : ℝ) * ((n - 2 - j).factorial : ℝ)) := by
            rw [hfact]; ring
    exact le_of_mul_le_mul_left hle1 (by positivity)
  have hT0 : T 0 = ((n - 2).factorial : ℝ) * (n - k : ℝ) := by
    dsimp [T]; rw [Nat.choose_one_right,
      show (m : ℝ) = (n - k : ℝ) by simp [m, Nat.cast_sub (by omega : k ≤ n)]]; ring
  have hbounds := sum_neg_one_pow_mul_antitone_bounds (r := m) (a := T)
    (fun j _ ↦ by dsimp [T]; positivity) hT_anti
  refine ⟨?_, by rw [hinex, ← hT0]; exact hbounds.2 (by omega)⟩
  have hsplit2 : ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * T j =
      T 0 - T 1 + ∑ j ∈ Finset.range (m - 2), (-1 : ℝ) ^ j * T (j + 2) := by
    conv_lhs => rw [show m = (m - 2) + 2 by omega]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [pow_zero, one_mul, zero_add, pow_one, neg_one_mul]
    have hcong : ∑ j ∈ Finset.range (m - 2), (-1 : ℝ) ^ (j + 1 + 1) * T (j + 1 + 1) =
        ∑ j ∈ Finset.range (m - 2), (-1 : ℝ) ^ j * T (j + 2) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [pow_add, pow_add]; ring
    rw [hcong]
    ring
  have hrem := sum_neg_one_pow_mul_antitone_bounds (r := m - 2) (a := fun j ↦ T (j + 2))
    (fun j _ ↦ by dsimp [T]; positivity) (fun j hj ↦ hT_anti (j + 2) (by omega))
  have hT1 : T 1 ≤ ((n - 2).factorial : ℝ) * ((n - k : ℝ) ^ 2 / (2 * (n - 2 : ℝ))) := by
    dsimp [T]
    have hc := congrArg (Nat.cast (R := ℝ)) (Nat.choose_two_right m)
    rw [Nat.cast_div (Nat.even_mul_pred_self m).two_dvd (by norm_num),
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m)] at hc
    have hc2 : (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
      simpa only [Nat.cast_one, Nat.cast_ofNat] using hc
    have hf3 : ((n - 2 - 1).factorial : ℝ) = ((n - 2).factorial : ℝ) / ((n - 2 : ℕ) : ℝ) := by
      rw [show n - 2 = (n - 2 - 1) + 1 by omega, Nat.factorial_succ]; push_cast
      have : (0 : ℝ) < (n - 2 - 1 : ℕ) + 1 := by positivity
      field_simp
    have hcm : (m : ℝ) = (n - k : ℝ) := by simp [m, Nat.cast_sub (by omega : k ≤ n)]
    have hcn2 : ((n - 2 : ℕ) : ℝ) = (n - 2 : ℝ) := by simp [Nat.cast_sub (by omega : 2 ≤ n)]
    rw [hc2, hf3, hcm, hcn2]
    have hn2pos : (0 : ℝ) < (n - 2 : ℝ) := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
      linarith
    have hnk : (0 : ℝ) ≤ (n - k : ℝ) := by
      have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k ≤ n)
      linarith
    have hnum : (n - k : ℝ) * ((n - k : ℝ) - 1) ≤ (n - k : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hnk
    calc (n - k : ℝ) * ((n - k : ℝ) - 1) / 2 * (((n - 2).factorial : ℝ) / (n - 2 : ℝ))
        = ((n - 2).factorial : ℝ) * ((n - k : ℝ) * ((n - k : ℝ) - 1) / (2 * (n - 2 : ℝ))) := by
            field_simp
      _ ≤ ((n - 2).factorial : ℝ) * ((n - k : ℝ) ^ 2 / (2 * (n - 2 : ℝ))) := by gcongr
  rw [hinex, hsplit2]; linarith [hrem.1, hT0, hT1]

private lemma exp_one_le_eleven_div_four : Real.exp 1 ≤ (11 : ℝ) / 4 := by
  have hb := Real.exp_bound' (x := (1 : ℝ)) zero_le_one le_rfl (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb ⊢; linarith

private lemma nine_lt_log_of_ten_thousand_le {n : ℕ} (hn : 10000 ≤ n) :
    (9 : ℝ) < Real.log (n : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have hexp9 : Real.exp 9 = (Real.exp 1) ^ 9 := by simp [← Real.exp_nsmul]
  have h1 : (Real.exp 1) ^ 9 ≤ ((11 : ℝ) / 4) ^ 9 :=
    pow_le_pow_left₀ (Real.exp_nonneg 1) exp_one_le_eleven_div_four 9
  have h2 : ((11 : ℝ) / 4) ^ 9 < 10000 := by norm_num
  have h3 : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma two_mul_cutoff_sq_le {n : ℕ} (hn : 10000 ≤ n) :
    2 * (2 * Real.log (n : ℝ) + 8) ^ 2 ≤ (n : ℝ) := by
  set y := Real.log (n : ℝ); have hy9 : 9 < y := nine_lt_log_of_ten_thousand_le hn
  have hpoly : 3 * y + 12 ≤ 1 + (y / 2) + (y / 2) ^ 2 / 2 + (y / 2) ^ 3 / 6 + (y / 2) ^ 4 / 24 := by
    nlinarith [sq_nonneg (y - 9)]
  have hexp_half : 1 + (y / 2) + (y / 2) ^ 2 / 2 + (y / 2) ^ 3 / 6 + (y / 2) ^ 4 / 24 ≤
      Real.exp (y / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := y / 2) (by linarith) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
  have h2 : 2 * (2 * y + 8) ^ 2 ≤ (3 * y + 12) ^ 2 := by nlinarith
  have h3 : (3 * y + 12) ^ 2 ≤ (Real.exp (y / 2)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (hpoly.trans hexp_half) 2
  have h4 : (Real.exp (y / 2)) ^ 2 = (n : ℝ) := by
    rw [sq, ← Real.exp_add, add_halves, Real.exp_log (by positivity)]
  linarith

private lemma two_mul_three_pow_le_factorial {M : ℕ} (hM : 7 ≤ M) :
    2 * (3 : ℝ) ^ M ≤ (M.factorial : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ m hm ih =>
    rw [pow_succ, Nat.factorial_succ]; push_cast
    have hm7 : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith

private lemma two_pow_mul_sq_le_pred_factorial {n : ℕ} (hn : 10 ≤ n) :
    (2 : ℝ) ^ n * (n : ℝ) ^ 2 ≤ ((n - 1).factorial : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ m hm ih =>
    rw [pow_succ, show m + 1 - 1 = (m - 1) + 1 by omega, Nat.factorial_succ]; push_cast
    have hm_real : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hsq : ((m : ℝ) + 1) ^ 2 ≤ 2 * (m : ℝ) ^ 2 := by nlinarith
    rw [show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by rw [Nat.cast_sub (by omega)]; ring]
    calc (2 : ℝ) ^ m * 2 * ((m : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ m * 2 * (2 * (m : ℝ) ^ 2) := by gcongr
      _ = 4 * ((2 : ℝ) ^ m * (m : ℝ) ^ 2) := by ring
      _ ≤ (m : ℝ) * ((m - 1).factorial : ℝ) := by nlinarith

private lemma factorial_div_sub_eq_prod {n i : ℕ} (hi : i ≤ n - 1) :
    ((n - 1).factorial : ℝ) =
      ((n - 1 - i).factorial : ℝ) * ∏ j ∈ Finset.range i, ((n - 1 - j : ℕ) : ℝ) := by
  induction i with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ]
    have hfact : ((n - 1 - j).factorial : ℝ) =
        ((n - 1 - j : ℕ) : ℝ) * ((n - 1 - (j + 1)).factorial : ℝ) := by
      rw [show n - 1 - j = (n - 1 - (j + 1)) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    calc ((n - 1).factorial : ℝ)
        = ((n - 1 - j).factorial : ℝ) * ∏ m ∈ Finset.range j, ((n - 1 - m : ℕ) : ℝ) :=
          ih (by omega)
      _ = ((n - 1 - (j + 1)).factorial : ℝ) *
            ((∏ m ∈ Finset.range j, ((n - 1 - m : ℕ) : ℝ)) * ((n - 1 - j : ℕ) : ℝ)) := by
          rw [hfact]; ring

private lemma prod_sub_le_pow (n i : ℕ) :
    ∏ j ∈ Finset.range i, ((n - 1 - j : ℕ) : ℝ) ≤ (n : ℝ) ^ i := by
  induction i with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, pow_succ]
    exact mul_le_mul ih (Nat.cast_le.mpr (by omega)) (by positivity) (by positivity)

private lemma one_sub_sum_le_prod_one_sub {r : ℕ} {f : ℕ → ℝ}
    (hf : ∀ j < r, 0 ≤ f j ∧ f j ≤ 1) :
    1 - ∑ j ∈ Finset.range r, f j ≤ ∏ j ∈ Finset.range r, (1 - f j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hr := hf r (Nat.lt_succ_self r); have ih' := ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)
    have hS : 0 ≤ ∑ j ∈ Finset.range r, f j :=
      Finset.sum_nonneg fun j hj ↦ (hf j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))).1
    have hnonneg : 0 ≤ 1 - f r := sub_nonneg.mpr hr.2
    nlinarith [mul_nonneg hS hr.1]

private lemma choose_factorial_step_le {n k i : ℕ} (_hk : 1 ≤ k) (hkn : k ≤ n) (hi : i + 1 < k) :
    ((i + 1 : ℕ) : ℝ) * (((k - 1).choose (i + 1) : ℝ) * ((n - 1 - (i + 1)).factorial : ℝ) /
        ((n - 1).factorial : ℝ)) ≤
      ((k - 1).choose i : ℝ) * ((n - 1 - i).factorial : ℝ) / ((n - 1).factorial : ℝ) := by
  have hch : ((i + 1 : ℕ) : ℝ) * ((k - 1).choose (i + 1) : ℝ) =
      ((k - 1 - i : ℕ) : ℝ) * ((k - 1).choose i : ℝ) := by
    exact_mod_cast (by rw [mul_comm, Nat.choose_succ_right_eq (k - 1) i, mul_comm] :
      (i + 1) * (k - 1).choose (i + 1) = (k - 1 - i) * (k - 1).choose i)
  have hfact : ((n - 1 - i).factorial : ℝ) =
      ((n - 1 - i : ℕ) : ℝ) * ((n - 1 - (i + 1)).factorial : ℝ) := by
    rw [show n - 1 - i = (n - 1 - (i + 1)) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hki : ((k - 1 - i : ℕ) : ℝ) ≤ ((n - 1 - i : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  calc ((i + 1 : ℕ) : ℝ) * (((k - 1).choose (i + 1) : ℝ) *
        ((n - 1 - (i + 1)).factorial : ℝ) / ((n - 1).factorial : ℝ))
      = (((k - 1 - i : ℕ) : ℝ) * ((k - 1).choose i : ℝ)) *
          ((n - 1 - (i + 1)).factorial : ℝ) / ((n - 1).factorial : ℝ) := by
          rw [← mul_div_assoc, ← mul_assoc, hch]
    _ ≤ (((n - 1 - i : ℕ) : ℝ) * ((k - 1).choose i : ℝ)) *
          ((n - 1 - (i + 1)).factorial : ℝ) / ((n - 1).factorial : ℝ) := by gcongr
    _ = ((k - 1).choose i : ℝ) * ((n - 1 - i).factorial : ℝ) / ((n - 1).factorial : ℝ) := by
          rw [hfact]; ring

private lemma tail_choose_factorial_div_le {n k M : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hM : 7 ≤ M) (hMn : 2 * Real.log (n : ℝ) ≤ (M : ℝ)) :
    ∑ i ∈ Finset.Ico M k,
      ((k - 1).choose i : ℝ) * ((n - 1 - i).factorial : ℝ) / ((n - 1).factorial : ℝ) ≤
      1 / (n : ℝ) ^ 2 := by
  let u : ℕ → ℝ := fun i ↦
    ((k - 1).choose i : ℝ) * ((n - 1 - i).factorial : ℝ) / ((n - 1).factorial : ℝ)
  change ∑ i ∈ Finset.Ico M k, u i ≤ 1 / (n : ℝ) ^ 2
  by_cases hMk : k ≤ M
  · rw [Finset.Ico_eq_empty_of_le hMk, Finset.sum_empty]; positivity
  · have hMk' : M < k := Nat.lt_of_not_le hMk
    have h_ratio : ∀ i, M ≤ i → i + 1 < k → u (i + 1) ≤ (1 / 2 : ℝ) * u i := fun i hi hik ↦ by
      have hi2 : (2 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ i + 1)
      have h2u : 2 * u (i + 1) ≤ ((i + 1 : ℕ) : ℝ) * u (i + 1) :=
        mul_le_mul_of_nonneg_right hi2 (by dsimp [u]; positivity)
      linarith [h2u, choose_factorial_step_le (by omega) hkn hik]
    have h_step : ∀ r, M + r < k → u (M + r) ≤ (1 / 2 : ℝ) ^ r * u M := fun r hr ↦ by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [show M + (r + 1) = (M + r) + 1 by omega, pow_succ']
        linarith [h_ratio (M + r) (by omega) (by omega),
          mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have huM : u M ≤ 1 / (M.factorial : ℝ) := by
      have hgen : ∀ j, j < k → u j ≤ 1 / (j.factorial : ℝ) := fun j hj ↦ by
        induction j with
        | zero => dsimp [u]; simp [div_self (by positivity : ((n - 1).factorial : ℝ) ≠ 0)]
        | succ j ih =>
          have hj1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
          have hmul2 : ((j + 1 : ℕ) : ℝ) * u (j + 1) ≤ 1 / (j.factorial : ℝ) :=
            (choose_factorial_step_le (by omega) hkn hj).trans (ih (by omega))
          rw [Nat.factorial_succ]; push_cast
          have hinv := mul_le_mul_of_nonneg_left hmul2 (inv_nonneg.mpr hj1.le)
          rw [← mul_assoc, inv_mul_cancel₀ hj1.ne', one_mul] at hinv
          refine hinv.trans_eq ?_
          have hjj : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; rfl
          have hjp : (0 : ℝ) < (j.factorial : ℝ) := by positivity
          rw [hjj]
          field_simp
      exact hgen M hMk'
    have hsum_le : ∑ i ∈ Finset.Ico M k, u i ≤ 2 * u M := by
      rw [Finset.sum_Ico_eq_sum_range]
      calc ∑ r ∈ Finset.range (k - M), u (M + r)
          ≤ ∑ r ∈ Finset.range (k - M), (1 / 2 : ℝ) ^ r * u M :=
            Finset.sum_le_sum fun r hr ↦ h_step r (by have := Finset.mem_range.mp hr; omega)
        _ = (∑ r ∈ Finset.range (k - M), (1 / 2 : ℝ) ^ r) * u M := (Finset.sum_mul _ _ _).symm
        _ ≤ 2 * u M := by
            refine mul_le_mul_of_nonneg_right ?_ (by dsimp [u]; positivity)
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k - M) := by positivity
            linarith [show ((1 / 2 : ℝ) ^ (k - M) - 1) / (1 / 2 - 1) =
              2 - 2 * (1 / 2 : ℝ) ^ (k - M) by ring]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn2_le : (n : ℝ) ^ 2 ≤ (3 : ℝ) ^ M := by
      have hn2_exp : (n : ℝ) ^ 2 = Real.exp (2 * Real.log (n : ℝ)) := by
        rw [show 2 * Real.log (n : ℝ) = Real.log (n : ℝ) + Real.log (n : ℝ) by ring,
          Real.exp_add, Real.exp_log hn_pos, sq]
      have hm_eq : Real.exp (M : ℝ) = (Real.exp 1) ^ M := by simp [← Real.exp_nsmul]
      have h3M : Real.exp (M : ℝ) ≤ (3 : ℝ) ^ M :=
        hm_eq ▸ pow_le_pow_left₀ (Real.exp_nonneg 1)
          (exp_one_le_eleven_div_four.trans (by norm_num)) M
      linarith [Real.exp_le_exp.mpr hMn]
    have hfact_ge : 2 * (n : ℝ) ^ 2 ≤ (M.factorial : ℝ) :=
      (mul_le_mul_of_nonneg_left hn2_le (by norm_num)).trans (two_mul_three_pow_le_factorial hM)
    have h1 : 2 * u M ≤ 2 / (M.factorial : ℝ) := by
      calc 2 * u M ≤ 2 * (1 / (M.factorial : ℝ)) := by linarith [huM]
        _ = 2 / (M.factorial : ℝ) := by ring
    have h2 : 2 / (M.factorial : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    exact hsum_le.trans (h1.trans h2)

private lemma abs_sum_choose_numDerangements_sub_le {n k : ℕ} (hn : 10000 ≤ n) (hk : 2 ≤ k)
    (hkn : k ≤ n - 2) :
    |∑ i ∈ Finset.range k, ((k - 1).choose i : ℝ) * (numDerangements (n - 1 - i) : ℝ) /
        ((n - 1).factorial : ℝ) - Real.exp (-1) * (1 + 1 / (n : ℝ)) ^ (k - 1)| ≤
      74 * (k : ℝ) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  let A : ℝ := ∑ i ∈ Finset.range k,
    ((k - 1).choose i : ℝ) * (numDerangements (n - 1 - i) : ℝ) / ((n - 1).factorial : ℝ)
  let B : ℝ := Real.exp (-1) * ∑ i ∈ Finset.range k,
    ((k - 1).choose i : ℝ) * ((n - 1 - i).factorial : ℝ) / ((n - 1).factorial : ℝ)
  let D : ℝ := Real.exp (-1) * (1 + 1 / (n : ℝ)) ^ (k - 1)
  change |A - D| ≤ 74 * (k : ℝ) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by linarith [nine_lt_log_of_ten_thousand_le hn]
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1_le_klog : 1 / (n : ℝ) ^ 2 ≤ (k : ℝ) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
    gcongr; nlinarith [sq_nonneg (Real.log (n : ℝ) - 1)]
  have hAB : |A - B| ≤ 1 / (n : ℝ) ^ 2 := by
    have hdiff : A - B = ∑ i ∈ Finset.range k, ((k - 1).choose i : ℝ) *
        ((numDerangements (n - 1 - i) : ℝ) - ((n - 1 - i).factorial : ℝ) / Real.exp 1) /
        ((n - 1).factorial : ℝ) := by
      dsimp [A, B]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Real.exp_neg, div_eq_mul_inv]; ring
    rw [hdiff]
    calc |∑ i ∈ Finset.range k, ((k - 1).choose i : ℝ) *
          ((numDerangements (n - 1 - i) : ℝ) - ((n - 1 - i).factorial : ℝ) / Real.exp 1) /
          ((n - 1).factorial : ℝ)|
        ≤ ∑ i ∈ Finset.range k, |((k - 1).choose i : ℝ) *
            ((numDerangements (n - 1 - i) : ℝ) - ((n - 1 - i).factorial : ℝ) / Real.exp 1) /
            ((n - 1).factorial : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range k, ((k - 1).choose i : ℝ) / ((n - 1).factorial : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : |((k - 1).choose i : ℝ)| = ((k - 1).choose i : ℝ) :=
            abs_of_nonneg (Nat.cast_nonneg _)
          have h2 : |((n - 1).factorial : ℝ)| = ((n - 1).factorial : ℝ) :=
            abs_of_nonneg (Nat.cast_nonneg _)
          rw [abs_div, abs_mul, h1, h2]
          have hinv : 1 / (((n - 1 - i : ℕ) : ℝ) + 1) ≤ 1 :=
            div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ (n - 1 - i : ℕ) by positivity])
              (by positivity)
          exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _)
            ((abs_numDerangements_sub_div_exp_le (n - 1 - i)).trans hinv)) (Nat.cast_nonneg _)
      _ = ((2 ^ (k - 1) : ℕ) : ℝ) / ((n - 1).factorial : ℝ) := by
          rw [← Finset.sum_div]; congr 1
          rw [show k = k - 1 + 1 by omega]; exact_mod_cast Nat.sum_range_choose (k - 1)
      _ ≤ (2 : ℝ) ^ n / ((n - 1).factorial : ℝ) := by
          gcongr; push_cast; exact pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ 1 / (n : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          exact two_pow_mul_sq_le_pred_factorial (by omega)
  let u : ℕ → ℝ := fun i ↦
    ((k - 1).choose i : ℝ) * ((n - 1 - i).factorial : ℝ) / ((n - 1).factorial : ℝ)
  let v : ℕ → ℝ := fun i ↦ ((k - 1).choose i : ℝ) / (n : ℝ) ^ i
  have hD_sum : D = Real.exp (-1) * ∑ i ∈ Finset.range k, v i := by
    dsimp [D, v]; congr 1
    rw [show (1 + 1 / (n : ℝ)) ^ (k - 1) = (1 / (n : ℝ) + 1) ^ (k - 1) by ring, add_pow,
      show k - 1 + 1 = k by omega]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, one_div, inv_pow, div_eq_mul_inv, mul_comm]
  have hv_le_u : ∀ i, i < k → v i ≤ u i := fun i hik ↦ by
    dsimp [v, u]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc ((k - 1).choose i : ℝ) * ((n - 1).factorial : ℝ)
        = ((k - 1).choose i : ℝ) * (((n - 1 - i).factorial : ℝ) *
            ∏ j ∈ Finset.range i, ((n - 1 - j : ℕ) : ℝ)) := by
          rw [factorial_div_sub_eq_prod (n := n) (i := i) (by omega)]
      _ ≤ ((k - 1).choose i : ℝ) * (((n - 1 - i).factorial : ℝ) * (n : ℝ) ^ i) := by
          gcongr; exact prod_sub_le_pow n i
      _ = ((k - 1).choose i : ℝ) * ((n - 1 - i).factorial : ℝ) * (n : ℝ) ^ i := by ring
  let M := Nat.ceil (2 * Real.log (n : ℝ)) + 7
  have hMn : 2 * Real.log (n : ℝ) ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 7)
  have hM_le_real : (M : ℝ) ≤ 2 * Real.log (n : ℝ) + 8 := by
    have hceil := Nat.ceil_lt_add_one (a := 2 * Real.log (n : ℝ)) (by positivity)
    push_cast [M]; linarith
  have hM_le_3log : (M : ℝ) ≤ 3 * Real.log (n : ℝ) := by
    linarith [nine_lt_log_of_ten_thousand_le hn]
  have h2M2 : 2 * (M : ℝ) ^ 2 ≤ (n : ℝ) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hM_le_real 2) (by norm_num)).trans
      (two_mul_cutoff_sq_le hn)
  have hhead_term : ∀ i, i < M → i < k → u i - v i ≤ 2 * (i : ℝ) ^ 2 / (n : ℝ) * v i := by
    intro i hiM hik
    let P : ℝ := ∏ j ∈ Finset.range i, ((n - 1 - j : ℕ) : ℝ) / (n : ℝ)
    have hP_ge : 1 - (i : ℝ) ^ 2 / (n : ℝ) ≤ P := by
      have hterm : ∀ j < i, ((n - 1 - j : ℕ) : ℝ) / (n : ℝ) =
          1 - ((j + 1 : ℕ) : ℝ) / (n : ℝ) := fun j hj ↦ by
        have hsub : ((n - 1 - j : ℕ) : ℝ) = (n : ℝ) - ((j + 1 : ℕ) : ℝ) := by
          rw [show n - 1 - j = n - (j + 1) by omega, Nat.cast_sub (by omega)]
        rw [hsub, sub_div, div_self hn_pos.ne']
      have hweier : 1 - ∑ j ∈ Finset.range i, ((j + 1 : ℕ) : ℝ) / (n : ℝ) ≤
          ∏ j ∈ Finset.range i, (1 - ((j + 1 : ℕ) : ℝ) / (n : ℝ)) :=
        one_sub_sum_le_prod_one_sub fun j hj ↦ ⟨by positivity,
          (div_le_one hn_pos).mpr (Nat.cast_le.mpr (by omega))⟩
      have hprod_eq : P = ∏ j ∈ Finset.range i, (1 - ((j + 1 : ℕ) : ℝ) / (n : ℝ)) :=
        Finset.prod_congr rfl fun j hj ↦ hterm j (Finset.mem_range.mp hj)
      have hsum_le : ∑ j ∈ Finset.range i, ((j + 1 : ℕ) : ℝ) / (n : ℝ) ≤ (i : ℝ) ^ 2 / (n : ℝ) := by
        rw [← Finset.sum_div]; refine div_le_div_of_nonneg_right ?_ hn_pos.le
        calc ∑ j ∈ Finset.range i, ((j + 1 : ℕ) : ℝ)
            ≤ ∑ _j ∈ Finset.range i, (i : ℝ) := Finset.sum_le_sum fun j hj ↦
              Nat.cast_le.mpr (by have := Finset.mem_range.mp hj; omega)
          _ = (i : ℝ) ^ 2 := by simp [sq]
      linarith [hprod_eq ▸ hweier, hsum_le]
    have hi2_le : (i : ℝ) ^ 2 / (n : ℝ) ≤ 1 / 2 := by
      have hi_sq : 2 * (i : ℝ) ^ 2 ≤ 2 * (M : ℝ) ^ 2 := by gcongr
      rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
    have hP_half : 1 / 2 ≤ P := by linarith
    have huP : u i * P = v i := by
      have hP_div : P = (∏ j ∈ Finset.range i, ((n - 1 - j : ℕ) : ℝ)) / (n : ℝ) ^ i := by
        simp only [P, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
      dsimp [u, v]; rw [hP_div, div_mul_div_comm]
      have hfac := factorial_div_sub_eq_prod (n := n) (i := i) (by omega)
      have hn1_ne : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hni_ne : (n : ℝ) ^ i ≠ 0 := pow_ne_zero i hn_pos.ne'
      calc (((k - 1).choose i : ℝ) * ((n - 1 - i).factorial : ℝ) *
              ∏ j ∈ Finset.range i, ((n - 1 - j : ℕ) : ℝ)) /
            (((n - 1).factorial : ℝ) * (n : ℝ) ^ i)
          = (((k - 1).choose i : ℝ) * ((n - 1).factorial : ℝ)) /
              (((n - 1).factorial : ℝ) * (n : ℝ) ^ i) := by rw [mul_assoc, ← hfac]
        _ = ((k - 1).choose i : ℝ) / (n : ℝ) ^ i := by field_simp
    have huv_nonneg : 0 ≤ u i - v i := sub_nonneg.mpr (hv_le_u i hik)
    have hmul_le : (1 / 2 : ℝ) * (u i - v i) ≤ (u i - v i) * P := by
      rw [mul_comm (u i - v i) P]; exact mul_le_mul_of_nonneg_right hP_half huv_nonneg
    have h1P : (u i - v i) * P = v i * (1 - P) := by
      calc (u i - v i) * P = u i * P - v i * P := sub_mul _ _ _
        _ = v i - v i * P := by rw [huP]
        _ = v i * (1 - P) := by ring
    have hv_le2 : v i * (1 - P) ≤ v i * ((i : ℝ) ^ 2 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by dsimp [v]; positivity)
    calc u i - v i = 2 * ((1 / 2 : ℝ) * (u i - v i)) := by ring
      _ ≤ 2 * (v i * ((i : ℝ) ^ 2 / (n : ℝ))) := by linarith
      _ = 2 * (i : ℝ) ^ 2 / (n : ℝ) * v i := by ring
  have hBD : |B - D| ≤ 73 * (k : ℝ) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range k, u i - ∑ i ∈ Finset.range k, v i :=
      sub_nonneg.mpr (Finset.sum_le_sum fun i hi ↦ hv_le_u i (Finset.mem_range.mp hi))
    have hBD_eq : |B - D| = Real.exp (-1) *
        (∑ i ∈ Finset.range k, u i - ∑ i ∈ Finset.range k, v i) := by
      rw [hD_sum]; dsimp [B, u]
      rw [← mul_sub, abs_mul, abs_of_nonneg (Real.exp_nonneg (-1)), abs_of_nonneg hsum_nonneg]
    have hsplit_sum : ∑ i ∈ Finset.range k, u i - ∑ i ∈ Finset.range k, v i =
        ∑ i ∈ Finset.range (min k M), (u i - v i) + ∑ i ∈ Finset.Ico M k, (u i - v i) := by
      rw [← Finset.sum_sub_distrib]
      by_cases hMk : k ≤ M
      · rw [min_eq_left hMk, Finset.Ico_eq_empty_of_le hMk, Finset.sum_empty, add_zero]
      · rw [min_eq_right (Nat.le_of_not_le hMk),
          ← Finset.sum_range_add_sum_Ico _ (Nat.le_of_not_le hMk)]
    have htail_le : ∑ i ∈ Finset.Ico M k, (u i - v i) ≤ 1 / (n : ℝ) ^ 2 :=
      (Finset.sum_le_sum fun _ _ ↦ sub_le_self _ (by dsimp [v]; positivity)).trans
        (tail_choose_factorial_div_le (by omega) hk (by omega) (Nat.le_add_left 7 _) hMn)
    have hsum_v : ∑ i ∈ Finset.range k, v i = (1 + 1 / (n : ℝ)) ^ (k - 1) :=
      mul_left_cancel₀ (Real.exp_ne_zero (-1)) hD_sum.symm
    have hv_Ico : ∑ i ∈ Finset.Ico 1 k, v i ≤ 2 * (k : ℝ) / (n : ℝ) := by
      have hsplit1 := Finset.sum_range_add_sum_Ico v (by omega : 1 ≤ k)
      have hv0 : ∑ i ∈ Finset.range 1, v i = 1 := by simp [v]
      have hsum_v_le : (1 + 1 / (n : ℝ)) ^ (k - 1) ≤ Real.exp ((k - 1 : ℕ) / (n : ℝ)) := by
        calc (1 + 1 / (n : ℝ)) ^ (k - 1) ≤ (Real.exp (1 / (n : ℝ))) ^ (k - 1) :=
              pow_le_pow_left₀ (by positivity)
                (by linarith [Real.add_one_le_exp (1 / (n : ℝ))]) (k - 1)
          _ = Real.exp ((k - 1 : ℕ) / (n : ℝ)) := by
              rw [← Real.exp_nsmul, nsmul_eq_mul]; congr 1; ring
      have hkx : ((k - 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
        (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : k - 1 ≤ n))
      have hexp_b := Real.exp_bound' (x := ((k - 1 : ℕ) : ℝ) / (n : ℝ)) (by positivity) hkx
        (n := 1) Nat.one_pos
      norm_num [Finset.sum_range_one] at hexp_b
      have h2div : ((k - 1 : ℕ) : ℝ) / (n : ℝ) * 2 ≤ 2 * (k : ℝ) / (n : ℝ) := by
        have hk1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
        calc ((k - 1 : ℕ) : ℝ) / (n : ℝ) * 2 = 2 * ((k - 1 : ℕ) : ℝ) / (n : ℝ) := by ring
          _ ≤ 2 * (k : ℝ) / (n : ℝ) := by gcongr
      linarith [hsum_v, hsplit1, hv0, hsum_v_le, hexp_b, h2div]
    have hhead_le : ∑ i ∈ Finset.range (min k M), (u i - v i) ≤
        72 * (k : ℝ) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
      by_cases hk1 : min k M = 0
      · rw [hk1, Finset.range_zero, Finset.sum_empty]; positivity
      · have hmin1 : 1 ≤ min k M := Nat.pos_of_ne_zero hk1
        rw [← Finset.sum_range_add_sum_Ico (fun i ↦ u i - v i) hmin1, Finset.range_one,
          Finset.sum_singleton, show u 0 - v 0 = 0 by
            simp [u, v, div_self (by positivity : ((n - 1).factorial : ℝ) ≠ 0)], zero_add]
        have hterm_b : ∀ i ∈ Finset.Ico 1 (min k M),
            u i - v i ≤ 36 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) * v i := fun i hi ↦ by
          have hi_lt := (Finset.mem_Ico.mp hi).2
          have hiM : i < M := lt_of_lt_of_le hi_lt (min_le_right k M)
          have h1 := hhead_term i hiM (lt_of_lt_of_le hi_lt (min_le_left k M))
          have hi_sq : (i : ℝ) ^ 2 ≤ 9 * (Real.log (n : ℝ)) ^ 2 := by
            have hle3 : (i : ℝ) ≤ 3 * Real.log (n : ℝ) :=
              le_trans (by exact_mod_cast hiM.le) hM_le_3log
            calc (i : ℝ) ^ 2 ≤ (3 * Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hle3 2
              _ = 9 * (Real.log (n : ℝ)) ^ 2 := by ring
          have h2i : 2 * (i : ℝ) ^ 2 / (n : ℝ) ≤ 36 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) := by
            rw [show (36 : ℝ) * (Real.log (n : ℝ)) ^ 2 = 4 * (9 * (Real.log (n : ℝ)) ^ 2) by ring]
            have : 2 * (i : ℝ) ^ 2 ≤ 4 * (9 * (Real.log (n : ℝ)) ^ 2) := by
              linarith [hi_sq, sq_nonneg (Real.log (n : ℝ))]
            gcongr
          exact h1.trans (mul_le_mul_of_nonneg_right h2i (by dsimp [v]; positivity))
        calc ∑ i ∈ Finset.Ico 1 (min k M), (u i - v i)
            ≤ ∑ i ∈ Finset.Ico 1 (min k M),
                36 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) * v i := Finset.sum_le_sum hterm_b
          _ = 36 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) * ∑ i ∈ Finset.Ico 1 (min k M), v i :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ 36 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) * ∑ i ∈ Finset.Ico 1 k, v i :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Ico_subset_Ico_right (min_le_left k M))
                (fun _ _ _ ↦ by dsimp [v]; positivity)) (by positivity)
          _ ≤ 36 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) * (2 * (k : ℝ) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hv_Ico (by positivity)
          _ = 72 * (k : ℝ) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by ring
    have hexp_neg1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    rw [hBD_eq]
    refine (mul_le_of_le_one_left hsum_nonneg hexp_neg1).trans ?_
    calc ∑ i ∈ Finset.range k, u i - ∑ i ∈ Finset.range k, v i
        = ∑ i ∈ Finset.range (min k M), (u i - v i) + ∑ i ∈ Finset.Ico M k, (u i - v i) :=
          hsplit_sum
      _ ≤ 72 * (k : ℝ) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 +
            (k : ℝ) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
          linarith [hhead_le, htail_le, h1_le_klog]
      _ = 73 * (k : ℝ) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by ring
  have htri : |A - D| ≤ |A - B| + |B - D| := by
    simpa [sub_eq_add_neg, add_assoc] using abs_add_le (A - B) (B - D)
  calc |A - D| ≤ |A - B| + |B - D| := htri
    _ ≤ (k : ℝ) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 +
          73 * (k : ℝ) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by linarith [hAB, hBD, h1_le_klog]
    _ = 74 * (k : ℝ) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by ring

/-- Lemma 4, Eq. (2.5) (`diversity.tex:202-208`): asymptotic ratio
`|𝒩(ℋ_k)| / (n - 1)!` for `10000 ≤ n` and `2 ≤ k ≤ n - 2`. -/
theorem hittingPermFamily_asymptotic_mid_k {n k : ℕ} (hn : 10000 ≤ n) (hk : 2 ≤ k)
    (hkn : k ≤ n - 2) :
    |(#(hittingPermFamily n (HFamily n k)) : ℝ) / ((n - 1).factorial : ℝ) -
        (1 - Real.exp (-1) * (1 + 1 / (n : ℝ)) ^ (k - 1))| ≤
      74 * (k : ℝ) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  have hcard := card_hittingPermFamily_hFamily hk (by omega : k ≤ n)
  have hle := sum_choose_mul_numDerangements_le hk (by omega : k ≤ n)
  have hcast : (#(hittingPermFamily n (HFamily n k)) : ℝ) = ((n - 1).factorial : ℝ) -
      ∑ i ∈ Finset.range k, ((k - 1).choose i : ℝ) * (numDerangements (n - 1 - i) : ℝ) := by
    rw [hcard, Nat.cast_sub hle, Nat.cast_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_); push_cast; rfl
  have hfact_ne : ((n - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdiv : (#(hittingPermFamily n (HFamily n k)) : ℝ) / ((n - 1).factorial : ℝ) -
      (1 - Real.exp (-1) * (1 + 1 / (n : ℝ)) ^ (k - 1)) =
      -(∑ i ∈ Finset.range k, ((k - 1).choose i : ℝ) * (numDerangements (n - 1 - i) : ℝ) /
          ((n - 1).factorial : ℝ) - Real.exp (-1) * (1 + 1 / (n : ℝ)) ^ (k - 1)) := by
    rw [hcast, sub_div, div_self hfact_ne, ← Finset.sum_div]; ring
  rw [hdiv, abs_neg]
  exact abs_sum_choose_numDerangements_sub_le hn hk hkn

/-- Quantitative upper bound on the subtracted sum in `|𝒩(ℋ_k)| / (n - 1)!` for `10000 ≤ n` and
`2 ≤ k ≤ n - 2`. -/
theorem sum_choose_mul_numDerangements_div_factorial_le {n k : ℕ} (hn : 10000 ≤ n) (hk : 2 ≤ k)
    (hkn : k ≤ n - 2) :
    ∑ i ∈ Finset.range k, ((k - 1).choose i : ℝ) * (numDerangements (n - 1 - i) : ℝ) /
        ((n - 1).factorial : ℝ) ≤
      Real.exp (-1) * (1 + 1 / (n : ℝ)) ^ (k - 1) +
        74 * (k : ℝ) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  have h := (abs_le.mp (abs_sum_choose_numDerangements_sub_le hn hk hkn)).2
  linarith

end Asymptotics

end Papers.arxiv_2602_11796
