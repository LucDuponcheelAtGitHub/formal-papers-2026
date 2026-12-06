module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Ben Daniel, "Constant-Probability
   Witness Isolation Implies $\mathrm{NP}\subseteq\mathrm{P/poly}$", arXiv:2609.29302,
   https://arxiv.org/abs/2609.29302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29302.RegionalCollapse

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Region Families on Affine Lines and `𝔽_2^2` (`§2.2`, `§3.5`)

This module formalizes Section 2.2 (`Proposition 2.2`) and the explicit low-dimensional region
families of Section 3.5 (`Propositions 3.10–3.11`) of Sebastian Ben Daniel,
*"Constant-Probability Witness Isolation Implies $\mathrm{NP}\subseteq\mathrm{P/poly}$"*
(`arXiv:2609.29302`):

1. **Proposition 3.10 (`prop:lines` — All affine lines of `𝔽_2^d`)**: exact formulas for
   `f_ℱ(T)`, `g`, `c'`, and `ρ_N = N² / (3 N² - 6 N + 4) ≤ 1 / 3 + 4 / (3 N)`, plus both
   asymmetric and symmetric collapse implications on `{2, N}`-witness affine circuits.
2. **Proposition 3.11 (`prop:pointsandlines` — Points and lines of `𝔽_2^2`) & Proposition 2.2
   (`prop:dkmwaffine`)**: `f_ℱ(T) = |T|(5 - |T|)/10`, `g = 2/5`, `c = c' = 3/5`, `ρ = 1/2`,
   collapse at `3/5 + η` on `{1, 2}`-witness inputs (yielding DKMW's `2/3 + ε` Proposition 2.2 as
   an immediate corollary), and symmetric collapse at `1/2 + η` on `{1, 2, 4}`-witness inputs.
-/

public section

namespace Papers.arxiv_2609_29302

open Cslib Cslib.Circuits Turing.MultiTapeTM PaperLib
open scoped BigOperators

/-! ### 1. List-Based Region-Family Constructor and Quadratic Padding Helpers -/

/-- Build a `RegionFamily` from a nonempty list `L` of affine flats of `Fin d → ZMod 2` (`1 ≤ d`,
`1 ≤ L.length`). -/
@[expose]
noncomputable def RegionFamily.ofFlatList {d : ℕ} (hd : 1 ≤ d)
    (L : List (Finset (Fin d → ZMod 2))) (hL : 1 ≤ L.length)
    (hflats : ∀ K ∈ L, ∃ s, BinaryAffine.IsAffineFlatOfDim d s K) : RegionFamily :=
  have hex : ∀ i : Fin L.length,
      ∃ W : AffineSubspace (ZMod 2) (Fin d → ZMod 2),
        (W : Set (Fin d → ZMod 2)).Nonempty ∧
        (L[i.val]'(i.isLt) : Set (Fin d → ZMod 2)) = (W : Set (Fin d → ZMod 2)) := by
    intro i
    obtain ⟨s, W, hne, _, hset⟩ := hflats (L[i.val]'(i.isLt)) (List.getElem_mem _)
    exact ⟨W, hne, hset⟩
  RegionFamily.ofSubspaces hd hL (fun i => Classical.choose (hex i))
    (fun i => (Classical.choose_spec (hex i)).1)

/-- Region `i` of `RegionFamily.ofFlatList` has `regionFinset i = L[i.val]`. -/
@[simp]
theorem RegionFamily.regionFinset_ofFlatList {d : ℕ} (hd : 1 ≤ d)
    (L : List (Finset (Fin d → ZMod 2))) (hL : 1 ≤ L.length)
    (hflats : ∀ K ∈ L, ∃ s, BinaryAffine.IsAffineFlatOfDim d s K)
    (i : Fin L.length) :
    (RegionFamily.ofFlatList hd L hL hflats).regionFinset i = L[i.val]'(i.isLt) := by
  let hex : ∀ j : Fin L.length,
      ∃ W : AffineSubspace (ZMod 2) (Fin d → ZMod 2),
        (W : Set (Fin d → ZMod 2)).Nonempty ∧
        (L[j.val]'(j.isLt) : Set (Fin d → ZMod 2)) = (W : Set (Fin d → ZMod 2)) :=
    fun j =>
      let ⟨_, W, hne, _, hset⟩ := hflats (L[j.val]'(j.isLt)) (List.getElem_mem _)
      ⟨W, hne, hset⟩
  have hspec := Classical.choose_spec (hex i)
  unfold RegionFamily.ofFlatList
  dsimp only
  ext x
  exact (RegionFamily.mem_regionFinset_ofSubspaces hd hL _ _).trans (Set.ext_iff.mp hspec.2 x).symm

/-- Region `i` of `RegionFamily.ofFlatList` has `dim i = s` whenever `L[i.val]` is an affine
`s`-flat. -/
theorem RegionFamily.dim_ofFlatList {d : ℕ} (hd : 1 ≤ d)
    (L : List (Finset (Fin d → ZMod 2))) (hL : 1 ≤ L.length)
    (hflats : ∀ K ∈ L, ∃ s, BinaryAffine.IsAffineFlatOfDim d s K)
    {i : Fin L.length} {s : ℕ}
    (hs : BinaryAffine.IsAffineFlatOfDim d s (L[i.val]'(i.isLt))) :
    (RegionFamily.ofFlatList hd L hL hflats).dim i = s := by
  have hcard1 := (RegionFamily.ofFlatList hd L hL hflats).card_regionFinset i
  rw [RegionFamily.regionFinset_ofFlatList] at hcard1
  have hcard2 := hs.card_eq
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) (hcard1.symm.trans hcard2)

/-- `singletonFreq` of `RegionFamily.ofFlatList` equals the list fraction of flats meeting `T` in a
singleton. -/
theorem RegionFamily.singletonFreq_ofFlatList {d : ℕ} (hd : 1 ≤ d)
    (L : List (Finset (Fin d → ZMod 2))) (hL : 1 ≤ L.length)
    (hflats : ∀ K ∈ L, ∃ s, BinaryAffine.IsAffineFlatOfDim d s K)
    (T : Finset (Fin d → ZMod 2)) :
    (RegionFamily.ofFlatList hd L hL hflats).singletonFreq T =
      ((L.countP fun K => decide ((T ∩ K).card = 1)) : ℝ) / (L.length : ℝ) := by
  rw [(RegionFamily.ofFlatList hd L hL hflats).singletonFreq_eq_card_div T]
  congr 1
  congr 1
  have hl_eq : L = (List.finRange L.length).map fun i => L[i.val]'(i.isLt) :=
    List.ext_getElem (by simp) fun _ _ _ => by simp
  conv_rhs => rw [hl_eq, List.countP_map]
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
    ((List.nodup_finRange L.length).filter _)]
  refine Finset.card_bij (fun i _ => (⟨i.val, i.isLt⟩ : Fin L.length)) ?_ ?_ ?_
  · intro i hi
    have hreg : (T ∩ (RegionFamily.ofFlatList hd L hL hflats).regionFinset ⟨i.val, i.isLt⟩).card =
        (T ∩ L[i.val]'(i.isLt)).card :=
      congrArg (fun S : Finset (Fin d → ZMod 2) => (T ∩ S).card)
        (RegionFamily.regionFinset_ofFlatList hd L hL hflats ⟨i.val, i.isLt⟩)
    have hc : (T ∩ L[i.val]'(i.isLt)).card = 1 := hreg.symm.trans (Finset.mem_filter.mp hi).2
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, Function.comp_apply,
      decide_eq_true_eq, true_and]
    exact hc
  · intro i₁ _ i₂ _ h
    exact Fin.ext (congrArg Fin.val h)
  · intro j hj
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, Function.comp_apply,
      decide_eq_true_eq, true_and] at hj
    have hreg : (T ∩ (RegionFamily.ofFlatList hd L hL hflats).regionFinset j).card =
        (T ∩ L[j.val]'(j.isLt)).card :=
      congrArg (fun S : Finset (Fin d → ZMod 2) => (T ∩ S).card)
        (RegionFamily.regionFinset_ofFlatList hd L hL hflats j)
    exact ⟨⟨j.val, j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreg.trans hj⟩, rfl⟩

private theorem sq_le_two_pow {m : ℕ} (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  clear hm
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : (k + 1 + 4) ^ 2 ≤ 2 * (k + 4) ^ 2 := by
      ring_nf
      have := Nat.zero_le (k ^ 2)
      omega
    calc (k + 1 + 4) ^ 2
        ≤ 2 * (k + 4) ^ 2 := hstep
      _ ≤ 2 * 2 ^ (k + 4) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1 + 4) := by
          rw [← pow_succ', show k + 4 + 1 = k + 1 + 4 by omega]

private theorem nat_log_sq_le_self {y : ℕ} (hy : 16 ≤ y) : (Nat.log 2 y) ^ 2 ≤ y := by
  have hm4 : 4 ≤ Nat.log 2 y := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 4 ≤ y)
  exact (sq_le_two_pow hm4).trans (Nat.pow_log_le_self 2 (by omega))

/-- For any fixed `F : RegionFamily`, quadratic padding `L(ℓ) = ℓ ^ 2` eventually accommodates all
length-`ℓ` tagged gadgets of `F`. -/
theorem eventually_descLength_taggedGadget_le_sq (F : RegionFamily) :
    ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀,
      ℓ ≤ ℓ ^ 2 ∧
      ∀ (Q : Finset CircuitDesc) (hQ : Q.card = F.m),
        Q ⊆ circuitDescsOfLength ℓ → (taggedGadget F ℓ Q hQ).descLength ≤ ℓ ^ 2 := by
  set C := F.d + F.totalBlocks * (1 + F.d) + 1
  have hC1 : 1 ≤ C := by dsimp only [C]; omega
  set ℓ₀ := max 16 ((8192 * C) ^ 2 * (32 * C) + 1)
  refine ⟨ℓ₀, fun ℓ hℓ => ⟨by nlinarith, fun Q hQ hsub => ?_⟩⟩
  have hℓ16 : 16 ≤ ℓ := (le_max_left _ _).trans hℓ
  have hℓ_big : (8192 * C) ^ 2 * (32 * C) ≤ ℓ := by
    have := (le_max_right 16 ((8192 * C) ^ 2 * (32 * C) + 1)).trans hℓ
    omega
  have hdesc := descLength_taggedGadget_le F ℓ Q hQ hsub
  set M := F.d + F.totalBlocks * (ℓ + F.d) + 1
  have hM_le : M ≤ C * ℓ := by
    dsimp only [M, C]
    have h1 : F.d * 1 ≤ F.d * ℓ := Nat.mul_le_mul_left _ (by omega)
    have h2 : (F.totalBlocks * F.d) * 1 ≤ (F.totalBlocks * F.d) * ℓ :=
      Nat.mul_le_mul_left _ (by omega)
    linarith
  have h32M_le : 32 * M ≤ 32 * C * ℓ := by linarith
  have hy16 : 16 ≤ 32 * C * ℓ := by nlinarith
  have hlog_sq := nat_log_sq_le_self hy16
  have hlog_pos : 1 ≤ Nat.log 2 (32 * C * ℓ) :=
    Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 1 ≤ 32 * C * ℓ)
  have hlog_le : Nat.log 2 (32 * M) + 1 ≤ 2 * Nat.log 2 (32 * C * ℓ) := by
    have hm := Nat.log_mono_right (b := 2) h32M_le
    omega
  have hprod_le : 4096 * M * (Nat.log 2 (32 * M) + 1) ≤
      8192 * C * ℓ * Nat.log 2 (32 * C * ℓ) := by
    calc 4096 * M * (Nat.log 2 (32 * M) + 1)
        ≤ 4096 * (C * ℓ) * (2 * Nat.log 2 (32 * C * ℓ)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4096 hM_le) hlog_le
      _ = 8192 * C * ℓ * Nat.log 2 (32 * C * ℓ) := by ring
  have hsq_le : (8192 * C * ℓ * Nat.log 2 (32 * C * ℓ)) ^ 2 ≤ (ℓ ^ 2) ^ 2 := by
    calc (8192 * C * ℓ * Nat.log 2 (32 * C * ℓ)) ^ 2
        = (8192 * C) ^ 2 * ℓ ^ 2 * (Nat.log 2 (32 * C * ℓ)) ^ 2 := by ring
      _ ≤ (8192 * C) ^ 2 * ℓ ^ 2 * (32 * C * ℓ) := Nat.mul_le_mul_left _ hlog_sq
      _ = ((8192 * C) ^ 2 * (32 * C)) * ℓ ^ 3 := by ring
      _ ≤ ℓ * ℓ ^ 3 := Nat.mul_le_mul_right _ hℓ_big
      _ = (ℓ ^ 2) ^ 2 := by ring
  have hbase_le : 8192 * C * ℓ * Nat.log 2 (32 * C * ℓ) ≤ ℓ ^ 2 := by
    nlinarith
  exact hdesc.trans (hprod_le.trans hbase_le)

/-- Pulling an inverse-polynomial lower bound back along `ℓ ↦ ℓ ^ 2` preserves
`IsEventuallyInvPolyBoundedBelow`. -/
theorem IsEventuallyInvPolyBoundedBelow.comp_sq {η : ℕ → ℝ}
    (hη : IsEventuallyInvPolyBoundedBelow η) :
    IsEventuallyInvPolyBoundedBelow (fun ℓ => η (ℓ ^ 2)) := by
  obtain ⟨k, L₀, hge⟩ := hη
  refine ⟨2 * k, max L₀ 1, fun ℓ hℓ => ?_⟩
  have h1 : L₀ ≤ ℓ ^ 2 := by
    have : L₀ ≤ ℓ := (le_max_left _ _).trans hℓ
    have : 1 ≤ ℓ := (le_max_right _ _).trans hℓ
    nlinarith
  refine le_trans ?_ (hge (ℓ ^ 2) h1)
  have hbase : (((ℓ ^ 2 : ℕ) : ℝ) + 1) ^ k ≤ (((ℓ : ℝ) + 1) ^ (2 * k)) := by
    have h2 : ((ℓ ^ 2 : ℕ) : ℝ) + 1 ≤ ((ℓ : ℝ) + 1) ^ 2 := by
      push_cast
      have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
      nlinarith
    calc (((ℓ ^ 2 : ℕ) : ℝ) + 1) ^ k
        ≤ (((ℓ : ℝ) + 1) ^ 2) ^ k := pow_le_pow_left₀ (by positivity) h2 k
      _ = ((ℓ : ℝ) + 1) ^ (2 * k) := (pow_mul _ 2 k).symm
  exact one_div_le_one_div_of_le (by positivity) hbase

/-- Clamping an inverse-polynomially bounded-below function `η` by a positive constant `c₀ > 0`
preserves `IsEventuallyInvPolyBoundedBelow`. -/
theorem IsEventuallyInvPolyBoundedBelow.min_const {η : ℕ → ℝ}
    (hη : IsEventuallyInvPolyBoundedBelow η) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    IsEventuallyInvPolyBoundedBelow (fun n => min (η n) c₀) := by
  obtain ⟨k, L₀, hge⟩ := hη
  refine ⟨max k 1, max L₀ (Nat.ceil (1 / c₀)), fun n hn => ?_⟩
  have hn_L₀ : L₀ ≤ n := (le_max_left _ _).trans hn
  have hn_c : Nat.ceil (1 / c₀) ≤ n := (le_max_right _ _).trans hn
  refine le_min ?_ ?_
  · refine le_trans ?_ (hge n hn_L₀)
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (le_max_left k 1)
  · have h1 : (1 : ℝ) / c₀ ≤ (n : ℝ) + 1 := by
      have := (Nat.le_ceil (1 / c₀)).trans (Nat.cast_le.mpr hn_c)
      linarith
    have h2 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ max k 1 := by
      simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (le_max_right k 1)
    rw [div_le_iff₀ (by positivity)]
    have h3 : (1 : ℝ) ≤ c₀ * ((n : ℝ) + 1) := by
      rwa [div_le_iff₀ hc₀, mul_comm] at h1
    nlinarith

/-! ### 2. All Affine Lines of `𝔽_2^d` (`Proposition 3.10`, `prop:lines`) -/

/-- Exact count of `2`-element subsets of `Fin d → ZMod 2` meeting `T` in a singleton:
`#{K ∈ powersetCard 2 univ | (T ∩ K).card = 1} = T.card * (2 ^ d - T.card)`. -/
theorem card_lines_inter_eq_one (d : ℕ) (T : Finset (Fin d → ZMod 2)) :
    (((BinaryAffine.affineFlatsOfDim d 1).filter fun K => (T ∩ K).card = 1).card) =
      T.card * (2 ^ d - T.card) := by
  classical
  rw [BinaryAffine.affineFlatsOfDim_one_eq_powersetCard_two]
  have hcomp_card : ((Finset.univ : Finset (Fin d → ZMod 2)) \ T).card = 2 ^ d - T.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fun,
      ZMod.card 2, Fintype.card_fin]
  rw [← hcomp_card, ← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin d → ZMod 2))) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    obtain ⟨haT, hb_sdiff⟩ := Finset.mem_product.mp hp
    have hb_not : b ∉ T := (Finset.mem_sdiff.mp hb_sdiff).2
    have hab : a ≠ b := fun h => hb_not (h ▸ haT)
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, Finset.card_pair hab⟩, ?_⟩
    have hinter : T ∩ {a, b} = {a} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxT, rfl | rfl⟩
        · rfl
        · exact absurd hxT hb_not
      · rintro rfl
        exact ⟨haT, .inl rfl⟩
    rw [hinter, Finset.card_singleton]
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
    dsimp only at heq
    have ha₁ : a₁ ∈ T := (Finset.mem_product.mp hp₁).1
    have hb₁ : b₁ ∉ T := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp₁).2).2
    have ha₂ : a₂ ∈ T := (Finset.mem_product.mp hp₂).1
    have hb₂ : b₂ ∉ T := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp₂).2).2
    have ha_mem : a₁ ∈ ({a₂, b₂} : Finset _) := heq ▸ Finset.mem_insert_self a₁ {b₁}
    have hb_mem : b₁ ∈ ({a₂, b₂} : Finset _) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
    have ha_eq : a₁ = a₂ := by
      rcases Finset.mem_insert.mp ha_mem with rfl | hb_eq
      · rfl
      · exact absurd ha₁ (Finset.mem_singleton.mp hb_eq ▸ hb₂)
    have hb_eq : b₁ = b₂ := by
      rcases Finset.mem_insert.mp hb_mem with ha_eq' | hb_eq'
      · exact absurd (ha_eq' ▸ ha₂) hb₁
      · exact Finset.mem_singleton.mp hb_eq'
    exact Prod.ext ha_eq hb_eq
  · intro K hK
    obtain ⟨hK_pow, hK_one⟩ := Finset.mem_filter.mp hK
    have hK_card : K.card = 2 := (Finset.mem_powersetCard.mp hK_pow).2
    obtain ⟨a, ha_inter⟩ := Finset.card_eq_one.mp hK_one
    have ha_mem : a ∈ T ∩ K := ha_inter ▸ Finset.mem_singleton_self a
    obtain ⟨haT, haK⟩ := Finset.mem_inter.mp ha_mem
    have herase_card : (K.erase a).card = 1 := by rw [Finset.card_erase_of_mem haK, hK_card]
    obtain ⟨b, hb_erase⟩ := Finset.card_eq_one.mp herase_card
    have hb_mem : b ∈ K.erase a := hb_erase ▸ Finset.mem_singleton_self b
    obtain ⟨hba, hbK⟩ := Finset.mem_erase.mp hb_mem
    have hK_eq : {a, b} = K := by
      rw [← hb_erase, Finset.insert_erase haK]
    have hb_not : b ∉ T := by
      intro hbT
      have hb_in : b ∈ T ∩ K := Finset.mem_inter.mpr ⟨hbT, hbK⟩
      rw [ha_inter, Finset.mem_singleton] at hb_in
      exact hba hb_in
    exact ⟨(a, b), Finset.mem_product.mpr ⟨haT, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb_not⟩⟩,
      hK_eq⟩

/-- **Proposition 3.10 family (`allLinesFamily`)**: Region family containing each affine line of
`𝔽_2^d` (`d ≥ 2`) once. -/
@[expose]
noncomputable def allLinesFamily (d : ℕ) (hd : 2 ≤ d) : RegionFamily :=
  have hcard : (BinaryAffine.affineFlatsOfDim d 1).card = Nat.choose (2 ^ d) 2 := by
    rw [BinaryAffine.affineFlatsOfDim_one_eq_powersetCard_two, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
  have hm1 : 1 ≤ (BinaryAffine.affineFlatsOfDim d 1).toList.length := by
    rw [Finset.length_toList, hcard]
    have h4 : 4 ≤ 2 ^ d := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hd)
    have h6 : 6 ≤ Nat.choose (2 ^ d) 2 :=
      le_trans (by decide : 6 ≤ Nat.choose 4 2) (Nat.choose_le_choose 2 h4)
    omega
  RegionFamily.ofFlatList (by omega) (BinaryAffine.affineFlatsOfDim d 1).toList hm1 fun K hK =>
    ⟨1, BinaryAffine.mem_affineFlatsOfDim.mp (Finset.mem_toList.mp hK)⟩

/-- Every region of `allLinesFamily d hd` has dimension `1` (hence `2` points). -/
theorem dim_allLinesFamily {d : ℕ} (hd : 2 ≤ d) (i : Fin (allLinesFamily d hd).m) :
    (allLinesFamily d hd).dim i = 1 := by
  dsimp only [allLinesFamily]
  refine RegionFamily.dim_ofFlatList _ _ _ _ ?_
  exact BinaryAffine.mem_affineFlatsOfDim.mp (Finset.mem_toList.mp (List.getElem_mem _))

/-- **Proposition 3.10 (`prop:lines`, exact regional parameters)**: For `d ≥ 2`, `N = 2 ^ d`, and
`F = allLinesFamily d hd`, `f_ℱ(T) = |T|(N - |T|) / (N(N - 1)/2)`, `g = 2 / N`,
`c' = N / (2(N - 1))`, and `ρ_N = N² / (3 N² - 6 N + 4) ≤ 1 / 3 + 4 / (3 N)`. -/
theorem prop_lines_params {d : ℕ} (hd : 2 ≤ d) :
    let F := allLinesFamily d hd
    let N : ℝ := (2 : ℝ) ^ d
    (∀ T : Finset (Fin d → ZMod 2),
      F.singletonFreq T = ((T.card : ℝ) * (N - (T.card : ℝ))) / (N * (N - 1) / 2)) ∧
    F.g = 2 / N ∧
    F.c' = N / (2 * (N - 1)) ∧
    F.symmetricThreshold = N ^ 2 / (3 * N ^ 2 - 6 * N + 4) ∧
    F.symmetricThreshold ≤ 1 / 3 + 4 / (3 * N) := by
  classical
  intro F N
  have hN4 : (4 : ℝ) ≤ N := by
    dsimp only [N]
    have h4 : (2 : ℕ) ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    exact_mod_cast h4
  have hcard_lines : (BinaryAffine.affineFlatsOfDim d 1).card = Nat.choose (2 ^ d) 2 := by
    rw [BinaryAffine.affineFlatsOfDim_one_eq_powersetCard_two, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
  have hchoose_real : ((Nat.choose (2 ^ d) 2 : ℕ) : ℝ) = N * (N - 1) / 2 := by
    have hnat : 2 * Nat.choose (2 ^ d) 2 = 2 ^ d * (2 ^ d - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (2 ^ d)).two_dvd]
    have hle1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    have hcast : 2 * ((Nat.choose (2 ^ d) 2 : ℕ) : ℝ) = N * (N - 1) := by
      have hr : ((2 * Nat.choose (2 ^ d) 2 : ℕ) : ℝ) = ((2 ^ d * (2 ^ d - 1) : ℕ) : ℝ) :=
        congrArg Nat.cast hnat
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hle1, Nat.cast_pow,
        Nat.cast_ofNat, Nat.cast_one] at hr
      exact hr
    linarith
  have hf_eq : ∀ T : Finset (Fin d → ZMod 2),
      F.singletonFreq T = ((T.card : ℝ) * (N - (T.card : ℝ))) / (N * (N - 1) / 2) := by
    intro T
    dsimp only [F, allLinesFamily]
    rw [RegionFamily.singletonFreq_ofFlatList, Finset.length_toList, hcard_lines, hchoose_real]
    congr 1
    have hcnt : ((BinaryAffine.affineFlatsOfDim d 1).toList.countP
        fun K => decide ((T ∩ K).card = 1)) =
        ((BinaryAffine.affineFlatsOfDim d 1).filter fun K => (T ∩ K).card = 1).card := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
        ((Finset.nodup_toList _).filter _)]
      congr 1
      ext K
      simp
    rw [hcnt, card_lines_inter_eq_one]
    have hT_le : T.card ≤ 2 ^ d :=
      (Finset.card_le_card (Finset.subset_univ T)).trans_eq (by
        simp [ZMod.card 2])
    rw [Nat.cast_mul, Nat.cast_sub hT_le, Nat.cast_pow, Nat.cast_ofNat]
  have hf_eq' : ∀ T : Finset (Fin F.d → ZMod 2),
      F.singletonFreq T = ((T.card : ℝ) * (N - (T.card : ℝ))) / (N * (N - 1) / 2) := hf_eq
  have hg_eq : F.g = 2 / N := by
    have hsingle : ∀ t : Fin F.d → ZMod 2, F.singletonFreq {t} = 2 / N := by
      intro t
      rw [hf_eq' {t}, Finset.card_singleton, Nat.cast_one]
      have hN_ne : N ≠ 0 := by linarith
      have hN1_ne : N - 1 ≠ 0 := by linarith
      field_simp
    apply le_antisymm
    · exact F.g_le_iff.mpr fun t => (hsingle t).le
    · exact (hsingle 0).symm.trans_le (F.singletonFreq_singleton_le_g 0)
  have hc'_eq : F.c' = N / (2 * (N - 1)) := by
    apply le_antisymm
    · refine F.c'_le_iff.mpr fun T _ => ?_
      rw [hf_eq' T]
      have hden_pos : 0 < N * (N - 1) / 2 := by nlinarith
      rw [div_le_iff₀ hden_pos]
      have hsq : 0 ≤ (N / 2 - (T.card : ℝ)) ^ 2 := sq_nonneg _
      have hrhs : N / (2 * (N - 1)) * (N * (N - 1) / 2) = N ^ 2 / 4 := by
        have : N - 1 ≠ 0 := by linarith
        field_simp
        ring
      rw [hrhs]
      have hexp : (N / 2 - (T.card : ℝ)) ^ 2 =
          N ^ 2 / 4 - (T.card : ℝ) * (N - (T.card : ℝ)) := by ring
      linarith [hsq, hexp]
    · let i0 : Fin d := ⟨0, by omega⟩
      let T₀ : Finset (Fin d → ZMod 2) := Finset.univ.filter fun x => x i0 = 0
      let T₁ : Finset (Fin d → ZMod 2) := Finset.univ.filter fun x => ¬ x i0 = 0
      have hbij01 : T₀.card = T₁.card := by
        refine Finset.card_bij (fun x _ => x + Pi.single i0 1) ?_ ?_ ?_
        · intro x hx
          have hx0 : x i0 = 0 := (Finset.mem_filter.mp hx).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simp [hx0]
        · intro x₁ _ x₂ _ h
          exact add_right_cancel h
        · intro y hy
          have hy_ne : y i0 ≠ 0 := (Finset.mem_filter.mp hy).2
          have hy1 : y i0 = 1 := by
            generalize y i0 = z at hy_ne ⊢
            fin_cases z
            · exact absurd rfl hy_ne
            · rfl
          refine ⟨y + Pi.single i0 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simp [hy1, show (1 + 1 : ZMod 2) = 0 by decide]
          · ext j
            by_cases hj : j = i0
            · subst hj
              rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_same, hy1]
              decide
            · simp [Pi.single_eq_of_ne hj]
      have hsum01 : T₀.card + T₁.card = 2 ^ d := by
        have h := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin d → ZMod 2))) (fun x => x i0 = 0)
        simpa [T₀, T₁, ZMod.card 2] using h
      have hT₀_mul : 2 * T₀.card = 2 ^ d := by omega
      have h4_nat : 4 ≤ 2 ^ d :=
        le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hd)
      have hT₀_ne1 : T₀.card ≠ 1 := by omega
      have hT₀_real : (T₀.card : ℝ) = N / 2 := by
        have hr : (2 : ℝ) * (T₀.card : ℝ) = N := by dsimp only [N]; exact_mod_cast hT₀_mul
        linarith
      have hle := F.singletonFreq_le_c'_of_card_ne_one (T := T₀) hT₀_ne1
      refine le_trans ?_ hle
      rw [hf_eq T₀, hT₀_real]
      have hN_ne : N ≠ 0 := by linarith
      have hN1_ne : N - 1 ≠ 0 := by linarith
      field_simp
      exact le_of_eq (by ring)
  have hrho_eq : F.symmetricThreshold = N ^ 2 / (3 * N ^ 2 - 6 * N + 4) := by
    rw [F.symmetricThreshold_eq_max, hg_eq, hc'_eq]
    have hden3 : 0 < 3 * N ^ 2 - 6 * N + 4 := by nlinarith
    have hN_ne : N ≠ 0 := by linarith
    have hN1_ne : N - 1 ≠ 0 := by linarith
    have hratio : (N / (2 * (N - 1))) / (1 + N / (2 * (N - 1)) - 2 / N) =
        N ^ 2 / (3 * N ^ 2 - 6 * N + 4) := by
      have h1d : 1 + N / (2 * (N - 1)) - 2 / N =
          (3 * N ^ 2 - 6 * N + 4) / (2 * N * (N - 1)) := by
        field_simp
        ring
      rw [h1d]
      field_simp [ne_of_gt hden3]
    rw [hratio, max_eq_right]
    rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < N) hden3]
    have hcube : 0 ≤ (N - 2) ^ 3 := pow_nonneg (by linarith) 3
    nlinarith
  have hrho_le : F.symmetricThreshold ≤ 1 / 3 + 4 / (3 * N) := by
    rw [hrho_eq]
    have hden3 : 0 < 3 * N ^ 2 - 6 * N + 4 := by nlinarith
    have h3N : 0 < 3 * N := by linarith
    have hrhs : 1 / 3 + 4 / (3 * N) = (N + 4) / (3 * N) := by
      field_simp
    rw [hrhs, div_le_div_iff₀ hden3 h3N]
    have hpos : 0 ≤ 2 * (N - 2) * (3 * N - 4) := by nlinarith
    nlinarith
  exact ⟨hf_eq, hg_eq, hc'_eq, hrho_eq, hrho_le⟩

/-- **Proposition 3.10 (`prop:lines`, asymmetric collapse)**: For `d ≥ 2` (`N = 2 ^ d`), if `I` has
eventual isolation bounds `p₂(L) ∈ [0, 1]` on `2`-witness affine inputs and `pN(L) ∈ [0, 1]` on
`N`-witness affine inputs satisfying
`p₂(L) + ((N - 2)² / (2 N (N - 1))) * pN(L) ≥ N / (2(N - 1)) + η(L)` for an inverse-polynomially
bounded-below `η`, then `NP encBits ⊆ PPolyOn encBits`. -/
theorem prop_lines_asymmetric {d : ℕ} (hd : 2 ≤ d)
    (I : PruningTransformation) (p₂ pN η : ℕ → ℝ)
    (hη : IsEventuallyInvPolyBoundedBelow η)
    (heventual : ∃ L₀ : ℕ, ∀ L ≥ L₀,
      0 ≤ p₂ L ∧ p₂ L ≤ 1 ∧ 0 ≤ pN L ∧ pN L ≤ 1 ∧
      (∀ H : CircuitDesc, H.descLength = L → IsAffineCircuit H →
        (H.solSet.card = 2 → p₂ L ≤ I.isolationProb H) ∧
        (H.solSet.card = 2 ^ d → pN L ≤ I.isolationProb H)) ∧
      let N : ℝ := (2 : ℝ) ^ d
      N / (2 * (N - 1)) + η L ≤ p₂ L + ((N - 2) ^ 2 / (2 * N * (N - 1))) * pN L) :
    Complexity.NP encBits ⊆ Boolean.PPolyOn encBits := by
  set F := allLinesFamily d hd
  set N : ℝ := (2 : ℝ) ^ d
  obtain ⟨_, hg_eq, hc'_eq, -, -⟩ := prop_lines_params hd
  obtain ⟨ℓ_pad, hpad⟩ := eventually_descLength_taggedGadget_le_sq F
  obtain ⟨L₀, hev⟩ := heventual
  refine thm_regional (fun _ => F) (.const F.d) (.const F.m) (.const (2 ^ F.sMax))
    (fun ℓ => ℓ ^ 2) (by fun_prop) I (fun ℓ => p₂ (ℓ ^ 2)) (fun ℓ => pN (ℓ ^ 2))
    (fun ℓ => η (ℓ ^ 2)) hη.comp_sq ⟨max ℓ_pad (max L₀ 1), fun ℓ hℓ => ?_⟩
  have hℓ_p : ℓ_pad ≤ ℓ := (le_max_left _ _).trans hℓ
  have hL_ge : L₀ ≤ ℓ ^ 2 := by
    have h1 : L₀ ≤ ℓ := (le_max_left _ _).trans ((le_max_right _ _).trans hℓ)
    have h2 : 1 ≤ ℓ := (le_max_right _ _).trans ((le_max_right _ _).trans hℓ)
    nlinarith
  obtain ⟨hp₂0, hp₂1, hpN0, hpN1, hH_prob, hineq⟩ := hev (ℓ ^ 2) hL_ge
  obtain ⟨hℓ_sq, hpad_Q⟩ := hpad ℓ hℓ_p
  refine ⟨hℓ_sq, hpad_Q, hp₂0, hp₂1, hpN0, hpN1, ?_, ?_, ?_⟩
  · intro Q hQ hone
    obtain ⟨_, hlen_pad, j, hdim_j⟩ :=
      hone.exists_region_isAffineCircuitOfDim_padTo hQ (hpad_Q Q hQ)
    have hdim_pad : IsAffineCircuitOfDim ((taggedGadget F ℓ Q hQ).padTo (ℓ ^ 2)) 1 := by
      rwa [dim_allLinesFamily hd j] at hdim_j
    exact (hH_prob _ hlen_pad hdim_pad.isAffineCircuit).1
      (by simpa using hdim_pad.solSet_card_eq)
  · intro Q hQ hQy
    set H_pad := (taggedGadget F ℓ Q hQ).padTo (ℓ ^ 2)
    have hsub_ℓ : Q ⊆ circuitDescsOfLength ℓ := fun z hz =>
      mem_circuitDescsOfLength.mpr (mem_YesAt.mp (hQy hz)).1
    have hlen_pad : H_pad.descLength = ℓ ^ 2 :=
      CircuitDesc.descLength_padTo (hpad_Q Q hQ hsub_ℓ)
    have hdim_d : IsAffineCircuitOfDim H_pad d := by
      rw [isAffineCircuitOfDim_padTo]
      exact (lem_tagsets_all_yes F Q hQ hQy).2.1
    exact (hH_prob H_pad hlen_pad hdim_d.isAffineCircuit).2 hdim_d.solSet_card_eq
  · rw [hg_eq, hc'_eq]
    have hN4 : (4 : ℝ) ≤ N := by
      dsimp only [N]
      have h4 : (2 : ℕ) ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hd
      exact_mod_cast h4
    have hN_pos : 0 < N := by linarith
    have hN1_pos : 0 < N - 1 := by linarith
    have hN_ne : N ≠ 0 := ne_of_gt hN_pos
    have hN1_ne : N - 1 ≠ 0 := ne_of_gt hN1_pos
    have hdiff : N / (2 * (N - 1)) - 2 / N = (N - 2) ^ 2 / (2 * N * (N - 1)) := by
      field_simp
      ring
    have hdiff_nonneg : 0 ≤ N / (2 * (N - 1)) - 2 / N := by
      rw [hdiff]
      positivity
    have hmax : max (2 / N) (pN (ℓ ^ 2) * (2 / N) + (1 - pN (ℓ ^ 2)) * (N / (2 * (N - 1)))) =
        N / (2 * (N - 1)) - ((N - 2) ^ 2 / (2 * N * (N - 1))) * pN (ℓ ^ 2) := by
      have hge : 2 / N ≤ pN (ℓ ^ 2) * (2 / N) + (1 - pN (ℓ ^ 2)) * (N / (2 * (N - 1))) := by
        have : 0 ≤ (1 - pN (ℓ ^ 2)) * (N / (2 * (N - 1)) - 2 / N) :=
          mul_nonneg (by linarith) hdiff_nonneg
        linarith
      rw [max_eq_right hge]
      calc pN (ℓ ^ 2) * (2 / N) + (1 - pN (ℓ ^ 2)) * (N / (2 * (N - 1)))
          = N / (2 * (N - 1)) - (N / (2 * (N - 1)) - 2 / N) * pN (ℓ ^ 2) := by ring
        _ = N / (2 * (N - 1)) - ((N - 2) ^ 2 / (2 * N * (N - 1))) * pN (ℓ ^ 2) := by rw [hdiff]
    rw [hmax]
    linarith [hineq]

/-- **Proposition 3.10 (`prop:lines`, symmetric collapse)**: For `d ≥ 2` (`N = 2 ^ d`), success
`ρ_N + η(L)` on all affine inputs with `2` or `N` witnesses (for inverse-polynomially bounded-below
`η`) implies `NP encBits ⊆ PPolyOn encBits`. -/
theorem prop_lines {d : ℕ} (hd : 2 ≤ d)
    (I : PruningTransformation) (η : ℕ → ℝ)
    (hη : IsEventuallyInvPolyBoundedBelow η)
    (hguar : HasWitnessSetAffineIsolationGuarantee I {2, 2 ^ d}
      (fun L =>
        let N : ℝ := (2 : ℝ) ^ d
        N ^ 2 / (3 * N ^ 2 - 6 * N + 4) + η L)) :
    Complexity.NP encBits ⊆ Boolean.PPolyOn encBits := by
  set N : ℝ := (2 : ℝ) ^ d
  set ρN : ℝ := N ^ 2 / (3 * N ^ 2 - 6 * N + 4)
  have hN4 : (4 : ℝ) ≤ N := by
    dsimp only [N]
    have h4 : (2 : ℕ) ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hd
    exact_mod_cast h4
  have hρ_bounds : 0 < ρN ∧ ρN < 1 := by
    dsimp only [ρN]
    have hden : 0 < 3 * N ^ 2 - 6 * N + 4 := by nlinarith
    refine ⟨by positivity, (div_lt_one hden).mpr ?_⟩
    have : 0 < 2 * (N - 1) * (N - 2) := by nlinarith
    nlinarith
  set η' : ℕ → ℝ := fun L => min (η L) ((1 - ρN) / 2)
  have hη' : IsEventuallyInvPolyBoundedBelow η' := hη.min_const (by linarith)
  obtain ⟨k', L₁, hη'_pos⟩ := id hη'
  obtain ⟨L₀, hG⟩ := hguar
  refine prop_lines_asymmetric hd I (fun L => ρN + η' L) (fun L => ρN + η' L) η' hη'
    ⟨max L₀ L₁, fun L hL => ?_⟩
  have hL₀ : L₀ ≤ L := (le_max_left _ _).trans hL
  have hL₁ : L₁ ≤ L := (le_max_right _ _).trans hL
  have hη'0 : 0 ≤ η' L := le_trans (by positivity) (hη'_pos L hL₁)
  have hη'1 : η' L ≤ (1 - ρN) / 2 := min_le_right _ _
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · intro H hHL hAff
    constructor <;> intro hcard
    · refine le_trans ?_ (hG H (hHL ▸ hL₀) hAff (.inl hcard))
      rw [hHL]
      linarith [min_le_left (η L) ((1 - ρN) / 2)]
    · refine le_trans ?_ (hG H (hHL ▸ hL₀) hAff (.inr hcard))
      rw [hHL]
      linarith [min_le_left (η L) ((1 - ρN) / 2)]
  · dsimp only
    change N / (2 * (N - 1)) + η' L ≤
      (ρN + η' L) + ((N - 2) ^ 2 / (2 * N * (N - 1))) * (ρN + η' L)
    have hN_pos : 0 < N := by linarith
    have hN1_pos : 0 < N - 1 := by linarith
    have hden3_pos : 0 < 3 * N ^ 2 - 6 * N + 4 := by nlinarith
    have hid : ρN * (1 + (N - 2) ^ 2 / (2 * N * (N - 1))) = N / (2 * (N - 1)) := by
      dsimp only [ρN]
      rw [one_add_div (by positivity), div_mul_div_comm,
        div_eq_div_iff (by positivity) (by positivity)]
      ring
    have hcoeff_nonneg : 0 ≤ ((N - 2) ^ 2 / (2 * N * (N - 1))) * η' L := by positivity
    nlinarith

/-! ### 3. Points and Lines of `𝔽_2^2` (`Proposition 3.11`) & DKMW (`Proposition 2.2`) -/

/-- **Proposition 3.11 family (`pointsAndLinesF2Sq`)**: Region family containing the `4` points and
`6` lines of `𝔽_2^2` once each (`m = 10`). -/
@[expose]
noncomputable def pointsAndLinesF2Sq : RegionFamily :=
  let L := (BinaryAffine.affineFlatsOfDim 2 0).toList ++ (BinaryAffine.affineFlatsOfDim 2 1).toList
  have hcard0 : (BinaryAffine.affineFlatsOfDim 2 0).card = 4 := by
    rw [BinaryAffine.affineFlatsOfDim_zero_eq_powersetCard_one, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
    decide
  have hm1 : 1 ≤ L.length := by
    simp only [L, List.length_append, Finset.length_toList, hcard0]
    omega
  RegionFamily.ofFlatList (by decide : 1 ≤ 2) L hm1 fun K hK => by
    rcases List.mem_append.mp hK with h0 | h1
    · exact ⟨0, BinaryAffine.mem_affineFlatsOfDim.mp (Finset.mem_toList.mp h0)⟩
    · exact ⟨1, BinaryAffine.mem_affineFlatsOfDim.mp (Finset.mem_toList.mp h1)⟩

/-- **Proposition 3.11 (`prop:pointsandlines`, exact parameters)**: For `F = pointsAndLinesF2Sq`,
`F.m = 10`, `f_ℱ(T) = |T|(5 - |T|) / 10`, `g = 2 / 5`, `c = c' = 3 / 5`, and `ρ = 1 / 2`. -/
theorem prop_pointsandlines_params :
    let F := pointsAndLinesF2Sq
    F.m = 10 ∧
    (∀ i : Fin F.m, F.dim i = 0 ∨ F.dim i = 1) ∧
    (∀ T : Finset (Fin 2 → ZMod 2),
      F.singletonFreq T = ((T.card : ℝ) * (5 - (T.card : ℝ))) / 10) ∧
    F.g = 2 / 5 ∧
    F.c' = 3 / 5 ∧
    F.c = 3 / 5 ∧
    F.symmetricThreshold = 1 / 2 := by
  classical
  intro F
  have hcard0 : (BinaryAffine.affineFlatsOfDim 2 0).card = 4 := by
    rw [BinaryAffine.affineFlatsOfDim_zero_eq_powersetCard_one, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
    decide
  have hcard1 : (BinaryAffine.affineFlatsOfDim 2 1).card = 6 := by
    rw [BinaryAffine.affineFlatsOfDim_one_eq_powersetCard_two, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
    decide
  have hm10 : F.m = 10 := by
    change ((BinaryAffine.affineFlatsOfDim 2 0).toList ++
      (BinaryAffine.affineFlatsOfDim 2 1).toList).length = 10
    simp [hcard0, hcard1]
  have hdims : ∀ i : Fin F.m, F.dim i = 0 ∨ F.dim i = 1 := by
    intro i
    dsimp only [F, pointsAndLinesF2Sq]
    set L := (BinaryAffine.affineFlatsOfDim 2 0).toList ++
      (BinaryAffine.affineFlatsOfDim 2 1).toList
    have hmem : L[i.val]'(i.isLt) ∈ L := List.getElem_mem _
    rcases List.mem_append.mp hmem with h0 | h1
    · left
      exact RegionFamily.dim_ofFlatList _ L _ _
        (BinaryAffine.mem_affineFlatsOfDim.mp (Finset.mem_toList.mp h0))
    · right
      exact RegionFamily.dim_ofFlatList _ L _ _
        (BinaryAffine.mem_affineFlatsOfDim.mp (Finset.mem_toList.mp h1))
  have hf_eq : ∀ T : Finset (Fin 2 → ZMod 2),
      F.singletonFreq T = ((T.card : ℝ) * (5 - (T.card : ℝ))) / 10 := by
    intro T
    dsimp only [F, pointsAndLinesF2Sq]
    rw [RegionFamily.singletonFreq_ofFlatList, List.countP_append, List.length_append,
      Finset.length_toList, Finset.length_toList, hcard0, hcard1]
    have hcnt0 : ((BinaryAffine.affineFlatsOfDim 2 0).toList.countP
        fun K => decide ((T ∩ K).card = 1)) = T.card := by
      rw [List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((Finset.nodup_toList _).filter _)]
      have heq_set : ((BinaryAffine.affineFlatsOfDim 2 0).toList.filter
          fun K => decide ((T ∩ K).card = 1)).toFinset =
          T.image fun x => ({x} : Finset (Fin 2 → ZMod 2)) := by
        ext K
        simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList,
          BinaryAffine.mem_affineFlatsOfDim, BinaryAffine.isAffineFlatOfDim_zero_iff,
          decide_eq_true_eq, Finset.mem_image]
        constructor
        · rintro ⟨h1, hinter⟩
          obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
          have hxT : x ∈ T := by
            by_contra hnot
            simp [hnot] at hinter
          exact ⟨x, hxT, rfl⟩
        · rintro ⟨x, hxT, rfl⟩
          exact ⟨Finset.card_singleton x, by simp [hxT]⟩
      rw [heq_set, Finset.card_image_of_injective _ Finset.singleton_injective]
    have hcnt1 : ((BinaryAffine.affineFlatsOfDim 2 1).toList.countP
        fun K => decide ((T ∩ K).card = 1)) = T.card * (4 - T.card) := by
      rw [List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((Finset.nodup_toList _).filter _)]
      have heq_set : ((BinaryAffine.affineFlatsOfDim 2 1).toList.filter
          fun K => decide ((T ∩ K).card = 1)).toFinset =
          (BinaryAffine.affineFlatsOfDim 2 1).filter fun K => (T ∩ K).card = 1 := by
        ext K
        simp
      rw [heq_set, card_lines_inter_eq_one]
      rfl
    rw [hcnt0, hcnt1]
    have hT_le : T.card ≤ 4 :=
      (Finset.card_le_card (Finset.subset_univ T)).trans_eq (by
        simp [ZMod.card 2])
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hT_le]
    norm_num
    ring
  have hf_eq' : ∀ T : Finset (Fin F.d → ZMod 2),
      F.singletonFreq T = ((T.card : ℝ) * (5 - (T.card : ℝ))) / 10 := hf_eq
  have hg_eq : F.g = 2 / 5 := by
    apply le_antisymm
    · refine F.g_le_iff.mpr fun t => ?_
      rw [hf_eq' {t}, Finset.card_singleton]
      norm_num
    · have := F.singletonFreq_singleton_le_g 0
      rw [hf_eq' {0}, Finset.card_singleton] at this
      linarith
  have hc'_eq : F.c' = 3 / 5 := by
    apply le_antisymm
    · refine F.c'_le_iff.mpr fun T hne1 => ?_
      have hFd : F.d = 2 := rfl
      have hle4 : T.card ≤ 4 :=
        (Finset.card_le_card (Finset.subset_univ T)).trans_eq (by
          simp [hFd, ZMod.card 2])
      rw [hf_eq' T]
      have hcases : T.card = 0 ∨ T.card = 2 ∨ T.card = 3 ∨ T.card = 4 := by omega
      rcases hcases with hc | hc | hc | hc <;> rw [hc] <;> norm_num
    · let T₂ : Finset (Fin F.d → ZMod 2) := {0, fun _ => 1}
      have hne01 : (0 : Fin F.d → ZMod 2) ≠ (fun _ => 1) := by
        intro h
        have := congrFun h ⟨0, F.one_le_d⟩
        exact absurd this (by decide)
      have hT₂_card : T₂.card = 2 := Finset.card_pair hne01
      have hle := F.singletonFreq_le_c'_of_card_ne_one (T := T₂) (by rw [hT₂_card]; decide)
      rw [hf_eq' T₂, hT₂_card] at hle
      linarith
  have hc_eq : F.c = 3 / 5 := by
    rw [F.c_eq_max, hg_eq, hc'_eq]
    norm_num
  have hrho_eq : F.symmetricThreshold = 1 / 2 := by
    rw [F.symmetricThreshold_eq_max, hg_eq, hc'_eq]
    norm_num
  exact ⟨hm10, hdims, hf_eq, hg_eq, hc'_eq, hc_eq, hrho_eq⟩

/-- **Proposition 3.11 (`prop:pointsandlines`, one-NO collapse)**: Success `3 / 5 + η(L)` on all
affine inputs with `1` or `2` witnesses (for inverse-polynomially bounded-below `η`) implies
`NP encBits ⊆ PPolyOn encBits`. -/
theorem prop_pointsandlines_one_no
    (I : PruningTransformation) (η : ℕ → ℝ)
    (hη : IsEventuallyInvPolyBoundedBelow η)
    (hguar : HasWitnessSetAffineIsolationGuarantee I {1, 2} (fun L => 3 / 5 + η L)) :
    Complexity.NP encBits ⊆ Boolean.PPolyOn encBits := by
  set F := pointsAndLinesF2Sq
  obtain ⟨_, hdims, _, _, _, hc_eq, -⟩ := prop_pointsandlines_params
  obtain ⟨ℓ_pad, hpad⟩ := eventually_descLength_taggedGadget_le_sq F
  set η' : ℕ → ℝ := fun L => min (η L) (1 / 5)
  have hη' : IsEventuallyInvPolyBoundedBelow η' := hη.min_const (by norm_num)
  obtain ⟨k', L₁, hη'_pos⟩ := id hη'
  obtain ⟨L₀, hG⟩ := hguar
  refine thm_regional_one_no (fun _ => F) (.const F.d) (.const F.m) (.const (2 ^ F.sMax))
    (fun ℓ => ℓ ^ 2) (by fun_prop) I (fun ℓ => 3 / 5 + η' (ℓ ^ 2)) (fun ℓ => η' (ℓ ^ 2))
    hη'.comp_sq ⟨max ℓ_pad (max L₀ (max L₁ 1)), fun ℓ hℓ => ?_⟩
  have hℓ_p : ℓ_pad ≤ ℓ := (le_max_left _ _).trans hℓ
  have hrest := (le_max_right _ _).trans hℓ
  have hL₀ : L₀ ≤ ℓ ^ 2 := by
    have := (le_max_left _ _).trans hrest
    have := (le_max_right _ _).trans ((le_max_right _ _).trans hrest)
    nlinarith
  have hL₁ : L₁ ≤ ℓ ^ 2 := by
    have := (le_max_left _ _).trans ((le_max_right _ _).trans hrest)
    have := (le_max_right _ _).trans ((le_max_right _ _).trans hrest)
    nlinarith
  have hη'0 : 0 ≤ η' (ℓ ^ 2) := le_trans (by positivity) (hη'_pos (ℓ ^ 2) hL₁)
  have hη'1 : η' (ℓ ^ 2) ≤ 1 / 5 := min_le_right _ _
  obtain ⟨hℓ_sq, hpad_Q⟩ := hpad ℓ hℓ_p
  refine ⟨hℓ_sq, hpad_Q, by linarith, by linarith, ?_, by rw [hc_eq]⟩
  intro Q hQ hone
  set H_pad := (taggedGadget F ℓ Q hQ).padTo (ℓ ^ 2)
  obtain ⟨_, hlen_pad, j, hdim_j⟩ :=
    hone.exists_region_isAffineCircuitOfDim_padTo hQ (hpad_Q Q hQ)
  have hmem_12 : H_pad.solSet.card ∈ ({1, 2} : Set ℕ) := by
    rw [hdim_j.solSet_card_eq]
    rcases hdims j with h0 | h1
    · simp [F, h0]
    · simp [F, h1]
  refine le_trans ?_ (hG H_pad (hlen_pad ▸ hL₀) hdim_j.isAffineCircuit hmem_12)
  rw [hlen_pad]
  linarith [min_le_left (η (ℓ ^ 2)) (1 / 5)]

/-- **Proposition 3.11 (`prop:pointsandlines`, symmetric collapse)**: Success `1 / 2 + η(L)` on all
affine inputs with `1`, `2`, or `4` witnesses (for inverse-polynomially bounded-below `η`) implies
`NP encBits ⊆ PPolyOn encBits`. -/
theorem prop_pointsandlines_symmetric
    (I : PruningTransformation) (η : ℕ → ℝ)
    (hη : IsEventuallyInvPolyBoundedBelow η)
    (hguar : HasWitnessSetAffineIsolationGuarantee I {1, 2, 4} (fun L => 1 / 2 + η L)) :
    Complexity.NP encBits ⊆ Boolean.PPolyOn encBits := by
  set F := pointsAndLinesF2Sq
  obtain ⟨_, hdims, _, hg_eq, hc'_eq, _, -⟩ := prop_pointsandlines_params
  obtain ⟨ℓ_pad, hpad⟩ := eventually_descLength_taggedGadget_le_sq F
  set η' : ℕ → ℝ := fun L => min (η L) (1 / 4)
  have hη' : IsEventuallyInvPolyBoundedBelow η' := hη.min_const (by norm_num)
  obtain ⟨k', L₁, hη'_pos⟩ := id hη'
  obtain ⟨L₀, hG⟩ := hguar
  refine thm_regional (fun _ => F) (.const F.d) (.const F.m) (.const (2 ^ F.sMax))
    (fun ℓ => ℓ ^ 2) (by fun_prop) I (fun ℓ => 1 / 2 + η' (ℓ ^ 2)) (fun ℓ => 1 / 2 + η' (ℓ ^ 2))
    (fun ℓ => η' (ℓ ^ 2)) hη'.comp_sq ⟨max ℓ_pad (max L₀ (max L₁ 1)), fun ℓ hℓ => ?_⟩
  have hℓ_p : ℓ_pad ≤ ℓ := (le_max_left _ _).trans hℓ
  have hrest := (le_max_right _ _).trans hℓ
  have hL₀ : L₀ ≤ ℓ ^ 2 := by
    have := (le_max_left _ _).trans hrest
    have := (le_max_right _ _).trans ((le_max_right _ _).trans hrest)
    nlinarith
  have hL₁ : L₁ ≤ ℓ ^ 2 := by
    have := (le_max_left _ _).trans ((le_max_right _ _).trans hrest)
    have := (le_max_right _ _).trans ((le_max_right _ _).trans hrest)
    nlinarith
  have hη'0 : 0 ≤ η' (ℓ ^ 2) := le_trans (by positivity) (hη'_pos (ℓ ^ 2) hL₁)
  have hη'1 : η' (ℓ ^ 2) ≤ 1 / 4 := min_le_right _ _
  obtain ⟨hℓ_sq, hpad_Q⟩ := hpad ℓ hℓ_p
  refine ⟨hℓ_sq, hpad_Q, by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · intro Q hQ hone
    set H_pad := (taggedGadget F ℓ Q hQ).padTo (ℓ ^ 2)
    obtain ⟨_, hlen_pad, j, hdim_j⟩ :=
      hone.exists_region_isAffineCircuitOfDim_padTo hQ (hpad_Q Q hQ)
    have hmem_124 : H_pad.solSet.card ∈ ({1, 2, 4} : Set ℕ) := by
      rw [hdim_j.solSet_card_eq]
      rcases hdims j with h0 | h1
      · simp [F, h0]
      · simp [F, h1]
    refine le_trans ?_ (hG H_pad (hlen_pad ▸ hL₀) hdim_j.isAffineCircuit hmem_124)
    rw [hlen_pad]
    linarith [min_le_left (η (ℓ ^ 2)) (1 / 4)]
  · intro Q hQ hQy
    set H_pad := (taggedGadget F ℓ Q hQ).padTo (ℓ ^ 2)
    have hsub_ℓ : Q ⊆ circuitDescsOfLength ℓ := fun z hz =>
      mem_circuitDescsOfLength.mpr (mem_YesAt.mp (hQy hz)).1
    have hlen_pad : H_pad.descLength = ℓ ^ 2 :=
      CircuitDesc.descLength_padTo (hpad_Q Q hQ hsub_ℓ)
    have hdim_2 : IsAffineCircuitOfDim H_pad 2 := by
      rw [isAffineCircuitOfDim_padTo]
      exact (lem_tagsets_all_yes F Q hQ hQy).2.1
    have hmem_124 : H_pad.solSet.card ∈ ({1, 2, 4} : Set ℕ) := by
      rw [hdim_2.solSet_card_eq]
      simp
    refine le_trans ?_ (hG H_pad (hlen_pad ▸ hL₀) hdim_2.isAffineCircuit hmem_124)
    rw [hlen_pad]
    linarith [min_le_left (η (ℓ ^ 2)) (1 / 4)]
  · rw [hg_eq, hc'_eq]
    have hmax : max (2 / 5 : ℝ) ((1 / 2 + η' (ℓ ^ 2)) * (2 / 5) +
        (1 - (1 / 2 + η' (ℓ ^ 2))) * (3 / 5)) = 1 / 2 - (1 / 5) * η' (ℓ ^ 2) := by
      rw [max_eq_right (by linarith)]
      ring
    rw [hmax]
    linarith

/-- **Proposition 2.2 (`prop:dkmwaffine`, `{1, 2}`-witness form)**: Success `2 / 3 + ε(L)` on all
affine inputs with `1` or `2` satisfying assignments (for inverse-polynomially bounded-below `ε`)
implies `NP encBits ⊆ PPolyOn encBits`. -/
theorem prop_dkmwaffine_one_two
    (I : PruningTransformation) (ε : ℕ → ℝ)
    (hε : IsEventuallyInvPolyBoundedBelow ε)
    (hguar : HasWitnessSetAffineIsolationGuarantee I {1, 2} (fun L => 2 / 3 + ε L)) :
    Complexity.NP encBits ⊆ Boolean.PPolyOn encBits := by
  refine prop_pointsandlines_one_no I ε hε ?_
  obtain ⟨L₀, hG⟩ := hguar
  exact ⟨L₀, fun H hL hAff hS => by linarith [hG H hL hAff hS]⟩

/-- **Proposition 2.2 (`prop:dkmwaffine`, all affine inputs)**: Success `2 / 3 + ε(L)` on all
nonempty affine-subspace inputs (for inverse-polynomially bounded-below `ε`) implies
`NP encBits ⊆ PPolyOn encBits`. -/
theorem prop_dkmwaffine
    (I : PruningTransformation) (ε : ℕ → ℝ)
    (hε : IsEventuallyInvPolyBoundedBelow ε)
    (hguar : HasAffineIsolationGuarantee I (fun L => 2 / 3 + ε L)) :
    Complexity.NP encBits ⊆ Boolean.PPolyOn encBits := by
  obtain ⟨L₀, hG⟩ := hguar
  exact prop_dkmwaffine_one_two I ε hε ⟨L₀, fun H hL hAff _ => hG H hL hAff⟩

end Papers.arxiv_2609_29302
