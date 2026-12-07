module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianhua Zheng, Yang Xu, Yidan Chen, Haibin
   Kan, Guangyue Han, "Generalized Rank Weight and Extended Generalized Poset Weight Defined For
   Codes Over Rings: A Galois Connection Approach", arXiv:2607.02377 (v4),
   https://arxiv.org/abs/2607.02377. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SingletonBound
public import Papers.arxiv_2607_02377.CodingExamples
import Mathlib.Tactic

/-!
# Coding-Theoretic Applications of Integer Galois Connections (`arXiv:2607.02377v4`)

Formalization of Section 3 coding applications (Examples 3.1 and 3.3--3.9) of Jianhua Zheng,
Yang Xu, Yidan Chen, Haibin Kan, and Guangyue Han, *Generalized Rank Weight and Extended
Generalized Poset Weight Defined For Codes Over Rings: A Galois Connection Approach*
(`arXiv:2607.02377v4`), proved under standard Lean axioms on canonical carriers
(`TauCeti.LinearCode`, `Submodule.euclideanDual`, `TauCeti.IsMDS`, `ghwMap`, `dlpMap`, `gpwMap`,
`posetProfileMap`, `gabidulinGRW`, `gabidulinDIP`, `delsarteGMW`, `delsarteDRP`, `delsarteDual`).

## Source correspondence

- Example 3.1: `dlpMap_step_iff_mem_ghwMap`, `gabidulinDIP_step_iff_mem_gabidulinGRW`.
- Example 3.3: Singleton bounds, `IsMDSPosetCode` (`isMDSPosetCode_iff_isMDS_of_isAntichain`),
  `IsMRDGabidulinCode`, `IsMRDDelsarteCode`, and exact weight/profile formulas.
- Example 3.4: `gpwMap_add_one_le`, `ghwMap_add_one_le`, `gabidulinGRW_add_one_le`,
  `delsarteGMW_add_one_le`, and generalized Singleton bounds (`*_le_card_sub_*`).
- Example 3.5: MDS/MRD duality (`isMDSPosetCode_iff_euclideanDual`,
  `isMDS_iff_euclideanDual_of_isAntichain`, `isMRDGabidulinCode_iff_euclideanDual`,
  `isMRDDelsarteCode_iff_delsarteDual`) and weight-sum characterizations.
- Example 3.6: `IsIMDSPosetCode`, `IsIMDSHammingCode`, `IsIMRDGabidulinCode`,
  `IsIMRDDelsarteCode` and their dual characterizations.
- Example 3.7: `posetMDSDiscrepancy`, `hammingMDSDiscrepancy`, `gabidulinMRDDiscrepancy`,
  `delsarteMRDDiscrepancy` and dual invariance theorems.
- Example 3.8: `IsNMDSPosetCode`, `IsNMDSHammingCode`, `IsNMRDGabidulinCode`,
  `IsNMRDDelsarteCode` and `delsarteGMW_one_dual_one_eq_pair`.
- Example 3.9: `IsDuallyQMRDDelsarteCode` characterizations, explicit weight/profile formulas, and
  `isMRDDelsarteCode_or_isDuallyQMRDDelsarteCode_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02377

/-! ### Internal Galois-connection specialization helpers -/

section AbstractCodingHelpers

private lemma step_iff_exists_apply_eq {k m : ℤ} {φ ψ : ℤ → ℤ} (hk : 0 ≤ k) (hm : 0 ≤ m)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) {l : ℤ} (hl : l ∈ Set.Icc 1 m) :
    ψ (l - 1) + 1 ≤ ψ l ↔ ∃ r ∈ Set.Icc 1 k, l = φ r := by
  rw [← mem_image_left_iff h l hl]; have hφ0 := h.apply_zero_left hk hm; have hl1 : 1 ≤ l := hl.1
  refine ⟨fun ⟨r, ⟨hr0, hrk⟩, hφr⟩ ↦ ⟨r, ⟨?_, hrk⟩, hφr.symm⟩,
    fun ⟨r, ⟨hr1, hrk⟩, hφr⟩ ↦ ⟨r, ⟨by omega, hrk⟩, hφr.symm⟩⟩
  by_contra hlt; have hr0' : r = 0 := by omega
  subst hr0'; omega

private lemma right_eq_max_of_singleton_eq {k m w : ℤ} {φ ψ : ℤ → ℤ} (hk1 : 1 ≤ k) (hm : 0 ≤ m)
    (hw : 0 ≤ w) (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w) (hkeq : k = w * (m - φ 1 + 1))
    {l : ℤ} (hl : l ∈ Set.Icc 0 m) : ψ l = max 0 (k - w * (m - l)) := by
  by_cases hle : l ≤ φ 1 - 1
  · have hmem : l ∈ {b ∈ Set.Icc 0 m | ψ b = 0} :=
      (zero_fiber_right_eq_Icc hk1 h).symm ▸ ⟨hl.1, hle⟩
    have := Int.mul_nonpos_of_nonneg_of_nonpos hw (by omega : l - φ 1 + 1 ≤ 0)
    rw [hmem.2, max_eq_left (by linarith)]
  · have hψl := right_eq_of_singleton_eq hk1 hm h hψ0 hstep hkeq l ⟨by omega, hl.2⟩
    have heq : w * (l - φ 1 + 1) = k - w * (m - l) := by linarith
    rw [hψl, heq, max_eq_right (heq ▸ Int.mul_nonneg hw (by omega))]

private lemma unit_step_singleton_hierarchies {k m : ℤ} {φ ψ : ℤ → ℤ} (hk1 : 1 ≤ k) (hm : 0 ≤ m)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ 1) (hkeq : k = m - φ 1 + 1) :
    (∀ r ∈ Set.Icc 1 k, φ r = m - k + r) ∧ (∀ l ∈ Set.Icc (m - k) m, ψ l = l - (m - k)) ∧
      (∀ l ∈ Set.Icc 0 m, ψ l = max 0 (l - (m - k))) := by
  refine ⟨fun r hr ↦ ?_, fun l hl ↦ ?_, fun l hl ↦ ?_⟩
  · have h1 := left_eq_ceil_of_singleton_eq (w := 1) hk1 hm zero_lt_one h hψ0 hstep (by linarith)
      r hr
    simp only [Int.cast_one, div_one, Int.ceil_intCast] at h1; linarith
  · have := right_eq_of_singleton_eq (w := 1) hk1 hm h hψ0 hstep (by linarith) l
      ⟨by linarith [hl.1], hl.2⟩; linarith
  · have := right_eq_max_of_singleton_eq (w := 1) hk1 hm zero_le_one h hψ0 hstep (by linarith) hl
    rwa [show k - 1 * (m - l) = l - (m - k) by ring] at this

private lemma unit_step_gen_singleton {k m : ℤ} {φ ψ : ℤ → ℤ} (hk : 0 ≤ k) (hm : 0 ≤ m)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ 1) {r : ℤ} (hr : r ∈ Set.Icc 0 k) :
    φ r ≤ m - k + r := by
  have := generalized_singleton_bound (w := 1) hk hm zero_lt_one h hψ0 hstep r hr
  rw [Int.ediv_one] at this; linarith

private lemma unit_step_mds_duality {k_nat k'_nat : ℕ} {m : ℤ} {φ ψ τ : ℤ → ℤ}
    (hk1 : 1 ≤ k_nat) (hm : 0 ≤ m) (hdim : (k_nat : ℤ) + (k'_nat : ℤ) = m)
    (hkm : (k_nat : ℤ) ≤ m - 1)
    (h : IsIntGaloisConnection (Set.Icc 0 (k_nat : ℤ)) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ 1) (hτ : IsIntGaloisConnection
      (Set.Icc 0 (1 * m - (k_nat : ℤ))) (Set.Icc 0 m) τ (dualProfile m 1 (k_nat : ℤ) ψ)) :
    ((1 ≤ k_nat ∧ (k_nat : ℤ) = m - φ 1 + 1) ↔ (1 ≤ k'_nat ∧ (k'_nat : ℤ) = m - τ 1 + 1)) ∧
      ((1 ≤ k_nat ∧ (k_nat : ℤ) = m - φ 1 + 1) ↔ φ 1 + τ 1 = m + 2) := by
  have hk1Z : (1 : ℤ) ≤ (k_nat : ℤ) := by exact_mod_cast hk1
  have hiff := singleton_eq_iff_dual_singleton_eq_and_add_eq hk1Z hm zero_lt_one (by omega) h hψ0
    hstep hτ
  exact ⟨⟨fun ⟨_, h1⟩ ↦ ⟨by omega, by have := hiff.1.mp (by linarith); omega⟩,
      fun ⟨_, h1⟩ ↦ ⟨hk1, by have := hiff.1.mpr (by linarith); omega⟩⟩,
    ⟨fun ⟨_, h1⟩ ↦ hiff.2.mp (hiff.1.mp (by linarith)),
      fun h1 ↦ ⟨hk1, by have := hiff.1.mpr (hiff.2.mpr h1); omega⟩⟩⟩

private lemma isAntichain_orderDual {Ω : Type*} [PartialOrder Ω]
    (hanti : ∀ x y : Ω, x ≤ y → x = y) : ∀ x y : Ωᵒᵈ, x ≤ y → x = y :=
  fun _ _ h ↦ OrderDual.ofDual.injective (hanti _ _ h).symm

private lemma one_le_finrank_iff_ne_bot {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (C : Submodule F V) : 1 ≤ Module.finrank F C ↔ C ≠ ⊥ :=
  ⟨fun h hbot ↦ by subst hbot; simp at h,
    fun h ↦ have : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr h; Module.finrank_pos⟩

private lemma card_matrix_col_pos {F μ ν : Type*} [Field F] [Finite μ] [Fintype ν]
    {C : Submodule F (Matrix μ ν F)} (hk1 : 1 ≤ Module.finrank F C) :
    0 < (Fintype.card ν : ℤ) := by
  let _ := Fintype.ofFinite μ; have hsum := finrank_add_finrank_delsarteDual C
  exact_mod_cast Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hsum; omega

private lemma delsarte_bounds {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    {C : Submodule F (Matrix μ ν F)} (hk1 : 1 ≤ Module.finrank F C)
    (hkm : Module.finrank F C ≤ Fintype.card μ * Fintype.card ν - 1) :
    0 < (Fintype.card ν : ℤ) ∧
      (Module.finrank F C : ℤ) ≤ (Fintype.card ν : ℤ) * (Fintype.card μ : ℤ) - 1 ∧
      1 ≤ Module.finrank F (delsarteDual C) ∧
      Module.finrank F (delsarteDual C) ≤ Fintype.card μ * Fintype.card ν - 1 := by
  have hdim := finrank_add_finrank_delsarteDual C
  have := mul_comm (Fintype.card μ) (Fintype.card ν)
  have hkmZ : (Module.finrank F C : ℤ) + 1 ≤ (Fintype.card ν : ℤ) * (Fintype.card μ : ℤ) := by
    exact_mod_cast (by omega : Module.finrank F C + 1 ≤ Fintype.card ν * Fintype.card μ)
  exact ⟨card_matrix_col_pos hk1, by omega, by omega, by omega⟩

private lemma unit_step_imds_iff {k m : ℤ} {φ ψ τ : ℤ → ℤ} (hk : 0 ≤ k) (hkm : k ≤ m - 1)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ 1)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (1 * m - k)) (Set.Icc 0 m) τ (dualProfile m 1 k ψ))
    {a : ℤ} (ha : a ∈ Set.Icc 0 k) :
    (φ a = m - k + a ↔ k - a + 2 ≤ τ 1) ∧ (τ 1 = k - a + 2 ↔ (a ∈ Set.Icc 0 k ∧ φ a = m - k + a) ∧
        IsLeast {c ∈ Set.Icc 0 k | c ∈ Set.Icc 0 k ∧ φ c = m - k + c} a) := by
  have hm : 0 ≤ m := by omega
  have h1 := left_eq_generalized_singleton_iff_le_dual hk hm zero_lt_one h hψ0 hstep hτ 1
    ⟨le_rfl, le_rfl⟩ (by omega) a ha Int.modEq_one
  have h2 := dual_eq_div_add_two_iff_isLeast hk hm zero_lt_one h hψ0 hstep hτ 1
    ⟨le_rfl, le_rfl⟩ (by omega) a ha Int.modEq_one
  have harg : ⌈((k - 1 + 1 : ℤ) : ℚ) / ((1 : ℤ) : ℚ)⌉ * 1 - k + 1 = 1 := by simp
  rw [harg] at h1 h2
  simp only [Int.ediv_one, show ∀ x : ℤ, m - (k - x) = m - k + x by intro x; ring] at h1 h2
  refine ⟨h1, h2.trans ?_⟩
  have hset : {c ∈ Set.Icc 0 k | c ≡ 1 [ZMOD 1] ∧ φ c = m - k + c} =
      {c ∈ Set.Icc 0 k | c ∈ Set.Icc 0 k ∧ φ c = m - k + c} := by ext c; simp [Int.modEq_one]
  rw [hset]; exact ⟨fun ⟨hφa, hl⟩ ↦ ⟨⟨ha, hφa⟩, hl⟩, fun ⟨⟨_, hφa⟩, hl⟩ ↦ ⟨hφa, hl⟩⟩

private lemma discrepancy_isGreatest {k m w : ℤ} {φ ψ : ℤ → ℤ} (hk : 0 ≤ k) (hm : 0 ≤ m)
    (hw : 0 < w) (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w) :
    IsGreatest {s ∈ Set.Icc 0 k | φ s ≤ m - k / w}
      (sSup {s ∈ Set.Icc 0 k | φ s ≤ m - k / w}) := by
  have hkw : k / w ≤ m := by
    have := le_mul_of_step_bound hk hm h hψ0 hstep; by_contra hgt
    have := Int.mul_le_mul_of_nonneg_left (by omega : m + 1 ≤ k / w) (by omega : 0 ≤ w)
    have := Int.mul_ediv_add_emod k w; have := Int.emod_nonneg k (by omega : w ≠ 0); linarith
  exact ⟨Int.csSup_mem ⟨0, ⟨le_rfl, hk⟩, by rw [h.apply_zero_left hk hm]; omega⟩
    ⟨k, fun _ hs ↦ hs.1.2⟩, fun _ hs ↦ le_csSup ⟨k, fun _ hs ↦ hs.1.2⟩ hs⟩

private lemma discrepancy_eq_dual {k k' m w : ℤ} {φ ψ τ : ℤ → ℤ} (hk1 : 1 ≤ k) (hm : 0 ≤ m)
    (hw : 0 < w) (hkm : k ≤ w * m - 1) (hk' : k + k' = w * m) (hdvd : w ∣ k)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ)) :
    sSup {s ∈ Set.Icc 0 k | φ s ≤ m - k / w} = sSup {s ∈ Set.Icc 0 k' | τ s ≤ m - k' / w} := by
  have hk0 : 0 ≤ k := by omega
  have hwk : w * (k / w) = k := Int.mul_ediv_cancel' hdvd
  have hdiv_dual : m - k' / w = k / w := by
    rw [show k' = 0 + w * (m - k / w) by linarith,
      Int.add_mul_ediv_left 0 _ (by omega), Int.zero_ediv, zero_add]; ring
  have hkw_ge : 1 ≤ k / w := by
    by_contra
    have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ w) (by omega : k / w ≤ 0); linarith
  have hkw_le : k / w ≤ m - 1 := by
    by_contra; have := Int.mul_le_mul_of_nonneg_left (by omega : m ≤ k / w) (by omega : 0 ≤ w)
    linarith
  congr 1; ext s; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  by_cases hs0 : s ≤ 0
  · refine ⟨fun ⟨hs, _⟩ ↦ ?_, fun ⟨hs, _⟩ ↦ ?_⟩
    · have hs_eq : s = 0 := by omega
      subst hs_eq; exact ⟨⟨le_rfl, by omega⟩, by rw [hτ.apply_zero_left (by omega) hm]; omega⟩
    · have hs_eq : s = 0 := by omega
      subst hs_eq; exact ⟨⟨le_rfl, hk0⟩, by rw [h.apply_zero_left hk0 hm]; omega⟩
  · have hs1 : 1 ≤ s := by omega
    refine ⟨fun ⟨⟨_, hsk⟩, hφs⟩ ↦ ?_, fun ⟨⟨_, hsk'⟩, hτs⟩ ↦ ?_⟩
    · have := ((left_le_iff hk0 hm hw h hψ0 hstep hτ s ⟨by omega, hsk⟩ (m - k / w)).mp hφs).1
      rw [hdiv_dual]
      exact ⟨⟨by omega, by linarith⟩, (dual_le_div_iff_left_le_sub_div hk0 hw h hτ hdvd s
        ⟨hs1, le_min hsk (by linarith)⟩).mpr hφs⟩
    · have hτs' : τ s ≤ k / w := by linarith
      have hswmk : s ≤ w * m - k := by linarith
      have := ((dual_le_iff hk0 hw h hτ s ⟨by omega, hswmk⟩ (k / w)).mp hτs').1
      exact ⟨⟨by omega, by linarith⟩, (dual_le_div_iff_left_le_sub_div hk0 hw h hτ hdvd s
        ⟨hs1, le_min (by linarith) hswmk⟩).mp hτs'⟩

private lemma unit_step_nmds_iff {k_nat : ℕ} {m : ℤ} {φ ψ τ : ℤ → ℤ} (hk1 : 1 ≤ k_nat)
    (hm : 0 ≤ m) (hkm : (k_nat : ℤ) ≤ m - 1)
    (h : IsIntGaloisConnection (Set.Icc 0 (k_nat : ℤ)) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ 1) (hτ : IsIntGaloisConnection
      (Set.Icc 0 (1 * m - (k_nat : ℤ))) (Set.Icc 0 m) τ (dualProfile m 1 (k_nat : ℤ) ψ)) :
    (φ 1 = m - (k_nat : ℤ) ∧ (2 ≤ k_nat → φ 2 = m - (k_nat : ℤ) + 2)) ↔ φ 1 + τ 1 = m := by
  have hk1Z : (1 : ℤ) ≤ (k_nat : ℤ) := by exact_mod_cast hk1
  have hiff := dvd_and_apply_one_add_dual_one_eq_iff (w := 1) hk1Z hm zero_lt_one (by omega) h hψ0
    hstep hτ
  rw [and_iff_right (one_dvd _), show (1 : ℤ) + 1 = 2 from rfl, one_mul] at hiff
  exact ⟨fun ⟨hd1, hd2⟩ ↦ hiff.mpr ⟨by omega, fun hle ↦ by have := hd2 (by omega); omega⟩,
    fun hsum ↦ let ⟨hd1, hd2⟩ := hiff.mp hsum
      ⟨by omega, fun hk2 ↦ by have := hd2 (by omega); omega⟩⟩

end AbstractCodingHelpers

/-! ### Security drops of Hamming and Gabidulin profiles -/
section SecurityDrops

/-- $\mathbf{K}_l(C)$ increases at $l \in [1, |\Omega|]$ iff $l = \mathbf{d}_r(C)$ for some
$r \in [1, \dim_F(C)]$. -/
theorem dlpMap_step_iff_mem_ghwMap {F Ω : Type*} [Field F] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) {l : ℤ} (hl : l ∈ Set.Icc 1 (Fintype.card Ω : ℤ)) :
    dlpMap C (l - 1) + 1 ≤ dlpMap C l ↔
      ∃ r ∈ Set.Icc 1 (Module.finrank F C : ℤ), l = ghwMap C r :=
  step_iff_exists_apply_eq (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (isIntGaloisConnection_ghw_dlp C) hl

/-- $\mathbf{K}_l^G(C)$ increases at $l \in [1, |\iota|]$ iff $l = \mathbf{d}_r^G(C)$ for some
$r \in [1, \dim_E(C)]$. -/
theorem gabidulinDIP_step_iff_mem_gabidulinGRW (F : Type*) {E ι : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype ι] (C : Submodule E (ι → E))
    {l : ℤ} (hl : l ∈ Set.Icc 1 (Fintype.card ι : ℤ)) :
    gabidulinDIP F C (l - 1) + 1 ≤ gabidulinDIP F C l ↔
      ∃ r ∈ Set.Icc 1 (Module.finrank E C : ℤ), l = gabidulinGRW F C r :=
  step_iff_exists_apply_eq (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (isIntGaloisConnection_gabidulin F C) hl

end SecurityDrops

/-! ### Singleton bounds and extremal MDS and MRD codes -/
section SingletonAndExtremalCodes

/-- Singleton bound for a nonzero poset code $C \subseteq F^{\Omega}$. -/
theorem finrank_le_card_sub_gpwMap_one_add_one {F Ω : Type*} [Field F] [PartialOrder Ω]
    [Fintype Ω] (C : TauCeti.LinearCode F Ω) (hk1 : 1 ≤ Module.finrank F C) :
    (Module.finrank F C : ℤ) ≤ (Fintype.card Ω : ℤ) - gpwMap C 1 + 1 := by
  simpa using singleton_bound (w := 1) (by exact_mod_cast hk1) (Int.natCast_nonneg _)
    (isIntGaloisConnection_gpw_posetProfile C) (posetProfileMap_zero C)
    (fun _ hl ↦ posetProfileMap_step_le C hl)

/-- A linear code $C \subseteq F^{\Omega}$ is an MDS poset code if $\dim_F(C) \ge 1$ and
$\dim_F(C) = |\Omega| - \mathbf{d}_1^{\mathbf{P}}(C) + 1$. -/
def IsMDSPosetCode {F Ω : Type*} [Field F] [PartialOrder Ω] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) : Prop :=
  1 ≤ Module.finrank F C ∧ (Module.finrank F C : ℤ) = (Fintype.card Ω : ℤ) - gpwMap C 1 + 1
theorem isMDSPosetCode_def {F Ω : Type*} [Field F] [PartialOrder Ω] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) : IsMDSPosetCode C = (1 ≤ Module.finrank F C ∧
      (Module.finrank F C : ℤ) = (Fintype.card Ω : ℤ) - gpwMap C 1 + 1) := by rfl
@[simp, grind =] theorem isMDSPosetCode_iff {F Ω : Type*} [Field F] [PartialOrder Ω] [Fintype Ω]
    {C : TauCeti.LinearCode F Ω} : IsMDSPosetCode C ↔ 1 ≤ Module.finrank F C ∧
      (Module.finrank F C : ℤ) = (Fintype.card Ω : ℤ) - gpwMap C 1 + 1 := Iff.rfl

/-- Generalized poset weights of an MDS poset code on $[1, \dim_F(C)]$. -/
theorem gpwMap_eq_of_isMDSPosetCode {F Ω : Type*} [Field F] [PartialOrder Ω] [Fintype Ω]
    {C : TauCeti.LinearCode F Ω} (hC : IsMDSPosetCode C)
    {r : ℤ} (hr : r ∈ Set.Icc 1 (Module.finrank F C : ℤ)) :
    gpwMap C r = (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ) + r :=
  (unit_step_singleton_hierarchies (by exact_mod_cast hC.1) (Int.natCast_nonneg _)
    (isIntGaloisConnection_gpw_posetProfile C) (posetProfileMap_zero C)
    (fun _ hl ↦ posetProfileMap_step_le C hl) hC.2).1 r hr

/-- Poset profile of an MDS poset code on $[|\Omega| - \dim_F(C), |\Omega|]$. -/
theorem posetProfileMap_eq_of_isMDSPosetCode {F Ω : Type*} [Field F] [PartialOrder Ω] [Fintype Ω]
    {C : TauCeti.LinearCode F Ω} (hC : IsMDSPosetCode C) {l : ℤ}
    (hl : l ∈ Set.Icc ((Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ)) (Fintype.card Ω : ℤ)) :
    posetProfileMap C l = l - ((Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ)) :=
  (unit_step_singleton_hierarchies (by exact_mod_cast hC.1) (Int.natCast_nonneg _)
    (isIntGaloisConnection_gpw_posetProfile C) (posetProfileMap_zero C)
    (fun _ ht ↦ posetProfileMap_step_le C ht) hC.2).2.1 l hl

/-- Full poset profile of an MDS poset code across all $l \in [0, |\Omega|]$. -/
theorem posetProfileMap_eq_max_of_isMDSPosetCode {F Ω : Type*} [Field F] [PartialOrder Ω]
    [Fintype Ω] {C : TauCeti.LinearCode F Ω} (hC : IsMDSPosetCode C)
    {l : ℤ} (hl : l ∈ Set.Icc 0 (Fintype.card Ω : ℤ)) :
    posetProfileMap C l = max 0 (l - ((Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ))) :=
  (unit_step_singleton_hierarchies (by exact_mod_cast hC.1) (Int.natCast_nonneg _)
    (isIntGaloisConnection_gpw_posetProfile C) (posetProfileMap_zero C)
    (fun _ ht ↦ posetProfileMap_step_le C ht) hC.2).2.2 l hl

/-- Classical Hamming Singleton bound for a nonzero linear code. -/
theorem finrank_le_card_sub_ghwMap_one_add_one {F Ω : Type*} [Field F] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) (hk1 : 1 ≤ Module.finrank F C) :
    (Module.finrank F C : ℤ) ≤ (Fintype.card Ω : ℤ) - ghwMap C 1 + 1 := by
  simpa using singleton_bound (w := 1) (by exact_mod_cast hk1) (Int.natCast_nonneg _)
    (isIntGaloisConnection_ghw_dlp C) (dlpMap_zero C) (fun _ hl ↦ dlpMap_step_le C hl)

/-- On an antichain poset, $\mathbf{d}_1^{\mathbf{P}}(C)$ equals the minimum Hamming distance. -/
theorem gpwMap_one_eq_hammingMinDist_of_isAntichain {F Ω : Type*} [Field F] [DecidableEq F]
    [PartialOrder Ω] [Fintype Ω] (hanti : ∀ x y : Ω, x ≤ y → x = y)
    {C : TauCeti.LinearCode F Ω} (hC : C ≠ ⊥) :
    gpwMap C 1 = ((C : Set (Ω → F)).hammingMinDist : ℤ) := by
  have hk1 := (one_le_finrank_iff_ne_bot C).mpr hC
  rw [gpwMap_eq_ghwMap_of_isAntichain hanti C 1, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
    ghwMap_natCast_eq_generalizedHammingWeight C hk1,
    TauCeti.generalizedHammingWeight_one_eq_hammingMinDist hC]

/-- On an antichain poset, `IsMDSPosetCode C` is equivalent to `TauCeti.IsMDS C`. -/
theorem isMDSPosetCode_iff_isMDS_of_isAntichain {F Ω : Type*} [Field F] [DecidableEq F]
    [PartialOrder Ω] [Fintype Ω] (hanti : ∀ x y : Ω, x ≤ y → x = y)
    (C : TauCeti.LinearCode F Ω) : IsMDSPosetCode C ↔ TauCeti.IsMDS C := by
  rw [isMDSPosetCode_iff, TauCeti.isMDS_def]
  by_cases hC : C = ⊥
  · subst hC; simp
  · have hk1 := (one_le_finrank_iff_ne_bot C).mpr hC
    rw [gpwMap_one_eq_hammingMinDist_of_isAntichain hanti hC]
    exact ⟨fun ⟨_, heq⟩ ↦ ⟨hC, by omega⟩, fun ⟨_, heq⟩ ↦ ⟨hk1, by omega⟩⟩

/-- Singleton bound for a nonzero Gabidulin code $C \subseteq E^{\iota}$. -/
theorem finrank_le_card_sub_gabidulinGRW_one_add_one (F : Type*) {E ι : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype ι] (C : Submodule E (ι → E)) (hk1 : 1 ≤ Module.finrank E C) :
    (Module.finrank E C : ℤ) ≤ (Fintype.card ι : ℤ) - gabidulinGRW F C 1 + 1 := by
  simpa using singleton_bound (w := 1) (by exact_mod_cast hk1) (Int.natCast_nonneg _)
    (isIntGaloisConnection_gabidulin F C) (gabidulinDIP_zero F C)
    (fun _ hl ↦ gabidulinDIP_step_le F C hl)

/-- A Gabidulin code $C \subseteq E^{\iota}$ is MRD over $E / F$ if $\dim_E(C) \ge 1$ and
$\dim_E(C) = |\iota| - \mathbf{d}_1^G(C) + 1$. -/
def IsMRDGabidulinCode (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E] [Fintype ι]
    (C : Submodule E (ι → E)) : Prop :=
  1 ≤ Module.finrank E C ∧
    (Module.finrank E C : ℤ) = (Fintype.card ι : ℤ) - gabidulinGRW F C 1 + 1
theorem isMRDGabidulinCode_def (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] (C : Submodule E (ι → E)) : IsMRDGabidulinCode F C = (1 ≤ Module.finrank E C ∧
      (Module.finrank E C : ℤ) = (Fintype.card ι : ℤ) - gabidulinGRW F C 1 + 1) := by rfl
@[simp, grind =] theorem isMRDGabidulinCode_iff {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] {C : Submodule E (ι → E)} : IsMRDGabidulinCode F C ↔ 1 ≤ Module.finrank E C ∧
      (Module.finrank E C : ℤ) = (Fintype.card ι : ℤ) - gabidulinGRW F C 1 + 1 := Iff.rfl

/-- Generalized rank weights of an MRD Gabidulin code on $[1, \dim_E(C)]$. -/
theorem gabidulinGRW_eq_of_isMRDGabidulinCode (F : Type*) {E ι : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype ι] {C : Submodule E (ι → E)} (hC : IsMRDGabidulinCode F C)
    {r : ℤ} (hr : r ∈ Set.Icc 1 (Module.finrank E C : ℤ)) :
    gabidulinGRW F C r = (Fintype.card ι : ℤ) - (Module.finrank E C : ℤ) + r :=
  (unit_step_singleton_hierarchies (by exact_mod_cast hC.1) (Int.natCast_nonneg _)
    (isIntGaloisConnection_gabidulin F C) (gabidulinDIP_zero F C)
    (fun _ hl ↦ gabidulinDIP_step_le F C hl) hC.2).1 r hr

/-- Dimension/intersection profile of an MRD Gabidulin code on
$[|\iota| - \dim_E(C), |\iota|]$. -/
theorem gabidulinDIP_eq_of_isMRDGabidulinCode (F : Type*) {E ι : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype ι] {C : Submodule E (ι → E)} (hC : IsMRDGabidulinCode F C) {l : ℤ}
    (hl : l ∈ Set.Icc ((Fintype.card ι : ℤ) - (Module.finrank E C : ℤ)) (Fintype.card ι : ℤ)) :
    gabidulinDIP F C l = l - ((Fintype.card ι : ℤ) - (Module.finrank E C : ℤ)) :=
  (unit_step_singleton_hierarchies (by exact_mod_cast hC.1) (Int.natCast_nonneg _)
    (isIntGaloisConnection_gabidulin F C) (gabidulinDIP_zero F C)
    (fun _ ht ↦ gabidulinDIP_step_le F C ht) hC.2).2.1 l hl

/-- Full dimension/intersection profile of an MRD Gabidulin code across $[0, |\iota|]$. -/
theorem gabidulinDIP_eq_max_of_isMRDGabidulinCode (F : Type*) {E ι : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype ι] {C : Submodule E (ι → E)} (hC : IsMRDGabidulinCode F C)
    {l : ℤ} (hl : l ∈ Set.Icc 0 (Fintype.card ι : ℤ)) :
    gabidulinDIP F C l = max 0 (l - ((Fintype.card ι : ℤ) - (Module.finrank E C : ℤ))) :=
  (unit_step_singleton_hierarchies (by exact_mod_cast hC.1) (Int.natCast_nonneg _)
    (isIntGaloisConnection_gabidulin F C) (gabidulinDIP_zero F C)
    (fun _ ht ↦ gabidulinDIP_step_le F C ht) hC.2).2.2 l hl

/-- Singleton bound for a nonzero Delsarte code $C \subseteq \mathrm{Mat}_{\mu, \nu}(F)$. -/
theorem finrank_le_card_mul_sub_delsarteGMW_one_add_one {F μ ν : Type*} [Field F] [Fintype μ]
    [Fintype ν] (C : Submodule F (Matrix μ ν F)) (hk1 : 1 ≤ Module.finrank F C) :
    (Module.finrank F C : ℤ) ≤
      (Fintype.card ν : ℤ) * ((Fintype.card μ : ℤ) - delsarteGMW C 1 + 1) :=
  singleton_bound (by exact_mod_cast hk1) (Int.natCast_nonneg _)
    (isIntGaloisConnection_delsarte C) (delsarteDRP_zero C) (fun _ hl ↦ delsarteDRP_step_le C hl)

/-- A Delsarte matrix code is MRD if $\dim_F(C) \ge 1$ and
$\dim_F(C) = |\nu| (|\mu| - \mathbf{d}_1^M(C) + 1)$. -/
def IsMRDDelsarteCode {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) : Prop :=
  1 ≤ Module.finrank F C ∧
    (Module.finrank F C : ℤ) = (Fintype.card ν : ℤ) * ((Fintype.card μ : ℤ) - delsarteGMW C 1 + 1)
theorem isMRDDelsarteCode_def {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) : IsMRDDelsarteCode C = (1 ≤ Module.finrank F C ∧
      (Module.finrank F C : ℤ) =
        (Fintype.card ν : ℤ) * ((Fintype.card μ : ℤ) - delsarteGMW C 1 + 1)) := by rfl
@[simp, grind =] theorem isMRDDelsarteCode_iff {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    {C : Submodule F (Matrix μ ν F)} : IsMRDDelsarteCode C ↔ 1 ≤ Module.finrank F C ∧
      (Module.finrank F C : ℤ) =
        (Fintype.card ν : ℤ) * ((Fintype.card μ : ℤ) - delsarteGMW C 1 + 1) := Iff.rfl

/-- Every MRD Delsarte code satisfies $|\nu| \mid \dim_F(C)$ and
$\mathbf{d}_1^M(C) = |\mu| - \dim_F(C) / |\nu| + 1$. -/
theorem dvd_and_delsarteGMW_one_eq_of_isMRDDelsarteCode {F μ ν : Type*} [Field F] [Fintype μ]
    [Fintype ν] {C : Submodule F (Matrix μ ν F)} (hC : IsMRDDelsarteCode C) :
    Fintype.card ν ∣ Module.finrank F C ∧ delsarteGMW C 1 =
      (Fintype.card μ : ℤ) - (Module.finrank F C : ℤ) / (Fintype.card ν : ℤ) + 1 := by
  rcases hC with ⟨hk1, hkeq⟩; have hw := card_matrix_col_pos hk1
  have hdiv : (Module.finrank F C : ℤ) / (Fintype.card ν : ℤ) =
      (Fintype.card μ : ℤ) - delsarteGMW C 1 + 1 := by
    rw [hkeq, Int.mul_ediv_cancel_left _ (by omega)]
  exact ⟨Int.ofNat_dvd.mp ⟨_, hkeq⟩, by omega⟩

/-- Generalized matrix weights of an MRD Delsarte code on $[1, \dim_F(C)]$. -/
theorem delsarteGMW_eq_of_isMRDDelsarteCode {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    {C : Submodule F (Matrix μ ν F)} (hC : IsMRDDelsarteCode C)
    {a : ℤ} (ha : a ∈ Set.Icc 1 (Module.finrank F C : ℤ)) :
    delsarteGMW C a = (Fintype.card μ : ℤ) - (Module.finrank F C : ℤ) / (Fintype.card ν : ℤ) +
      ⌈(a : ℚ) / (Fintype.card ν : ℚ)⌉ := by
  have hd1 := (dvd_and_delsarteGMW_one_eq_of_isMRDDelsarteCode hC).2
  rcases hC with ⟨hk1, hkeq⟩
  have h1 := left_eq_ceil_of_singleton_eq (by exact_mod_cast hk1) (Int.natCast_nonneg _)
    (card_matrix_col_pos hk1) (isIntGaloisConnection_delsarte C) (delsarteDRP_zero C)
    (fun _ hl ↦ delsarteDRP_step_le C hl) hkeq a ha
  rw [Int.cast_natCast] at h1; linarith

/-- Rank-support profile of an MRD Delsarte code on $[\mathbf{d}_1^M(C) - 1, |\mu|]$. -/
theorem delsarteDRP_eq_of_isMRDDelsarteCode {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    {C : Submodule F (Matrix μ ν F)} (hC : IsMRDDelsarteCode C)
    {l : ℤ} (hl : l ∈ Set.Icc (delsarteGMW C 1 - 1) (Fintype.card μ : ℤ)) :
    delsarteDRP C l =
      (Module.finrank F C : ℤ) - (Fintype.card ν : ℤ) * ((Fintype.card μ : ℤ) - l) := by
  rcases hC with ⟨hk1, hkeq⟩
  have := right_eq_of_singleton_eq (by exact_mod_cast hk1) (Int.natCast_nonneg _)
    (isIntGaloisConnection_delsarte C) (delsarteDRP_zero C)
    (fun _ ht ↦ delsarteDRP_step_le C ht) hkeq l hl; linarith

/-- Full rank-support profile of an MRD Delsarte code across all $l \in [0, |\mu|]$. -/
theorem delsarteDRP_eq_max_of_isMRDDelsarteCode {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    {C : Submodule F (Matrix μ ν F)} (hC : IsMRDDelsarteCode C)
    {l : ℤ} (hl : l ∈ Set.Icc 0 (Fintype.card μ : ℤ)) :
    delsarteDRP C l =
      max 0 ((Module.finrank F C : ℤ) - (Fintype.card ν : ℤ) * ((Fintype.card μ : ℤ) - l)) :=
  right_eq_max_of_singleton_eq (by exact_mod_cast hC.1) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (isIntGaloisConnection_delsarte C) (delsarteDRP_zero C)
    (fun _ ht ↦ delsarteDRP_step_le C ht) hC.2 hl

end SingletonAndExtremalCodes

/-! ### Monotonicity and generalized Singleton bounds -/
section GeneralizedSingletonBounds

/-- Strict monotonicity of generalized poset weights on $[0, \dim_F(C) - 1]$. -/
theorem gpwMap_add_one_le {F Ω : Type*} [Field F] [PartialOrder Ω] [Finite Ω]
    (C : TauCeti.LinearCode F Ω) {r : ℤ} (hr : r ∈ Set.Icc 0 ((Module.finrank F C : ℤ) - 1)) :
    gpwMap C r + 1 ≤ gpwMap C (r + 1) := by
  let _ := Fintype.ofFinite Ω
  exact add_one_le_apply_add_step (Int.natCast_nonneg _) zero_lt_one
    (isIntGaloisConnection_gpw_posetProfile C) (posetProfileMap_zero C)
    (fun _ hl ↦ posetProfileMap_step_le C hl) r hr

/-- Generalized Singleton bound for poset codes on $[0, \dim_F(C)]$. -/
theorem gpwMap_le_card_sub_finrank_add {F Ω : Type*} [Field F] [PartialOrder Ω] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) {r : ℤ} (hr : r ∈ Set.Icc 0 (Module.finrank F C : ℤ)) :
    gpwMap C r ≤ (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ) + r :=
  unit_step_gen_singleton (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (isIntGaloisConnection_gpw_posetProfile C) (posetProfileMap_zero C)
    (fun _ hl ↦ posetProfileMap_step_le C hl) hr

/-- Strict monotonicity of generalized Hamming weights on $[0, \dim_F(C) - 1]$. -/
theorem ghwMap_add_one_le {F Ω : Type*} [Field F] [Finite Ω] (C : TauCeti.LinearCode F Ω)
    {r : ℤ} (hr : r ∈ Set.Icc 0 ((Module.finrank F C : ℤ) - 1)) :
    ghwMap C r + 1 ≤ ghwMap C (r + 1) := by
  let _ := Fintype.ofFinite Ω
  exact add_one_le_apply_add_step (Int.natCast_nonneg _) zero_lt_one
    (isIntGaloisConnection_ghw_dlp C) (dlpMap_zero C) (fun _ hl ↦ dlpMap_step_le C hl) r hr

/-- Generalized Singleton bound for generalized Hamming weights on $[0, \dim_F(C)]$. -/
theorem ghwMap_le_card_sub_finrank_add {F Ω : Type*} [Field F] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) {r : ℤ} (hr : r ∈ Set.Icc 0 (Module.finrank F C : ℤ)) :
    ghwMap C r ≤ (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ) + r :=
  unit_step_gen_singleton (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (isIntGaloisConnection_ghw_dlp C) (dlpMap_zero C) (fun _ hl ↦ dlpMap_step_le C hl) hr

/-- Strict monotonicity of generalized rank weights of Gabidulin codes on $[0, \dim_E(C) - 1]$. -/
theorem gabidulinGRW_add_one_le (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Finite ι] (C : Submodule E (ι → E))
    {r : ℤ} (hr : r ∈ Set.Icc 0 ((Module.finrank E C : ℤ) - 1)) :
    gabidulinGRW F C r + 1 ≤ gabidulinGRW F C (r + 1) := by
  let _ := Fintype.ofFinite ι
  exact add_one_le_apply_add_step (Int.natCast_nonneg _) zero_lt_one
    (isIntGaloisConnection_gabidulin F C) (gabidulinDIP_zero F C)
    (fun _ hl ↦ gabidulinDIP_step_le F C hl) r hr

/-- Generalized Singleton bound for Gabidulin codes on $[0, \dim_E(C)]$. -/
theorem gabidulinGRW_le_card_sub_finrank_add (F : Type*) {E ι : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype ι] (C : Submodule E (ι → E))
    {r : ℤ} (hr : r ∈ Set.Icc 0 (Module.finrank E C : ℤ)) :
    gabidulinGRW F C r ≤ (Fintype.card ι : ℤ) - (Module.finrank E C : ℤ) + r :=
  unit_step_gen_singleton (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (isIntGaloisConnection_gabidulin F C) (gabidulinDIP_zero F C)
    (fun _ hl ↦ gabidulinDIP_step_le F C hl) hr

/-- Step-$|\nu|$ monotonicity of generalized matrix weights of Delsarte codes. -/
theorem delsarteGMW_add_one_le {F μ ν : Type*} [Field F] [Finite μ] [Fintype ν] [Nonempty ν]
    (C : Submodule F (Matrix μ ν F))
    {r : ℤ} (hr : r ∈ Set.Icc 0 ((Module.finrank F C : ℤ) - (Fintype.card ν : ℤ))) :
    delsarteGMW C r + 1 ≤ delsarteGMW C (r + (Fintype.card ν : ℤ)) := by
  let _ := Fintype.ofFinite μ
  exact add_one_le_apply_add_step (Int.natCast_nonneg _)
    (by exact_mod_cast Fintype.card_pos (α := ν)) (isIntGaloisConnection_delsarte C)
    (delsarteDRP_zero C) (fun _ hl ↦ delsarteDRP_step_le C hl) r hr

/-- Generalized Singleton bound for Delsarte matrix codes on $[0, \dim_F(C)]$. -/
theorem delsarteGMW_le_card_sub_div {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν] [Nonempty ν]
    (C : Submodule F (Matrix μ ν F)) {r : ℤ} (hr : r ∈ Set.Icc 0 (Module.finrank F C : ℤ)) :
    delsarteGMW C r ≤
      (Fintype.card μ : ℤ) - ((Module.finrank F C : ℤ) - r) / (Fintype.card ν : ℤ) :=
  generalized_singleton_bound (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by exact_mod_cast Fintype.card_pos (α := ν)) (isIntGaloisConnection_delsarte C)
    (delsarteDRP_zero C) (fun _ hl ↦ delsarteDRP_step_le C hl) r hr

/-- Rational-floor form of the generalized Singleton bound for Delsarte codes. -/
theorem delsarteGMW_le_card_sub_floor {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    [Nonempty ν] (C : Submodule F (Matrix μ ν F))
    {r : ℤ} (hr : r ∈ Set.Icc 0 (Module.finrank F C : ℤ)) :
    delsarteGMW C r ≤ (Fintype.card μ : ℤ) -
      ⌊(((Module.finrank F C : ℤ) - r : ℤ) : ℚ) / (Fintype.card ν : ℚ)⌋ := by
  have hfl := floor_div_eq_div ((Module.finrank F C : ℤ) - r)
    (Int.natCast_pos.mpr (Fintype.card_pos (α := ν)))
  rw [Int.cast_natCast] at hfl; exact hfl ▸ delsarteGMW_le_card_sub_div C hr

end GeneralizedSingletonBounds

/-! ### Duality of MDS and MRD codes -/

section ExtremalCodeDuality

/-- Dual minimum-weight sum bound for a nontrivial proper poset code. -/
theorem gpwMap_one_add_dual_le {F Ω : Type*} [Field F] [PartialOrder Ω] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) (hk1 : 1 ≤ Module.finrank F C)
    (hkm : Module.finrank F C ≤ Fintype.card Ω - 1) :
    gpwMap C 1 + gpwMap (Ω := Ωᵒᵈ) (Submodule.euclideanDual C) 1 ≤ (Fintype.card Ω : ℤ) + 2 :=
  apply_one_add_dual_one_le (by exact_mod_cast hk1) (Int.natCast_nonneg _) zero_lt_one (by omega)
    (isIntGaloisConnection_gpw_posetProfile C) (posetProfileMap_zero C)
    (fun _ hl ↦ posetProfileMap_step_le C hl) (isIntGaloisConnection_gpw_dualProfile C)

/-- A nontrivial proper poset code is MDS iff its Euclidean dual is MDS on $\Omega^{\mathrm{od}}$.
-/
theorem isMDSPosetCode_iff_euclideanDual {F Ω : Type*} [Field F] [PartialOrder Ω] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) (hk1 : 1 ≤ Module.finrank F C)
    (hkm : Module.finrank F C ≤ Fintype.card Ω - 1) :
    IsMDSPosetCode C ↔ IsMDSPosetCode (Ω := Ωᵒᵈ) (Submodule.euclideanDual C) := by
  have hdim : (Module.finrank F C : ℤ) + (Module.finrank F (Submodule.euclideanDual C) : ℤ) =
      (Fintype.card Ω : ℤ) := by exact_mod_cast Submodule.finrank_add_finrank_euclideanDual C
  rw [isMDSPosetCode_iff, isMDSPosetCode_iff, show Fintype.card Ωᵒᵈ = Fintype.card Ω from rfl]
  exact (unit_step_mds_duality hk1 (Int.natCast_nonneg _) hdim (by omega)
    (isIntGaloisConnection_gpw_posetProfile C) (posetProfileMap_zero C)
    (fun _ hl ↦ posetProfileMap_step_le C hl) (isIntGaloisConnection_gpw_dualProfile C)).1

/-- Characterization of an MDS $\mathbf{P}$-code via $\mathbf{d}_1^{\mathbf{P}}(C) +
\mathbf{d}_1^{\overline{\mathbf{P}}}(C^{\perp}) = |\Omega| + 2$. -/
theorem isMDSPosetCode_iff_gpwMap_add_eq {F Ω : Type*} [Field F] [PartialOrder Ω] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) (hk1 : 1 ≤ Module.finrank F C)
    (hkm : Module.finrank F C ≤ Fintype.card Ω - 1) :
    IsMDSPosetCode C ↔
      gpwMap C 1 + gpwMap (Ω := Ωᵒᵈ) (Submodule.euclideanDual C) 1 =
        (Fintype.card Ω : ℤ) + 2 := by
  have hdim : (Module.finrank F C : ℤ) + (Module.finrank F (Submodule.euclideanDual C) : ℤ) =
      (Fintype.card Ω : ℤ) := by exact_mod_cast Submodule.finrank_add_finrank_euclideanDual C
  simpa only [isMDSPosetCode_iff] using (unit_step_mds_duality hk1 (Int.natCast_nonneg _) hdim
    (by omega) (isIntGaloisConnection_gpw_posetProfile C) (posetProfileMap_zero C)
    (fun _ hl ↦ posetProfileMap_step_le C hl) (isIntGaloisConnection_gpw_dualProfile C)).2

/-- Antichain specialization recovering Euclidean duality of classical MDS linear codes. -/
theorem isMDS_iff_euclideanDual_of_isAntichain {F Ω : Type*} [Field F] [DecidableEq F]
    [PartialOrder Ω] [Fintype Ω] (hanti : ∀ x y : Ω, x ≤ y → x = y)
    (C : TauCeti.LinearCode F Ω) (hk1 : 1 ≤ Module.finrank F C)
    (hkm : Module.finrank F C ≤ Fintype.card Ω - 1) :
    TauCeti.IsMDS C ↔ TauCeti.IsMDS (Submodule.euclideanDual C) := by
  rw [← isMDSPosetCode_iff_isMDS_of_isAntichain hanti C,
    isMDSPosetCode_iff_euclideanDual C hk1 hkm,
    isMDSPosetCode_iff_isMDS_of_isAntichain (isAntichain_orderDual hanti)
      (Submodule.euclideanDual C)]; rfl

/-- Dual minimum-weight sum bound for a nontrivial proper Gabidulin code. -/
theorem gabidulinGRW_one_add_dual_le (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] (C : Submodule E (ι → E)) (hk1 : 1 ≤ Module.finrank E C)
    (hkm : Module.finrank E C ≤ Fintype.card ι - 1) :
    gabidulinGRW F C 1 + gabidulinGRW F (Submodule.euclideanDual C) 1 ≤
      (Fintype.card ι : ℤ) + 2 :=
  apply_one_add_dual_one_le (by exact_mod_cast hk1) (Int.natCast_nonneg _) zero_lt_one (by omega)
    (isIntGaloisConnection_gabidulin F C) (gabidulinDIP_zero F C)
    (fun _ hl ↦ gabidulinDIP_step_le F C hl) (isIntGaloisConnection_gabidulinGRW_dualProfile F C)

/-- A nontrivial proper Gabidulin code is MRD if and only if its Euclidean dual is MRD. -/
theorem isMRDGabidulinCode_iff_euclideanDual (F : Type*) {E ι : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype ι] (C : Submodule E (ι → E)) (hk1 : 1 ≤ Module.finrank E C)
    (hkm : Module.finrank E C ≤ Fintype.card ι - 1) :
    IsMRDGabidulinCode F C ↔ IsMRDGabidulinCode F (Submodule.euclideanDual C) := by
  have hdim : (Module.finrank E C : ℤ) + (Module.finrank E (Submodule.euclideanDual C) : ℤ) =
      (Fintype.card ι : ℤ) := by exact_mod_cast Submodule.finrank_add_finrank_euclideanDual C
  simpa only [isMRDGabidulinCode_iff] using (unit_step_mds_duality hk1 (Int.natCast_nonneg _) hdim
    (by omega) (isIntGaloisConnection_gabidulin F C) (gabidulinDIP_zero F C)
    (fun _ hl ↦ gabidulinDIP_step_le F C hl)
    (isIntGaloisConnection_gabidulinGRW_dualProfile F C)).1

/-- Characterization of an MRD Gabidulin code via $\mathbf{d}_1^G(C) + \mathbf{d}_1^G(C^{\perp}) =
|\iota| + 2$. -/
theorem isMRDGabidulinCode_iff_gabidulinGRW_add_eq (F : Type*) {E ι : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype ι] (C : Submodule E (ι → E)) (hk1 : 1 ≤ Module.finrank E C)
    (hkm : Module.finrank E C ≤ Fintype.card ι - 1) :
    IsMRDGabidulinCode F C ↔
      gabidulinGRW F C 1 + gabidulinGRW F (Submodule.euclideanDual C) 1 =
        (Fintype.card ι : ℤ) + 2 := by
  have hdim : (Module.finrank E C : ℤ) + (Module.finrank E (Submodule.euclideanDual C) : ℤ) =
      (Fintype.card ι : ℤ) := by exact_mod_cast Submodule.finrank_add_finrank_euclideanDual C
  simpa only [isMRDGabidulinCode_iff] using (unit_step_mds_duality hk1 (Int.natCast_nonneg _) hdim
    (by omega) (isIntGaloisConnection_gabidulin F C) (gabidulinDIP_zero F C)
    (fun _ hl ↦ gabidulinDIP_step_le F C hl)
    (isIntGaloisConnection_gabidulinGRW_dualProfile F C)).2

/-- Dual minimum-weight sum bound for a nontrivial proper Delsarte matrix code. -/
theorem delsarteGMW_one_add_dual_le {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) (hk1 : 1 ≤ Module.finrank F C)
    (hkm : Module.finrank F C ≤ Fintype.card μ * Fintype.card ν - 1) :
    delsarteGMW C 1 + delsarteGMW (delsarteDual C) 1 ≤ (Fintype.card μ : ℤ) + 2 := by
  rcases delsarte_bounds hk1 hkm with ⟨hw, hkmZ, -, -⟩
  exact apply_one_add_dual_one_le (by exact_mod_cast hk1) (Int.natCast_nonneg _) hw hkmZ
    (isIntGaloisConnection_delsarte C) (delsarteDRP_zero C)
    (fun _ hl ↦ delsarteDRP_step_le C hl) (isIntGaloisConnection_delsarteGMW_dualProfile C)

/-- A nontrivial proper Delsarte matrix code is MRD iff its trace-orthogonal dual is MRD. -/
theorem isMRDDelsarteCode_iff_delsarteDual {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) (hk1 : 1 ≤ Module.finrank F C)
    (hkm : Module.finrank F C ≤ Fintype.card μ * Fintype.card ν - 1) :
    IsMRDDelsarteCode C ↔ IsMRDDelsarteCode (delsarteDual C) := by
  rcases delsarte_bounds hk1 hkm with ⟨hw, hkmZ, hk1', -⟩
  have hiff := (singleton_eq_iff_dual_singleton_eq_and_add_eq (by exact_mod_cast hk1)
    (Int.natCast_nonneg _) hw hkmZ (isIntGaloisConnection_delsarte C) (delsarteDRP_zero C)
    (fun _ hl ↦ delsarteDRP_step_le C hl) (isIntGaloisConnection_delsarteGMW_dualProfile C)).1
  have hdimZ : (Module.finrank F C : ℤ) + (Module.finrank F (delsarteDual C) : ℤ) =
      (Fintype.card ν : ℤ) * (Fintype.card μ : ℤ) := by
    rw [mul_comm]; exact_mod_cast finrank_add_finrank_delsarteDual C
  rw [isMRDDelsarteCode_iff, isMRDDelsarteCode_iff]
  exact ⟨fun ⟨_, heq⟩ ↦ ⟨hk1', by have := hiff.mp heq; linarith⟩,
    fun ⟨_, heq⟩ ↦ ⟨hk1, hiff.mpr (by linarith)⟩⟩

/-- Characterization of an MRD Delsarte matrix code via $\mathbf{d}_1^M(C) +
\mathbf{d}_1^M(C^{\perp}) = |\mu| + 2$. -/
theorem isMRDDelsarteCode_iff_delsarteGMW_add_eq {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) (hk1 : 1 ≤ Module.finrank F C)
    (hkm : Module.finrank F C ≤ Fintype.card μ * Fintype.card ν - 1) :
    IsMRDDelsarteCode C ↔
      delsarteGMW C 1 + delsarteGMW (delsarteDual C) 1 = (Fintype.card μ : ℤ) + 2 := by
  rcases delsarte_bounds hk1 hkm with ⟨hw, hkmZ, -, -⟩
  have hiff := singleton_eq_iff_dual_singleton_eq_and_add_eq (by exact_mod_cast hk1)
    (Int.natCast_nonneg _) hw hkmZ (isIntGaloisConnection_delsarte C) (delsarteDRP_zero C)
    (fun _ hl ↦ delsarteDRP_step_le C hl) (isIntGaloisConnection_delsarteGMW_dualProfile C)
  exact isMRDDelsarteCode_iff.trans
    ⟨fun ⟨_, heq⟩ ↦ hiff.2.mp (hiff.1.mp heq), fun hsum ↦ ⟨hk1, hiff.1.mpr (hiff.2.mpr hsum)⟩⟩

end ExtremalCodeDuality

/-! ### Duality characterizations of $i$-MDS and $i$-MRD codes -/
section IndexedExtremalDuality

/-- A linear code $C \subseteq F^{\Omega}$ is $i$-MDS if $i \in [0, \dim_F(C)]$ and
$\mathbf{d}_i^{\mathbf{P}}(C) = |\Omega| - \dim_F(C) + i$. -/
def IsIMDSPosetCode {F Ω : Type*} [Field F] [PartialOrder Ω] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) (i : ℤ) : Prop :=
  i ∈ Set.Icc 0 (Module.finrank F C : ℤ) ∧
    gpwMap C i = (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ) + i
theorem isIMDSPosetCode_def {F Ω : Type*} [Field F] [PartialOrder Ω] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) (i : ℤ) : IsIMDSPosetCode C i =
      (i ∈ Set.Icc 0 (Module.finrank F C : ℤ) ∧
        gpwMap C i = (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ) + i) := by rfl
@[simp, grind =] theorem isIMDSPosetCode_iff {F Ω : Type*} [Field F] [PartialOrder Ω] [Fintype Ω]
    {C : TauCeti.LinearCode F Ω} {i : ℤ} : IsIMDSPosetCode C i ↔
      i ∈ Set.Icc 0 (Module.finrank F C : ℤ) ∧
        gpwMap C i = (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ) + i := Iff.rfl

/-- Dual lower-bound criterion for $a$-MDS poset codes when $\dim_F(C) \le |\Omega| - 1$. -/
theorem isIMDSPosetCode_iff_le_dual {F Ω : Type*} [Field F] [PartialOrder Ω] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) (hkm : (Module.finrank F C : ℤ) ≤ (Fintype.card Ω : ℤ) - 1)
    {a : ℤ} (ha : a ∈ Set.Icc 0 (Module.finrank F C : ℤ)) :
    IsIMDSPosetCode C a ↔
      (Module.finrank F C : ℤ) - a + 2 ≤ gpwMap (Ω := Ωᵒᵈ) (Submodule.euclideanDual C) 1 := by
  rw [isIMDSPosetCode_iff, and_iff_right ha]
  exact (unit_step_imds_iff (Int.natCast_nonneg _) hkm (isIntGaloisConnection_gpw_posetProfile C)
    (posetProfileMap_zero C) (fun _ hl ↦ posetProfileMap_step_le C hl)
    (isIntGaloisConnection_gpw_dualProfile C) ha).1

/-- Dual equality characterizing the least index at which a poset code is $a$-MDS. -/
theorem gpwMap_dual_one_eq_iff_isLeast_isIMDSPosetCode {F Ω : Type*} [Field F] [PartialOrder Ω]
    [Fintype Ω] (C : TauCeti.LinearCode F Ω)
    (hkm : (Module.finrank F C : ℤ) ≤ (Fintype.card Ω : ℤ) - 1)
    {a : ℤ} (ha : a ∈ Set.Icc 0 (Module.finrank F C : ℤ)) :
    gpwMap (Ω := Ωᵒᵈ) (Submodule.euclideanDual C) 1 = (Module.finrank F C : ℤ) - a + 2 ↔
      IsIMDSPosetCode C a ∧
        IsLeast {c ∈ Set.Icc 0 (Module.finrank F C : ℤ) | IsIMDSPosetCode C c} a :=
  (unit_step_imds_iff (Int.natCast_nonneg _) hkm (isIntGaloisConnection_gpw_posetProfile C)
    (posetProfileMap_zero C) (fun _ hl ↦ posetProfileMap_step_le C hl)
    (isIntGaloisConnection_gpw_dualProfile C) ha).2

/-- A linear code $C \subseteq F^{\Omega}$ is $i$-MDS in the Hamming metric if $i \in [0,
\dim_F(C)]$ and $\mathbf{d}_i(C) = |\Omega| - \dim_F(C) + i$. -/
def IsIMDSHammingCode {F Ω : Type*} [Field F] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) (i : ℤ) : Prop :=
  i ∈ Set.Icc 0 (Module.finrank F C : ℤ) ∧
    ghwMap C i = (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ) + i
theorem isIMDSHammingCode_def {F Ω : Type*} [Field F] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) (i : ℤ) : IsIMDSHammingCode C i =
      (i ∈ Set.Icc 0 (Module.finrank F C : ℤ) ∧
        ghwMap C i = (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ) + i) := by rfl
@[simp, grind =] theorem isIMDSHammingCode_iff {F Ω : Type*} [Field F] [Fintype Ω]
    {C : TauCeti.LinearCode F Ω} {i : ℤ} : IsIMDSHammingCode C i ↔
      i ∈ Set.Icc 0 (Module.finrank F C : ℤ) ∧
        ghwMap C i = (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ) + i := Iff.rfl

/-- On an antichain poset, `IsIMDSPosetCode C i` coincides with `IsIMDSHammingCode C i`. -/
theorem isIMDSPosetCode_iff_isIMDSHammingCode_of_isAntichain {F Ω : Type*} [Field F]
    [PartialOrder Ω] [Fintype Ω] (hanti : ∀ x y : Ω, x ≤ y → x = y)
    (C : TauCeti.LinearCode F Ω) (i : ℤ) : IsIMDSPosetCode C i ↔ IsIMDSHammingCode C i := by
  rw [isIMDSPosetCode_iff, isIMDSHammingCode_iff, gpwMap_eq_ghwMap_of_isAntichain hanti C i]

/-- Dual lower-bound criterion for $a$-MDS Hamming codes when $\dim_F(C) \le |\Omega| - 1$. -/
theorem isIMDSHammingCode_iff_le_dual {F Ω : Type*} [Field F] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) (hkm : (Module.finrank F C : ℤ) ≤ (Fintype.card Ω : ℤ) - 1)
    {a : ℤ} (ha : a ∈ Set.Icc 0 (Module.finrank F C : ℤ)) :
    IsIMDSHammingCode C a ↔
      (Module.finrank F C : ℤ) - a + 2 ≤ ghwMap (Submodule.euclideanDual C) 1 := by
  rw [isIMDSHammingCode_iff, and_iff_right ha]
  exact (unit_step_imds_iff (Int.natCast_nonneg _) hkm (isIntGaloisConnection_ghw_dlp C)
    (dlpMap_zero C) (fun _ hl ↦ dlpMap_step_le C hl)
    (isIntGaloisConnection_ghw_dualProfile C) ha).1

/-- Dual equality characterizing the least index at which a Hamming code is $a$-MDS. -/
theorem ghwMap_dual_one_eq_iff_isLeast_isIMDSHammingCode {F Ω : Type*} [Field F] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) (hkm : (Module.finrank F C : ℤ) ≤ (Fintype.card Ω : ℤ) - 1)
    {a : ℤ} (ha : a ∈ Set.Icc 0 (Module.finrank F C : ℤ)) :
    ghwMap (Submodule.euclideanDual C) 1 = (Module.finrank F C : ℤ) - a + 2 ↔
      IsIMDSHammingCode C a ∧
        IsLeast {c ∈ Set.Icc 0 (Module.finrank F C : ℤ) | IsIMDSHammingCode C c} a :=
  (unit_step_imds_iff (Int.natCast_nonneg _) hkm (isIntGaloisConnection_ghw_dlp C)
    (dlpMap_zero C) (fun _ hl ↦ dlpMap_step_le C hl)
    (isIntGaloisConnection_ghw_dualProfile C) ha).2

/-- A Gabidulin code $C \subseteq E^{\iota}$ is $i$-MRD over $E / F$ if $i \in [0, \dim_E(C)]$ and
$\mathbf{d}_i^G(C) = |\iota| - \dim_E(C) + i$. -/
def IsIMRDGabidulinCode (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E] [Fintype ι]
    (C : Submodule E (ι → E)) (i : ℤ) : Prop :=
  i ∈ Set.Icc 0 (Module.finrank E C : ℤ) ∧
    gabidulinGRW F C i = (Fintype.card ι : ℤ) - (Module.finrank E C : ℤ) + i
theorem isIMRDGabidulinCode_def (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] (C : Submodule E (ι → E)) (i : ℤ) : IsIMRDGabidulinCode F C i =
      (i ∈ Set.Icc 0 (Module.finrank E C : ℤ) ∧
        gabidulinGRW F C i = (Fintype.card ι : ℤ) - (Module.finrank E C : ℤ) + i) := by rfl
@[simp, grind =] theorem isIMRDGabidulinCode_iff {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] {C : Submodule E (ι → E)} {i : ℤ} : IsIMRDGabidulinCode F C i ↔
      i ∈ Set.Icc 0 (Module.finrank E C : ℤ) ∧
      gabidulinGRW F C i = (Fintype.card ι : ℤ) - (Module.finrank E C : ℤ) + i := Iff.rfl

/-- Dual lower-bound criterion for $a$-MRD Gabidulin codes when $\dim_E(C) \le |\iota| - 1$. -/
theorem isIMRDGabidulinCode_iff_le_dual (F : Type*) {E ι : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype ι] (C : Submodule E (ι → E))
    (hkm : (Module.finrank E C : ℤ) ≤ (Fintype.card ι : ℤ) - 1)
    {a : ℤ} (ha : a ∈ Set.Icc 0 (Module.finrank E C : ℤ)) :
    IsIMRDGabidulinCode F C a ↔
      (Module.finrank E C : ℤ) - a + 2 ≤ gabidulinGRW F (Submodule.euclideanDual C) 1 := by
  rw [isIMRDGabidulinCode_iff, and_iff_right ha]
  exact (unit_step_imds_iff (Int.natCast_nonneg _) hkm (isIntGaloisConnection_gabidulin F C)
    (gabidulinDIP_zero F C) (fun _ hl ↦ gabidulinDIP_step_le F C hl)
    (isIntGaloisConnection_gabidulinGRW_dualProfile F C) ha).1

/-- Dual equality characterizing the least index at which a Gabidulin code is $a$-MRD. -/
theorem gabidulinGRW_dual_one_eq_iff_isLeast_isIMRDGabidulinCode (F : Type*) {E ι : Type*}
    [Field F] [Field E] [Algebra F E] [Fintype ι] (C : Submodule E (ι → E))
    (hkm : (Module.finrank E C : ℤ) ≤ (Fintype.card ι : ℤ) - 1)
    {a : ℤ} (ha : a ∈ Set.Icc 0 (Module.finrank E C : ℤ)) :
    gabidulinGRW F (Submodule.euclideanDual C) 1 = (Module.finrank E C : ℤ) - a + 2 ↔
      IsIMRDGabidulinCode F C a ∧
        IsLeast {c ∈ Set.Icc 0 (Module.finrank E C : ℤ) | IsIMRDGabidulinCode F C c} a :=
  (unit_step_imds_iff (Int.natCast_nonneg _) hkm (isIntGaloisConnection_gabidulin F C)
    (gabidulinDIP_zero F C) (fun _ hl ↦ gabidulinDIP_step_le F C hl)
    (isIntGaloisConnection_gabidulinGRW_dualProfile F C) ha).2

/-- A Delsarte code is $i$-MRD if $i \in [1, \lceil \dim_F(C) / |\nu| \rceil]$ and
$\mathbf{d}_{(i - 1)|\nu| + 1}^M(C) = |\mu| - \lceil \dim_F(C) / |\nu| \rceil + i$. -/
def IsIMRDDelsarteCode {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) (i : ℤ) : Prop :=
  i ∈ Set.Icc 1 ⌈(Module.finrank F C : ℚ) / (Fintype.card ν : ℚ)⌉ ∧
    delsarteGMW C ((i - 1) * (Fintype.card ν : ℤ) + 1) =
      (Fintype.card μ : ℤ) - ⌈(Module.finrank F C : ℚ) / (Fintype.card ν : ℚ)⌉ + i
theorem isIMRDDelsarteCode_def {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) (i : ℤ) : IsIMRDDelsarteCode C i =
      (i ∈ Set.Icc 1 ⌈(Module.finrank F C : ℚ) / (Fintype.card ν : ℚ)⌉ ∧
        delsarteGMW C ((i - 1) * (Fintype.card ν : ℤ) + 1) =
          (Fintype.card μ : ℤ) - ⌈(Module.finrank F C : ℚ) / (Fintype.card ν : ℚ)⌉ + i) := by rfl
@[simp, grind =] theorem isIMRDDelsarteCode_iff {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    {C : Submodule F (Matrix μ ν F)} {i : ℤ} : IsIMRDDelsarteCode C i ↔
      i ∈ Set.Icc 1 ⌈(Module.finrank F C : ℚ) / (Fintype.card ν : ℚ)⌉ ∧
        delsarteGMW C ((i - 1) * (Fintype.card ν : ℤ) + 1) =
          (Fintype.card μ : ℤ) - ⌈(Module.finrank F C : ℚ) / (Fintype.card ν : ℚ)⌉ + i := Iff.rfl

private lemma delsarte_imrd_index_arith {k w i : ℤ} (hw : 0 < w)
    (hi : i ∈ Set.Icc 1 ⌈(k : ℚ) / (w : ℚ)⌉) :
    ((i - 1) * w + 1 ∈ Set.Icc 0 k) ∧ ((i - 1) * w + 1 ≡ 1 [ZMOD w]) ∧
      ((k - ((i - 1) * w + 1)) / w = ⌈(k : ℚ) / (w : ℚ)⌉ - i) := by
  have hi1 : 1 ≤ i := hi.1; have hi_le : w * (i - 1) + 1 ≤ k := (le_ceil_div_iff hw).mp hi.2
  have hi_ge : 0 ≤ (i - 1) * w := Int.mul_nonneg (by omega) (by omega)
  have hceil : ⌈(k : ℚ) / (w : ℚ)⌉ = (k - 1) / w + 1 := by
    rw [ceil_div_eq_add_sub_one_div k hw, show k + w - 1 = (k - 1) + w * 1 by ring,
      Int.add_mul_ediv_left (k - 1) 1 (by omega)]
  have hdiv : (k - ((i - 1) * w + 1)) / w = (k - 1) / w + (1 - i) := by
    rw [show k - ((i - 1) * w + 1) = (k - 1) + w * (1 - i) by ring,
      Int.add_mul_ediv_left (k - 1) (1 - i) (by omega)]
  exact ⟨⟨by linarith, by linarith⟩, Int.modEq_iff_dvd.mpr ⟨-(i - 1), by ring⟩, by omega⟩

private lemma delsarte_imrd_duality_pair {k m w : ℤ} {φ ψ τ : ℤ → ℤ} (hk : 0 ≤ k) (hm : 0 ≤ m)
    (hw : 0 < w) (hkm : k ≤ w * (m - 1))
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ))
    {i : ℤ} (hi : i ∈ Set.Icc 1 ⌈(k : ℚ) / (w : ℚ)⌉) :
    (φ ((i - 1) * w + 1) = m - ⌈(k : ℚ) / (w : ℚ)⌉ + i ↔
      ⌈(k : ℚ) / (w : ℚ)⌉ - i + 2 ≤ τ (⌈(k : ℚ) / (w : ℚ)⌉ * w - k + 1)) ∧
    (τ (⌈(k : ℚ) / (w : ℚ)⌉ * w - k + 1) = ⌈(k : ℚ) / (w : ℚ)⌉ - i + 2 ↔
      (i ∈ Set.Icc 1 ⌈(k : ℚ) / (w : ℚ)⌉ ∧ φ ((i - 1) * w + 1) = m - ⌈(k : ℚ) / (w : ℚ)⌉ + i) ∧
        IsLeast {j ∈ Set.Icc 1 ⌈(k : ℚ) / (w : ℚ)⌉ |
          j ∈ Set.Icc 1 ⌈(k : ℚ) / (w : ℚ)⌉ ∧
            φ ((j - 1) * w + 1) = m - ⌈(k : ℚ) / (w : ℚ)⌉ + j} i) := by
  rcases delsarte_imrd_index_arith hw hi with ⟨ha_mem, ha_mod, ha_div⟩
  have h1 := left_eq_generalized_singleton_iff_le_dual hk hm hw h hψ0 hstep hτ
    1 ⟨le_rfl, by omega⟩ (by omega) ((i - 1) * w + 1) ha_mem ha_mod
  have h2 := dual_eq_div_add_two_iff_isLeast hk hm hw h hψ0 hstep hτ
    1 ⟨le_rfl, by omega⟩ (by omega) ((i - 1) * w + 1) ha_mem ha_mod
  have hsub : m - (⌈(k : ℚ) / (w : ℚ)⌉ - i) = m - ⌈(k : ℚ) / (w : ℚ)⌉ + i := by ring
  rw [ha_div, show k - 1 + 1 = k by ring, hsub] at h1 h2
  refine ⟨h1, h2.trans ⟨fun ⟨hφa, hl⟩ ↦ ⟨⟨hi, hφa⟩, ⟨hi, hi, hφa⟩, fun j ⟨hj, _, hφj⟩ ↦ ?_⟩,
    fun ⟨⟨_, hφa⟩, hl⟩ ↦ ⟨hφa, ⟨ha_mem, ha_mod, by rw [ha_div, hsub]; exact hφa⟩, ?_⟩⟩⟩
  · rcases delsarte_imrd_index_arith hw hj with ⟨hc_mem, hc_mod, hc_div⟩
    have hle := hl.2 ⟨hc_mem, hc_mod, by rw [hc_div]; linarith⟩
    have := le_of_mul_le_mul_left (by linarith : w * (i - 1) ≤ w * (j - 1)) hw; omega
  · rintro c ⟨⟨hc0, hck⟩, hc_mod, hφc⟩
    have hc1 : 1 ≤ c := by
      by_contra hlt; have hc_eq : c = 0 := by omega
      subst hc_eq; rw [h.apply_zero_left hk hm] at hφc
      have hkw : (k - 0) / w ≤ m - 1 := by
        rw [sub_zero]; by_contra hgt
        have := Int.mul_le_mul_of_nonneg_left (by omega : m ≤ k / w) (by omega : 0 ≤ w)
        have := Int.mul_ediv_add_emod k w; have := Int.emod_nonneg k (by omega : w ≠ 0); linarith
      omega
    rcases Int.ModEq.dvd hc_mod.symm with ⟨q, hq⟩
    have hcj : c = (q + 1 - 1) * w + 1 := by linarith
    have hq0 : 0 ≤ q := by
      by_contra; have := Int.mul_le_mul_of_nonneg_left (by omega : q ≤ -1) (by omega : 0 ≤ w)
      linarith
    have hj : q + 1 ∈ Set.Icc 1 ⌈(k : ℚ) / (w : ℚ)⌉ :=
      ⟨by omega, (le_ceil_div_iff hw).mpr (by linarith)⟩
    rcases delsarte_imrd_index_arith hw hj with ⟨_, _, hj_div⟩
    have hij := hl.2 ⟨hj, hj, by rw [← hcj, hφc, hcj, hj_div]; ring⟩
    have := Int.mul_le_mul_of_nonneg_right (by omega : i - 1 ≤ q + 1 - 1) (by omega : 0 ≤ w)
    linarith

/-- High-dimension sufficiency for $i$-MRD Delsarte codes. -/
theorem isIMRDDelsarteCode_of_mul_sub_one_add_one_le {F μ ν : Type*} [Field F] [Fintype μ]
    [Fintype ν] [Nonempty ν] (C : Submodule F (Matrix μ ν F))
    (hk_ge : (Fintype.card ν : ℤ) * ((Fintype.card μ : ℤ) - 1) + 1 ≤ (Module.finrank F C : ℤ))
    {i : ℤ} (hi : i ∈ Set.Icc 1 ⌈(Module.finrank F C : ℚ) / (Fintype.card ν : ℚ)⌉) :
    IsIMRDDelsarteCode C i := by
  have hw : 0 < (Fintype.card ν : ℤ) := by exact_mod_cast Fintype.card_pos (α := ν)
  have hi' : i ∈ Set.Icc 1 ⌈((Module.finrank F C : ℤ) : ℚ) / ((Fintype.card ν : ℤ) : ℚ)⌉ := by
    simpa only [Int.cast_natCast] using hi
  rcases delsarte_imrd_index_arith hw hi' with ⟨ha_mem, ha_mod, ha_div⟩
  have h1 := left_eq_generalized_singleton_of_ge_mul (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) hw (isIntGaloisConnection_delsarte C) (delsarteDRP_zero C)
    (fun _ hl ↦ delsarteDRP_step_le C hl) 1 ⟨le_rfl, by omega⟩ hk_ge _ ha_mem ha_mod
  rw [isIMRDDelsarteCode_iff, and_iff_right hi, h1, ha_div, Int.cast_natCast, Int.cast_natCast]
  ring

/-- Dual lower-bound characterization of $i$-MRD Delsarte matrix codes. -/
theorem isIMRDDelsarteCode_iff_le_dual {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    [Nonempty ν] (C : Submodule F (Matrix μ ν F))
    (hkm : (Module.finrank F C : ℤ) ≤ (Fintype.card ν : ℤ) * ((Fintype.card μ : ℤ) - 1))
    {i : ℤ} (hi : i ∈ Set.Icc 1 ⌈(Module.finrank F C : ℚ) / (Fintype.card ν : ℚ)⌉) :
    IsIMRDDelsarteCode C i ↔
      ⌈(Module.finrank F C : ℚ) / (Fintype.card ν : ℚ)⌉ - i + 2 ≤
        delsarteGMW (delsarteDual C)
          (⌈(Module.finrank F C : ℚ) / (Fintype.card ν : ℚ)⌉ * (Fintype.card ν : ℤ) -
            (Module.finrank F C : ℤ) + 1) := by
  have h1 := (delsarte_imrd_duality_pair (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by exact_mod_cast Fintype.card_pos (α := ν)) hkm (isIntGaloisConnection_delsarte C)
    (delsarteDRP_zero C) (fun _ hl ↦ delsarteDRP_step_le C hl)
    (isIntGaloisConnection_delsarteGMW_dualProfile C)
    (by simpa only [Int.cast_natCast] using hi)).1
  simp only [Int.cast_natCast] at h1; rw [isIMRDDelsarteCode_iff, and_iff_right hi]; exact h1

/-- Dual weight equality characterizing the least index at which a Delsarte code is $i$-MRD. -/
theorem delsarteGMW_dual_eq_iff_isLeast_isIMRDDelsarteCode {F μ ν : Type*} [Field F] [Fintype μ]
    [Fintype ν] [Nonempty ν] (C : Submodule F (Matrix μ ν F))
    (hkm : (Module.finrank F C : ℤ) ≤ (Fintype.card ν : ℤ) * ((Fintype.card μ : ℤ) - 1))
    {i : ℤ} (hi : i ∈ Set.Icc 1 ⌈(Module.finrank F C : ℚ) / (Fintype.card ν : ℚ)⌉) :
    delsarteGMW (delsarteDual C)
        (⌈(Module.finrank F C : ℚ) / (Fintype.card ν : ℚ)⌉ * (Fintype.card ν : ℤ) -
          (Module.finrank F C : ℤ) + 1) =
        ⌈(Module.finrank F C : ℚ) / (Fintype.card ν : ℚ)⌉ - i + 2 ↔
      IsIMRDDelsarteCode C i ∧ IsLeast {j ∈ Set.Icc 1
        ⌈(Module.finrank F C : ℚ) / (Fintype.card ν : ℚ)⌉ | IsIMRDDelsarteCode C j} i := by
  have h2 := (delsarte_imrd_duality_pair (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by exact_mod_cast Fintype.card_pos (α := ν)) hkm (isIntGaloisConnection_delsarte C)
    (delsarteDRP_zero C) (fun _ hl ↦ delsarteDRP_step_le C hl)
    (isIntGaloisConnection_delsarteGMW_dualProfile C)
    (by simpa only [Int.cast_natCast] using hi)).2
  simpa only [Int.cast_natCast, isIMRDDelsarteCode_iff] using h2

end IndexedExtremalDuality

/-! ### MDS and MRD discrepancy invariance -/
section DiscrepancyInvariance

/-- The $\mathbf{P}$-MDS discrepancy of a poset code $C \subseteq F^{\Omega}$. -/
noncomputable def posetMDSDiscrepancy {F Ω : Type*} [Field F] [PartialOrder Ω] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) : ℤ :=
  sSup {s ∈ Set.Icc 0 (Module.finrank F C : ℤ) |
    gpwMap C s ≤ (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ)}
theorem posetMDSDiscrepancy_def {F Ω : Type*} [Field F] [PartialOrder Ω] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) : posetMDSDiscrepancy C = sSup {s ∈ Set.Icc 0
      (Module.finrank F C : ℤ) | gpwMap C s ≤ (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ)} :=
  by rfl

/-- `posetMDSDiscrepancy C` achieves the maximum defining the $\mathbf{P}$-MDS discrepancy. -/
theorem isGreatest_posetMDSDiscrepancy {F Ω : Type*} [Field F] [PartialOrder Ω] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) :
    IsGreatest {s ∈ Set.Icc 0 (Module.finrank F C : ℤ) |
      gpwMap C s ≤ (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ)} (posetMDSDiscrepancy C) := by
  simpa [posetMDSDiscrepancy_def] using discrepancy_isGreatest (w := 1) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) zero_lt_one (isIntGaloisConnection_gpw_posetProfile C)
    (posetProfileMap_zero C) (fun _ hl ↦ posetProfileMap_step_le C hl)

/-- Pointwise discrepancy duality for poset codes on
$[1, \min(\dim_F C, |\Omega| - \dim_F C)]$. -/
theorem gpwMap_dual_le_iff_le_sub {F Ω : Type*} [Field F] [PartialOrder Ω] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) {s : ℤ} (hs : s ∈ Set.Icc 1 (min (Module.finrank F C : ℤ)
      ((Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ)))) :
    gpwMap (Ω := Ωᵒᵈ) (Submodule.euclideanDual C) s ≤ (Module.finrank F C : ℤ) ↔
      gpwMap C s ≤ (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ) := by
  simpa using dual_le_div_iff_left_le_sub_div (w := 1) (Int.natCast_nonneg _) zero_lt_one
    (isIntGaloisConnection_gpw_posetProfile C) (isIntGaloisConnection_gpw_dualProfile C)
    (one_dvd _) s (by simpa using hs)

/-- Dual invariance of $\mathbf{P}$-MDS discrepancy for nontrivial proper poset codes. -/
theorem posetMDSDiscrepancy_eq_euclideanDual {F Ω : Type*} [Field F] [PartialOrder Ω] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) (hk1 : 1 ≤ Module.finrank F C)
    (hkm : Module.finrank F C ≤ Fintype.card Ω - 1) :
    posetMDSDiscrepancy C = posetMDSDiscrepancy (Ω := Ωᵒᵈ) (Submodule.euclideanDual C) := by
  have hdim : (Module.finrank F C : ℤ) + (Module.finrank F
      (Submodule.euclideanDual C : TauCeti.LinearCode F Ωᵒᵈ) : ℤ) = 1 * (Fintype.card Ω : ℤ) := by
    rw [one_mul]; exact_mod_cast Submodule.finrank_add_finrank_euclideanDual C
  have h1 := discrepancy_eq_dual (w := 1) (by exact_mod_cast hk1) (Int.natCast_nonneg _)
    zero_lt_one (by omega) hdim (one_dvd _) (isIntGaloisConnection_gpw_posetProfile C)
    (posetProfileMap_zero C) (fun _ hl ↦ posetProfileMap_step_le C hl)
    (isIntGaloisConnection_gpw_dualProfile C)
  simp only [Int.ediv_one] at h1
  simpa only [posetMDSDiscrepancy_def, show Fintype.card Ωᵒᵈ = Fintype.card Ω from rfl] using h1

/-- Classical MDS discrepancy of a linear code $C \subseteq F^{\Omega}$ in the Hamming metric. -/
noncomputable def hammingMDSDiscrepancy {F Ω : Type*} [Field F] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) : ℤ :=
  sSup {s ∈ Set.Icc 0 (Module.finrank F C : ℤ) |
    ghwMap C s ≤ (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ)}
theorem hammingMDSDiscrepancy_def {F Ω : Type*} [Field F] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) : hammingMDSDiscrepancy C = sSup {s ∈ Set.Icc 0
      (Module.finrank F C : ℤ) | ghwMap C s ≤ (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ)} :=
  by rfl

/-- `hammingMDSDiscrepancy C` achieves the maximum defining the Hamming MDS discrepancy. -/
theorem isGreatest_hammingMDSDiscrepancy {F Ω : Type*} [Field F] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) :
    IsGreatest {s ∈ Set.Icc 0 (Module.finrank F C : ℤ) |
      ghwMap C s ≤ (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ)}
      (hammingMDSDiscrepancy C) := by
  simpa [hammingMDSDiscrepancy_def] using discrepancy_isGreatest (w := 1) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) zero_lt_one (isIntGaloisConnection_ghw_dlp C) (dlpMap_zero C)
    (fun _ hl ↦ dlpMap_step_le C hl)

/-- On an antichain poset, `posetMDSDiscrepancy C` equals `hammingMDSDiscrepancy C`. -/
theorem posetMDSDiscrepancy_eq_hammingMDSDiscrepancy_of_isAntichain {F Ω : Type*} [Field F]
    [PartialOrder Ω] [Fintype Ω] (hanti : ∀ x y : Ω, x ≤ y → x = y)
    (C : TauCeti.LinearCode F Ω) : posetMDSDiscrepancy C = hammingMDSDiscrepancy C := by
  simp only [posetMDSDiscrepancy_def, hammingMDSDiscrepancy_def,
    gpwMap_eq_ghwMap_of_isAntichain hanti C]

/-- Pointwise Hamming discrepancy duality on $[1, \min(\dim_F C, |\Omega| - \dim_F C)]$. -/
theorem ghwMap_dual_le_iff_le_sub {F Ω : Type*} [Field F] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) {s : ℤ} (hs : s ∈ Set.Icc 1 (min (Module.finrank F C : ℤ)
      ((Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ)))) :
    ghwMap (Submodule.euclideanDual C) s ≤ (Module.finrank F C : ℤ) ↔
      ghwMap C s ≤ (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ) := by
  simpa using dual_le_div_iff_left_le_sub_div (w := 1) (Int.natCast_nonneg _) zero_lt_one
    (isIntGaloisConnection_ghw_dlp C) (isIntGaloisConnection_ghw_dualProfile C)
    (one_dvd _) s (by simpa using hs)

/-- Euclidean dual invariance of the Hamming MDS discrepancy for nontrivial proper codes. -/
theorem hammingMDSDiscrepancy_eq_euclideanDual {F Ω : Type*} [Field F] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) (hk1 : 1 ≤ Module.finrank F C)
    (hkm : Module.finrank F C ≤ Fintype.card Ω - 1) :
    hammingMDSDiscrepancy C = hammingMDSDiscrepancy (Submodule.euclideanDual C) := by
  have hdim : (Module.finrank F C : ℤ) + (Module.finrank F (Submodule.euclideanDual C) : ℤ) =
      1 * (Fintype.card Ω : ℤ) := by
    rw [one_mul]; exact_mod_cast Submodule.finrank_add_finrank_euclideanDual C
  simpa only [hammingMDSDiscrepancy_def, Int.ediv_one] using
    discrepancy_eq_dual (w := 1) (by exact_mod_cast hk1) (Int.natCast_nonneg _) zero_lt_one
      (by omega) hdim (one_dvd _) (isIntGaloisConnection_ghw_dlp C) (dlpMap_zero C)
      (fun _ hl ↦ dlpMap_step_le C hl) (isIntGaloisConnection_ghw_dualProfile C)

/-- The MRD discrepancy of a Gabidulin code $C \subseteq E^{\iota}$. -/
noncomputable def gabidulinMRDDiscrepancy (F : Type*) {E ι : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype ι] (C : Submodule E (ι → E)) : ℤ :=
  sSup {s ∈ Set.Icc 0 (Module.finrank E C : ℤ) |
    gabidulinGRW F C s ≤ (Fintype.card ι : ℤ) - (Module.finrank E C : ℤ)}
theorem gabidulinMRDDiscrepancy_def (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] (C : Submodule E (ι → E)) : gabidulinMRDDiscrepancy F C = sSup {s ∈ Set.Icc 0
      (Module.finrank E C : ℤ) |
      gabidulinGRW F C s ≤ (Fintype.card ι : ℤ) - (Module.finrank E C : ℤ)} := by rfl

/-- `gabidulinMRDDiscrepancy F C` achieves the maximum defining the Gabidulin MRD discrepancy. -/
theorem isGreatest_gabidulinMRDDiscrepancy (F : Type*) {E ι : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype ι] (C : Submodule E (ι → E)) :
    IsGreatest {s ∈ Set.Icc 0 (Module.finrank E C : ℤ) |
      gabidulinGRW F C s ≤ (Fintype.card ι : ℤ) - (Module.finrank E C : ℤ)}
      (gabidulinMRDDiscrepancy F C) := by
  simpa [gabidulinMRDDiscrepancy_def] using discrepancy_isGreatest (w := 1) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) zero_lt_one (isIntGaloisConnection_gabidulin F C)
    (gabidulinDIP_zero F C) (fun _ hl ↦ gabidulinDIP_step_le F C hl)

/-- Pointwise Gabidulin discrepancy duality on $[1, \min(\dim_E C, |\iota| - \dim_E C)]$. -/
theorem gabidulinGRW_dual_le_iff_le_sub (F : Type*) {E ι : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype ι] (C : Submodule E (ι → E)) {s : ℤ}
    (hs : s ∈ Set.Icc 1 (min (Module.finrank E C : ℤ)
      ((Fintype.card ι : ℤ) - (Module.finrank E C : ℤ)))) :
    gabidulinGRW F (Submodule.euclideanDual C) s ≤ (Module.finrank E C : ℤ) ↔
      gabidulinGRW F C s ≤ (Fintype.card ι : ℤ) - (Module.finrank E C : ℤ) := by
  simpa using dual_le_div_iff_left_le_sub_div (w := 1) (Int.natCast_nonneg _) zero_lt_one
    (isIntGaloisConnection_gabidulin F C) (isIntGaloisConnection_gabidulinGRW_dualProfile F C)
    (one_dvd _) s (by simpa using hs)

/-- Euclidean dual invariance of the MRD discrepancy for nontrivial proper Gabidulin codes. -/
theorem gabidulinMRDDiscrepancy_eq_euclideanDual (F : Type*) {E ι : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype ι] (C : Submodule E (ι → E)) (hk1 : 1 ≤ Module.finrank E C)
    (hkm : Module.finrank E C ≤ Fintype.card ι - 1) :
    gabidulinMRDDiscrepancy F C = gabidulinMRDDiscrepancy F (Submodule.euclideanDual C) := by
  have hdim : (Module.finrank E C : ℤ) + (Module.finrank E (Submodule.euclideanDual C) : ℤ) =
      1 * (Fintype.card ι : ℤ) := by
    rw [one_mul]; exact_mod_cast Submodule.finrank_add_finrank_euclideanDual C
  simpa only [gabidulinMRDDiscrepancy_def, Int.ediv_one] using
    discrepancy_eq_dual (w := 1) (by exact_mod_cast hk1) (Int.natCast_nonneg _) zero_lt_one
      (by omega) hdim (one_dvd _) (isIntGaloisConnection_gabidulin F C) (gabidulinDIP_zero F C)
      (fun _ hl ↦ gabidulinDIP_step_le F C hl)
      (isIntGaloisConnection_gabidulinGRW_dualProfile F C)

/-- The MRD discrepancy of a Delsarte matrix code $C \subseteq \mathrm{Mat}_{\mu, \nu}(F)$. -/
noncomputable def delsarteMRDDiscrepancy {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) : ℤ :=
  sSup {s ∈ Set.Icc 0 (Module.finrank F C : ℤ) |
    delsarteGMW C s ≤ (Fintype.card μ : ℤ) - (Module.finrank F C : ℤ) / (Fintype.card ν : ℤ)}
theorem delsarteMRDDiscrepancy_def {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) : delsarteMRDDiscrepancy C = sSup {s ∈ Set.Icc 0
      (Module.finrank F C : ℤ) |
      delsarteGMW C s ≤ (Fintype.card μ : ℤ) - (Module.finrank F C : ℤ) / (Fintype.card ν : ℤ)} :=
  by rfl

/-- `delsarteMRDDiscrepancy C` achieves the maximum defining the Delsarte MRD discrepancy. -/
theorem isGreatest_delsarteMRDDiscrepancy {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    [Nonempty ν] (C : Submodule F (Matrix μ ν F)) :
    IsGreatest {s ∈ Set.Icc 0 (Module.finrank F C : ℤ) |
      delsarteGMW C s ≤ (Fintype.card μ : ℤ) - (Module.finrank F C : ℤ) / (Fintype.card ν : ℤ)}
      (delsarteMRDDiscrepancy C) :=
  discrepancy_isGreatest (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by exact_mod_cast Fintype.card_pos (α := ν)) (isIntGaloisConnection_delsarte C)
    (delsarteDRP_zero C) (fun _ hl ↦ delsarteDRP_step_le C hl)

/-- Pointwise Delsarte discrepancy duality when $|\nu| \mid \dim_F(C)$. -/
theorem delsarteGMW_dual_le_iff_le_sub {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    [Nonempty ν] (C : Submodule F (Matrix μ ν F)) (hdvd : Fintype.card ν ∣ Module.finrank F C)
    {s : ℤ} (hs : s ∈ Set.Icc 1 (min (Module.finrank F C : ℤ)
      ((Fintype.card ν : ℤ) * (Fintype.card μ : ℤ) - (Module.finrank F C : ℤ)))) :
    delsarteGMW (delsarteDual C) s ≤ (Module.finrank F C : ℤ) / (Fintype.card ν : ℤ) ↔
      delsarteGMW C s ≤ (Fintype.card μ : ℤ) - (Module.finrank F C : ℤ) / (Fintype.card ν : ℤ) :=
  dual_le_div_iff_left_le_sub_div (Int.natCast_nonneg _)
    (by exact_mod_cast Fintype.card_pos (α := ν)) (isIntGaloisConnection_delsarte C)
    (isIntGaloisConnection_delsarteGMW_dualProfile C) (Int.ofNat_dvd.mpr hdvd) s hs

/-- Trace-orthogonal dual invariance of the Delsarte MRD discrepancy when $|\nu| \mid \dim_F(C)$.
-/
theorem delsarteMRDDiscrepancy_eq_delsarteDual {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) (hk1 : 1 ≤ Module.finrank F C)
    (hkm : Module.finrank F C ≤ Fintype.card μ * Fintype.card ν - 1)
    (hdvd : Fintype.card ν ∣ Module.finrank F C) :
    delsarteMRDDiscrepancy C = delsarteMRDDiscrepancy (delsarteDual C) := by
  rcases delsarte_bounds hk1 hkm with ⟨hw, hkmZ, -, -⟩
  have hdim : (Module.finrank F C : ℤ) + (Module.finrank F (delsarteDual C) : ℤ) =
      (Fintype.card ν : ℤ) * (Fintype.card μ : ℤ) := by
    rw [mul_comm]; exact_mod_cast finrank_add_finrank_delsarteDual C
  simpa only [delsarteMRDDiscrepancy_def] using
    discrepancy_eq_dual (by exact_mod_cast hk1) (Int.natCast_nonneg _) hw hkmZ hdim
      (Int.ofNat_dvd.mpr hdvd) (isIntGaloisConnection_delsarte C) (delsarteDRP_zero C)
      (fun _ hl ↦ delsarteDRP_step_le C hl) (isIntGaloisConnection_delsarteGMW_dualProfile C)

end DiscrepancyInvariance

/-! ### Near-MDS and near-MRD code duality -/
section NearExtremalDuality

/-- A nonzero poset code is near-MDS (NMDS) if $\mathbf{d}_1^{\mathbf{P}}(C) = |\Omega| -
\dim_F(C)$ and $\dim_F(C) \ge 2$ implies $\mathbf{d}_2^{\mathbf{P}}(C) = |\Omega| - \dim_F(C) +
2$. -/
def IsNMDSPosetCode {F Ω : Type*} [Field F] [PartialOrder Ω] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) : Prop :=
  1 ≤ Module.finrank F C ∧ gpwMap C 1 = (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ) ∧
    (2 ≤ Module.finrank F C → gpwMap C 2 = (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ) + 2)
theorem isNMDSPosetCode_def {F Ω : Type*} [Field F] [PartialOrder Ω] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) : IsNMDSPosetCode C = (1 ≤ Module.finrank F C ∧
      gpwMap C 1 = (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ) ∧ (2 ≤ Module.finrank F C →
        gpwMap C 2 = (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ) + 2)) := by rfl
@[simp, grind =] theorem isNMDSPosetCode_iff {F Ω : Type*} [Field F] [PartialOrder Ω] [Fintype Ω]
    {C : TauCeti.LinearCode F Ω} : IsNMDSPosetCode C ↔ 1 ≤ Module.finrank F C ∧
      gpwMap C 1 = (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ) ∧ (2 ≤ Module.finrank F C →
        gpwMap C 2 = (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ) + 2) := Iff.rfl

/-- Characterization of an NMDS $\mathbf{P}$-code via $\mathbf{d}_1^{\mathbf{P}}(C) +
\mathbf{d}_1^{\overline{\mathbf{P}}}(C^{\perp}) = |\Omega|$. -/
theorem isNMDSPosetCode_iff_gpwMap_add_eq {F Ω : Type*} [Field F] [PartialOrder Ω] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) (hk1 : 1 ≤ Module.finrank F C)
    (hkm : Module.finrank F C ≤ Fintype.card Ω - 1) :
    IsNMDSPosetCode C ↔
      gpwMap C 1 + gpwMap (Ω := Ωᵒᵈ) (Submodule.euclideanDual C) 1 = (Fintype.card Ω : ℤ) := by
  rw [isNMDSPosetCode_iff, and_iff_right hk1]
  exact unit_step_nmds_iff hk1 (Int.natCast_nonneg _) (by omega)
    (isIntGaloisConnection_gpw_posetProfile C) (posetProfileMap_zero C)
    (fun _ hl ↦ posetProfileMap_step_le C hl) (isIntGaloisConnection_gpw_dualProfile C)

/-- Euclidean duality invariance of NMDS poset codes. -/
theorem isNMDSPosetCode_iff_euclideanDual {F Ω : Type*} [Field F] [PartialOrder Ω] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) (hk1 : 1 ≤ Module.finrank F C)
    (hkm : Module.finrank F C ≤ Fintype.card Ω - 1) :
    IsNMDSPosetCode C ↔ IsNMDSPosetCode (Ω := Ωᵒᵈ) (Submodule.euclideanDual C) := by
  have hdim := Submodule.finrank_add_finrank_euclideanDual C
  have hk1' : 1 ≤ Module.finrank F (Submodule.euclideanDual C : TauCeti.LinearCode F Ωᵒᵈ) := by
    change 1 ≤ Module.finrank F (Submodule.euclideanDual C); omega
  have hkm' : Module.finrank F (Submodule.euclideanDual C : TauCeti.LinearCode F Ωᵒᵈ) ≤
      Fintype.card Ωᵒᵈ - 1 := by
    change Module.finrank F (Submodule.euclideanDual C) ≤ Fintype.card Ω - 1; omega
  rw [isNMDSPosetCode_iff_gpwMap_add_eq C hk1 hkm,
    isNMDSPosetCode_iff_gpwMap_add_eq (Ω := Ωᵒᵈ) (Submodule.euclideanDual C) hk1' hkm']
  have hdd : gpwMap (Ω := Ωᵒᵈᵒᵈ)
      (Submodule.euclideanDual (Submodule.euclideanDual C : TauCeti.LinearCode F Ωᵒᵈ)) 1 =
      gpwMap C 1 := by
    change gpwMap (Ω := Ω) (Submodule.euclideanDual (Submodule.euclideanDual C)) 1 = gpwMap C 1
    rw [Submodule.euclideanDual_euclideanDual]
  rw [hdd, show Fintype.card Ωᵒᵈ = Fintype.card Ω from rfl, add_comm]

/-- A nonzero linear code is NMDS in the Hamming metric if $\mathbf{d}_1(C) = |\Omega| -
\dim_F(C)$ and $\dim_F(C) \ge 2$ implies $\mathbf{d}_2(C) = |\Omega| - \dim_F(C) + 2$. -/
def IsNMDSHammingCode {F Ω : Type*} [Field F] [Fintype Ω] (C : TauCeti.LinearCode F Ω) : Prop :=
  1 ≤ Module.finrank F C ∧ ghwMap C 1 = (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ) ∧
    (2 ≤ Module.finrank F C → ghwMap C 2 = (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ) + 2)
theorem isNMDSHammingCode_def {F Ω : Type*} [Field F] [Fintype Ω] (C : TauCeti.LinearCode F Ω) :
    IsNMDSHammingCode C = (1 ≤ Module.finrank F C ∧
      ghwMap C 1 = (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ) ∧ (2 ≤ Module.finrank F C →
        ghwMap C 2 = (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ) + 2)) := by rfl
@[simp, grind =] theorem isNMDSHammingCode_iff {F Ω : Type*} [Field F] [Fintype Ω]
    {C : TauCeti.LinearCode F Ω} : IsNMDSHammingCode C ↔ 1 ≤ Module.finrank F C ∧
      ghwMap C 1 = (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ) ∧ (2 ≤ Module.finrank F C →
        ghwMap C 2 = (Fintype.card Ω : ℤ) - (Module.finrank F C : ℤ) + 2) := Iff.rfl

/-- On an antichain poset, `IsNMDSPosetCode C` coincides with `IsNMDSHammingCode C`. -/
theorem isNMDSPosetCode_iff_isNMDSHammingCode_of_isAntichain {F Ω : Type*} [Field F]
    [PartialOrder Ω] [Fintype Ω] (hanti : ∀ x y : Ω, x ≤ y → x = y)
    (C : TauCeti.LinearCode F Ω) : IsNMDSPosetCode C ↔ IsNMDSHammingCode C := by
  rw [isNMDSPosetCode_iff, isNMDSHammingCode_iff, gpwMap_eq_ghwMap_of_isAntichain hanti C 1,
    gpwMap_eq_ghwMap_of_isAntichain hanti C 2]

/-- Characterization of an NMDS Hamming code via $\mathbf{d}_1(C) + \mathbf{d}_1(C^{\perp}) =
|\Omega|$. -/
theorem isNMDSHammingCode_iff_ghwMap_add_eq {F Ω : Type*} [Field F] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) (hk1 : 1 ≤ Module.finrank F C)
    (hkm : Module.finrank F C ≤ Fintype.card Ω - 1) :
    IsNMDSHammingCode C ↔
      ghwMap C 1 + ghwMap (Submodule.euclideanDual C) 1 = (Fintype.card Ω : ℤ) := by
  rw [isNMDSHammingCode_iff, and_iff_right hk1]
  exact unit_step_nmds_iff hk1 (Int.natCast_nonneg _) (by omega)
    (isIntGaloisConnection_ghw_dlp C) (dlpMap_zero C) (fun _ hl ↦ dlpMap_step_le C hl)
    (isIntGaloisConnection_ghw_dualProfile C)

/-- Euclidean duality invariance of NMDS Hamming codes. -/
theorem isNMDSHammingCode_iff_euclideanDual {F Ω : Type*} [Field F] [Fintype Ω]
    (C : TauCeti.LinearCode F Ω) (hk1 : 1 ≤ Module.finrank F C)
    (hkm : Module.finrank F C ≤ Fintype.card Ω - 1) :
    IsNMDSHammingCode C ↔ IsNMDSHammingCode (Submodule.euclideanDual C) := by
  have hdim := Submodule.finrank_add_finrank_euclideanDual C
  rw [isNMDSHammingCode_iff_ghwMap_add_eq C hk1 hkm,
    isNMDSHammingCode_iff_ghwMap_add_eq (Submodule.euclideanDual C) (by omega) (by omega),
    Submodule.euclideanDual_euclideanDual, add_comm]

/-- A nonzero Gabidulin code is near-MRD (NMRD) over $E / F$ if $\mathbf{d}_1^G(C) = |\iota| -
\dim_E(C)$ and $\dim_E(C) \ge 2$ implies $\mathbf{d}_2^G(C) = |\iota| - \dim_E(C) + 2$. -/
def IsNMRDGabidulinCode (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E] [Fintype ι]
    (C : Submodule E (ι → E)) : Prop :=
  1 ≤ Module.finrank E C ∧ gabidulinGRW F C 1 = (Fintype.card ι : ℤ) - (Module.finrank E C : ℤ) ∧
    (2 ≤ Module.finrank E C →
      gabidulinGRW F C 2 = (Fintype.card ι : ℤ) - (Module.finrank E C : ℤ) + 2)
theorem isNMRDGabidulinCode_def (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] (C : Submodule E (ι → E)) : IsNMRDGabidulinCode F C = (1 ≤ Module.finrank E C ∧
      gabidulinGRW F C 1 = (Fintype.card ι : ℤ) - (Module.finrank E C : ℤ) ∧
      (2 ≤ Module.finrank E C →
        gabidulinGRW F C 2 = (Fintype.card ι : ℤ) - (Module.finrank E C : ℤ) + 2)) := by rfl
@[simp, grind =] theorem isNMRDGabidulinCode_iff {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] {C : Submodule E (ι → E)} : IsNMRDGabidulinCode F C ↔ 1 ≤ Module.finrank E C ∧
      gabidulinGRW F C 1 = (Fintype.card ι : ℤ) - (Module.finrank E C : ℤ) ∧
      (2 ≤ Module.finrank E C →
        gabidulinGRW F C 2 = (Fintype.card ι : ℤ) - (Module.finrank E C : ℤ) + 2) := Iff.rfl

/-- Characterization of an NMRD Gabidulin code via
$\mathbf{d}_1^G(C) + \mathbf{d}_1^G(C^{\perp}) = |\iota|$. -/
theorem isNMRDGabidulinCode_iff_gabidulinGRW_add_eq (F : Type*) {E ι : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype ι] (C : Submodule E (ι → E)) (hk1 : 1 ≤ Module.finrank E C)
    (hkm : Module.finrank E C ≤ Fintype.card ι - 1) :
    IsNMRDGabidulinCode F C ↔
      gabidulinGRW F C 1 + gabidulinGRW F (Submodule.euclideanDual C) 1 =
        (Fintype.card ι : ℤ) := by
  rw [isNMRDGabidulinCode_iff, and_iff_right hk1]
  exact unit_step_nmds_iff hk1 (Int.natCast_nonneg _) (by omega)
    (isIntGaloisConnection_gabidulin F C) (gabidulinDIP_zero F C)
    (fun _ hl ↦ gabidulinDIP_step_le F C hl) (isIntGaloisConnection_gabidulinGRW_dualProfile F C)

/-- Euclidean duality invariance of NMRD Gabidulin codes. -/
theorem isNMRDGabidulinCode_iff_euclideanDual (F : Type*) {E ι : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype ι] (C : Submodule E (ι → E)) (hk1 : 1 ≤ Module.finrank E C)
    (hkm : Module.finrank E C ≤ Fintype.card ι - 1) :
    IsNMRDGabidulinCode F C ↔ IsNMRDGabidulinCode F (Submodule.euclideanDual C) := by
  have hdim := Submodule.finrank_add_finrank_euclideanDual C
  rw [isNMRDGabidulinCode_iff_gabidulinGRW_add_eq F C hk1 hkm,
    isNMRDGabidulinCode_iff_gabidulinGRW_add_eq F (Submodule.euclideanDual C)
      (by omega) (by omega),
    Submodule.euclideanDual_euclideanDual, add_comm]

/-- A nonzero Delsarte code is near-MRD (NMRD) if $\dim_F(C) = |\nu|(|\mu| - \mathbf{d}_1^M(C))$
and $\dim_F(C) \ge 2|\nu|$ implies $\mathbf{d}_{|\nu| + 1}^M(C) = \mathbf{d}_1^M(C) + 2$. -/
def IsNMRDDelsarteCode {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) : Prop :=
  1 ≤ Module.finrank F C ∧
    (Module.finrank F C : ℤ) = (Fintype.card ν : ℤ) * ((Fintype.card μ : ℤ) - delsarteGMW C 1) ∧
    (2 * Fintype.card ν ≤ Module.finrank F C →
      delsarteGMW C ((Fintype.card ν : ℤ) + 1) = delsarteGMW C 1 + 2)
theorem isNMRDDelsarteCode_def {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) : IsNMRDDelsarteCode C = (1 ≤ Module.finrank F C ∧
      (Module.finrank F C : ℤ) = (Fintype.card ν : ℤ) * ((Fintype.card μ : ℤ) - delsarteGMW C 1) ∧
      (2 * Fintype.card ν ≤ Module.finrank F C →
        delsarteGMW C ((Fintype.card ν : ℤ) + 1) = delsarteGMW C 1 + 2)) := by rfl
@[simp, grind =] theorem isNMRDDelsarteCode_iff {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    {C : Submodule F (Matrix μ ν F)} : IsNMRDDelsarteCode C ↔ 1 ≤ Module.finrank F C ∧
      (Module.finrank F C : ℤ) = (Fintype.card ν : ℤ) * ((Fintype.card μ : ℤ) - delsarteGMW C 1) ∧
      (2 * Fintype.card ν ≤ Module.finrank F C →
        delsarteGMW C ((Fintype.card ν : ℤ) + 1) = delsarteGMW C 1 + 2) := Iff.rfl

/-- Characterization of an NMRD Delsarte matrix code via $|\nu| \mid \dim_F(C)$ and
$\mathbf{d}_1^M(C) + \mathbf{d}_1^M(C^{\perp}) = |\mu|$. -/
theorem isNMRDDelsarteCode_iff_dvd_and_add_eq {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) (hk1 : 1 ≤ Module.finrank F C)
    (hkm : Module.finrank F C ≤ Fintype.card μ * Fintype.card ν - 1) :
    IsNMRDDelsarteCode C ↔ Fintype.card ν ∣ Module.finrank F C ∧
      delsarteGMW C 1 + delsarteGMW (delsarteDual C) 1 = (Fintype.card μ : ℤ) := by
  rcases delsarte_bounds hk1 hkm with ⟨hw, hkmZ, -, -⟩
  have hiff := dvd_and_apply_one_add_dual_one_eq_iff (by exact_mod_cast hk1)
    (Int.natCast_nonneg _) hw hkmZ (isIntGaloisConnection_delsarte C) (delsarteDRP_zero C)
    (fun _ hl ↦ delsarteDRP_step_le C hl) (isIntGaloisConnection_delsarteGMW_dualProfile C)
  rw [isNMRDDelsarteCode_iff]
  refine ⟨fun ⟨_, hkeq, hd2⟩ ↦ ?_, fun ⟨hdvd, hsum⟩ ↦ ?_⟩
  · have hp := hiff.mpr ⟨hkeq, fun hd_le ↦ hd2 (by
      have := Int.mul_le_mul_of_nonneg_left (by omega : 2 ≤ (Fintype.card μ : ℤ) -
        delsarteGMW C 1) (by omega : 0 ≤ (Fintype.card ν : ℤ))
      have hZ : ((2 * Fintype.card ν : ℕ) : ℤ) ≤ (Module.finrank F C : ℤ) := by
        push_cast; linarith
      exact_mod_cast hZ)⟩
    exact ⟨Int.ofNat_dvd.mp hp.1, hp.2⟩
  · rcases hiff.mp ⟨Int.ofNat_dvd.mpr hdvd, hsum⟩ with ⟨hkeq, hd2⟩
    refine ⟨hk1, hkeq, fun hk2 ↦ hd2 ?_⟩
    have hZ : (2 : ℤ) * (Fintype.card ν : ℤ) ≤ (Module.finrank F C : ℤ) := by exact_mod_cast hk2
    have := le_of_mul_le_mul_left (by linarith : (Fintype.card ν : ℤ) * 2 ≤
      (Fintype.card ν : ℤ) * ((Fintype.card μ : ℤ) - delsarteGMW C 1)) hw; omega

/-- When $|\nu| \mid \dim_F(C)$, a nontrivial proper Delsarte matrix code is NMRD iff
$\mathbf{d}_1^M(C) + \mathbf{d}_1^M(C^{\perp}) = |\mu|$. -/
theorem isNMRDDelsarteCode_iff_delsarteGMW_add_eq {F μ ν : Type*} [Field F] [Fintype μ]
    [Fintype ν] (C : Submodule F (Matrix μ ν F)) (hk1 : 1 ≤ Module.finrank F C)
    (hkm : Module.finrank F C ≤ Fintype.card μ * Fintype.card ν - 1)
    (hdvd : Fintype.card ν ∣ Module.finrank F C) :
    IsNMRDDelsarteCode C ↔
      delsarteGMW C 1 + delsarteGMW (delsarteDual C) 1 = (Fintype.card μ : ℤ) := by
  rw [isNMRDDelsarteCode_iff_dvd_and_add_eq C hk1 hkm, and_iff_right hdvd]

/-- Trace-orthogonal duality invariance of NMRD Delsarte matrix codes. -/
theorem isNMRDDelsarteCode_iff_delsarteDual {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) (hk1 : 1 ≤ Module.finrank F C)
    (hkm : Module.finrank F C ≤ Fintype.card μ * Fintype.card ν - 1) :
    IsNMRDDelsarteCode C ↔ IsNMRDDelsarteCode (delsarteDual C) := by
  rcases delsarte_bounds hk1 hkm with ⟨-, -, hk1', hkm'⟩
  have hdim := finrank_add_finrank_delsarteDual C
  have hdvd_iff : Fintype.card ν ∣ Module.finrank F C ↔
      Fintype.card ν ∣ Module.finrank F (delsarteDual C) :=
    ⟨fun h ↦ (Nat.dvd_add_right h).mp (hdim ▸ dvd_mul_left _ _),
      fun h ↦ (Nat.dvd_add_left h).mp (hdim ▸ dvd_mul_left _ _)⟩
  rw [isNMRDDelsarteCode_iff_dvd_and_add_eq C hk1 hkm,
    isNMRDDelsarteCode_iff_dvd_and_add_eq (delsarteDual C) hk1' hkm',
    delsarteDual_delsarteDual, hdvd_iff, add_comm]

/-- Two-pair classification of $(\mathbf{d}_1^M(C), \mathbf{d}_1^M(C^{\perp}))$ when
$\mathbf{d}_1^M(C) + \mathbf{d}_1^M(C^{\perp}) = |\mu|$. -/
theorem delsarteGMW_one_dual_one_eq_pair {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) (hk1 : 1 ≤ Module.finrank F C)
    (hkm : Module.finrank F C ≤ Fintype.card μ * Fintype.card ν - 1)
    (hsum : delsarteGMW C 1 + delsarteGMW (delsarteDual C) 1 = (Fintype.card μ : ℤ)) :
    (delsarteGMW C 1 =
        (Fintype.card μ : ℤ) - ⌈(Module.finrank F C : ℚ) / (Fintype.card ν : ℚ)⌉ ∧
      delsarteGMW (delsarteDual C) 1 = ⌈(Module.finrank F C : ℚ) / (Fintype.card ν : ℚ)⌉) ∨
    (delsarteGMW C 1 =
        (Fintype.card μ : ℤ) - (Module.finrank F C : ℤ) / (Fintype.card ν : ℤ) ∧
      delsarteGMW (delsarteDual C) 1 = (Module.finrank F C : ℤ) / (Fintype.card ν : ℤ)) := by
  rcases delsarte_bounds hk1 hkm with ⟨hw, hkmZ, -, -⟩
  simpa only [Int.cast_natCast] using apply_one_dual_one_eq_pair (by exact_mod_cast hk1)
    (Int.natCast_nonneg _) hw hkmZ (isIntGaloisConnection_delsarte C) (delsarteDRP_zero C)
    (fun _ hl ↦ delsarteDRP_step_le C hl) (isIntGaloisConnection_delsarteGMW_dualProfile C) hsum

end NearExtremalDuality

/-! ### Dually quasi-MRD Delsarte matrix codes -/
section DuallyQMRDDelsarteCodes

/-- A Delsarte matrix code is dually quasi-MRD (dually QMRD) if $|\nu| \nmid \dim_F(C)$,
$\mathbf{d}_1^M(C) = |\mu| - \lceil \dim_F(C) / |\nu| \rceil + 1$, and
$\mathbf{d}_1^M(C^{\perp}) = \lceil \dim_F(C) / |\nu| \rceil$. -/
def IsDuallyQMRDDelsarteCode {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) : Prop :=
  ¬ (Fintype.card ν ∣ Module.finrank F C) ∧
    delsarteGMW C 1 =
      (Fintype.card μ : ℤ) - ⌈(Module.finrank F C : ℚ) / (Fintype.card ν : ℚ)⌉ + 1 ∧
    delsarteGMW (delsarteDual C) 1 = ⌈(Module.finrank F C : ℚ) / (Fintype.card ν : ℚ)⌉
theorem isDuallyQMRDDelsarteCode_def {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) : IsDuallyQMRDDelsarteCode C = (¬ (Fintype.card ν ∣
      Module.finrank F C) ∧ delsarteGMW C 1 = (Fintype.card μ : ℤ) -
      ⌈(Module.finrank F C : ℚ) / (Fintype.card ν : ℚ)⌉ + 1 ∧ delsarteGMW (delsarteDual C) 1 =
      ⌈(Module.finrank F C : ℚ) / (Fintype.card ν : ℚ)⌉) := by rfl
@[simp, grind =] theorem isDuallyQMRDDelsarteCode_iff {F μ ν : Type*} [Field F] [Fintype μ]
    [Fintype ν] {C : Submodule F (Matrix μ ν F)} : IsDuallyQMRDDelsarteCode C ↔
      ¬ (Fintype.card ν ∣ Module.finrank F C) ∧ delsarteGMW C 1 = (Fintype.card μ : ℤ) -
      ⌈(Module.finrank F C : ℚ) / (Fintype.card ν : ℚ)⌉ + 1 ∧ delsarteGMW (delsarteDual C) 1 =
      ⌈(Module.finrank F C : ℚ) / (Fintype.card ν : ℚ)⌉ := Iff.rfl

/-- Characterization of a dually QMRD Delsarte matrix code via $\mathbf{d}_1^M(C) +
\mathbf{d}_1^M(C^{\perp}) = |\mu| + 1$. -/
theorem isDuallyQMRDDelsarteCode_iff_add_eq {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) (hk1 : 1 ≤ Module.finrank F C)
    (hkm : Module.finrank F C ≤ Fintype.card μ * Fintype.card ν - 1) :
    IsDuallyQMRDDelsarteCode C ↔
      delsarteGMW C 1 + delsarteGMW (delsarteDual C) 1 = (Fintype.card μ : ℤ) + 1 := by
  rcases delsarte_bounds hk1 hkm with ⟨hw, hkmZ, -, -⟩
  have hiff := (apply_one_add_dual_one_eq_add_one_iff (by exact_mod_cast hk1)
    (Int.natCast_nonneg _) hw hkmZ (isIntGaloisConnection_delsarte C) (delsarteDRP_zero C)
    (fun _ hl ↦ delsarteDRP_step_le C hl)
    (isIntGaloisConnection_delsarteGMW_dualProfile C)).1.symm
  simpa only [isDuallyQMRDDelsarteCode_iff, Int.ofNat_dvd, Int.cast_natCast] using hiff

/-- Trace-orthogonal duality invariance of dually QMRD Delsarte matrix codes. -/
theorem isDuallyQMRDDelsarteCode_iff_delsarteDual {F μ ν : Type*} [Field F] [Fintype μ]
    [Fintype ν] (C : Submodule F (Matrix μ ν F)) (hk1 : 1 ≤ Module.finrank F C)
    (hkm : Module.finrank F C ≤ Fintype.card μ * Fintype.card ν - 1) :
    IsDuallyQMRDDelsarteCode C ↔ IsDuallyQMRDDelsarteCode (delsarteDual C) := by
  rcases delsarte_bounds hk1 hkm with ⟨-, -, hk1', hkm'⟩
  rw [isDuallyQMRDDelsarteCode_iff_add_eq C hk1 hkm,
    isDuallyQMRDDelsarteCode_iff_add_eq (delsarteDual C) hk1' hkm',
    delsarteDual_delsarteDual, add_comm]

/-- A nontrivial proper Delsarte code is MRD or dually QMRD iff $\mathbf{d}_1^M(C) +
\mathbf{d}_1^M(C^{\perp}) \ge |\mu| + 1$. -/
theorem isMRDDelsarteCode_or_isDuallyQMRDDelsarteCode_iff_add_ge {F μ ν : Type*} [Field F]
    [Fintype μ] [Fintype ν] (C : Submodule F (Matrix μ ν F)) (hk1 : 1 ≤ Module.finrank F C)
    (hkm : Module.finrank F C ≤ Fintype.card μ * Fintype.card ν - 1) :
    IsMRDDelsarteCode C ∨ IsDuallyQMRDDelsarteCode C ↔
      (Fintype.card μ : ℤ) + 1 ≤ delsarteGMW C 1 + delsarteGMW (delsarteDual C) 1 := by
  have hle := delsarteGMW_one_add_dual_le C hk1 hkm
  rw [isMRDDelsarteCode_iff_delsarteGMW_add_eq C hk1 hkm,
    isDuallyQMRDDelsarteCode_iff_add_eq C hk1 hkm]; omega

/-- Generalized matrix weights for MRD or dually QMRD Delsarte codes on $[1, \dim_F(C)]$. -/
theorem delsarteGMW_eq_of_isMRD_or_isDuallyQMRD {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    {C : Submodule F (Matrix μ ν F)} (hC : IsMRDDelsarteCode C ∨ IsDuallyQMRDDelsarteCode C)
    {a : ℤ} (ha : a ∈ Set.Icc 1 (Module.finrank F C : ℤ)) :
    delsarteGMW C a =
      (Fintype.card μ : ℤ) - ((Module.finrank F C : ℤ) - a) / (Fintype.card ν : ℤ) := by
  rcases hC with hmrd | ⟨hndvd, hd1, he1⟩
  · rcases dvd_and_delsarteGMW_one_eq_of_isMRDDelsarteCode hmrd with ⟨hdvd, _⟩
    have hw := card_matrix_col_pos hmrd.1; rw [delsarteGMW_eq_of_isMRDDelsarteCode hmrd ha]
    have hwk : (Fintype.card ν : ℤ) * ((Module.finrank F C : ℤ) / (Fintype.card ν : ℤ)) =
        (Module.finrank F C : ℤ) := Int.mul_ediv_cancel' (Int.ofNat_dvd.mpr hdvd)
    have hsub := sub_div_eq_add_sub_one_div
      ((Module.finrank F C : ℤ) / (Fintype.card ν : ℤ)) a (Fintype.card ν : ℤ) hw
    rw [hwk, ← ceil_div_eq_add_sub_one_div a hw, Int.cast_natCast] at hsub; omega
  · have hk1 : 1 ≤ Module.finrank F C := Nat.pos_of_ne_zero fun h0 ↦ hndvd (h0 ▸ dvd_zero _)
    have hdim := finrank_add_finrank_delsarteDual C
    have hne : Module.finrank F C ≠ Fintype.card μ * Fintype.card ν :=
      fun heq ↦ hndvd (heq ▸ dvd_mul_left _ _)
    rcases delsarte_bounds hk1 (by omega) with ⟨hw, hkmZ, -, -⟩
    exact (profile_and_weight_of_add_ge_m_add_one (by exact_mod_cast hk1) (Int.natCast_nonneg _)
      hw hkmZ (isIntGaloisConnection_delsarte C) (delsarteDRP_zero C)
      (fun _ hl ↦ delsarteDRP_step_le C hl) (isIntGaloisConnection_delsarteGMW_dualProfile C)
      (by omega)).2.2.1 a ha

/-- Rational-floor form of generalized matrix weights for MRD or dually QMRD Delsarte codes. -/
theorem delsarteGMW_eq_floor_of_isMRD_or_isDuallyQMRD {F μ ν : Type*} [Field F] [Fintype μ]
    [Fintype ν] {C : Submodule F (Matrix μ ν F)}
    (hC : IsMRDDelsarteCode C ∨ IsDuallyQMRDDelsarteCode C)
    {a : ℤ} (ha : a ∈ Set.Icc 1 (Module.finrank F C : ℤ)) :
    delsarteGMW C a = (Fintype.card μ : ℤ) -
      ⌊(((Module.finrank F C : ℤ) - a : ℤ) : ℚ) / (Fintype.card ν : ℚ)⌋ := by
  have hk1 : 1 ≤ Module.finrank F C :=
    hC.elim (fun h ↦ h.1) (fun h ↦ Nat.pos_of_ne_zero fun h0 ↦ h.1 (h0 ▸ dvd_zero _))
  have hfl := floor_div_eq_div ((Module.finrank F C : ℤ) - a) (card_matrix_col_pos hk1)
  rw [Int.cast_natCast] at hfl; exact hfl ▸ delsarteGMW_eq_of_isMRD_or_isDuallyQMRD hC ha

/-- Explicit primal and dual rank-support profiles and weights for MRD or dually QMRD codes. -/
theorem delsarteDRP_and_dual_eq_of_isMRD_or_isDuallyQMRD {F μ ν : Type*} [Field F] [Fintype μ]
    [Fintype ν] {C : Submodule F (Matrix μ ν F)} (hk1 : 1 ≤ Module.finrank F C)
    (hkm : Module.finrank F C ≤ Fintype.card μ * Fintype.card ν - 1)
    (hC : IsMRDDelsarteCode C ∨ IsDuallyQMRDDelsarteCode C) :
    (∀ t ∈ Set.Icc (delsarteGMW C 1) (Fintype.card μ : ℤ),
      delsarteDRP C t =
        (Module.finrank F C : ℤ) - (Fintype.card ν : ℤ) * ((Fintype.card μ : ℤ) - t)) ∧
    (∀ l ∈ Set.Icc (delsarteGMW (delsarteDual C) 1) (Fintype.card μ : ℤ),
      delsarteDRP (delsarteDual C) l =
        (Fintype.card ν : ℤ) * l - (Module.finrank F C : ℤ)) ∧
    (∀ a ∈ Set.Icc 1 (Module.finrank F C : ℤ),
      delsarteGMW C a =
        (Fintype.card μ : ℤ) - ((Module.finrank F C : ℤ) - a) / (Fintype.card ν : ℤ)) ∧
    (∀ c ∈ Set.Icc 1 ((Fintype.card ν : ℤ) * (Fintype.card μ : ℤ) - (Module.finrank F C : ℤ)),
      delsarteGMW (delsarteDual C) c =
        ⌈((c + (Module.finrank F C : ℤ) : ℤ) : ℚ) / (Fintype.card ν : ℚ)⌉) := by
  rcases delsarte_bounds hk1 hkm with ⟨hw, hkmZ, -, -⟩
  have hsum := (isMRDDelsarteCode_or_isDuallyQMRDDelsarteCode_iff_add_ge C hk1 hkm).mp hC
  rcases profile_and_weight_of_add_ge_m_add_one (by exact_mod_cast hk1) (Int.natCast_nonneg _)
    hw hkmZ (isIntGaloisConnection_delsarte C) (delsarteDRP_zero C)
    (fun _ hl ↦ delsarteDRP_step_le C hl) (isIntGaloisConnection_delsarteGMW_dualProfile C) hsum
    with ⟨hψ, hη, hφ, hτ⟩
  refine ⟨hψ, fun l hl ↦ ?_, hφ, fun c hc ↦ ?_⟩
  · have he1 : 1 ≤ delsarteGMW (delsarteDual C) 1 :=
      one_le_dual_apply_one (Int.natCast_nonneg _) (Int.natCast_nonneg _) hkmZ
        (isIntGaloisConnection_delsarte C) (isIntGaloisConnection_delsarteGMW_dualProfile C)
    have hl1 := hl.1; rw [delsarteDRP_delsarteDual C ⟨by omega, hl.2⟩]; exact hη l hl
  · simpa only [Int.cast_natCast] using hτ c hc

/-- Necessary and sufficient primal weight criterion for a Delsarte code to be MRD or dually
QMRD. -/
theorem isMRDDelsarteCode_or_isDuallyQMRDDelsarteCode_iff {F μ ν : Type*} [Field F] [Fintype μ]
    [Fintype ν] (C : Submodule F (Matrix μ ν F)) (hk1 : 1 ≤ Module.finrank F C)
    (hkm : Module.finrank F C ≤ Fintype.card μ * Fintype.card ν - 1) :
    IsMRDDelsarteCode C ∨ IsDuallyQMRDDelsarteCode C ↔
      (Fintype.card ν : ℤ) * ((Fintype.card μ : ℤ) - delsarteGMW C 1) + 1 ≤
        (Module.finrank F C : ℤ) ∧ (delsarteGMW C 1 ≤ (Fintype.card μ : ℤ) - 1 →
        delsarteGMW C ((Module.finrank F C : ℤ) -
          (Fintype.card ν : ℤ) * ((Fintype.card μ : ℤ) - delsarteGMW C 1) + 1) =
          delsarteGMW C 1 + 1) := by
  rcases delsarte_bounds hk1 hkm with ⟨hw, hkmZ, -, -⟩
  rw [isMRDDelsarteCode_or_isDuallyQMRDDelsarteCode_iff_add_ge C hk1 hkm]
  exact apply_one_add_dual_one_ge_add_one_iff (by exact_mod_cast hk1) (Int.natCast_nonneg _) hw
    hkmZ (isIntGaloisConnection_delsarte C) (delsarteDRP_zero C)
    (fun _ hl ↦ delsarteDRP_step_le C hl) (isIntGaloisConnection_delsarteGMW_dualProfile C)

end DuallyQMRDDelsarteCodes

end Papers.arxiv_2607_02377
