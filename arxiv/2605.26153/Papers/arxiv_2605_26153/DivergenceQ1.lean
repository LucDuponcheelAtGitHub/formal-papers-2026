module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atiratch Laoharenoo, Chanatip
   Sujsuntinukul, "Convergence criteria for Frullani-type integrals involving differences of
   cosines", arXiv:2605.26153 (v2), https://arxiv.org/abs/2605.26153. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_26153.Basic
public import Papers.arxiv_2605_26153.TrigExpansions
public import Papers.arxiv_2605_26153.AbelAndParityQ1

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Lemmas

/-!
# Convergence Classification for `q = 1` and Odd `p` (`Theorem 3.5`)

This module formalizes Section 3.2 of `arXiv:2605.26153v2`:

- **Definition 3.2, Remark 3.3, Lemma 3.4**: The sets `𝓡_{a, b}`, `𝓕_{a, b}`, and `𝓕_b`,
  parity intersection criterion (`fSetAB_inter_nonempty_iff`), downward inclusion
  (`fSetAB_subset_sub_two`), concrete example `𝓕_5`, and maximum `max 𝓕_b = (b - 1) / (b + 1)`.
- **Lemma 3.7 (`l3.7`) & Lemma 3.8 (`l3.8`)**: Equivalence `𝓐_p = 𝓕_p` (`aSet_eq_fSet`),
  frequency-vanishing characterization (`exists_chiFreq_eq_zero_iff`), and complementary
  constancy/non-constancy (`omegaMinus_eq_zero_of_ratio`, `cos_omegaMinus_eq_one_of_ratio`,
  `cos_omegaMinus_other_eq_one_of_ratio`, `not_const_cos_omegaPlus_other`).
- **Theorem 3.5 (`p=1,oddp`)**: For odd `p ≥ 1` and `|α| ≠ |β|`, `𝓘_{p, 1}(α, β)` converges if
  and only if neither `|α / β|` nor `|β / α|` belongs to `𝓕_p`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2605_26153

/-! ### Section 1: The sets `𝓡_{a, b}`, `𝓕_{a, b}`, and `𝓕_b` (`Definition 3.2`, `Lemma 3.4`) -/

/-- **Definition 3.2 (part 1)**: `𝓡_{a, b} = {a - 2k : max(0, a - (b-1)/2) ≤ k ≤ ⌊a/2⌋}`. -/
def rSet (a b : ℕ) : Finset ℕ :=
  (Finset.Icc (a - (b - 1) / 2) (a / 2)).image fun k ↦ a - 2 * k

/-- **Definition 3.2 (part 2)**: `𝓕_{a, b} = {r / s : r ∈ 𝓡_{a, b}, s ∈ {r+1, r+3, ..., b-a}}`. -/
def fSetAB (a b : ℕ) : Finset ℚ :=
  (rSet a b).biUnion fun r ↦
    ((Finset.Icc (r + 1) (b - a)).filter fun s ↦ s % 2 = (r + 1) % 2).image
      fun s : ℕ ↦ (r : ℚ) / (s : ℚ)

/-- **Section 3.2.1**: `𝓕_b = ⋃_{a=0}^{(b-1)/2} 𝓕_{a, b}`. -/
def fSet (b : ℕ) : Finset ℚ :=
  (Finset.Icc 0 ((b - 1) / 2)).biUnion fun a ↦ fSetAB a b

private lemma mem_rSet_iff {a b r : ℕ} :
    r ∈ rSet a b ↔ ∃ k, a - (b - 1) / 2 ≤ k ∧ k ≤ a / 2 ∧ a - 2 * k = r := by
  simp only [rSet, Finset.mem_image, Finset.mem_Icc]
  exact ⟨fun ⟨k, ⟨h1, h2⟩, h3⟩ ↦ ⟨k, h1, h2, h3⟩, fun ⟨k, h1, h2, h3⟩ ↦ ⟨k, ⟨h1, h2⟩, h3⟩⟩

private lemma mem_fSetAB_iff {a b : ℕ} {q : ℚ} :
    q ∈ fSetAB a b ↔ ∃ r ∈ rSet a b, ∃ s, r + 1 ≤ s ∧ s ≤ b - a ∧
      s % 2 = (r + 1) % 2 ∧ (r : ℚ) / (s : ℚ) = q := by
  simp only [fSetAB, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨r, hr, s, ⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨r, hr, s, h1, h2, h3, h4⟩,
    fun ⟨r, hr, s, h1, h2, h3, h4⟩ ↦ ⟨r, hr, s, ⟨⟨h1, h2⟩, h3⟩, h4⟩⟩

private lemma mem_fSet_iff {b : ℕ} {q : ℚ} :
    q ∈ fSet b ↔ ∃ a ≤ (b - 1) / 2, q ∈ fSetAB a b := by
  simp [fSet, Finset.mem_biUnion, Finset.mem_Icc]

/-- **Remark 3.3 (first part)**: `𝓕_{0, p} = {0}` for every positive odd `p`. -/
theorem fSetAB_zero_eq {p : ℕ} (hp : Odd p) : fSetAB 0 p = {0} := by
  rcases hp with ⟨m, rfl⟩
  ext q
  simp only [mem_fSetAB_iff, mem_rSet_iff, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, ⟨k, _, hk2, rfl⟩, _, _, _, _, rfl⟩
    have : k = 0 := by omega
    subst this; simp
  · rintro rfl
    refine ⟨0, ⟨0, by omega, by omega, rfl⟩, 1, by omega, by omega, by omega, by simp⟩

/-- **Remark 3.3 (second part)**: `𝓕_{p - 1, p} = {0}` for every positive odd `p`. -/
theorem fSetAB_pred_eq {p : ℕ} (hp : Odd p) : fSetAB (p - 1) p = {0} := by
  rcases hp with ⟨m, rfl⟩
  ext q; simp only [mem_fSetAB_iff, mem_rSet_iff, Finset.mem_singleton]
  refine ⟨?_, fun hq ↦ hq ▸ ⟨0, ⟨m, by omega, by omega, by omega⟩, 1,
    by omega, by omega, by omega, by simp⟩⟩
  rintro ⟨r, ⟨k, hk1, hk2, rfl⟩, _, _, _, _, rfl⟩
  have hkm : k = m := by omega
  rw [hkm]; simp

/-- Concrete illustration from Section 3.2.1: `𝓕_5 = {0, 1/2, 1/4, 2/3}`. -/
theorem fSet_five_eq : fSet 5 = {0, 1 / 2, 1 / 4, 2 / 3} := by
  ext q
  simp only [mem_fSet_iff, mem_fSetAB_iff, mem_rSet_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, r, ⟨k, hk1, hk2, rfl⟩, s, hs1, hs2, hspar, rfl⟩
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
    · have : k = 0 := by omega
      subst this; left; simp
    · have : k = 0 := by omega
      subst this; rcases (by omega : s = 2 ∨ s = 4) with rfl | rfl
      · right; left; norm_num
      · right; right; left; norm_num
    · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · have : s = 3 := by omega
        subst this; right; right; right; norm_num
      · left; simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by omega, 0, ⟨0, by omega, by omega, rfl⟩, 1, by omega, by omega, by omega, by simp⟩
    · exact ⟨1, by omega, 1, ⟨0, by omega, by omega, rfl⟩, 2,
        by omega, by omega, by omega, by norm_num⟩
    · exact ⟨1, by omega, 1, ⟨0, by omega, by omega, rfl⟩, 4,
        by omega, by omega, by omega, by norm_num⟩
    · exact ⟨2, by omega, 2, ⟨0, by omega, by omega, rfl⟩, 3,
        by omega, by omega, by omega, by norm_num⟩

/-- **Lemma 3.4(a) (`l3.4a`)**: For odd `b` and `u, v < b`,
`𝓕_{u, b} ∩ 𝓕_{v, b} ≠ ∅` if and only if `u` and `v` have the same parity. -/
theorem fSetAB_inter_nonempty_iff {b u v : ℕ} (hb : Odd b) (hu : u < b) (hv : v < b) :
    (fSetAB u b ∩ fSetAB v b).Nonempty ↔ u % 2 = v % 2 := by
  rcases hb with ⟨m, rfl⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq⟩
    rw [Finset.mem_inter, mem_fSetAB_iff, mem_fSetAB_iff] at hq
    rcases hq with ⟨⟨r₁, hr₁, s₁, hs₁_lo, _, hs₁_par, hq₁⟩, ⟨r₂, hr₂, s₂, hs₂_lo, _, hs₂_par, hq₂⟩⟩
    obtain ⟨k₁, _, hk₁_hi, rfl⟩ := mem_rSet_iff.mp hr₁
    obtain ⟨k₂, _, hk₂_hi, rfl⟩ := mem_rSet_iff.mp hr₂
    have heq_q := hq₁.trans hq₂.symm
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))] at heq_q
    have heq_nat : (u - 2 * k₁) * s₂ = (v - 2 * k₂) * s₁ := by exact_mod_cast heq_q
    have hmod := congrArg (· % 2) heq_nat
    rw [Nat.mul_mod, Nat.mul_mod (v - 2 * k₂)] at hmod
    have hr1_par : (u - 2 * k₁) % 2 = u % 2 := by omega
    have hr2_par : (v - 2 * k₂) % 2 = v % 2 := by omega
    have hs1_p : s₁ % 2 = (u + 1) % 2 := by omega
    have hs2_p : s₂ % 2 = (v + 1) % 2 := by omega
    rw [hr1_par, hr2_par, hs1_p, hs2_p] at hmod
    rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1 <;>
      rcases Nat.mod_two_eq_zero_or_one v with hv0 | hv1
    · omega
    · simp [hu0, hv1, Nat.add_mod] at hmod
    · simp [hu1, hv0, Nat.add_mod] at hmod
    · omega
  · intro hpar
    have hmem_even : ∀ a < 2 * m + 1, a % 2 = 0 → (0 : ℚ) ∈ fSetAB a (2 * m + 1) := fun a ha h0 ↦
      mem_fSetAB_iff.2 ⟨0, mem_rSet_iff.2 ⟨a / 2, by omega, by omega, by omega⟩,
        1, by omega, by omega, by omega, by simp⟩
    have hmem_odd : ∀ a < 2 * m + 1, a % 2 = 1 → (1 / 2 : ℚ) ∈ fSetAB a (2 * m + 1) := fun a ha h1 ↦
      mem_fSetAB_iff.2 ⟨1, mem_rSet_iff.2 ⟨a / 2, by omega, by omega, by omega⟩,
        2, by omega, by omega, by omega, by norm_num⟩
    rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1
    · exact ⟨0, Finset.mem_inter.2 ⟨hmem_even u hu hu0, hmem_even v hv (hpar ▸ hu0)⟩⟩
    · exact ⟨1 / 2, Finset.mem_inter.2 ⟨hmem_odd u hu hu1, hmem_odd v hv (hpar ▸ hu1)⟩⟩

/-- **Lemma 3.4(b)**: For odd `b` and `(b + 1)/2 ≤ a ≤ b - 1`, `𝓕_{a, b} ⊆ 𝓕_{a - 2, b}`. -/
theorem fSetAB_subset_sub_two {b a : ℕ} (hb : Odd b) (ha_lo : (b + 1) / 2 ≤ a) (ha_hi : a ≤ b - 1) :
    fSetAB a b ⊆ fSetAB (a - 2) b := by
  rcases hb with ⟨m, rfl⟩
  intro q hq; rw [mem_fSetAB_iff] at hq ⊢
  rcases hq with ⟨r, hr, s, hs_lo, hs_hi, hs_par, rfl⟩
  obtain ⟨k, hk1, hk2, rfl⟩ := mem_rSet_iff.mp hr
  exact ⟨(a - 2) - 2 * (k - 1), mem_rSet_iff.2 ⟨k - 1, by omega, by omega, rfl⟩,
    s, by omega, by omega, by omega, by rw [show (a - 2) - 2 * (k - 1) = a - 2 * k by omega]⟩

private lemma fSetAB_subset_fSet_of_lt (m : ℕ) :
    ∀ d a : ℕ, a < 2 * m + 1 → a - m ≤ d → fSetAB a (2 * m + 1) ⊆ fSet (2 * m + 1)
  | 0, a, ha, hd => fun q hq ↦ mem_fSet_iff.2 ⟨a, by omega, hq⟩
  | d + 1, a, ha, hd => by
    rcases le_or_gt a m with hle | hgt
    · exact fun q hq ↦ mem_fSet_iff.2 ⟨a, by omega, hq⟩
    · exact (fSetAB_subset_sub_two ⟨m, rfl⟩ (by omega) (by omega)).trans
        (fSetAB_subset_fSet_of_lt m d (a - 2) (by omega) (by omega))

/-- **Maximum element of `𝓕_b`** (Section 3.2.1): for every odd `b ≥ 1`,
`max 𝓕_b = (b - 1) / (b + 1)`. -/
theorem max_fSet {b : ℕ} (hb : Odd b) (hb1 : 1 ≤ b) :
    ((b - 1 : ℚ) / (b + 1 : ℚ) ∈ fSet b) ∧
      ∀ q ∈ fSet b, q ≤ (b - 1 : ℚ) / (b + 1 : ℚ) := by
  rcases hb with ⟨m, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [mem_fSet_iff]
    cases m with
    | zero => refine ⟨0, by omega, ?_⟩; rw [fSetAB_zero_eq ⟨0, rfl⟩]; simp
    | succ m =>
      refine ⟨m + 1, by omega, mem_fSetAB_iff.2 ⟨m + 1,
        mem_rSet_iff.2 ⟨0, by omega, by omega, by omega⟩, m + 2, by omega, by omega, by omega, ?_⟩⟩
      push_cast; field_simp; ring
  · intro q hq
    obtain ⟨a, ha, hq_ab⟩ := mem_fSet_iff.mp hq
    obtain ⟨r, hr, s, hs_lo, _, _, rfl⟩ := mem_fSetAB_iff.mp hq_ab
    obtain ⟨k, _, hk2, rfl⟩ := mem_rSet_iff.mp hr
    rw [div_le_div_iff₀ (Nat.cast_pos.2 (by omega))
      (by exact_mod_cast (by omega : 0 < (2 * m + 1) + 1))]
    have hr_le : ((a - 2 * k : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast (by omega : a - 2 * k ≤ m)
    have hs_ge : ((a - 2 * k : ℕ) : ℚ) + 1 ≤ (s : ℚ) := by exact_mod_cast hs_lo
    push_cast; nlinarith

/-! ### Section 2: Characterization of vanishing frequencies (`Lemmas 3.7` and `3.8`) -/

/-- **Lemma 3.7 (part 1)**:
`𝓐_{p, k} = {(k - 2a)/(p - k - 2b) ∈ [0, 1) : 0 ≤ a ≤ ⌊k/2⌋, 0 ≤ b ≤ ⌊(p-k-1)/2⌋}`. -/
def aSetAK (p k : ℕ) : Finset ℚ :=
  (((Finset.Icc 0 (k / 2)) ×ˢ (Finset.Icc 0 ((p - k - 1) / 2))).filter
    (fun ab ↦ k - 2 * ab.1 < p - k - 2 * ab.2)).image
    fun ab ↦ ((k - 2 * ab.1 : ℕ) : ℚ) / ((p - k - 2 * ab.2 : ℕ) : ℚ)

/-- **Lemma 3.7 (part 2)**: `𝓐_p = ⋃_{k=0}^{(p-1)/2} 𝓐_{p, k}`. -/
def aSet (p : ℕ) : Finset ℚ :=
  (Finset.Icc 0 ((p - 1) / 2)).biUnion fun k ↦ aSetAK p k

/-- **Lemma 3.7 (`l3.7`)**: For odd `p ≥ 3`, `𝓐_p = 𝓕_p`. -/
theorem aSet_eq_fSet {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) : aSet p = fSet p := by
  rcases hp with ⟨m, rfl⟩
  ext q
  simp only [aSet, aSetAK, mem_fSet_iff, mem_fSetAB_iff, mem_rSet_iff, Finset.mem_biUnion,
    Finset.mem_Icc, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, ⟨_, hk⟩, ⟨a, b⟩, ⟨⟨⟨_, ha⟩, ⟨_, hb⟩⟩, hlt⟩, rfl⟩
    exact ⟨k, hk, k - 2 * a, ⟨a, by omega, by omega, rfl⟩,
      2 * m + 1 - k - 2 * b, by omega, by omega, by omega, rfl⟩
  · rintro ⟨k, hk, r, ⟨a, ha1, ha2, rfl⟩, s, hs1, hs2, hspar, rfl⟩
    let b : ℕ := (2 * m + 1 - k - s) / 2
    have hb_eq : 2 * m + 1 - k - 2 * b = s := by dsimp [b]; omega
    exact ⟨k, ⟨Nat.zero_le k, hk⟩, (a, b),
      ⟨⟨⟨Nat.zero_le a, ha2⟩, ⟨Nat.zero_le b, by dsimp [b]; omega⟩⟩, by omega⟩, by rw [hb_eq]⟩

/-- **Lemma 3.8 (vanishing frequency)**: When `α / β = (k - 2a) / (p - k - 2b)` with `β ≠ 0`,
`ω⁻_{k, p-k, a, b}(β x, α x) = 0` for all `x ∈ ℝ` (so `cos(ω⁻_{k, p-k, a, b}(β x, α x)) = 1`). -/
theorem omegaMinus_eq_zero_of_ratio {p k a b : ℕ} {α β : ℝ} (hβ : β ≠ 0)
    (hden : p - k - 2 * b ≠ 0)
    (hratio : α / β = ((k - 2 * a : ℕ) : ℝ) / ((p - k - 2 * b : ℕ) : ℝ))
    (ha : 2 * a ≤ k) (hb : 2 * b ≤ p - k) (x : ℝ) :
    omegaMinus k (p - k) a b (β * x) (α * x) = 0 := by
  have hcross : ((k - 2 * a : ℕ) : ℝ) * β = ((p - k - 2 * b : ℕ) : ℝ) * α := by
    have h1 := (div_eq_div_iff hβ (Nat.cast_ne_zero.mpr hden)).mp hratio; linarith
  rw [omegaMinus_def]
  have hc1 : ((k - 2 * a : ℤ) : ℝ) = ((k - 2 * a : ℕ) : ℝ) := by
    exact_mod_cast (Int.ofNat_sub ha).symm
  have hc2 : (((p - k : ℕ) - 2 * b : ℤ) : ℝ) = ((p - k - 2 * b : ℕ) : ℝ) := by
    exact_mod_cast (Int.ofNat_sub hb).symm
  rw [hc1, hc2]
  calc ((k - 2 * a : ℕ) : ℝ) * (β * x) - ((p - k - 2 * b : ℕ) : ℝ) * (α * x)
    _ = (((k - 2 * a : ℕ) : ℝ) * β - ((p - k - 2 * b : ℕ) : ℝ) * α) * x := by ring
    _ = 0 := by rw [hcross, sub_self, zero_mul]

/-- **Lemma 3.8 (vanishing cosine)**: Under the ratio condition of `omegaMinus_eq_zero_of_ratio`,
`cos(ω⁻_{k, p-k, a, b}(β x, α x)) = 1` identically on `ℝ`. -/
theorem cos_omegaMinus_eq_one_of_ratio {p k a b : ℕ} {α β : ℝ} (hβ : β ≠ 0)
    (hden : p - k - 2 * b ≠ 0)
    (hratio : α / β = ((k - 2 * a : ℕ) : ℝ) / ((p - k - 2 * b : ℕ) : ℝ))
    (ha : 2 * a ≤ k) (hb : 2 * b ≤ p - k) (x : ℝ) :
    Real.cos (omegaMinus k (p - k) a b (β * x) (α * x)) = 1 := by
  rw [omegaMinus_eq_zero_of_ratio hβ hden hratio ha hb x, Real.cos_zero]

/-- **Lemma 3.8 (both `ω⁻` cosines equal `1`)**: Under the same hypotheses, the swapped
`ω⁻` cosine `cos(ω⁻_{p-k, k, b, a}(α x, β x))` also equals `1` identically on `ℝ`. -/
theorem cos_omegaMinus_other_eq_one_of_ratio {p k a b : ℕ} {α β : ℝ} (hβ : β ≠ 0)
    (hden : p - k - 2 * b ≠ 0)
    (hratio : α / β = ((k - 2 * a : ℕ) : ℝ) / ((p - k - 2 * b : ℕ) : ℝ))
    (ha : 2 * a ≤ k) (hb : 2 * b ≤ p - k) (x : ℝ) :
    Real.cos (omegaMinus (p - k) k b a (α * x) (β * x)) = 1 := by
  have hneg : omegaMinus (p - k) k b a (α * x) (β * x) =
      -omegaMinus k (p - k) a b (β * x) (α * x) := by
    simp only [omegaMinus_def]; ring
  rw [hneg, omegaMinus_eq_zero_of_ratio hβ hden hratio ha hb x, neg_zero, Real.cos_zero]

private lemma omegaPlus_other_eq_of_ratio {p k a b : ℕ} {α β : ℝ} (hβ : β ≠ 0)
    (hden : p - k - 2 * b ≠ 0)
    (hratio : α / β = ((k - 2 * a : ℕ) : ℝ) / ((p - k - 2 * b : ℕ) : ℝ))
    (ha : 2 * a ≤ k) (hb : 2 * b ≤ p - k) (x : ℝ) :
    omegaPlus (p - k) k b a (α * x) (β * x) = 2 * ((k - 2 * a : ℕ) : ℝ) * β * x := by
  have hcross : ((k - 2 * a : ℕ) : ℝ) * β = ((p - k - 2 * b : ℕ) : ℝ) * α := by
    have h1 := (div_eq_div_iff hβ (Nat.cast_ne_zero.mpr hden)).mp hratio; linarith
  rw [omegaPlus_def]
  have hc1 : (((p - k : ℕ) - 2 * b : ℤ) : ℝ) = ((p - k - 2 * b : ℕ) : ℝ) := by
    exact_mod_cast (Int.ofNat_sub hb).symm
  have hc2 : ((k - 2 * a : ℤ) : ℝ) = ((k - 2 * a : ℕ) : ℝ) := by
    exact_mod_cast (Int.ofNat_sub ha).symm
  rw [hc1, hc2]
  calc ((p - k - 2 * b : ℕ) : ℝ) * (α * x) + ((k - 2 * a : ℕ) : ℝ) * (β * x)
    _ = (((p - k - 2 * b : ℕ) : ℝ) * α + ((k - 2 * a : ℕ) : ℝ) * β) * x := by ring
    _ = 2 * ((k - 2 * a : ℕ) : ℝ) * β * x := by rw [← hcross]; ring

/-- Symmetry of `ω⁺`: `ω⁺_{k, p-k, a, b}(β x, α x) = ω⁺_{p-k, k, b, a}(α x, β x)`. -/
theorem omegaPlus_swap_eq {p k a b : ℕ} (α β x : ℝ) :
    omegaPlus k (p - k) a b (β * x) (α * x) = omegaPlus (p - k) k b a (α * x) (β * x) := by
  simp only [omegaPlus_def]; ring

/-- **Lemma 3.8 (non-vanishing complementary frequency)**: Under the same hypotheses with
`k - 2a ≠ 0`, `ω⁺_{p-k, k, b, a}(α x, β x) = 2(k - 2a)β x ≠ 0` for `x ≠ 0` (so its cosine is not
constant on `ℝ`). -/
theorem omegaPlus_other_ne_zero {p k a b : ℕ} {α β : ℝ} (hβ : β ≠ 0)
    (hnum : k - 2 * a ≠ 0) (hden : p - k - 2 * b ≠ 0)
    (hratio : α / β = ((k - 2 * a : ℕ) : ℝ) / ((p - k - 2 * b : ℕ) : ℝ))
    (ha : 2 * a ≤ k) (hb : 2 * b ≤ p - k) {x : ℝ} (hx : x ≠ 0) :
    omegaPlus (p - k) k b a (α * x) (β * x) ≠ 0 := by
  rw [omegaPlus_other_eq_of_ratio hβ hden hratio ha hb x]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hnum)) hβ) hx

/-- **Lemma 3.8 (non-constancy of complementary `ω⁺` cosine)**: Under the same hypotheses with
`k - 2a ≠ 0`, `x ↦ cos(ω⁺_{p-k, k, b, a}(α x, β x))` is not constant on `ℝ`. -/
theorem not_const_cos_omegaPlus_other {p k a b : ℕ} {α β : ℝ} (hβ : β ≠ 0)
    (hnum : k - 2 * a ≠ 0) (hden : p - k - 2 * b ≠ 0)
    (hratio : α / β = ((k - 2 * a : ℕ) : ℝ) / ((p - k - 2 * b : ℕ) : ℝ))
    (ha : 2 * a ≤ k) (hb : 2 * b ≤ p - k) :
    ¬ ∃ c : ℝ, ∀ x : ℝ, Real.cos (omegaPlus (p - k) k b a (α * x) (β * x)) = c := by
  rintro ⟨c, hc⟩
  have h0 := hc 0
  rw [omegaPlus_other_eq_of_ratio hβ hden hratio ha hb 0, mul_zero, Real.cos_zero] at h0
  let x₁ : ℝ := Real.pi / (2 * ((k - 2 * a : ℕ) : ℝ) * β)
  have hden_ne : 2 * ((k - 2 * a : ℕ) : ℝ) * β ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hnum)) hβ
  have h1 := hc x₁
  rw [omegaPlus_other_eq_of_ratio hβ hden hratio ha hb x₁] at h1
  have hmul : 2 * ((k - 2 * a : ℕ) : ℝ) * β * x₁ = Real.pi := by
    dsimp [x₁]; field_simp
  rw [hmul, Real.cos_pi] at h1
  linarith

/-- **Lemma 3.8 (non-constancy of `ω⁺` cosine)**: Under the same hypotheses with `k - 2a ≠ 0`,
`x ↦ cos(ω⁺_{k, p-k, a, b}(β x, α x))` is not constant on `ℝ`. -/
theorem not_const_cos_omegaPlus {p k a b : ℕ} {α β : ℝ} (hβ : β ≠ 0)
    (hnum : k - 2 * a ≠ 0) (hden : p - k - 2 * b ≠ 0)
    (hratio : α / β = ((k - 2 * a : ℕ) : ℝ) / ((p - k - 2 * b : ℕ) : ℝ))
    (ha : 2 * a ≤ k) (hb : 2 * b ≤ p - k) :
    ¬ ∃ c : ℝ, ∀ x : ℝ, Real.cos (omegaPlus k (p - k) a b (β * x) (α * x)) = c := by
  simpa only [omegaPlus_swap_eq] using
    not_const_cos_omegaPlus_other hβ hnum hden hratio ha hb

/-- Counterexample to the literal statement of Lemma 3.8 (`l3.8`, `main.tex:423–429`,
`arXiv:2605.26153v2`): both `cos(ω⁻_{k, p-k, a, b}(β x, α x))` and
`cos(ω⁻_{p-k, k, b, a}(α x, β x))` equal `1` identically on `ℝ` (neither is non-constant). Shown
at `(p, k, a, b, α, β) = (3, 1, 0, 0, 1, 2)` (odd `k`) and `(5, 2, 0, 0, 2, 3)` (even `k`). -/
theorem omegaMinus_other_eq_zero_counterexample (x : ℝ) :
    Real.cos (omegaMinus 1 (3 - 1) 0 0 (2 * x) (1 * x)) = 1 ∧
      Real.cos (omegaMinus (3 - 1) 1 0 0 (1 * x) (2 * x)) = 1 ∧
      Real.cos (omegaMinus 2 (5 - 2) 0 0 (3 * x) (2 * x)) = 1 ∧
      Real.cos (omegaMinus (5 - 2) 2 0 0 (2 * x) (3 * x)) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : omegaMinus 1 (3 - 1) 0 0 (2 * x) (1 * x) = 0 := by
      rw [omegaMinus_def]; norm_num
    rw [h, Real.cos_zero]
  · have h : omegaMinus (3 - 1) 1 0 0 (1 * x) (2 * x) = 0 := by
      rw [omegaMinus_def]; norm_num
    rw [h, Real.cos_zero]
  · have h : omegaMinus 2 (5 - 2) 0 0 (3 * x) (2 * x) = 0 := by
      rw [omegaMinus_def]; norm_num; ring
    rw [h, Real.cos_zero]
  · have h : omegaMinus (5 - 2) 2 0 0 (2 * x) (3 * x) = 0 := by
      rw [omegaMinus_def]; norm_num; ring
    rw [h, Real.cos_zero]

/-- Boundary case for Lemma 3.8 (`main.tex:439`): when `k - 2a = 0` (e.g. `(p, k, a, b, α, β) =
(3, 0, 0, 0, 0, 1)`), the complementary cosine `cos(ω⁺_{p-k, k, b, a}(α x, β x))` also equals `1`
identically on `ℝ`, explaining the `k - 2a ≠ 0` hypothesis in `omegaPlus_other_ne_zero`. -/
theorem omegaPlus_other_eq_zero_counterexample (x : ℝ) :
    Real.cos (omegaPlus (3 - 0) 0 0 0 (0 * x) (1 * x)) = 1 := by
  have h : omegaPlus (3 - 0) 0 0 0 (0 * x) (1 * x) = 0 := by
    rw [omegaPlus_def]; norm_num
  rw [h, Real.cos_zero]

private lemma zero_mem_fSet {b : ℕ} (hb : Odd b) : (0 : ℚ) ∈ fSet b := by
  rw [mem_fSet_iff]; refine ⟨0, Nat.zero_le _, ?_⟩; rw [fSetAB_zero_eq hb]; simp

private lemma abs_sub_two_mul_eq_nat {n j : ℕ} (hj : j ≤ n) :
    ∃ a ≤ n / 2, |((n - 2 * j : ℤ) : ℝ)| = ((n - 2 * a : ℕ) : ℝ) := by
  refine ⟨min j (n - j), by omega, ?_⟩
  rcases le_total (2 * j) n with hle | hgt
  · rw [show min j (n - j) = j by omega]
    have hsub : ((n : ℤ) - 2 * (j : ℤ)) = ((n - 2 * j : ℕ) : ℤ) := by omega
    rw [hsub, Int.cast_natCast, Nat.abs_cast]
  · rw [show min j (n - j) = n - j by omega]
    have hneg : ((n : ℤ) - 2 * (j : ℤ)) = -((n - 2 * (n - j) : ℕ) : ℤ) := by omega
    rw [hneg, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]

private lemma frac_mem_fSet_of_bounds {p k a b : ℕ} (hp : Odd p) (hp3 : 3 ≤ p)
    (hk : k < p) (ha : a ≤ k / 2) (hb : b ≤ (p - k - 1) / 2)
    (hlt : k - 2 * a < p - k - 2 * b) :
    ((k - 2 * a : ℕ) : ℚ) / ((p - k - 2 * b : ℕ) : ℚ) ∈ fSet p := by
  rcases hp with ⟨m, rfl⟩
  rcases le_or_gt k m with hkm | hkm
  · rw [← aSet_eq_fSet ⟨m, rfl⟩ hp3]
    simp only [aSet, aSetAK, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
      Finset.mem_filter, Finset.mem_product]
    exact ⟨k, ⟨Nat.zero_le k, by omega⟩, (a, b),
      ⟨⟨⟨Nat.zero_le a, ha⟩, ⟨Nat.zero_le b, hb⟩⟩, hlt⟩, rfl⟩
  · exact fSetAB_subset_fSet_of_lt m (k - m) k hk le_rfl (mem_fSetAB_iff.2
      ⟨k - 2 * a, mem_rSet_iff.2 ⟨a, by omega, by omega, rfl⟩,
        2 * m + 1 - k - 2 * b, by omega, by omega, by omega, rfl⟩)

/-- **Frequency-vanishing characterization** (Section 3.2.3 and Section 4): for odd `p ≥ 1` and
`|α| ≠ |β|`, some frequency `χ_r(1)` (`r ∈ Ω`) vanishes if and only if either `|α / β| ∈ 𝓕_p`
or `|β / α| ∈ 𝓕_p`. -/
theorem exists_chiFreq_eq_zero_iff {p : ℕ} (hp : Odd p) (hp1 : 1 ≤ p)
    {α β : ℝ} (hαβ : |α| ≠ |β|) :
    (∃ r ∈ omegaSet p, chiFreq α β p r 1 = 0) ↔
      (∃ q ∈ fSet p, |α / β| = (q : ℝ)) ∨ (∃ q ∈ fSet p, |β / α| = (q : ℝ)) := by
  rcases hp with ⟨m, rfl⟩
  by_cases hβ : β = 0
  · subst hβ
    refine ⟨fun _ ↦ Or.inl ⟨0, zero_mem_fSet ⟨m, rfl⟩, by simp⟩, fun _ ↦ ?_⟩
    exact ⟨(2 * m + 1, m, 0), Finset.mem_union.2 (Or.inr (mem_omegaSet2.2
      ⟨rfl, by dsimp only; omega, rfl⟩)), by rw [chiFreq_def]; simp⟩
  by_cases hα : α = 0
  · subst hα
    refine ⟨fun _ ↦ Or.inl ⟨0, zero_mem_fSet ⟨m, rfl⟩, by simp⟩, fun _ ↦ ?_⟩
    exact ⟨(0, m, 0), Finset.mem_union.2 (Or.inl (mem_omegaSet1.2
      ⟨by dsimp only; omega, by dsimp only; omega, le_rfl⟩)), by rw [chiFreq_def]; simp⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · have hno_left : ¬ ∃ r ∈ omegaSet 1, chiFreq α β 1 r 1 = 0 := by
      rintro ⟨⟨k, l, j⟩, hr, hchi⟩
      rw [omegaSet_def, Finset.mem_union, mem_omegaSet1, mem_omegaSet2] at hr
      dsimp only at hr
      rcases hr with ⟨hk, hl, hj⟩ | ⟨hk, hl, hj⟩
      · have : k = 0 := by omega
        have : l = 0 := by omega
        have : j = 0 := by omega
        subst k l j; rw [chiFreq_def] at hchi
        have hα0 : α = 0 := by simpa using hchi
        exact hα hα0
      · have : k = 1 := by omega
        have : l = 0 := by omega
        have : j = 0 := by omega
        subst k l j; rw [chiFreq_def] at hchi
        have hβ0 : β = 0 := by simpa using hchi
        exact hβ hβ0
    have hno_right : ¬ ((∃ q ∈ fSet 1, |α / β| = (q : ℝ)) ∨
        (∃ q ∈ fSet 1, |β / α| = (q : ℝ))) := by
      have hf1 : fSet 1 = {0} := by
        ext q; rw [mem_fSet_iff, Finset.mem_singleton]
        refine ⟨fun ⟨a, ha, hq⟩ ↦ ?_, fun hq ↦ ⟨0, le_rfl, ?_⟩⟩
        · have : a = 0 := by omega
          have h01 : fSetAB 0 1 = {0} := fSetAB_zero_eq ⟨0, rfl⟩
          subst this; rw [h01, Finset.mem_singleton] at hq; exact hq
        · rw [hq]; exact mem_fSetAB_iff.2
            ⟨0, mem_rSet_iff.2 ⟨0, le_rfl, le_rfl, rfl⟩, 1, le_rfl, le_rfl, rfl, by simp⟩
      rw [hf1]
      rintro (⟨q, hq, hq_eq⟩ | ⟨q, hq, hq_eq⟩) <;>
        (rw [Finset.mem_singleton] at hq; subst hq; simp [hα, hβ] at hq_eq)
    exact iff_of_false hno_left hno_right
  have hp3 : 3 ≤ 2 * m + 1 := by omega
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨k, l, j⟩, hr, hchi⟩
    rw [omegaSet_def, Finset.mem_union, mem_omegaSet1, mem_omegaSet2] at hr
    dsimp only at hr
    rcases hr with ⟨hk, hl, hj⟩ | ⟨hk, hl, hj⟩
    · simp only [chiFreq_def, hk, ↓reduceIte, mul_one] at hchi
      obtain ⟨a, ha, ha_abs⟩ := abs_sub_two_mul_eq_nat hj
      obtain ⟨b, hb, hb_abs⟩ := abs_sub_two_mul_eq_nat (by omega : l ≤ 2 * m + 1 - k)
      have hden_ne : 2 * m + 1 - k - 2 * b ≠ 0 := by
        intro hden0
        have h1 : (((2 * m + 1 - k : ℕ) - 2 * l : ℤ) : ℝ) = 0 :=
          abs_eq_zero.mp (hb_abs.trans (by rw [hden0, Nat.cast_zero]))
        have h2 : (((2 * m + 1 : ℕ) - k - 2 * l : ℤ) : ℝ) = 0 := by
          exact_mod_cast (by have := Int.cast_eq_zero.mp h1; omega :
            ((2 * m + 1 : ℕ) - k - 2 * l : ℤ) = 0)
        rw [h2, zero_mul, zero_add] at hchi
        have h3 := Int.cast_eq_zero.mp ((mul_eq_zero.mp hchi).resolve_right hβ)
        have h4 := Int.cast_eq_zero.mp h1
        omega
      have hnum_ne : k - 2 * a ≠ 0 := by
        intro hnum0
        have hka0 : ((k : ℤ) - 2 * (j : ℤ)) = 0 :=
          Int.cast_eq_zero.mp (abs_eq_zero.mp (ha_abs.trans (by rw [hnum0, Nat.cast_zero])))
        rw [hka0, Int.cast_zero, zero_mul, add_zero] at hchi
        have hpl_ne : (((2 * m + 1 : ℕ) - k - 2 * l : ℤ) : ℝ) ≠ 0 := by
          exact_mod_cast (by omega : ((2 * m + 1 : ℕ) - k - 2 * l : ℤ) ≠ 0)
        exact hα ((mul_eq_zero.mp hchi).resolve_left hpl_ne)
      have habs_rel := congrArg abs (show (((2 * m + 1 : ℕ) - k - 2 * l : ℤ) : ℝ) * α =
        -(((k - 2 * j : ℤ) : ℝ) * β) by linarith)
      rw [show ((2 * m + 1 : ℕ) - k - 2 * l : ℤ) = ((2 * m + 1 - k : ℕ) - 2 * l : ℤ) by omega,
        abs_mul, abs_neg, abs_mul, ha_abs, hb_abs] at habs_rel
      have hratio_abs : |α / β| =
          (((k - 2 * a : ℕ) : ℚ) / ((2 * m + 1 - k - 2 * b : ℕ) : ℚ) : ℝ) := by
        push_cast; rw [abs_div, div_eq_div_iff (abs_ne_zero.2 hβ) (Nat.cast_ne_zero.mpr hden_ne)]
        linarith
      have hne_terms : k - 2 * a ≠ 2 * m + 1 - k - 2 * b := by
        intro heq; rw [heq, div_self (Nat.cast_ne_zero.mpr hden_ne), abs_div] at hratio_abs
        exact hαβ ((div_eq_one_iff_eq (abs_ne_zero.2 hβ)).mp hratio_abs)
      rcases lt_or_gt_of_ne hne_terms with hlt | hgt
      · exact Or.inl ⟨_, frac_mem_fSet_of_bounds ⟨m, rfl⟩ hp3 hk ha (by omega) hlt,
          by push_cast; exact hratio_abs⟩
      · refine Or.inr ⟨((2 * m + 1 - k - 2 * b : ℕ) : ℚ) / ((k - 2 * a : ℕ) : ℚ), ?_, ?_⟩
        · have hmem := frac_mem_fSet_of_bounds (k := 2 * m + 1 - k) (a := b) (b := a)
            ⟨m, rfl⟩ hp3 (by omega) (by omega) (by omega) (by omega)
          rw [show 2 * m + 1 - (2 * m + 1 - k) = k by omega] at hmem; exact hmem
        · push_cast; rw [abs_div, div_eq_div_iff (abs_ne_zero.2 hα) (Nat.cast_ne_zero.mpr hnum_ne)]
          linarith
    · subst hk
      simp only [chiFreq_def, lt_self_iff_false, ↓reduceIte, mul_one] at hchi
      have hpl_ne : (((2 * m + 1 : ℕ) - 2 * l : ℤ) : ℝ) ≠ 0 := by
        exact_mod_cast (by omega : ((2 * m + 1 : ℕ) - 2 * l : ℤ) ≠ 0)
      exact False.elim (hβ ((mul_eq_zero.mp hchi).resolve_left hpl_ne))
  · have hdir_αβ : ∀ {x y : ℝ}, x ≠ 0 → y ≠ 0 →
        (∃ q ∈ fSet (2 * m + 1), |x / y| = (q : ℝ)) →
        ∃ r ∈ omegaSet1 (2 * m + 1), chiFreq x y (2 * m + 1) r 1 = 0 := by
      intro x y hx hy ⟨q, hq, hq_eq⟩
      rw [← aSet_eq_fSet ⟨m, rfl⟩ hp3] at hq
      simp only [aSet, aSetAK, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
        Finset.mem_filter, Finset.mem_product] at hq
      rcases hq with ⟨k, ⟨_, hk⟩, ⟨a, b⟩, ⟨⟨⟨_, ha⟩, ⟨_, hb⟩⟩, hlt⟩, rfl⟩
      have hden_ne : ((2 * m + 1 - k - 2 * b : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, abs_div,
        div_eq_div_iff (abs_ne_zero.2 hy) hden_ne] at hq_eq
      have habs_eq : |((2 * m + 1 - k - 2 * b : ℕ) : ℝ) * x| = |((k - 2 * a : ℕ) : ℝ) * y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]; linarith
      have hc1 : (((2 * m + 1 : ℕ) - k - 2 * b : ℤ) : ℝ) = ((2 * m + 1 - k - 2 * b : ℕ) : ℝ) := by
        exact_mod_cast
          (by omega : ((2 * m + 1 : ℕ) - k - 2 * b : ℤ) = ((2 * m + 1 - k - 2 * b : ℕ) : ℤ))
      rcases abs_eq_abs.mp habs_eq with hpos | hneg
      · refine ⟨(k, b, k - a), mem_omegaSet1.2
          ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
        simp only [chiFreq_def, show k < 2 * m + 1 by omega, ↓reduceIte, mul_one]
        have hc2 : (((k : ℤ) - 2 * ((k - a : ℕ) : ℤ) : ℤ) : ℝ) = -((k - 2 * a : ℕ) : ℝ) := by
          exact_mod_cast
            (by omega : ((k : ℤ) - 2 * ((k - a : ℕ) : ℤ) : ℤ) = -((k - 2 * a : ℕ) : ℤ))
        rw [hc1, hc2]; linarith
      · refine ⟨(k, b, a), mem_omegaSet1.2
          ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
        simp only [chiFreq_def, show k < 2 * m + 1 by omega, ↓reduceIte, mul_one]
        have hc2 : ((k - 2 * a : ℤ) : ℝ) = ((k - 2 * a : ℕ) : ℝ) := by
          exact_mod_cast (Int.ofNat_sub (by omega : 2 * a ≤ k)).symm
        rw [hc1, hc2]; linarith
    rintro (h1 | h2)
    · obtain ⟨r, hr1, hchi⟩ := hdir_αβ hα hβ h1
      exact ⟨r, Finset.mem_union.2 (Or.inl hr1), hchi⟩
    · obtain ⟨⟨k, l, j⟩, hr1, hchi⟩ := hdir_αβ hβ hα h2
      obtain ⟨hk, hl, hj⟩ := mem_omegaSet1.mp hr1
      dsimp only at hk hl hj
      simp only [chiFreq_def, hk, ↓reduceIte, mul_one] at hchi
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hk_eq : k = 0 := by omega
        have hj_eq : j = 0 := by omega
        rw [hk_eq, hj_eq] at hchi
        simp only [Nat.cast_zero, mul_zero, sub_zero, Int.cast_zero, zero_mul, add_zero] at hchi
        have hpl_ne : (((2 * m + 1 : ℕ) - 2 * l : ℤ) : ℝ) ≠ 0 := by
          exact_mod_cast (by omega : ((2 * m + 1 : ℕ) - 2 * l : ℤ) ≠ 0)
        exact hβ ((mul_eq_zero.mp hchi).resolve_left hpl_ne)
      rcases lt_or_eq_of_le hj with hjk | hjk_eq
      · refine ⟨(2 * m + 1 - k, j, l), Finset.mem_union.2 (Or.inl (mem_omegaSet1.2
          ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)), ?_⟩
        simp only [chiFreq_def, show 2 * m + 1 - k < 2 * m + 1 by omega, ↓reduceIte, mul_one]
        have hc_eq : (((2 * m + 1 : ℕ) - (2 * m + 1 - k : ℕ) - 2 * j : ℤ) : ℝ) =
            ((k - 2 * j : ℤ) : ℝ) := by
          exact_mod_cast (by omega :
            ((2 * m + 1 : ℕ) - (2 * m + 1 - k : ℕ) - 2 * j : ℤ) = (k - 2 * j : ℤ))
        have hc_eq2 : (((2 * m + 1 - k : ℕ) - 2 * l : ℤ) : ℝ) =
            (((2 * m + 1 : ℕ) - k - 2 * l : ℤ) : ℝ) := by
          exact_mod_cast (by omega :
            ((2 * m + 1 - k : ℕ) - 2 * l : ℤ) = ((2 * m + 1 : ℕ) - k - 2 * l : ℤ))
        have hchi' : (((2 * m + 1 : ℕ) - k - 2 * l : ℤ) : ℝ) * β +
            ((k - 2 * j : ℤ) : ℝ) * α = 0 := by exact_mod_cast hchi
        rw [hc_eq, hc_eq2]; linarith
      · refine ⟨(2 * m + 1 - k, 0, 2 * m + 1 - k - l), Finset.mem_union.2 (Or.inl (mem_omegaSet1.2
          ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)), ?_⟩
        simp only [chiFreq_def, show 2 * m + 1 - k < 2 * m + 1 by omega, ↓reduceIte, mul_one]
        have hc1 : (((2 * m + 1 : ℕ) - (2 * m + 1 - k : ℕ) - 2 * (0 : ℕ) : ℤ) : ℝ) =
            -((k - 2 * j : ℤ) : ℝ) := by
          exact_mod_cast (by omega :
            ((2 * m + 1 : ℕ) - (2 * m + 1 - k : ℕ) - 2 * (0 : ℕ) : ℤ) = -(k - 2 * j : ℤ))
        have hc2 : (((2 * m + 1 - k : ℕ) - 2 * (2 * m + 1 - k - l : ℕ) : ℤ) : ℝ) =
            -(((2 * m + 1 : ℕ) - k - 2 * l : ℤ) : ℝ) := by
          exact_mod_cast (by omega :
            ((2 * m + 1 - k : ℕ) - 2 * (2 * m + 1 - k - l : ℕ) : ℤ) =
              -(((2 * m + 1 : ℕ) - k - 2 * l : ℤ)))
        have hchi' : (((2 * m + 1 : ℕ) - k - 2 * l : ℤ) : ℝ) * β +
            ((k - 2 * j : ℤ) : ℝ) * α = 0 := by exact_mod_cast hchi
        rw [hc1, hc2]; linarith

/-! ### Section 3: Convergence classification for `q = 1` and odd `p` (`Theorem 3.5`) -/

private lemma cosDiffConverges_one_iff_constTerm_eq_zero {p : ℕ} (hp1 : 1 ≤ p) (α β : ℝ) :
    CosDiffConverges p 1 α β ↔
      ∑ r ∈ (omegaSet p).filter (fun r ↦ chiFreq α β p r 1 = 0), lambdaCoeff p r = 0 := by
  classical
  let F : Finset ℝ := ((omegaSet p).image fun r ↦ |chiFreq α β p r 1|).filter (· ≠ 0)
  let e : F ≃ Fin F.card := F.equivFin
  let d : Fin F.card → ℝ := fun i ↦ (e.symm i : ℝ)
  let b : Fin F.card → ℝ := fun i ↦
    ∑ r ∈ (omegaSet p).filter (fun r ↦ |chiFreq α β p r 1| = (e.symm i : ℝ)), lambdaCoeff p r
  let a₀ : ℝ := ∑ r ∈ (omegaSet p).filter (fun r ↦ chiFreq α β p r 1 = 0), lambdaCoeff p r
  have hd : ∀ i : Fin F.card, d i ≠ 0 := fun i ↦ (Finset.mem_filter.mp (e.symm i).2).2
  have hf : ∀ x : ℝ, (Real.cos (α * x) - Real.cos (β * x)) ^ p =
      a₀ + ∑ i : Fin F.card, b i * Real.cos (d i * x) := by
    intro x; rw [cosDiff_pow_eq_sum_omega hp1 α β x]
    have hcos_eq : ∀ r ∈ omegaSet p,
        lambdaCoeff p r * Real.cos (chiFreq α β p r x) =
          lambdaCoeff p r * Real.cos (|chiFreq α β p r 1| * x) := fun r _ ↦ by
      rw [chiFreq_eq_mul_one]
      rcases le_total 0 (chiFreq α β p r 1) with h | h <;>
        simp [abs_of_nonneg, abs_of_nonpos, h, neg_mul]
    rw [Finset.sum_congr rfl hcos_eq]
    have hpart : omegaSet p =
        (omegaSet p).filter (fun r ↦ chiFreq α β p r 1 = 0) ∪
          F.biUnion (fun u ↦ (omegaSet p).filter (fun r ↦ |chiFreq α β p r 1| = u)) := by
      ext r
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, F]
      refine ⟨fun hr ↦ ?_, by rintro (⟨hr, _⟩ | ⟨_, _, hr, _⟩) <;> exact hr⟩
      rcases eq_or_ne (chiFreq α β p r 1) 0 with h0 | hne
      · exact Or.inl ⟨hr, h0⟩
      · exact Or.inr ⟨|chiFreq α β p r 1|, ⟨⟨r, hr, rfl⟩, abs_ne_zero.mpr hne⟩, hr, rfl⟩
    have hdisj0 : Disjoint ((omegaSet p).filter (fun r ↦ chiFreq α β p r 1 = 0))
        (F.biUnion (fun u ↦ (omegaSet p).filter (fun r ↦ |chiFreq α β p r 1| = u))) := by
      rw [Finset.disjoint_left]; intro r hr0 hrF
      rcases Finset.mem_biUnion.mp hrF with ⟨u, huF, hru⟩
      have h0 := (Finset.mem_filter.mp hr0).2; have hu := (Finset.mem_filter.mp hru).2
      simp [h0] at hu; exact (Finset.mem_filter.mp huF).2 hu.symm
    have hdisjF : ∀ u₁ ∈ F, ∀ u₂ ∈ F, u₁ ≠ u₂ →
        Disjoint ((omegaSet p).filter (fun r ↦ |chiFreq α β p r 1| = u₁))
          ((omegaSet p).filter (fun r ↦ |chiFreq α β p r 1| = u₂)) := by
      intro u₁ _ u₂ _ hne; rw [Finset.disjoint_left]; intro r hr1 hr2
      exact hne ((Finset.mem_filter.mp hr1).2.symm.trans (Finset.mem_filter.mp hr2).2)
    conv_lhs => rw [hpart, Finset.sum_union hdisj0, Finset.sum_biUnion hdisjF]
    congr 1
    · exact Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]; simp
    · rw [← Finset.sum_coe_sort F, ← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [b, d, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
  have hf0 : (Real.cos (α * 0) - Real.cos (β * 0)) ^ p = 0 := by simp [zero_pow (by omega : p ≠ 0)]
  have hconv_eq : CosDiffConverges p 1 α β ↔
      ImproperIntegrableIoi (fun x ↦ ((Real.cos (α * x) - Real.cos (β * x)) ^ p) / x) := by
    rw [CosDiffConverges_def, ImproperIntegrableIoi_def, ImproperIntegrableIoi_def]
    exact ⟨fun ⟨I, hI⟩ ↦ ⟨I, hI.congr fun x _ ↦ by simp [cosDiffIntegrand_def]⟩,
      fun ⟨I, hI⟩ ↦ ⟨I, hI.congr fun x _ ↦ by simp [cosDiffIntegrand_def]⟩⟩
  rw [hconv_eq]; exact improperIntegrableIoi_cosPoly_div_iff hd hf hf0

private lemma lambdaCoeff_pos_of_mem_omegaSet1_even {p : ℕ} {r : ℕ × ℕ × ℕ}
    (hr : r ∈ omegaSet1 p) (heven : Even r.1) : 0 < lambdaCoeff p r := by
  obtain ⟨hk, _, hm⟩ := mem_omegaSet1.mp hr
  rw [lambdaCoeff_def]
  simp only [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), heven.neg_one_pow]
  have hc1 : 0 < (Nat.choose p r.1 : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hk.le)
  have hc2 : 0 < (Nat.choose (p - r.1 - 1) r.2.1 : ℝ) := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have hc3 : 0 < (Nat.choose r.1 r.2.2 : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hm)
  positivity

private lemma constTerm_ne_zero_of_ratio_in_fSet {p : ℕ} (hp : Odd p) (hp1 : 1 ≤ p)
    {α β : ℝ} (hα_nonneg : 0 ≤ α) (hβ_pos : 0 < β) (hαβ_lt : α < β)
    (hin : ∃ q ∈ fSet p, α / β = (q : ℝ)) :
    ∑ r ∈ (omegaSet p).filter (fun r ↦ chiFreq α β p r 1 = 0), lambdaCoeff p r ≠ 0 := by
  classical
  let Z : Finset (ℕ × ℕ × ℕ) := (omegaSet p).filter (fun r ↦ chiFreq α β p r 1 = 0)
  have hZ_sub : Z ⊆ omegaSet1 p := by
    intro r hr
    rcases Finset.mem_union.mp (Finset.mem_filter.mp hr).1 with hr1 | hr2
    · exact hr1
    · obtain ⟨hk, _, _⟩ := mem_omegaSet2.mp hr2
      have hchi := (Finset.mem_filter.mp hr).2
      rw [chiFreq_def] at hchi
      simp only [hk, mul_one, lt_irrefl _, ↓reduceIte] at hchi
      rcases hp with ⟨m, rfl⟩
      have hpl_ne : (((2 * m + 1 : ℕ) - 2 * r.2.1 : ℤ) : ℝ) ≠ 0 := by
        exact_mod_cast (by omega : ((2 * m + 1 : ℕ) - 2 * r.2.1 : ℤ) ≠ 0)
      exact False.elim (hβ_pos.ne' ((mul_eq_zero.mp hchi).resolve_left hpl_ne))
  have hZ_ne : Z.Nonempty := by
    have hαβ : |α| ≠ |β| := by rw [abs_of_nonneg hα_nonneg, abs_of_pos hβ_pos]; exact hαβ_lt.ne
    obtain ⟨q, hq, hq_eq⟩ := hin
    have habs_eq : |α / β| = (q : ℝ) := by
      rw [abs_of_nonneg (div_nonneg hα_nonneg hβ_pos.le), hq_eq]
    obtain ⟨r, hr, hchi⟩ := (exists_chiFreq_eq_zero_iff hp hp1 hαβ).mpr (Or.inl ⟨q, hq, habs_eq⟩)
    exact ⟨r, Finset.mem_filter.2 ⟨hr, hchi⟩⟩
  rcases eq_or_lt_of_le hα_nonneg with rfl | hα_pos
  · refine (Finset.sum_pos (fun r hr ↦ ?_) hZ_ne).ne'
    have hr1 : r ∈ omegaSet1 p := hZ_sub hr
    obtain ⟨hk, _, _⟩ := mem_omegaSet1.mp hr1
    have hchi := (Finset.mem_filter.mp hr).2
    rw [chiFreq_def] at hchi
    simp only [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), mul_one, mul_zero, zero_add] at hchi
    have hkm_int := Int.cast_eq_zero.mp ((mul_eq_zero.mp hchi).resolve_right hβ_pos.ne')
    exact lambdaCoeff_pos_of_mem_omegaSet1_even hr1 ⟨r.2.2, by omega⟩
  · obtain ⟨q, _, hq_eq⟩ := hin
    let u : ℕ := q.num.natAbs; let v : ℕ := q.den
    have hq_pos : (0 : ℝ) < (q : ℝ) := by rw [← hq_eq]; exact div_pos hα_pos hβ_pos
    have hu_cast : (u : ℤ) = q.num :=
      Int.natAbs_of_nonneg (Rat.num_pos.mpr (by exact_mod_cast hq_pos)).le
    have huv_cop : Nat.Coprime u v := q.reduced; have hv_pos : 0 < v := q.pos
    have hαβ_uv : α / β = (u : ℝ) / (v : ℝ) := by
      rw [hq_eq, Rat.cast_def q]; congr 1; exact_mod_cast hu_cast.symm
    rcases hp with ⟨m, rfl⟩
    have hpar : ∀ r ∈ Z, r.1 % 2 = u % 2 := by
      intro r hr
      obtain ⟨hk, _, _⟩ := mem_omegaSet1.mp (hZ_sub hr)
      have hchi := (Finset.mem_filter.mp hr).2
      rw [chiFreq_def] at hchi
      simp only [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), mul_one] at hchi
      have hcross : α * (v : ℝ) = β * (u : ℝ) := by
        have h1 := (div_eq_div_iff hβ_pos.ne' (Nat.cast_ne_zero.mpr hv_pos.ne')).mp hαβ_uv; linarith
      have hlin_r : ((((2 * m + 1 : ℕ) - r.1 - 2 * r.2.1 : ℤ) : ℝ) * (u : ℝ) +
          ((r.1 - 2 * r.2.2 : ℤ) : ℝ) * (v : ℝ)) * β = 0 := by
        calc ((((2 * m + 1 : ℕ) - r.1 - 2 * r.2.1 : ℤ) : ℝ) * (u : ℝ) +
              ((r.1 - 2 * r.2.2 : ℤ) : ℝ) * (v : ℝ)) * β
          _ = (((2 * m + 1 : ℕ) - r.1 - 2 * r.2.1 : ℤ) : ℝ) * (β * (u : ℝ)) +
                ((r.1 - 2 * r.2.2 : ℤ) : ℝ) * β * (v : ℝ) := by ring
          _ = ((((2 * m + 1 : ℕ) - r.1 - 2 * r.2.1 : ℤ) : ℝ) * α +
                ((r.1 - 2 * r.2.2 : ℤ) : ℝ) * β) * (v : ℝ) := by rw [← hcross]; ring
          _ = 0 := by rw [hchi, zero_mul]
      have hlin_int : ((2 * m + 1 : ℕ) - r.1 - 2 * r.2.1 : ℤ) * (u : ℤ) +
          (r.1 - 2 * r.2.2 : ℤ) * (v : ℤ) = 0 := by
        have h0 := (mul_eq_zero.mp hlin_r).resolve_right hβ_pos.ne'
        exact_mod_cast h0
      obtain ⟨c, hc⟩ : (v : ℤ) ∣ ((2 * m + 1 : ℕ) - r.1 - 2 * r.2.1 : ℤ) :=
        (Nat.isCoprime_iff_coprime.mpr huv_cop.symm).dvd_of_dvd_mul_right
          ⟨-(r.1 - 2 * r.2.2 : ℤ), by linarith⟩
      have hd_eq : (r.1 - 2 * r.2.2 : ℤ) = -(u : ℤ) * c := by
        have hv_ne : (v : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hv_pos.ne'
        have h2 : (v : ℤ) * ((r.1 - 2 * r.2.2 : ℤ) + (u : ℤ) * c) = 0 := by
          calc (v : ℤ) * ((r.1 - 2 * r.2.2 : ℤ) + (u : ℤ) * c)
            _ = ((v : ℤ) * c) * (u : ℤ) + (r.1 - 2 * r.2.2 : ℤ) * (v : ℤ) := by ring
            _ = 0 := by rw [← hc]; exact hlin_int
        linarith [(mul_eq_zero.mp h2).resolve_left hv_ne]
      have hsum_eq : ((v : ℤ) - (u : ℤ)) * c = ((2 * m + 1 : ℕ) - 2 * (r.2.1 + r.2.2) : ℤ) := by
        have h3 : ((2 * m + 1 : ℕ) - r.1 - 2 * r.2.1 : ℤ) + (r.1 - 2 * r.2.2 : ℤ) =
            ((2 * m + 1 : ℕ) - 2 * (r.2.1 + r.2.2) : ℤ) := by ring
        rw [hc, hd_eq] at h3; linarith
      have hc_odd : c % 2 = 1 := by
        by_contra hne; have hev : c = 2 * (c / 2) := by omega
        have hmod := congrArg (· % 2) (hev ▸ hsum_eq)
        rw [show ((v : ℤ) - (u : ℤ)) * (2 * (c / 2)) =
          2 * (((v : ℤ) - (u : ℤ)) * (c / 2)) by ring] at hmod; omega
      have hmod_r := congrArg (· % 2) ((show c = 2 * (c / 2) + 1 by omega) ▸ hd_eq)
      rw [show -(u : ℤ) * (2 * (c / 2) + 1) = -2 * ((u : ℤ) * (c / 2)) - (u : ℤ) by ring] at hmod_r
      omega
    have hfactor : ∑ r ∈ Z, lambdaCoeff (2 * m + 1) r = (-1 : ℝ) ^ u *
        ∑ r ∈ Z, (1 / (2 : ℝ) ^ ((2 * m + 1) - 1)) * (Nat.choose (2 * m + 1) r.1 : ℝ) *
          (Nat.choose ((2 * m + 1) - r.1 - 1) r.2.1 : ℝ) * (Nat.choose r.1 r.2.2 : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      obtain ⟨hk, _, _⟩ := mem_omegaSet1.mp (hZ_sub hr)
      rw [lambdaCoeff_def]
      simp only [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
      have hpow_eq : (-1 : ℝ) ^ r.1 = (-1 : ℝ) ^ u := by
        rcases Nat.mod_two_eq_zero_or_one r.1 with h0 | h1
        · rw [Even.neg_one_pow ⟨r.1 / 2, by omega⟩,
            Even.neg_one_pow ⟨u / 2, by have := (hpar r hr).symm.trans h0; omega⟩]
        · rw [Odd.neg_one_pow ⟨r.1 / 2, by omega⟩,
            Odd.neg_one_pow ⟨u / 2, by have := (hpar r hr).symm.trans h1; omega⟩]
      rw [hpow_eq]; ring
    rw [hfactor]
    refine mul_ne_zero (pow_ne_zero u (by norm_num)) (Finset.sum_pos (fun r hr ↦ ?_) hZ_ne).ne'
    obtain ⟨hk, _, hm⟩ := mem_omegaSet1.mp (hZ_sub hr)
    have hc1 : 0 < (Nat.choose (2 * m + 1) r.1 : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hk.le)
    have hc2 : 0 < (Nat.choose ((2 * m + 1) - r.1 - 1) r.2.1 : ℝ) :=
      Nat.cast_pos.2 (Nat.choose_pos (by omega))
    have hc3 : 0 < (Nat.choose r.1 r.2.2 : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hm)
    positivity

/-- **Theorem 3.5 (`p=1,oddp`)**: Let `α, β ∈ ℝ` with `|α| ≠ |β|`, and let `p ≥ 1` be odd.
Then `𝓘_{p, 1}(α, β)` converges if and only if neither `|α / β|` nor `|β / α|` belongs to `𝓕_p`.
-/
theorem cosDiffConverges_one_iff_of_odd {p : ℕ} (hp1 : 1 ≤ p) (hp : Odd p)
    {α β : ℝ} (hαβ : |α| ≠ |β|) :
    CosDiffConverges p 1 α β ↔
      ¬ ((∃ q ∈ fSet p, |α / β| = (q : ℝ)) ∨ (∃ q ∈ fSet p, |β / α| = (q : ℝ))) := by
  rw [cosDiffConverges_one_iff_constTerm_eq_zero hp1 α β]
  refine ⟨fun ha₀ hmem ↦ ?_, fun hnot ↦ ?_⟩
  · have hconv := (cosDiffConverges_one_iff_constTerm_eq_zero hp1 α β).mpr ha₀
    have habs : ∀ {x y : ℝ}, CosDiffConverges p 1 x y → CosDiffConverges p 1 |x| |y| :=
      fun ⟨I, hI⟩ ↦ ⟨I, hI.congr fun t _ ↦ (cosDiffIntegrand_abs p 1 _ _ t).symm⟩
    have hdir : ∀ {x y : ℝ}, |x| < |y| → CosDiffConverges p 1 |x| |y| →
        ((∃ q ∈ fSet p, |x / y| = (q : ℝ)) ∨ (∃ q ∈ fSet p, |y / x| = (q : ℝ))) → False := by
      intro x y hlt hconv_xy hmem_xy
      have hy_pos : 0 < |y| := lt_of_le_of_lt (abs_nonneg x) hlt
      have ha₀_xy := (cosDiffConverges_one_iff_constTerm_eq_zero hp1 |x| |y|).mp hconv_xy
      have hin : ∃ q ∈ fSet p, |x| / |y| = (q : ℝ) := by
        rcases hmem_xy with ⟨q, hq, hq_eq⟩ | ⟨q, hq, hq_eq⟩
        · exact ⟨q, hq, by rwa [← abs_div]⟩
        · rcases eq_or_ne |x| 0 with hx0 | hx_ne
          · exact ⟨0, zero_mem_fSet hp, by simp [hx0]⟩
          · exfalso
            have hmax_r := Rat.cast_le (K := ℝ).mpr ((max_fSet hp hp1).2 q hq)
            push_cast at hmax_r
            have hmax_le : ((p : ℝ) - 1) / ((p : ℝ) + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            have hgt1 : 1 < |y / x| := by
              rw [abs_div, one_lt_div (lt_of_le_of_ne (abs_nonneg x) (Ne.symm hx_ne))]; exact hlt
            linarith
      exact constTerm_ne_zero_of_ratio_in_fSet hp hp1 (abs_nonneg x) hy_pos hlt hin ha₀_xy
    rcases lt_or_gt_of_ne hαβ with hlt | hgt
    · exact hdir hlt (habs hconv) hmem
    · have hconv_ba : CosDiffConverges p 1 β α := by
        rcases hconv with ⟨I, hI⟩
        exact ⟨(-1 : ℝ) ^ p * I, (hI.const_mul ((-1 : ℝ) ^ p)).congr
          fun t _ ↦ (cosDiffIntegrand_swap p 1 α β t).symm⟩
      exact hdir hgt (habs hconv_ba) hmem.symm
  · refine Finset.sum_eq_zero fun r hr ↦ ?_
    obtain ⟨hr_om, hchi⟩ := Finset.mem_filter.mp hr
    exact False.elim (hnot ((exists_chiFreq_eq_zero_iff hp hp1 hαβ).mp ⟨r, hr_om, hchi⟩))

end Papers.arxiv_2605_26153
