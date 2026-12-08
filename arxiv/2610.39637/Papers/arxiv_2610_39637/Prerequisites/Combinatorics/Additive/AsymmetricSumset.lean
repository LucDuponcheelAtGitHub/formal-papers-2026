/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LatticeDensity.IntervalBanachDensity

import Papers.arxiv_2610_39637.Prerequisites.Dynamics.Ergodic.AsymmetricErdosProgression
import PaperLib.Dynamics.Ergodic.FurstenbergCorrespondence

/-!
# Asymmetric Ordered Sumsets in Sets of Positive Upper Banach Density

This module formalizes ordered asymmetric dilated sumsets
`Nat.orderedDilatedSumset m ℓ B = {m * b₁ + ℓ * b₂ | b₁ ∈ B, b₂ ∈ B, b₁ < b₂}` on `Set ℕ`,
infinitude and zero-removal invariance properties for `Dynamics.upperBanachDensityNat`,
degenerate-weight base cases, modular and lacunary sharpness counterexamples, and Kousek's (2026)
asymmetric ordered sumset theorem for subsets of `ℕ` of positive upper Banach density, all proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Nat.orderedDilatedSumset`: ordered asymmetric dilated sumset
  `{m * b₁ + ℓ * b₂ | b₁ ∈ B, b₂ ∈ B, b₁ < b₂}` of `B : Set ℕ` with weights `m, ℓ : ℕ`.

## Main results

* `Dynamics.infinite_of_upperBanachDensityNat_pos`, `Dynamics.upperBanachDensityNat_diff_zero`:
  positivity of `Dynamics.upperBanachDensityNat` implies infinitude, and removing `0` preserves
  `Dynamics.upperBanachDensityNat`.
* `Nat.orderedDilatedSumset_mono`, `Nat.orderedDilatedSumset_empty`,
  `Nat.orderedDilatedSumset_infinite`: monotonicity, emptiness, and infinitude API for
  `Nat.orderedDilatedSumset`.
* `Nat.exists_orderedDilatedSumset_translate_zero_left`,
  `Nat.exists_orderedDilatedSumset_translate_zero_right`: unconditional degenerate-weight base
  cases (`m = 0` or `ℓ = 0`) for arbitrary infinite subsets `A ⊆ ℕ`.
* `Nat.upperBanachDensityNat_setOf_mod_three_eq_one`,
  `Nat.upperBanachDensityNat_setOf_mod_three_eq_one_pos`,
  `Nat.not_exists_infinite_orderedDilatedSumset_one_two_mod_three`: necessity of the shift `t` at
  positive upper Banach density `1 / 3` for `(m, ℓ) = (1, 2)`.
* `Nat.upperBanachDensityNat_range_three_pow`,
  `Nat.not_exists_infinite_orderedDilatedSumset_one_one_translate_three_pow`: lacunary zero-density
  sharpness refuting translated ordered sumsets for all shifts `t : ℕ`.
* `Nat.kousek_asymmetric_ordered_sumset_translate`: Kousek's (2026) shifted asymmetric ordered
  sumset theorem for `m ≥ 1`, `ℓ ≥ 1`, and positive upper Banach density.
* `Nat.exists_orderedDilatedSumset_translate`,
  `Nat.exists_orderedDilatedSumset_translate_of_upperNaturalDensity_pos`: unified theorems
  covering all nonzero coefficient pairs `(m, ℓ) ≠ (0, 0)` under positive upper Banach density
  and positive upper natural density.

## References

* I. Kousek, *Asymmetric infinite sumsets in large sets of integers*, Forum of Mathematics,
  Sigma **14** (2026), Paper No. e7, Theorem 1.2.

## Tags

additive combinatorics, sumsets, asymmetric sumsets, upper Banach density, upper natural density,
Furstenberg correspondence
-/

public section

namespace Dynamics

section UpperBanachDensityHelpers

/-- Every subset $A \subseteq \mathbb{N}$ of strictly positive upper Banach density is infinite. -/
theorem infinite_of_upperBanachDensityNat_pos {A : Set ℕ}
    (hA : 0 < upperBanachDensityNat A) : A.Infinite :=
  fun hfin ↦ hA.ne' (upperBanachDensityNat_of_finite hfin)

/-- Removing $0$ from $A \subseteq \mathbb{N}$ leaves `upperBanachDensityNat` unchanged. -/
theorem upperBanachDensityNat_diff_zero (A : Set ℕ) :
    upperBanachDensityNat (A \ {0}) = upperBanachDensityNat A := by
  refine le_antisymm (upperBanachDensityNat_mono Set.sdiff_subset) ?_
  have hsub : A ⊆ (A \ {0}) ∪ {0} := fun x hx ↦ by
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Or.inr rfl
    · exact Or.inl ⟨hx, hx0⟩
  calc upperBanachDensityNat A
      ≤ upperBanachDensityNat ((A \ {0}) ∪ {0}) := upperBanachDensityNat_mono hsub
    _ ≤ upperBanachDensityNat (A \ {0}) + upperBanachDensityNat {0} :=
        upperBanachDensityNat_union_le _ _
    _ = upperBanachDensityNat (A \ {0}) := by
        rw [upperBanachDensityNat_of_finite (Set.finite_singleton 0), add_zero]

end UpperBanachDensityHelpers

end Dynamics

namespace Nat

section OrderedDilatedSumset

/-- The **ordered asymmetric dilated sumset**
$\{m b_1 + \ell b_2 \mid b_1, b_2 \in B,\ b_1 < b_2\}$ of a subset $B \subseteq \mathbb{N}$ with
nonnegative integer weights $m, \ell \in \mathbb{N}$. -/
@[expose] def orderedDilatedSumset (m ℓ : ℕ) (B : Set ℕ) : Set ℕ :=
  {x : ℕ | ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ < b₂ ∧ m * b₁ + ℓ * b₂ = x}

/-- Unfolding equation for `orderedDilatedSumset`. -/
lemma orderedDilatedSumset_def (m ℓ : ℕ) (B : Set ℕ) :
    orderedDilatedSumset m ℓ B =
      {x : ℕ | ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ < b₂ ∧ m * b₁ + ℓ * b₂ = x} :=
  rfl

/-- Membership characterization for `orderedDilatedSumset m ℓ B`. -/
@[simp, grind =]
lemma mem_orderedDilatedSumset_iff {m ℓ x : ℕ} {B : Set ℕ} :
    x ∈ orderedDilatedSumset m ℓ B ↔
      ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ < b₂ ∧ m * b₁ + ℓ * b₂ = x :=
  Iff.rfl

/-- Monotonicity of `orderedDilatedSumset m ℓ` with respect to set inclusion. -/
@[gcongr]
theorem orderedDilatedSumset_mono {m ℓ : ℕ} {B₁ B₂ : Set ℕ} (h : B₁ ⊆ B₂) :
    orderedDilatedSumset m ℓ B₁ ⊆ orderedDilatedSumset m ℓ B₂ :=
  fun _ ⟨b₁, hb₁, b₂, hb₂, hlt, heq⟩ ↦ ⟨b₁, h hb₁, b₂, h hb₂, hlt, heq⟩

/-- The ordered dilated sumset of the empty set is empty. -/
@[simp, grind =]
lemma orderedDilatedSumset_empty (m ℓ : ℕ) : orderedDilatedSumset m ℓ ∅ = ∅ := by
  ext x
  simp

/-- Whenever $(m, \ell) \ne (0, 0)$ and $B \subseteq \mathbb{N}$ is infinite, the ordered dilated
sumset `orderedDilatedSumset m ℓ B` is infinite. -/
theorem orderedDilatedSumset_infinite {m ℓ : ℕ} (hmℓ : m ≠ 0 ∨ ℓ ≠ 0) {B : Set ℕ}
    (hB : B.Infinite) : (orderedDilatedSumset m ℓ B).Infinite := by
  rcases ne_or_eq ℓ 0 with hℓ0 | rfl
  · obtain ⟨b₁, hb₁⟩ := hB.nonempty
    have hB' : (B \ Set.Iic b₁).Infinite := hB.sdiff (Set.finite_Iic b₁)
    have hinj : Set.InjOn (fun b₂ : ℕ ↦ m * b₁ + ℓ * b₂) (B \ Set.Iic b₁) := by
      intro x _ y _ hxy
      dsimp only at hxy
      have hmul : ℓ * x = ℓ * y := Nat.add_left_cancel hxy
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hℓ0) hmul
    refine (hB'.image hinj).mono ?_
    rintro _ ⟨b₂, ⟨hb₂B, hb₂gt⟩, rfl⟩
    exact ⟨b₁, hb₁, b₂, hb₂B, not_le.mp hb₂gt, rfl⟩
  · have hm0 : m ≠ 0 := by rcases hmℓ with hm | hℓ <;> omega
    have hinj : Set.InjOn (fun b₁ : ℕ ↦ m * b₁) B := by
      intro x _ y _ hxy
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm0) hxy
    refine (hB.image hinj).mono ?_
    rintro _ ⟨b₁, hb₁B, rfl⟩
    obtain ⟨b₂, hb₂B, hb₂gt⟩ := (hB.sdiff (Set.finite_Iic b₁)).nonempty
    exact ⟨b₁, hb₁B, b₂, hb₂B, not_le.mp hb₂gt, by simp⟩

end OrderedDilatedSumset

section BaseCasesAndSharpness

private lemma exists_infinite_mod_eq {k : ℕ} (hk : 1 ≤ k) {S : Set ℕ} (hS : S.Infinite) :
    ∃ r < k, {s ∈ S | s % k = r}.Infinite := by
  by_contra! hfin
  refine hS ?_
  have huniv : S = ⋃ r ∈ Finset.range k, {s ∈ S | s % k = r} := by
    ext s
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_sep_iff]
    exact ⟨fun hs ↦ ⟨s % k, Nat.mod_lt s hk, hs, rfl⟩, fun ⟨_, _, hs, _⟩ ↦ hs⟩
  rw [huniv]
  exact (Finset.finite_toSet (Finset.range k)).biUnion fun r hr ↦
    hfin r (Finset.mem_range.mp hr)

private lemma exists_infinite_mul_add_subset {k : ℕ} (hk : 1 ≤ k) {A : Set ℕ} (hA : A.Infinite) :
    ∃ B : Set ℕ, B.Infinite ∧ (∀ b ∈ B, 1 ≤ b) ∧ ∃ t : ℕ, 1 ≤ t ∧ ∀ b ∈ B, k * b + t ∈ A := by
  have hApos : (A \ {0}).Infinite := hA.sdiff (Set.finite_singleton 0)
  obtain ⟨r, _, hAr⟩ := exists_infinite_mod_eq hk hApos
  obtain ⟨t, ⟨htA, ht0⟩, htr⟩ := hAr.nonempty
  have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
  let S : Set ℕ := {a ∈ A \ {0} | a % k = r} \ Set.Iic t
  have hS_inf : S.Infinite := hAr.sdiff (Set.finite_Iic t)
  have hdiv_lt : ∀ a ∈ S, t / k < a / k := by
    rintro a ⟨⟨_, har⟩, hagt⟩
    have hlt : t < a := not_le.mp hagt
    have ha_eq := Nat.div_add_mod a k
    have ht_eq := Nat.div_add_mod t k
    rw [har] at ha_eq
    rw [htr] at ht_eq
    have hmul_lt : k * (t / k) < k * (a / k) := by omega
    exact (Nat.mul_lt_mul_left hk).mp hmul_lt
  have hinj : Set.InjOn (fun a : ℕ ↦ a / k - t / k) S := by
    intro a₁ ha₁ a₂ ha₂ heq
    dsimp only at heq
    have hlt₁ := hdiv_lt a₁ ha₁
    have hlt₂ := hdiv_lt a₂ ha₂
    have hq : a₁ / k = a₂ / k := by omega
    have ha₁_eq := Nat.div_add_mod a₁ k
    have ha₂_eq := Nat.div_add_mod a₂ k
    rw [ha₁.1.2, hq] at ha₁_eq
    rw [ha₂.1.2] at ha₂_eq
    omega
  refine ⟨(fun a : ℕ ↦ a / k - t / k) '' S, hS_inf.image hinj, ?_, t, ht1, ?_⟩
  · rintro _ ⟨a, haS, rfl⟩
    exact Nat.sub_pos_of_lt (hdiv_lt a haS)
  · rintro _ ⟨a, haS, rfl⟩
    have hlt := hdiv_lt a haS
    have ha_eq := Nat.div_add_mod a k
    have ht_eq := Nat.div_add_mod t k
    rw [haS.1.2] at ha_eq
    rw [htr] at ht_eq
    have hcalc : k * (a / k - t / k) + t = a := by
      have hsub : k * (a / k - t / k) + k * (t / k) = k * (a / k) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hlt.le]
      omega
    rw [hcalc]
    exact haS.1.1.1

/-- **Left-degenerate coefficient base case** ($m = 0, \ell \ge 1$): every infinite subset
$A \subseteq \mathbb{N}$ contains `orderedDilatedSumset 0 ℓ B + t` for some infinite subset
$B \subseteq \{n \in \mathbb{N} \mid 1 \le n\}$ and some shift $t \ge 1$. -/
theorem exists_orderedDilatedSumset_translate_zero_left {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {A : Set ℕ}
    (hA : A.Infinite) :
    ∃ B : Set ℕ, B.Infinite ∧ (∀ b ∈ B, 1 ≤ b) ∧
      ∃ t : ℕ, 1 ≤ t ∧ ∀ x ∈ orderedDilatedSumset 0 ℓ B, x + t ∈ A := by
  obtain ⟨B, hB_inf, hB_pos, t, ht, hmem⟩ := exists_infinite_mul_add_subset hℓ hA
  refine ⟨B, hB_inf, hB_pos, t, ht, ?_⟩
  rintro _ ⟨_, _, b₂, hb₂, _, rfl⟩
  rw [zero_mul, zero_add]
  exact hmem b₂ hb₂

/-- **Right-degenerate coefficient base case** ($m \ge 1, \ell = 0$): every infinite subset
$A \subseteq \mathbb{N}$ contains `orderedDilatedSumset m 0 B + t` for some infinite subset
$B \subseteq \{n \in \mathbb{N} \mid 1 \le n\}$ and some shift $t \ge 1$. -/
theorem exists_orderedDilatedSumset_translate_zero_right {m : ℕ} (hm : 1 ≤ m) {A : Set ℕ}
    (hA : A.Infinite) :
    ∃ B : Set ℕ, B.Infinite ∧ (∀ b ∈ B, 1 ≤ b) ∧
      ∃ t : ℕ, 1 ≤ t ∧ ∀ x ∈ orderedDilatedSumset m 0 B, x + t ∈ A := by
  obtain ⟨B, hB_inf, hB_pos, t, ht, hmem⟩ := exists_infinite_mul_add_subset hm hA
  refine ⟨B, hB_inf, hB_pos, t, ht, ?_⟩
  rintro _ ⟨b₁, hb₁, _, _, _, rfl⟩
  rw [zero_mul, add_zero]
  exact hmem b₁ hb₁

private lemma natIntervalCount_singleton_len (S : Set ℕ) (k : ℕ) [DecidablePred (· ∈ S)] :
    Dynamics.natIntervalCount S k 1 = if k ∈ S then 1 else 0 := by
  rw [Dynamics.natIntervalCount_def]
  have hico : Finset.Ico k (k + 1) = {k} := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [hico, Finset.filter_singleton]
  split_ifs <;> simp

private lemma natIntervalCount_mod_three_eq_one_three (a : ℕ) :
    Dynamics.natIntervalCount {n : ℕ | n % 3 = 1} a 3 = 1 := by
  classical
  have hsplit : Dynamics.natIntervalCount {n : ℕ | n % 3 = 1} a 3 =
      Dynamics.natIntervalCount {n : ℕ | n % 3 = 1} a 1 +
        Dynamics.natIntervalCount {n : ℕ | n % 3 = 1} (a + 1) 1 +
        Dynamics.natIntervalCount {n : ℕ | n % 3 = 1} (a + 2) 1 := by
    calc Dynamics.natIntervalCount {n : ℕ | n % 3 = 1} a 3
        = Dynamics.natIntervalCount {n : ℕ | n % 3 = 1} a (2 + 1) := rfl
      _ = Dynamics.natIntervalCount {n : ℕ | n % 3 = 1} a 2 +
            Dynamics.natIntervalCount {n : ℕ | n % 3 = 1} (a + 2) 1 :=
          Dynamics.natIntervalCount_add _ a 2 1
      _ = Dynamics.natIntervalCount {n : ℕ | n % 3 = 1} a 1 +
            Dynamics.natIntervalCount {n : ℕ | n % 3 = 1} (a + 1) 1 +
            Dynamics.natIntervalCount {n : ℕ | n % 3 = 1} (a + 2) 1 := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, Dynamics.natIntervalCount_add _ a 1 1]
  rw [hsplit, natIntervalCount_singleton_len, natIntervalCount_singleton_len,
    natIntervalCount_singleton_len]
  simp only [Set.mem_ofPred_eq]
  split_ifs <;> omega

private lemma natIntervalCount_mod_three_eq_one_mul (k m : ℕ) :
    Dynamics.natIntervalCount {n : ℕ | n % 3 = 1} k (3 * m) = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Dynamics.natIntervalCount_add, ih, natIntervalCount_mod_three_eq_one_three]

/-- The residue class $\{n \in \mathbb{N} \mid n \bmod 3 = 1\}$ has upper Banach density equal to
$1 / 3$. -/
theorem upperBanachDensityNat_setOf_mod_three_eq_one :
    Dynamics.upperBanachDensityNat {n : ℕ | n % 3 = 1} = 1 / 3 := by
  let A : Set ℕ := {n : ℕ | n % 3 = 1}
  have hmax : ∀ m : ℕ, Dynamics.maxNatIntervalCount A (3 * m) = m := fun m ↦ by
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [natIntervalCount_mod_three_eq_one_mul]
    · have h0 := Dynamics.natIntervalCount_le_maxNatIntervalCount A 0 (3 * m)
      rwa [natIntervalCount_mod_three_eq_one_mul] at h0
  have hsubseq : Filter.Tendsto (fun m : ℕ ↦ 3 * (m + 1)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun m ↦ by dsimp only [id_eq]; omega) Filter.tendsto_id
  have hlim : Filter.Tendsto
      (fun m : ℕ ↦ (Dynamics.maxNatIntervalCount A (3 * (m + 1)) : ℝ) /
        ((3 * (m + 1) : ℕ) : ℝ))
      Filter.atTop (nhds (Dynamics.upperBanachDensityNat A)) :=
    (Dynamics.tendsto_maxNatIntervalCount_div A).comp hsubseq
  have hconst : (fun m : ℕ ↦ (Dynamics.maxNatIntervalCount A (3 * (m + 1)) : ℝ) /
      ((3 * (m + 1) : ℕ) : ℝ)) = fun _ ↦ (1 / 3 : ℝ) := by
    ext m
    rw [hmax (m + 1)]
    have hpos : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  rw [hconst] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- The residue class $\{n \in \mathbb{N} \mid n \bmod 3 = 1\}$ has strictly positive upper Banach
density. -/
theorem upperBanachDensityNat_setOf_mod_three_eq_one_pos :
    0 < Dynamics.upperBanachDensityNat {n : ℕ | n % 3 = 1} := by
  rw [upperBanachDensityNat_setOf_mod_three_eq_one]
  norm_num

/-- **Necessity of the shift $t$ at positive upper Banach density**: although
$A = \{n \in \mathbb{N} \mid n \bmod 3 = 1\}$ has positive upper Banach density $1 / 3$, no
infinite subset $B \subseteq \mathbb{N}$ satisfies
`orderedDilatedSumset 1 2 B ⊆ {n : ℕ | n % 3 = 1}`. -/
theorem not_exists_infinite_orderedDilatedSumset_one_two_mod_three :
    ¬ ∃ B : Set ℕ, B.Infinite ∧ orderedDilatedSumset 1 2 B ⊆ {n : ℕ | n % 3 = 1} := by
  rintro ⟨B, hB, hsub⟩
  obtain ⟨r, _, hBr⟩ := exists_infinite_mod_eq (by decide : 1 ≤ 3) hB
  obtain ⟨b₁, hb₁B, hb₁r⟩ := hBr.nonempty
  obtain ⟨b₂, ⟨hb₂B, hb₂r⟩, hb₂gt⟩ := (hBr.sdiff (Set.finite_Iic b₁)).nonempty
  have hmem : 1 * b₁ + 2 * b₂ ∈ {n : ℕ | n % 3 = 1} :=
    hsub ⟨b₁, hb₁B, b₂, hb₂B, not_le.mp hb₂gt, rfl⟩
  rw [Set.mem_ofPred_eq] at hmem
  omega

/-- The lacunary geometric progression $\{3^k \mid k \in \mathbb{N}\}$ has upper Banach density
$0$. -/
theorem upperBanachDensityNat_range_three_pow :
    Dynamics.upperBanachDensityNat (Set.range (fun k : ℕ ↦ 3 ^ k)) = 0 := by
  refine Dynamics.upperBanachDensityNat_range_eq_zero_of_tendsto_sub_atTop ⟨0, ?_⟩ ?_
  · intro a _ b _ hab
    exact Nat.pow_lt_pow_right (by decide : 1 < 3) hab
  · refine Filter.tendsto_atTop_mono (fun n ↦ ?_) Filter.tendsto_id
    have hpow : n ≤ 3 ^ n := (Nat.lt_pow_self (by decide : 1 < 3)).le
    have hsucc : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [pow_succ]; ring
    dsimp only [id_eq]
    omega

/-- **Necessity of positive upper Banach density**: for the zero-density lacunary set
$A = \{3^k \mid k \in \mathbb{N}\}$, there do not exist an infinite subset
$B \subseteq \mathbb{N}$ and a shift $t \in \mathbb{N}$ such that
`orderedDilatedSumset 1 1 B + t ⊆ A`. -/
theorem not_exists_infinite_orderedDilatedSumset_one_one_translate_three_pow :
    ¬ ∃ B : Set ℕ, B.Infinite ∧
      ∃ t : ℕ, ∀ x ∈ orderedDilatedSumset 1 1 B, x + t ∈ Set.range (fun k : ℕ ↦ 3 ^ k) := by
  rintro ⟨B, hB, t, hsub⟩
  obtain ⟨b₁, hb₁⟩ := hB.nonempty
  obtain ⟨b₂, hb₂, hb₂gt⟩ := (hB.sdiff (Set.finite_Iic b₁)).nonempty
  have hb₁₂ : b₁ < b₂ := not_le.mp hb₂gt
  obtain ⟨b₃, hb₃, hb₃gt⟩ := (hB.sdiff (Set.finite_Iic (b₂ + t + 1))).nonempty
  have hb₂₃ : b₂ + t + 1 < b₃ := not_le.mp hb₃gt
  obtain ⟨a, ha⟩ := hsub (1 * b₁ + 1 * b₃) ⟨b₁, hb₁, b₃, hb₃, by omega, rfl⟩
  obtain ⟨c, hc⟩ := hsub (1 * b₂ + 1 * b₃) ⟨b₂, hb₂, b₃, hb₃, by omega, rfl⟩
  dsimp only at ha hc
  have hlt_pow : 3 ^ a < 3 ^ c := by omega
  have hac : a + 1 ≤ c :=
    Nat.succ_le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hlt_pow)
  have hpow_le : 3 ^ (a + 1) ≤ 3 ^ c := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hac
  rw [pow_succ, ha, hc] at hpow_le
  omega

end BaseCasesAndSharpness

section KousekTheorem

private lemma isFolnerSeq_int_Ico (a : ℕ → ℤ) :
    AddCommGroup.IsFolnerSeq (fun n : ℕ ↦ Finset.Ico (a n) (a n + ((n + 1 : ℕ) : ℤ))) := by
  rw [AddCommGroup.isFolnerSeq_iff_card_inter_image]
  refine ⟨fun n ↦ ⟨a n, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩, fun g ↦ ?_⟩
  have hcard : ∀ n : ℕ, (Finset.Ico (a n) (a n + ((n + 1 : ℕ) : ℤ))).card = n + 1 := fun n ↦ by
    rw [Int.card_Ico]
    omega
  have hlow : Filter.Tendsto
      (fun n : ℕ ↦ (1 : ℝ) - (g.natAbs : ℝ) / ((n + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 1) := by
    simpa only [sub_zero, Function.comp_apply] using tendsto_const_nhds.sub
      ((tendsto_const_div_atTop_nhds_zero_nat (g.natAbs : ℝ)).comp (Filter.tendsto_add_atTop_nat 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · refine (Filter.eventually_ge_atTop g.natAbs).mono fun n _ ↦ ?_
    set J := Finset.Ico (max (a n) (a n + g))
      (min (a n + ((n + 1 : ℕ) : ℤ)) (a n + ((n + 1 : ℕ) : ℤ) + g))
    have hsub : J ⊆ Finset.Ico (a n) (a n + ((n + 1 : ℕ) : ℤ)) ∩
        (Finset.Ico (a n) (a n + ((n + 1 : ℕ) : ℤ))).image (g + ·) := by
      intro z hz
      rw [Finset.mem_Ico] at hz
      rw [Finset.mem_inter, Finset.mem_Ico, Finset.mem_image]
      refine ⟨⟨(le_max_left _ _).trans hz.1, hz.2.trans_le (min_le_left _ _)⟩, z - g, ?_, by ring⟩
      rw [Finset.mem_Ico]
      have h1 := (le_max_right (a n) (a n + g)).trans hz.1
      have h2 := hz.2.trans_le (min_le_right (a n + ((n + 1 : ℕ) : ℤ))
        (a n + ((n + 1 : ℕ) : ℤ) + g))
      omega
    have hJcard : n + 1 - g.natAbs ≤ J.card := by
      rw [Int.card_Ico]
      omega
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [hcard n]
    have hstep : 1 - (g.natAbs : ℝ) / ((n + 1 : ℕ) : ℝ) =
        (((n + 1 - g.natAbs : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), sub_div, div_self hpos.ne']
    rw [hstep]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (hJcard.trans (Finset.card_le_card hsub))) hpos.le
  · refine .of_forall fun n ↦ ?_
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [hcard n, div_le_one hpos]
    exact Nat.cast_le.mpr ((Finset.card_le_card Finset.inter_subset_left).trans_eq (hcard n))

private lemma upperBanachDensityNat_le_upperBanachDensity_int (A : Set ℕ) :
    Dynamics.upperBanachDensityNat A ≤
      AddCommGroup.upperBanachDensity ((Nat.cast : ℕ → ℤ) '' A) := by
  classical
  set Aℤ : Set ℤ := (Nat.cast : ℕ → ℤ) '' A
  choose a ha using fun n : ℕ ↦ Dynamics.exists_intIntervalCount_eq_maxIntIntervalCount Aℤ (n + 1)
  set Φ : ℕ → Finset ℤ := fun n ↦ Finset.Ico (a n) (a n + ((n + 1 : ℕ) : ℤ))
  have hΦ : AddCommGroup.IsFolnerSeq Φ := isFolnerSeq_int_Ico a
  have hrel : ∀ n : ℕ, AddCommGroup.folnerRelDensity (Φ n) Aℤ =
      (Dynamics.maxNatIntervalCount A (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) := fun n ↦ by
    rw [AddCommGroup.folnerRelDensity_eq_card_filter_div,
      show ((Φ n).filter (· ∈ Aℤ)).card = Dynamics.intIntervalCount Aℤ (a n) (n + 1) from
        (Dynamics.intIntervalCount_def Aℤ (a n) (n + 1)).symm,
      ha n, Dynamics.maxIntIntervalCount_natCast_image, Int.card_Ico]
    congr 2
    omega
  have hlim : Filter.Tendsto (fun n : ℕ ↦ AddCommGroup.folnerRelDensity (Φ n) Aℤ) Filter.atTop
      (nhds (Dynamics.upperBanachDensityNat A)) := by
    simp_rw [hrel]
    exact (Dynamics.tendsto_maxNatIntervalCount_div A).comp (Filter.tendsto_add_atTop_nat 1)
  calc Dynamics.upperBanachDensityNat A
      = AddCommGroup.folnerUpperDensity Φ Aℤ :=
        (AddCommGroup.folnerUpperDensity_eq_of_tendsto hlim).symm
    _ ≤ AddCommGroup.upperBanachDensity Aℤ :=
        AddCommGroup.folnerUpperDensity_le_upperBanachDensity hΦ Aℤ

private lemma iterate_unit_vadd {X : Type*} [AddAction ℤ X] (r : ℕ) (x : X) :
    ((fun y : X ↦ (1 : ℤ) +ᵥ y)^[r]) x = (r : ℤ) +ᵥ x := by
  induction r generalizing x with
  | zero => simp [zero_vadd]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, ← add_vadd]
    congr 1
    push_cast
    ring

/-- **Kousek's Asymmetric Ordered Sumset Theorem** (Kousek 2026, *Forum Math. Sigma* 14,
Paper No. e7, Theorem 1.2): for all integers `m ≥ 1` and `ℓ ≥ 1` and every subset `A ⊆ ℕ` of
positive upper Banach density, there exist an infinite subset `B ⊆ {n : ℕ | 1 ≤ n}` and a shift
`t ≥ 1` such that `{m * b₁ + ℓ * b₂ | b₁, b₂ ∈ B, b₁ < b₂} + t ⊆ A`. -/
theorem kousek_asymmetric_ordered_sumset_translate {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    {A : Set ℕ} (hA : 0 < Dynamics.upperBanachDensityNat A) :
    ∃ B : Set ℕ, B.Infinite ∧ (∀ b ∈ B, 1 ≤ b) ∧
      ∃ t : ℕ, 1 ≤ t ∧ ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ < b₂ → m * b₁ + ℓ * b₂ + t ∈ A := by
  set Aℤ : Set ℤ := (Nat.cast : ℕ → ℤ) '' A
  have hAℤ : 0 < AddCommGroup.upperBanachDensity Aℤ :=
    hA.trans_le (upperBanachDensityNat_le_upperBanachDensity_int A)
  obtain ⟨X, mX, cX, msX, bX, aX, cvX, μ, E, Ψ, a, hprob, herg, hE, hμE, _, hgen, hA_eq⟩ :=
    MeasureTheory.exists_ergodic_clopen_generic_correspondence_of_upperBanachDensity_pos ℤ hAℤ
  have hnonneg : ∀ z : ℤ, z +ᵥ a ∈ E → 0 ≤ z := fun z hz ↦ by
    have hzA : z ∈ Aℤ := by rwa [hA_eq]
    rcases hzA with ⟨n, _, rfl⟩
    exact Nat.cast_nonneg n
  obtain ⟨x₁, x₂, t, ht1, _, htx₂, hprog⟩ :=
    MeasureTheory.exists_asymmetricErdosProgression_of_nonneg_returns μ hgen hE.isOpen hμE
      hm hℓ hnonneg
  obtain ⟨B, hB_inf, hB_pos, -, hB_pair⟩ :=
    hprog.exists_infinite_orderedDilated_return (continuous_const_vadd (1 : ℤ)) isOpen_univ
      (hE.isOpen.preimage (continuous_const_vadd (t : ℤ))) (Set.mem_univ x₁) htx₂
  refine ⟨B, hB_inf, hB_pos, t, ht1, fun b₁ hb₁ b₂ hb₂ hlt ↦ ?_⟩
  have hmem := hB_pair b₁ hb₁ b₂ hb₂ hlt
  rw [Set.mem_preimage, iterate_unit_vadd, ← add_vadd] at hmem
  have hcast_eq : (t : ℤ) + ((m * b₁ + ℓ * b₂ : ℕ) : ℤ) =
      ((m * b₁ + ℓ * b₂ + t : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hcast_eq] at hmem
  have hmem_Aℤ : ((m * b₁ + ℓ * b₂ + t : ℕ) : ℤ) ∈ Aℤ := by rwa [hA_eq]
  rcases hmem_Aℤ with ⟨n, hnA, hn_eq⟩
  exact Nat.cast_injective hn_eq ▸ hnA

/-- For every nonzero pair of nonnegative integer weights $(m, \ell) \ne (0, 0)$ and every subset
$A \subseteq \mathbb{N}$ of positive upper Banach density, there exist an infinite subset
$B \subseteq \{n \in \mathbb{N} \mid 1 \le n\}$ and a shift $t \ge 1$ such that
`orderedDilatedSumset m ℓ B + t ⊆ A`. -/
theorem exists_orderedDilatedSumset_translate {m ℓ : ℕ} (hmℓ : m ≠ 0 ∨ ℓ ≠ 0)
    {A : Set ℕ} (hA : 0 < Dynamics.upperBanachDensityNat A) :
    ∃ B : Set ℕ, B.Infinite ∧ (∀ b ∈ B, 1 ≤ b) ∧
      ∃ t : ℕ, 1 ≤ t ∧ ∀ x ∈ orderedDilatedSumset m ℓ B, x + t ∈ A := by
  rcases eq_or_ne m 0 with rfl | hm0
  · have hℓ : 1 ≤ ℓ := by rcases hmℓ with hm | hℓ <;> omega
    exact exists_orderedDilatedSumset_translate_zero_left hℓ
      (Dynamics.infinite_of_upperBanachDensityNat_pos hA)
  · rcases eq_or_ne ℓ 0 with rfl | hℓ0
    · exact exists_orderedDilatedSumset_translate_zero_right (Nat.pos_of_ne_zero hm0)
        (Dynamics.infinite_of_upperBanachDensityNat_pos hA)
    · obtain ⟨B, hB_inf, hB_pos, t, ht, hsum⟩ :=
        kousek_asymmetric_ordered_sumset_translate (Nat.pos_of_ne_zero hm0)
          (Nat.pos_of_ne_zero hℓ0) hA
      refine ⟨B, hB_inf, hB_pos, t, ht, ?_⟩
      rintro _ ⟨b₁, hb₁, b₂, hb₂, hlt, rfl⟩
      exact hsum b₁ hb₁ b₂ hb₂ hlt

/-- Every subset $A \subseteq \mathbb{N}$ of strictly positive upper natural density contains
`orderedDilatedSumset m ℓ B + t` for some infinite subset
$B \subseteq \{n \in \mathbb{N} \mid 1 \le n\}$ and some shift $t \ge 1$ whenever
$(m, \ell) \ne (0, 0)$. -/
theorem exists_orderedDilatedSumset_translate_of_upperNaturalDensity_pos {m ℓ : ℕ}
    (hmℓ : m ≠ 0 ∨ ℓ ≠ 0) {A : Set ℕ} (hA : 0 < Dynamics.upperNaturalDensity A) :
    ∃ B : Set ℕ, B.Infinite ∧ (∀ b ∈ B, 1 ≤ b) ∧
      ∃ t : ℕ, 1 ≤ t ∧ ∀ x ∈ orderedDilatedSumset m ℓ B, x + t ∈ A :=
  exists_orderedDilatedSumset_translate hmℓ
    (hA.trans_le (Dynamics.upperNaturalDensity_le_upperBanachDensityNat A))

end KousekTheorem

end Nat
