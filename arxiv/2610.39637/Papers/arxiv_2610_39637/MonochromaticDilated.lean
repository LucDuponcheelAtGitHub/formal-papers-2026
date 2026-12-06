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

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2610_39637.MonochromaticDilatedLemmas

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Monochromatic Dilated Sumsets and Question 3.20 (`arXiv:2610.39637v1`, §9.1)

This module completes the formalization of Subsection 9.1 (`sections/integers_A2.tex`, lines
283–471) of Shisheng Li and Yong Su, *Solutions to several problems on infinite sumset
configurations* (`arXiv:2610.39637v1`):

* `stronglyBadDyadicSet r` and `thm_320A`: for `r ≥ 3` and the dyadic `r`-colouring
  `dyadicLogColoring r`, every integer `m` with `2^k < m < 2^{k+1}` (`k ≥ 1`, `r ∤ k`, `r ∤ k + 1`)
  is strongly bad; this set has harmonic logarithmic density `1 - 2 / r` (`upperHarmonicLogDensity`
  and `lowerHarmonicLogDensity` both equal `1 - 2 / r`) and contains infinitely many primes.
* `lucas` and `thm_320B`: (i) Lucas numbers `L_1 = 1, L_2 = 3, L_{n+1} = L_n + L_{n-1}` are bad for
  `logBaseColoring Real.goldenRatio 2` for all odd `n ≥ 3`, and for every `q ∈ posNatSet`
  infinitely many odd `n ≥ 3` satisfy `L_n ≡ 1 (mod q)`; (ii) there exists `ρ ∈ (3 / 2, 2)` for
  which infinitely many primes are bad under `logBaseColoring ρ 2`.
* `cor_320` and `not_question_320`, `not_question_320_ge_two`, `not_question_320_prime`: negative
  resolution of Question 3.20 for every number `r ≥ 2` of colours, both literally (`m ∈ posNatSet`),
  restricted to `m ≥ 2`, and restricted to prime multipliers `m ∈ primeNatSet`.

All proofs in this module rely only on standard Lean axioms.

## Source correspondence
* `sections/integers_A2.tex` (`\label{IA:sec:q320}`, lines 291–467):
  `\label{IA:q:320}` (`Question320`), `\label{IA:thm:320A}` (`thm_320A`),
  `\label{IA:thm:320B}` (`\label{IA:it:lucas}`, `thm_320B`),
  `\label{IA:cor:320}` (`cor_320`, `not_question_320`).

## Formalization Notes
None.
-/

public section

open Filter Topology

namespace Papers.arxiv_2610_39637

/-! ### 1. Dyadic Strongly Bad Multipliers and Logarithmic Density (`thm_320A`) -/

/-- Set of integers `m` lying strictly inside an admissible dyadic block `(2^k, 2^{k+1})` with
`k ≥ 1`, `r ∤ k`, and `r ∤ (k + 1)`. -/
def stronglyBadDyadicSet (r : ℕ) : Set ℕ :=
  {m : ℕ | ∃ k : ℕ, 1 ≤ k ∧ 2 ^ k < m ∧ m < 2 ^ (k + 1) ∧ ¬ r ∣ k ∧ ¬ r ∣ (k + 1)}

lemma stronglyBadDyadicSet_def (r : ℕ) :
    stronglyBadDyadicSet r =
      {m : ℕ | ∃ k : ℕ, 1 ≤ k ∧ 2 ^ k < m ∧ m < 2 ^ (k + 1) ∧ ¬ r ∣ k ∧ ¬ r ∣ (k + 1)} := by
  rfl

@[simp, grind =]
lemma mem_stronglyBadDyadicSet_iff {r m : ℕ} :
    m ∈ stronglyBadDyadicSet r ↔
      ∃ k : ℕ, 1 ≤ k ∧ 2 ^ k < m ∧ m < 2 ^ (k + 1) ∧ ¬ r ∣ k ∧ ¬ r ∣ (k + 1) := by
  rfl

/-- Every element of `stronglyBadDyadicSet r` is at least `3`, hence belongs to `posNatSet`. -/
theorem stronglyBadDyadicSet_subset_posNatSet (r : ℕ) :
    stronglyBadDyadicSet r ⊆ posNatSet := by
  rintro m ⟨k, hk1, hkm, -, -, -⟩
  have hpow : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
  exact mem_posNatSet_iff.mpr (by omega)

/-- First claim of `thm_320A`: every `m ∈ stronglyBadDyadicSet r` is strongly bad for
`dyadicLogColoring r`. -/
theorem thm_320A_stronglyBad (r : ℕ) [NeZero r] {m : ℕ} (hm : m ∈ stronglyBadDyadicSet r) :
    IsStronglyBadMultiplier (dyadicLogColoring r) m := by
  obtain ⟨k, hk1, hkm, hmk, hr0, hr1⟩ := hm
  have hm2 : 2 ≤ m := by
    have hpow : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
    omega
  have hlog : Nat.log 2 m = k := Nat.log_eq_of_pow_le_of_lt_pow hkm.le hmk
  have hfl : logFloor 2 m = (k : ℤ) := by
    rw [logFloor_two_eq_natLog, hlog]
  rw [dyadicLogColoring_eq_logBaseColoring]
  refine prop_320A (by norm_num : (1 : ℝ) < 2) r hm2 ?_ ?_ ?_
  · intro z hz
    have hzk : z = (k : ℤ) := by
      have hfl' := hfl
      rw [logFloor_def, hz, Int.floor_intCast] at hfl'
      exact hfl'
    rw [hzk] at hz
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h2 := Real.rpow_logb (b := 2) (x := (m : ℝ)) (by norm_num) (by norm_num) hm_pos
    rw [hz, Real.rpow_intCast, zpow_natCast] at h2
    have heq : 2 ^ k = m := by exact_mod_cast h2
    omega
  · rw [hfl]
    exact_mod_cast hr0
  · rw [hfl]
    exact_mod_cast hr1

/-- Third claim of `thm_320A`: for `r ≥ 3`, `stronglyBadDyadicSet r` contains infinitely many
primes. -/
theorem thm_320A_primes {r : ℕ} (hr : 3 ≤ r) :
    (stronglyBadDyadicSet r ∩ primeNatSet).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun a ↦ ?_
  set k := r * a + 1
  have hk1 : 1 ≤ k := by omega
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ k) (by positivity)
  have hpne : p ≠ 2 ^ (k + 1) := by
    rintro rfl
    have hpow := Nat.Prime.eq_one_of_pow hp
    omega
  have hp3 : p < 2 ^ (k + 1) := by
    rw [pow_succ']
    omega
  refine ⟨p, ⟨⟨k, hk1, hp1, hp3, ?_, ?_⟩, mem_primeNatSet_iff.mpr hp⟩, ?_⟩
  · intro hdvd
    rw [Nat.dvd_add_right (dvd_mul_right r a)] at hdvd
    have hle := Nat.le_of_dvd one_pos hdvd
    omega
  · intro hdvd
    have hk_add : k + 1 = r * a + 2 := by omega
    rw [hk_add, Nat.dvd_add_right (dvd_mul_right r a)] at hdvd
    have hle := Nat.le_of_dvd two_pos hdvd
    omega
  · have h1 : a < 2 ^ a := Nat.lt_two_pow_self
    have hak : a ≤ k := by dsimp only [k]; nlinarith
    have h2 : 2 ^ a ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hak
    omega

private abbrev admDyadic (r k : ℕ) : Prop :=
  ¬ r ∣ k ∧ ¬ r ∣ (k + 1)

private noncomputable def admInd (r k : ℕ) : ℝ := by
  classical exact if admDyadic r k then 1 else 0

private lemma mem_stronglyBadDyadicSet_of_Ico {r n k : ℕ} (h1 : 2 ^ k ≤ n)
    (h2 : n < 2 ^ (k + 1)) :
    n ∈ stronglyBadDyadicSet r ↔ 2 ^ k < n ∧ admDyadic r k := by
  constructor
  · rintro ⟨k', -, hlt, hlt2, h0, h1'⟩
    have e1 : Nat.log 2 n = k' := Nat.log_eq_of_pow_le_of_lt_pow hlt.le hlt2
    have e2 : Nat.log 2 n = k := Nat.log_eq_of_pow_le_of_lt_pow h1 h2
    rw [e1] at e2
    subst e2
    exact ⟨hlt, h0, h1'⟩
  · rintro ⟨hlt, h0, h1'⟩
    have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · exact absurd (dvd_zero r) h0
      · exact hpos
    exact ⟨k, hk, hlt, h2, h0, h1'⟩

private noncomputable def wtDyadic (r n : ℕ) : ℝ :=
  (stronglyBadDyadicSet r).indicator (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) n

private lemma wtDyadic_nonneg (r n : ℕ) : 0 ≤ wtDyadic r n := by
  classical
  rw [wtDyadic, Set.indicator_apply]
  split_ifs <;> positivity

private noncomputable def tsumDyadic (r N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, wtDyadic r n

private lemma tsumDyadic_mono (r : ℕ) {M N : ℕ} (h : M ≤ N) :
    tsumDyadic r M ≤ tsumDyadic r N :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun i _ _ ↦ wtDyadic_nonneg r i

private lemma tsumDyadic_nonneg (r N : ℕ) : 0 ≤ tsumDyadic r N :=
  Finset.sum_nonneg fun i _ ↦ wtDyadic_nonneg r i

private noncomputable def cBlockDyadic (k : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), (1 : ℝ) / (n : ℝ) - 1 / ((2 ^ k : ℕ) : ℝ)

private lemma block_sum_dyadic (r k : ℕ) :
    ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), wtDyadic r n = admInd r k * cBlockDyadic k := by
  classical
  have h : ∀ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
      wtDyadic r n =
        admInd r k * ((1 : ℝ) / (n : ℝ) - if n = 2 ^ k then (1 : ℝ) / (n : ℝ) else 0) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hiff := mem_stronglyBadDyadicSet_of_Ico hn.1 hn.2 (r := r)
    simp only [wtDyadic, Set.indicator, admInd]
    by_cases ha : admDyadic r k <;> by_cases hn0 : n = 2 ^ k
    · subst hn0
      simp [hiff]
    · have hlt : 2 ^ k < n := lt_of_le_of_ne hn.1 (Ne.symm hn0)
      simp [hiff, hn0, hlt]
    · simp [hiff, ha]
    · simp [hiff, ha]
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  have hmem : 2 ^ k ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)) :=
    Finset.mem_Ico.mpr ⟨le_rfl, Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k)⟩
  simp only [hmem, ↓reduceIte, cBlockDyadic]

private lemma tsumDyadic_pow (r K : ℕ) :
    tsumDyadic r (2 ^ K) = ∑ k ∈ Finset.range K, admInd r k * cBlockDyadic k := by
  induction K with
  | zero => simp [tsumDyadic, wtDyadic, Set.indicator]
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih, ← block_sum_dyadic, tsumDyadic, tsumDyadic,
      ← Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K))]

private noncomputable def fhHarmonic (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (1 : ℝ) / (i : ℝ)

private lemma harmonic_eq_fhHarmonic (n : ℕ) :
    (harmonic n : ℝ) = fhHarmonic n + 1 / (n : ℝ) := by
  have h1 : fhHarmonic (n + 1) = fhHarmonic n + 1 / (n : ℝ) := by
    rw [fhHarmonic, Finset.sum_range_succ]
    rfl
  have h2 : fhHarmonic (n + 1) = ∑ i ∈ Finset.range n, (1 : ℝ) / ((i + 1 : ℕ) : ℝ) := by
    rw [fhHarmonic, Finset.sum_range_succ']
    simp
  rw [← h1, h2, harmonic]
  push_cast
  simp

private lemma tendsto_fhHarmonic_sub_log :
    Tendsto (fun n : ℕ ↦ fhHarmonic n - Real.log (n : ℝ)) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
  have h := Real.tendsto_harmonic_sub_log.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [sub_zero] at h
  refine h.congr fun n ↦ ?_
  rw [harmonic_eq_fhHarmonic]
  ring

private lemma tendsto_two_pow_nat : Tendsto (fun k : ℕ ↦ 2 ^ k) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦
    ⟨b, fun a ha ↦ Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) ha)⟩

private lemma cBlockDyadic_eq (k : ℕ) :
    cBlockDyadic k =
      (fhHarmonic (2 ^ (k + 1)) - Real.log ((2 ^ (k + 1) : ℕ) : ℝ)) -
        (fhHarmonic (2 ^ k) - Real.log ((2 ^ k : ℕ) : ℝ)) +
        Real.log 2 - 1 / ((2 ^ k : ℕ) : ℝ) := by
  rw [cBlockDyadic,
    Finset.sum_Ico_eq_sub _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))]
  push_cast
  rw [Real.log_pow, Real.log_pow, fhHarmonic, fhHarmonic]
  push_cast
  ring

private lemma tendsto_cBlockDyadic : Tendsto cBlockDyadic atTop (𝓝 (Real.log 2)) := by
  have h1 := tendsto_fhHarmonic_sub_log.comp (tendsto_two_pow_nat.comp (tendsto_add_atTop_nat 1))
  have h2 := tendsto_fhHarmonic_sub_log.comp tendsto_two_pow_nat
  have h3 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp tendsto_two_pow_nat
  have h := ((h1.sub h2).add_const (Real.log 2)).sub h3
  simp only [sub_self, zero_add, sub_zero] at h
  exact h.congr fun k ↦ (cBlockDyadic_eq k).symm

private noncomputable def cntAdm (r K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, admInd r k

private lemma admInd_nonneg (r k : ℕ) : 0 ≤ admInd r k := by
  classical
  unfold admInd
  split_ifs <;> norm_num

private lemma admInd_le_one (r k : ℕ) : admInd r k ≤ 1 := by
  classical
  unfold admInd
  split_ifs <;> norm_num

private lemma cntAdm_mono (r : ℕ) {M N : ℕ} (h : M ≤ N) : cntAdm r M ≤ cntAdm r N :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun i _ _ ↦ admInd_nonneg r i

private lemma admInd_add_mul (r t i : ℕ) : admInd r (r * t + i) = admInd r i := by
  classical
  simp only [admInd, admDyadic, add_assoc, Nat.dvd_add_right (dvd_mul_right r t)]

private lemma sum_admInd_block {r : ℕ} (hr : 2 ≤ r) :
    ∑ i ∈ Finset.range r, admInd r i = (r : ℝ) - 2 := by
  classical
  have hfilt : (Finset.range r).filter (fun i ↦ admDyadic r i) = Finset.Ioo 0 (r - 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo, admDyadic]
    constructor
    · rintro ⟨hi, h0, h1⟩
      refine ⟨Nat.pos_of_ne_zero fun h ↦ h0 (h ▸ dvd_zero r), ?_⟩
      by_contra hc
      exact h1 (by rw [show i + 1 = r by omega])
    · rintro ⟨h0, h1⟩
      refine ⟨by omega, fun h ↦ ?_, fun h ↦ ?_⟩
      · have hle := Nat.le_of_dvd h0 h
        omega
      · have hle := Nat.le_of_dvd (by omega) h
        omega
  simp only [admInd]
  rw [Finset.sum_boole, hfilt, Nat.card_Ioo, show r - 1 - 0 - 1 = r - 2 by omega, Nat.cast_sub hr]
  push_cast
  ring

private lemma cntAdm_mul {r : ℕ} (hr : 2 ≤ r) (t : ℕ) :
    cntAdm r (r * t) = ((r : ℝ) - 2) * (t : ℝ) := by
  induction t with
  | zero => simp [cntAdm]
  | succ t ih =>
    rw [cntAdm, mul_add, mul_one, Finset.sum_range_add, ← cntAdm, ih]
    simp only [admInd_add_mul]
    rw [sum_admInd_block hr]
    push_cast
    ring

private lemma tendsto_cntAdm {r : ℕ} (hr : 3 ≤ r) :
    Tendsto (fun K : ℕ ↦ cntAdm r K * (K : ℝ)⁻¹) atTop (𝓝 (((r : ℝ) - 2) / (r : ℝ))) := by
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr2 : (0 : ℝ) ≤ (r : ℝ) - 2 := by
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hlim := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlo : Tendsto (fun K : ℕ ↦ ((r : ℝ) - 2) / (r : ℝ) - ((r : ℝ) - 2) * (K : ℝ)⁻¹) atTop
      (𝓝 (((r : ℝ) - 2) / (r : ℝ))) := by
    simpa using (hlim.const_mul ((r : ℝ) - 2)).const_sub (((r : ℝ) - 2) / (r : ℝ))
  have hhi : Tendsto (fun K : ℕ ↦ ((r : ℝ) - 2) / (r : ℝ) + ((r : ℝ) - 2) * (K : ℝ)⁻¹) atTop
      (𝓝 (((r : ℝ) - 2) / (r : ℝ))) := by
    simpa using (hlim.const_mul ((r : ℝ) - 2)).const_add (((r : ℝ) - 2) / (r : ℝ))
  have key : ∀ K : ℕ, 0 < K →
      ((r : ℝ) - 2) * ((K : ℝ) - (r : ℝ)) ≤ (r : ℝ) * cntAdm r K ∧
      (r : ℝ) * cntAdm r K ≤ ((r : ℝ) - 2) * ((K : ℝ) + (r : ℝ)) := by
    intro K _
    have h1 : r * (K / r) ≤ K := Nat.mul_div_le K r
    have h2 : K < r * (K / r) + r := by
      have hdiv := Nat.div_add_mod K r
      have hmod := Nat.mod_lt K (by omega : 0 < r)
      omega
    have h3 : K ≤ r * (K / r + 1) := by
      rw [mul_add, mul_one]
      omega
    have c1 := cntAdm_mono r h1
    have c2 := cntAdm_mono r h3
    rw [cntAdm_mul (by omega)] at c1 c2
    generalize K / r = t at *
    have h1R : (r : ℝ) * (t : ℝ) ≤ (K : ℝ) := by exact_mod_cast h1
    have h2R : (K : ℝ) < (r : ℝ) * (t : ℝ) + (r : ℝ) := by exact_mod_cast h2
    push_cast at c1 c2
    constructor <;> nlinarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with K hK
    have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    obtain ⟨k1, -⟩ := key K hK
    rw [← sub_nonneg]
    have e : cntAdm r K * (K : ℝ)⁻¹ - (((r : ℝ) - 2) / (r : ℝ) - ((r : ℝ) - 2) * (K : ℝ)⁻¹) =
        ((r : ℝ) * cntAdm r K - ((r : ℝ) - 2) * ((K : ℝ) - (r : ℝ))) / ((r : ℝ) * (K : ℝ)) := by
      field_simp
    rw [e]
    exact div_nonneg (by linarith) (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with K hK
    have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    obtain ⟨-, k2⟩ := key K hK
    rw [← sub_nonneg]
    have e : ((r : ℝ) - 2) / (r : ℝ) + ((r : ℝ) - 2) * (K : ℝ)⁻¹ - cntAdm r K * (K : ℝ)⁻¹ =
        (((r : ℝ) - 2) * ((K : ℝ) + (r : ℝ)) - (r : ℝ) * cntAdm r K) / ((r : ℝ) * (K : ℝ)) := by
      field_simp
    rw [e]
    exact div_nonneg (by linarith) (by positivity)

private lemma tendsto_tsumDyadic_pow {r : ℕ} (hr : 3 ≤ r) :
    Tendsto (fun K : ℕ ↦ tsumDyadic r (2 ^ K) * (K : ℝ)⁻¹) atTop
      (𝓝 (Real.log 2 * (((r : ℝ) - 2) / (r : ℝ)))) := by
  set u : ℕ → ℝ := fun k ↦ admInd r k * (cBlockDyadic k - Real.log 2)
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have h := (tendsto_cBlockDyadic.sub_const (Real.log 2)).norm
    rw [sub_self, norm_zero] at h
    refine squeeze_zero_norm (fun k ↦ ?_) h
    dsimp only [u]
    rw [norm_mul]
    have hnorm : ‖admInd r k‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (admInd_nonneg r k)]
      exact admInd_le_one r k
    nlinarith [norm_nonneg (cBlockDyadic k - Real.log 2), norm_nonneg (admInd r k)]
  have h := ((tendsto_cntAdm hr).const_mul (Real.log 2)).add hu0.cesaro
  rw [add_zero] at h
  refine h.congr fun K ↦ ?_
  rw [tsumDyadic_pow, cntAdm]
  simp only [u, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

private lemma tendsto_natLog_two : Tendsto (fun N : ℕ ↦ Nat.log 2 N) atTop atTop :=
  tendsto_atTop_atTop.mpr fun M ↦ ⟨2 ^ M, fun _ hN ↦ Nat.le_log_of_pow_le (by norm_num) hN⟩

/-- Convergence of the normalized harmonic partial sums of `stronglyBadDyadicSet r` to
`1 - 2 / r` for `r ≥ 3` (`thm_320A`, second claim). -/
theorem thm_320A_tendsto_logDensity {r : ℕ} (hr : 3 ≤ r) :
    Tendsto (fun N : ℕ ↦ harmonicPrefixSum (stronglyBadDyadicSet r) N / Real.log (N : ℝ))
      atTop (𝓝 (1 - 2 / (r : ℝ))) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have ha := tendsto_tsumDyadic_pow hr
  have hval : Real.log 2 * (((r : ℝ) - 2) / (r : ℝ)) * 1 / Real.log 2 = 1 - 2 / (r : ℝ) := by
    field_simp
  have hlo : Tendsto (fun K : ℕ ↦ tsumDyadic r (2 ^ K) / (((K : ℝ) + 1) * Real.log 2)) atTop
      (𝓝 (1 - 2 / (r : ℝ))) := by
    have h := (ha.mul (tendsto_natCast_div_add_atTop (1 : ℝ))).div_const (Real.log 2)
    rw [hval] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    field_simp
  have hhi : Tendsto (fun K : ℕ ↦ tsumDyadic r (2 ^ (K + 1)) / ((K : ℝ) * Real.log 2)) atTop
      (𝓝 (1 - 2 / (r : ℝ))) := by
    have ha' := (tendsto_add_atTop_iff_nat 1).mpr ha
    have h1 : Tendsto (fun K : ℕ ↦ 1 + (K : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
    have h := (ha'.mul h1).div_const (Real.log 2)
    rw [hval] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    push_cast
    field_simp
  have hsum : ∀ N : ℕ, harmonicPrefixSum (stronglyBadDyadicSet r) N = tsumDyadic r (N + 1) := by
    intro N
    rw [harmonicPrefixSum_def, tsumDyadic, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N)]
    have h0 : wtDyadic r 0 = 0 := by
      unfold wtDyadic
      rw [Set.indicator_of_notMem]
      rintro hmem
      have hpos := mem_posNatSet_iff.mp (stronglyBadDyadicSet_subset_posNatSet r hmem)
      omega
    rw [h0, zero_add]
    simp only [Nat.succ_eq_add_one, zero_add, Finset.Ico_add_one_right_eq_Icc]
    rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlo.comp tendsto_natLog_two)
    (hhi.comp tendsto_natLog_two) ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop 2] with N hN
    simp only [Function.comp_def, hsum]
    set K := Nat.log 2 N
    have hK1 : 1 ≤ K := Nat.log_pos (by norm_num) hN
    have hp1 : 2 ^ K ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hp2 : N < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hlogN1 : (K : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hp1)
    have hlogN2 : Real.log (N : ℝ) < ((K : ℝ) + 1) * Real.log 2 := by
      rw [← Nat.cast_succ, ← Real.log_pow]
      exact Real.log_lt_log hNR (by exact_mod_cast hp2)
    have hlogN0 : 0 < Real.log (N : ℝ) := by nlinarith
    have hT1 := tsumDyadic_mono r (by omega : 2 ^ K ≤ N + 1)
    have hT2 := tsumDyadic_mono r (by omega : N + 1 ≤ 2 ^ (K + 1))
  · exact div_le_div₀ (tsumDyadic_nonneg r _) hT1 hlogN0 hlogN2.le
  · exact div_le_div₀ (tsumDyadic_nonneg r _) hT2 (by positivity) hlogN1

/-- Both upper and lower harmonic logarithmic densities of `stronglyBadDyadicSet r` equal
`1 - 2 / r` when `r ≥ 3`. -/
theorem thm_320A_logDensity {r : ℕ} (hr : 3 ≤ r) :
    upperHarmonicLogDensity (stronglyBadDyadicSet r) = 1 - 2 / (r : ℝ) ∧
    lowerHarmonicLogDensity (stronglyBadDyadicSet r) = 1 - 2 / (r : ℝ) := by
  have ht := thm_320A_tendsto_logDensity hr
  exact ⟨by rw [upperHarmonicLogDensity_def]; exact ht.limsup_eq,
    by rw [lowerHarmonicLogDensity_def]; exact ht.liminf_eq⟩

/-- Dyadic strongly bad multiplier theorem (`thm_320A`, Subsection 9.1): for `r ≥ 3` and
`dyadicLogColoring r`, every `m ∈ stronglyBadDyadicSet r` is strongly bad, the set
`stronglyBadDyadicSet r` has harmonic logarithmic density `1 - 2 / r`, and it contains infinitely
many primes. -/
theorem thm_320A (r : ℕ) [NeZero r] (hr : 3 ≤ r) :
    (∀ m ∈ stronglyBadDyadicSet r, IsStronglyBadMultiplier (dyadicLogColoring r) m) ∧
    Tendsto (fun N : ℕ ↦ harmonicPrefixSum (stronglyBadDyadicSet r) N / Real.log (N : ℝ))
      atTop (𝓝 (1 - 2 / (r : ℝ))) ∧
    upperHarmonicLogDensity (stronglyBadDyadicSet r) = 1 - 2 / (r : ℝ) ∧
    lowerHarmonicLogDensity (stronglyBadDyadicSet r) = 1 - 2 / (r : ℝ) ∧
    (stronglyBadDyadicSet r ∩ primeNatSet).Infinite := by
  obtain ⟨hup, hlow⟩ := thm_320A_logDensity hr
  exact ⟨fun _ hm ↦ thm_320A_stronglyBad r hm, thm_320A_tendsto_logDensity hr, hup, hlow,
    thm_320A_primes hr⟩

/-! ### 2. Lucas Numbers and Two-Colour Bad Multipliers (`thm_320B`) -/

/-- Lucas sequence `L_0 = 2`, `L_1 = 1`, `L_{n+2} = L_{n+1} + L_n` (so `L_1 = 1`, `L_2 = 3`,
`L_3 = 4`). -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

@[simp]
lemma lucas_zero : lucas 0 = 2 := by
  rfl

@[simp]
lemma lucas_one : lucas 1 = 1 := by
  rfl

@[simp]
lemma lucas_two : lucas 2 = 3 := by
  rfl

lemma lucas_add_two (n : ℕ) : lucas (n + 2) = lucas (n + 1) + lucas n := by
  rfl

/-- Binet identity `(lucas n : ℝ) = φ^n + ψ^n` in terms of `Real.goldenRatio` and
`Real.goldenConj`. -/
theorem lucas_binet (n : ℕ) :
    (lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => norm_num [lucas]
    | 1, _ => simp [lucas, Real.goldenRatio_add_goldenConj]
    | n + 2, ih =>
      rw [lucas_add_two]
      push_cast
      rw [ih (n + 1) (by omega), ih n (by omega)]
      have h1 : Real.goldenRatio ^ (n + 2) = Real.goldenRatio ^ n * Real.goldenRatio ^ 2 := by
        ring
      have h2 : Real.goldenConj ^ (n + 2) = Real.goldenConj ^ n * Real.goldenConj ^ 2 := by
        ring
      rw [h1, h2, Real.goldenRatio_sq, Real.goldenConj_sq]
      ring

private lemma lucas_ge_four {n : ℕ} (hn : 3 ≤ n) : 4 ≤ lucas n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ | 1, _ | 2, _ => omega
    | 3, _ => decide
    | n + 4, ih =>
      change 4 ≤ lucas (n + 3) + lucas (n + 2)
      have hprev := ih (n + 3) (by omega) (by omega)
      omega

private lemma lucas_lt_goldenRatio_pow {n : ℕ} (hn : Odd n) :
    (lucas n : ℝ) < Real.goldenRatio ^ n ∧ Real.goldenRatio ^ n < (lucas n : ℝ) + 1 := by
  rw [lucas_binet]
  have hneg : Real.goldenConj ^ n < 0 := hn.pow_neg Real.goldenConj_neg
  have habs : |Real.goldenConj| < 1 :=
    abs_lt.mpr ⟨Real.neg_one_lt_goldenConj, Real.goldenConj_neg.trans one_pos⟩
  have h1 : |Real.goldenConj ^ n| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) habs (by rintro rfl; simp at hn)
  have h2 := (abs_lt.mp h1).1
  constructor <;> linarith

/-- Part (i), first claim of `thm_320B`: for every odd `n ≥ 3`, `lucas n` is bad for
`logBaseColoring Real.goldenRatio 2`. -/
theorem thm_320B_lucas_bad {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) :
    IsBadMultiplier (logBaseColoring Real.goldenRatio 2) (lucas n) := by
  have h4 := lucas_ge_four hn3
  have h4R : (4 : ℝ) ≤ (lucas n : ℝ) := by exact_mod_cast h4
  obtain ⟨hl, hu⟩ := lucas_lt_goldenRatio_pow hn
  refine prop_320B (by omega) ?_ (j := (n : ℤ)) (by exact_mod_cast hn)
    (by rw [zpow_natCast]; exact hl) (by rw [zpow_natCast]; exact hu)
  have hφ : (1.6 : ℝ) < Real.goldenRatio := by
    rw [Real.goldenRatio]
    have h5 : (2.2 : ℝ) < √5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have hinv : 1 / (lucas n : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4R
  linarith

/-- Part (i), second claim of `thm_320B`: for every `q ∈ posNatSet`, infinitely many odd `n ≥ 3`
satisfy `lucas n ≡ 1 [MOD q]`. -/
theorem thm_320B_lucas_mod {q : ℕ} (hq : q ∈ posNatSet) :
    {n : ℕ | Odd n ∧ 3 ≤ n ∧ lucas n ≡ 1 [MOD q]}.Infinite := by
  have hq_pos : 0 < q := mem_posNatSet_iff.mp hq
  have : NeZero q := ⟨hq_pos.ne'⟩
  let T : Equiv.Perm (ZMod q × ZMod q) :=
    { toFun := fun p ↦ (p.2, p.1 + p.2)
      invFun := fun p ↦ (p.2 - p.1, p.1)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp }
  let v : ℕ → ZMod q × ZMod q := fun n ↦ ((lucas n : ZMod q), (lucas (n + 1) : ZMod q))
  have hv : ∀ n : ℕ, v n = (T ^ n) (v 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
      simp only [v, T, Equiv.coe_fn_mk, Prod.mk.injEq, true_and]
      rw [lucas_add_two]
      push_cast
      ring
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = orderOf T := ⟨orderOf T, rfl⟩
  have hP0 : 0 < P := hP ▸ orderOf_pos T
  have hTP : T ^ P = 1 := hP ▸ pow_orderOf_eq_one T
  have hper : ∀ t : ℕ, v (1 + 2 * P * t) = v 1 := by
    intro t
    have e : 1 + 2 * P * t = 1 + P * (2 * t) := by ring
    rw [hv, hv 1, e, pow_add, pow_mul, hTP, one_pow, mul_one]
  let f : ℕ → ℕ := fun t ↦ 1 + 2 * P * (t + 1)
  have hf : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    have hmul : 2 * P * (a + 1) = 2 * P * (b + 1) := by omega
    have heq := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 * P) hmul
    omega
  refine Set.infinite_of_injective_forall_mem hf fun t ↦ ?_
  refine ⟨⟨P * (t + 1), by dsimp only [f]; ring⟩, by dsimp only [f]; nlinarith, ?_⟩
  have hfst := congrArg Prod.fst (hper (t + 1))
  dsimp only [v] at hfst
  rw [← ZMod.natCast_eq_natCast_iff]
  simpa [lucas] using hfst

/-- Part (ii) of `thm_320B`: there exists `ρ ∈ (3 / 2, 2)` for which infinitely many primes are
bad under `logBaseColoring ρ 2`. -/
theorem thm_320B_primes :
    ∃ ρ : ℝ, 3 / 2 < ρ ∧ ρ < 2 ∧
      {p ∈ primeNatSet | IsBadMultiplier (logBaseColoring ρ 2) p}.Infinite := by
  obtain ⟨ρ, hρ1, hρ2, j, p, -, hp, h⟩ := lem_nested
  refine ⟨ρ, hρ1, hρ2, Set.infinite_of_injective_forall_mem hp.injective fun k ↦ ?_⟩
  obtain ⟨hj, hpr, h1, h2⟩ := h k
  have hpr_nat : Nat.Prime (p k) := mem_primeNatSet_iff.mp hpr
  refine ⟨hpr, prop_320B hpr_nat.two_le ?_ (j := (j k : ℤ)) (by exact_mod_cast hj)
    (by rw [zpow_natCast]; exact h1) (by rw [zpow_natCast]; exact h2)⟩
  have hp2 : (2 : ℝ) ≤ (p k : ℝ) := by exact_mod_cast hpr_nat.two_le
  have hinv : 1 / (p k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  linarith

/-- Two-colour bad multiplier theorem (`thm_320B`, Subsection 9.1): (i) odd Lucas numbers `L_n`
(`n ≥ 3`) are bad for `logBaseColoring Real.goldenRatio 2` and hit residue `1 (mod q)` infinitely
often for every `q ∈ posNatSet`; (ii) some `ρ ∈ (3 / 2, 2)` makes infinitely many primes bad for
`logBaseColoring ρ 2`. -/
theorem thm_320B :
    ((∀ n : ℕ, Odd n → 3 ≤ n →
        IsBadMultiplier (logBaseColoring Real.goldenRatio 2) (lucas n)) ∧
      ∀ q ∈ posNatSet, {n : ℕ | Odd n ∧ 3 ≤ n ∧ lucas n ≡ 1 [MOD q]}.Infinite) ∧
    ∃ ρ : ℝ, 3 / 2 < ρ ∧ ρ < 2 ∧
      {p ∈ primeNatSet | IsBadMultiplier (logBaseColoring ρ 2) p}.Infinite :=
  ⟨⟨fun _ hn hn3 ↦ thm_320B_lucas_bad hn hn3, fun _ hq ↦ thm_320B_lucas_mod hq⟩, thm_320B_primes⟩

/-! ### 3. Corollary and Negative Resolution of Question 3.20 (`cor_320`) -/

/-- Literal statement of Question 3.20 (`sections/integers_A2.tex`, Subsection 9.1) for
`r`-colourings: for every `χ : ℕ → Fin r`, does there exist `q ∈ posNatSet` such that every
`m ∈ posNatSet` coprime to `q` admits an infinite `B ⊆ posNatSet` with `B + mB` monochromatic? -/
def Question320 (r : ℕ) : Prop :=
  ∀ χ : ℕ → Fin r, ∃ q ∈ posNatSet, ∀ m ∈ posNatSet, Nat.Coprime m q →
    ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧ IsMonochromatic χ (dilatedSumset m B)

/-- Variant of Question 3.20 imposing the monochromaticity requirement only for `m ≥ 2`. -/
def Question320GeTwo (r : ℕ) : Prop :=
  ∀ χ : ℕ → Fin r, ∃ q ∈ posNatSet, ∀ m : ℕ, 2 ≤ m → Nat.Coprime m q →
    ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧ IsMonochromatic χ (dilatedSumset m B)

/-- Variant of Question 3.20 imposing the monochromaticity requirement only for prime multipliers
`m ∈ primeNatSet`. -/
def Question320Prime (r : ℕ) : Prop :=
  ∀ χ : ℕ → Fin r, ∃ q ∈ posNatSet, ∀ m ∈ primeNatSet, Nat.Coprime m q →
    ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧ IsMonochromatic χ (dilatedSumset m B)

private lemma exists_coprime_prime_of_infinite {S : Set ℕ} (hS : (S ∩ primeNatSet).Infinite)
    {q : ℕ} (hq : q ∈ posNatSet) :
    ∃ m ∈ S, m ∈ primeNatSet ∧ Nat.Coprime m q := by
  have hq_pos : 0 < q := mem_posNatSet_iff.mp hq
  obtain ⟨p, ⟨hpS, hp⟩, hpq⟩ := hS.exists_gt q
  have hp_nat : Nat.Prime p := mem_primeNatSet_iff.mp hp
  refine ⟨p, hpS, hp, ?_⟩
  exact (Nat.Prime.coprime_iff_not_dvd hp_nat).mpr fun hdvd ↦
    absurd (Nat.le_of_dvd hq_pos hdvd) (by omega)

/-- Uniform `r`-colouring obstruction (`cor_320`, first sentence): for every `r ≥ 2`, there exists
an `r`-colouring `χ : ℕ → Fin r` such that for every `q ∈ posNatSet`, some prime `m ∈ primeNatSet`
coprime to `q` is bad for `χ`. -/
theorem exists_bad_prime_coloring {r : ℕ} (hr : 2 ≤ r) :
    ∃ χ : ℕ → Fin r, ∀ q ∈ posNatSet,
      ∃ m ∈ primeNatSet, Nat.Coprime m q ∧ IsBadMultiplier χ m := by
  rcases lt_or_ge r 3 with hlt | hge
  · obtain rfl : r = 2 := by omega
    obtain ⟨ρ, -, -, hinf⟩ := thm_320B_primes
    refine ⟨logBaseColoring ρ 2, fun q hq ↦ ?_⟩
    have hinf' : ({p : ℕ | IsBadMultiplier (logBaseColoring ρ 2) p} ∩ primeNatSet).Infinite := by
      refine hinf.mono ?_
      rintro p ⟨hp, hbad⟩
      exact ⟨hbad, hp⟩
    obtain ⟨m, hbad, hm_pr, hcop⟩ := exists_coprime_prime_of_infinite hinf' hq
    exact ⟨m, hm_pr, hcop, hbad⟩
  · have : NeZero r := ⟨by omega⟩
    refine ⟨dyadicLogColoring r, fun q hq ↦ ?_⟩
    obtain ⟨m, hmS, hm_pr, hcop⟩ := exists_coprime_prime_of_infinite (thm_320A_primes hge) hq
    exact ⟨m, hm_pr, hcop, (thm_320A_stronglyBad r hmS).isBadMultiplier⟩

/-- Question 3.20 restricted to prime multipliers has a negative answer for every `r ≥ 2`. -/
theorem not_question_320_prime {r : ℕ} (hr : 2 ≤ r) : ¬ Question320Prime r := by
  intro hQ
  obtain ⟨χ, hχ⟩ := exists_bad_prime_coloring hr
  obtain ⟨q, hq, hgood⟩ := hQ χ
  obtain ⟨m, hm_pr, hcop, hbad⟩ := hχ q hq
  obtain ⟨B, hBpos, hBinf, hmono⟩ := hgood m hm_pr hcop
  rw [isBadMultiplier_def] at hbad
  exact hbad B hBpos hBinf hmono

/-- Question 3.20 restricted to `m ≥ 2` has a negative answer for every `r ≥ 2`. -/
theorem not_question_320_ge_two {r : ℕ} (hr : 2 ≤ r) : ¬ Question320GeTwo r := by
  intro hQ
  refine not_question_320_prime hr fun χ ↦ ?_
  obtain ⟨q, hq, hgood⟩ := hQ χ
  exact ⟨q, hq, fun m hm_pr hcop ↦ hgood m (mem_primeNatSet_iff.mp hm_pr).two_le hcop⟩

/-- Question 3.20 as literally stated has a negative answer for every `r ≥ 2`. -/
theorem not_question_320 {r : ℕ} (hr : 2 ≤ r) : ¬ Question320 r := by
  intro hQ
  refine not_question_320_prime hr fun χ ↦ ?_
  obtain ⟨q, hq, hgood⟩ := hQ χ
  refine ⟨q, hq, fun m hm_pr hcop ↦ ?_⟩
  have hm1 : m ∈ posNatSet :=
    mem_posNatSet_iff.mpr (mem_primeNatSet_iff.mp hm_pr).one_lt.le
  exact hgood m hm1 hcop

/-- Complete statement of `cor_320` (`sections/integers_A2.tex`, Corollary in Subsection 9.1): for
every `r ≥ 2`, some `r`-colouring admits a bad prime coprime to `q` for every `q ∈ posNatSet`, so
Question 3.20 has a negative answer literally, for `m ≥ 2`, and for prime `m`. -/
theorem cor_320 {r : ℕ} (hr : 2 ≤ r) :
    (∃ χ : ℕ → Fin r, ∀ q ∈ posNatSet,
      ∃ m ∈ primeNatSet, Nat.Coprime m q ∧ IsBadMultiplier χ m) ∧
    ¬ Question320 r ∧ ¬ Question320GeTwo r ∧ ¬ Question320Prime r :=
  ⟨exists_bad_prime_coloring hr, not_question_320 hr, not_question_320_ge_two hr,
    not_question_320_prime hr⟩

end Papers.arxiv_2610_39637
