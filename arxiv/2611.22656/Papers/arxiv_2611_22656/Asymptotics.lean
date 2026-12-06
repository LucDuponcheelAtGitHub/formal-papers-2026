module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esther Notik, "Golomb rulers with real
   marks: the real and integer optima agree up to ten marks", arXiv:2611.22656,
   https://arxiv.org/abs/2611.22656v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2611_22656.Basic

import PaperLib.Combinatorics.DifferenceSet.Singer
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Asymptotic Bounds for Real and Integer Golomb Numbers (`sec:bounds`)

This module formalizes Section 8 (`\label{sec:bounds}`, Theorem `\label{thm:asymptotic_bounds}`) of
Esther Notik, *Golomb rulers with real marks: the real and integer optima agree up to ten marks*
(`main.tex`, `arXiv:2611.22656v1`).

## Main declarations

- **Erdős–Turán lower bound**: `markCountInWindow`, `erdosTuran_lower_bound`, establishing
  `n * (Real.sqrt n - 1) ^ 2 ≤ realGolombNum n` for every `2 ≤ n`.
- **Singer upper bound**: `intGolombNum_le_prime_sq_add`, establishing
  `intGolombNum n ≤ p ^ 2 + p` whenever `p` is prime and `n ≤ p + 1`.
- **Prime-number-theorem asymptotics**: `tendsto_realGolombNum_div_sq`,
  `tendsto_intGolombNum_div_sq`, and `asymptotic_bounds`, establishing
  `G_R(n) ~ G_Z(n) ~ n ^ 2`.

## Source correspondence

- Theorem (`\label{thm:asymptotic_bounds}`, Section 8 `\label{sec:bounds}`):
  `erdosTuran_lower_bound`, `intGolombNum_le_prime_sq_add`, `tendsto_realGolombNum_div_sq`,
  `tendsto_intGolombNum_div_sq`, `asymptotic_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Golomb

open Filter MeasureTheory
open scoped Topology

/-! ### Erdős–Turán lower bound via Lebesgue window counting -/

/-- The number of marks of a real $1$-separated ruler `r` lying in `[t, t + u)`, written via
half-open indicators `Set.Ioc (r.marks i - u) (r.marks i)` at `t`. -/
noncomputable def markCountInWindow {n : ℕ} (r : RealSeparatedRuler n) (u t : ℝ) : ℝ :=
  ∑ i : Fin n, (Set.Ioc (r.marks i - u) (r.marks i)).indicator (fun _ ↦ (1 : ℝ)) t

private lemma indicator_Ioc_integrableOn {a b c d : ℝ} :
    IntegrableOn ((Set.Ioc a b).indicator (fun _ ↦ (1 : ℝ))) (Set.Ioc c d) volume :=
  (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ioc

private lemma setIntegral_Ioc_indicator_one_subset {a b c d : ℝ}
    (hsub : Set.Ioc a b ⊆ Set.Ioc c d) :
    ∫ t in Set.Ioc c d, (Set.Ioc a b).indicator (fun _ ↦ (1 : ℝ)) t =
      volume.real (Set.Ioc a b) := by
  rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub, setIntegral_const,
    smul_eq_mul, mul_one]

private lemma Ioc_mark_subset {n : ℕ} (r : RealSeparatedRuler n) {u : ℝ} (i : Fin n) :
    Set.Ioc (r.marks i - u) (r.marks i) ⊆ Set.Ioc (-u) r.length := by
  intro t ht
  exact ⟨by linarith [ht.1, r.marks_nonneg i], le_trans ht.2 (r.marks_le_length i)⟩

private lemma indicator_Ioc_mul_indicator_Ioc {a b u t : ℝ} (hab : a ≤ b) :
    (Set.Ioc (a - u) a).indicator (fun _ ↦ (1 : ℝ)) t *
        (Set.Ioc (b - u) b).indicator (fun _ ↦ (1 : ℝ)) t =
      (Set.Ioc (b - u) a).indicator (fun _ ↦ (1 : ℝ)) t := by
  simp only [Set.indicator_apply, Set.mem_Ioc]
  by_cases hbu : b - u < t <;> by_cases ha : t ≤ a <;>
    simp [hbu, ha, show b - u < t → a - u < t from fun h ↦ by linarith,
      show t ≤ a → t ≤ b from fun h ↦ by linarith]

private lemma Ioc_pair_subset {n : ℕ} (r : RealSeparatedRuler n) {u : ℝ} (i j : Fin n) :
    Set.Ioc (r.marks j - u) (r.marks i) ⊆ Set.Ioc (-u) r.length := by
  intro t ht
  exact ⟨by linarith [ht.1, r.marks_nonneg j], le_trans ht.2 (r.marks_le_length i)⟩

private lemma markCountInWindow_integrableOn {n : ℕ} (r : RealSeparatedRuler n) (u : ℝ) :
    IntegrableOn (markCountInWindow r u) (Set.Ioc (-u) r.length) volume :=
  integrable_finsetSum Finset.univ fun _ _ ↦ indicator_Ioc_integrableOn

private theorem integral_markCountInWindow {n : ℕ} (r : RealSeparatedRuler n) {u : ℝ}
    (hu : 0 ≤ u) :
    ∫ t in Set.Ioc (-u) r.length, markCountInWindow r u t = (n : ℝ) * u := by
  unfold markCountInWindow
  rw [integral_finsetSum _ fun _ _ ↦ indicator_Ioc_integrableOn]
  have hterm : ∀ i : Fin n,
      ∫ t in Set.Ioc (-u) r.length,
        (Set.Ioc (r.marks i - u) (r.marks i)).indicator (fun _ ↦ (1 : ℝ)) t = u := fun i ↦ by
    rw [setIntegral_Ioc_indicator_one_subset (Ioc_mark_subset r i),
      Real.volume_real_Ioc_of_le (by linarith)]
    ring
  simp [hterm]

private def ltPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

private lemma markCountInWindow_sq_eq {n : ℕ} (r : RealSeparatedRuler n) (u t : ℝ) :
    markCountInWindow r u t ^ 2 =
      markCountInWindow r u t +
        2 * ∑ p ∈ ltPairs n,
          (Set.Ioc (r.marks p.2 - u) (r.marks p.1)).indicator (fun _ ↦ (1 : ℝ)) t := by
  let f : Fin n → ℝ := fun i ↦
    (Set.Ioc (r.marks i - u) (r.marks i)).indicator (fun _ ↦ (1 : ℝ)) t
  have hsq : ∀ i, f i * f i = f i := fun i ↦ by
    dsimp only [f]
    by_cases h : t ∈ Set.Ioc (r.marks i - u) (r.marks i) <;> simp [h]
  have hsplit : (∑ i : Fin n, f i) * (∑ j : Fin n, f j) =
      (∑ i : Fin n, f i * f i) + 2 * ∑ p ∈ ltPairs n, f p.1 * f p.2 := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product', Finset.univ_product_univ]
    have hpart : (Finset.univ : Finset (Fin n × Fin n)) =
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2) ∪
          (ltPairs n ∪ (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, ltPairs, true_and, true_iff]
      rcases lt_trichotomy i j with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    have hd1 : Disjoint (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2)
        (ltPairs n ∪ (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1)) := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_union, ltPairs, Finset.mem_univ, true_and] at h1 h2
      rcases h2 with h2 | h2
      · exact h2.ne h1
      · exact h2.ne' h1
    have hd2 : Disjoint (ltPairs n) (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1) := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      simp only [Finset.mem_filter, ltPairs, Finset.mem_univ, true_and] at h1 h2
      exact lt_asymm h1 h2
    rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
    have hdiag :
        (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2), f p.1 * f p.2) =
        ∑ i : Fin n, f i * f i := by
      refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · rintro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 (rfl : i₁ = i₂)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact Prod.ext rfl (h1.symm.trans h2)
      · intro i _
        exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · rintro ⟨i, j⟩ h1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
        rw [h1]
    have hswap :
        (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1), f p.1 * f p.2) =
        ∑ p ∈ ltPairs n, f p.1 * f p.2 := by
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
      · rintro ⟨i, j⟩ hp
        simp only [Finset.mem_filter, ltPairs, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
        have hmk := Prod.mk.inj h
        exact Prod.ext hmk.2 hmk.1
      · rintro ⟨i, j⟩ hp
        simp only [Finset.mem_filter, ltPairs, Finset.mem_univ, true_and] at hp
        exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
      · rintro ⟨i, j⟩ _; exact mul_comm _ _
    rw [hdiag, hswap, ← Finset.mul_sum]; ring
  have hprod : ∀ p ∈ ltPairs n,
      f p.1 * f p.2 =
        (Set.Ioc (r.marks p.2 - u) (r.marks p.1)).indicator (fun _ ↦ (1 : ℝ)) t := by
    rintro ⟨i, j⟩ hp
    have hij : i < j := (Finset.mem_filter.mp hp).2
    exact indicator_Ioc_mul_indicator_Ioc (r.strictMono hij).le
  change (∑ i : Fin n, f i) ^ 2 =
    (∑ i : Fin n, f i) +
      2 * ∑ p ∈ ltPairs n,
        (Set.Ioc (r.marks p.2 - u) (r.marks p.1)).indicator (fun _ ↦ (1 : ℝ)) t
  rw [sq, hsplit]
  simp_rw [hsq]
  rw [Finset.sum_congr rfl hprod]

private lemma markCountInWindow_sq_integrableOn {n : ℕ} (r : RealSeparatedRuler n) (u : ℝ) :
    IntegrableOn (fun t ↦ markCountInWindow r u t ^ 2) (Set.Ioc (-u) r.length) volume := by
  have heq : (fun t ↦ markCountInWindow r u t ^ 2) = fun t ↦
      markCountInWindow r u t +
        2 * ∑ p ∈ ltPairs n,
          (Set.Ioc (r.marks p.2 - u) (r.marks p.1)).indicator (fun _ ↦ (1 : ℝ)) t :=
    funext (markCountInWindow_sq_eq r u)
  rw [heq]
  exact (markCountInWindow_integrableOn r u).add
    ((integrable_finsetSum (ltPairs n) fun _ _ ↦ indicator_Ioc_integrableOn).const_mul 2)

private theorem integral_markCountInWindow_sq {n : ℕ} (r : RealSeparatedRuler n) {u : ℝ}
    (hu : 0 ≤ u) :
    ∫ t in Set.Ioc (-u) r.length, markCountInWindow r u t ^ 2 =
      (n : ℝ) * u +
        2 * ∑ p ∈ ltPairs n, max 0 (u - (r.marks p.2 - r.marks p.1)) := by
  have heq : (fun t ↦ markCountInWindow r u t ^ 2) = fun t ↦
      markCountInWindow r u t +
        2 * ∑ p ∈ ltPairs n,
          (Set.Ioc (r.marks p.2 - u) (r.marks p.1)).indicator (fun _ ↦ (1 : ℝ)) t :=
    funext (markCountInWindow_sq_eq r u)
  rw [heq, integral_add (markCountInWindow_integrableOn r u)
      ((integrable_finsetSum (ltPairs n) fun _ _ ↦ indicator_Ioc_integrableOn).const_mul 2),
    integral_markCountInWindow r hu, integral_const_mul,
    integral_finsetSum _ fun _ _ ↦ indicator_Ioc_integrableOn]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [setIntegral_Ioc_indicator_one_subset (Ioc_pair_subset r p.1 p.2), Real.volume_real_Ioc]
  rw [max_comm]
  congr 1
  ring

private theorem sum_max_zero_sub_le {α : Type*} (S : Finset α) (f : α → ℝ) (u : ℝ)
    (hu : 0 ≤ u) (h1 : ∀ x ∈ S, 1 ≤ f x)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |f x - f y|) :
    ∑ x ∈ S, max 0 (u - f x) ≤ u ^ 2 / 2 := by
  classical
  induction S using Finset.strongInduction generalizing f u with
  | H S ih =>
    by_cases hne : S.Nonempty
    · by_cases hu1 : u ≤ 1
      · have hzero : ∀ x ∈ S, max 0 (u - f x) = 0 := fun x hx ↦
          max_eq_left (by linarith [h1 x hx])
        rw [Finset.sum_eq_zero hzero]
        positivity
      · push Not at hu1
        obtain ⟨x₀, hx₀, hx₀_min⟩ := Finset.exists_min_image S f hne
        have h1' : ∀ x ∈ S.erase x₀, 1 ≤ f x - 1 := fun x hx ↦ by
          have hxS := Finset.mem_of_mem_erase hx
          have hdiff := hsep x hxS x₀ hx₀ (Finset.ne_of_mem_erase hx)
          rw [abs_of_nonneg (sub_nonneg.mpr (hx₀_min x hxS))] at hdiff
          linarith [h1 x₀ hx₀]
        have hsep' : ∀ x ∈ S.erase x₀, ∀ y ∈ S.erase x₀,
            x ≠ y → 1 ≤ |(f x - 1) - (f y - 1)| :=
          fun x hx y hy hxy ↦ by
            simpa using hsep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
        have hih := ih (S.erase x₀) (Finset.erase_ssubset hx₀) (fun x ↦ f x - 1) (u - 1)
          (by linarith) h1' hsep'
        have hsum_eq : ∑ x ∈ S.erase x₀, max 0 (u - f x) =
            ∑ x ∈ S.erase x₀, max 0 ((u - 1) - (f x - 1)) :=
          Finset.sum_congr rfl fun x _ ↦ by ring_nf
        have hx₀_le : max 0 (u - f x₀) ≤ u - 1 :=
          max_le (by linarith) (by linarith [h1 x₀ hx₀])
        rw [← Finset.add_sum_erase S (fun x ↦ max 0 (u - f x)) hx₀, hsum_eq]
        have halg : (u - 1) + (u - 1) ^ 2 / 2 = u ^ 2 / 2 - 1 / 2 := by ring
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity

private lemma setIntegral_sq_ge_sq_integral_div {S : Set ℝ} (hS : MeasurableSet S)
    [IsFiniteMeasure (volume.restrict S)] (hV : 0 < volume.real S)
    {k : ℝ → ℝ} (hk : IntegrableOn k S volume)
    (hk2 : IntegrableOn (fun t ↦ k t ^ 2) S volume) :
    (∫ t in S, k t) ^ 2 / volume.real S ≤ ∫ t in S, k t ^ 2 := by
  let c : ℝ := (∫ t in S, k t) / volume.real S
  let f₁ : ℝ → ℝ := fun t ↦ k t ^ 2
  let f₂ : ℝ → ℝ := fun t ↦ -(2 * c * k t)
  let f₃ : ℝ → ℝ := fun _ ↦ c ^ 2
  have hf₁ : IntegrableOn f₁ S volume := hk2
  have hf₂ : IntegrableOn f₂ S volume := (hk.const_mul (2 * c)).neg
  have hf₃ : IntegrableOn f₃ S volume := integrable_const (c ^ 2)
  have hnonneg : 0 ≤ ∫ t in S, (f₁ t + (f₂ t + f₃ t)) :=
    setIntegral_nonneg hS fun t _ ↦ by
      have hsq : 0 ≤ (k t - c) ^ 2 := sq_nonneg _
      dsimp only [f₁, f₂, f₃]
      linarith
  have hadd1 := integral_add hf₁ (hf₂.add hf₃)
  have hadd2 := integral_add hf₂ hf₃
  simp only [Pi.add_apply] at hadd1 hadd2
  rw [hadd1, hadd2] at hnonneg
  have hf₂_int : ∫ t in S, f₂ t = -(2 * c * ∫ t in S, k t) := by
    dsimp only [f₂]
    rw [integral_neg, integral_const_mul]
  have hf₃_int : ∫ t in S, f₃ t = volume.real S * c ^ 2 := by
    dsimp only [f₃]
    rw [setIntegral_const, smul_eq_mul]
  rw [hf₂_int, hf₃_int] at hnonneg
  have hVne : volume.real S ≠ 0 := hV.ne'
  have hc_eq : 2 * c * (∫ t in S, k t) - volume.real S * c ^ 2 =
      (∫ t in S, k t) ^ 2 / volume.real S := by
    dsimp only [c]
    field_simp [hVne]
    ring
  linarith

private lemma erdosTuran_length_lower_bound {n : ℕ} (r : RealSeparatedRuler n) {u : ℝ}
    (hu : 0 < u) :
    (n : ℝ) ^ 2 * u / ((n : ℝ) + u) - u ≤ r.length := by
  let S : Set ℝ := Set.Ioc (-u) r.length
  have hS_le : -u ≤ r.length := by linarith [r.length_nonneg]
  have hV : volume.real S = r.length + u := by
    dsimp only [S]
    rw [Real.volume_real_Ioc_of_le hS_le]
    ring
  have hV_pos : 0 < volume.real S := by rw [hV]; linarith [r.length_nonneg]
  have hCS := setIntegral_sq_ge_sq_integral_div measurableSet_Ioc hV_pos
    (markCountInWindow_integrableOn r u) (markCountInWindow_sq_integrableOn r u)
  rw [integral_markCountInWindow r hu.le, integral_markCountInWindow_sq r hu.le, hV] at hCS
  have hsum : ∑ p ∈ ltPairs n, max 0 (u - (r.marks p.2 - r.marks p.1)) ≤ u ^ 2 / 2 :=
    sum_max_zero_sub_le (ltPairs n) (fun p ↦ r.marks p.2 - r.marks p.1) u hu.le
      (fun p hp ↦ r.diff_ge_one p.1 p.2 (Finset.mem_filter.mp hp).2)
      (fun p hp q hq hpq ↦ r.diff_sep p.1 p.2 q.1 q.2
        (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hpq)
  have hbound : ((n : ℝ) * u) ^ 2 / (r.length + u) ≤ (n : ℝ) * u + u ^ 2 := by
    linarith
  have hLu_pos : 0 < r.length + u := by linarith [r.length_nonneg]
  have hmul : ((n : ℝ) * u) ^ 2 ≤ ((n : ℝ) * u + u ^ 2) * (r.length + u) :=
    (div_le_iff₀ hLu_pos).mp hbound
  have hmul' : u * ((n : ℝ) ^ 2 * u) ≤ u * (((n : ℝ) + u) * (r.length + u)) := by
    linarith
  have hdiv_u : (n : ℝ) ^ 2 * u ≤ ((n : ℝ) + u) * (r.length + u) :=
    le_of_mul_le_mul_left hmul' hu
  have hnu_pos : 0 < (n : ℝ) + u := by positivity
  have hdiv_nu : (n : ℝ) ^ 2 * u / ((n : ℝ) + u) ≤ r.length + u :=
    (div_le_iff₀ hnu_pos).mpr (by linarith)
  linarith

/-- **Erdős–Turán lower bound**: for every `n ≥ 2`,
`n * (Real.sqrt n - 1) ^ 2 ≤ realGolombNum n`. -/
theorem erdosTuran_lower_bound (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) * (Real.sqrt n - 1) ^ 2 ≤ realGolombNum n := by
  refine le_realGolombNum fun r ↦ ?_
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hsqrt_gt1 : 1 < Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hn_gt1
  let u : ℝ := (n : ℝ) * (Real.sqrt n - 1)
  have hu_pos : 0 < u := mul_pos (by linarith) (sub_pos.mpr hsqrt_gt1)
  have hlow := erdosTuran_length_lower_bound r hu_pos
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hid : (n : ℝ) ^ 2 * u / ((n : ℝ) + u) - u = (n : ℝ) * (Real.sqrt n - 1) ^ 2 := by
    dsimp only [u]
    have hden : (n : ℝ) + (n : ℝ) * (Real.sqrt n - 1) = (n : ℝ) * Real.sqrt n := by ring
    rw [hden]
    have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := by linarith
    have hn_ne : (n : ℝ) ≠ 0 := by linarith
    field_simp [hn_ne, hsqrt_ne]
    nlinarith [hsq]
  linarith

/-! ### Singer upper bound and Prime Number Theorem asymptotics -/

/-- For any prime `p` and `n ≤ p + 1`, a Singer `(p^2 + p + 1, p + 1, 1)`-difference set yields
an integer Golomb ruler with `n` marks and length at most `p^2 + p`. -/
theorem intGolombNum_le_prime_sq_add {n p : ℕ} (hp : p.Prime) (hpn : n ≤ p + 1) :
    intGolombNum n ≤ p ^ 2 + p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact le_trans (intGolombNum_le_length (powersOfTwoRuler 0)) (Nat.zero_le _)
  · let v : ℕ := p ^ 2 + p + 1
    have : NeZero v := ⟨by positivity⟩
    obtain ⟨D, hD⟩ := Finset.exists_isDifferenceSet_singer hp.isPrimePow
    change D.IsDifferenceSet v (p + 1) 1 at hD
    let S : Finset ℕ := D.image ZMod.val
    have hScard : S.card = p + 1 := by
      rw [Finset.card_image_of_injective D (ZMod.val_injective v), hD.card]
    let emb : Fin (p + 1) ↪o ℕ := S.orderEmbOfFin hScard
    let idx : Fin n → Fin (p + 1) := fun i ↦ ⟨i.1, lt_of_lt_of_le i.isLt hpn⟩
    have hidx_inj : Function.Injective idx := fun i j hij ↦
      Fin.ext (by simpa [idx] using congrArg Fin.val hij)
    have hmem_D : ∀ i : Fin n, ((emb (idx i) : ℕ) : ZMod v) ∈ D := fun i ↦ by
      have hmemS : emb (idx i) ∈ S := Finset.orderEmbOfFin_mem S hScard (idx i)
      rcases Finset.mem_image.mp hmemS with ⟨d, hd, hed⟩
      rw [← hed, ZMod.natCast_zmod_val]
      exact hd
    have hlt_v : ∀ i : Fin n, emb (idx i) < v := fun i ↦ by
      have hmemS : emb (idx i) ∈ S := Finset.orderEmbOfFin_mem S hScard (idx i)
      rcases Finset.mem_image.mp hmemS with ⟨d, _, hed⟩
      rw [← hed]
      exact ZMod.val_lt d
    let r : IntGolombRuler n :=
      { marks := fun i ↦ emb (idx i) - emb (idx ⟨0, hn⟩)
        zero_mark := fun _ ↦ Nat.sub_self _
        strictMono := fun i j hij ↦ by
          dsimp only
          have h0 : emb (idx ⟨0, hn⟩) ≤ emb (idx i) :=
            emb.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
          have hij' : emb (idx i) < emb (idx j) := emb.strictMono hij
          omega
        diff_inj := fun i j k l hij hkl hne heq ↦ by
          have hi0 : emb (idx ⟨0, hn⟩) ≤ emb (idx i) :=
            emb.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
          have hk0 : emb (idx ⟨0, hn⟩) ≤ emb (idx k) :=
            emb.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
          have hij' : emb (idx i) < emb (idx j) := emb.strictMono hij
          have hkl' : emb (idx k) < emb (idx l) := emb.strictMono hkl
          have hdiff_eq : emb (idx j) - emb (idx i) = emb (idx l) - emb (idx k) := by omega
          have hcast_eq :
              (((emb (idx j) - emb (idx i) : ℕ) : ZMod v)) =
                (((emb (idx l) - emb (idx k) : ℕ) : ZMod v)) := by
            rw [hdiff_eq]
          rw [Nat.cast_sub hij'.le, Nat.cast_sub hkl'.le] at hcast_eq
          have hij_ne_zmod : ((emb (idx j) : ℕ) : ZMod v) ≠ ((emb (idx i) : ℕ) : ZMod v) := by
            intro h
            have hval := congrArg ZMod.val h
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt_v j),
              Nat.mod_eq_of_lt (hlt_v i)] at hval
            exact hij'.ne' hval
          have hkl_ne_zmod : ((emb (idx l) : ℕ) : ZMod v) ≠ ((emb (idx k) : ℕ) : ZMod v) := by
            intro h
            have hval := congrArg ZMod.val h
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt_v l),
              Nat.mod_eq_of_lt (hlt_v k)] at hval
            exact hkl'.ne' hval
          have hpair := hD.injOn_sub_of_one
            (x₁ := (((emb (idx j) : ℕ) : ZMod v), ((emb (idx i) : ℕ) : ZMod v)))
            (x₂ := (((emb (idx l) : ℕ) : ZMod v), ((emb (idx k) : ℕ) : ZMod v)))
            (Finset.mem_coe.mpr (Finset.mem_offDiag.mpr ⟨hmem_D j, hmem_D i, hij_ne_zmod⟩))
            (Finset.mem_coe.mpr (Finset.mem_offDiag.mpr ⟨hmem_D l, hmem_D k, hkl_ne_zmod⟩))
            hcast_eq
          have hmk := Prod.mk.inj hpair
          have hjl_val := congrArg ZMod.val hmk.1
          have hik_val := congrArg ZMod.val hmk.2
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt_v j),
            Nat.mod_eq_of_lt (hlt_v l)] at hjl_val
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt_v i),
            Nat.mod_eq_of_lt (hlt_v k)] at hik_val
          exact hne (Prod.ext (hidx_inj (emb.injective hik_val))
            (hidx_inj (emb.injective hjl_val))) }
    have hlen : r.length ≤ p ^ 2 + p := by
      have hlt : emb (idx ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) < v :=
        hlt_v ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
      change (if h : 0 < n then r.marks ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0) ≤
        p ^ 2 + p
      rw [dite_eq_left_of_eq_true (eq_true hn)]
      dsimp only [r]
      omega
    exact le_trans (intGolombNum_le_length r) hlen

private lemma tendsto_log_div_log_mul_const {a : ℝ} (ha : 1 < a) :
    Tendsto (fun x : ℝ ↦ Real.log x / Real.log (a * x)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun x : ℝ ↦ Real.log a * (Real.log x)⁻¹ + 1)
      atTop (𝓝 (Real.log a * 0 + 1)) :=
    ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log a)).add
      tendsto_const_nhds
  rw [mul_zero, zero_add] at hinv
  have hinv2 := hinv.inv₀ one_ne_zero
  rw [inv_one] at hinv2
  refine hinv2.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx0 : x ≠ 0 := by linarith
  have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [Real.log_mul (by linarith : a ≠ 0) hx0]
  field_simp [hlogx]

private lemma exists_prime_between_of_pnt {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ p : ℕ, p.Prime ∧ n ≤ p + 1 ∧ (p : ℝ) ≤ (1 + ε) * (n : ℝ) := by
  let a : ℝ := 1 + ε
  have ha : 1 < a := by dsimp only [a]; linarith
  have hPNT := Nat.tendsto_primeCounting_floor_div_div_log
  have hPNTa :
      Tendsto (fun x : ℝ ↦
        (Nat.primeCounting ⌊a * x⌋₊ : ℝ) / ((a * x) / Real.log (a * x))) atTop (𝓝 1) :=
    hPNT.comp (tendsto_id.const_mul_atTop (by linarith : 0 < a))
  have ha_term : Tendsto
      (fun x : ℝ ↦ (Nat.primeCounting ⌊a * x⌋₊ : ℝ) / (x / Real.log x))
      atTop (𝓝 a) := by
    have hprod := (hPNTa.mul (tendsto_log_div_log_mul_const ha)).const_mul a
    simp only [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    have ha0 : a ≠ 0 := by linarith
    have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hax2 : 2 ≤ a * x := by nlinarith
    have hlogax : Real.log (a * x) ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp [hx0, ha0, hlogx, hlogax]
  have hdiff : Tendsto
      (fun x : ℝ ↦
        ((Nat.primeCounting ⌊a * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)) /
          (x / Real.log x))
      atTop (𝓝 ε) := by
    have hsub := ha_term.sub hPNT
    have ha1 : a - 1 = ε := by dsimp only [a]; ring
    rw [ha1] at hsub
    exact hsub.congr fun x ↦ (sub_div _ _ _).symm
  have hpos_ev : ∀ᶠ x : ℝ in atTop, 2 ≤ x ∧
      0 < ((Nat.primeCounting ⌊a * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)) /
        (x / Real.log x) :=
    (eventually_ge_atTop (2 : ℝ)).and (hdiff.eventually (Ioi_mem_nhds hε))
  obtain ⟨B, hB⟩ := eventually_atTop.mp hpos_ev
  refine ⟨Nat.ceil (max 2 B), fun n hn ↦ ?_⟩
  have hn_real : max 2 B ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hnB : B ≤ (n : ℝ) := (le_max_right 2 B).trans hn_real
  have ⟨hn2, hratio⟩ := hB (n : ℝ) hnB
  have hquot_pos : 0 < (n : ℝ) / Real.log (n : ℝ) :=
    div_pos (by linarith) (Real.log_pos (by linarith))
  have hsub_pos : 0 < (Nat.primeCounting ⌊a * (n : ℝ)⌋₊ : ℝ) -
      (Nat.primeCounting ⌊(n : ℝ)⌋₊ : ℝ) :=
    (div_pos_iff_of_pos_right hquot_pos).mp hratio
  have hlt_cnt :
      Nat.primeCounting ⌊(n : ℝ)⌋₊ < Nat.primeCounting ⌊a * (n : ℝ)⌋₊ := by
    exact_mod_cast sub_pos.mp hsub_pos
  have heq_a : a * (n : ℝ) = (n : ℝ) + ε * (n : ℝ) := by dsimp only [a]; ring
  have hcard := Nat.card_primes_Ioc_floor_eq_primeCounting_sub (n : ℝ)
    (by positivity : 0 ≤ ε * (n : ℝ))
  rw [← heq_a] at hcard
  have hcard_pos :
      0 < ((Finset.Ioc ⌊(n : ℝ)⌋₊ ⌊a * (n : ℝ)⌋₊).filter Nat.Prime).card := by
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard_pos
  rw [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_natCast] at hp
  have hp_le : (p : ℝ) ≤ a * (n : ℝ) :=
    le_trans (Nat.cast_le.mpr hp.1.2) (Nat.floor_le (by positivity))
  exact ⟨p, hp.2, by omega, hp_le⟩

private lemma eventually_intGolombNum_div_sq_lt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (intGolombNum n : ℝ) / (n : ℝ) ^ 2 < 1 + δ := by
  let ε : ℝ := min (1 / 2) (δ / 4)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_quart : ε ≤ δ / 4 := min_le_right _ _
  obtain ⟨N₁, hN₁⟩ := exists_prime_between_of_pnt hε_pos
  let N₃ : ℕ := Nat.ceil (8 * (1 + ε) / δ) + 1
  rw [eventually_atTop]
  refine ⟨max 1 (max N₁ N₃), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnN₃ : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨p, hp, hpn, hp_le⟩ := hN₁ n hnN₁
  have hint_le : (intGolombNum n : ℝ) ≤ (p : ℝ) ^ 2 + (p : ℝ) := by
    exact_mod_cast intGolombNum_le_prime_sq_add hp hpn
  have hp_sq_le : (p : ℝ) ^ 2 + (p : ℝ) ≤ ((1 + ε) * (n : ℝ)) ^ 2 + (1 + ε) * (n : ℝ) :=
    add_le_add (pow_le_pow_left₀ (by positivity) hp_le 2) hp_le
  have hint_div : (intGolombNum n : ℝ) / (n : ℝ) ^ 2 ≤
      (1 + ε) ^ 2 + (1 + ε) / (n : ℝ) := by
    have h1 :=
      div_le_div_of_nonneg_right (le_trans hint_le hp_sq_le) (by positivity : 0 ≤ (n : ℝ) ^ 2)
    have hid : (((1 + ε) * (n : ℝ)) ^ 2 + (1 + ε) * (n : ℝ)) / (n : ℝ) ^ 2 =
        (1 + ε) ^ 2 + (1 + ε) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    rwa [hid] at h1
  have hn_gt : 8 * (1 + ε) / δ < (n : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil (8 * (1 + ε) / δ) < n))
  have h3 : (1 + ε) / (n : ℝ) < δ / 8 := by
    rw [div_lt_iff₀ hn_pos]
    have hmul := (div_lt_iff₀ hδ).mp hn_gt
    nlinarith
  have hεsq : ε ^ 2 ≤ δ / 8 := by nlinarith
  nlinarith

private lemma tendsto_one_sub_inv_sqrt_sq :
    Tendsto (fun n : ℕ ↦ (1 - 1 / Real.sqrt (n : ℝ)) ^ 2) atTop (𝓝 1) := by
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  have hbase : Tendsto (fun n : ℕ ↦ 1 - 1 / Real.sqrt (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hinv
  simpa using hbase.pow 2

/-- Asymptotics of the real $1$-separated Golomb number: `G_R(n) / n^2 → 1` as `n → ∞`. -/
theorem tendsto_realGolombNum_div_sq :
    Tendsto (fun n : ℕ ↦ realGolombNum n / (n : ℝ) ^ 2) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hlow_ev : ∀ᶠ n : ℕ in atTop, 1 - δ < (1 - 1 / Real.sqrt (n : ℝ)) ^ 2 :=
    tendsto_one_sub_inv_sqrt_sq.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [eventually_ge_atTop 2, hlow_ev, eventually_intGolombNum_div_sq_lt hδ] with
    n hn2 hlow_n hupper
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hid : (1 - 1 / Real.sqrt (n : ℝ)) ^ 2 =
      (n : ℝ) * (Real.sqrt (n : ℝ) - 1) ^ 2 / (n : ℝ) ^ 2 := by
    field_simp [hn_pos.ne', hsqrt_ne]
    nlinarith [hsq]
  have hreal_low : (n : ℝ) * (Real.sqrt (n : ℝ) - 1) ^ 2 / (n : ℝ) ^ 2 ≤
      realGolombNum n / (n : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (erdosTuran_lower_bound n hn2) (by positivity)
  have hreal_int : realGolombNum n / (n : ℝ) ^ 2 ≤ (intGolombNum n : ℝ) / (n : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (realGolombNum_le_intGolombNum n) (by positivity)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Asymptotics of the integer Golomb number: `G_Z(n) / n^2 → 1` as `n → ∞`. -/
theorem tendsto_intGolombNum_div_sq :
    Tendsto (fun n : ℕ ↦ (intGolombNum n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hreal_ev := (Metric.tendsto_nhds.mp tendsto_realGolombNum_div_sq) δ hδ
  filter_upwards [hreal_ev, eventually_intGolombNum_div_sq_lt hδ] with n hreal_dist hupper
  rw [Real.dist_eq, abs_lt] at hreal_dist ⊢
  have hreal_int : realGolombNum n / (n : ℝ) ^ 2 ≤ (intGolombNum n : ℝ) / (n : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (realGolombNum_le_intGolombNum n) (by positivity)
  exact ⟨by linarith, by linarith⟩

/-- **Theorem**: for every `n ≥ 2`,
`n * (Real.sqrt n - 1) ^ 2 ≤ G_R(n) ≤ G_Z(n)`, and both `G_R(n) / n^2 → 1` and
`G_Z(n) / n^2 → 1` as `n → ∞`. -/
theorem asymptotic_bounds :
    (∀ n : ℕ, 2 ≤ n →
      (n : ℝ) * (Real.sqrt n - 1) ^ 2 ≤ realGolombNum n ∧
        realGolombNum n ≤ (intGolombNum n : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ realGolombNum n / (n : ℝ) ^ 2) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ (intGolombNum n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 1) :=
  ⟨fun n hn ↦ ⟨erdosTuran_lower_bound n hn, realGolombNum_le_intGolombNum n⟩,
    tendsto_realGolombNum_div_sq, tendsto_intGolombNum_div_sq⟩

end Golomb
