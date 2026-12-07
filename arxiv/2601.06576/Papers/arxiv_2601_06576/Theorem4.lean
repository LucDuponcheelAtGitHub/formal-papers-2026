module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gurninder Singh Sandhu, Geetika Gudwani,
   Mohammadi El Hamdoui, "Commutativity criteria for prime rings with involution via pairs of
   endomorphisms", arXiv:2601.06576v2 (arXiv:2601.06576), https://arxiv.org/abs/2601.06576.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06576.Defs

import Papers.arxiv_2601_06576.Lemma0
import PaperLib.RingTheory.Noncommutative.PrimeInvolution.StarCentrality
import PaperLib.RingTheory.Noncommutative.PrimeInvolution.Endomorphism
import Mathlib.Tactic.Abel

/-!
# Commutativity Criteria and Dichotomies for `(A₄)` and `(A₂)`

Formalizes the commutativity criteria and dichotomies for pairs of non-unital ring endomorphisms
`g₁ g₂ : R →ₙ+* R` on a `2`-torsion-free associative (possibly non-unital) prime `⋆`-ring `R` with
an involution of the second kind satisfying `(A₄)` or `(A₂)` in `arXiv:2601.06576v2`. All results
hold under standard Lean axioms.

## Mathematical summary

* **Unconditional commutativity for `(A₄)` (`lem2_condA4`, `thm4_condA4`)**: the `(A₄)` branch of
  `\label{LEM-2}` (`lem2_condA4`) and the unrestricted `(A₄)` corollary answering the compiled
  Section 2 `(A₄)` question (`thm4_condA4`, removing `g₁|_{H(R)∩Z(R)} = id`) hold unconditionally
  without nontriviality assumptions on `g₁` and `g₂`. When both `g₁` and `g₂` negate central
  skew-adjoint elements, polarization yields `g₁ x * g₂ (star y) + star x * y ∈ Set.center R`,
  which forces `g₁ x + star x ∈ Set.center R`, `g₂ x + star x ∈ Set.center R`, and hence
  `⁅a, b⁆ * ⁅c, d⁆ ∈ Set.center R`, implying commutativity.
* **Sharp dichotomies and repaired criteria for `(A₂)` (`lem2_condA2_dichotomy`,
  `lem2_condA2_repaired`, `thm4_condA2_dichotomy`, `thm4_condA2_repaired`)**: under `(A₂)` (the
  `(A₂)` branch of `\label{LEM-2}` and compiled `\label{thm-4}`), the structural dichotomy
  produces `g₁ h * g₂ h = +h * h` on `selfAdjoint R ∩ Set.center R` and
  `g₁ x + g₂ (star x) + (x + star x) ∈ Set.center R`. On a noncommutative ring this forces
  `g₁ h = g₂ h = h` on `selfAdjoint R ∩ Set.center R`, `g₁ k = g₂ k = -k` on
  `skewAdjoint R ∩ Set.center R`, and `g₁ x + star x, g₂ x + star x ∈ Set.center R` (witnessed
  by `Matrix (Fin 2) (Fin 2) ℂ` with `Matrix.symplecticConjEndo`). Adding the exclusion
  `∃ k ∈ skewAdjoint R, k ∈ Set.center R ∧ (g₁ k ≠ -k ∨ g₂ k ≠ -k)` recovers commutativity.

## Main declarations

* `Papers.arxiv_2601_06576.lem2_condA4`
* `Papers.arxiv_2601_06576.thm4_condA4`
* `Papers.arxiv_2601_06576.lem2_condA2_dichotomy`
* `Papers.arxiv_2601_06576.lem2_condA2_repaired`
* `Papers.arxiv_2601_06576.thm4_condA2_dichotomy`
* `Papers.arxiv_2601_06576.thm4_condA2_repaired`

## Source correspondence

* `arXiv:2601.06576v2` (`Sandhu,_Gudwani_and_Hamdoui.tex`):
  - Section 2 `(A₄)` question (lines 168–176, item `(A₄)` at line 173): answered unconditionally
    by `thm4_condA4`.
  - `\label{LEM-2}` (lines 438–523): `(A₄)` branch proved unconditionally in `lem2_condA4`;
    `(A₂)` branch formalized via `lem2_condA2_dichotomy` and `lem2_condA2_repaired`.
  - `\label{thm-4}` (lines 526–532, stating `(A₂)`): formalized via `thm4_condA2_dichotomy` and
    `thm4_condA2_repaired`.

## Formalization Notes

* **Statement discrepancy for `(A₂)` in `\label{LEM-2}` and `\label{thm-4}`**: on
  `Matrix (Fin 2) (Fin 2) ℂ` with conjugate transposition and `g₁ = g₂ = Matrix.symplecticConjEndo`,
  all hypotheses of `(A₂)` in `\label{LEM-2}` and `\label{thm-4}` hold while the ring is
  noncommutative (proved in `Papers.arxiv_2601_06576.Errata` and documented in
  `README.md#formalization-notes`). In `\label{LEM-2}`, `g₁ h * g₂ h = +h * h` gives
  `g₂ h = +h` (rather than `-h`), so Case (ii) under `(A₂)` yields `g₂ y + star y ∈ Set.center R`
  rather than `g₂ y - star y ∈ Set.center R`. Excluding `∀ k ∈ skewAdjoint R ∩ Set.center R,
  g₁ k = -k ∧ g₂ k = -k` restores commutativity (`lem2_condA2_repaired`, `thm4_condA2_repaired`).
-/

public section

namespace Papers.arxiv_2601_06576

open PaperLib

/-! ### 1. Center arithmetic and shared structural helpers -/

section Helpers

private theorem add_mem_center {R : Type*} [NonUnitalRing R] {a b : R}
    (ha : a ∈ Set.center R) (hb : b ∈ Set.center R) : a + b ∈ Set.center R := by
  have hnb : -b ∈ Set.center R := by
    simpa only [zero_sub] using sub_mem_center zero_mem_center hb
  simpa only [sub_neg_eq_add] using sub_mem_center ha hnb

private theorem neg_mem_center {R : Type*} [NonUnitalRing R] {a : R}
    (ha : a ∈ Set.center R) : -a ∈ Set.center R := by
  simpa only [zero_sub] using sub_mem_center zero_mem_center ha

private theorem mul_mem_center {R : Type*} [NonUnitalRing R] {a b : R}
    (ha : a ∈ Set.center R) (hb : b ∈ Set.center R) : a * b ∈ Set.center R :=
  Semigroup.mem_center_iff.mpr fun g ↦ by
    rw [← mul_assoc, Semigroup.mem_center_iff.mp ha g, mul_assoc,
      Semigroup.mem_center_iff.mp hb g, ← mul_assoc]

private theorem mem_center_of_mul_center_right {R : Type*} [NonUnitalRing R] [IsPrimeRing R]
    {c u : R} (hc : c ∈ Set.center R) (hc0 : c ≠ 0) (hu : u * c ∈ Set.center R) :
    u ∈ Set.center R :=
  (IsPrimeRing.mem_center_or_eq_zero_of_mul_mem_center hc hu).resolve_right hc0

private theorem mem_center_of_two_nsmul_mul_center {R : Type*} [NonUnitalRing R] [IsPrimeRing R]
    (h2 : Ring.IsNTorsionFree 2 R) {k u : R} (hk_cent : k ∈ Set.center R) (hk0 : k ≠ 0)
    (hu : (2 : ℕ) • (u * k) ∈ Set.center R) : u ∈ Set.center R :=
  mem_center_of_mul_center_right hk_cent hk0 (h2.mem_center_of_two_nsmul_mem_center hu)

private theorem mul_comm_of_forall_star_mul_center {R : Type*} [NonUnitalRing R] [IsPrimeRing R]
    [StarRing R] (h : ∀ x y : R, star x * y ∈ Set.center R) : ∀ x y : R, x * y = y * x :=
  IsPrimeRing.mul_comm_of_forall_mul_mem_center fun x y ↦ by
    simpa only [star_star] using h (star x) y

private theorem mul_comm_of_forall_mul_star_center {R : Type*} [NonUnitalRing R] [IsPrimeRing R]
    [StarRing R] (h : ∀ x y : R, x * star y ∈ Set.center R) : ∀ x y : R, x * y = y * x :=
  IsPrimeRing.mul_comm_of_forall_mul_mem_center fun x y ↦ by
    simpa only [star_star] using h x (star y)

private theorem map_selfAdjoint_center_right_eq {R : Type*} [NonUnitalRing R] [IsPrimeRing R]
    [StarRing R] {g₁ g₂ : R →ₙ+* R}
    (heq : ∀ h ∈ selfAdjoint R, h ∈ Set.center R → g₁ h * g₂ h = h * h)
    (hg1h : ∀ h ∈ selfAdjoint R, h ∈ Set.center R → g₁ h = h) :
    ∀ h ∈ selfAdjoint R, h ∈ Set.center R → g₂ h = h := by
  intro h hh hz
  by_cases h0 : h = 0
  · simp [h0]
  · have hprod : h * (g₂ h - h) = 0 := by
      calc
        h * (g₂ h - h) = h * g₂ h - h * h := mul_sub h (g₂ h) h
        _ = g₁ h * g₂ h - h * h := by rw [hg1h h hh hz]
        _ = 0 := by rw [heq h hh hz, sub_self]
    exact sub_eq_zero.mp
      ((IsPrimeRing.eq_zero_or_eq_zero_of_mem_center_mul_eq_zero hz hprod).resolve_left h0)

private theorem map_skewAdjoint_center_eq_or_neg {R : Type*} [NonUnitalRing R] [IsPrimeRing R]
    [StarRing R] {g : R →ₙ+* R} (hcent : ∀ c ∈ Set.center R, g c ∈ Set.center R)
    (hfix : ∀ h ∈ selfAdjoint R, h ∈ Set.center R → g h = h) :
    ∀ k ∈ skewAdjoint R, k ∈ Set.center R → g k = k ∨ g k = -k := by
  intro k hk_skew hk_cent
  have hsq_sa : k * k ∈ selfAdjoint R := selfAdjoint.sq_mem_of_mem_skewAdjoint hk_skew
  have hsq_cent : k * k ∈ Set.center R := mul_mem_center hk_cent hk_cent
  have hsq : g k * g k = k * k := by
    rw [← map_mul, hfix (k * k) hsq_sa hsq_cent]
  exact eq_or_eq_neg_of_sq_eq_sq_center (hcent k hk_cent) hk_cent hsq

private theorem skew_diff_of_lin_add {R : Type*} [NonUnitalRing R] [StarRing R]
    {g₁ g₂ : R →ₙ+* R} (hlin : ∀ x : R, g₁ x + g₂ (star x) + (x + star x) ∈ Set.center R)
    (x : R) : g₁ (x - star x) - g₂ (x - star x) ∈ Set.center R := by
  have h := hlin (x - star x)
  rwa [star_sub_star, map_neg, add_neg_cancel, add_zero, ← sub_eq_add_neg] at h

private theorem map_add_star_of_map_star_add {R : Type*} [NonUnitalRing R] [StarRing R]
    {g₁ g₂ : R →ₙ+* R} (hlin : ∀ x : R, g₁ x + g₂ (star x) + (x + star x) ∈ Set.center R)
    (hg2 : ∀ y : R, g₂ (star y) + y ∈ Set.center R) :
    (∀ x : R, g₁ x + star x ∈ Set.center R) ∧ (∀ x : R, g₂ x + star x ∈ Set.center R) := by
  refine ⟨fun x ↦ ?_, fun x ↦ by simpa only [star_star] using hg2 (star x)⟩
  have h := sub_mem_center (hlin x) (hg2 x)
  have hid : g₁ x + g₂ (star x) + (x + star x) - (g₂ (star x) + x) = g₁ x + star x := by abel
  rwa [hid] at h

private theorem map_lie_eq_neg_star_lie {R : Type*} [NonUnitalRing R] [StarRing R]
    {g : R →ₙ+* R} (hsum : ∀ x : R, g x + star x ∈ Set.center R) (a b : R) :
    g ⁅a, b⁆ = -star ⁅a, b⁆ := by
  have h1 : ⁅g a + star a, g b⁆ = 0 :=
    NonUnitalRing.lie_eq_zero_of_mem_center_left (hsum a) (g b)
  have h2 : ⁅star a, g b + star b⁆ = 0 :=
    NonUnitalRing.lie_eq_zero_of_mem_center_right (hsum b) (star a)
  have hadd1 : ⁅g a + star a, g b⁆ = ⁅g a, g b⁆ + ⁅star a, g b⁆ := by
    simp only [Ring.lie_def, add_mul, mul_add]
    abel
  have hadd2 : ⁅star a, g b + star b⁆ = ⁅star a, g b⁆ + ⁅star a, star b⁆ := by
    simp only [Ring.lie_def, mul_add, add_mul]
    abel
  rw [hadd1] at h1
  rw [hadd2] at h2
  have hlie : ⁅g a, g b⁆ = ⁅star a, star b⁆ := by
    calc
      ⁅g a, g b⁆ = -⁅star a, g b⁆ := eq_neg_of_add_eq_zero_left h1
      _ = ⁅star a, star b⁆ := (eq_neg_of_add_eq_zero_right h2).symm
  have hg_lie : g ⁅a, b⁆ = ⁅g a, g b⁆ := by
    rw [Ring.lie_def, map_sub, map_mul, map_mul, Ring.lie_def]
  rw [hg_lie, hlie, NonUnitalRing.star_lie_eq_neg, neg_neg]

private theorem map_lie_star_eq_neg_lie {R : Type*} [NonUnitalRing R] [StarRing R]
    {g : R →ₙ+* R} (hsum : ∀ x : R, g x + star x ∈ Set.center R) (c d : R) :
    g (star ⁅c, d⁆) = -⁅c, d⁆ := by
  have h1 := map_lie_eq_neg_star_lie hsum (star d) (star c)
  simpa only [NonUnitalRing.star_lie, star_star] using h1

end Helpers

/-! ### 2. Shared reduction from `lemma0_condA*_structural` to `g₁ h = h` -/

section SharedReduction

private theorem three_way_split_of_structural {R : Type*} [NonUnitalRing R] [IsPrimeRing R]
    [StarRing R] {g₁ g₂ : R →ₙ+* R}
    (hlin : ∀ x : R, g₁ x + g₂ (star x) + (x + star x) ∈ Set.center R)
    (hg1_cent : ∀ c ∈ Set.center R, g₁ c ∈ Set.center R)
    (hg2_cent : ∀ c ∈ Set.center R, g₂ c ∈ Set.center R) :
    (∀ x : R, g₁ x ∈ Set.center R) ∨
      (∀ k ∈ skewAdjoint R, k ∈ Set.center R → g₂ k + g₁ k = 0) ∨
      (∀ h ∈ selfAdjoint R, h ∈ Set.center R → g₁ h = h) := by
  by_contra! hnot
  rcases hnot with ⟨⟨x₀, hx₀⟩, ⟨k₀, hk₀_skew, hk₀_cent, hk₀_ne⟩, ⟨h₀, hh₀_sa, hh₀_cent, hh₀_ne⟩⟩
  have hlin_h₀ : ∀ x : R, g₁ x * (g₁ h₀ - h₀) + g₂ (star x) * (g₂ h₀ - h₀) ∈ Set.center R := by
    intro x
    have h1 := mul_mem_center (hlin x) hh₀_cent
    have h2' := hlin (x * h₀)
    have hsub := sub_mem_center h2' h1
    have hid :
        (g₁ (x * h₀) + g₂ (star (x * h₀)) + (x * h₀ + star (x * h₀))) -
          (g₁ x + g₂ (star x) + (x + star x)) * h₀ =
          g₁ x * (g₁ h₀ - h₀) + g₂ (star x) * (g₂ h₀ - h₀) := by
      rw [map_mul, star_mul_selfAdjoint_center hh₀_sa hh₀_cent, map_mul]
      simp only [add_mul, mul_sub]
      abel
    rwa [hid] at hsub
  have hprod : g₁ x₀ * ((g₂ k₀ + g₁ k₀) * (g₁ h₀ - h₀)) ∈ Set.center R := by
    have h1 := mul_mem_center (hg2_cent k₀ hk₀_cent) (hlin_h₀ x₀)
    have h2' := hlin_h₀ (x₀ * k₀)
    have hadd := add_mem_center h1 h2'
    have hcomm1 : g₂ k₀ * (g₁ x₀ * (g₁ h₀ - h₀)) = g₁ x₀ * (g₂ k₀ * (g₁ h₀ - h₀)) := by
      rw [← mul_assoc, mem_center_comm (hg2_cent k₀ hk₀_cent) (g₁ x₀), mul_assoc]
    have hcomm2 : g₂ (star x₀) * g₂ k₀ * (g₂ h₀ - h₀) =
        g₂ k₀ * (g₂ (star x₀) * (g₂ h₀ - h₀)) := by
      rw [← mem_center_comm (hg2_cent k₀ hk₀_cent) (g₂ (star x₀)), mul_assoc]
    have hid :
        g₂ k₀ * (g₁ x₀ * (g₁ h₀ - h₀) + g₂ (star x₀) * (g₂ h₀ - h₀)) +
          (g₁ (x₀ * k₀) * (g₁ h₀ - h₀) + g₂ (star (x₀ * k₀)) * (g₂ h₀ - h₀)) =
          g₁ x₀ * ((g₂ k₀ + g₁ k₀) * (g₁ h₀ - h₀)) := by
      rw [map_mul, map_star_mul_skewAdjoint_center g₂ hk₀_skew hk₀_cent, neg_mul, hcomm2,
        mul_add, hcomm1, mul_assoc (g₁ x₀) (g₁ k₀), add_mul, mul_add]
      abel
    rwa [hid] at hadd
  have hc1 : g₂ k₀ + g₁ k₀ ∈ Set.center R :=
    add_mem_center (hg2_cent k₀ hk₀_cent) (hg1_cent k₀ hk₀_cent)
  have hc2 : g₁ h₀ - h₀ ∈ Set.center R :=
    sub_mem_center (hg1_cent h₀ hh₀_cent) hh₀_cent
  have hc12_cent : (g₂ k₀ + g₁ k₀) * (g₁ h₀ - h₀) ∈ Set.center R := mul_mem_center hc1 hc2
  have hc12_ne : (g₂ k₀ + g₁ k₀) * (g₁ h₀ - h₀) ≠ 0 := fun h0 ↦ by
    rcases IsPrimeRing.eq_zero_or_eq_zero_of_mul_mem_center_eq_zero hc2 h0 with hk | hh
    · exact hk₀_ne hk
    · exact hh₀_ne (sub_eq_zero.mp hh)
  exact hx₀ (mem_center_of_mul_center_right hc12_cent hc12_ne hprod)

private theorem mul_comm_of_case_a {R : Type*} [NonUnitalRing R] [IsPrimeRing R] [StarRing R]
    [StarRing.IsSecondKind R] (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R}
    (hlin : ∀ x : R, g₁ x + g₂ (star x) + (x + star x) ∈ Set.center R)
    (hsk : ∀ x : R,
      g₁ (x - star x) * g₂ (x - star x) + (x - star x) * (x - star x) ∈ Set.center R)
    (hg1_all : ∀ x : R, g₁ x ∈ Set.center R) : ∀ x y : R, x * y = y * x := by
  have hdiff := skew_diff_of_lin_add hlin
  refine StarRing.IsSecondKind.mul_comm_of_forall_skewAdjoint_sq_mem_center fun s hs ↦ ?_
  have hsq2 : (s - star s) * (s - star s) ∈ Set.center R := by
    have hmul := mul_mem_center (hg1_all (s - star s)) (hdiff s)
    have hadd := add_mem_center hmul (hsk s)
    have hid1 :
        g₁ (s - star s) * (g₁ (s - star s) - g₂ (s - star s)) +
          (g₁ (s - star s) * g₂ (s - star s) + (s - star s) * (s - star s)) =
          g₁ (s - star s) * g₁ (s - star s) + (s - star s) * (s - star s) := by
      rw [mul_sub]
      abel
    rw [hid1] at hadd
    have hsub :=
      sub_mem_center hadd (mul_mem_center (hg1_all (s - star s)) (hg1_all (s - star s)))
    rwa [add_sub_cancel_left] at hsub
  have hfour : (2 : ℕ) • ((2 : ℕ) • (s * s)) ∈ Set.center R := by
    have hs2 : s - star s = (2 : ℕ) • s := by
      rw [skewAdjoint.mem_iff.mp hs, sub_neg_eq_add, two_nsmul]
    have hsq_eq : (2 : ℕ) • ((2 : ℕ) • (s * s)) = (s - star s) * (s - star s) := by
      rw [hs2]
      simp only [two_nsmul, add_mul, mul_add]
    rwa [hsq_eq]
  exact h2.mem_center_of_two_nsmul_mem_center (h2.mem_center_of_two_nsmul_mem_center hfour)

private theorem mul_comm_of_case_b {R : Type*} [NonUnitalRing R] [IsPrimeRing R] [StarRing R]
    [StarRing.IsSecondKind R] (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R}
    (hlin : ∀ x : R, g₁ x + g₂ (star x) + (x + star x) ∈ Set.center R)
    (hg1_cent : ∀ c ∈ Set.center R, g₁ c ∈ Set.center R)
    (hk_sum : ∀ k ∈ skewAdjoint R, k ∈ Set.center R → g₂ k + g₁ k = 0) :
    ∀ x y : R, x * y = y * x := by
  obtain ⟨k₀, hk₀_skew, hk₀_cent, hk₀_ne⟩ :=
    StarRing.IsSecondKind.exists_mem_skewAdjoint_center_ne_zero R
  have hg2k : g₂ k₀ = -g₁ k₀ := eq_neg_of_add_eq_zero_left (hk_sum k₀ hk₀_skew hk₀_cent)
  by_cases hg1k0 : g₁ k₀ = 0
  · have hg2k0 : g₂ k₀ = 0 := by rw [hg2k, hg1k0, neg_zero]
    refine StarRing.IsSecondKind.mul_comm_of_forall_lie_star_mem_center fun x ↦ ?_
    have hx_sub : x - star x ∈ Set.center R := by
      have hxk := hlin (x * k₀)
      have hid :
          g₁ (x * k₀) + g₂ (star (x * k₀)) + (x * k₀ + star (x * k₀)) =
            (x - star x) * k₀ := by
        rw [map_mul, hg1k0, mul_zero, zero_add,
          map_star_mul_skewAdjoint_center g₂ hk₀_skew hk₀_cent, hg2k0, mul_zero, neg_zero,
          zero_add, star_mul_skewAdjoint_center hk₀_skew hk₀_cent, ← sub_eq_add_neg, sub_mul]
      rw [hid] at hxk
      exact mem_center_of_mul_center_right hk₀_cent hk₀_ne hxk
    have hlie0 : ⁅x, star x⁆ = 0 := by
      have h1 : ⁅x - star x, star x⁆ = 0 :=
        NonUnitalRing.lie_eq_zero_of_mem_center_left hx_sub (star x)
      have hid : ⁅x - star x, star x⁆ = ⁅x, star x⁆ := by
        simp only [Ring.lie_def, sub_mul, mul_sub]
        abel
      rwa [hid] at h1
    rw [hlie0]
    exact zero_mem_center
  · have hdiff := skew_diff_of_lin_add hlin
    have hsum : ∀ x : R, g₁ (x + star x) + g₂ (x + star x) ∈ Set.center R := fun x ↦ by
      have hxk := hdiff (x * k₀)
      have hsub_eq : x * k₀ - star (x * k₀) = (x + star x) * k₀ := by
        rw [star_mul_skewAdjoint_center hk₀_skew hk₀_cent, sub_neg_eq_add, add_mul]
      have hid :
          g₁ (x * k₀ - star (x * k₀)) - g₂ (x * k₀ - star (x * k₀)) =
            (g₁ (x + star x) + g₂ (x + star x)) * g₁ k₀ := by
        rw [hsub_eq, map_mul, map_mul, hg2k, mul_neg, sub_neg_eq_add, add_mul]
      rw [hid] at hxk
      exact mem_center_of_mul_center_right (hg1_cent k₀ hk₀_cent) hg1k0 hxk
    refine StarRing.IsSecondKind.mul_comm_of_forall_lie_star_mem_center fun x ↦ ?_
    have hxs_cent : x + star x ∈ Set.center R := by
      have hx_lin := hlin (x + star x)
      rw [star_add_star] at hx_lin
      have htwo : (2 : ℕ) • (x + star x) ∈ Set.center R := by
        have hsub := sub_mem_center hx_lin (hsum x)
        have hid :
            g₁ (x + star x) + g₂ (x + star x) + (x + star x + (x + star x)) -
              (g₁ (x + star x) + g₂ (x + star x)) = (2 : ℕ) • (x + star x) := by
          rw [two_nsmul]
          abel
        rwa [hid] at hsub
      exact h2.mem_center_of_two_nsmul_mem_center htwo
    have hlie0 : ⁅x, star x⁆ = 0 := by
      have h1 : ⁅x, x + star x⁆ = 0 :=
        NonUnitalRing.lie_eq_zero_of_mem_center_right hxs_cent x
      have hid : ⁅x, x + star x⁆ = ⁅x, star x⁆ := by
        simp only [Ring.lie_def, mul_add, add_mul]
        abel
      rwa [hid] at h1
    rw [hlie0]
    exact zero_mem_center

private theorem mul_comm_or_selfAdjoint_center_fix {R : Type*} [NonUnitalRing R] [IsPrimeRing R]
    [StarRing R] [StarRing.IsSecondKind R] (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R}
    (hlin : ∀ x : R, g₁ x + g₂ (star x) + (x + star x) ∈ Set.center R)
    (hg1_cent : ∀ c ∈ Set.center R, g₁ c ∈ Set.center R)
    (hg2_cent : ∀ c ∈ Set.center R, g₂ c ∈ Set.center R)
    (hsk : ∀ x : R,
      g₁ (x - star x) * g₂ (x - star x) + (x - star x) * (x - star x) ∈ Set.center R) :
    (∀ x y : R, x * y = y * x) ∨ (∀ h ∈ selfAdjoint R, h ∈ Set.center R → g₁ h = h) := by
  rcases three_way_split_of_structural hlin hg1_cent hg2_cent with hca | hcb | hcc
  · exact Or.inl (mul_comm_of_case_a h2 hlin hsk hca)
  · exact Or.inl (mul_comm_of_case_b h2 hlin hg1_cent hcb)
  · exact Or.inr hcc

end SharedReduction

/-! ### 3. Polarization helpers for `(A₄)` and `(A₂)` -/

section PolarizeSkew

private theorem polarize_condA4_mul_skew {R : Type*} [NonUnitalRing R] [StarRing R]
    {g₁ g₂ : R →ₙ+* R} (hA : CondA4 g₁ g₂) {k : R} (hk_skew : k ∈ skewAdjoint R)
    (hk_cent : k ∈ Set.center R) (hg1_cent_k : g₁ k ∈ Set.center R) (x y : R) :
    -(g₁ x * g₂ (star y)) * g₂ k + (g₁ y * g₂ (star x)) * g₁ k +
      (star x * y) * k - (star y * x) * k ∈ Set.center R := by
  have hpol := hA.polarize x (y * k)
  have hid :
      g₁ x * g₂ (star (y * k)) + g₁ (y * k) * g₂ (star x) +
        star x * (y * k) + star (y * k) * x =
        -(g₁ x * g₂ (star y)) * g₂ k + (g₁ y * g₂ (star x)) * g₁ k +
          (star x * y) * k - (star y * x) * k := by
    rw [map_star_mul_skewAdjoint_center g₂ hk_skew hk_cent, mul_neg, ← mul_assoc, neg_mul,
      map_mul, mul_assoc (g₁ y) (g₁ k), mem_center_comm hg1_cent_k (g₂ (star x)), ← mul_assoc,
      mul_assoc (star x) y k, star_mul_skewAdjoint_center hk_skew hk_cent, neg_mul,
      mul_assoc (star y) k x, mem_center_comm hk_cent x, ← mul_assoc (star y) x k,
      ← sub_eq_add_neg]
  rwa [hid] at hpol

private theorem polarize_condA2_mul_skew {R : Type*} [NonUnitalRing R] [StarRing R]
    {g₁ g₂ : R →ₙ+* R} (hA : CondA2 g₁ g₂) {k : R} (hk_skew : k ∈ skewAdjoint R)
    (hk_cent : k ∈ Set.center R) (hg1_cent_k : g₁ k ∈ Set.center R) (x y : R) :
    -(g₁ x * g₂ (star y)) * g₂ k + (g₁ y * g₂ (star x)) * g₁ k -
      (x * star y) * k + (y * star x) * k ∈ Set.center R := by
  have hpol := hA.polarize x (y * k)
  have hid :
      g₁ x * g₂ (star (y * k)) + g₁ (y * k) * g₂ (star x) +
        x * star (y * k) + (y * k) * star x =
        -(g₁ x * g₂ (star y)) * g₂ k + (g₁ y * g₂ (star x)) * g₁ k -
          (x * star y) * k + (y * star x) * k := by
    rw [map_star_mul_skewAdjoint_center g₂ hk_skew hk_cent, mul_neg, ← mul_assoc, neg_mul,
      map_mul, mul_assoc (g₁ y) (g₁ k), mem_center_comm hg1_cent_k (g₂ (star x)), ← mul_assoc,
      star_mul_skewAdjoint_center hk_skew hk_cent, mul_neg, ← mul_assoc, mul_assoc y k (star x),
      mem_center_comm hk_cent (star x), ← mul_assoc, ← sub_eq_add_neg]
  rwa [hid] at hpol

private theorem condA4_skew_case_kk {R : Type*} [NonUnitalRing R] [IsPrimeRing R] [StarRing R]
    (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R} (hA : CondA4 g₁ g₂) {k h₀ : R}
    (hk_skew : k ∈ skewAdjoint R) (hk_cent : k ∈ Set.center R) (hk0 : k ≠ 0)
    (hh₀ : h₀ ∈ selfAdjoint R) (hz₀ : h₀ ∈ Set.center R) (h0 : h₀ ≠ 0)
    (hg1k : g₁ k = k) (hg2k : g₂ k = k) (hg2h₀ : g₂ h₀ = h₀) :
    ∀ x y : R, x * y = y * x := by
  have hg1_cent_k : g₁ k ∈ Set.center R := by rw [hg1k]; exact hk_cent
  have hcent : ∀ y : R, g₁ y + y ∈ Set.center R := fun y ↦ by
    have h1 := mul_mem_center (hA.polarize h₀ y) hk_cent
    have h2' := polarize_condA4_mul_skew hA hk_skew hk_cent hg1_cent_k h₀ y
    rw [hg1k, hg2k] at h2'
    have hadd := add_mem_center h1 h2'
    have htwo : (2 : ℕ) • ((g₁ y * g₂ (star h₀) + star h₀ * y) * k) ∈ Set.center R := by
      have hid :
          (g₁ h₀ * g₂ (star y) + g₁ y * g₂ (star h₀) + star h₀ * y + star y * h₀) * k +
            (-(g₁ h₀ * g₂ (star y)) * k + (g₁ y * g₂ (star h₀)) * k +
              (star h₀ * y) * k - (star y * h₀) * k) =
            (2 : ℕ) • ((g₁ y * g₂ (star h₀) + star h₀ * y) * k) := by
        simp only [add_mul, neg_mul, two_nsmul]
        abel
      rwa [hid] at hadd
    have hmem := mem_center_of_two_nsmul_mul_center h2 hk_cent hk0 htwo
    rw [selfAdjoint.mem_iff.mp hh₀, hg2h₀, mem_center_comm hz₀ y, ← add_mul] at hmem
    exact mem_center_of_mul_center_right hz₀ h0 hmem
  exact IsPrimeRing.mul_comm_of_forall_map_add_mem_center g₁ h2 hcent

private theorem condA4_skew_case_neg_neg {R : Type*} [NonUnitalRing R] [IsPrimeRing R]
    [StarRing R] (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R} (hA : CondA4 g₁ g₂)
    (hlin : ∀ x : R, g₁ x + g₂ (star x) + (x + star x) ∈ Set.center R) {k h₀ : R}
    (hk_skew : k ∈ skewAdjoint R) (hk_cent : k ∈ Set.center R) (hk0 : k ≠ 0)
    (hh₀ : h₀ ∈ selfAdjoint R) (hz₀ : h₀ ∈ Set.center R) (h0 : h₀ ≠ 0)
    (hg1k : g₁ k = -k) (hg2k : g₂ k = -k) (hg1h₀ : g₁ h₀ = h₀) :
    ∀ x y : R, x * y = y * x := by
  have hg1_cent_k : g₁ k ∈ Set.center R := by rw [hg1k]; exact neg_mem_center hk_cent
  have hC : ∀ x y : R, g₁ x * g₂ (star y) + star x * y ∈ Set.center R := fun x y ↦ by
    have h1 := mul_mem_center (hA.polarize x y) hk_cent
    have h2' := polarize_condA4_mul_skew hA hk_skew hk_cent hg1_cent_k x y
    rw [hg1k, hg2k] at h2'
    have hadd := add_mem_center h1 h2'
    have htwo : (2 : ℕ) • ((g₁ x * g₂ (star y) + star x * y) * k) ∈ Set.center R := by
      have hid :
          (g₁ x * g₂ (star y) + g₁ y * g₂ (star x) + star x * y + star y * x) * k +
            (-(g₁ x * g₂ (star y)) * (-k) + (g₁ y * g₂ (star x)) * (-k) +
              (star x * y) * k - (star y * x) * k) =
            (2 : ℕ) • ((g₁ x * g₂ (star y) + star x * y) * k) := by
        simp only [add_mul, mul_neg, neg_mul, neg_neg, two_nsmul]
        abel
      rwa [hid] at hadd
    exact mem_center_of_two_nsmul_mul_center h2 hk_cent hk0 htwo
  have hg2_star : ∀ y : R, g₂ (star y) + y ∈ Set.center R := fun y ↦ by
    have hmem := hC h₀ y
    rw [hg1h₀, selfAdjoint.mem_iff.mp hh₀, mem_center_comm hz₀ (g₂ (star y)),
      mem_center_comm hz₀ y, ← add_mul] at hmem
    exact mem_center_of_mul_center_right hz₀ h0 hmem
  obtain ⟨hg1s, hg2s⟩ := map_add_star_of_map_star_add hlin hg2_star
  have hstar_lie : ∀ a b c d : R, star ⁅a, b⁆ * ⁅c, d⁆ ∈ Set.center R := fun a b c d ↦ by
    have hcd := hC ⁅a, b⁆ ⁅c, d⁆
    rw [map_lie_eq_neg_star_lie hg1s, map_lie_star_eq_neg_lie hg2s, neg_mul_neg,
      ← two_nsmul] at hcd
    exact h2.mem_center_of_two_nsmul_mem_center hcd
  refine IsPrimeRing.mul_comm_of_forall_lie_mul_lie_mem_center fun a b c d ↦ ?_
  simpa only [NonUnitalRing.star_lie, star_star] using hstar_lie (star b) (star a) c d

private theorem condA4_skew_case_neg_pos {R : Type*} [NonUnitalRing R] [IsPrimeRing R]
    [StarRing R] (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R} (hA : CondA4 g₁ g₂) {k : R}
    (hk_skew : k ∈ skewAdjoint R) (hk_cent : k ∈ Set.center R) (hk0 : k ≠ 0)
    (hg1k : g₁ k = -k) (hg2k : g₂ k = k) : ∀ x y : R, x * y = y * x := by
  have hg1_cent_k : g₁ k ∈ Set.center R := by rw [hg1k]; exact neg_mem_center hk_cent
  refine mul_comm_of_forall_star_mul_center fun x y ↦ ?_
  have h1 := mul_mem_center (hA.polarize x y) hk_cent
  have h2' := polarize_condA4_mul_skew hA hk_skew hk_cent hg1_cent_k x y
  rw [hg1k, hg2k] at h2'
  have hadd := add_mem_center h1 h2'
  have htwo : (2 : ℕ) • ((star x * y) * k) ∈ Set.center R := by
    have hid :
        (g₁ x * g₂ (star y) + g₁ y * g₂ (star x) + star x * y + star y * x) * k +
          (-(g₁ x * g₂ (star y)) * k + (g₁ y * g₂ (star x)) * (-k) +
            (star x * y) * k - (star y * x) * k) =
          (2 : ℕ) • ((star x * y) * k) := by
      simp only [add_mul, mul_neg, neg_mul, two_nsmul]
      abel
    rwa [hid] at hadd
  exact mem_center_of_two_nsmul_mul_center h2 hk_cent hk0 htwo

private theorem condA4_skew_case_pos_neg {R : Type*} [NonUnitalRing R] [IsPrimeRing R]
    [StarRing R] (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R} (hA : CondA4 g₁ g₂) {k : R}
    (hk_skew : k ∈ skewAdjoint R) (hk_cent : k ∈ Set.center R) (hk0 : k ≠ 0)
    (hg1k : g₁ k = k) (hg2k : g₂ k = -k) : ∀ x y : R, x * y = y * x := by
  have hg1_cent_k : g₁ k ∈ Set.center R := by rw [hg1k]; exact hk_cent
  refine mul_comm_of_forall_star_mul_center fun y x ↦ ?_
  have h1 := mul_mem_center (hA.polarize x y) hk_cent
  have h2' := polarize_condA4_mul_skew hA hk_skew hk_cent hg1_cent_k x y
  rw [hg1k, hg2k] at h2'
  have hsub := sub_mem_center h1 h2'
  have htwo : (2 : ℕ) • ((star y * x) * k) ∈ Set.center R := by
    have hid :
        (g₁ x * g₂ (star y) + g₁ y * g₂ (star x) + star x * y + star y * x) * k -
          (-(g₁ x * g₂ (star y)) * (-k) + (g₁ y * g₂ (star x)) * k +
            (star x * y) * k - (star y * x) * k) =
          (2 : ℕ) • ((star y * x) * k) := by
      simp only [add_mul, mul_neg, neg_mul, neg_neg, two_nsmul]
      abel
    rwa [hid] at hsub
  exact mem_center_of_two_nsmul_mul_center h2 hk_cent hk0 htwo

private theorem condA2_skew_case_kk {R : Type*} [NonUnitalRing R] [IsPrimeRing R] [StarRing R]
    (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R} (hA : CondA2 g₁ g₂) {k h₀ : R}
    (hk_skew : k ∈ skewAdjoint R) (hk_cent : k ∈ Set.center R) (hk0 : k ≠ 0)
    (hh₀ : h₀ ∈ selfAdjoint R) (hz₀ : h₀ ∈ Set.center R) (h0 : h₀ ≠ 0)
    (hg1k : g₁ k = k) (hg2k : g₂ k = k) (hg2h₀ : g₂ h₀ = h₀) :
    ∀ x y : R, x * y = y * x := by
  have hg1_cent_k : g₁ k ∈ Set.center R := by rw [hg1k]; exact hk_cent
  have hcent : ∀ y : R, g₁ y + y ∈ Set.center R := fun y ↦ by
    have h1 := mul_mem_center (hA.polarize h₀ y) hk_cent
    have h2' := polarize_condA2_mul_skew hA hk_skew hk_cent hg1_cent_k h₀ y
    rw [hg1k, hg2k] at h2'
    have hadd := add_mem_center h1 h2'
    have htwo : (2 : ℕ) • ((g₁ y * g₂ (star h₀) + y * star h₀) * k) ∈ Set.center R := by
      have hid :
          (g₁ h₀ * g₂ (star y) + g₁ y * g₂ (star h₀) + h₀ * star y + y * star h₀) * k +
            (-(g₁ h₀ * g₂ (star y)) * k + (g₁ y * g₂ (star h₀)) * k -
              (h₀ * star y) * k + (y * star h₀) * k) =
            (2 : ℕ) • ((g₁ y * g₂ (star h₀) + y * star h₀) * k) := by
        simp only [add_mul, neg_mul, two_nsmul]
        abel
      rwa [hid] at hadd
    have hmem := mem_center_of_two_nsmul_mul_center h2 hk_cent hk0 htwo
    rw [selfAdjoint.mem_iff.mp hh₀, hg2h₀, ← add_mul] at hmem
    exact mem_center_of_mul_center_right hz₀ h0 hmem
  exact IsPrimeRing.mul_comm_of_forall_map_add_mem_center g₁ h2 hcent

private theorem condA2_skew_case_neg_pos {R : Type*} [NonUnitalRing R] [IsPrimeRing R]
    [StarRing R] (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R} (hA : CondA2 g₁ g₂) {k : R}
    (hk_skew : k ∈ skewAdjoint R) (hk_cent : k ∈ Set.center R) (hk0 : k ≠ 0)
    (hg1k : g₁ k = -k) (hg2k : g₂ k = k) : ∀ x y : R, x * y = y * x := by
  have hg1_cent_k : g₁ k ∈ Set.center R := by rw [hg1k]; exact neg_mem_center hk_cent
  refine mul_comm_of_forall_mul_star_center fun y x ↦ ?_
  have h1 := mul_mem_center (hA.polarize x y) hk_cent
  have h2' := polarize_condA2_mul_skew hA hk_skew hk_cent hg1_cent_k x y
  rw [hg1k, hg2k] at h2'
  have hadd := add_mem_center h1 h2'
  have htwo : (2 : ℕ) • ((y * star x) * k) ∈ Set.center R := by
    have hid :
        (g₁ x * g₂ (star y) + g₁ y * g₂ (star x) + x * star y + y * star x) * k +
          (-(g₁ x * g₂ (star y)) * k + (g₁ y * g₂ (star x)) * (-k) -
            (x * star y) * k + (y * star x) * k) =
          (2 : ℕ) • ((y * star x) * k) := by
      simp only [add_mul, mul_neg, neg_mul, two_nsmul]
      abel
    rwa [hid] at hadd
  exact mem_center_of_two_nsmul_mul_center h2 hk_cent hk0 htwo

private theorem condA2_skew_case_pos_neg {R : Type*} [NonUnitalRing R] [IsPrimeRing R]
    [StarRing R] (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R} (hA : CondA2 g₁ g₂) {k : R}
    (hk_skew : k ∈ skewAdjoint R) (hk_cent : k ∈ Set.center R) (hk0 : k ≠ 0)
    (hg1k : g₁ k = k) (hg2k : g₂ k = -k) : ∀ x y : R, x * y = y * x := by
  have hg1_cent_k : g₁ k ∈ Set.center R := by rw [hg1k]; exact hk_cent
  refine mul_comm_of_forall_mul_star_center fun x y ↦ ?_
  have h1 := mul_mem_center (hA.polarize x y) hk_cent
  have h2' := polarize_condA2_mul_skew hA hk_skew hk_cent hg1_cent_k x y
  rw [hg1k, hg2k] at h2'
  have hsub := sub_mem_center h1 h2'
  have htwo : (2 : ℕ) • ((x * star y) * k) ∈ Set.center R := by
    have hid :
        (g₁ x * g₂ (star y) + g₁ y * g₂ (star x) + x * star y + y * star x) * k -
          (-(g₁ x * g₂ (star y)) * (-k) + (g₁ y * g₂ (star x)) * k -
            (x * star y) * k + (y * star x) * k) =
          (2 : ℕ) • ((x * star y) * k) := by
      simp only [add_mul, mul_neg, neg_mul, neg_neg, two_nsmul]
      abel
    rwa [hid] at hsub
  exact mem_center_of_two_nsmul_mul_center h2 hk_cent hk0 htwo

private theorem condA2_skew_case_neg_neg_star_add {R : Type*} [NonUnitalRing R] [IsPrimeRing R]
    [StarRing R] (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R} (hA : CondA2 g₁ g₂) {k h₀ : R}
    (hk_skew : k ∈ skewAdjoint R) (hk_cent : k ∈ Set.center R) (hk0 : k ≠ 0)
    (hh₀ : h₀ ∈ selfAdjoint R) (hz₀ : h₀ ∈ Set.center R) (h0 : h₀ ≠ 0)
    (hg1k : g₁ k = -k) (hg2k : g₂ k = -k) (hg1h₀ : g₁ h₀ = h₀) :
    ∀ y : R, g₂ (star y) + y ∈ Set.center R := by
  have hg1_cent_k : g₁ k ∈ Set.center R := hg1k ▸ neg_mem_center hk_cent
  intro y
  have h1 := mul_mem_center (hA.polarize h₀ y) hk_cent
  have h2' := polarize_condA2_mul_skew hA hk_skew hk_cent hg1_cent_k h₀ y
  rw [hg1k, hg2k] at h2'
  have hadd := add_mem_center h1 h2'
  have htwo : (2 : ℕ) • ((g₁ h₀ * g₂ (star y) + y * star h₀) * k) ∈ Set.center R := by
    have hid :
        (g₁ h₀ * g₂ (star y) + g₁ y * g₂ (star h₀) + h₀ * star y + y * star h₀) * k +
          (-(g₁ h₀ * g₂ (star y)) * (-k) + (g₁ y * g₂ (star h₀)) * (-k) -
            (h₀ * star y) * k + (y * star h₀) * k) =
          (2 : ℕ) • ((g₁ h₀ * g₂ (star y) + y * star h₀) * k) := by
      simp only [add_mul, mul_neg, neg_mul, neg_neg, two_nsmul]
      abel
    rwa [hid] at hadd
  have hmem := mem_center_of_two_nsmul_mul_center h2 hk_cent hk0 htwo
  rw [hg1h₀, selfAdjoint.mem_iff.mp hh₀, mem_center_comm hz₀ (g₂ (star y)), ← add_mul] at hmem
  exact mem_center_of_mul_center_right hz₀ h0 hmem

end PolarizeSkew

/-! ### 4. Main commutativity criteria and sharp dichotomies for `(A₄)` and `(A₂)` -/

section MainTheorems

variable {R : Type*} [NonUnitalRing R] [IsPrimeRing R] [StarRing R] [StarRing.IsSecondKind R]

/-- **Commutativity criterion under `(A₄)` with central self-adjoint identity on `g₁`**:
in a `2`-torsion-free associative (possibly non-unital) prime `⋆`-ring `R` with an involution of
the second kind, if endomorphisms `g₁ g₂ : R →ₙ+* R` satisfy `(A₄)` and `g₁ h = h` for every
`h ∈ selfAdjoint R ∩ Set.center R`, then `R` is commutative (without requiring `g₁ ≠ id` or
`g₂ ≠ id`). -/
theorem lem2_condA4 (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R} (hA : CondA4 g₁ g₂)
    (hg₁h : ∀ h ∈ selfAdjoint R, h ∈ Set.center R → g₁ h = h) :
    ∀ x y : R, x * y = y * x := by
  rcases lemma0_condA4_structural h2 hA with hcomm | ⟨heq, hlin, hg1_cent, hg2_cent⟩
  · exact hcomm
  · have hg2h := map_selfAdjoint_center_right_eq heq hg₁h
    obtain ⟨k₀, hk₀_skew, hk₀_cent, hk₀_ne⟩ :=
      StarRing.IsSecondKind.exists_mem_skewAdjoint_center_ne_zero R
    obtain ⟨h₀, hh₀, hz₀, h0⟩ :=
      StarRing.IsSecondKind.exists_mem_selfAdjoint_center_ne_zero R
    rcases map_skewAdjoint_center_eq_or_neg hg1_cent hg₁h k₀ hk₀_skew hk₀_cent with hg1k | hg1k
    · rcases map_skewAdjoint_center_eq_or_neg hg2_cent hg2h k₀ hk₀_skew hk₀_cent with hg2k | hg2k
      · exact condA4_skew_case_kk h2 hA hk₀_skew hk₀_cent hk₀_ne hh₀ hz₀ h0 hg1k hg2k
          (hg2h h₀ hh₀ hz₀)
      · exact condA4_skew_case_pos_neg h2 hA hk₀_skew hk₀_cent hk₀_ne hg1k hg2k
    · rcases map_skewAdjoint_center_eq_or_neg hg2_cent hg2h k₀ hk₀_skew hk₀_cent with hg2k | hg2k
      · exact condA4_skew_case_neg_pos h2 hA hk₀_skew hk₀_cent hk₀_ne hg1k hg2k
      · exact condA4_skew_case_neg_neg h2 hA hlin hk₀_skew hk₀_cent hk₀_ne hh₀ hz₀ h0 hg1k hg2k
          (hg₁h h₀ hh₀ hz₀)

/-- **Commutativity criterion under `(A₄)`**: in a `2`-torsion-free associative (possibly
non-unital) prime `⋆`-ring `R` with an involution of the second kind, if endomorphisms
`g₁ g₂ : R →ₙ+* R` satisfy `(A₄)`, then `R` is commutative (without requiring `g₁ ≠ id` or
`g₂ ≠ id`). -/
theorem thm4_condA4 (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R} (hA : CondA4 g₁ g₂) :
    ∀ x y : R, x * y = y * x := by
  rcases lemma0_condA4_structural h2 hA with hcomm | ⟨_, hlin, hg1_cent, hg2_cent⟩
  · exact hcomm
  · have hsk : ∀ x : R,
        g₁ (x - star x) * g₂ (x - star x) + (x - star x) * (x - star x) ∈ Set.center R :=
      fun x ↦ by
        have hneg := neg_mem_center (hA.apply (x - star x))
        have hid :
            -(g₁ (x - star x) * g₂ (star (x - star x)) + star (x - star x) * (x - star x)) =
              g₁ (x - star x) * g₂ (x - star x) + (x - star x) * (x - star x) := by
          rw [star_sub_star, map_neg, mul_neg, neg_mul]
          abel
        rwa [hid] at hneg
    rcases mul_comm_or_selfAdjoint_center_fix h2 hlin hg1_cent hg2_cent hsk with hcomm | hg₁h
    · exact hcomm
    · exact lem2_condA4 h2 hA hg₁h

/-- **Sharp dichotomy under `(A₂)` with central self-adjoint identity on `g₁`**: in a
`2`-torsion-free associative (possibly non-unital) prime `⋆`-ring `R` with an involution of the
second kind, if `g₁ g₂ : R →ₙ+* R` satisfy `(A₂)` and `g₁ h = h` for all
`h ∈ selfAdjoint R ∩ Set.center R`, then either `R` is commutative, or both `g₁ x + star x` and
`g₂ x + star x` are central for all `x`, `g₂` fixes `selfAdjoint R ∩ Set.center R`, and both `g₁`
and `g₂` negate `skewAdjoint R ∩ Set.center R`. -/
theorem lem2_condA2_dichotomy (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R}
    (hA : CondA2 g₁ g₂) (hg₁h : ∀ h ∈ selfAdjoint R, h ∈ Set.center R → g₁ h = h) :
    (∀ x y : R, x * y = y * x) ∨
      ((∀ x : R, g₁ x + star x ∈ Set.center R) ∧
        (∀ x : R, g₂ x + star x ∈ Set.center R) ∧
        (∀ h ∈ selfAdjoint R, h ∈ Set.center R → g₂ h = h) ∧
        (∀ k ∈ skewAdjoint R, k ∈ Set.center R → g₁ k = -k ∧ g₂ k = -k)) := by
  by_cases hcomm : ∀ x y : R, x * y = y * x
  · exact Or.inl hcomm
  · have hstruct := (lemma0_condA2_structural h2 hA).resolve_left hcomm
    rcases hstruct with ⟨heq, hlin, hg1_cent, hg2_cent⟩
    have hg2h := map_selfAdjoint_center_right_eq heq hg₁h
    obtain ⟨h₀, hh₀, hz₀, h0⟩ :=
      StarRing.IsSecondKind.exists_mem_selfAdjoint_center_ne_zero R
    have hk_all : ∀ k ∈ skewAdjoint R, k ∈ Set.center R → g₁ k = -k ∧ g₂ k = -k := by
      intro k hk_skew hk_cent
      by_cases hk0 : k = 0
      · simp [hk0]
      · rcases map_skewAdjoint_center_eq_or_neg hg1_cent hg₁h k hk_skew hk_cent with hg1k | hg1k
        · rcases map_skewAdjoint_center_eq_or_neg hg2_cent hg2h k hk_skew hk_cent with
            hg2k | hg2k
          · exact False.elim (hcomm (condA2_skew_case_kk h2 hA hk_skew hk_cent hk0 hh₀ hz₀ h0
              hg1k hg2k (hg2h h₀ hh₀ hz₀)))
          · exact False.elim (hcomm (condA2_skew_case_pos_neg h2 hA hk_skew hk_cent hk0
              hg1k hg2k))
        · rcases map_skewAdjoint_center_eq_or_neg hg2_cent hg2h k hk_skew hk_cent with
            hg2k | hg2k
          · exact False.elim (hcomm (condA2_skew_case_neg_pos h2 hA hk_skew hk_cent hk0
              hg1k hg2k))
          · exact ⟨hg1k, hg2k⟩
    obtain ⟨k₀, hk₀_skew, hk₀_cent, hk₀_ne⟩ :=
      StarRing.IsSecondKind.exists_mem_skewAdjoint_center_ne_zero R
    obtain ⟨hg1k0, hg2k0⟩ := hk_all k₀ hk₀_skew hk₀_cent
    have hg2_star := condA2_skew_case_neg_neg_star_add h2 hA hk₀_skew hk₀_cent hk₀_ne hh₀ hz₀ h0
      hg1k0 hg2k0 (hg₁h h₀ hh₀ hz₀)
    obtain ⟨hg1s, hg2s⟩ := map_add_star_of_map_star_add hlin hg2_star
    exact Or.inr ⟨hg1s, hg2s, hg2h, hk_all⟩

/-- **Repaired commutativity criterion under `(A₂)` with central self-adjoint identity on `g₁`**:
excluding the obstruction where both `g₁` and `g₂` negate every central skew-adjoint element
forces `R` to be commutative. -/
theorem lem2_condA2_repaired (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R}
    (hA : CondA2 g₁ g₂) (hg₁h : ∀ h ∈ selfAdjoint R, h ∈ Set.center R → g₁ h = h)
    (hk : ∃ k ∈ skewAdjoint R, k ∈ Set.center R ∧ (g₁ k ≠ -k ∨ g₂ k ≠ -k)) :
    ∀ x y : R, x * y = y * x := by
  rcases lem2_condA2_dichotomy h2 hA hg₁h with hcomm | ⟨_, _, _, hk_all⟩
  · exact hcomm
  · obtain ⟨k, hk_skew, hk_cent, hne⟩ := hk
    obtain ⟨h1, h2'⟩ := hk_all k hk_skew hk_cent
    exact hne.elim (fun h ↦ False.elim (h h1)) (fun h ↦ False.elim (h h2'))

/-- **Sharp dichotomy under `(A₂)`**: in a `2`-torsion-free associative (possibly non-unital)
prime `⋆`-ring `R` with an involution of the second kind, if `g₁ g₂ : R →ₙ+* R` satisfy `(A₂)`,
then either `R` is commutative, or both `g₁ x + star x` and `g₂ x + star x` are central for all
`x`, both `g₁` and `g₂` fix `selfAdjoint R ∩ Set.center R`, and both `g₁` and `g₂` negate
`skewAdjoint R ∩ Set.center R`. -/
theorem thm4_condA2_dichotomy (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R}
    (hA : CondA2 g₁ g₂) :
    (∀ x y : R, x * y = y * x) ∨
      ((∀ x : R, g₁ x + star x ∈ Set.center R) ∧
        (∀ x : R, g₂ x + star x ∈ Set.center R) ∧
        (∀ h ∈ selfAdjoint R, h ∈ Set.center R → g₁ h = h ∧ g₂ h = h) ∧
        (∀ k ∈ skewAdjoint R, k ∈ Set.center R → g₁ k = -k ∧ g₂ k = -k)) := by
  rcases lemma0_condA2_structural h2 hA with hcomm | ⟨_, hlin, hg1_cent, hg2_cent⟩
  · exact Or.inl hcomm
  · have hsk : ∀ x : R,
        g₁ (x - star x) * g₂ (x - star x) + (x - star x) * (x - star x) ∈ Set.center R :=
      fun x ↦ by
        have hneg := neg_mem_center (hA.apply (x - star x))
        have hid :
            -(g₁ (x - star x) * g₂ (star (x - star x)) + (x - star x) * star (x - star x)) =
              g₁ (x - star x) * g₂ (x - star x) + (x - star x) * (x - star x) := by
          rw [star_sub_star, map_neg, mul_neg, mul_neg]
          abel
        rwa [hid] at hneg
    rcases mul_comm_or_selfAdjoint_center_fix h2 hlin hg1_cent hg2_cent hsk with hcomm | hg₁h
    · exact Or.inl hcomm
    · rcases lem2_condA2_dichotomy h2 hA hg₁h with hcomm | ⟨hg1s, hg2s, hg2h, hk_all⟩
      · exact Or.inl hcomm
      · exact Or.inr ⟨hg1s, hg2s, fun h hh hz ↦ ⟨hg₁h h hh hz, hg2h h hh hz⟩, hk_all⟩

/-- **Repaired commutativity criterion under `(A₂)`**: excluding the obstruction where both `g₁`
and `g₂` negate every central skew-adjoint element forces `R` to be commutative. -/
theorem thm4_condA2_repaired (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R}
    (hA : CondA2 g₁ g₂)
    (hk : ∃ k ∈ skewAdjoint R, k ∈ Set.center R ∧ (g₁ k ≠ -k ∨ g₂ k ≠ -k)) :
    ∀ x y : R, x * y = y * x := by
  rcases thm4_condA2_dichotomy h2 hA with hcomm | ⟨_, _, _, hk_all⟩
  · exact hcomm
  · obtain ⟨k, hk_skew, hk_cent, hne⟩ := hk
    obtain ⟨h1, h2'⟩ := hk_all k hk_skew hk_cent
    exact hne.elim (fun h ↦ False.elim (h h1)) (fun h ↦ False.elim (h h2'))

end MainTheorems

end Papers.arxiv_2601_06576
