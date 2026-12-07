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

import PaperLib.RingTheory.Noncommutative.PrimeInvolution.Endomorphism
import PaperLib.RingTheory.Noncommutative.PrimeInvolution.StarCentrality
import Mathlib.Tactic.Abel
import Papers.arxiv_2601_06576.Lemma0

/-!
# Commutativity Under `(A₁)` and `(A₃)` (`\label{LEM-1}` and `\label{thm-3}`)

Formalizes the intermediate self-adjoint-fixed commutativity lemma and the
main commutativity theorem for central `⋆`-identities `(A₁)` and `(A₃)` on a
`2`-torsion-free associative (possibly non-unital) prime `⋆`-ring `R` with an involution of the
second kind. All results hold under standard Lean axioms.

## Generalizations

* **Sharp nontriviality for `(A₁)`**: `lem1_condA1`, `lem1`, `thm3_condA1`, and `thm3` relax the
  source paper's hypothesis `g₁ ≠ id ∧ g₂ ≠ id` to the sharp disjunction
  `g₁ ≠ NonUnitalRingHom.id R ∨ g₂ ≠ NonUnitalRingHom.id R` (if `g₁ = g₂ = id`, then `(A₁)`
  reduces to `0 ∈ Set.center R`, which holds on noncommutative rings).
* **Unconditional `(A₃)`**: `lem1_condA3` and `thm3_condA3` omit nontriviality hypotheses on `g₁`
  and `g₂` completely, because `(A₃)` with `g₁ = g₂ = id` reduces to `⁅x, star x⁆ ∈ Set.center R`
  (or `⁅y, x⁆ ∈ Set.center R` in Case (i)), which already forces commutativity.

## Main declarations

* `Papers.arxiv_2601_06576.lem1_condA1`
* `Papers.arxiv_2601_06576.lem1_condA3`
* `Papers.arxiv_2601_06576.lem1`
* `Papers.arxiv_2601_06576.thm3_condA1`
* `Papers.arxiv_2601_06576.thm3_condA3`
* `Papers.arxiv_2601_06576.thm3`

## Source correspondence

* `arXiv:2601.06576v2` (`Sandhu,_Gudwani_and_Hamdoui.tex`):
  `\label{LEM-1}` (`lem1_condA1`, `lem1_condA3`, `lem1`) and `\label{thm-3}` (`thm3_condA1`,
  `thm3_condA3`, `thm3`). Case (i) of `lem1_condA1` dispatches directly via
  `IsPrimeRing.mul_comm_of_forall_map_sub_mem_center` on the nontrivial endomorphism without
  invoking external Corollary 2 of Boua et al. (2024).

## Formalization Notes

* **Sign typo in `(A-3c)` (Case (iii) of `\label{LEM-1}`)**: substituting `y ↦ y * k₀` with
  `g₁ k₀ = -k₀` and `g₂ k₀ = k₀` into `\label{A-3}` produces
  `(- g₁ x * g₂ (star y) - g₁ y * g₂ (star x) + x * star y - y * star x) * k₀ ∈ Set.center R`
  (with `-` rather than `+` on `g₁ x * g₂ (star y)` and `g₁ y * g₂ (star x)`), which cancels the
  endomorphism terms when added to `(A-3) * k₀` to yield `y * star x ∈ Set.center R`.
* **Equation label typos in Case (ii) of `\label{LEM-1}`**: the source cites `(AA-3)` and
  `(AB-2)` in place of `\label{A-3}` and `\label{AC-2}` (repaired here).
* **Sign typo in `\label{A-5}` and downstream `\label{A-14}` / `\label{A-15}` (Cases (a)–(b) of
  `\label{thm-3}`)**: substituting `x - star x` into `\label{A-4}` yields
  `g₁ (x - star x) - g₂ (x - star x) ∈ Set.center R` (with `- g₂`, rather than `+ g₂`).
  In Case (a), multiplying this corrected `(A-5)` by `g₁ (x - star x) ∈ Set.center R` and
  combining with `(A₁)` or `(A₃)` at `x - star x` still gives `(x - star x)^2 ∈ Set.center R`.
  In Case (b), substituting `x * k₀` (where `g₂ k₀ = -g₁ k₀`) into the corrected `(A-5)` gives
  `(g₁ (x + star x) + g₂ (x + star x)) * g₁ k₀ ∈ Set.center R` (rather than `(A-14)`'s `- g₂`,
  and avoiding the incompatible `(A-15)` difference `g₁ x - g₂ (star x)`); when `g₁ k₀ ≠ 0`,
  combining `g₁ (x + star x) + g₂ (x + star x) ∈ Set.center R` directly with `(A-4)` at
  `x + star x` yields `(2 : ℕ) • (x + star x) ∈ Set.center R`, hence `x + star x ∈ Set.center R`
  and `⁅x, star x⁆ = 0 ∈ Set.center R`.
-/

public section

namespace Papers.arxiv_2601_06576

open PaperLib

/-! ### 1. Private structural and cancellation helpers -/

section Helpers

private theorem map_selfAdjoint_center_right_eq {R : Type*} [NonUnitalRing R] [IsPrimeRing R]
    [StarRing R] {g₁ g₂ : R →ₙ+* R}
    (heq : ∀ h ∈ selfAdjoint R, h ∈ Set.center R → g₁ h * g₂ h = h * h)
    (hg₁h : ∀ h ∈ selfAdjoint R, h ∈ Set.center R → g₁ h = h)
    {h : R} (hh : h ∈ selfAdjoint R) (hz : h ∈ Set.center R) : g₂ h = h := by
  by_cases h0 : h = 0
  · rw [h0, map_zero]
  · have hgh : h * g₂ h - h * h = g₁ h * g₂ h - h * h := by rw [hg₁h h hh hz]
    have hmul : h * (g₂ h - h) = 0 := by
      rw [mul_sub, hgh, heq h hh hz, sub_self]
    exact sub_eq_zero.mp
      ((IsPrimeRing.eq_zero_or_eq_zero_of_mem_center_mul_eq_zero hz hmul).resolve_left h0)

private theorem map_skewAdjoint_center_sq_dichotomy {R : Type*} [NonUnitalRing R] [IsPrimeRing R]
    [StarRing R] {g : R →ₙ+* R}
    (hg_cent : ∀ c ∈ Set.center R, g c ∈ Set.center R)
    (hg_sa : ∀ h ∈ selfAdjoint R, h ∈ Set.center R → g h = h)
    {k : R} (hk_skew : k ∈ skewAdjoint R) (hk_cent : k ∈ Set.center R) :
    g k = k ∨ g k = -k := by
  have hsq : g k * g k = k * k := by
    rw [← map_mul, hg_sa (k * k) (selfAdjoint.sq_mem_of_mem_skewAdjoint hk_skew)
      (Set.mul_mem_center hk_cent hk_cent)]
  exact eq_or_eq_neg_of_sq_eq_sq_center (hg_cent k hk_cent) hk_cent hsq

private theorem cancel_two_center_right {R : Type*} [NonUnitalRing R] [IsPrimeRing R]
    (h2 : Ring.IsNTorsionFree 2 R) {k u : R} (hk : k ∈ Set.center R) (hk0 : k ≠ 0)
    (h : ((2 : ℕ) • u) * k ∈ Set.center R) : u ∈ Set.center R :=
  h2.mem_center_of_two_nsmul_mem_center
    ((IsPrimeRing.mem_center_or_eq_zero_of_mul_mem_center hk h).resolve_right hk0)

private theorem mul_comm_of_forall_lie_star_zero_center {R : Type*} [NonUnitalRing R]
    [IsPrimeRing R] [StarRing R] [StarRing.IsSecondKind R]
    (hlie : ∀ x : R, ⁅x, star x⁆ = 0) : ∀ x y : R, x * y = y * x :=
  StarRing.IsSecondKind.mul_comm_of_forall_lie_star_mem_center fun x ↦
    (hlie x).symm ▸ zero_mem_center

private theorem thm3_split {R : Type*} [NonUnitalRing R] [IsPrimeRing R] [StarRing R]
    {g₁ g₂ : R →ₙ+* R}
    (hlin : ∀ x : R, g₁ x + g₂ (star x) - (x + star x) ∈ Set.center R)
    (hg1_cent : ∀ c ∈ Set.center R, g₁ c ∈ Set.center R)
    (hg2_cent : ∀ c ∈ Set.center R, g₂ c ∈ Set.center R) :
    (∀ x : R, g₁ x ∈ Set.center R) ∨
      (∀ k ∈ skewAdjoint R, k ∈ Set.center R → g₂ k + g₁ k = 0) ∨
      (∀ h ∈ selfAdjoint R, h ∈ Set.center R → g₁ h = h) := by
  have h12 : ∀ {h : R}, h ∈ selfAdjoint R → h ∈ Set.center R →
      ∀ x : R, g₁ x * (g₁ h - h) + g₂ (star x) * (g₂ h - h) ∈ Set.center R := by
    intro h hh hz x
    have h11 : g₁ x * g₁ h + g₂ (star x) * g₂ h - (x + star x) * h ∈ Set.center R := by
      have hxh := hlin (x * h)
      rwa [map_mul, map_star_mul_selfAdjoint_center g₂ hh hz,
        star_mul_selfAdjoint_center hh hz, ← add_mul] at hxh
    have hmul := Set.mul_mem_center (hlin x) hz
    have hsub := sub_mem_center h11 hmul
    have hid :
        (g₁ x * g₁ h + g₂ (star x) * g₂ h - (x + star x) * h) -
          (g₁ x + g₂ (star x) - (x + star x)) * h =
        g₁ x * (g₁ h - h) + g₂ (star x) * (g₂ h - h) := by
      simp only [add_mul, sub_mul, mul_sub]
      abel
    rwa [hid] at hsub
  have hprod : ∀ {h : R}, h ∈ selfAdjoint R → h ∈ Set.center R →
      ∀ {k : R}, k ∈ skewAdjoint R → k ∈ Set.center R →
      ∀ x : R, (g₂ k + g₁ k) * (g₁ x * (g₁ h - h)) ∈ Set.center R := by
    intro h hh hz k hk_skew hk_cent x
    have h13 :
        g₁ k * (g₁ x * (g₁ h - h)) - g₂ k * (g₂ (star x) * (g₂ h - h)) ∈ Set.center R := by
      have hxk := h12 hh hz (x * k)
      have hc1 : g₁ k * g₁ x = g₁ x * g₁ k := mem_center_comm (hg1_cent k hk_cent) (g₁ x)
      have hc2 : g₂ k * g₂ (star x) = g₂ (star x) * g₂ k :=
        mem_center_comm (hg2_cent k hk_cent) (g₂ (star x))
      have hid :
          g₁ (x * k) * (g₁ h - h) + g₂ (star (x * k)) * (g₂ h - h) =
          g₁ k * (g₁ x * (g₁ h - h)) - g₂ k * (g₂ (star x) * (g₂ h - h)) := by
        rw [map_mul, map_star_mul_skewAdjoint_center g₂ hk_skew hk_cent, neg_mul,
          ← sub_eq_add_neg, mul_assoc (g₁ x), ← mul_assoc (g₁ k), hc1, mul_assoc (g₁ x),
          mul_assoc (g₂ (star x)), ← mul_assoc (g₂ k), hc2, mul_assoc (g₂ (star x))]
      rwa [hid] at hxk
    have hmul := Set.mul_mem_center (hg2_cent k hk_cent) (h12 hh hz x)
    have hsum := Set.add_mem_center hmul h13
    have hid :
        g₂ k * (g₁ x * (g₁ h - h) + g₂ (star x) * (g₂ h - h)) +
          (g₁ k * (g₁ x * (g₁ h - h)) - g₂ k * (g₂ (star x) * (g₂ h - h))) =
        (g₂ k + g₁ k) * (g₁ x * (g₁ h - h)) := by
      rw [mul_add, add_mul]
      abel
    rwa [hid] at hsum
  by_cases hga : ∀ x : R, g₁ x ∈ Set.center R
  · exact Or.inl hga
  · by_cases hgb : ∀ k ∈ skewAdjoint R, k ∈ Set.center R → g₂ k + g₁ k = 0
    · exact Or.inr (Or.inl hgb)
    · push Not at hga hgb
      obtain ⟨x₀, hx₀⟩ := hga
      obtain ⟨k₀, hk₀_skew, hk₀_cent, hk₀_ne⟩ := hgb
      refine Or.inr (Or.inr fun h hh hz ↦ ?_)
      have hgk_cent : g₂ k₀ + g₁ k₀ ∈ Set.center R :=
        Set.add_mem_center (hg2_cent k₀ hk₀_cent) (hg1_cent k₀ hk₀_cent)
      have hgx_prod : g₁ x₀ * (g₁ h - h) ∈ Set.center R :=
        (IsPrimeRing.mem_center_or_eq_zero_of_mem_center_mul hgk_cent
          (hprod hh hz hk₀_skew hk₀_cent x₀)).resolve_right hk₀_ne
      have hgh_cent : g₁ h - h ∈ Set.center R := sub_mem_center (hg1_cent h hz) hz
      exact sub_eq_zero.mp
        ((IsPrimeRing.mem_center_or_eq_zero_of_mul_mem_center hgh_cent hgx_prod).resolve_left hx₀)

private theorem thm3_core {R : Type*} [NonUnitalRing R] [IsPrimeRing R] [StarRing R]
    [StarRing.IsSecondKind R] (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R}
    (hlin : ∀ x : R, g₁ x + g₂ (star x) - (x + star x) ∈ Set.center R)
    (hg1_cent : ∀ c ∈ Set.center R, g₁ c ∈ Set.center R)
    (hg2_cent : ∀ c ∈ Set.center R, g₂ c ∈ Set.center R)
    (hsk : ∀ x : R,
      g₁ (x - star x) * g₂ (x - star x) - (x - star x) * (x - star x) ∈ Set.center R)
    (hcase_c : (∀ h ∈ selfAdjoint R, h ∈ Set.center R → g₁ h = h) → ∀ x y : R, x * y = y * x) :
    ∀ x y : R, x * y = y * x := by
  have h5 : ∀ x : R, g₁ (x - star x) - g₂ (x - star x) ∈ Set.center R := fun x ↦ by
    have h := hlin (x - star x)
    rwa [star_sub_star, map_neg, add_neg_cancel, sub_zero, ← sub_eq_add_neg] at h
  rcases thm3_split hlin hg1_cent hg2_cent with ha | hb | hc
  · refine StarRing.IsSecondKind.mul_comm_of_forall_skewAdjoint_sq_mem_center fun s hs ↦ ?_
    have hdiff_sq : ∀ x : R, (x - star x) * (x - star x) ∈ Set.center R := fun x ↦ by
      have hprod := Set.mul_mem_center (ha (x - star x)) (h5 x)
      rw [mul_sub] at hprod
      have hsum := Set.add_mem_center hprod (hsk x)
      have hid :
          (g₁ (x - star x) * g₁ (x - star x) - g₁ (x - star x) * g₂ (x - star x)) +
            (g₁ (x - star x) * g₂ (x - star x) - (x - star x) * (x - star x)) =
          g₁ (x - star x) * g₁ (x - star x) - (x - star x) * (x - star x) := by
        abel
      rw [hid] at hsum
      have hsq_cent := Set.mul_mem_center (ha (x - star x)) (ha (x - star x))
      have hneg := sub_mem_center hsq_cent hsum
      rwa [sub_sub_cancel] at hneg
    have h4sq : (4 : ℕ) • (s * s) ∈ Set.center R := by
      have hs2 : s - star s = (2 : ℕ) • s := by
        rw [skewAdjoint.mem_iff.mp hs, sub_neg_eq_add, two_nsmul]
      have hmul : (4 : ℕ) • (s * s) = (s - star s) * (s - star s) := by
        rw [hs2, two_nsmul, add_mul, mul_add]
        rw [show (4 : ℕ) = 2 + 2 from rfl, add_nsmul, two_nsmul]
      exact hmul ▸ hdiff_sq s
    have h2sq : (2 : ℕ) • (s * s) ∈ Set.center R := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, mul_nsmul] at h4sq
      exact h2.mem_center_of_two_nsmul_mem_center h4sq
    exact h2.mem_center_of_two_nsmul_mem_center h2sq
  · obtain ⟨k₀, hk₀_skew, hk₀_cent, hk₀_ne⟩ :=
      StarRing.IsSecondKind.exists_mem_skewAdjoint_center_ne_zero R
    have hg2k0 : g₂ k₀ = -g₁ k₀ := eq_neg_of_add_eq_zero_left (hb k₀ hk₀_skew hk₀_cent)
    by_cases hg1k0 : g₁ k₀ = 0
    · have hg2k0' : g₂ k₀ = 0 := by rw [hg2k0, hg1k0, neg_zero]
      refine mul_comm_of_forall_lie_star_zero_center fun x ↦ ?_
      have hx_sub : x - star x ∈ Set.center R := by
        have hxk := hlin (x * k₀)
        have hid :
            g₁ (x * k₀) + g₂ (star (x * k₀)) - (x * k₀ + star (x * k₀)) =
            -((x - star x) * k₀) := by
          rw [map_mul, hg1k0, mul_zero, map_star_mul_skewAdjoint_center g₂ hk₀_skew hk₀_cent,
            hg2k0', mul_zero, neg_zero, zero_add, zero_sub,
            star_mul_skewAdjoint_center hk₀_skew hk₀_cent, ← sub_eq_add_neg, sub_mul]
        rw [hid] at hxk
        have hneg : (x - star x) * k₀ ∈ Set.center R := by
          simpa only [neg_neg] using Set.neg_mem_center hxk
        exact (IsPrimeRing.mem_center_or_eq_zero_of_mul_mem_center hk₀_cent
          hneg).resolve_right hk₀_ne
      have hcomm : x * (x - star x) = (x - star x) * x := (mem_center_comm hx_sub x).symm
      rw [mul_sub, sub_mul, sub_right_inj] at hcomm
      exact sub_eq_zero.mpr hcomm
    · have hsum_sa : ∀ x : R, g₁ (x + star x) + g₂ (x + star x) ∈ Set.center R := fun x ↦ by
        have hxk := h5 (x * k₀)
        have hid :
            g₁ (x * k₀ - star (x * k₀)) - g₂ (x * k₀ - star (x * k₀)) =
            (g₁ (x + star x) + g₂ (x + star x)) * g₁ k₀ := by
          have harg : x * k₀ - star (x * k₀) = (x + star x) * k₀ := by
            rw [star_mul_skewAdjoint_center hk₀_skew hk₀_cent, sub_neg_eq_add, add_mul]
          rw [harg, map_mul, map_mul, hg2k0, mul_neg, sub_neg_eq_add, add_mul]
        rw [hid] at hxk
        exact (IsPrimeRing.mem_center_or_eq_zero_of_mul_mem_center (hg1_cent k₀ hk₀_cent)
          hxk).resolve_right hg1k0
      refine mul_comm_of_forall_lie_star_zero_center fun x ↦ ?_
      have hx_add : x + star x ∈ Set.center R := by
        have h4x := hlin (x + star x)
        rw [star_add_star, ← two_nsmul] at h4x
        have h2x := sub_mem_center (hsum_sa x) h4x
        rw [sub_sub_cancel] at h2x
        exact h2.mem_center_of_two_nsmul_mem_center h2x
      have hcomm : x * (x + star x) = (x + star x) * x := (mem_center_comm hx_add x).symm
      rw [mul_add, add_mul, add_right_inj] at hcomm
      exact sub_eq_zero.mpr hcomm
  · exact hcase_c hc

end Helpers

/-! ### 2. Lemma 1 and Theorem 3 -/

section MainResults

variable {R : Type*} [NonUnitalRing R] [IsPrimeRing R] [StarRing R] [StarRing.IsSecondKind R]

/-- **Commutativity under `(A₁)` when `g₁` fixes central self-adjoint elements**: if `R` is a
`2`-torsion-free prime `⋆`-ring of the second kind admitting endomorphisms `g₁ g₂ : R →ₙ+* R`
satisfying `(A₁)`, at least one of `g₁, g₂` is non-identity, and `g₁ h = h` for all
`h ∈ selfAdjoint R ∩ Set.center R`, then `R` is commutative. -/
theorem lem1_condA1 (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R}
    (hg : g₁ ≠ NonUnitalRingHom.id R ∨ g₂ ≠ NonUnitalRingHom.id R)
    (hA : CondA1 g₁ g₂) (hg₁h : ∀ h ∈ selfAdjoint R, h ∈ Set.center R → g₁ h = h) :
    ∀ x y : R, x * y = y * x := by
  rcases lemma0_condA1_structural h2 hA with hcomm | ⟨heq, _, hg1_cent, hg2_cent⟩
  · exact hcomm
  · have hg₂h : ∀ h ∈ selfAdjoint R, h ∈ Set.center R → g₂ h = h := fun h hh hz ↦
      map_selfAdjoint_center_right_eq heq hg₁h hh hz
    obtain ⟨k₀, hk₀_skew, hk₀_cent, hk₀_ne⟩ :=
      StarRing.IsSecondKind.exists_mem_skewAdjoint_center_ne_zero R
    have hpol : ∀ x y : R,
        g₁ x * g₂ (star y) + g₁ y * g₂ (star x) - x * star y - y * star x ∈ Set.center R :=
      hA.polarize
    have hpol_k : ∀ x y : R,
        (g₁ x * g₂ (star y) + g₁ y * g₂ (star x) - x * star y - y * star x) * k₀ ∈
          Set.center R := fun x y ↦
      Set.mul_mem_center (hpol x y) hk₀_cent
    have hpol_shift : ∀ x y : R,
        -(g₁ x * g₂ (star y)) * g₂ k₀ + (g₁ y * g₂ (star x)) * g₁ k₀ +
          (x * star y) * k₀ - (y * star x) * k₀ ∈ Set.center R := fun x y ↦ by
      have hp := hpol x (y * k₀)
      have hc1 : g₁ k₀ * g₂ (star x) = g₂ (star x) * g₁ k₀ :=
        mem_center_comm (hg1_cent k₀ hk₀_cent) (g₂ (star x))
      have hc2 : k₀ * star x = star x * k₀ := mem_center_comm hk₀_cent (star x)
      have hid :
          g₁ x * g₂ (star (y * k₀)) + g₁ (y * k₀) * g₂ (star x) -
            x * star (y * k₀) - (y * k₀) * star x =
          -(g₁ x * g₂ (star y)) * g₂ k₀ + (g₁ y * g₂ (star x)) * g₁ k₀ +
            (x * star y) * k₀ - (y * star x) * k₀ := by
        rw [map_mul, map_star_mul_skewAdjoint_center g₂ hk₀_skew hk₀_cent,
          star_mul_skewAdjoint_center hk₀_skew hk₀_cent, mul_neg, mul_neg, sub_neg_eq_add,
          ← mul_assoc (g₁ x), ← neg_mul, mul_assoc (g₁ y), hc1, ← mul_assoc (g₁ y),
          ← mul_assoc x (star y) k₀, mul_assoc y k₀ (star x), hc2, ← mul_assoc y (star x) k₀]
      rwa [hid] at hp
    rcases map_skewAdjoint_center_sq_dichotomy hg1_cent hg₁h hk₀_skew hk₀_cent with hk1 | hk1 <;>
      rcases map_skewAdjoint_center_sq_dichotomy hg2_cent hg₂h hk₀_skew hk₀_cent with hk2 | hk2
    · have hcent : ∀ x y : R, g₁ y * g₂ x - y * x ∈ Set.center R := fun x y ↦ by
        have hsum := Set.add_mem_center (hpol_shift (star x) y) (hpol_k (star x) y)
        rw [hk1, hk2, star_star] at hsum
        have hid :
            (-(g₁ (star x) * g₂ (star y)) * k₀ + (g₁ y * g₂ x) * k₀ +
                (star x * star y) * k₀ - (y * x) * k₀) +
              (g₁ (star x) * g₂ (star y) + g₁ y * g₂ x - star x * star y - y * x) * k₀ =
            ((2 : ℕ) • (g₁ y * g₂ x - y * x)) * k₀ := by
          simp only [neg_mul, add_mul, sub_mul, two_nsmul]
          abel
        exact cancel_two_center_right h2 hk₀_cent hk₀_ne (hid ▸ hsum)
      obtain ⟨h₀, hh₀, hz₀, h₀_ne⟩ :=
        StarRing.IsSecondKind.exists_mem_selfAdjoint_center_ne_zero R
      rcases hg with hg1 | hg2
      · refine IsPrimeRing.mul_comm_of_forall_map_sub_mem_center g₁ hg1 fun y ↦ ?_
        have hch := hcent h₀ y
        rw [hg₂h h₀ hh₀ hz₀, ← sub_mul] at hch
        exact (IsPrimeRing.mem_center_or_eq_zero_of_mul_mem_center hz₀ hch).resolve_right h₀_ne
      · refine IsPrimeRing.mul_comm_of_forall_map_sub_mem_center g₂ hg2 fun x ↦ ?_
        have hch := hcent x h₀
        rw [hg₁h h₀ hh₀ hz₀, ← mul_sub] at hch
        exact (IsPrimeRing.mem_center_or_eq_zero_of_mem_center_mul hz₀ hch).resolve_right h₀_ne
    · refine IsPrimeRing.mul_comm_of_forall_mul_mem_center fun x y ↦ ?_
      have hdiff := sub_mem_center (hpol_shift x (star y)) (hpol_k x (star y))
      rw [hk1, hk2, star_star] at hdiff
      have hid :
          (-(g₁ x * g₂ y) * (-k₀) + (g₁ (star y) * g₂ (star x)) * k₀ +
              (x * y) * k₀ - (star y * star x) * k₀) -
            (g₁ x * g₂ y + g₁ (star y) * g₂ (star x) - x * y - star y * star x) * k₀ =
          ((2 : ℕ) • (x * y)) * k₀ := by
        simp only [mul_neg, neg_mul, neg_neg, add_mul, sub_mul, two_nsmul]
        abel
      exact cancel_two_center_right h2 hk₀_cent hk₀_ne (hid ▸ hdiff)
    · refine IsPrimeRing.mul_comm_of_forall_mul_mem_center fun y x ↦ ?_
      have hsum := Set.add_mem_center (hpol_shift (star x) y) (hpol_k (star x) y)
      rw [hk1, hk2, star_star] at hsum
      have hid :
          (-(g₁ (star x) * g₂ (star y)) * k₀ + (g₁ y * g₂ x) * (-k₀) +
              (star x * star y) * k₀ - (y * x) * k₀) +
            (g₁ (star x) * g₂ (star y) + g₁ y * g₂ x - star x * star y - y * x) * k₀ =
          ((2 : ℕ) • (-(y * x))) * k₀ := by
        simp only [mul_neg, neg_mul, add_mul, sub_mul, two_nsmul]
        abel
      have hneg := cancel_two_center_right h2 hk₀_cent hk₀_ne (hid ▸ hsum)
      simpa only [neg_neg] using Set.neg_mem_center hneg
    · have hcent : ∀ x y : R, g₁ x * g₂ (star y) - y * star x ∈ Set.center R := fun x y ↦ by
        have hsum := Set.add_mem_center (hpol_shift x y) (hpol_k x y)
        rw [hk1, hk2] at hsum
        have hid :
            (-(g₁ x * g₂ (star y)) * (-k₀) + (g₁ y * g₂ (star x)) * (-k₀) +
                (x * star y) * k₀ - (y * star x) * k₀) +
              (g₁ x * g₂ (star y) + g₁ y * g₂ (star x) - x * star y - y * star x) * k₀ =
            ((2 : ℕ) • (g₁ x * g₂ (star y) - y * star x)) * k₀ := by
          simp only [mul_neg, neg_mul, neg_neg, add_mul, sub_mul, two_nsmul]
          abel
        exact cancel_two_center_right h2 hk₀_cent hk₀_ne (hid ▸ hsum)
      obtain ⟨h₀, hh₀, hz₀, h₀_ne⟩ :=
        StarRing.IsSecondKind.exists_mem_selfAdjoint_center_ne_zero R
      refine IsPrimeRing.mul_comm_of_forall_map_sub_star_mem_center g₂ h2 fun y ↦ ?_
      have hch := hcent h₀ (star y)
      rw [star_star, hg₁h h₀ hh₀ hz₀, selfAdjoint.mem_iff.mp hh₀, ← mem_center_comm hz₀ (star y),
        ← mul_sub] at hch
      exact (IsPrimeRing.mem_center_or_eq_zero_of_mem_center_mul hz₀ hch).resolve_right h₀_ne

/-- **Commutativity under `(A₃)` when `g₁` fixes central self-adjoint elements**: if `R` is a
`2`-torsion-free prime `⋆`-ring of the second kind admitting endomorphisms `g₁ g₂ : R →ₙ+* R`
satisfying `(A₃)` and `g₁ h = h` for all `h ∈ selfAdjoint R ∩ Set.center R`, then `R` is
commutative (without requiring `g₁ ≠ id` or `g₂ ≠ id`). -/
theorem lem1_condA3 (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R}
    (hA : CondA3 g₁ g₂) (hg₁h : ∀ h ∈ selfAdjoint R, h ∈ Set.center R → g₁ h = h) :
    ∀ x y : R, x * y = y * x := by
  rcases lemma0_condA3_structural h2 hA with hcomm | ⟨heq, _, hg1_cent, hg2_cent⟩
  · exact hcomm
  · have hg₂h : ∀ h ∈ selfAdjoint R, h ∈ Set.center R → g₂ h = h := fun h hh hz ↦
      map_selfAdjoint_center_right_eq heq hg₁h hh hz
    obtain ⟨k₀, hk₀_skew, hk₀_cent, hk₀_ne⟩ :=
      StarRing.IsSecondKind.exists_mem_skewAdjoint_center_ne_zero R
    have hpol : ∀ x y : R,
        g₁ x * g₂ (star y) + g₁ y * g₂ (star x) - star x * y - star y * x ∈ Set.center R :=
      hA.polarize
    have hpol_k : ∀ x y : R,
        (g₁ x * g₂ (star y) + g₁ y * g₂ (star x) - star x * y - star y * x) * k₀ ∈
          Set.center R := fun x y ↦
      Set.mul_mem_center (hpol x y) hk₀_cent
    have hpol_shift : ∀ x y : R,
        -(g₁ x * g₂ (star y)) * g₂ k₀ + (g₁ y * g₂ (star x)) * g₁ k₀ -
          (star x * y) * k₀ + (star y * x) * k₀ ∈ Set.center R := fun x y ↦ by
      have hp := hpol x (y * k₀)
      have hc1 : g₁ k₀ * g₂ (star x) = g₂ (star x) * g₁ k₀ :=
        mem_center_comm (hg1_cent k₀ hk₀_cent) (g₂ (star x))
      have hc2 : k₀ * x = x * k₀ := mem_center_comm hk₀_cent x
      have hid :
          g₁ x * g₂ (star (y * k₀)) + g₁ (y * k₀) * g₂ (star x) -
            star x * (y * k₀) - star (y * k₀) * x =
          -(g₁ x * g₂ (star y)) * g₂ k₀ + (g₁ y * g₂ (star x)) * g₁ k₀ -
            (star x * y) * k₀ + (star y * x) * k₀ := by
        rw [map_mul, map_star_mul_skewAdjoint_center g₂ hk₀_skew hk₀_cent,
          star_mul_skewAdjoint_center hk₀_skew hk₀_cent, mul_neg, neg_mul, sub_neg_eq_add,
          ← mul_assoc (g₁ x), ← neg_mul, mul_assoc (g₁ y), hc1, ← mul_assoc (g₁ y),
          ← mul_assoc (star x) y k₀, mul_assoc (star y) k₀ x, hc2, ← mul_assoc (star y) x k₀]
      rwa [hid] at hp
    rcases map_skewAdjoint_center_sq_dichotomy hg1_cent hg₁h hk₀_skew hk₀_cent with hk1 | hk1 <;>
      rcases map_skewAdjoint_center_sq_dichotomy hg2_cent hg₂h hk₀_skew hk₀_cent with hk2 | hk2
    · have hcent : ∀ x y : R, g₁ y * g₂ x - x * y ∈ Set.center R := fun x y ↦ by
        have hsum := Set.add_mem_center (hpol_shift (star x) y) (hpol_k (star x) y)
        rw [hk1, hk2, star_star] at hsum
        have hid :
            (-(g₁ (star x) * g₂ (star y)) * k₀ + (g₁ y * g₂ x) * k₀ -
                (x * y) * k₀ + (star y * star x) * k₀) +
              (g₁ (star x) * g₂ (star y) + g₁ y * g₂ x - x * y - star y * star x) * k₀ =
            ((2 : ℕ) • (g₁ y * g₂ x - x * y)) * k₀ := by
          simp only [neg_mul, add_mul, sub_mul, two_nsmul]
          abel
        exact cancel_two_center_right h2 hk₀_cent hk₀_ne (hid ▸ hsum)
      by_cases hg1 : g₁ = NonUnitalRingHom.id R
      · by_cases hg2 : g₂ = NonUnitalRingHom.id R
        · refine IsPrimeRing.mul_comm_of_forall_lie_mem_center fun y x ↦ ?_
          have hxy := hcent x y
          rwa [hg1, hg2, NonUnitalRingHom.id_apply, NonUnitalRingHom.id_apply, ← Ring.lie_def]
            at hxy
        · obtain ⟨h₀, hh₀, hz₀, h₀_ne⟩ :=
            StarRing.IsSecondKind.exists_mem_selfAdjoint_center_ne_zero R
          refine IsPrimeRing.mul_comm_of_forall_map_sub_mem_center g₂ hg2 fun x ↦ ?_
          have hch := hcent x h₀
          rw [hg₁h h₀ hh₀ hz₀, ← mem_center_comm hz₀ x, ← mul_sub] at hch
          exact (IsPrimeRing.mem_center_or_eq_zero_of_mem_center_mul hz₀ hch).resolve_right h₀_ne
      · obtain ⟨h₀, hh₀, hz₀, h₀_ne⟩ :=
          StarRing.IsSecondKind.exists_mem_selfAdjoint_center_ne_zero R
        refine IsPrimeRing.mul_comm_of_forall_map_sub_mem_center g₁ hg1 fun y ↦ ?_
        have hch := hcent h₀ y
        rw [hg₂h h₀ hh₀ hz₀, mem_center_comm hz₀ y, ← sub_mul] at hch
        exact (IsPrimeRing.mem_center_or_eq_zero_of_mul_mem_center hz₀ hch).resolve_right h₀_ne
    · refine IsPrimeRing.mul_comm_of_forall_mul_mem_center fun y x ↦ ?_
      have hdiff := sub_mem_center (hpol_shift x (star y)) (hpol_k x (star y))
      rw [hk1, hk2, star_star] at hdiff
      have hid :
          (-(g₁ x * g₂ y) * (-k₀) + (g₁ (star y) * g₂ (star x)) * k₀ -
              (star x * star y) * k₀ + (y * x) * k₀) -
            (g₁ x * g₂ y + g₁ (star y) * g₂ (star x) - star x * star y - y * x) * k₀ =
          ((2 : ℕ) • (y * x)) * k₀ := by
        simp only [mul_neg, neg_mul, neg_neg, add_mul, sub_mul, two_nsmul]
        abel
      exact cancel_two_center_right h2 hk₀_cent hk₀_ne (hid ▸ hdiff)
    · refine IsPrimeRing.mul_comm_of_forall_mul_mem_center fun x y ↦ ?_
      have hsum := Set.add_mem_center (hpol_shift (star x) y) (hpol_k (star x) y)
      rw [hk1, hk2, star_star] at hsum
      have hid :
          (-(g₁ (star x) * g₂ (star y)) * k₀ + (g₁ y * g₂ x) * (-k₀) -
              (x * y) * k₀ + (star y * star x) * k₀) +
            (g₁ (star x) * g₂ (star y) + g₁ y * g₂ x - x * y - star y * star x) * k₀ =
          ((2 : ℕ) • (-(x * y))) * k₀ := by
        simp only [mul_neg, neg_mul, add_mul, sub_mul, two_nsmul]
        abel
      have hneg := cancel_two_center_right h2 hk₀_cent hk₀_ne (hid ▸ hsum)
      simpa only [neg_neg] using Set.neg_mem_center hneg
    · have hcent : ∀ x y : R, g₁ x * g₂ (star y) - star x * y ∈ Set.center R := fun x y ↦ by
        have hsum := Set.add_mem_center (hpol_shift x y) (hpol_k x y)
        rw [hk1, hk2] at hsum
        have hid :
            (-(g₁ x * g₂ (star y)) * (-k₀) + (g₁ y * g₂ (star x)) * (-k₀) -
                (star x * y) * k₀ + (star y * x) * k₀) +
              (g₁ x * g₂ (star y) + g₁ y * g₂ (star x) - star x * y - star y * x) * k₀ =
            ((2 : ℕ) • (g₁ x * g₂ (star y) - star x * y)) * k₀ := by
          simp only [mul_neg, neg_mul, neg_neg, add_mul, sub_mul, two_nsmul]
          abel
        exact cancel_two_center_right h2 hk₀_cent hk₀_ne (hid ▸ hsum)
      obtain ⟨h₀, hh₀, hz₀, h₀_ne⟩ :=
        StarRing.IsSecondKind.exists_mem_selfAdjoint_center_ne_zero R
      refine IsPrimeRing.mul_comm_of_forall_map_sub_star_mem_center g₁ h2 fun x ↦ ?_
      have hch := hcent x h₀
      rw [selfAdjoint.mem_iff.mp hh₀, hg₂h h₀ hh₀ hz₀, ← sub_mul] at hch
      exact (IsPrimeRing.mem_center_or_eq_zero_of_mul_mem_center hz₀ hch).resolve_right h₀_ne

/-- **Unified intermediate commutativity lemma**: in a `2`-torsion-free prime `⋆`-ring `R` of the
second kind, if endomorphisms `g₁ g₂ : R →ₙ+* R` (not both the identity) satisfy `(A₁)` or `(A₃)`
and `g₁ h = h` for all `h ∈ selfAdjoint R ∩ Set.center R`, then `R` is commutative. -/
theorem lem1 (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R}
    (hg : g₁ ≠ NonUnitalRingHom.id R ∨ g₂ ≠ NonUnitalRingHom.id R)
    (hA : CondA1 g₁ g₂ ∨ CondA3 g₁ g₂)
    (hg₁h : ∀ h ∈ selfAdjoint R, h ∈ Set.center R → g₁ h = h) :
    ∀ x y : R, x * y = y * x := by
  rcases hA with hA1 | hA3
  · exact lem1_condA1 h2 hg hA1 hg₁h
  · exact lem1_condA3 h2 hA3 hg₁h

/-- **Commutativity criterion for `(A₁)`**: in a `2`-torsion-free associative (possibly
non-unital) prime `⋆`-ring `R` with an involution of the second kind, if endomorphisms
`g₁ g₂ : R →ₙ+* R` (at least one distinct from `NonUnitalRingHom.id R`) satisfy `(A₁)`, then `R`
is commutative. -/
theorem thm3_condA1 (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R}
    (hg : g₁ ≠ NonUnitalRingHom.id R ∨ g₂ ≠ NonUnitalRingHom.id R)
    (hA : CondA1 g₁ g₂) : ∀ x y : R, x * y = y * x := by
  rcases lemma0_condA1_structural h2 hA with hcomm | ⟨_, hlin, hg1_cent, hg2_cent⟩
  · exact hcomm
  · refine thm3_core h2 hlin hg1_cent hg2_cent (fun x ↦ ?_) (fun hc ↦ lem1_condA1 h2 hg hA hc)
    have hneg := Set.neg_mem_center (hA.apply (x - star x))
    have hid :
        -(g₁ (x - star x) * g₂ (star (x - star x)) - (x - star x) * star (x - star x)) =
          g₁ (x - star x) * g₂ (x - star x) - (x - star x) * (x - star x) := by
      rw [star_sub_star, map_neg, mul_neg, mul_neg]
      abel
    rwa [hid] at hneg

/-- **Commutativity criterion for `(A₃)`**: in a `2`-torsion-free associative (possibly
non-unital) prime `⋆`-ring `R` with an involution of the second kind, if endomorphisms
`g₁ g₂ : R →ₙ+* R` satisfy `(A₃)`, then `R` is commutative (without requiring `g₁ ≠ id` or
`g₂ ≠ id`). -/
theorem thm3_condA3 (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R}
    (hA : CondA3 g₁ g₂) : ∀ x y : R, x * y = y * x := by
  rcases lemma0_condA3_structural h2 hA with hcomm | ⟨_, hlin, hg1_cent, hg2_cent⟩
  · exact hcomm
  · refine thm3_core h2 hlin hg1_cent hg2_cent (fun x ↦ ?_) (fun hc ↦ lem1_condA3 h2 hA hc)
    have hneg := Set.neg_mem_center (hA.apply (x - star x))
    have hid :
        -(g₁ (x - star x) * g₂ (star (x - star x)) - star (x - star x) * (x - star x)) =
          g₁ (x - star x) * g₂ (x - star x) - (x - star x) * (x - star x) := by
      rw [star_sub_star, map_neg, mul_neg, neg_mul]
      abel
    rwa [hid] at hneg

/-- **Main commutativity theorem for `(A₁)` and `(A₃)`**: in a `2`-torsion-free associative
(possibly non-unital) prime `⋆`-ring `R` with an involution of the second kind, if endomorphisms
`g₁ g₂ : R →ₙ+* R` (at least one distinct from `NonUnitalRingHom.id R`) satisfy `(A₁)` or `(A₃)`,
then `R` is commutative. -/
theorem thm3 (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R}
    (hg : g₁ ≠ NonUnitalRingHom.id R ∨ g₂ ≠ NonUnitalRingHom.id R)
    (hA : CondA1 g₁ g₂ ∨ CondA3 g₁ g₂) : ∀ x y : R, x * y = y * x := by
  rcases hA with hA1 | hA3
  · exact thm3_condA1 h2 hg hA1
  · exact thm3_condA3 h2 hA3

end MainResults

end Papers.arxiv_2601_06576
