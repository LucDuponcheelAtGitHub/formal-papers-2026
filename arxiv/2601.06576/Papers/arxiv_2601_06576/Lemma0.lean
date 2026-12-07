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

import PaperLib.RingTheory.Noncommutative.PrimeInvolution.Anticommutator
import PaperLib.RingTheory.Noncommutative.PrimeInvolution.StarCentrality
import Mathlib.Tactic.Abel

/-!
# Center Preservation and Structural Dichotomies for `(A₁)`–`(A₄)`

Formalizes the structural dichotomy and center-preservation step for pairs
of non-unital ring endomorphisms `g₁ g₂ : R →ₙ+* R` on a `2`-torsion-free associative (possibly
non-unital) prime `⋆`-ring `R` equipped with an involution of the second kind satisfying any of
the four central `⋆`-identities `(A₁)`–`(A₄)`. All results hold under standard Lean axioms.

## Generalizations and sign structure

* **Omission of unused nontriviality hypotheses**: the paper statement `\label{LEM-0}` assumes
  `g₁ ≠ id` and `g₂ ≠ id`, which are not used in the proof. All theorems below omit those unused
  hypotheses.
* **Signs in `(A₂)` and `(A₄)`**: because `(x * h) * star (x * h) = (x * star x) * (h * h)` and
  `star (x * h) * (x * h) = (star x * x) * (h * h)` carry the same `+` sign as
  `g₁ (x * h) * g₂ (star (x * h))` for central self-adjoint `h`, both `(A₂)` and `(A₄)` yield
  `g₁ h * g₂ h = +h * h` (rather than `-h * h`) on `selfAdjoint R ∩ Set.center R`, together with
  the additive central identity `g₁ x + g₂ (star x) + (x + star x) ∈ Set.center R`.

## Main declarations

* `Papers.arxiv_2601_06576.lemma0_condA1_structural`
* `Papers.arxiv_2601_06576.lemma0_condA2_structural`
* `Papers.arxiv_2601_06576.lemma0_condA3_structural`
* `Papers.arxiv_2601_06576.lemma0_condA4_structural`
* `Papers.arxiv_2601_06576.lemma0`

## Source correspondence

* `arXiv:2601.06576v2` (`Sandhu,_Gudwani_and_Hamdoui.tex`):
  `\label{LEM-0}` and equations `\label{A-1}`–`\label{A-10}` (including `\label{A-4}`).

## Formalization Notes

None (the statement `\label{LEM-0}` holds as stated, even without nontriviality assumptions on
`g₁` and `g₂`; note that in the source proof's intermediate display `\label{A-5}`, substituting
`x - star x` into `\label{A-4}` produces `g₁ (x - star x) - g₂ (x - star x) ∈ Z(R)` rather
than `+ g₂ (x - star x)`, which leaves the subsequent commutator step `\label{A-8}` unaffected).
-/

public section

namespace Papers.arxiv_2601_06576

open PaperLib

/-! ### 1. Private commutator and central self-adjoint scaling helpers -/

section Helpers

private theorem lie_add_left {R : Type*} [NonUnitalNonAssocRing R] (x y z : R) :
    ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add]
  abel

private theorem lie_sub_left {R : Type*} [NonUnitalNonAssocRing R] (x y z : R) :
    ⁅x - y, z⁆ = ⁅x, z⁆ - ⁅y, z⁆ := by
  simp only [Ring.lie_def, sub_mul, mul_sub]
  abel

private theorem lie_nsmul_left {R : Type*} [NonUnitalNonAssocRing R] (n : ℕ) (x y : R) :
    ⁅n • x, y⁆ = n • ⁅x, y⁆ := by
  rw [Ring.lie_def, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← Ring.lie_def]

private theorem map_lie_eq_zero_of_mem_center {R : Type*} [NonUnitalRing R] (g : R →ₙ+* R)
    {c : R} (hc : c ∈ Set.center R) (x : R) : ⁅g x, g c⁆ = 0 := by
  rw [Ring.lie_def, ← map_mul, ← map_mul, mem_center_comm hc x, sub_self]

private theorem map_mul_map_star_mul_selfAdjoint_center {R : Type*} [NonUnitalRing R]
    [StarRing R] (g₁ g₂ : R →ₙ+* R) (x : R) {h : R} (hh : h ∈ selfAdjoint R)
    (hgh : g₁ h * g₂ h ∈ Set.center R) :
    g₁ (x * h) * g₂ (star (x * h)) = (g₁ x * g₂ (star x)) * (g₁ h * g₂ h) := by
  have hcomm : (g₁ h * g₂ h) * g₂ (star x) = g₂ (star x) * (g₁ h * g₂ h) :=
    mem_center_comm hgh (g₂ (star x))
  rw [map_mul, map_star_mul_selfAdjoint g₂ hh, mul_assoc (g₁ x) (g₁ h) (g₂ h * g₂ (star x)),
    ← mul_assoc (g₁ h) (g₂ h) (g₂ (star x)), hcomm, ← mul_assoc (g₁ x) (g₂ (star x))]

private theorem map_mul_add_map_star_mul_selfAdjoint_center {R : Type*} [NonUnitalRing R]
    [StarRing R] (g₁ g₂ : R →ₙ+* R) (x : R) {h : R} (hh : h ∈ selfAdjoint R)
    (hz : h ∈ Set.center R) (heq : g₁ h * g₂ h = h * h) :
    g₁ (x * h) * g₂ (star h) + g₁ h * g₂ (star (x * h)) =
      (g₁ x + g₂ (star x)) * (h * h) := by
  have h1 : g₁ (x * h) * g₂ (star h) = g₁ x * (h * h) := by
    rw [selfAdjoint.mem_iff.mp hh, map_mul, mul_assoc, heq]
  have h2 : g₁ h * g₂ (star (x * h)) = g₂ (star x) * (h * h) := by
    rw [map_star_mul_selfAdjoint g₂ hh, ← mul_assoc, heq,
      mem_center_comm (Set.mul_mem_center hz hz) (g₂ (star x))]
  rw [h1, h2, add_mul]

private theorem mul_star_add_selfAdjoint_center {R : Type*} [NonUnitalRing R] [StarRing R]
    (x : R) {h : R} (hh : h ∈ selfAdjoint R) (hz : h ∈ Set.center R) :
    (x * h) * star h + h * star (x * h) = (x + star x) * (h * h) := by
  rw [selfAdjoint.mem_iff.mp hh, star_mul_selfAdjoint_center hh hz, mul_assoc x h h,
    mem_center_comm hz (star x * h), mul_assoc (star x) h h, add_mul]

private theorem star_mul_add_selfAdjoint_center {R : Type*} [NonUnitalRing R] [StarRing R]
    (x : R) {h : R} (hh : h ∈ selfAdjoint R) (hz : h ∈ Set.center R) :
    star (x * h) * h + star h * (x * h) = (x + star x) * (h * h) := by
  rw [selfAdjoint.mem_iff.mp hh, star_mul_selfAdjoint_center hh hz, mul_assoc (star x) h h,
    mem_center_comm hz (x * h), mul_assoc x h h, add_comm (star x * (h * h)), add_mul]

private theorem mem_center_of_mul_center_sq {R : Type*} [NonUnitalRing R] [IsPrimeRing R]
    {h₀ u : R} (hz₀ : h₀ ∈ Set.center R) (h0 : h₀ ≠ 0)
    (hu : u * (h₀ * h₀) ∈ Set.center R) : u ∈ Set.center R :=
  (IsPrimeRing.mem_center_or_eq_zero_of_mul_mem_center (Set.mul_mem_center hz₀ hz₀)
    hu).resolve_right (IsPrimeRing.mul_self_ne_zero_of_mem_center_ne_zero hz₀ h0)

private theorem dichotomy_of_sub_mem_center {R : Type*} [NonUnitalRing R] [IsPrimeRing R]
    [StarRing R] {g₁ g₂ : R →ₙ+* R} {f : R → R}
    (hA : ∀ x : R, g₁ x * g₂ (star x) - f x ∈ Set.center R)
    (hcent_prod :
      ∀ {h : R}, h ∈ selfAdjoint R → h ∈ Set.center R → g₁ h * g₂ h ∈ Set.center R)
    (hf_scale :
      ∀ (x : R) {h : R}, h ∈ selfAdjoint R → h ∈ Set.center R → f (x * h) = f x * (h * h))
    (hcomm_of_cent :
      (∀ x : R, g₁ x * g₂ (star x) ∈ Set.center R) → ∀ x y : R, x * y = y * x) :
    (∀ x y : R, x * y = y * x) ∨
      (∀ h ∈ selfAdjoint R, h ∈ Set.center R → g₁ h * g₂ h = h * h) := by
  by_cases heq : ∀ h ∈ selfAdjoint R, h ∈ Set.center R → g₁ h * g₂ h = h * h
  · exact Or.inr heq
  · push Not at heq
    obtain ⟨h₀, hh₀, hz₀, hne⟩ := heq
    have hdiff_cent : g₁ h₀ * g₂ h₀ - h₀ * h₀ ∈ Set.center R :=
      sub_mem_center (hcent_prod hh₀ hz₀) (Set.mul_mem_center hz₀ hz₀)
    have hdiff_ne : g₁ h₀ * g₂ h₀ - h₀ * h₀ ≠ 0 := sub_ne_zero.mpr hne
    refine Or.inl (hcomm_of_cent fun x ↦ ?_)
    have hsub := sub_mem_center (hA (x * h₀)) (Set.mul_mem_center (hA x)
      (Set.mul_mem_center hz₀ hz₀))
    have hid :
        (g₁ (x * h₀) * g₂ (star (x * h₀)) - f (x * h₀)) -
          (g₁ x * g₂ (star x) - f x) * (h₀ * h₀) =
          (g₁ x * g₂ (star x)) * (g₁ h₀ * g₂ h₀ - h₀ * h₀) := by
      rw [map_mul_map_star_mul_selfAdjoint_center g₁ g₂ x hh₀ (hcent_prod hh₀ hz₀),
        hf_scale x hh₀ hz₀, sub_mul, mul_sub]
      abel
    rw [hid] at hsub
    exact (IsPrimeRing.mem_center_or_eq_zero_of_mul_mem_center hdiff_cent hsub).resolve_right
      hdiff_ne

private theorem anticommutator_star_sub_sq_identity {R : Type*} [NonUnitalRing R] [StarRing R]
    (x : R) :
    (x + star x) * (x + star x) - (x - star x) * (x - star x) =
      (2 : ℕ) • Ring.anticommutator x (star x) := by
  rw [Ring.anticommutator_def, two_nsmul]
  simp only [add_mul, mul_add, sub_mul, mul_sub]
  abel

private theorem center_right_preserve_of_sq_skew_lie {R : Type*} [NonUnitalRing R]
    [IsPrimeRing R] [StarRing R] [StarRing.IsSecondKind R] (h2 : Ring.IsNTorsionFree 2 R)
    {g₂ : R →ₙ+* R} {c : R}
    (hsq : ∀ x : R, ⁅(x - star x) * (x - star x), g₂ c⁆ = 0) : g₂ c ∈ Set.center R := by
  obtain ⟨k, hk_skew, hk_cent, hk0⟩ :=
    StarRing.IsSecondKind.exists_mem_skewAdjoint_center_ne_zero R
  have hkk_cent : k * k ∈ Set.center R := Set.mul_mem_center hk_cent hk_cent
  have hkk_ne : k * k ≠ 0 := IsPrimeRing.mul_self_ne_zero_of_mem_center_ne_zero hk_cent hk0
  have hplus : ∀ x : R, ⁅(x + star x) * (x + star x), g₂ c⁆ = 0 := fun x ↦ by
    have hxk :
        (x * k - star (x * k)) * (x * k - star (x * k)) =
          (k * k) * ((x + star x) * (x + star x)) := by
      rw [star_mul_skewAdjoint_center hk_skew hk_cent, sub_neg_eq_add, ← add_mul,
        mul_center_mul_self hk_cent, mem_center_comm hkk_cent]
    have hmul : (k * k) * ⁅(x + star x) * (x + star x), g₂ c⁆ = 0 := by
      rw [← NonUnitalRing.lie_central_left hkk_cent, ← hxk]
      exact hsq (x * k)
    exact (IsPrimeRing.eq_zero_or_eq_zero_of_mem_center_mul_eq_zero hkk_cent hmul).resolve_left
      hkk_ne
  refine StarRing.IsSecondKind.mem_center_of_forall_lie_anticommutator_star_mem_center h2
    fun x ↦ ?_
  have h2lie : (2 : ℕ) • ⁅Ring.anticommutator x (star x), g₂ c⁆ = 0 := by
    rw [← lie_nsmul_left, ← anticommutator_star_sub_sq_identity, lie_sub_left, hplus x, hsq x,
      sub_self]
  rw [h2.eq_zero_of_nsmul_eq_zero h2lie]
  exact zero_mem_center

private theorem center_preserve_of_linear_and_sq_skew {R : Type*} [NonUnitalRing R]
    [IsPrimeRing R] [StarRing R] [StarRing.IsSecondKind R] (h2 : Ring.IsNTorsionFree 2 R)
    {g₁ g₂ : R →ₙ+* R}
    (hlin : (∀ x : R, g₁ x + g₂ (star x) - (x + star x) ∈ Set.center R) ∨
      (∀ x : R, g₁ x + g₂ (star x) + (x + star x) ∈ Set.center R))
    (hsk : (∀ x : R,
        g₁ (x - star x) * g₂ (x - star x) - (x - star x) * (x - star x) ∈ Set.center R) ∨
      (∀ x : R,
        g₁ (x - star x) * g₂ (x - star x) + (x - star x) * (x - star x) ∈ Set.center R)) :
    (∀ c ∈ Set.center R, g₁ c ∈ Set.center R) ∧
      (∀ c ∈ Set.center R, g₂ c ∈ Set.center R) := by
  have hskew_diff : ∀ x : R, g₁ (x - star x) - g₂ (x - star x) ∈ Set.center R := fun x ↦ by
    rcases hlin with hsub | hadd
    · have h := hsub (x - star x)
      rw [star_sub_star, map_neg, add_neg_cancel, sub_zero, ← sub_eq_add_neg] at h
      exact h
    · have h := hadd (x - star x)
      rw [star_sub_star, map_neg, add_neg_cancel, add_zero, ← sub_eq_add_neg] at h
      exact h
  have hg2 : ∀ c ∈ Set.center R, g₂ c ∈ Set.center R := fun c hc ↦ by
    refine center_right_preserve_of_sq_skew_lie h2 fun x ↦ ?_
    have hl2 : ⁅g₂ (x - star x), g₂ c⁆ = 0 := map_lie_eq_zero_of_mem_center g₂ hc (x - star x)
    have hld : ⁅g₁ (x - star x), g₂ c⁆ - ⁅g₂ (x - star x), g₂ c⁆ = 0 := by
      rw [← lie_sub_left]
      exact NonUnitalRing.lie_eq_zero_of_mem_center_left (hskew_diff x) (g₂ c)
    have hl1 : ⁅g₁ (x - star x), g₂ c⁆ = 0 := by
      rw [hl2, sub_zero] at hld
      exact hld
    have hlprod : ⁅g₁ (x - star x) * g₂ (x - star x), g₂ c⁆ = 0 := by
      rw [NonUnitalRing.lie_mul_left, hl2, hl1, mul_zero, zero_mul, add_zero]
    rcases hsk with hsk_sub | hsk_add
    · have hcz := NonUnitalRing.lie_eq_zero_of_mem_center_left (hsk_sub x) (g₂ c)
      rw [lie_sub_left, hlprod, zero_sub, neg_eq_zero] at hcz
      exact hcz
    · have hcz := NonUnitalRing.lie_eq_zero_of_mem_center_left (hsk_add x) (g₂ c)
      rw [lie_add_left, hlprod, zero_add] at hcz
      exact hcz
  refine ⟨fun c hc ↦ ?_, hg2⟩
  have hg2s : g₂ (star c) ∈ Set.center R := hg2 (star c) (Set.star_mem_center_iff.mpr hc)
  have hcs : c + star c ∈ Set.center R :=
    Set.add_mem_center hc (Set.star_mem_center_iff.mpr hc)
  rcases hlin with hsub | hadd
  · exact (add_mem_center_right_iff hg2s).mp ((sub_mem_center_right_iff hcs).mp (hsub c))
  · exact (add_mem_center_right_iff hg2s).mp ((add_mem_center_right_iff hcs).mp (hadd c))

private theorem structural_sub_core {R : Type*} [NonUnitalRing R] [IsPrimeRing R] [StarRing R]
    [StarRing.IsSecondKind R] (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R} {f : R → R}
    (hA : ∀ x : R, g₁ x * g₂ (star x) - f x ∈ Set.center R)
    (hcent_prod :
      ∀ {h : R}, h ∈ selfAdjoint R → h ∈ Set.center R → g₁ h * g₂ h ∈ Set.center R)
    (hf_scale :
      ∀ (x : R) {h : R}, h ∈ selfAdjoint R → h ∈ Set.center R → f (x * h) = f x * (h * h))
    (hcomm_of_cent :
      (∀ x : R, g₁ x * g₂ (star x) ∈ Set.center R) → ∀ x y : R, x * y = y * x)
    (hlin_step : ∀ {h₀ : R}, h₀ ∈ selfAdjoint R → h₀ ∈ Set.center R →
      g₁ h₀ * g₂ h₀ = h₀ * h₀ →
      ∀ x : R, (g₁ x + g₂ (star x) - (x + star x)) * (h₀ * h₀) ∈ Set.center R)
    (hsk_step : ∀ x : R,
      g₁ (x - star x) * g₂ (x - star x) - (x - star x) * (x - star x) ∈ Set.center R) :
    (∀ x y : R, x * y = y * x) ∨
      ((∀ h ∈ selfAdjoint R, h ∈ Set.center R → g₁ h * g₂ h = h * h) ∧
        (∀ x : R, g₁ x + g₂ (star x) - (x + star x) ∈ Set.center R) ∧
        (∀ c ∈ Set.center R, g₁ c ∈ Set.center R) ∧
        (∀ c ∈ Set.center R, g₂ c ∈ Set.center R)) := by
  rcases dichotomy_of_sub_mem_center hA hcent_prod hf_scale hcomm_of_cent with hcomm | heq
  · exact Or.inl hcomm
  · obtain ⟨h₀, hh₀, hz₀, h0⟩ :=
      StarRing.IsSecondKind.exists_mem_selfAdjoint_center_ne_zero R
    have hlin : ∀ x : R, g₁ x + g₂ (star x) - (x + star x) ∈ Set.center R := fun x ↦
      mem_center_of_mul_center_sq hz₀ h0 (hlin_step hh₀ hz₀ (heq h₀ hh₀ hz₀) x)
    obtain ⟨hg1, hg2⟩ :=
      center_preserve_of_linear_and_sq_skew h2 (Or.inl hlin) (Or.inl hsk_step)
    exact Or.inr ⟨heq, hlin, hg1, hg2⟩

private theorem structural_add_core {R : Type*} [NonUnitalRing R] [IsPrimeRing R] [StarRing R]
    [StarRing.IsSecondKind R] (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R} {f : R → R}
    (hA : ∀ x : R, g₁ x * g₂ (star x) - f x ∈ Set.center R)
    (hcent_prod :
      ∀ {h : R}, h ∈ selfAdjoint R → h ∈ Set.center R → g₁ h * g₂ h ∈ Set.center R)
    (hf_scale :
      ∀ (x : R) {h : R}, h ∈ selfAdjoint R → h ∈ Set.center R → f (x * h) = f x * (h * h))
    (hcomm_of_cent :
      (∀ x : R, g₁ x * g₂ (star x) ∈ Set.center R) → ∀ x y : R, x * y = y * x)
    (hlin_step : ∀ {h₀ : R}, h₀ ∈ selfAdjoint R → h₀ ∈ Set.center R →
      g₁ h₀ * g₂ h₀ = h₀ * h₀ →
      ∀ x : R, (g₁ x + g₂ (star x) + (x + star x)) * (h₀ * h₀) ∈ Set.center R)
    (hsk_step : ∀ x : R,
      g₁ (x - star x) * g₂ (x - star x) + (x - star x) * (x - star x) ∈ Set.center R) :
    (∀ x y : R, x * y = y * x) ∨
      ((∀ h ∈ selfAdjoint R, h ∈ Set.center R → g₁ h * g₂ h = h * h) ∧
        (∀ x : R, g₁ x + g₂ (star x) + (x + star x) ∈ Set.center R) ∧
        (∀ c ∈ Set.center R, g₁ c ∈ Set.center R) ∧
        (∀ c ∈ Set.center R, g₂ c ∈ Set.center R)) := by
  rcases dichotomy_of_sub_mem_center hA hcent_prod hf_scale hcomm_of_cent with hcomm | heq
  · exact Or.inl hcomm
  · obtain ⟨h₀, hh₀, hz₀, h0⟩ :=
      StarRing.IsSecondKind.exists_mem_selfAdjoint_center_ne_zero R
    have hlin : ∀ x : R, g₁ x + g₂ (star x) + (x + star x) ∈ Set.center R := fun x ↦
      mem_center_of_mul_center_sq hz₀ h0 (hlin_step hh₀ hz₀ (heq h₀ hh₀ hz₀) x)
    obtain ⟨hg1, hg2⟩ :=
      center_preserve_of_linear_and_sq_skew h2 (Or.inr hlin) (Or.inr hsk_step)
    exact Or.inr ⟨heq, hlin, hg1, hg2⟩

end Helpers

/-! ### 2. Structural dichotomies for `(A₁)`–`(A₄)` and the unified theorem -/

section Lemma0

variable {R : Type*} [NonUnitalRing R] [IsPrimeRing R] [StarRing R] [StarRing.IsSecondKind R]

/-- **Structural dichotomy for `(A₁)`**: in a `2`-torsion-free prime `⋆`-ring `R` with an
involution of the second kind, if endomorphisms `g₁ g₂ : R →ₙ+* R` satisfy `(A₁)`, then either
`R` is commutative, or `g₁ h * g₂ h = h * h` for every `h ∈ selfAdjoint R ∩ Set.center R`,
`g₁ x + g₂ (star x) - (x + star x) ∈ Set.center R` for all `x : R`, and both `g₁` and `g₂`
preserve `Set.center R` (without requiring `g₁ ≠ id` or `g₂ ≠ id`). -/
theorem lemma0_condA1_structural (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R}
    (hA : CondA1 g₁ g₂) :
    (∀ x y : R, x * y = y * x) ∨
      ((∀ h ∈ selfAdjoint R, h ∈ Set.center R → g₁ h * g₂ h = h * h) ∧
        (∀ x : R, g₁ x + g₂ (star x) - (x + star x) ∈ Set.center R) ∧
        (∀ c ∈ Set.center R, g₁ c ∈ Set.center R) ∧
        (∀ c ∈ Set.center R, g₂ c ∈ Set.center R)) := by
  refine structural_sub_core h2 (f := fun x ↦ x * star x) hA.apply
    (fun {h} hh hz ↦ hA.mul_selfAdjoint_center_mem_center hh hz)
    (fun x {h} hh hz ↦ mul_selfAdjoint_mul_star hh hz)
    (fun hc ↦ StarRing.IsSecondKind.mul_comm_of_forall_lie_star_mem_center fun x ↦
      (Ring.lie_def x (star x)).symm ▸ hA.mul_star_sub_star_mul_mem_center hc x)
    (fun {h₀} hh₀ hz₀ heq x ↦ ?_) (fun x ↦ ?_)
  · have hpol := hA.polarize (x * h₀) h₀
    rwa [sub_sub, map_mul_add_map_star_mul_selfAdjoint_center g₁ g₂ x hh₀ hz₀ heq,
      mul_star_add_selfAdjoint_center x hh₀ hz₀, ← sub_mul] at hpol
  · have hneg := Set.neg_mem_center (hA.apply (x - star x))
    have hid :
        -(g₁ (x - star x) * g₂ (star (x - star x)) - (x - star x) * star (x - star x)) =
          g₁ (x - star x) * g₂ (x - star x) - (x - star x) * (x - star x) := by
      rw [star_sub_star, map_neg, mul_neg, mul_neg]
      abel
    rwa [hid] at hneg

/-- **Structural dichotomy for `(A₂)`**: in a `2`-torsion-free prime `⋆`-ring `R` with an
involution of the second kind, if endomorphisms `g₁ g₂ : R →ₙ+* R` satisfy `(A₂)`, then either
`R` is commutative, or `g₁ h * g₂ h = +h * h` for every `h ∈ selfAdjoint R ∩ Set.center R`,
`g₁ x + g₂ (star x) + (x + star x) ∈ Set.center R` for all `x : R`, and both `g₁` and `g₂`
preserve `Set.center R` (without requiring `g₁ ≠ id` or `g₂ ≠ id`). -/
theorem lemma0_condA2_structural (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R}
    (hA : CondA2 g₁ g₂) :
    (∀ x y : R, x * y = y * x) ∨
      ((∀ h ∈ selfAdjoint R, h ∈ Set.center R → g₁ h * g₂ h = h * h) ∧
        (∀ x : R, g₁ x + g₂ (star x) + (x + star x) ∈ Set.center R) ∧
        (∀ c ∈ Set.center R, g₁ c ∈ Set.center R) ∧
        (∀ c ∈ Set.center R, g₂ c ∈ Set.center R)) := by
  refine structural_add_core h2 (f := fun x ↦ -(x * star x))
    (fun x ↦ by simpa only [sub_neg_eq_add] using hA.apply x)
    (fun {h} hh hz ↦ hA.mul_selfAdjoint_center_mem_center hh hz)
    (fun x {h} hh hz ↦ by rw [mul_selfAdjoint_mul_star hh hz, neg_mul])
    (fun hc ↦ StarRing.IsSecondKind.mul_comm_of_forall_lie_star_mem_center fun x ↦
      (Ring.lie_def x (star x)).symm ▸ hA.mul_star_sub_star_mul_mem_center hc x)
    (fun {h₀} hh₀ hz₀ heq x ↦ ?_) (fun x ↦ ?_)
  · have hpol := hA.polarize (x * h₀) h₀
    rwa [add_assoc _ ((x * h₀) * star h₀),
      map_mul_add_map_star_mul_selfAdjoint_center g₁ g₂ x hh₀ hz₀ heq,
      mul_star_add_selfAdjoint_center x hh₀ hz₀, ← add_mul] at hpol
  · have hneg := Set.neg_mem_center (hA.apply (x - star x))
    have hid :
        -(g₁ (x - star x) * g₂ (star (x - star x)) + (x - star x) * star (x - star x)) =
          g₁ (x - star x) * g₂ (x - star x) + (x - star x) * (x - star x) := by
      rw [star_sub_star, map_neg, mul_neg, mul_neg]
      abel
    rwa [hid] at hneg

/-- **Structural dichotomy for `(A₃)`**: in a `2`-torsion-free prime `⋆`-ring `R` with an
involution of the second kind, if endomorphisms `g₁ g₂ : R →ₙ+* R` satisfy `(A₃)`, then either
`R` is commutative, or `g₁ h * g₂ h = h * h` for every `h ∈ selfAdjoint R ∩ Set.center R`,
`g₁ x + g₂ (star x) - (x + star x) ∈ Set.center R` for all `x : R`, and both `g₁` and `g₂`
preserve `Set.center R` (without requiring `g₁ ≠ id` or `g₂ ≠ id`). -/
theorem lemma0_condA3_structural (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R}
    (hA : CondA3 g₁ g₂) :
    (∀ x y : R, x * y = y * x) ∨
      ((∀ h ∈ selfAdjoint R, h ∈ Set.center R → g₁ h * g₂ h = h * h) ∧
        (∀ x : R, g₁ x + g₂ (star x) - (x + star x) ∈ Set.center R) ∧
        (∀ c ∈ Set.center R, g₁ c ∈ Set.center R) ∧
        (∀ c ∈ Set.center R, g₂ c ∈ Set.center R)) := by
  refine structural_sub_core h2 (f := fun x ↦ star x * x) hA.apply
    (fun {h} hh hz ↦ hA.mul_selfAdjoint_center_mem_center hh hz)
    (fun x {h} hh hz ↦ star_mul_selfAdjoint_mul hh hz)
    (fun hc ↦ StarRing.IsSecondKind.mul_comm_of_forall_lie_star_mem_center fun x ↦
      (Ring.lie_def x (star x)).symm ▸ hA.mul_star_sub_star_mul_mem_center hc x)
    (fun {h₀} hh₀ hz₀ heq x ↦ ?_) (fun x ↦ ?_)
  · have hpol := hA.polarize (x * h₀) h₀
    rwa [sub_sub, map_mul_add_map_star_mul_selfAdjoint_center g₁ g₂ x hh₀ hz₀ heq,
      star_mul_add_selfAdjoint_center x hh₀ hz₀, ← sub_mul] at hpol
  · have hneg := Set.neg_mem_center (hA.apply (x - star x))
    have hid :
        -(g₁ (x - star x) * g₂ (star (x - star x)) - star (x - star x) * (x - star x)) =
          g₁ (x - star x) * g₂ (x - star x) - (x - star x) * (x - star x) := by
      rw [star_sub_star, map_neg, mul_neg, neg_mul]
      abel
    rwa [hid] at hneg

/-- **Structural dichotomy for `(A₄)`**: in a `2`-torsion-free prime `⋆`-ring `R` with an
involution of the second kind, if endomorphisms `g₁ g₂ : R →ₙ+* R` satisfy `(A₄)`, then either
`R` is commutative, or `g₁ h * g₂ h = +h * h` for every `h ∈ selfAdjoint R ∩ Set.center R`,
`g₁ x + g₂ (star x) + (x + star x) ∈ Set.center R` for all `x : R`, and both `g₁` and `g₂`
preserve `Set.center R` (without requiring `g₁ ≠ id` or `g₂ ≠ id`). -/
theorem lemma0_condA4_structural (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R}
    (hA : CondA4 g₁ g₂) :
    (∀ x y : R, x * y = y * x) ∨
      ((∀ h ∈ selfAdjoint R, h ∈ Set.center R → g₁ h * g₂ h = h * h) ∧
        (∀ x : R, g₁ x + g₂ (star x) + (x + star x) ∈ Set.center R) ∧
        (∀ c ∈ Set.center R, g₁ c ∈ Set.center R) ∧
        (∀ c ∈ Set.center R, g₂ c ∈ Set.center R)) := by
  refine structural_add_core h2 (f := fun x ↦ -(star x * x))
    (fun x ↦ by simpa only [sub_neg_eq_add] using hA.apply x)
    (fun {h} hh hz ↦ hA.mul_selfAdjoint_center_mem_center hh hz)
    (fun x {h} hh hz ↦ by rw [star_mul_selfAdjoint_mul hh hz, neg_mul])
    (fun hc ↦ StarRing.IsSecondKind.mul_comm_of_forall_lie_star_mem_center fun x ↦
      (Ring.lie_def x (star x)).symm ▸ hA.mul_star_sub_star_mul_mem_center hc x)
    (fun {h₀} hh₀ hz₀ heq x ↦ ?_) (fun x ↦ ?_)
  · have hpol := hA.polarize (x * h₀) h₀
    rwa [add_assoc _ (star (x * h₀) * h₀),
      map_mul_add_map_star_mul_selfAdjoint_center g₁ g₂ x hh₀ hz₀ heq,
      star_mul_add_selfAdjoint_center x hh₀ hz₀, ← add_mul] at hpol
  · have hneg := Set.neg_mem_center (hA.apply (x - star x))
    have hid :
        -(g₁ (x - star x) * g₂ (star (x - star x)) + star (x - star x) * (x - star x)) =
          g₁ (x - star x) * g₂ (x - star x) + (x - star x) * (x - star x) := by
      rw [star_sub_star, map_neg, mul_neg, neg_mul]
      abel
    rwa [hid] at hneg

/-- **Center preservation under `(A₁)`–`(A₄)`**: in a `2`-torsion-free associative (possibly
non-unital) prime `⋆`-ring `R` with an involution of the second kind, if endomorphisms
`g₁ g₂ : R →ₙ+* R` satisfy any one of `(A₁)`–`(A₄)`, then either `R` is commutative, or both
`g₁` and `g₂` map `Set.center R` into `Set.center R` (without requiring `g₁ ≠ id` or
`g₂ ≠ id`). -/
theorem lemma0 (h2 : Ring.IsNTorsionFree 2 R) {g₁ g₂ : R →ₙ+* R}
    (hA : CondA1 g₁ g₂ ∨ CondA2 g₁ g₂ ∨ CondA3 g₁ g₂ ∨ CondA4 g₁ g₂) :
    (∀ x y : R, x * y = y * x) ∨
      ((∀ c ∈ Set.center R, g₁ c ∈ Set.center R) ∧
        (∀ c ∈ Set.center R, g₂ c ∈ Set.center R)) := by
  rcases hA with hA | hA | hA | hA
  · exact (lemma0_condA1_structural h2 hA).imp_right fun ⟨_, _, hg1, hg2⟩ ↦ ⟨hg1, hg2⟩
  · exact (lemma0_condA2_structural h2 hA).imp_right fun ⟨_, _, hg1, hg2⟩ ↦ ⟨hg1, hg2⟩
  · exact (lemma0_condA3_structural h2 hA).imp_right fun ⟨_, _, hg1, hg2⟩ ↦ ⟨hg1, hg2⟩
  · exact (lemma0_condA4_structural h2 hA).imp_right fun ⟨_, _, hg1, hg2⟩ ↦ ⟨hg1, hg2⟩

end Lemma0

end Papers.arxiv_2601_06576
