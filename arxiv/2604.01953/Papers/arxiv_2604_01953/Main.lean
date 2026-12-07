module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiaqi Liao, Guiying Yan, "An Erdős-Ko-Rado result for some principal series representations",
arXiv:2604.01953 (v2), https://arxiv.org/abs/2604.01953. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2604_01953.HoffmanBound

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Main Erdős–Ko–Rado Theorem for Principal Series Representations of $\mathrm{GL}_2(q)$

This module establishes the main theorem of the paper (`Theorem \ref{main_thm}`), together with an
analysis of the equality characterization (`Conjecture`, lines 178–182) and a concrete witness on
$\mathbb{F}_7$:

1. **Main Theorem (`Theorem \ref{main_thm}`)**: for a finite field $\mathbb{F}_q$ of odd
   cardinality with $q - 1 = \ell \cdot m$, where $\ell$ is an odd prime and $\ell \nmid m$, the
   maximum of $\sqrt{|S_1| \cdot |S_2|}$ over all cross-$1$-intersecting pairs
   $S_1, S_2 \subseteq \mathrm{GL}_2(q)$ with respect to the irreducible principal series
   representation $V_{m, 0}$ is $|\mathrm{GL}_2(q)| / \ell$
   (`main_thm_isGreatest`, `main_thm_sSup`).
2. **Equality Conjecture (`Conjecture`, lines 178–182) and left-coset extremal families**:
   `EqualityConjecture` formalizes the paper's uniqueness conjecture ($S_1 = S_2 = H$);
   `crossIntersecting_leftCoset_detKerSubgroup` shows that every left coset pair $(aH, aH)$
   ($a \in \mathrm{GL}_2(q)$) is cross-$1$-intersecting and attains $\sqrt{|aH| \cdot |aH|} =
   |\mathrm{GL}_2(q)| / \ell$, whence `not_equalityConjecture` disproves the literal
   $S_1 = S_2 = H$ statement whenever $a \notin H$ (e.g. $a = c_3(\varepsilon, 1)$).
3. **Concrete witness on $\mathbb{F}_7$ (`q = 7, ℓ = 3, m = 2`)**:
   `exists_main_thm_witness_zmod7` jointly instantiates all hypotheses of Theorem `\ref{main_thm}`,
   verifies $\max \sqrt{|S_1| \cdot |S_2|} = 2016 / 3 = 672$, and exhibits the non-identity coset
   witness $c_3(\varepsilon, 1) \cdot H \ne H$.

## Main declarations

- `crossIntersectingSqrtSet`, `div_card_detKerSubgroup_eq`,
  `ncard_detKerSubgroup_eq_div_real`.
- `main_thm_isGreatest`, `main_thm_sSup`.
- `EqualityConjecture`, `crossIntersecting_leftCoset_detKerSubgroup`, `not_equalityConjecture`.
- `exists_main_thm_witness_zmod7`.

## Source correspondence

- `EPS260402.tex` (`arXiv:2604.01953v2`):
  - Section 1.2, Theorem `\label{main_thm}` (lines 170–174) and Section 4.4 (lines 768–770).
  - Section 1.2, Conjecture (lines 178–182).
  - See `README.md#formalization-notes` for the formalization note on left-coset extremal
    families in Conjecture 1.2.
-/

@[expose] public section

namespace Papers.arxiv_2604_01953

section MainTheorem

/-- The set of geometric-mean cardinalities `√(|S₁| * |S₂|)` achieved by pairs `(S₁, S₂)` of
cross-`1`-intersecting subsets of `GL (Fin 2) F` with respect to `principalSeriesRep F hε m 0`. -/
def crossIntersectingSqrtSet (F : Type) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (m : ℤ) : Set ℝ :=
  {r : ℝ | ∃ S₁ S₂ : Set (GL (Fin 2) F),
    CrossIntersecting (principalSeriesRep F hε m 0) 1 S₁ S₂ ∧
      r = Real.sqrt ((S₁.ncard : ℝ) * (S₂.ncard : ℝ))}

/-- When `ℓ ∣ |F| - 1`, `ℓ` divides `Nat.card (GL (Fin 2) F)`. -/
theorem ell_dvd_natCard_gl2 {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    (hℓ : ℓ ∣ Fintype.card F - 1) :
    ℓ ∣ Nat.card (GL (Fin 2) F) := by
  rw [TauCeti.natCard_GL_fin_two, Nat.card_eq_fintype_card, sq]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hℓ _) _

/-- Exact real-valued identity `(H : Set (GL (Fin 2) F)).ncard = |GL₂(F)| / ℓ`. -/
theorem ncard_detKerSubgroup_eq_div_real (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (hℓ : ℓ ∣ Fintype.card F - 1) :
    (((detKerSubgroup F hε ℓ hℓ : Subgroup (GL (Fin 2) F)) : Set (GL (Fin 2) F)).ncard : ℝ) =
      (Nat.card (GL (Fin 2) F) : ℝ) / (ℓ : ℝ) := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hℓ_pos : 0 < ℓ := Nat.pos_of_dvd_of_pos hℓ (by omega)
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ_pos.ne'
  rw [ncard_detKerSubgroup]
  have hmul : ((Nat.card (GL (Fin 2) F) / ℓ : ℕ) : ℝ) * (ℓ : ℝ) =
      (Nat.card (GL (Fin 2) F) : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel (ell_dvd_natCard_gl2 hℓ)
  exact eq_div_of_mul_eq hℓ_ne hmul

/-- For a finite field `F` of odd cardinality `q` with `q - 1 = ℓ * m`, where `ℓ` is an odd prime
and `¬ ℓ ∣ m`, the greatest value of `√(|S₁| * |S₂|)` over all cross-`1`-intersecting pairs
`S₁, S₂ ⊆ GL (Fin 2) F` with respect to the irreducible principal series representation `V_{m, 0}`
is `|GL₂(F)| / ℓ`. -/
theorem main_thm_isGreatest (F : Type) [Field F] [Fintype F] (hF : Odd (Fintype.card F))
    {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ) (hℓm_not : ¬ ℓ ∣ m)
    (hfactor : Fintype.card F - 1 = ℓ * m) :
    IsGreatest (crossIntersectingSqrtSet F hε (m : ℤ))
      ((Nat.card (GL (Fin 2) F) : ℝ) / (ℓ : ℝ)) := by
  refine ⟨?_, ?_⟩
  · let H : Set (GL (Fin 2) F) :=
      (detKerSubgroup F hε ℓ ⟨m, hfactor⟩ : Subgroup (GL (Fin 2) F))
    refine ⟨H, H, crossIntersecting_detKerSubgroup F hF hε hℓ_prime hℓ_odd hℓm_not hfactor, ?_⟩
    rw [← sq, Real.sqrt_sq (Nat.cast_nonneg _)]
    exact (ncard_detKerSubgroup_eq_div_real F hε ℓ ⟨m, hfactor⟩).symm
  · rintro r ⟨S₁, S₂, hcross, rfl⟩
    exact sqrt_ncard_mul_le_div_of_crossIntersecting F hF hε hℓ_prime hℓ_odd hℓm_not
      hfactor hcross

/-- Supremum form of the Erdős–Ko–Rado bound for `V_{m, 0}`:
`sSup {√(|S₁| * |S₂|) | (S₁, S₂) cross-1-intersecting in V_{m, 0}} = |GL₂(F)| / ℓ`. -/
theorem main_thm_sSup (F : Type) [Field F] [Fintype F] (hF : Odd (Fintype.card F))
    {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ) (hℓm_not : ¬ ℓ ∣ m)
    (hfactor : Fintype.card F - 1 = ℓ * m) :
    sSup (crossIntersectingSqrtSet F hε (m : ℤ)) =
      (Nat.card (GL (Fin 2) F) : ℝ) / (ℓ : ℝ) :=
  (main_thm_isGreatest F hF hε hℓ_prime hℓ_odd hℓm_not hfactor).csSup_eq

end MainTheorem

section EqualityConjectureAndCosets

/-- Uniqueness predicate asserting that any pair `S₁, S₂ ⊆ GL (Fin 2) F` which is
cross-`1`-intersecting with respect to `V_{m, 0}` and satisfies
`√(|S₁| * |S₂|) = |GL₂(F)| / ℓ` must equal `S₁ = S₂ = H`. -/
def EqualityConjecture (F : Type) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ m : ℕ)
    (hfactor : Fintype.card F - 1 = ℓ * m) : Prop :=
  ∀ S₁ S₂ : Set (GL (Fin 2) F),
    CrossIntersecting (principalSeriesRep F hε (m : ℤ) 0) 1 S₁ S₂ →
      Real.sqrt ((S₁.ncard : ℝ) * (S₂.ncard : ℝ)) =
        (Nat.card (GL (Fin 2) F) : ℝ) / (ℓ : ℝ) →
      S₁ = (detKerSubgroup F hε ℓ ⟨m, hfactor⟩ : Set (GL (Fin 2) F)) ∧
        S₂ = (detKerSubgroup F hε ℓ ⟨m, hfactor⟩ : Set (GL (Fin 2) F))

/-- Every left coset `a • H` (`a : GL (Fin 2) F`) yields an extremal cross-`1`-intersecting
pair `(a • H, a • H)` attaining `√(|a • H| * |a • H|) = |GL₂(F)| / ℓ`. -/
theorem crossIntersecting_leftCoset_detKerSubgroup (F : Type) [Field F] [Fintype F]
    (hF : Odd (Fintype.card F)) {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ) (hℓm_not : ¬ ℓ ∣ m)
    (hfactor : Fintype.card F - 1 = ℓ * m) (a : GL (Fin 2) F) :
    let H : Set (GL (Fin 2) F) :=
      (detKerSubgroup F hε ℓ ⟨m, hfactor⟩ : Subgroup (GL (Fin 2) F))
    let aH : Set (GL (Fin 2) F) := (fun h ↦ a * h) '' H
    CrossIntersecting (principalSeriesRep F hε (m : ℤ) 0) 1 aH aH ∧
      Real.sqrt ((aH.ncard : ℝ) * (aH.ncard : ℝ)) =
        (Nat.card (GL (Fin 2) F) : ℝ) / (ℓ : ℝ) := by
  dsimp only
  let H : Set (GL (Fin 2) F) :=
    (detKerSubgroup F hε ℓ ⟨m, hfactor⟩ : Subgroup (GL (Fin 2) F))
  let aH : Set (GL (Fin 2) F) := (fun h ↦ a * h) '' H
  refine ⟨?_, ?_⟩
  · rw [crossIntersecting_iff_eta]
    rintro _ ⟨h₁, hh₁, rfl⟩ _ ⟨h₂, hh₂, rfl⟩
    have hdiff : (a * h₂)⁻¹ * (a * h₁) = h₂⁻¹ * h₁ := by group
    rw [hdiff]
    exact one_le_eta_of_mem_detKerSubgroup F hF hε hℓ_prime hℓ_odd hℓm_not hfactor
      ((detKerSubgroup F hε ℓ ⟨m, hfactor⟩).mul_mem
        ((detKerSubgroup F hε ℓ ⟨m, hfactor⟩).inv_mem hh₂) hh₁)
  · have hcard : aH.ncard = H.ncard :=
      Set.ncard_image_of_injective H (mul_right_injective a)
    rw [hcard, ← sq, Real.sqrt_sq (Nat.cast_nonneg _)]
    exact ncard_detKerSubgroup_eq_div_real F hε ℓ ⟨m, hfactor⟩

/-- Disproof of the literal `S₁ = S₂ = H` statement of `EqualityConjecture`: taking
`a = c3 ε 1 ∉ H` gives a left coset `a • H ≠ H` such that `(a • H, a • H)` is
cross-`1`-intersecting with `√(|a • H| * |a • H|) = |GL₂(F)| / ℓ`. -/
theorem not_equalityConjecture (F : Type) [Field F] [Fintype F]
    (hF : Odd (Fintype.card F)) {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ) (hℓm_not : ¬ ℓ ∣ m)
    (hfactor : Fintype.card F - 1 = ℓ * m) :
    ¬ EqualityConjecture F hε ℓ m hfactor := by
  intro hconj
  let H : Set (GL (Fin 2) F) :=
    (detKerSubgroup F hε ℓ ⟨m, hfactor⟩ : Subgroup (GL (Fin 2) F))
  let a : GL (Fin 2) F := c3 ε 1
  let aH : Set (GL (Fin 2) F) := (fun h ↦ a * h) '' H
  obtain ⟨hcross, hcard⟩ := crossIntersecting_leftCoset_detKerSubgroup F hF hε hℓ_prime
    hℓ_odd hℓm_not hfactor a
  have haH_eq : aH = H := (hconj aH aH hcross hcard).1
  have ha_mem_aH : a ∈ aH := ⟨1, (detKerSubgroup F hε ℓ ⟨m, hfactor⟩).one_mem, mul_one a⟩
  have ha_mem_H : a ∈ H := haH_eq ▸ ha_mem_aH
  rw [SetLike.mem_coe, mem_detKerSubgroup_iff] at ha_mem_H
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hord : 2 ≤ orderOf ε := by
    rw [orderOf_generator_units hε, hfactor]
    have hℓ2 : 2 ≤ ℓ := hℓ_prime.two_le
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (fun hm0 ↦ by simp [hm0] at hfactor; omega)
    nlinarith
  have hlog_ε : TauCeti.cyclicLog ε hε (Matrix.GeneralLinearGroup.det a) = 1 := by
    dsimp [a]
    rw [det_c3, mul_one]
    rw (occs := [2]) [← pow_one ε]
    rw [TauCeti.cyclicLog_pow ε hε 1]
    exact Nat.mod_eq_of_lt hord
  rw [hlog_ε] at ha_mem_H
  exact hℓ_prime.not_dvd_one ha_mem_H

end EqualityConjectureAndCosets

section ConcreteWitness

/-- Concrete end-to-end witness on `F = ZMod 7` (`q = 7`, `ℓ = 3`, `m = 2`):
all standing field and divisibility hypotheses are jointly satisfied, the principal series
representation `V_{2, 0}` is irreducible of dimension `8`, `|GL₂(7)| = 2016`, the maximum of
`√(|S₁| * |S₂|)` over cross-`1`-intersecting pairs is `672`, and `EqualityConjecture` fails on
`ZMod 7`. -/
theorem exists_main_thm_witness_zmod7 :
    ∃ (F : Type) (instField : Field F) (instFintype : Fintype F)
      (ε : @Units F instField.toMonoid)
      (hε : ∀ x : @Units F instField.toMonoid, x ∈ Subgroup.zpowers ε)
      (hfactor : @Fintype.card F instFintype - 1 = 3 * 2),
      @Fintype.card F instFintype = 7 ∧
      Odd (@Fintype.card F instFintype) ∧
      Nat.Prime 3 ∧
      Odd 3 ∧
      ¬ 3 ∣ 2 ∧
      (@principalSeriesRep F instField instFintype ε hε 2 0).IsIrreducible ∧
      Nat.card (GL (Fin 2) F) = 2016 ∧
      @IsGreatest ℝ _ (@crossIntersectingSqrtSet F instField instFintype ε hε 2) 672 ∧
      ¬ @EqualityConjecture F instField instFintype ε hε 3 2 hfactor := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨ε, hε⟩ := exists_generator_units (ZMod 7)
  have hfactor : Fintype.card (ZMod 7) - 1 = 3 * 2 := by decide
  have hcard_gl : Nat.card (GL (Fin 2) (ZMod 7)) = 2016 := by
    rw [TauCeti.natCard_GL_fin_two, Nat.card_eq_fintype_card, ZMod.card]
    decide
  have hdiv_real : (Nat.card (GL (Fin 2) (ZMod 7)) : ℝ) / (3 : ℝ) = 672 := by
    rw [hcard_gl]
    norm_num
  refine ⟨ZMod 7, inferInstance, inferInstance, ε, hε, hfactor, ZMod.card 7, by decide,
    by decide, by decide, by decide, ?_, hcard_gl, ?_, ?_⟩
  · exact isIrreducible_principalSeriesRep_zero_of_factor (ZMod 7) hε (ℓ := 3) (m := 2)
      (by decide) (by decide)
  · rw [← hdiv_real]
    exact main_thm_isGreatest (ZMod 7) (by decide) hε (by decide) (by decide) (by decide) hfactor
  · exact not_equalityConjecture (ZMod 7) (by decide) hε (by decide) (by decide) (by decide)
      hfactor

end ConcreteWitness

end Papers.arxiv_2604_01953
