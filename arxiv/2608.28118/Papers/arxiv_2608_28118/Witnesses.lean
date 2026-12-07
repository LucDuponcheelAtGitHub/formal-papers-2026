module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Ramandeep Kaur, Hridesh
   Kumar, "Enumeration of certain permutation group polynomials", arXiv:2608.28118v1,
   https://arxiv.org/abs/2608.28118v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Ramandeep Kaur, Hridesh
   Kumar, "Enumeration of certain permutation group polynomials", arXiv:2608.28118,
   https://arxiv.org/abs/2608.28118. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Totient
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2608_28118.Conjugacy
public import Papers.arxiv_2608_28118.HK1Enum
public import Papers.arxiv_2608_28118.HK2Enum
public import Papers.arxiv_2608_28118.HK3Enum
public import Papers.arxiv_2608_28118.OddCharEnum
public import Papers.arxiv_2608_28118.OddCharGroup
public import Papers.arxiv_2608_28118.Preliminaries

import Mathlib.Tactic

/-!
# Finite-Field Non-Vacuity Witnesses and Proof-Step Counterexample

This module provides two kinds of concrete checks for the formalization of
Hasan, Kaur, and Kumar (`arXiv:2608.28118`) in Lean with standard Lean axioms:

1. **Joint intended-domain non-vacuity (`oddChar_witness_gf27`, `hk1_witness_gf8`,
   `hk2_witness_gf16`, `hk3_witness_gf16`)**: explicit realizations on genuine finite fields
   `GaloisField 3 3` ($q = 27$), `GaloisField 2 3` ($q = 8$), and `GaloisField 2 4` ($q = 16$)
   showing that the hypotheses of the construction, companion, inequivalence, and enumeration
   theorems are jointly inhabited on non-degenerate finite fields.
2. **Counterexample to proof Equation `\eqref{eH3}` (`eH3_erratum_counterexample_fin27`)**:
   an explicit pair `(a, b)` on `Fin (3 ^ 3)` satisfying every hypothesis of `LPP.tex` Lemma
   `G_conjugate` (with `p = 3`, `n = 3`, `r₁ = 2`, `r₂ = 2`, `r = 7`, and
   `b = canonicalBlockPerm 3 3 2`), together with the verification that Equation `\eqref{eH3}` at
   `u = 1, k = 1` fails (`22 ≠ 25`) while the corrected `r^2`-scaled offset formula holds
   (`22 = 22`).

## Source correspondence

- `LPP.tex`:
  - Section 3 (`\label{T31}`, Proposition line 516, `\label{T34}`) and Section 4
    (`\label{Enumeration_T31}`, Proposition line 1157): `oddChar_witness_gf27`.
  - Section 2 (`\label{HK1}`) and Section 4 (`\label{Enumeration_HK1}`, `\label{Cor_HK1}`):
    `hk1_witness_gf8`.
  - Section 2 (`\label{HK2}`) and Section 4 (repaired `\label{Enumeration_HK2}`, Proposition
    line 1401): `hk2_witness_gf16`.
  - Section 2 (`\label{HK3}`) and Section 4 (`\label{Enumeration_HK3}`, Proposition line 1438):
    `hk3_witness_gf16`.
  - Section 4 (`\label{G_conjugate}`, proof Equation `\eqref{eH3}`, lines 750–752):
    `eH3CounterexampleB`, `eH3CounterexampleA`, `eH3_erratum_counterexample_fin27`.

## Formalization notes

- `eH3_erratum_counterexample_fin27` witnesses the omitted factor of `r` in the image offset of
  Equation `\eqref{eH3}` inside the proof of `LPP.tex` Lemma `G_conjugate` (the lemma statement
  itself remains true and is proved directly by `conjugate_of_same_relations`).
-/

@[expose] public section

namespace Papers.arxiv_2608_28118

open scoped Nat

section FiniteFieldWitnesses

private lemma oddChar_witness_of (F : Type) [Field F] [Fintype F]
    (hcard : Fintype.card F = 3 ^ 3) :
    ∃ (c : Fin (Fintype.card F) ≃ F) (e : F ≃ Fin (3 ^ 3))
      (f g : ReducedBivariateLPP F),
      IsPermutationGroupPoly c f ∧
      associatedSubgroup c f = oddCharGroup e ∧
      ¬ Std.Commutative (fun x y : associatedSubgroup c f ↦ x * y) ∧
      IsOrthogonalPair f.1 g.1 ∧
      ((∀ h : ReducedBivariateLPP F, IsPermutationGroupPoly c h →
          Std.Commutative (fun x y : associatedSubgroup c h ↦ x * y) → ¬ LPPEquiv c f h) ∧
        ∀ n : ℕ, Fintype.card F ≠ 2 ^ n) ∧
      Nat.card {h : ReducedBivariateLPP F //
          IsPermutationGroupPoly c h ∧ SameForm c f h} =
        (3 ^ 3)! ^ 2 / (3 ^ 3 * (3 ^ 4 - 3 ^ 3)) ∧
      Nat.card {h : ReducedBivariateLPP F //
          IsPermutationGroupPoly c h ∧ LPPEquiv c f h} = (3 ^ 3)! := by
  let c : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
  let e : F ≃ Fin (3 ^ 3) := c.symm.trans (finCongr hcard)
  have hp : Nat.Prime 3 := by decide
  have hp2 : (3 : ℕ) ≠ 2 := by decide
  let f := oddCharPGP hp c hcard
  let h := oddCharCompanionUniPoly hp c hcard
  have hh : h.IsPermutation := isPermutation_oddCharCompanionUniPoly hp hp2 c hcard
  let g := companionPoly c h f hh
  have hf : IsPermutationGroupPoly c f := isPermutationGroupPoly_oddCharPGP hp c hcard
  have hsub : associatedSubgroup c f = oddCharGroup e :=
    associatedSubgroup_oddCharPGP hp c hcard
  have hnoncomm : ¬ Std.Commutative (fun x y : associatedSubgroup c f ↦ x * y) := by
    intro hcomm
    apply not_isMulCommutative_oddCharGroup hp e
    refine ⟨fun x y ↦ ?_⟩
    let psi : oddCharGroup e ≃* associatedSubgroup c f := MulEquiv.subgroupCongr hsub.symm
    exact psi.injective (by rw [map_mul, map_mul]; exact hcomm.comm (psi x) (psi y))
  exact ⟨c, e, f, g, hf, hsub, hnoncomm,
    isOrthogonalPair_oddCharPGP hp hp2 c hcard,
    oddChar_inequivalence hp hp2 c hcard hf hsub,
    natCard_sameForm_oddCharGroup hp hp2 c e hf hsub,
    natCard_equiv_oddCharGroup hp hp2 c e hf hsub⟩

/-- Joint non-vacuity witness over `GaloisField 3 3` (`q = 27`) exercising the odd-characteristic
PGP construction, non-commutativity, orthogonal companion, abelian-subgroup inequivalence,
same-form enumeration, and equivalence-class size (`(3 ^ 3)!`). -/
theorem oddChar_witness_gf27 :
    ∃ (instF : Fintype (GaloisField 3 3))
      (c : Fin (@Fintype.card (GaloisField 3 3) instF) ≃ GaloisField 3 3)
      (e : GaloisField 3 3 ≃ Fin (3 ^ 3))
      (f g : @ReducedBivariateLPP (GaloisField 3 3) _ instF),
      @Fintype.card (GaloisField 3 3) instF = 3 ^ 3 ∧
      @IsPermutationGroupPoly (GaloisField 3 3) _ instF c f ∧
      @associatedSubgroup (GaloisField 3 3) _ instF c f = oddCharGroup e ∧
      ¬ Std.Commutative (fun x y : @associatedSubgroup (GaloisField 3 3) _ instF c f ↦ x * y) ∧
      IsOrthogonalPair f.1 g.1 ∧
      ((∀ h : @ReducedBivariateLPP (GaloisField 3 3) _ instF,
          @IsPermutationGroupPoly (GaloisField 3 3) _ instF c h →
          Std.Commutative (fun x y : @associatedSubgroup (GaloisField 3 3) _ instF c h ↦ x * y) →
          ¬ @LPPEquiv (GaloisField 3 3) _ instF c f h) ∧
        ∀ n : ℕ, @Fintype.card (GaloisField 3 3) instF ≠ 2 ^ n) ∧
      Nat.card {h : @ReducedBivariateLPP (GaloisField 3 3) _ instF //
          @IsPermutationGroupPoly (GaloisField 3 3) _ instF c h ∧
          @SameForm (GaloisField 3 3) _ instF c f h} =
        (3 ^ 3)! ^ 2 / (3 ^ 3 * (3 ^ 4 - 3 ^ 3)) ∧
      Nat.card {h : @ReducedBivariateLPP (GaloisField 3 3) _ instF //
          @IsPermutationGroupPoly (GaloisField 3 3) _ instF c h ∧
          @LPPEquiv (GaloisField 3 3) _ instF c f h} = (3 ^ 3)! := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let instF : Fintype (GaloisField 3 3) := Fintype.ofFinite (GaloisField 3 3)
  have hcard : @Fintype.card (GaloisField 3 3) instF = 3 ^ 3 := by
    rw [← @Nat.card_eq_fintype_card _ instF, GaloisField.card 3 3 (by decide)]
  obtain ⟨c, e, f, g, rest⟩ := @oddChar_witness_of (GaloisField 3 3) _ instF hcard
  exact ⟨instF, c, e, f, g, hcard, rest⟩

private lemma hk1_witness_of (F : Type) [Field F] [Fintype F]
    (hcard : Fintype.card F = 2 ^ 3) :
    ∃ (c : Fin (Fintype.card F) ≃ F) (e : F ≃ Fin (2 ^ 3)) (f : ReducedBivariateLPP F),
      IsPermutationGroupPoly c f ∧
      associatedSubgroup c f = hk1Group e (le_refl 3) ∧
      Nat.card {g : ReducedBivariateLPP F // IsPermutationGroupPoly c g ∧ SameForm c f g} =
        (2 ^ 3)! ^ 2 / (2 ^ (2 * 3 - 1) * Nat.totient (2 ^ (3 - 1))) ∧
      Nat.card {g : ReducedBivariateLPP F // IsPermutationGroupPoly c g ∧ LPPEquiv c f g} =
        (2 ^ 3)! := by
  let c : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
  let e : F ≃ Fin (2 ^ 3) := hk1EquivOfCard c hcard
  let f := hk1PGP c e (le_refl 3)
  obtain ⟨hf, hsub⟩ := isPermutationGroupPoly_hk1PGP c e (le_refl 3)
  exact ⟨c, e, f, hf, hsub, natCard_sameForm_hk1Group c e (le_refl 3) hf hsub,
    natCard_equiv_hk1Group c e (le_refl 3) hf hsub⟩

/-- Joint non-vacuity witness over `GaloisField 2 3` (`q = 8`, `m = 3`) exercising `hk1PGP`,
`natCard_sameForm_hk1Group`, and `natCard_equiv_hk1Group`. -/
theorem hk1_witness_gf8 :
    ∃ (instF : Fintype (GaloisField 2 3))
      (c : Fin (@Fintype.card (GaloisField 2 3) instF) ≃ GaloisField 2 3)
      (e : GaloisField 2 3 ≃ Fin (2 ^ 3))
      (f : @ReducedBivariateLPP (GaloisField 2 3) _ instF),
      @Fintype.card (GaloisField 2 3) instF = 2 ^ 3 ∧
      @IsPermutationGroupPoly (GaloisField 2 3) _ instF c f ∧
      @associatedSubgroup (GaloisField 2 3) _ instF c f = hk1Group e (le_refl 3) ∧
      Nat.card {g : @ReducedBivariateLPP (GaloisField 2 3) _ instF //
          @IsPermutationGroupPoly (GaloisField 2 3) _ instF c g ∧
          @SameForm (GaloisField 2 3) _ instF c f g} =
        (2 ^ 3)! ^ 2 / (2 ^ (2 * 3 - 1) * Nat.totient (2 ^ (3 - 1))) ∧
      Nat.card {g : @ReducedBivariateLPP (GaloisField 2 3) _ instF //
          @IsPermutationGroupPoly (GaloisField 2 3) _ instF c g ∧
          @LPPEquiv (GaloisField 2 3) _ instF c f g} = (2 ^ 3)! := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let instF : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  have hcard : @Fintype.card (GaloisField 2 3) instF = 2 ^ 3 := by
    rw [← @Nat.card_eq_fintype_card _ instF, GaloisField.card 2 3 (by decide)]
  obtain ⟨c, e, f, rest⟩ := @hk1_witness_of (GaloisField 2 3) _ instF hcard
  exact ⟨instF, c, e, f, hcard, rest⟩

private lemma hk2_witness_of (F : Type) [Field F] [Fintype F]
    (hcard : Fintype.card F = 4 * 2 ^ 2) :
    ∃ (c : Fin (Fintype.card F) ≃ F) (e : F ≃ Fin (4 * 2 ^ 2)) (f : ReducedBivariateLPP F),
      IsPermutationGroupPoly c f ∧
      associatedSubgroup c f = hk2Group e (le_refl 2) ∧
      Nat.card {g : ReducedBivariateLPP F // IsPermutationGroupPoly c g ∧ SameForm c f g} =
        (4 * 2 ^ 2)! ^ 2 / (4 * (4 * 2 ^ 2) * Nat.totient (2 * 2 ^ 2)) ∧
      Nat.card {g : ReducedBivariateLPP F // IsPermutationGroupPoly c g ∧ LPPEquiv c f g} =
        (4 * 2 ^ 2)! := by
  let c : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
  let e : F ≃ Fin (4 * 2 ^ 2) := c.symm.trans (finCongr hcard)
  let f := hk2PGP (le_refl 2) c e
  obtain ⟨hf, hsub⟩ := isPermutationGroupPoly_hk2PGP (le_refl 2) c e
  exact ⟨c, e, f, hf, hsub, natCard_sameForm_hk2Group (le_refl 2) c e hf hsub,
    natCard_equiv_hk2Group (le_refl 2) c e hf hsub⟩

/-- Joint non-vacuity witness over `GaloisField 2 4` (`q = 16`, `l = 2`) exercising `hk2PGP`
and the repaired same-form enumeration and equivalence-class theorems. -/
theorem hk2_witness_gf16 :
    ∃ (instF : Fintype (GaloisField 2 4))
      (c : Fin (@Fintype.card (GaloisField 2 4) instF) ≃ GaloisField 2 4)
      (e : GaloisField 2 4 ≃ Fin (4 * 2 ^ 2))
      (f : @ReducedBivariateLPP (GaloisField 2 4) _ instF),
      @Fintype.card (GaloisField 2 4) instF = 4 * 2 ^ 2 ∧
      @IsPermutationGroupPoly (GaloisField 2 4) _ instF c f ∧
      @associatedSubgroup (GaloisField 2 4) _ instF c f = hk2Group e (le_refl 2) ∧
      Nat.card {g : @ReducedBivariateLPP (GaloisField 2 4) _ instF //
          @IsPermutationGroupPoly (GaloisField 2 4) _ instF c g ∧
          @SameForm (GaloisField 2 4) _ instF c f g} =
        (4 * 2 ^ 2)! ^ 2 / (4 * (4 * 2 ^ 2) * Nat.totient (2 * 2 ^ 2)) ∧
      Nat.card {g : @ReducedBivariateLPP (GaloisField 2 4) _ instF //
          @IsPermutationGroupPoly (GaloisField 2 4) _ instF c g ∧
          @LPPEquiv (GaloisField 2 4) _ instF c f g} = (4 * 2 ^ 2)! := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let instF : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
  have hcard : @Fintype.card (GaloisField 2 4) instF = 4 * 2 ^ 2 := by
    rw [← @Nat.card_eq_fintype_card _ instF, GaloisField.card 2 4 (by decide)]
    norm_num
  obtain ⟨c, e, f, rest⟩ := @hk2_witness_of (GaloisField 2 4) _ instF hcard
  exact ⟨instF, c, e, f, hcard, rest⟩

private lemma hk3_witness_of (F : Type) [Field F] [Fintype F]
    (hcard : Fintype.card F = 4 * 2 ^ 2) :
    ∃ (c : Fin (Fintype.card F) ≃ F) (e : F ≃ Fin (4 * 2 ^ 2)) (f : ReducedBivariateLPP F),
      IsPermutationGroupPoly c f ∧
      associatedSubgroup c f = hk3Group e (le_refl 2) ∧
      Nat.card {g : ReducedBivariateLPP F // IsPermutationGroupPoly c g ∧ SameForm c f g} =
        4 * (4 * 2 ^ 2)! ^ 2 / ((4 * 2 ^ 2) ^ 2 * Nat.totient (2 * 2 ^ 2)) ∧
      Nat.card {g : ReducedBivariateLPP F // IsPermutationGroupPoly c g ∧ LPPEquiv c f g} =
        (4 * 2 ^ 2)! := by
  let c : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
  let e : F ≃ Fin (4 * 2 ^ 2) := hk3EquivOfCard c hcard
  let f := hk3PGP c e (le_refl 2)
  obtain ⟨hf, hsub⟩ := isPermutationGroupPoly_hk3PGP c e (le_refl 2)
  exact ⟨c, e, f, hf, hsub, natCard_sameForm_hk3Group c e (le_refl 2) hf hsub,
    natCard_equiv_hk3Group c e (le_refl 2) hf hsub⟩

/-- Joint non-vacuity witness over `GaloisField 2 4` (`q = 16`, `l = 2`) exercising `hk3PGP`,
`natCard_sameForm_hk3Group`, and `natCard_equiv_hk3Group`. -/
theorem hk3_witness_gf16 :
    ∃ (instF : Fintype (GaloisField 2 4))
      (c : Fin (@Fintype.card (GaloisField 2 4) instF) ≃ GaloisField 2 4)
      (e : GaloisField 2 4 ≃ Fin (4 * 2 ^ 2))
      (f : @ReducedBivariateLPP (GaloisField 2 4) _ instF),
      @Fintype.card (GaloisField 2 4) instF = 4 * 2 ^ 2 ∧
      @IsPermutationGroupPoly (GaloisField 2 4) _ instF c f ∧
      @associatedSubgroup (GaloisField 2 4) _ instF c f = hk3Group e (le_refl 2) ∧
      Nat.card {g : @ReducedBivariateLPP (GaloisField 2 4) _ instF //
          @IsPermutationGroupPoly (GaloisField 2 4) _ instF c g ∧
          @SameForm (GaloisField 2 4) _ instF c f g} =
        4 * (4 * 2 ^ 2)! ^ 2 / ((4 * 2 ^ 2) ^ 2 * Nat.totient (2 * 2 ^ 2)) ∧
      Nat.card {g : @ReducedBivariateLPP (GaloisField 2 4) _ instF //
          @IsPermutationGroupPoly (GaloisField 2 4) _ instF c g ∧
          @LPPEquiv (GaloisField 2 4) _ instF c f g} = (4 * 2 ^ 2)! := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let instF : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
  have hcard : @Fintype.card (GaloisField 2 4) instF = 4 * 2 ^ 2 := by
    rw [← @Nat.card_eq_fintype_card _ instF, GaloisField.card 2 4 (by decide)]
    norm_num
  obtain ⟨c, e, f, rest⟩ := @hk3_witness_of (GaloisField 2 4) _ instF hcard
  exact ⟨instF, c, e, f, hcard, rest⟩

end FiniteFieldWitnesses

section ConjugacyProofCounterexample

/-- Canonical block generator `b` on `Fin (3 ^ 3)` (`p = 3`, `n = 3`, `r₂ = 2`) consisting of
three disjoint 9-cycles `(0..8)(9..17)(18..26)`. -/
def eH3CounterexampleB : Equiv.Perm (Fin (3 ^ 3)) :=
  canonicalBlockPerm 3 3 2 (by decide)

/-- Explicit permutation `a` on `Fin (3 ^ 3)` satisfying `a * b * a⁻¹ = b ^ 7`, `a ^ 3 = b ^ 3`,
and regularity of `⟨a, b⟩` with `b = eH3CounterexampleB`, while `a 16 = 22 ≠ 25`. -/
def eH3CounterexampleA : Equiv.Perm (Fin (3 ^ 3)) where
  toFun x :=
    ⟨if x.1 / 9 < 2 then (x.1 / 9 + 1) * 9 + (7 * (x.1 % 9)) % 9 else (7 * (x.1 % 9) + 3) % 9,
      by have hx := x.isLt; split_ifs <;> omega⟩
  invFun y :=
    ⟨if y.1 / 9 = 0 then 2 * 9 + (4 * (y.1 % 9) + 6) % 9
     else (y.1 / 9 - 1) * 9 + (4 * (y.1 % 9)) % 9,
      by have hy := y.isLt; split_ifs <;> omega⟩
  left_inv x := by
    change Fin.mk _ _ = x
    revert x
    decide
  right_inv y := by
    change Fin.mk _ _ = y
    revert y
    decide

private def eH3AFun (x : Fin (3 ^ 3)) : Fin (3 ^ 3) :=
  ⟨if x.1 / 9 < 2 then (x.1 / 9 + 1) * 9 + (7 * (x.1 % 9)) % 9 else (7 * (x.1 % 9) + 3) % 9,
    by have hx := x.isLt; split_ifs <;> omega⟩

private def eH3BFun (x : Fin (3 ^ 3)) : Fin (3 ^ 3) :=
  ⟨(x.1 / 9) * 9 + (x.1 % 9 + 1) % 9, by have hx := x.isLt; omega⟩

private lemma eH3CounterexampleA_eq_fun (x : Fin (3 ^ 3)) :
    eH3CounterexampleA x = eH3AFun x :=
  rfl

private lemma eH3CounterexampleB_val (x : Fin (3 ^ 3)) :
    (eH3CounterexampleB x).1 = (x.1 / 9) * 9 + (x.1 % 9 + 1) % 9 := by
  have hxlt := x.isLt
  have hdiv : x.1 / 9 < 3 := by omega
  have hmod : x.1 % 9 < 9 := Nat.mod_lt _ (by decide)
  have hx : x = ⟨x.1 / 9 * 9 + x.1 % 9,
      @block_lt_pow 3 3 2 (x.1 / 9) (x.1 % 9) (by decide) hdiv hmod⟩ := by
    ext; change x.1 = x.1 / 9 * 9 + x.1 % 9; omega
  conv_lhs => rw [eH3CounterexampleB, hx]
  exact canonicalBlockPerm_apply 3 3 2 (by decide) (by decide) hdiv hmod

private lemma eH3CounterexampleB_eq_fun (x : Fin (3 ^ 3)) :
    eH3CounterexampleB x = eH3BFun x :=
  Fin.ext (eH3CounterexampleB_val x)

private lemma eH3AFun_block (x : Fin (3 ^ 3)) : (eH3AFun x).1 / 9 = (x.1 / 9 + 1) % 3 := by
  revert x; decide

private lemma eH3CounterexampleA_pow_block (u : ℕ) (x : Fin (3 ^ 3)) :
    ((eH3CounterexampleA ^ u) x).1 / 9 = (x.1 / 9 + u) % 3 := by
  induction u with
  | zero =>
    simp only [pow_zero, Equiv.Perm.one_apply, add_zero]
    exact (Nat.mod_eq_of_lt (by have := x.isLt; omega)).symm
  | succ u ih =>
    rw [pow_succ' eH3CounterexampleA u, Equiv.Perm.mul_apply, eH3CounterexampleA_eq_fun,
      eH3AFun_block, ih, Nat.add_mod ((x.1 / 9 + u) % 3), Nat.mod_mod, ← Nat.add_mod, add_assoc]

private lemma eH3CounterexampleB_block (x : Fin (3 ^ 3)) :
    (eH3CounterexampleB x).1 / 9 = x.1 / 9 ∧
      (eH3CounterexampleB x).1 % 9 = (x.1 % 9 + 1) % 9 := by
  rw [eH3CounterexampleB_val]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide),
      Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), zero_add]
  · rw [Nat.mul_add_mod_self_right, Nat.mod_mod]

private lemma eH3CounterexampleB_pow_block (k : ℕ) (x : Fin (3 ^ 3)) :
    ((eH3CounterexampleB ^ k) x).1 / 9 = x.1 / 9 ∧
      ((eH3CounterexampleB ^ k) x).1 % 9 = (x.1 % 9 + k) % 9 := by
  induction k with
  | zero =>
    simp only [pow_zero, Equiv.Perm.one_apply, add_zero]
    exact ⟨trivial, (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))).symm⟩
  | succ k ih =>
    rw [pow_succ' eH3CounterexampleB k, Equiv.Perm.mul_apply]
    rcases eH3CounterexampleB_block ((eH3CounterexampleB ^ k) x) with ⟨hdiv, hmod⟩
    refine ⟨hdiv.trans ih.1, ?_⟩
    rw [hmod, ih.2, Nat.add_mod ((x.1 % 9 + k) % 9), Nat.mod_mod, ← Nat.add_mod, add_assoc]

private lemma eH3CounterexampleA_pow_eq_iter (k : ℕ) (z : Fin (3 ^ 3)) :
    (eH3CounterexampleA ^ k) z = (eH3AFun^[k]) z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ' eH3CounterexampleA k, Equiv.Perm.mul_apply, ih, eH3CounterexampleA_eq_fun,
      Function.iterate_succ_apply']

private lemma eH3CounterexampleB_pow_eq_iter (k : ℕ) (z : Fin (3 ^ 3)) :
    (eH3CounterexampleB ^ k) z = (eH3BFun^[k]) z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ' eH3CounterexampleB k, Equiv.Perm.mul_apply, ih, eH3CounterexampleB_eq_fun,
      Function.iterate_succ_apply']

private lemma eH3Counterexample_conj :
    eH3CounterexampleA * eH3CounterexampleB * eH3CounterexampleA⁻¹ = eH3CounterexampleB ^ 7 := by
  rw [mul_inv_eq_iff_eq_mul]
  refine Equiv.Perm.ext fun x ↦ ?_
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, eH3CounterexampleB_eq_fun,
    eH3CounterexampleA_eq_fun, eH3CounterexampleB_pow_eq_iter, eH3CounterexampleA_eq_fun]
  revert x
  decide

private lemma eH3Counterexample_pow_eq :
    eH3CounterexampleA ^ 3 = eH3CounterexampleB ^ 3 := by
  refine Equiv.Perm.ext fun x ↦ ?_
  rw [eH3CounterexampleA_pow_eq_iter, eH3CounterexampleB_pow_eq_iter]
  revert x
  decide

private lemma eH3Counterexample_b_pow_nine : eH3CounterexampleB ^ 9 = 1 := by
  have hord : orderOf eH3CounterexampleB = 3 ^ 2 :=
    orderOf_canonicalBlockPerm 3 3 2 (by decide) (by decide)
  rw [show (9 : ℕ) = orderOf eH3CounterexampleB from hord.symm]
  exact pow_orderOf_eq_one eH3CounterexampleB

private lemma eH3Counterexample_a_pow_nine : eH3CounterexampleA ^ 9 = 1 := by
  rw [show (9 : ℕ) = 3 * 3 from rfl, pow_mul eH3CounterexampleA, eH3Counterexample_pow_eq,
    ← pow_mul eH3CounterexampleB, eH3Counterexample_b_pow_nine]

private lemma eH3Counterexample_normalForm_inj :
    Function.Injective (fun p : Fin 9 × Fin 3 ↦
      eH3CounterexampleB ^ p.1.1 * eH3CounterexampleA ^ p.2.1) := by
  rintro ⟨k₁, u₁⟩ ⟨k₂, u₂⟩ h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin (3 ^ 3)) ↦ σ 0) h
  have hdiv : ((eH3CounterexampleB ^ k₁.1 * eH3CounterexampleA ^ u₁.1) 0).1 / 9 =
      ((eH3CounterexampleB ^ k₂.1 * eH3CounterexampleA ^ u₂.1) 0).1 / 9 :=
    congrArg (fun t : Fin (3 ^ 3) ↦ t.1 / 9) h0
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, (eH3CounterexampleB_pow_block _ _).1,
    (eH3CounterexampleB_pow_block _ _).1, eH3CounterexampleA_pow_block,
    eH3CounterexampleA_pow_block] at hdiv
  change (0 + u₁.1) % 3 = (0 + u₂.1) % 3 at hdiv
  rw [zero_add, zero_add, Nat.mod_eq_of_lt u₁.isLt, Nat.mod_eq_of_lt u₂.isLt] at hdiv
  have hu : u₁ = u₂ := Fin.ext hdiv
  subst hu
  have hmod := congrArg (fun t : Fin (3 ^ 3) ↦ t.1 % 9) (congrArg
    (fun σ : Equiv.Perm (Fin (3 ^ 3)) ↦ σ 0) (mul_right_cancel h))
  rw [(eH3CounterexampleB_pow_block _ _).2, (eH3CounterexampleB_pow_block _ _).2] at hmod
  change (0 + k₁.1) % 9 = (0 + k₂.1) % 9 at hmod
  rw [zero_add, zero_add, Nat.mod_eq_of_lt k₁.isLt, Nat.mod_eq_of_lt k₂.isLt] at hmod
  exact Prod.ext (Fin.ext hmod) rfl

private lemma mem_eH3Counterexample_closure_iff {g : Equiv.Perm (Fin (3 ^ 3))} :
    g ∈ Subgroup.closure ({eH3CounterexampleA, eH3CounterexampleB} :
      Set (Equiv.Perm (Fin (3 ^ 3)))) ↔
      ∃ (k : Fin 9) (u : Fin 3), g = eH3CounterexampleB ^ k.1 * eH3CounterexampleA ^ u.1 := by
  have ha_mul_b : ∀ j : ℕ, eH3CounterexampleA * eH3CounterexampleB ^ j =
      eH3CounterexampleB ^ (7 * j) * eH3CounterexampleA := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : eH3CounterexampleA * eH3CounterexampleB =
          eH3CounterexampleB ^ 7 * eH3CounterexampleA :=
        mul_inv_eq_iff_eq_mul.mp eH3Counterexample_conj
      calc eH3CounterexampleA * eH3CounterexampleB ^ (j + 1)
          = (eH3CounterexampleA * eH3CounterexampleB ^ j) * eH3CounterexampleB := by
              rw [pow_succ eH3CounterexampleB j, mul_assoc]
        _ = eH3CounterexampleB ^ (7 * j) * (eH3CounterexampleA * eH3CounterexampleB) := by
              rw [ih, mul_assoc]
        _ = eH3CounterexampleB ^ (7 * (j + 1)) * eH3CounterexampleA := by
              rw [h1, ← mul_assoc, ← pow_add eH3CounterexampleB, mul_add, mul_one]
  have hb_inv : eH3CounterexampleB⁻¹ = eH3CounterexampleB ^ 8 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ' eH3CounterexampleB 8]
    exact eH3Counterexample_b_pow_nine
  have ha_inv : eH3CounterexampleA⁻¹ = eH3CounterexampleA ^ 8 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ' eH3CounterexampleA 8]
    exact eH3Counterexample_a_pow_nine
  have hmod_b : ∀ k : ℕ, eH3CounterexampleB ^ k = eH3CounterexampleB ^ (k % 9) := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k 9, pow_add eH3CounterexampleB,
      pow_mul eH3CounterexampleB 9 (k / 9), eH3Counterexample_b_pow_nine, one_pow, one_mul]
  have hred : ∀ (k u : ℕ), ∃ (k' : Fin 9) (u' : Fin 3),
      eH3CounterexampleB ^ k * eH3CounterexampleA ^ u =
        eH3CounterexampleB ^ k'.1 * eH3CounterexampleA ^ u'.1 := fun k u ↦ by
    have hu : eH3CounterexampleA ^ u =
        eH3CounterexampleB ^ (3 * (u / 3)) * eH3CounterexampleA ^ (u % 3) := by
      conv_lhs => rw [← Nat.div_add_mod u 3, pow_add eH3CounterexampleA,
        pow_mul eH3CounterexampleA 3 (u / 3), eH3Counterexample_pow_eq,
        ← pow_mul eH3CounterexampleB]
    refine ⟨⟨(k + 3 * (u / 3)) % 9, Nat.mod_lt _ (by decide)⟩, ⟨u % 3, Nat.mod_lt _ (by decide)⟩,
      ?_⟩
    rw [hu, ← mul_assoc, ← pow_add eH3CounterexampleB, ← hmod_b (k + 3 * (u / 3))]
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction_left with
    | one => exact ⟨0, 0, by simp⟩
    | mul_left x hx y hy ih =>
      rcases ih with ⟨k, u, rfl⟩
      rcases hx with rfl | rfl
      · rw [← mul_assoc, ha_mul_b, mul_assoc, ← pow_succ' eH3CounterexampleA]
        exact hred (7 * k.1) (u.1 + 1)
      · rw [← mul_assoc, ← pow_succ' eH3CounterexampleB]
        exact hred (k.1 + 1) u.1
    | inv_mul_cancel x hx y hy ih =>
      rcases ih with ⟨k, u, rfl⟩
      rcases hx with rfl | rfl
      · obtain ⟨k', u', heq⟩ := hred (6 + 7 * (7 * k.1)) (2 + u.1)
        refine ⟨k', u', ?_⟩
        rw [ha_inv, show eH3CounterexampleA ^ 8 =
            eH3CounterexampleB ^ 6 * eH3CounterexampleA ^ 2 from by
          rw [show (8 : ℕ) = 3 * 2 + 2 from rfl, pow_add eH3CounterexampleA,
            pow_mul eH3CounterexampleA, eH3Counterexample_pow_eq, ← pow_mul eH3CounterexampleB]]
        calc eH3CounterexampleB ^ 6 * eH3CounterexampleA ^ 2 *
              (eH3CounterexampleB ^ k.1 * eH3CounterexampleA ^ u.1)
            = eH3CounterexampleB ^ 6 * (eH3CounterexampleA *
                (eH3CounterexampleA * eH3CounterexampleB ^ k.1)) * eH3CounterexampleA ^ u.1 := by
                  rw [sq eH3CounterexampleA]; simp only [mul_assoc]
          _ = eH3CounterexampleB ^ 6 * (eH3CounterexampleA *
                (eH3CounterexampleB ^ (7 * k.1) * eH3CounterexampleA)) *
                eH3CounterexampleA ^ u.1 := by rw [ha_mul_b]
          _ = eH3CounterexampleB ^ 6 * ((eH3CounterexampleA * eH3CounterexampleB ^ (7 * k.1)) *
                eH3CounterexampleA) * eH3CounterexampleA ^ u.1 := by simp only [mul_assoc]
          _ = eH3CounterexampleB ^ 6 * (eH3CounterexampleB ^ (7 * (7 * k.1)) *
                eH3CounterexampleA * eH3CounterexampleA) * eH3CounterexampleA ^ u.1 := by
                  rw [ha_mul_b]
          _ = eH3CounterexampleB ^ (6 + 7 * (7 * k.1)) * eH3CounterexampleA ^ (2 + u.1) := by
                  rw [pow_add eH3CounterexampleB, pow_add eH3CounterexampleA 2 u.1,
                    sq eH3CounterexampleA]; simp only [mul_assoc]
          _ = eH3CounterexampleB ^ k'.1 * eH3CounterexampleA ^ u'.1 := heq
      · rw [hb_inv, ← mul_assoc, ← pow_add eH3CounterexampleB]
        exact hred (8 + k.1) u.1
  · rintro ⟨k, u, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
      (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)

/-- Concrete `q = 27` (`p = 3`, `n = 3`, `r₁ = 2`, `r₂ = 2`, `r = 7`) witness showing that the
unscaled linear offset `(j_{u+1} + k) * r` fails for regular two-generator subgroups on
`Fin (3 ^ 3)` satisfying `9`-cycle action for `a`, `a * b * a⁻¹ = b ^ 7`, `a ^ 3 = b ^ 3`, and
regularity of `⟨a, b⟩` of order `27`. With `a 0 = 9` (`i₁ = 1, j₁ = 0`) and `a 9 = 18`
(`i₂ = 2, j₂ = 0`), evaluating at `u = 1, k = 1` gives `a 16 = 22 ≠ 25`, matching the
`r ^ 2`-scaled offset `2 * 9 + ((0 + 1 * 7) * 7) % 9 = 22`. -/
theorem eH3_erratum_counterexample_fin27 :
    let a := eH3CounterexampleA
    let b := eH3CounterexampleB
    (a ^ (3 ^ 2) = 1 ∧ ∀ k : ℕ, 0 < k → k < 3 ^ 2 → ∀ x : Fin (3 ^ 3), (a ^ k) x ≠ x) ∧
    a * b * a⁻¹ = b ^ 7 ∧
    a ^ (3 ^ (3 - 2)) = b ^ (3 ^ (3 - 2)) ∧
    Nat.Coprime 7 (orderOf b) ∧
    Nat.card (Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin (3 ^ 3))))) = 3 ^ 3 ∧
    (∀ g ∈ Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin (3 ^ 3)))),
      g ≠ 1 → ∀ x : Fin (3 ^ 3), g x ≠ x) ∧
    a ⟨0, by decide⟩ = ⟨1 * 9 + (0 * 7) % 9, by decide⟩ ∧
    a ⟨1 * 9 + (0 * 7) % 9, by decide⟩ = ⟨2 * 9 + (0 * 7) % 9, by decide⟩ ∧
    a ⟨1 * 9 + ((0 + 1) * 7) % 9, by decide⟩ ≠ ⟨2 * 9 + ((0 + 1) * 7) % 9, by decide⟩ ∧
    a ⟨1 * 9 + ((0 + 1) * 7) % 9, by decide⟩ =
      ⟨2 * 9 + ((0 + 1 * 7) * 7) % 9, by decide⟩ := by
  intro a b
  have hordB : orderOf b = 9 := orderOf_canonicalBlockPerm 3 3 2 (by decide) (by decide)
  have hcyc : a ^ (3 ^ 2) = 1 ∧
      ∀ k : ℕ, 0 < k → k < 3 ^ 2 → ∀ x : Fin (3 ^ 3), (a ^ k) x ≠ x := by
    refine ⟨eH3Counterexample_a_pow_nine, fun k hk0 hk9 x hfix ↦ ?_⟩
    have hdiv := congrArg (fun t : Fin (3 ^ 3) ↦ t.1 / 9) hfix
    rw [eH3CounterexampleA_pow_block] at hdiv
    have h3 : 3 ∣ k := by omega
    rcases Nat.eq_zero_or_pos (k / 3) with h0 | _
    · omega
    · have hk36 : k = 3 ∨ k = 6 := by omega
      rcases hk36 with rfl | rfl
      · have hmod := congrArg (fun t : Fin (3 ^ 3) ↦ t.1 % 9) hfix
        change ((a ^ 3) x).1 % 9 = x.1 % 9 at hmod
        rw [show a ^ 3 = b ^ 3 from eH3Counterexample_pow_eq,
          (eH3CounterexampleB_pow_block 3 x).2] at hmod
        omega
      · have hmod := congrArg (fun t : Fin (3 ^ 3) ↦ t.1 % 9) hfix
        change ((a ^ 6) x).1 % 9 = x.1 % 9 at hmod
        rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul a,
          show a ^ 3 = b ^ 3 from eH3Counterexample_pow_eq, ← pow_mul b,
          (eH3CounterexampleB_pow_block 6 x).2] at hmod
        omega
  have hcard :
      Nat.card (Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin (3 ^ 3))))) = 3 ^ 3 := by
    let psi : Fin 9 × Fin 3 →
        Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin (3 ^ 3)))) := fun p ↦
      ⟨b ^ p.1.1 * a ^ p.2.1, mem_eH3Counterexample_closure_iff.mpr ⟨p.1, p.2, rfl⟩⟩
    have hbij : Function.Bijective psi :=
      ⟨fun _ _ h ↦ eH3Counterexample_normalForm_inj (congrArg Subtype.val h),
       fun ⟨g, hg⟩ ↦ by
         obtain ⟨k, u, rfl⟩ := mem_eH3Counterexample_closure_iff.mp hg
         exact ⟨(k, u), rfl⟩⟩
    rw [← Nat.card_congr (Equiv.ofBijective psi hbij), Nat.card_prod,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]
    norm_num
  have hfree : ∀ g ∈ Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin (3 ^ 3)))),
      g ≠ 1 → ∀ x : Fin (3 ^ 3), g x ≠ x := by
    intro g hg hg1 x hfix
    obtain ⟨k, u, rfl⟩ := mem_eH3Counterexample_closure_iff.mp hg
    have hu0 : u = 0 := by
      have hdiv := congrArg (fun t : Fin (3 ^ 3) ↦ t.1 / 9) hfix
      rw [Equiv.Perm.mul_apply, (eH3CounterexampleB_pow_block _ _).1,
        eH3CounterexampleA_pow_block] at hdiv
      have hlt : x.1 / 9 < 3 := by have := x.isLt; omega
      exact Fin.ext (by omega)
    subst hu0
    have hk0 : k = 0 := by
      have hmod := congrArg (fun t : Fin (3 ^ 3) ↦ t.1 % 9) hfix
      simp only [Fin.val_zero, pow_zero, mul_one] at hmod
      rw [(eH3CounterexampleB_pow_block _ _).2] at hmod
      have hlt : x.1 % 9 < 9 := Nat.mod_lt _ (by decide)
      exact Fin.ext (by omega)
    apply hg1
    simp [hk0]
  have ha0 : a ⟨0, by decide⟩ = ⟨1 * 9 + (0 * 7) % 9, by decide⟩ := by
    change eH3AFun ⟨0, by decide⟩ = _; decide
  have ha9 : a ⟨1 * 9 + (0 * 7) % 9, by decide⟩ = ⟨2 * 9 + (0 * 7) % 9, by decide⟩ := by
    change eH3AFun ⟨1 * 9 + (0 * 7) % 9, by decide⟩ = _; decide
  have ha16_ne : a ⟨1 * 9 + ((0 + 1) * 7) % 9, by decide⟩ ≠
      ⟨2 * 9 + ((0 + 1) * 7) % 9, by decide⟩ := by
    change eH3AFun ⟨1 * 9 + ((0 + 1) * 7) % 9, by decide⟩ ≠ _; decide
  have ha16_eq : a ⟨1 * 9 + ((0 + 1) * 7) % 9, by decide⟩ =
      ⟨2 * 9 + ((0 + 1 * 7) * 7) % 9, by decide⟩ := by
    change eH3AFun ⟨1 * 9 + ((0 + 1) * 7) % 9, by decide⟩ = _; decide
  exact ⟨hcyc, eH3Counterexample_conj, eH3Counterexample_pow_eq,
    by rw [hordB]; decide, hcard, hfree, ha0, ha9, ha16_ne, ha16_eq⟩

end ConjugacyProofCounterexample

end Papers.arxiv_2608_28118
