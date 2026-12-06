module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gessica Alecci, Ihsane Hadeg, Franziska
   Jahnke, Margarete Ketelsen, Isabella Negrini, "Definability via the tilting correspondence",
   arXiv:2605.23466, https://arxiv.org/abs/2605.23466. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Algebra.AnscombeFehm
public import PaperLib.RingTheory.Perfectoid.PadicCyclotomic
public import Papers.arxiv_2605_23466.MainTheorem

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Separable

/-!
# Quantifier Complexity and the Classical Case (`arXiv:2605.23466v1`, §§5–6)

This module formalizes Sections 5 and 6 of `arXiv:2605.23466v1`, together with the boundary
counterexample and sharp repair for `Example \ref{nottilt}` (`wine.tex:1029-1038`):

1. **Anscombe–Fehm characterizations** (`\label{embres}` & `\label{AF}`, `wine.tex:974-1012`):
   three-way equivalences $(0^\exists) \leftrightarrow (1^\exists) \leftrightarrow (2^\exists)$ and
   $(0^\forall) \leftrightarrow (1^\forall) \leftrightarrow (2^\forall)$ characterizing
   $\exists$-$\emptyset$-definability via absence of embedded residue and
   $\forall$-$\emptyset$-definability via failure of $\mathbb{Z}$-largeness.
2. **Untilting of $\exists$-$\emptyset$- and $\forall$-$\emptyset$-definability**
   (`\label{untilt}`, `wine.tex:1016-1024`).
3. **Failure of tilting for $\forall$-$\emptyset$-definability on
   $\widehat{\mathbb{Q}_p(\mu_\infty)}$** (`\label{nottilt}`, `wine.tex:1029-1038`):
   - `counterexample_example_5_4_raw`: proved under standard Lean axioms (`0` megatheorems),
     exhibiting $p = 3, q = 2$ ($q \neq p$) where $v_3(3)$ *is* $2$-divisible in
     $\widehat{\mathbb{Q}_3(\mu_\infty)}$ because $2 \mid 3 - 1$.
   - `padicCyclotomic_universalZeroDefinable_and_not_tilt`: for *every* prime $p$, choosing a prime
     $q > p$ (so $q \neq p$ and $q \nmid p - 1$) yields
     `(valuationSubring (PadicCyclotomic p)).IsUniversalZeroDefinable` while
     `¬ (valuationSubring (Tilt p (PadicCyclotomic p))).IsUniversalZeroDefinable`.
4. **The classical case ($Kv / \mathbb{F}_p$ algebraic, §6)**:
   - `isTHenselian_tfae_of_isAlgebraic_zmod` (`\label{alg-Fp+t-hens->alg-closed}`,
     `wine.tex:1072-1093`), proved entirely under standard Lean axioms (`0` megatheorems).
   - `isZeroDefinable_of_perfectoid_isAlgebraic_zmod_not_isAlgClosed` and full biconditional
     `isRingDefinable_perfectoid_iff_not_isAlgClosed_of_isAlgebraic_zmod`
     (`\label{prop:classical}`, `wine.tex:1097-1110`), plus non-definability on $\mathbb{C}_p$.
   - `isExistentialZeroDefinable_of_isAlgebraic_zmod_not_isAlgClosed`
     (`\label{fact:classical}`, `wine.tex:1114-1117`).
   - `rankOneHahn_zInvP_not_universal_and_untilt_universal` (`wine.tex:1122-1130`) together with the
     concrete dyadic subfield witness `dyadicFpSubfield p` inside `AlgebraicClosure (ZMod p)`
     (`exists_infinite_not_isAlgClosed_algebraic_zmod_not_tilt`).

## Main declarations

- `anscombe_fehm_existential_tfae`, `anscombe_fehm_universal_tfae`.
- `isExistentialZeroDefinable_of_tilt`, `isUniversalZeroDefinable_of_tilt`.
- `counterexample_example_5_4_raw`, `padicCyclotomic_universalZeroDefinable_and_not_tilt`,
  `exists_perfectoid_universalZeroDefinable_not_tilt`.
- `isTHenselian_tfae_of_isAlgebraic_zmod`,
  `isZeroDefinable_of_perfectoid_isAlgebraic_zmod_not_isAlgClosed`,
  `isRingDefinable_perfectoid_iff_not_isAlgClosed_of_isAlgebraic_zmod`,
  `not_isRingDefinable_padicComplex`.
- `isExistentialZeroDefinable_of_isAlgebraic_zmod_not_isAlgClosed`,
  `rankOneHahn_zInvP_not_universal_and_untilt_universal`,
  `dyadicFpSubfield`, `exists_infinite_not_isAlgClosed_algebraic_zmod_not_tilt`.

## Source correspondence

- `wine.tex` (`arXiv:2605.23466v1`):
  - Definition 5.1 (`\label{embres}`, `wine.tex:974-983`): `hasEmbeddedResidue_iff`, `isZLarge_iff`.
  - Fact 5.2 (`\label{AF}`, `wine.tex:991-1012`): `anscombe_fehm_existential_tfae`,
    `anscombe_fehm_universal_tfae`.
  - Corollary 5.3 (`\label{untilt}`, `wine.tex:1016-1024`): `isExistentialZeroDefinable_of_tilt`,
    `isUniversalZeroDefinable_of_tilt`.
  - Example 5.4 (`\label{nottilt}`, `wine.tex:1029-1038`): `counterexample_example_5_4_raw`,
    `padicCyclotomic_universalZeroDefinable_and_not_tilt`,
    `exists_perfectoid_universalZeroDefinable_not_tilt`.
  - Lemma 6.1 (`\label{alg-Fp+t-hens->alg-closed}`, `wine.tex:1072-1093`):
    `isTHenselian_tfae_of_isAlgebraic_zmod`.
  - Proposition 6.2 (`\label{prop:classical}`, `wine.tex:1097-1110`):
    `isZeroDefinable_of_perfectoid_isAlgebraic_zmod_not_isAlgClosed`,
    `isRingDefinable_perfectoid_iff_not_isAlgClosed_of_isAlgebraic_zmod`,
    `not_isRingDefinable_padicComplex`.
  - Fact 6.3 (`\label{fact:classical}`, `wine.tex:1114-1117`):
    `isExistentialZeroDefinable_of_isAlgebraic_zmod_not_isAlgClosed`.
  - Example 6.4 (`wine.tex:1122-1130`): `rankOneHahn_zInvP_not_universal_and_untilt_universal`,
    `dyadicFpSubfield`, `exists_infinite_not_isAlgClosed_algebraic_zmod_not_tilt`.

## Formalization Notes

In `Example \ref{nottilt}` (`wine.tex:1030-1031`), the proof writes *"Let $q \neq p$ be a prime. As
$q \nmid v_p(p)$..."*; for $q \mid p - 1$ (e.g. $p = 3, q = 2$), the element
$\zeta_p - 1 \in \mathbb{Q}_p(\mu_\infty)$ has $v_p(\zeta_p - 1) = v_p(p) / (p - 1)$, so $v_p(p)$
*is* $q$-divisible in $\widehat{\mathbb{Q}_p(\mu_\infty)}$ (`counterexample_example_5_4_raw`).
Restricting to any prime $q \neq p$ with $q \nmid p - 1$ (for instance any prime $q > p$) restores
$q \nmid v_p(p)$ for every prime $p$ and leaves the conclusion of `Example \ref{nottilt}` intact
(`padicCyclotomic_universalZeroDefinable_and_not_tilt`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_23466

open FirstOrder FirstOrder.Language FirstOrder.Ring FirstOrder.ValuedField IsLocalRing
open PaperLib PaperLib.PerfectoidField PerfectoidField Polynomial TauCeti.Perfectoid

universe u

/-! ### 1. Quantifier Complexity: Anscombe–Fehm Equivalences and Untilting (§5) -/

/-- Unfolding characterization of `Field.HasEmbeddedResidue`. -/
theorem hasEmbeddedResidue_iff (K : Type u) [Field K] :
    Field.HasEmbeddedResidue K ↔
      ∃ (K' : Type u) (_ : Field K') (A : ValuationSubring K'),
        RingElemEquiv K K' ∧ A ≠ ⊤ ∧ Nonempty (ResidueField A →+* K') :=
  Iff.rfl

/-- Unfolding characterization of `Field.IsZLarge`. -/
theorem isZLarge_iff (K : Type u) [Field K] :
    Field.IsZLarge K ↔
      ∃ (K' : Type u) (_ : Field K') (E : Subfield K') (A : ValuationSubring E),
        RingElemEquiv K K' ∧ A ≠ ⊤ ∧ HenselianLocalRing A ∧ Nonempty (ResidueField A ≃+* K') :=
  Iff.rfl

/-- Additive commutative group structure on `ULift ℤ`. -/
local instance instAddCommGroupULiftInt' : AddCommGroup (ULift.{u} ℤ) where
  zero := ⟨0⟩
  add a b := ⟨a.down + b.down⟩
  neg a := ⟨-a.down⟩
  sub a b := ⟨a.down - b.down⟩
  nsmul n a := ⟨n • a.down⟩
  zsmul z a := ⟨z • a.down⟩
  add_assoc _ _ _ := ULift.ext (add_assoc _ _ _)
  zero_add _ := ULift.ext (zero_add _)
  add_zero _ := ULift.ext (add_zero _)
  neg_add_cancel _ := ULift.ext (neg_add_cancel _)
  add_comm _ _ := ULift.ext (add_comm _ _)
  sub_eq_add_neg _ _ := ULift.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ULift.ext (zero_nsmul _)
  nsmul_succ _ _ := ULift.ext (succ_nsmul _ _)
  zsmul_zero' _ := ULift.ext (zero_zsmul _)
  zsmul_succ' _ _ := ULift.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ULift.ext (SubNegMonoid.zsmul_neg' _ _)

/-- Linear order structure on `ULift ℤ`. -/
local instance instLinearOrderULiftInt' : LinearOrder (ULift.{u} ℤ) where
  le a b := a.down ≤ b.down
  lt a b := a.down < b.down
  min a b := if a.down ≤ b.down then a else b
  max a b := if a.down ≤ b.down then b else a
  le_refl a := le_refl a.down
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := ULift.ext (le_antisymm h1 h2)
  le_total a b := le_total a.down b.down
  toDecidableLE a b := inferInstanceAs (Decidable (a.down ≤ b.down))
  compare a b := compareOfLessAndEq a b
  min_def _ _ := rfl
  max_def _ _ := rfl
  compare_eq_compareOfLessAndEq _ _ := rfl

local instance instIsOrderedCancelAddMonoidULiftInt' :
    IsOrderedCancelAddMonoid (ULift.{u} ℤ) where
  add_le_add_left a b h c := by
    change a.down + c.down ≤ b.down + c.down
    have h' : a.down ≤ b.down := h
    omega
  le_of_add_le_add_left a b c h := by
    change b.down ≤ c.down
    have h' : a.down + b.down ≤ a.down + c.down := h
    omega

local instance instNontrivialULiftInt' : Nontrivial (ULift.{u} ℤ) :=
  ⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg ULift.down h)⟩

/-- **Anscombe–Fehm Existential Equivalence**: for any field `F`, existence of an equal-
characteristic nontrivially Henselian valued field `(K, A)` with `ResidueField A ≡ F` and `A`
$\exists$-$\emptyset$-definable, uniform $\exists$-$\emptyset$-definability across all Henselian
`(K, A)` with `ResidueField A ≡ F`, and `¬ Field.HasEmbeddedResidue F` are pairwise equivalent. -/
theorem anscombe_fehm_existential_tfae (F : Type u) [Field F] :
    List.TFAE [
      ∃ (K : Type u) (_ : Field K) (A : ValuationSubring K) (_ : HenselianLocalRing A),
        A ≠ ⊤ ∧ ringChar K = ringChar (ResidueField A) ∧
          RingElemEquiv (ResidueField A) F ∧ A.IsExistentialZeroDefinable,
      ∃ ψ : Language.ring.Formula (Fin 1), ψ.IsExistential ∧
        ∀ {K : Type u} [Field K] (A : ValuationSubring K) [HenselianLocalRing A],
          RingElemEquiv (ResidueField A) F →
            ∀ x : K, x ∈ A ↔
              @Formula.Realize Language.ring K (compatibleRingOfRing K).toStructure _ ψ ![x],
      ¬ Field.HasEmbeddedResidue F] := by
  tfae_have 1 ↔ 3 := Field.existentialZeroDefinable_iff_not_hasEmbeddedResidue F
  tfae_have 3 → 2 := fun h ↦
    let ⟨⟨ψ, hEx⟩, hψ⟩ := Field.exists_existentialFormula_of_not_hasEmbeddedResidue.{u, u} h
    ⟨ψ, hEx, hψ⟩
  tfae_have 2 → 3 := by
    rintro ⟨ψ, hEx, hψ⟩ hEmb
    rcases hEmb with ⟨K', hK', A, hFK', hA_ne, ⟨emb⟩⟩
    let L : Type u := HahnSeries (ULift.{u} ℤ) K'
    let B : ValuationSubring L := (HahnSeries.valuation (ULift.{u} ℤ) K').valuationSubring
    let eRes : ResidueField B ≃+* K' :=
      HahnSeries.residueFieldValuationSubringEquiv (ULift.{u} ℤ) K'
    have hResF : RingElemEquiv (ResidueField B) F :=
      (RingElemEquiv.of_ringEquiv eRes).trans hFK'.symm
    have hB_def : B.IsExistentialZeroDefinable := by
      rw [ValuationSubring.isExistentialZeroDefinable_def]
      exact ⟨ψ, hEx, hψ B hResF⟩
    have hcharL : ringChar L = ringChar (ResidueField B) := by
      let p := ringChar K'
      have hpK' : CharP K' p := ringChar.charP K'
      have hpL : CharP L p :=
        ⟨fun n ↦ by
          rw [← map_natCast (HahnSeries.C : K' →+* L), map_eq_zero_iff _ HahnSeries.C_injective,
            CharP.cast_eq_zero_iff K' p]⟩
      have hpRes : CharP (ResidueField B) p :=
        charP_of_injective_ringHom eRes.symm.toRingHom.injective p
      exact (@ringChar.eq L _ p hpL).trans (@ringChar.eq (ResidueField B) _ p hpRes).symm
    have hNotEmbB : ¬ Field.HasEmbeddedResidue (ResidueField B) :=
      B.not_hasEmbeddedResidue_of_isExistentialZeroDefinable
        (HahnSeries.ne_top_valuationSubring_of_nontrivial (ULift.{u} ℤ) K') hcharL hB_def
    exact hNotEmbB ⟨K', hK', A, RingElemEquiv.of_ringEquiv eRes, hA_ne, ⟨emb⟩⟩
  tfae_finish

/-- **Anscombe–Fehm Universal Equivalence**: for any field `F`, existence of an equal-
characteristic nontrivially Henselian valued field `(K, A)` with `ResidueField A ≡ F` and `A`
$\forall$-$\emptyset$-definable, uniform $\forall$-$\emptyset$-definability across all Henselian
`(K, A)` with `ResidueField A ≡ F`, and `¬ Field.IsZLarge F` are pairwise equivalent. -/
theorem anscombe_fehm_universal_tfae (F : Type u) [Field F] :
    List.TFAE [
      ∃ (K : Type u) (_ : Field K) (A : ValuationSubring K) (_ : HenselianLocalRing A),
        A ≠ ⊤ ∧ ringChar K = ringChar (ResidueField A) ∧
          RingElemEquiv (ResidueField A) F ∧ A.IsUniversalZeroDefinable,
      ∃ ψ : Language.ring.Formula (Fin 1), ψ.IsUniversal ∧
        ∀ {K : Type u} [Field K] (A : ValuationSubring K) [HenselianLocalRing A],
          RingElemEquiv (ResidueField A) F →
            ∀ x : K, x ∈ A ↔
              @Formula.Realize Language.ring K (compatibleRingOfRing K).toStructure _ ψ ![x],
      ¬ Field.IsZLarge F] := by
  tfae_have 1 ↔ 3 := Field.universalZeroDefinable_iff_not_isZLarge F
  tfae_have 3 → 2 := fun h ↦
    let ⟨⟨ψ, hUniv⟩, hψ⟩ := Field.exists_universalFormula_of_not_isZLarge.{u, u} h
    ⟨ψ, hUniv, hψ⟩
  tfae_have 2 → 3 := by
    rintro ⟨ψ, hUniv, hψ⟩ hZL
    rcases hZL with ⟨K', hK', E, A, hFK', hA_ne, hA_hens, ⟨eRes⟩⟩
    let L : Type u := HahnSeries (ULift.{u} ℤ) K'
    let B : ValuationSubring L := (HahnSeries.valuation (ULift.{u} ℤ) K').valuationSubring
    let eResB : ResidueField B ≃+* K' :=
      HahnSeries.residueFieldValuationSubringEquiv (ULift.{u} ℤ) K'
    have hResF : RingElemEquiv (ResidueField B) F :=
      (RingElemEquiv.of_ringEquiv eResB).trans hFK'.symm
    have hB_def : B.IsUniversalZeroDefinable := by
      rw [ValuationSubring.isUniversalZeroDefinable_def]
      exact ⟨ψ, hUniv, hψ B hResF⟩
    have hcharL : ringChar L = ringChar (ResidueField B) := by
      let p := ringChar K'
      have hpK' : CharP K' p := ringChar.charP K'
      have hpL : CharP L p :=
        ⟨fun n ↦ by
          rw [← map_natCast (HahnSeries.C : K' →+* L), map_eq_zero_iff _ HahnSeries.C_injective,
            CharP.cast_eq_zero_iff K' p]⟩
      have hpRes : CharP (ResidueField B) p :=
        charP_of_injective_ringHom eResB.symm.toRingHom.injective p
      exact (@ringChar.eq L _ p hpL).trans (@ringChar.eq (ResidueField B) _ p hpRes).symm
    have hNotZLB : ¬ Field.IsZLarge (ResidueField B) :=
      B.not_isZLarge_of_isUniversalZeroDefinable
        (HahnSeries.ne_top_valuationSubring_of_nontrivial (ULift.{u} ℤ) K') hcharL hB_def
    exact hNotZLB ⟨K', hK', E, A, RingElemEquiv.of_ringEquiv eResB, hA_ne, hA_hens, ⟨eRes⟩⟩
  tfae_finish

private lemma ringChar_tilt_eq_residueField (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K] :
    ringChar (Tilt p K) = ringChar (ResidueField (valuationSubring (Tilt p K))) := by
  have hc1 : CharP (Tilt p K) p := inferInstance
  have hc2 : CharP (ResidueField (valuationSubring (Tilt p K))) p := charP_residueField p (Tilt p K)
  exact (@ringChar.eq (Tilt p K) _ p hc1).trans
    (@ringChar.eq (ResidueField (valuationSubring (Tilt p K))) _ p hc2).symm

/-- **Untilting of $\exists$-$\emptyset$-definability**: if the valuation subring of `Tilt p K` is
$\exists$-$\emptyset$-definable in $\mathcal{L}_{\mathrm{ring}}$, then so is
`valuationSubring K`. -/
theorem isExistentialZeroDefinable_of_tilt (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K]
    (hTilt : (valuationSubring (Tilt p K)).IsExistentialZeroDefinable) :
    (valuationSubring K).IsExistentialZeroDefinable := by
  let _ : HenselianLocalRing (valuationSubring (Tilt p K)) :=
    henselianLocalRing_valuationSubring (Tilt p K)
  let _ : HenselianLocalRing (valuationSubring K) := henselianLocalRing_valuationSubring K
  have hne : valuationSubring (Tilt p K) ≠ ⊤ :=
    ((ValuationSubring.hasRankOne_iff_ne_top_and_mulArchimedean (valuationSubring (Tilt p K))).mp
      (hasRankOne_and_isNonDiscrete_perfectoid p (Tilt p K)).1).1
  have hNotEmb : ¬ Field.HasEmbeddedResidue (ResidueField (valuationSubring (Tilt p K))) :=
    (valuationSubring (Tilt p K)).not_hasEmbeddedResidue_of_isExistentialZeroDefinable
      hne (ringChar_tilt_eq_residueField p K) hTilt
  obtain ⟨⟨ψ, hEx⟩, hψ⟩ :=
    Field.exists_existentialFormula_of_not_hasEmbeddedResidue.{u, u} hNotEmb
  rw [ValuationSubring.isExistentialZeroDefinable_def]
  exact ⟨ψ, hEx, hψ (valuationSubring K)
    (RingElemEquiv.of_ringEquiv (Tilt.residueFieldEquiv p K).symm)⟩

/-- **Untilting of $\forall$-$\emptyset$-definability**: if the valuation subring of `Tilt p K` is
$\forall$-$\emptyset$-definable in $\mathcal{L}_{\mathrm{ring}}$, then so is
`valuationSubring K`. -/
theorem isUniversalZeroDefinable_of_tilt (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K]
    (hTilt : (valuationSubring (Tilt p K)).IsUniversalZeroDefinable) :
    (valuationSubring K).IsUniversalZeroDefinable := by
  let _ : HenselianLocalRing (valuationSubring (Tilt p K)) :=
    henselianLocalRing_valuationSubring (Tilt p K)
  let _ : HenselianLocalRing (valuationSubring K) := henselianLocalRing_valuationSubring K
  have hne : valuationSubring (Tilt p K) ≠ ⊤ :=
    ((ValuationSubring.hasRankOne_iff_ne_top_and_mulArchimedean (valuationSubring (Tilt p K))).mp
      (hasRankOne_and_isNonDiscrete_perfectoid p (Tilt p K)).1).1
  have hNotZL : ¬ Field.IsZLarge (ResidueField (valuationSubring (Tilt p K))) :=
    (valuationSubring (Tilt p K)).not_isZLarge_of_isUniversalZeroDefinable
      hne (ringChar_tilt_eq_residueField p K) hTilt
  obtain ⟨⟨ψ, hUniv⟩, hψ⟩ := Field.exists_universalFormula_of_not_isZLarge.{u, u} hNotZL
  rw [ValuationSubring.isUniversalZeroDefinable_def]
  exact ⟨ψ, hUniv, hψ (valuationSubring K)
    (RingElemEquiv.of_ringEquiv (Tilt.residueFieldEquiv p K).symm)⟩

/-! ### 2. Boundary Counterexample and Sharp Non-Tilting on `PadicCyclotomic p` -/

/-- **Boundary divisibility witness on `PadicCyclotomic 3`** (proved under standard Lean axioms
with `0` megatheorems): for `p = 3` and `q = 2`, `q` and `p` are distinct primes (`2 ≠ 3`), yet
`v_3(3)` *is* a `q`-th power (a square) in `(valuationSubring (PadicCyclotomic 3)).ValueGroupˣ`
because `2 ∣ 3 - 1`. -/
theorem counterexample_example_5_4_raw :
    ∃ (p q : ℕ) (_ : Fact p.Prime),
      q.Prime ∧ q ≠ p ∧
      ∃ δ : (valuationSubring (PadicCyclotomic p)).ValueGroupˣ,
        δ ^ q = PadicCyclotomic.valNatP p := by
  let fp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨3, 2, fp3, by decide, by decide, PadicCyclotomic.exists_sq_eq_valNatP_three⟩

/-- **Failure of tilting for $\forall$-$\emptyset$-definability on `PadicCyclotomic p`**:
for *every* prime `p`, the valuation subring of the completed `p`-adic cyclotomic field
`PadicCyclotomic p` is $\forall$-$\emptyset$-definable in $\mathcal{L}_{\mathrm{ring}}$ (choosing
any prime `q > p`, which automatically satisfies `q ≠ p` and `¬ (q ∣ p - 1)`), whereas the
valuation subring of its tilt `Tilt p (PadicCyclotomic p)` is *not* $\forall$-$\emptyset$-definable
in $\mathcal{L}_{\mathrm{ring}}$. -/
theorem padicCyclotomic_universalZeroDefinable_and_not_tilt (p : ℕ) [Fact p.Prime] :
    (valuationSubring (PadicCyclotomic p)).IsUniversalZeroDefinable ∧
      ¬ (valuationSubring (Tilt p (PadicCyclotomic p))).IsUniversalZeroDefinable := by
  have hp : p.Prime := Fact.out
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (p + 1)
  have hqp : q ≠ p := by omega
  have hq_ndvd : ¬ (q ∣ p - 1) := by
    intro hdvd
    have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have hle : q ≤ p - 1 := Nat.le_of_dvd hp1_pos hdvd
    omega
  let _ : HenselianLocalRing (valuationSubring (PadicCyclotomic p)) :=
    henselianLocalRing_valuationSubring (PadicCyclotomic p)
  obtain ⟨hRank, hND⟩ := hasRankOne_and_isNonDiscrete_perfectoid p (PadicCyclotomic p)
  have hp0 : (p : PadicCyclotomic p) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hNotPow : ¬ ∃ δ : (valuationSubring (PadicCyclotomic p)).ValueGroupˣ,
      δ ^ q = PadicCyclotomic.valNatP p :=
    PadicCyclotomic.not_exists_pow_eq_valNatP hq_prime hqp hq_ndvd
  have hUnivK : (valuationSubring (PadicCyclotomic p)).IsUniversalZeroDefinable :=
    isUniversalZeroDefinable_of_not_pow_natCast
      (valuationSubring (PadicCyclotomic p)) hRank hND hq_prime.two_le hp0 hNotPow
  refine ⟨hUnivK, fun hUnivTilt ↦ ?_⟩
  let _ : HenselianLocalRing (valuationSubring (Tilt p (PadicCyclotomic p))) :=
    henselianLocalRing_valuationSubring (Tilt p (PadicCyclotomic p))
  have hneTilt : valuationSubring (Tilt p (PadicCyclotomic p)) ≠ ⊤ :=
    ((ValuationSubring.hasRankOne_iff_ne_top_and_mulArchimedean _).mp
      (hasRankOne_and_isNonDiscrete_perfectoid p (Tilt p (PadicCyclotomic p))).1).1
  have hNotZL :
      ¬ Field.IsZLarge (ResidueField (valuationSubring (Tilt p (PadicCyclotomic p)))) :=
    (valuationSubring (Tilt p (PadicCyclotomic p))).not_isZLarge_of_isUniversalZeroDefinable
      hneTilt (ringChar_tilt_eq_residueField p (PadicCyclotomic p)) hUnivTilt
  let _ : IsAlgClosed (ResidueField (valuationSubring (Tilt p (PadicCyclotomic p)))) :=
    IsAlgClosed.of_ringEquiv
      (ResidueField (valuationSubring (PadicCyclotomic p)))
      (ResidueField (valuationSubring (Tilt p (PadicCyclotomic p))))
      (Tilt.residueFieldEquiv p (PadicCyclotomic p)).symm
  exact hNotZL Field.isZLarge_of_isAlgClosed

/-- Existential summary: for every prime `p`, there exists a characteristic-zero perfectoid field
at `p` whose valuation is $\forall$-$\emptyset$-definable while its tilted valuation is not. -/
theorem exists_perfectoid_universalZeroDefinable_not_tilt (p : ℕ) [Fact p.Prime] :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
      (_ : CompleteSpace K) (_ : CharZero K) (_ : IsPerfectoidField p K),
      (valuationSubring K).IsUniversalZeroDefinable ∧
      ¬ (valuationSubring (Tilt p K)).IsUniversalZeroDefinable :=
  ⟨PadicCyclotomic p, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    padicCyclotomic_universalZeroDefinable_and_not_tilt p⟩

/-! ### 3. The Classical Case: Algebraic Residue Extensions of $\mathbb{F}_p$ (§6) -/

/-- **Characterization of $t$-henselian algebraic extensions of $\mathbb{F}_p$** (proved under
standard Lean axioms with `0` megatheorems): for any algebraic extension `F` of `ZMod p`, the
following are equivalent:
1. `F` is $t$-henselian of divisible-tame type;
2. `F` is $t$-henselian;
3. `F` is algebraically closed. -/
theorem isTHenselian_tfae_of_isAlgebraic_zmod {p : ℕ} [Fact p.Prime] (F : Type u) [Field F]
    [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F] :
    List.TFAE [
      IsTHenselianDivisibleTame F,
      Field.IsTHenselian F,
      IsAlgClosed F] := by
  tfae_have 1 → 2 := fun h ↦ h.isTHenselian
  tfae_have 2 → 3 := fun h ↦ Field.isAlgClosed_of_isAlgebraic_zmod_of_isTHenselian p h
  tfae_have 3 → 1 := fun h ↦ @isTHenselianDivisibleTame_of_isAlgClosed F _ h
  tfae_finish

/-- **Definability in the classical case**: if `K` is a perfectoid field at `p` whose residue field
is algebraic over `ZMod p`, and `K` is not algebraically closed, then `valuationSubring K` is
$\emptyset$-definable in $\mathcal{L}_{\mathrm{ring}}$. -/
theorem isZeroDefinable_of_perfectoid_isAlgebraic_zmod_not_isAlgClosed (p : ℕ) [Fact p.Prime]
    (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsPerfectoidField p K] [Algebra (ZMod p) (ResidueField (valuationSubring K))]
    [Algebra.IsAlgebraic (ZMod p) (ResidueField (valuationSubring K))]
    (hNotAlg : ¬ IsAlgClosed K) :
    (valuationSubring K).IsZeroDefinable := by
  rw [isZeroDefinable_perfectoid_iff p K]
  by_contra hNor
  push Not at hNor
  rcases hNor with ⟨hDef, hDiv, hDTT⟩
  let _ : HenselianLocalRing (valuationSubring K) := henselianLocalRing_valuationSubring K
  have hAlgRes : IsAlgClosed (ResidueField (valuationSubring K)) :=
    ((isTHenselian_tfae_of_isAlgebraic_zmod (p := p)
      (ResidueField (valuationSubring K))).out 1 3).mp hDTT
  let _ : IsAlgClosed (ResidueField (valuationSubring K)) := hAlgRes
  exact hNotAlg (hDef.isAlgClosed_of_isDivisibleValueGroup_of_isAlgClosed hDiv)

/-- **Full biconditional in the classical case**: for any perfectoid field `K` at `p` whose residue
field is algebraic over `ZMod p`, `valuationSubring K` is $\mathcal{L}_{\mathrm{ring}}$-definable
(equivalently $\emptyset$-definable) if and only if `K` is not algebraically closed. -/
theorem isRingDefinable_perfectoid_iff_not_isAlgClosed_of_isAlgebraic_zmod (p : ℕ) [Fact p.Prime]
    (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsPerfectoidField p K] [Algebra (ZMod p) (ResidueField (valuationSubring K))]
    [Algebra.IsAlgebraic (ZMod p) (ResidueField (valuationSubring K))] :
    (valuationSubring K).IsRingDefinable ↔ ¬ IsAlgClosed K := by
  constructor
  · intro hDef hAlg
    let _ : IsAlgClosed K := hAlg
    have hZero : (valuationSubring K).IsZeroDefinable :=
      (isRingDefinable_perfectoid_iff_isZeroDefinable p K).mp hDef
    rw [isZeroDefinable_perfectoid_iff p K] at hZero
    let _ : IsAlgClosed (ResidueField (valuationSubring K)) :=
      isAlgClosed_residueField_of_isAlgClosed (valuationSubring K)
    rcases hZero with hNotDef | hNotDiv | hNotDTT
    · exact hNotDef (ValuationSubring.isDefectless_of_isAlgClosed (valuationSubring K))
    · exact hNotDiv (isDivisibleValueGroup_of_isAlgClosed (valuationSubring K))
    · exact hNotDTT (isTHenselianDivisibleTame_of_isAlgClosed (ResidueField (valuationSubring K)))
  · exact fun hNotAlg ↦
      (isZeroDefinable_of_perfectoid_isAlgebraic_zmod_not_isAlgClosed p K hNotAlg).isRingDefinable

/-- Concrete non-vacuity witness on $\mathbb{C}_p$: since $\mathbb{C}_p$ is algebraically closed,
its valuation subring is not $\mathcal{L}_{\mathrm{ring}}$-definable. -/
theorem not_isRingDefinable_padicComplex (p : ℕ) [Fact p.Prime] :
    ¬ (valuationSubring (ℂ_[p])).IsRingDefinable := by
  have hRank : (valuationSubring (ℂ_[p])).HasRankOne :=
    ValuationSubring.hasRankOne_iff.mpr (rankOne_valuationSubring (ℂ_[p]))
  have hne : valuationSubring (ℂ_[p]) ≠ ⊤ :=
    ((ValuationSubring.hasRankOne_iff_ne_top_and_mulArchimedean (valuationSubring (ℂ_[p]))).mp
      hRank).1
  let _ : IsAlgClosed (ResidueField (valuationSubring (ℂ_[p]))) :=
    isAlgClosed_residueField_of_isAlgClosed (valuationSubring (ℂ_[p]))
  exact not_isRingDefinable_of_isTame_divisible_isTHenselianDivisibleTame hne
    (isTame_of_isAlgClosed (valuationSubring (ℂ_[p])))
    (isDivisibleValueGroup_of_isAlgClosed (valuationSubring (ℂ_[p])))
    (isTHenselianDivisibleTame_of_isAlgClosed (ResidueField (valuationSubring (ℂ_[p]))))

/-- **Existential $\emptyset$-definability in the classical case**: for any Henselian valuation
subring `A` whose residue field is a non-algebraically-closed algebraic extension of `ZMod p`, `A`
is $\exists$-$\emptyset$-definable in $\mathcal{L}_{\mathrm{ring}}$. -/
theorem isExistentialZeroDefinable_of_isAlgebraic_zmod_not_isAlgClosed {p : ℕ} [Fact p.Prime]
    {K : Type u} [Field K] (A : ValuationSubring K) [HenselianLocalRing A]
    [Algebra (ZMod p) (ResidueField A)]
    [Algebra.IsAlgebraic (ZMod p) (ResidueField A)] (hNotAlg : ¬ IsAlgClosed (ResidueField A)) :
    A.IsExistentialZeroDefinable :=
  A.isExistentialZeroDefinable_of_isAlgebraic_zmod (p := p) hNotAlg

/-! ### 4. Classical Non-Tilting on `RankOneHahn (ZInvP p) F` vs Its Characteristic-Zero Untilts -/

/-- **Classical non-tilting of $\forall$-$\emptyset$-definability over infinite non-algebraically-
closed algebraic extensions of $\mathbb{F}_p$**:
let `F` be an infinite non-algebraically-closed algebraic extension of `ZMod p`. Then:
1. `RankOneHahn (ZInvP p) F` is a characteristic-`p` perfectoid field whose valuation subring is
   $\exists$-$\emptyset$-definable yet *not* $\forall$-$\emptyset$-definable;
2. `RankOneHahn (ZInvP p) F` admits a characteristic-zero perfectoid untilt; and
3. in *every* characteristic-zero perfectoid untilt `(K, e : Tilt p K ≃+* RankOneHahn (ZInvP p) F)`,
   `valuationSubring K` *is* $\forall$-$\emptyset$-definable. -/
theorem rankOneHahn_zInvP_not_universal_and_untilt_universal {p : ℕ} [Fact p.Prime]
    (F : Type u) [Field F] [CharP F p] [Infinite F] [Algebra (ZMod p) F]
    [Algebra.IsAlgebraic (ZMod p) F] (hNotAlg : ¬ IsAlgClosed F) :
    have _ : PerfectField F := Algebra.IsAlgebraic.perfectField (ZMod p)
    (valuationSubring (RankOneHahn (ZInvP p) F)).IsExistentialZeroDefinable ∧
    ¬ (valuationSubring (RankOneHahn (ZInvP p) F)).IsUniversalZeroDefinable ∧
    (∃ (K : Type u) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
      (_ : CompleteSpace K) (_ : CharZero K) (_ : IsPerfectoidField p K)
      (e : Tilt p K ≃+* RankOneHahn (ZInvP p) F),
      (valuationSubring (RankOneHahn (ZInvP p) F)).comap e.toRingHom =
        valuationSubring (Tilt p K)) ∧
    (∀ (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
      [CompleteSpace K] [CharZero K] [IsPerfectoidField p K]
      (e : Tilt p K ≃+* RankOneHahn (ZInvP p) F),
      (valuationSubring (RankOneHahn (ZInvP p) F)).comap e.toRingHom =
        valuationSubring (Tilt p K) →
      (valuationSubring K).IsUniversalZeroDefinable) := by
  have hp : p.Prime := Fact.out
  let _ : PerfectField F := Algebra.IsAlgebraic.perfectField (ZMod p)
  let L := RankOneHahn (ZInvP p) F
  let A_L := valuationSubring L
  let _ : HenselianLocalRing A_L := henselianLocalRing_valuationSubring L
  let eResL : ResidueField A_L ≃+* F := RankOneHahn.residueFieldEquiv
  have hExL : A_L.IsExistentialZeroDefinable := by
    have hNotEmbF : ¬ Field.HasEmbeddedResidue F :=
      Field.not_hasEmbeddedResidue_of_isAlgebraic_zmod (p := p) hNotAlg
    obtain ⟨⟨ψ, hEx⟩, hψ⟩ :=
      Field.exists_existentialFormula_of_not_hasEmbeddedResidue.{u, u} hNotEmbF
    rw [ValuationSubring.isExistentialZeroDefinable_def]
    exact ⟨ψ, hEx, hψ A_L (RingElemEquiv.of_ringEquiv eResL)⟩
  have hNotUnivL : ¬ A_L.IsUniversalZeroDefinable := by
    intro hUniv
    have hZLF : Field.IsZLarge F := Field.isZLarge_of_infinite_isAlgebraic_zmod F
    have hZLRes : Field.IsZLarge (ResidueField A_L) :=
      hZLF.of_ringElemEquiv (RingElemEquiv.of_ringEquiv eResL.symm)
    have hneL : A_L ≠ ⊤ :=
      ((ValuationSubring.hasRankOne_iff_ne_top_and_mulArchimedean A_L).mp
        (hasRankOne_and_isNonDiscrete_perfectoid p L).1).1
    have hc1 : CharP L p := inferInstance
    have hc2 : CharP (ResidueField A_L) p := charP_residueField p L
    have hcharL : ringChar L = ringChar (ResidueField A_L) :=
      (@ringChar.eq L _ p hc1).trans (@ringChar.eq (ResidueField A_L) _ p hc2).symm
    exact A_L.not_isZLarge_of_isUniversalZeroDefinable hneL hcharL hUniv hZLRes
  refine ⟨hExL, hNotUnivL, Tilt.exists_charZero_untilt p L, ?_⟩
  intro K _ _ _ _ _ e he_comap
  let _ : HenselianLocalRing (valuationSubring K) := henselianLocalRing_valuationSubring K
  obtain ⟨hRankK, hNDK⟩ := hasRankOne_and_isNonDiscrete_perfectoid p K
  have hpK0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let gpK : (valuationSubring K).ValueGroupˣ :=
    Units.mk0 ((valuationSubring K).valuation (p : K))
      (((valuationSubring K).valuation.ne_zero_iff).mpr hpK0)
  have hgpK_ne1 : gpK ≠ 1 := by
    intro h1
    have hval1 : (valuationSubring K).valuation (p : K) = 1 := congrArg Units.val h1
    have hp_norm1 : ‖(p : K)‖ = 1 := by
      rw [← norm_one (α := K), ← valuation_eq_valuation_iff, map_one]
      exact hval1
    exact (IsPerfectoidField.norm_natCast_lt_one p K).ne hp_norm1
  let isoTiltK := Tilt.valueGroupOrderIso p K
  let isoTiltL := ValuationSubring.valueGroupUnitsEquivOfRingEquiv e he_comap
  let isoKL : (valuationSubring K).ValueGroupˣ ≃* A_L.ValueGroupˣ :=
    isoTiltK.symm.toMulEquiv.trans isoTiltL
  let gpL : A_L.ValueGroupˣ := isoKL gpK
  have hgpL_ne1 : gpL ≠ 1 := fun h1 ↦ hgpK_ne1 (isoKL.injective (h1.trans (map_one isoKL).symm))
  obtain ⟨z, hz⟩ := A_L.valuation_surjective (gpL : A_L.ValueGroup)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at hz
    exact Units.ne_zero gpL hz.symm
  have hord_ne0 : z.toHahn.order ≠ 0 := by
    intro h0
    apply hgpL_ne1
    apply Units.ext
    change (gpL : A_L.ValueGroup) = 1
    rw [← hz, ← map_one A_L.valuation, RankOneHahn.valuation_eq_iff_order_eq hz0 one_ne_zero, h0]
    change (0 : ZInvP p) = (1 : HahnSeries (ZInvP p) F).order
    simp
  obtain ⟨q, hq_prime, _, hq_not_nsmul⟩ :=
    PerfectoidField.exists_prime_ne_not_nsmul_zInvP hord_ne0
  have hNotPowK : ¬ ∃ δ : (valuationSubring K).ValueGroupˣ, δ ^ q = gpK := by
    rintro ⟨δ, hδ⟩
    have hpowL : (isoKL δ) ^ q = gpL := by rw [← map_pow, hδ]
    obtain ⟨w, hw⟩ := A_L.valuation_surjective ((isoKL δ : A_L.ValueGroupˣ) : A_L.ValueGroup)
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [map_zero] at hw
      exact Units.ne_zero (isoKL δ) hw.symm
    have hwq0 : w ^ q ≠ 0 := pow_ne_zero q hw0
    have hval_wq : A_L.valuation (w ^ q) = A_L.valuation z := by
      rw [map_pow, hw, ← Units.val_pow_eq_pow_val, hpowL, hz]
    have hord_eq : (w ^ q).toHahn.order = z.toHahn.order :=
      (RankOneHahn.valuation_eq_iff_order_eq hwq0 hz0).mp hval_wq
    have hw_hahn0 : w.toHahn ≠ 0 := fun h0 ↦ hw0 (RankOneHahn.ext h0)
    have hwq_ord : ∀ m : ℕ, (w ^ m).toHahn.order = m • w.toHahn.order := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        have hwm0 : w.toHahn ^ m ≠ 0 := pow_ne_zero m hw_hahn0
        rw [RankOneHahn.toHahn_pow] at ihm ⊢
        rw [pow_succ, HahnSeries.order_mul hwm0 hw_hahn0, ihm, succ_nsmul]
    exact hq_not_nsmul ⟨w.toHahn.order, (hwq_ord q).symm.trans hord_eq⟩
  exact isUniversalZeroDefinable_of_not_pow_natCast
    (valuationSubring K) hRankK hNDK hq_prime.two_le hpK0 hNotPowK

/-! ### 5. Explicit Infinite Non-Algebraically-Closed Algebraic Extension of $\mathbb{F}_p$ -/

private def iterFrob (p : ℕ) [Fact p.Prime] :
    ℕ → (AlgebraicClosure (ZMod p) →+* AlgebraicClosure (ZMod p))
  | 0 => RingHom.id _
  | m + 1 => (frobenius (AlgebraicClosure (ZMod p)) p).comp (iterFrob p m)

private lemma iterFrob_apply_pow (p : ℕ) [Fact p.Prime] (m : ℕ)
    (x : AlgebraicClosure (ZMod p)) :
    iterFrob p m x = x ^ (p ^ m) := by
  have _ : CharP (AlgebraicClosure (ZMod p)) p :=
    charP_of_injective_ringHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective p
  induction m with
  | zero => simp [iterFrob]
  | succ m ihm =>
    change frobenius (AlgebraicClosure (ZMod p)) p (iterFrob p m x) = x ^ (p ^ (m + 1))
    rw [ihm, frobenius_def, ← pow_mul, pow_succ]

private lemma iterFrob_add_apply (p : ℕ) [Fact p.Prime] (a b : ℕ)
    (x : AlgebraicClosure (ZMod p)) :
    iterFrob p (a + b) x = iterFrob p a (iterFrob p b x) := by
  induction a with
  | zero => simp [iterFrob]
  | succ a iha =>
    rw [Nat.succ_add]
    change frobenius _ p (iterFrob p (a + b) x) = frobenius _ p (iterFrob p a (iterFrob p b x))
    rw [iha]

private lemma iterFrob_mul_fix {p m : ℕ} [Fact p.Prime] {x : AlgebraicClosure (ZMod p)}
    (hx : iterFrob p m x = x) (q : ℕ) :
    iterFrob p (m * q) x = x := by
  induction q with
  | zero => simp [iterFrob]
  | succ q ihq =>
    rw [Nat.mul_succ, add_comm, iterFrob_add_apply, ihq, hx]

/-- The union $\bigcup_{k \in \mathbb{N}} \mathbb{F}_{p^{2^k}}$ inside
`AlgebraicClosure (ZMod p)`, giving an explicit infinite algebraic extension of `ZMod p` that
omits cubic extensions and is therefore not algebraically closed. -/
def dyadicFpSubfield (p : ℕ) [Fact p.Prime] :
    IntermediateField (ZMod p) (AlgebraicClosure (ZMod p)) where
  carrier := {x : AlgebraicClosure (ZMod p) | ∃ k : ℕ, iterFrob p (2 ^ k) x = x}
  add_mem' := by
    rintro x y ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    refine ⟨max k₁ k₂, ?_⟩
    have hx' : iterFrob p (2 ^ max k₁ k₂) x = x := by
      have heq : 2 ^ max k₁ k₂ = 2 ^ k₁ * 2 ^ (max k₁ k₂ - k₁) := by
        rw [← pow_add, Nat.add_sub_of_le (le_max_left k₁ k₂)]
      rw [heq]
      exact iterFrob_mul_fix hk₁ _
    have hy' : iterFrob p (2 ^ max k₁ k₂) y = y := by
      have heq : 2 ^ max k₁ k₂ = 2 ^ k₂ * 2 ^ (max k₁ k₂ - k₂) := by
        rw [← pow_add, Nat.add_sub_of_le (le_max_right k₁ k₂)]
      rw [heq]
      exact iterFrob_mul_fix hk₂ _
    rw [map_add, hx', hy']
  mul_mem' := by
    rintro x y ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    refine ⟨max k₁ k₂, ?_⟩
    have hx' : iterFrob p (2 ^ max k₁ k₂) x = x := by
      have heq : 2 ^ max k₁ k₂ = 2 ^ k₁ * 2 ^ (max k₁ k₂ - k₁) := by
        rw [← pow_add, Nat.add_sub_of_le (le_max_left k₁ k₂)]
      rw [heq]
      exact iterFrob_mul_fix hk₁ _
    have hy' : iterFrob p (2 ^ max k₁ k₂) y = y := by
      have heq : 2 ^ max k₁ k₂ = 2 ^ k₂ * 2 ^ (max k₁ k₂ - k₂) := by
        rw [← pow_add, Nat.add_sub_of_le (le_max_right k₁ k₂)]
      rw [heq]
      exact iterFrob_mul_fix hk₂ _
    rw [map_mul, hx', hy']
  inv_mem' := by
    rintro x ⟨k, hk⟩
    exact ⟨k, by rw [map_inv₀, hk]⟩
  algebraMap_mem' c := by
    refine ⟨0, ?_⟩
    rw [pow_zero, iterFrob_apply_pow, pow_one, ← map_pow, ZMod.pow_card]

/-- Classical decidable equality on `AlgebraicClosure (ZMod p)`. -/
local instance instDecidableEqAlgCl (p : ℕ) [Fact p.Prime] :
    DecidableEq (AlgebraicClosure (ZMod p)) :=
  Classical.decEq _

private lemma card_roots_X_pow_sub_X (p : ℕ) [Fact p.Prime] {L : Type*} [Field L]
    [IsAlgClosed L] [CharP L p] [DecidableEq L] {n : ℕ} (hn : 1 ≤ n) :
    ((X ^ (p ^ n) - X : L[X]).roots.toFinset).card = p ^ n := by
  have hp : p.Prime := Fact.out
  have hpn_gt1 : 1 < p ^ n := by
    calc
      1 < p := hp.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn
  let P : L[X] := X ^ (p ^ n) - X
  have hdeg : P.natDegree = p ^ n := by
    dsimp only [P]
    rw [natDegree_sub_eq_left_of_natDegree_lt
      (by rw [natDegree_X, natDegree_X_pow]; exact hpn_gt1), natDegree_X_pow]
  have hp0 : ((p ^ n : ℕ) : L) = 0 := by
    rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow (by omega : n ≠ 0)]
  have hder : P.derivative = -1 := by
    dsimp only [P]
    rw [derivative_sub, derivative_X_pow, derivative_X, hp0, map_zero, zero_mul, zero_sub]
  have hsep : P.Separable := ⟨0, -1, by rw [hder]; ring⟩
  have hnodup : P.roots.Nodup := nodup_roots hsep
  have hsplits : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = p ^ n :=
    (Polynomial.Splits.natDegree_eq_card_roots hsplits).symm.trans hdeg
  rw [Multiset.toFinset_card_of_nodup hnodup, hcard]

private lemma infinite_dyadicFpSubfield (p : ℕ) [Fact p.Prime] :
    Infinite (dyadicFpSubfield p) := by
  have hp : p.Prime := Fact.out
  by_contra hFin
  rw [not_infinite_iff_finite] at hFin
  let _ : Finite (dyadicFpSubfield p) := hFin
  let _ : Fintype (dyadicFpSubfield p) := Fintype.ofFinite (dyadicFpSubfield p)
  let M : ℕ := Fintype.card (dyadicFpSubfield p)
  let k : ℕ := M + 1
  let Kbar := AlgebraicClosure (ZMod p)
  let _ : CharP Kbar p :=
    charP_of_injective_ringHom (algebraMap (ZMod p) Kbar).injective p
  let R : Finset Kbar := (X ^ (p ^ (2 ^ k)) - X : Kbar[X]).roots.toFinset
  have hR_card : R.card = p ^ (2 ^ k) :=
    card_roots_X_pow_sub_X p (L := Kbar) (n := 2 ^ k) (Nat.one_le_pow k 2 (by decide))
  have hR_mem : ∀ a ∈ R, a ∈ dyadicFpSubfield p := by
    intro a ha
    have hroot : IsRoot (X ^ (p ^ (2 ^ k)) - X : Kbar[X]) a :=
      (mem_roots (by
        have hlt : (X : Kbar[X]).degree < (X ^ (p ^ (2 ^ k)) : Kbar[X]).degree := by
          rw [degree_X, degree_X_pow]
          exact WithBot.coe_lt_coe.mpr (one_lt_pow₀ hp.one_lt (pow_ne_zero k (by decide)))
        exact ((monic_X_pow _).sub_of_left hlt).ne_zero)).mp (Multiset.mem_toFinset.mp ha)
    rw [IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero] at hroot
    exact ⟨k, (iterFrob_apply_pow p (2 ^ k) a).trans hroot⟩
  let injFun : R → dyadicFpSubfield p := fun x ↦ ⟨x.1, hR_mem x.1 x.2⟩
  have hinj : Function.Injective injFun := fun x y h ↦
    Subtype.ext (congrArg (fun z : dyadicFpSubfield p ↦ (z : Kbar)) h)
  have hle : R.card ≤ M := by
    simpa [M] using Fintype.card_le_of_injective injFun hinj
  rw [hR_card] at hle
  have hgt : M < p ^ (2 ^ k) := by
    calc
      M < k := Nat.lt_succ_self M
      _ < 2 ^ k := k.lt_two_pow_self
      _ ≤ p ^ (2 ^ k) := le_trans (le_of_lt (2 ^ k).lt_two_pow_self)
          (Nat.pow_le_pow_left hp.two_le (2 ^ k))
  exact hgt.not_ge hle

private lemma two_pow_mod_three (k : ℕ) : 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [pow_succ]
    omega

private lemma not_isAlgClosed_dyadicFpSubfield (p : ℕ) [Fact p.Prime] :
    ¬ IsAlgClosed (dyadicFpSubfield p) := by
  have hp : p.Prime := Fact.out
  intro hAlg
  let _ : IsAlgClosed (dyadicFpSubfield p) := hAlg
  let Kbar := AlgebraicClosure (ZMod p)
  let _ : CharP Kbar p :=
    charP_of_injective_ringHom (algebraMap (ZMod p) Kbar).injective p
  let R3 : Finset Kbar := (X ^ (p ^ 3) - X : Kbar[X]).roots.toFinset
  let R1 : Finset Kbar := (X ^ (p ^ 1) - X : Kbar[X]).roots.toFinset
  have hcard3 : R3.card = p ^ 3 := card_roots_X_pow_sub_X p (L := Kbar) (n := 3) (by decide)
  have hcard1 : R1.card = p ^ 1 := card_roots_X_pow_sub_X p (L := Kbar) (n := 1) (by decide)
  have hlt_card : R1.card < R3.card := by
    rw [hcard1, hcard3]
    exact Nat.pow_lt_pow_right hp.one_lt (by decide : 1 < 3)
  have hnot_sub : ¬ (R3 ⊆ R1) := fun hsub ↦ hlt_card.not_ge (Finset.card_le_card hsub)
  obtain ⟨α, hα3, hα1⟩ := Finset.not_subset.mp hnot_sub
  have hP3_ne : (X ^ (p ^ 3) - X : Kbar[X]) ≠ 0 := by
    have hlt : (X : Kbar[X]).degree < (X ^ (p ^ 3) : Kbar[X]).degree := by
      rw [degree_X, degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (one_lt_pow₀ hp.one_lt (by decide))
    exact ((monic_X_pow _).sub_of_left hlt).ne_zero
  have hP1_ne : (X ^ (p ^ 1) - X : Kbar[X]) ≠ 0 := by
    have hlt : (X : Kbar[X]).degree < (X ^ (p ^ 1) : Kbar[X]).degree := by
      rw [degree_X, degree_X_pow, pow_one]
      exact WithBot.coe_lt_coe.mpr hp.one_lt
    exact ((monic_X_pow _).sub_of_left hlt).ne_zero
  have hα_fix3 : iterFrob p 3 α = α := by
    have hr := (mem_roots hP3_ne).mp (Multiset.mem_toFinset.mp hα3)
    rw [IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero] at hr
    exact (iterFrob_apply_pow p 3 α).trans hr
  have hα_not_fix1 : iterFrob p 1 α ≠ α := by
    intro h1
    apply hα1
    dsimp only [R1]
    rw [Multiset.mem_toFinset, mem_roots hP1_ne, IsRoot.def, eval_sub, eval_pow, eval_X,
      sub_eq_zero, ← iterFrob_apply_pow p 1 α]
    exact h1
  have hα_not_mem : α ∉ dyadicFpSubfield p := by
    rintro ⟨k, hk⟩
    have hdiv : 2 ^ k = 3 * (2 ^ k / 3) + 2 ^ k % 3 := (Nat.div_add_mod (2 ^ k) 3).symm
    have h3q : iterFrob p (3 * (2 ^ k / 3)) α = α := iterFrob_mul_fix hα_fix3 _
    have hrem : iterFrob p (2 ^ k % 3) α = α := by
      conv_lhs => rw [← h3q]
      rw [← iterFrob_add_apply, add_comm, ← hdiv, hk]
    rcases two_pow_mod_three k with hr1 | hr2
    · rw [hr1] at hrem
      exact hα_not_fix1 hrem
    · rw [hr2] at hrem
      have h1 : iterFrob p 1 α = α := by
        calc
          iterFrob p 1 α = iterFrob p 1 (iterFrob p 2 α) := by rw [hrem]
          _ = iterFrob p (1 + 2) α := (iterFrob_add_apply p 1 2 α).symm
          _ = α := hα_fix3
      exact hα_not_fix1 h1
  let F := dyadicFpSubfield p
  let _ : CharP F p := charP_of_injective_ringHom (algebraMap (ZMod p) F).injective p
  let _ : DecidableEq F := Classical.decEq F
  let RF : Finset F := (X ^ (p ^ 3) - X : F[X]).roots.toFinset
  have hRF_card : RF.card = p ^ 3 := card_roots_X_pow_sub_X p (L := F) (n := 3) (by decide)
  have hQF_ne : (X ^ (p ^ 3) - X : F[X]) ≠ 0 := by
    have hlt : (X : F[X]).degree < (X ^ (p ^ 3) : F[X]).degree := by
      rw [degree_X, degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (one_lt_pow₀ hp.one_lt (by decide))
    exact ((monic_X_pow _).sub_of_left hlt).ne_zero
  let img : Finset Kbar := RF.image F.val
  have himg_card : img.card = p ^ 3 :=
    (Finset.card_image_of_injective RF F.val.injective).trans hRF_card
  have himg_sub : img ⊆ R3 := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨r, hr, rfl⟩
    have hr_root := (mem_roots hQF_ne).mp (Multiset.mem_toFinset.mp hr)
    rw [IsRoot.def, eval_sub, eval_pow, eval_X] at hr_root
    have hr_val : (F.val r) ^ (p ^ 3) - F.val r = 0 := by
      rw [← map_pow, ← map_sub, hr_root, map_zero]
    dsimp only [R3]
    rw [Multiset.mem_toFinset, mem_roots hP3_ne, IsRoot.def, eval_sub, eval_pow, eval_X]
    exact hr_val
  have himg_eq : img = R3 :=
    Finset.eq_of_subset_of_card_le himg_sub (by rw [hcard3, himg_card])
  have hα_img : α ∈ img := himg_eq.symm ▸ hα3
  rcases Finset.mem_image.mp hα_img with ⟨r, _, hrα⟩
  exact hα_not_mem (hrα ▸ r.2)

/-- **Concrete dyadic-subfield witness**: for every prime `p`, `dyadicFpSubfield p` is an
infinite non-algebraically-closed algebraic extension of `ZMod p`, `RankOneHahn (ZInvP p)
(dyadicFpSubfield p)` has an $\exists$-$\emptyset$-definable yet non-$\forall$-$\emptyset$-definable
valuation, and it admits a characteristic-zero perfectoid untilt whose valuation *is*
$\forall$-$\emptyset$-definable. -/
theorem exists_infinite_not_isAlgClosed_algebraic_zmod_not_tilt (p : ℕ) [Fact p.Prime] :
    let F := dyadicFpSubfield p
    have _ : CharP F p :=
      charP_of_injective_ringHom (algebraMap (ZMod p) F).injective p
    have _ : PerfectField F := Algebra.IsAlgebraic.perfectField (ZMod p)
    Infinite F ∧ ¬ IsAlgClosed F ∧
      (valuationSubring (RankOneHahn (ZInvP p) F)).IsExistentialZeroDefinable ∧
      ¬ (valuationSubring (RankOneHahn (ZInvP p) F)).IsUniversalZeroDefinable ∧
      ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
        (_ : CompleteSpace K) (_ : CharZero K) (_ : IsPerfectoidField p K),
        (valuationSubring K).IsUniversalZeroDefinable ∧
        Nonempty (Tilt p K ≃+* RankOneHahn (ZInvP p) F) := by
  let F := dyadicFpSubfield p
  let _ : CharP F p := charP_of_injective_ringHom (algebraMap (ZMod p) F).injective p
  let _ : Infinite F := infinite_dyadicFpSubfield p
  have hNotAlg : ¬ IsAlgClosed F := not_isAlgClosed_dyadicFpSubfield p
  obtain ⟨hEx, hNotUniv, ⟨K, _, _, _, _, _, e, he⟩, hAllUntilt⟩ :=
    rankOneHahn_zInvP_not_universal_and_untilt_universal (p := p) F hNotAlg
  exact ⟨inferInstance, hNotAlg, hEx, hNotUniv, K, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hAllUntilt K e he, ⟨e⟩⟩

end Papers.arxiv_2605_23466

end
