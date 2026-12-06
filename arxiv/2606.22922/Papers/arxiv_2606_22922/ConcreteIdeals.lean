module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgi Butbaia, Paul Orland, Coco Huang,
   Davide Passaro, Lucas Fagan, Michele Tarquini, Hailong Dao, David Eisenbud, Ali Shehper,
   Sergei Gukov, "Hierarchical Reinforcement Learning for Sparse-Reward Search in Commutative
   Algebra", arXiv:2606.22922 (v1), https://arxiv.org/abs/2606.22922v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22922.BitmaskCheck

import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.BitVec

/-!
# Concrete Non-Hirsch Squarefree Monomial Ideals

This module constructs and kernel-verifies (under standard Lean axioms, using computable `decide`
certificates and zero `native_decide`) all concrete non-Hirsch equigenerated squarefree monomial
ideals presented in the figures of *Hierarchical Reinforcement Learning for Sparse-Reward Search in
Commutative Algebra* (`arXiv:2606.22922v1`):

1. **Diameter-9 degree-7 non-Hirsch ideal (`fig:nonHirschD2`)**: `nonHirschD7Diam9` (24 generators
   in 10 variables, diameter 9).
2. **Appendix E lifting and extension (`graphics/new_nonhirsch/{0,1,2}.pdf`)**: `appendixEBase`
   (17 generators, degree 7, diameter 8), `appendixELifted = liftOptionFamily appendixEBase`
   (17 generators, degree 8, diameter 8, linearly presented), and `appendixEExtended` (18
   generators, degree 8, diameter 9, non-Hirsch).
3. **Appendix B HRL-generated family (`fig:solutionsD7`, `fig:solutionsD7_2`)**:
   `hrlSolutionsD7 : Fin 24 → Finset {s : Finset (Fin 10) // s.card = 7}` covering all 24
   degree-7 diameter-8 non-Hirsch ideals (with `hrlSolutionsD7 8 = appendixEBase`).
4. **Non-vacuity witnesses**: `nonvacuous_isNonHirsch` and `nonvacuous_isNonHirsch_field`.

## Main declarations

* `Papers.arxiv_2606_22922.nonHirschD7Diam9`, `Papers.arxiv_2606_22922.card_nonHirschD7Diam9`,
  `Papers.arxiv_2606_22922.diam_nonHirschD7Diam9`,
  `Papers.arxiv_2606_22922.isNonHirsch_nonHirschD7Diam9`.
* `Papers.arxiv_2606_22922.appendixEBase`, `Papers.arxiv_2606_22922.appendixELifted`,
  `Papers.arxiv_2606_22922.appendixEExtended`,
  `Papers.arxiv_2606_22922.isNonHirsch_appendixEExtended`.
* `Papers.arxiv_2606_22922.hrlSolutionsD7`, `Papers.arxiv_2606_22922.diam_hrlSolutionsD7`,
  `Papers.arxiv_2606_22922.isNonHirsch_hrlSolutionsD7`,
  `Papers.arxiv_2606_22922.hrlSolutionsD7_eight_eq_appendixEBase`.
* `Papers.arxiv_2606_22922.nonvacuous_isNonHirsch`,
  `Papers.arxiv_2606_22922.nonvacuous_isNonHirsch_field`.

## Source correspondence

Corresponds to `arXiv:2606.22922v1`:
- `src/appendices/linear_ideals.tex` (`\label{fig:nonHirschD2}`, lines 44–52;
  `graphics/rl/diam_d_2.pdf`): `nonHirschD7Diam9`.
- `src/appendices/new_ideals_from_old.tex` (lines 12–31; `graphics/new_nonhirsch/{0,1,2}.pdf`):
  `appendixEBase`, `appendixELifted`, `appendixEExtended`.
- `src/appendices/rl_generated.tex` (`\label{fig:solutionsD7}`,
  lines 4–16; `graphics/generated/graphs_d7_{19_18_17_r,16_15_14}.pdf`): `hrlSolutionsD7`.

## Formalization notes

Bitmask soundness and variable-relabeling transfer live in
`Papers/arxiv_2606_22922/BitmaskCheck.lean`.
-/

public section

namespace Papers.arxiv_2606_22922

/-! ### 3. Diameter-9 Degree-7 Non-Hirsch Ideal (`fig:nonHirschD2`) -/

section FigNonHirschD2

/-- Bitmasks of the 24 degree-7 generators in 10 variables (`a=0, ..., j=9`) from
`fig:nonHirschD2` (`graphics/rl/diam_d_2.pdf`). -/
def nonHirschD7Diam9Masks : List ℕ :=
  [0x3f8, 0x3f2, 0x3f1, 0x375, 0x36d, 0x36b, 0x35b, 0x35e,
   0x33e, 0x2bd, 0x2f3, 0x2eb, 0x2ee, 0x2dd, 0x2de, 0x23f,
   0x1f6, 0x1ee, 0x1ed, 0x1dd, 0x1db, 0x1bb, 0x13f, 0x7f]

/-- The 24-generator degree-7 non-Hirsch ideal of diameter 9 in 10 variables from
`fig:nonHirschD2`. -/
def nonHirschD7Diam9 : Finset {s : Finset (Fin 10) // s.card = 7} :=
  familyOfMasks 10 7 nonHirschD7Diam9Masks

/-- Definitional formula for `nonHirschD7Diam9`. -/
theorem nonHirschD7Diam9_def :
    nonHirschD7Diam9 = familyOfMasks 10 7 nonHirschD7Diam9Masks := (rfl)

private lemma checkIdeal_nonHirschD7Diam9 :
    checkIdeal 10 7 9 nonHirschD7Diam9Masks = true := by decide

/-- `nonHirschD7Diam9` has 24 minimal generators. -/
theorem card_nonHirschD7Diam9 : nonHirschD7Diam9.card = 24 :=
  card_familyOfMasks checkIdeal_nonHirschD7Diam9

/-- The generator graph of `nonHirschD7Diam9` has exact diameter 9. -/
theorem diam_nonHirschD7Diam9 : (SimpleGraph.generatorGraph nonHirschD7Diam9).diam = 9 :=
  diam_familyOfMasks checkIdeal_nonHirschD7Diam9

/-- `nonHirschD7Diam9` is non-Hirsch over every field `k : Type`. -/
theorem isNonHirsch_nonHirschD7Diam9 (k : Type) [Field k] : IsNonHirsch k nonHirschD7Diam9 :=
  isNonHirsch_familyOfMasks checkIdeal_nonHirschD7Diam9 (by omega) k

end FigNonHirschD2

/-! ### 4. Appendix E Lifting and Extension (`graphics/new_nonhirsch/{0,1,2}.pdf`) -/

section AppendixE

/-- Bitmasks of the 17 degree-7 generators in 10 variables from Appendix E (`0.pdf`). -/
def appendixEBaseMasks : List ℕ :=
  [0x23f, 0xdf, 0x2af, 0x1b7, 0x367, 0x3a7, 0x33b, 0x36b, 0x1ed,
   0x2ed, 0x1f5, 0x2f5, 0xfe, 0x2de, 0x1ee, 0x2f6, 0x3f4]

/-- The 17-generator degree-7 base non-Hirsch ideal of diameter 8 from Appendix E (`0.pdf`). -/
def appendixEBase : Finset {s : Finset (Fin 10) // s.card = 7} :=
  familyOfMasks 10 7 appendixEBaseMasks

/-- Definitional formula for `appendixEBase`. -/
theorem appendixEBase_def : appendixEBase = familyOfMasks 10 7 appendixEBaseMasks := (rfl)

private lemma checkIdeal_appendixEBase :
    checkIdeal 10 7 8 appendixEBaseMasks = true := by decide

/-- `appendixEBase` has 17 minimal generators. -/
theorem card_appendixEBase : appendixEBase.card = 17 :=
  card_familyOfMasks checkIdeal_appendixEBase

/-- The generator graph of `appendixEBase` has exact diameter 8. -/
theorem diam_appendixEBase : (SimpleGraph.generatorGraph appendixEBase).diam = 8 :=
  diam_familyOfMasks checkIdeal_appendixEBase

/-- `appendixEBase` is non-Hirsch over every field `k : Type`. -/
theorem isNonHirsch_appendixEBase (k : Type) [Field k] : IsNonHirsch k appendixEBase :=
  isNonHirsch_familyOfMasks checkIdeal_appendixEBase (by omega) k

/-- The lifted degree-8 ideal `x_{11} · I` on `Option (Fin 10)` from Appendix E (`1.pdf`). -/
def appendixELifted : Finset {s : Finset (Option (Fin 10)) // s.card = 8} :=
  liftOptionFamily appendixEBase

/-- Definitional formula for `appendixELifted`. -/
theorem appendixELifted_def : appendixELifted = liftOptionFamily appendixEBase := (rfl)

/-- `appendixELifted` has 17 minimal generators. -/
theorem card_appendixELifted : appendixELifted.card = 17 := by
  rw [appendixELifted_def, card_liftOptionFamily, card_appendixEBase]

/-- The generator graph of `appendixELifted` has exact diameter 8. -/
theorem diam_appendixELifted : (SimpleGraph.generatorGraph appendixELifted).diam = 8 := by
  rw [appendixELifted_def, diam_liftOptionFamily, diam_appendixEBase]

/-- `appendixELifted` is linearly presented of degree 8 over every field `k : Type`. -/
theorem isLinearlyPresented_appendixELifted (k : Type) [Field k] :
    MvPolynomial.IsLinearlyPresented
      (TauCeti.ofIdealObj (Option (Fin 10)) k
        (MvPolynomial.squarefreeMonomialIdeal k appendixELifted)
        (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k appendixELifted)) 8 :=
  isLinearlyPresented_liftOptionFamily_of_isNonHirsch (isNonHirsch_appendixEBase k)

/-- The 18th generator `abdfghij` (`0x3eb`, degree 8, not containing `none`) attached in
Appendix E (`2.pdf`). -/
def appendixEExtraGen : {s : Finset (Option (Fin 10)) // s.card = 8} :=
  ⟨(bitVecToFinset (BitVec.ofNat 10 0x3eb)).image Option.some, by
    rw [Finset.card_image_of_injective _ (Option.some_injective _), card_bitVecToFinset_ofNat]
    decide⟩

/-- The 18-generator degree-8 extended ideal on `Option (Fin 10)` from Appendix E (`2.pdf`). -/
def appendixEExtended : Finset {s : Finset (Option (Fin 10)) // s.card = 8} :=
  insert appendixEExtraGen appendixELifted

/-- Definitional formula for `appendixEExtended`. -/
theorem appendixEExtended_def :
    appendixEExtended = insert appendixEExtraGen appendixELifted := (rfl)

private def appendixEExtendedMasks : List ℕ :=
  0x3eb :: appendixEBaseMasks.map (· + 1024)

private lemma checkIdeal_appendixEExtendedMasks :
    checkIdeal 11 8 9 appendixEExtendedMasks = true := by decide

private lemma mapSubsetEquiv_liftOptionSubset (x : ℕ) (hxlt : x < 1024)
    (hx : bitPopcount 10 x = 7) :
    (mapSubsetEquiv (optionFinEquiv 10)
      (liftOptionSubset ⟨bitVecToFinset (BitVec.ofNat 10 x),
        (card_bitVecToFinset_ofNat 10 x).trans hx⟩)).1 =
      bitVecToFinset (BitVec.ofNat 11 (x + 1024)) := by
  have hx10 : x.testBit 10 = false := Nat.testBit_lt_two_pow hxlt
  have hbit : ∀ k, (x + 1024).testBit k = (decide (k = 10) || x.testBit k) :=
    fun k ↦ testBit_add_two_pow_of_false 10 x k hx10
  ext j
  rw [mapSubsetEquiv_apply_val, mem_bitVecToFinset_ofNat, Finset.mem_map, hbit]
  cases j using Fin.lastCases with
  | last =>
    simp only [Fin.val_last, decide_true, Bool.true_or]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨none, mem_liftOptionSubset_none _, by simp⟩⟩
  | cast i =>
    have hne : i.1 ≠ 10 := Nat.ne_of_lt i.2
    simp only [Fin.val_castSucc, hne, decide_false, Bool.false_or]
    constructor
    · rintro ⟨o, ho, heo⟩
      cases o with
      | none =>
        rw [Equiv.coe_toEmbedding, optionFinEquiv_none] at heo
        exact absurd heo (Fin.castSucc_ne_last i).symm
      | some a =>
        rw [Equiv.coe_toEmbedding, optionFinEquiv_some] at heo
        have ha : a = i := Fin.castSucc_injective 10 heo
        rw [ha] at ho
        exact (mem_bitVecToFinset_ofNat i).mp ((mem_liftOptionSubset_some _ i).mp ho)
    · intro hbi
      exact ⟨some i, (mem_liftOptionSubset_some _ i).mpr ((mem_bitVecToFinset_ofNat i).mpr hbi),
        by simp⟩

private lemma mapFamilyEquiv_appendixEExtended :
    mapFamilyEquiv (optionFinEquiv 10) appendixEExtended =
      familyOfMasks 11 8 appendixEExtendedMasks := by
  have hbase_ok : ∀ x ∈ appendixEBaseMasks, x < 1024 ∧ bitPopcount 10 x = 7 := by decide
  have hextra : (mapSubsetEquiv (optionFinEquiv 10) appendixEExtraGen).1 =
      bitVecToFinset (BitVec.ofNat 11 0x3eb) := by
    ext j
    rw [mapSubsetEquiv_apply_val, mem_bitVecToFinset_ofNat, Finset.mem_map]
    cases j using Fin.lastCases with
    | last =>
      constructor
      · rintro ⟨o, ho, heo⟩
        simp only [appendixEExtraGen, Finset.mem_image] at ho
        obtain ⟨a, _, rfl⟩ := ho
        rw [Equiv.coe_toEmbedding, optionFinEquiv_some] at heo
        exact absurd heo (Fin.castSucc_ne_last a)
      · intro hbit
        exfalso
        have hfalse : (0x3eb : ℕ).testBit 10 = false := by decide
        exact Bool.false_ne_true (by simp [hfalse] at hbit)
    | cast i =>
      constructor
      · rintro ⟨o, ho, heo⟩
        simp only [appendixEExtraGen, Finset.mem_image] at ho
        obtain ⟨a, ha, rfl⟩ := ho
        rw [Equiv.coe_toEmbedding, optionFinEquiv_some] at heo
        have hai : a = i := Fin.castSucc_injective 10 heo
        rw [hai] at ha
        exact (mem_bitVecToFinset_ofNat i).mp ha
      · intro hbit
        refine ⟨some i, ?_, by simp⟩
        simp only [appendixEExtraGen, Finset.mem_image]
        exact ⟨i, (mem_bitVecToFinset_ofNat i).mpr hbit, rfl⟩
  ext t
  simp only [mapFamilyEquiv_def, appendixEExtended_def, appendixELifted_def, appendixEBase_def,
    Finset.mem_image, Finset.mem_insert, mem_liftOptionFamily_iff, familyOfMasks_def,
    List.mem_toFinset, List.mem_filterMap, appendixEExtendedMasks, List.mem_cons, List.mem_map]
  constructor
  · rintro ⟨u, rfl | ⟨s, ⟨x, hxL, hx⟩, rfl⟩, rfl⟩
    · refine ⟨0x3eb, Or.inl rfl, ?_⟩
      have hpop : bitPopcount 11 0x3eb = 8 := by decide
      simp only [hpop, ↓reduceDIte, Option.some.injEq]
      exact Subtype.ext hextra.symm
    · obtain ⟨hxlt, hpx⟩ := hbase_ok x hxL
      simp only [hpx, ↓reduceDIte, Option.some.injEq] at hx
      subst hx
      have hlift := mapSubsetEquiv_liftOptionSubset x hxlt hpx
      have hpop : bitPopcount 11 (x + 1024) = 8 := by
        have hc := congrArg Finset.card hlift
        rw [← card_bitVecToFinset_ofNat 11 (x + 1024), ← hc]
        exact (mapSubsetEquiv _ _).2
      refine ⟨x + 1024, Or.inr ⟨x, hxL, rfl⟩, ?_⟩
      simp only [hpop, ↓reduceDIte, Option.some.injEq]
      exact Subtype.ext hlift.symm
  · rintro ⟨y, rfl | ⟨x, hxL, rfl⟩, hy⟩
    · have hpop : bitPopcount 11 0x3eb = 8 := by decide
      simp only [hpop, ↓reduceDIte, Option.some.injEq] at hy
      exact ⟨appendixEExtraGen, Or.inl rfl, (Subtype.ext hextra).trans hy⟩
    · obtain ⟨hxlt, hpx⟩ := hbase_ok x hxL
      have hlift := mapSubsetEquiv_liftOptionSubset x hxlt hpx
      have hpop : bitPopcount 11 (x + 1024) = 8 := by
        have hc := congrArg Finset.card hlift
        rw [← card_bitVecToFinset_ofNat 11 (x + 1024), ← hc]
        exact (mapSubsetEquiv _ _).2
      simp only [hpop, ↓reduceDIte, Option.some.injEq] at hy
      refine ⟨liftOptionSubset ⟨bitVecToFinset (BitVec.ofNat 10 x),
        (card_bitVecToFinset_ofNat 10 x).trans hpx⟩,
        Or.inr ⟨⟨bitVecToFinset (BitVec.ofNat 10 x),
          (card_bitVecToFinset_ofNat 10 x).trans hpx⟩,
          ⟨x, hxL, by simp [hpx]⟩, rfl⟩, (Subtype.ext hlift).trans hy⟩

/-- `appendixEExtended` has 18 minimal generators. -/
theorem card_appendixEExtended : appendixEExtended.card = 18 := by
  have h1 := card_mapFamilyEquiv (optionFinEquiv 10) appendixEExtended
  rw [mapFamilyEquiv_appendixEExtended,
    card_familyOfMasks checkIdeal_appendixEExtendedMasks] at h1
  exact h1.symm

/-- The generator graph of `appendixEExtended` has exact diameter 9. -/
theorem diam_appendixEExtended : (SimpleGraph.generatorGraph appendixEExtended).diam = 9 := by
  have h1 := diam_mapFamilyEquiv (optionFinEquiv 10) appendixEExtended
  rw [mapFamilyEquiv_appendixEExtended,
    diam_familyOfMasks checkIdeal_appendixEExtendedMasks] at h1
  exact h1.symm

/-- `appendixEExtended` is non-Hirsch over every field `k : Type`. -/
theorem isNonHirsch_appendixEExtended (k : Type) [Field k] : IsNonHirsch k appendixEExtended := by
  have hin : SimpleGraph.inCalG (SimpleGraph.generatorGraph appendixEExtended) Subtype.val := by
    apply inCalG_of_mapFamilyEquiv (optionFinEquiv 10)
    rw [mapFamilyEquiv_appendixEExtended]
    exact inCalG_familyOfMasks checkIdeal_appendixEExtendedMasks
  have hne : appendixEExtended.Nonempty := ⟨appendixEExtraGen, Finset.mem_insert_self _ _⟩
  exact (isNonHirsch_iff k _).mpr ⟨(dao2022linearity _ hne).mp hin,
    by rw [diam_appendixEExtended]; omega⟩

end AppendixE

/-! ### 5. Appendix B: 24 HRL-Generated Degree-7 Non-Hirsch Ideals -/

section AppendixB

/-- Bitmask lists for all 24 degree-7 ideals from Appendix B (`fig:solutionsD7` at indices `0..11`
and `fig:solutionsD7_2` at indices `12..23`). -/
def hrlSolutionsD7MasksList : List (List ℕ) :=
  [ [0x3dc, 0x37c, 0x1fc, 0x3f2, 0x2fa, 0x3e6, 0x3b6, 0x3ae, 0x1de, 0x27e,
     0x1f9, 0x373, 0x3ab, 0x33b, 0xfb, 0x367, 0x2b7, 0x26f, 0xbf],
    [0x3f8, 0x3f4, 0x37a, 0x36e, 0x2ee, 0xfe, 0x3f1, 0x3e9, 0x375, 0x1ed,
     0x3e3, 0x27b, 0x17b, 0xfb, 0x3c7, 0x3a7, 0x397, 0x277, 0x16f],
    [0x3f4, 0x3bc, 0x3da, 0x3ba, 0x3e6, 0x1ee, 0x3f1, 0x1f9, 0x3b5, 0x36d,
     0x1ed, 0x3e3, 0x3ab, 0x39b, 0x27b, 0xfb, 0x2b7, 0x26f, 0xbf],
    [0x3f4, 0x3bc, 0x3da, 0x3ba, 0x3e6, 0x1ee, 0x39e, 0x3f1, 0x1f9, 0x3b5,
     0x36d, 0x1ed, 0x3e3, 0x3ab, 0x27b, 0xfb, 0x2b7, 0x26f, 0xbf],
    [0x1fc, 0x2fa, 0x1be, 0xfe, 0xfd, 0x3ab, 0x1eb, 0x39b, 0x27b, 0x17b,
     0x367, 0x2e7, 0x397, 0x2d7, 0x177, 0x2af, 0x23f, 0x13f],
    [0x1fa, 0x3b6, 0x1f6, 0x3ce, 0x2ee, 0x2de, 0x2be, 0x17d, 0xfd, 0x2f3,
     0x1f3, 0x2bb, 0x1bb, 0x3a7, 0x277, 0x38f, 0x13f, 0x7f],
    [0x3da, 0x3e6, 0x2f6, 0x3ae, 0x35e, 0x17e, 0xfe, 0x3ad, 0x2ed, 0x3cb,
     0x2db, 0xfb, 0x367, 0x277, 0x1cf, 0x2af, 0x16f, 0x23f],
    [0x3da, 0x3ba, 0x3b6, 0x2f6, 0x39e, 0x27e, 0x17e, 0xfe, 0x3e9, 0x379,
     0x3e5, 0x36d, 0x373, 0x2f3, 0x1bb, 0xfb, 0x1e7, 0x177],
    [0x3f4, 0x2f6, 0x1ee, 0x2de, 0xfe, 0x2f5, 0x1f5, 0x2ed, 0x1ed, 0x36b,
     0x33b, 0x3a7, 0x367, 0x1b7, 0x2af, 0xdf, 0x23f],
    [0x3bc, 0x2fc, 0x3f2, 0x3ba, 0x3b6, 0x27e, 0x3e9, 0x3e5, 0x3b5, 0x2bd,
     0x373, 0x2eb, 0x2bb, 0x2d7, 0x277, 0xf7, 0xdf],
    [0x1fa, 0x2f6, 0x1f6, 0x3ae, 0x36e, 0x35e, 0x2be, 0x1f9, 0xfd, 0x2eb,
     0xfb, 0x2e7, 0x1e7, 0x1b7, 0x1af, 0x25f, 0x23f],
    [0x1fa, 0x2f6, 0x1f6, 0x3ae, 0x36e, 0x35e, 0x2be, 0x2f9, 0xfd, 0x2eb,
     0xfb, 0x2e7, 0x1e7, 0x1b7, 0x1af, 0x25f, 0x23f],
    [0x2fa, 0x3d6, 0x2f6, 0x3ce, 0x3d9, 0x1f9, 0x3d5, 0x33d, 0x2bd, 0x27d,
     0x17d, 0x2db, 0x19f, 0x25f, 0x15f, 0xbf],
    [0x3ec, 0x2fc, 0x3ea, 0x3da, 0x3d6, 0x3b6, 0x2ee, 0x379, 0x2f9, 0x3e5,
     0x3d5, 0x17d, 0x3e3, 0x2f3, 0x27b, 0x277],
    [0x2ee, 0x3e9, 0x379, 0x2f5, 0x3cd, 0x2dd, 0x1bd, 0x17d, 0x3cb, 0x36b,
     0x17b, 0xfb, 0x2e7, 0x1e7, 0x1cf, 0xdf],
    [0x2f6, 0x1f6, 0x36e, 0x33e, 0x2be, 0x3ad, 0x36d, 0x2bd, 0x3ab, 0x397,
     0x357, 0x1b7, 0xf7, 0x25f, 0x13f, 0x7f],
    [0x2fa, 0x2be, 0x1be, 0x3d9, 0x3d3, 0x1f3, 0x3ab, 0x1eb, 0x33b, 0x27b,
     0x3a7, 0x1e7, 0xef, 0x13f, 0x7f],
    [0x2ee, 0x3e9, 0x379, 0x2f5, 0x3cd, 0x2dd, 0x1bd, 0x17d, 0x36b, 0x17b,
     0xfb, 0x2e7, 0x1e7, 0x1cf, 0xdf],
    [0x36e, 0x39e, 0x33e, 0x3b5, 0x2f5, 0x3ad, 0x2ed, 0x3e3, 0x3b3, 0x2eb,
     0xf7, 0x1af, 0x16f, 0x23f, 0xbf],
    [0x3ba, 0x37a, 0x3b6, 0x2f6, 0xfe, 0x3d5, 0x3cd, 0x3e3, 0x3d3, 0x373,
     0x1bb, 0xfb, 0x3c7, 0x1b7, 0x177],
    [0x3b6, 0x1f6, 0x1be, 0x3f1, 0x1f9, 0x375, 0x2dd, 0xfd, 0x3d3, 0x1db,
     0x2d7, 0x177, 0x1af, 0x15f],
    [0x27e, 0x3b9, 0x39d, 0x373, 0x36b, 0x2eb, 0x1bb, 0xfb, 0x3a7, 0x2b7,
     0x277, 0x32f, 0x2af, 0x13f],
    [0x1be, 0x17e, 0x3d5, 0x2f5, 0xfd, 0x3d3, 0x1f3, 0x2db, 0xfb, 0x1e7,
     0x38f, 0x2cf, 0x1cf, 0x19f],
    [0x1be, 0x17e, 0x3d5, 0x2f5, 0xfd, 0x3d3, 0x1f3, 0x2db, 0xfb, 0x1e7,
     0x2cf, 0x1cf, 0x19f, 0x13f] ]

/-- Length of `hrlSolutionsD7MasksList`. -/
theorem hrlSolutionsD7MasksList_length : hrlSolutionsD7MasksList.length = 24 := (rfl)

/-- The 24 HRL-generated degree-7 non-Hirsch ideals in 10 variables from Appendix B
(`fig:solutionsD7` at `0..11` and `fig:solutionsD7_2` at `12..23`). -/
def hrlSolutionsD7 (i : Fin 24) : Finset {s : Finset (Fin 10) // s.card = 7} :=
  familyOfMasks 10 7 hrlSolutionsD7MasksList[i.1]

/-- Definitional formula for `hrlSolutionsD7`. -/
theorem hrlSolutionsD7_def (i : Fin 24) :
    hrlSolutionsD7 i = familyOfMasks 10 7 hrlSolutionsD7MasksList[i.1] := (rfl)

private lemma checkIdeal_hrl_part1 :
    (hrlSolutionsD7MasksList.take 8).all (checkIdeal 10 7 8) = true := by decide

private lemma checkIdeal_hrl_part2 :
    ((hrlSolutionsD7MasksList.drop 8).take 8).all (checkIdeal 10 7 8) = true := by decide

private lemma checkIdeal_hrl_part3 :
    (hrlSolutionsD7MasksList.drop 16).all (checkIdeal 10 7 8) = true := by decide

private lemma checkIdeal_hrlSolutionsD7 (i : Fin 24) :
    checkIdeal 10 7 8 hrlSolutionsD7MasksList[i.1] = true := by
  have hm : hrlSolutionsD7MasksList[i.1] ∈ hrlSolutionsD7MasksList := List.getElem_mem _
  have hm1 : hrlSolutionsD7MasksList[i.1] ∈ hrlSolutionsD7MasksList.take 8 ∨
      hrlSolutionsD7MasksList[i.1] ∈ hrlSolutionsD7MasksList.drop 8 := by
    rwa [← List.mem_append, List.take_append_drop]
  rcases hm1 with h1 | h23
  · exact List.all_eq_true.mp checkIdeal_hrl_part1 _ h1
  · have hm23 : hrlSolutionsD7MasksList[i.1] ∈ (hrlSolutionsD7MasksList.drop 8).take 8 ∨
        hrlSolutionsD7MasksList[i.1] ∈ (hrlSolutionsD7MasksList.drop 8).drop 8 := by
      rwa [← List.mem_append, List.take_append_drop]
    rcases hm23 with h2 | h3
    · exact List.all_eq_true.mp checkIdeal_hrl_part2 _ h2
    · rw [List.drop_drop] at h3
      exact List.all_eq_true.mp checkIdeal_hrl_part3 _ h3

/-- Every ideal in `hrlSolutionsD7` has generator-graph diameter 8. -/
theorem diam_hrlSolutionsD7 (i : Fin 24) :
    (SimpleGraph.generatorGraph (hrlSolutionsD7 i)).diam = 8 :=
  diam_familyOfMasks (checkIdeal_hrlSolutionsD7 i)

/-- Every ideal in `hrlSolutionsD7` is non-Hirsch over every field `k : Type`. -/
theorem isNonHirsch_hrlSolutionsD7 (k : Type) [Field k] (i : Fin 24) :
    IsNonHirsch k (hrlSolutionsD7 i) :=
  isNonHirsch_familyOfMasks (checkIdeal_hrlSolutionsD7 i) (by omega) k

/-- The 9th ideal `hrlSolutionsD7 8` coincides with `appendixEBase` (Appendix E, `0.pdf`). -/
theorem hrlSolutionsD7_eight_eq_appendixEBase : hrlSolutionsD7 8 = appendixEBase := by
  rw [hrlSolutionsD7_def, appendixEBase_def]
  change familyOfMasks 10 7 (hrlSolutionsD7MasksList[8]'(by decide)) =
    familyOfMasks 10 7 appendixEBaseMasks
  have hrev :
      hrlSolutionsD7MasksList[8]'(by decide) = appendixEBaseMasks.reverse := by decide
  rw [hrev, familyOfMasks_reverse]

end AppendixB

/-! ### 6. Non-Vacuity Witnesses -/

section NonVacuity

/-- Unconditional non-vacuity witness for `IsNonHirsch` over `ℚ` with diameter 9. -/
theorem nonvacuous_isNonHirsch :
    ∃ (S : Finset {s : Finset (Fin 10) // s.card = 7}),
      IsNonHirsch ℚ S ∧ (SimpleGraph.generatorGraph S).diam = 9 :=
  ⟨nonHirschD7Diam9, isNonHirsch_nonHirschD7Diam9 ℚ, diam_nonHirschD7Diam9⟩

/-- Field-uniform non-vacuity witness for `IsNonHirsch` over any field `k : Type`. -/
theorem nonvacuous_isNonHirsch_field (k : Type) [Field k] :
    ∃ (S : Finset {s : Finset (Fin 10) // s.card = 7}),
      IsNonHirsch k S ∧ (SimpleGraph.generatorGraph S).diam = 9 :=
  ⟨nonHirschD7Diam9, isNonHirsch_nonHirschD7Diam9 k, diam_nonHirschD7Diam9⟩

end NonVacuity

end Papers.arxiv_2606_22922
