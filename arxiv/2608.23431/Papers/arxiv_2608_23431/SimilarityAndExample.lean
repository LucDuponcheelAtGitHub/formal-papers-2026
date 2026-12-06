module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghislain Fourier, "Makhlin polytopes are
   Demazure string polytopes", arXiv:2608.23431, https://arxiv.org/abs/2608.23431. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23431.Defs
public import PaperLib.RepresentationTheory.Crystal.StringConeSimilarity
public import PaperLib.RepresentationTheory.Crystal.SymplecticWordInversions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.LSPath.Integrality
import TauCeti.RepresentationTheory.LSPath.RootOperator

/-!
# Type B/C Similarity, Rank-3 Example, and Projection Counterexample

Formalization of Section 3 (`\label{sec:similarity}`) of Ghislain Fourier,
*"Makhlin polytopes are Demazure string polytopes"* (`arXiv:2608.23431`), together with the
rank-2 spin counterexample showing that unconstrained prefix projection of string polytopes does
not agree with the Demazure string polytope:

1. **Weighted B/C similarity on polytopes and FFLV coordinates
   (`weighted_similarity_stringPolytope`, `weighted_similarity_demazureStringPolytope`,
   `weighted_similarity_demazureStringPolytope_map`, `truncPrefix_bcSimilarityMap`,
   `bcSimilarityWeight_bLiftWeight`, `gammaFFLVEquiv_image_demazureStringPolytope`)**: transport of
   string polytopes and Demazure string polytopes under the diagonal B/C similarity, commutation
   with prefix projection, and specialization to the Cleusters--Fourier--Lerner Demazure word.
2. **Explicit type `B_5` / `C_5` highest-weight example (`cflDemazureWord_three`,
   `mem_highestWeightRegion_B5_cflDemazureWord_three_iff`,
   `mem_highestWeightRegion_C5_cflDemazureWord_three_iff`, `bcSimilarityMap_cflDemazureWord_three`,
   `bcSimilarityWordEquiv_highestWeightRegion_B5_C5_example`)**: complete 9-inequality
   computation for `n = 3` (`w_3 = (4, 3, 4, 2, 3, 4, 1, 2, 0)` in 0-based Bourbaki indices),
   proved strictly under standard Lean axioms.
3. **Unconstrained-projection counterexample (`ncard_makhlinLatticePts_rankTwo_spin`,
   `errata_unconstrained_projection_counterexample`)**: at `n = 2` and spin weight `\omega_2`, the
   Makhlin polytope contains exactly 4 lattice points, whereas for every reduced longest-element
   extension of `w_2 = [2, 1, 2, 0]` in `B_3`, the unconstrained prefix projection of the string
   polytope contains at least 5 lattice points (including `[0, 0, 0, 1]` from a non-Demazure LS
   path) and hence cannot be unimodularly equivalent to `P_{\mathrm{Mak}}^{B_2}(\omega_2)`, proved
   strictly under standard Lean axioms.
-/

public section

open scoped Matrix
open TauCeti TauCeti.DynkinType TauCeti.LSPath TauCeti.NormalCrystal
open LatticePolytope DemazureString PaperLib.DemazureString PaperLib.LSPath

namespace Papers.arxiv_2608_23431

section WeightedSimilarity

/-- Weighted B/C similarity of string polytopes (`\label{prop:weighted}`) for any reduced word `ω`
of the longest Weyl element in type `B_m` (standard Lean axioms). -/
theorem weighted_similarity_stringPolytope (m : ℕ) (ω : List (Fin m))
    (hred : (weylCoxeterSystem (typeBSimplyConnectedRootDatum m)
      (typeBSimplyConnectedBase m)).IsReduced (typeBWord m ω))
    (hlong : (weylCoxeterSystem (typeBSimplyConnectedRootDatum m)
      (typeBSimplyConnectedBase m)).wordProd (typeBWord m ω) =
        longestWeyl (typeBSimplyConnectedRootDatum m) (typeBSimplyConnectedBase m))
    (η : Fin m → ℤ) :
    bcSimilarityWordEquiv m ω ''
        stringPolytope (typeBSimplyConnectedRootDatum m) (typeBSimplyConnectedBase m)
          (typeBWord m ω) η =
      stringPolytope (typeCSimplyConnectedRootDatum m) (typeCSimplyConnectedBase m)
        (typeCWord m ω) (bcSimilarityWeight m η) :=
  bcSimilarityWordEquiv_image_stringPolytope m ω hred hlong η

/-- Weighted B/C similarity of Demazure string polytopes (`\label{prop:weighted}`) for any prefix
`ω` of a reduced longest-element extension `ω ++ tail` (standard Lean axioms). -/
theorem weighted_similarity_demazureStringPolytope (m : ℕ) (ω tail : List (Fin m))
    (hred : (weylCoxeterSystem (typeBSimplyConnectedRootDatum m)
      (typeBSimplyConnectedBase m)).IsReduced (typeBWord m (ω ++ tail)))
    (hlong : (weylCoxeterSystem (typeBSimplyConnectedRootDatum m)
      (typeBSimplyConnectedBase m)).wordProd (typeBWord m (ω ++ tail)) =
        longestWeyl (typeBSimplyConnectedRootDatum m) (typeBSimplyConnectedBase m))
    (η : Fin m → ℤ) :
    bcSimilarityWordEquiv m ω ''
        demazureStringPolytope (typeBSimplyConnectedRootDatum m) (typeBSimplyConnectedBase m)
          (typeBWord m ω) (typeBWord m tail) η =
      demazureStringPolytope (typeCSimplyConnectedRootDatum m) (typeCSimplyConnectedBase m)
        (typeCWord m ω) (typeCWord m tail) (bcSimilarityWeight m η) := by
  rw [typeBWord_append] at hred hlong
  exact bcSimilarityWordEquiv_image_demazureStringPolytope m ω tail hred hlong η

/-- Direct `Fin ω.length → ℝ` version of weighted B/C similarity for Demazure string polytopes
(standard Lean axioms). -/
theorem weighted_similarity_demazureStringPolytope_map (m : ℕ) (ω tail : List (Fin m))
    (hred : (weylCoxeterSystem (typeBSimplyConnectedRootDatum m)
      (typeBSimplyConnectedBase m)).IsReduced (typeBWord m (ω ++ tail)))
    (hlong : (weylCoxeterSystem (typeBSimplyConnectedRootDatum m)
      (typeBSimplyConnectedBase m)).wordProd (typeBWord m (ω ++ tail)) =
        longestWeyl (typeBSimplyConnectedRootDatum m) (typeBSimplyConnectedBase m))
    (η : Fin m → ℤ) :
    bcSimilarityMap m ω ''
        ((typeBWordCast m ω).symm ''
          demazureStringPolytope (typeBSimplyConnectedRootDatum m) (typeBSimplyConnectedBase m)
            (typeBWord m ω) (typeBWord m tail) η) =
      (typeCWordCast m ω).symm ''
        demazureStringPolytope (typeCSimplyConnectedRootDatum m) (typeCSimplyConnectedBase m)
          (typeCWord m ω) (typeCWord m tail) (bcSimilarityWeight m η) := by
  rw [typeBWord_append] at hred hlong
  exact bcSimilarityMap_image_demazureStringPolytope m ω tail hred hlong η

/-- The diagonal B/C similarity map commutes with prefix projection `truncPrefix` (standard Lean
axioms). -/
theorem truncPrefix_bcSimilarityMap (m : ℕ) (ω tail : List (Fin m))
    (x : Fin (ω ++ tail).length → ℝ) :
    truncPrefix (R := tail.length)
        (bcSimilarityMap m (ω ++ tail) x ∘ Fin.cast List.length_append.symm) =
      bcSimilarityMap m ω
        (truncPrefix (R := tail.length) (x ∘ Fin.cast List.length_append.symm)) := by
  ext k
  simp [truncPrefix_apply, bcSimilarityMap_apply, List.getElem_append_left]

/-- Effect of the B/C similarity weight map on the odd-indexed weight lift
`\widetilde{\lambda}` (standard Lean axioms). -/
theorem bcSimilarityWeight_bLiftWeight (n : ℕ) (lam : Fin n → ℤ) :
    bcSimilarityWeight (2 * n - 1) (bLiftWeight n lam) =
      bLiftWeight n (cWeightOfBWeight n lam) := by
  rw [bLiftWeight_def, bcSimilarityWeight_cflLiftWeight]
  congr 1
  ext i
  rw [cWeightOfBWeight_apply]

/-- Specialization of B/C similarity to the Cleusters--Fourier--Lerner Demazure word in FFLV
coordinates `FFLVIdx n → ℝ` (standard Lean axioms). -/
theorem gammaFFLVEquiv_image_demazureStringPolytope (n : ℕ) (tail : List (Fin (2 * n - 1)))
    (hred : (weylCoxeterSystem (typeBSimplyConnectedRootDatum (2 * n - 1))
      (typeBSimplyConnectedBase (2 * n - 1))).IsReduced
        (typeBWord (2 * n - 1) (cflDemazureWord n ++ tail)))
    (hlong : (weylCoxeterSystem (typeBSimplyConnectedRootDatum (2 * n - 1))
      (typeBSimplyConnectedBase (2 * n - 1))).wordProd
        (typeBWord (2 * n - 1) (cflDemazureWord n ++ tail)) =
          longestWeyl (typeBSimplyConnectedRootDatum (2 * n - 1))
            (typeBSimplyConnectedBase (2 * n - 1)))
    (lam : Fin n → ℤ) :
    gammaFFLVEquiv n ''
        ((cflWordSpaceEquiv n).symm ''
          ((typeBWordCast (2 * n - 1) (cflDemazureWord n)).symm ''
            demazureStringPolytope (typeBSimplyConnectedRootDatum (2 * n - 1))
              (typeBSimplyConnectedBase (2 * n - 1))
              (typeBWord (2 * n - 1) (cflDemazureWord n))
              (typeBWord (2 * n - 1) tail) (bLiftWeight n lam))) =
      (cflWordSpaceEquiv n).symm ''
        ((typeCWordCast (2 * n - 1) (cflDemazureWord n)).symm ''
          demazureStringPolytope (typeCSimplyConnectedRootDatum (2 * n - 1))
            (typeCSimplyConnectedBase (2 * n - 1))
            (typeCWord (2 * n - 1) (cflDemazureWord n))
            (typeCWord (2 * n - 1) tail) (bLiftWeight n (cWeightOfBWeight n lam))) := by
  have hmap := weighted_similarity_demazureStringPolytope_map (2 * n - 1)
    (cflDemazureWord n) tail hred hlong (bLiftWeight n lam)
  rw [bcSimilarityWeight_bLiftWeight] at hmap
  rw [Set.image_image]
  have hcomp :
      (fun x : Fin (cflDemazureWord n).length → ℝ ↦
        gammaFFLVEquiv n ((cflWordSpaceEquiv n).symm x)) =
      fun x ↦ (cflWordSpaceEquiv n).symm (bcSimilarityMap (2 * n - 1) (cflDemazureWord n) x) := by
    ext x c
    rw [gammaFFLVEquiv_def]
    simp
  rw [hcomp, ← Set.image_image, hmap]

end WeightedSimilarity

section ExampleRankThree

/-- Explicit 0-based Bourbaki simple-reflection list for `cflDemazureWord 3` (standard Lean
axioms). -/
theorem cflDemazureWord_three : cflDemazureWord 3 = [4, 3, 4, 2, 3, 4, 1, 2, 0] := by
  rw [cflDemazureWord_def]
  decide

private lemma cflDemazureWord_three_getElem (k : ℕ) (hk : k < (cflDemazureWord 3).length) :
    (cflDemazureWord 3)[k]'hk =
      ([4, 3, 4, 2, 3, 4, 1, 2, 0] : List (Fin 5))[k]'(by
        rw [length_cflDemazureWord] at hk; exact hk) := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, cflDemazureWord_three]

private lemma typeB5_coroot'_bLiftWeight (a : Fin 3 → ℤ) (i : Fin 5) :
    (typeBSimplyConnectedRootDatum 5).coroot' (typeBSimpleIndex 5 i) (bLiftWeight 3 a) =
      if i.1 = 0 then a 0 else if i.1 = 2 then a 1 else if i.1 = 4 then a 2 else 0 := by
  rw [LinearMap.flip_apply, toLinearMap_typeBSimplyConnectedRootDatum, coroot_typeBSimpleIndex,
    dotProduct_single, mul_one, bLiftWeight_apply]
  fin_cases i
  · simpa using cflLiftWeight_even 3 a 0
  · simpa using cflLiftWeight_odd 3 a 0 (by decide)
  · simpa using cflLiftWeight_even 3 a 1
  · simpa using cflLiftWeight_odd 3 a 1 (by decide)
  · simpa using cflLiftWeight_even 3 a 2

private lemma typeC5_coroot'_bLiftWeight (a : Fin 3 → ℤ) (i : Fin 5) :
    (typeCSimplyConnectedRootDatum 5).coroot' (typeCSimpleIndex 5 i)
        (bLiftWeight 3 (cWeightOfBWeight 3 a)) =
      if i.1 = 0 then 2 * a 0 else if i.1 = 2 then 2 * a 1 else if i.1 = 4 then a 2 else 0 := by
  rw [LinearMap.flip_apply, toLinearMap_typeCSimplyConnectedRootDatum, coroot_typeCSimpleIndex,
    dotProduct_single, mul_one, bLiftWeight_apply]
  fin_cases i
  · simpa [cWeightOfBWeight_apply] using cflLiftWeight_even 3 (cWeightOfBWeight 3 a) 0
  · simpa using cflLiftWeight_odd 3 (cWeightOfBWeight 3 a) 0 (by decide)
  · simpa [cWeightOfBWeight_apply] using cflLiftWeight_even 3 (cWeightOfBWeight 3 a) 1
  · simpa using cflLiftWeight_odd 3 (cWeightOfBWeight 3 a) 1 (by decide)
  · simpa [cWeightOfBWeight_apply] using cflLiftWeight_even 3 (cWeightOfBWeight 3 a) 2

private lemma typeB5_cartan_eval (i j : Fin 5) :
    (typeBSimplyConnectedRootDatum 5).coroot' (typeBSimpleIndex 5 i)
        ((typeBSimplyConnectedRootDatum 5).root (typeBSimpleIndex 5 j)) =
      CartanMatrix.B 5 j i := by
  rw [LinearMap.flip_apply, toLinearMap_typeBSimplyConnectedRootDatum, root_typeBSimpleIndex,
    coroot_typeBSimpleIndex, dotProduct_single, mul_one]

private lemma typeC5_cartan_eval (i j : Fin 5) :
    (typeCSimplyConnectedRootDatum 5).coroot' (typeCSimpleIndex 5 i)
        ((typeCSimplyConnectedRootDatum 5).root (typeCSimpleIndex 5 j)) =
      CartanMatrix.C 5 j i := by
  rw [LinearMap.flip_apply, toLinearMap_typeCSimplyConnectedRootDatum, root_typeCSimpleIndex,
    coroot_typeCSimpleIndex, dotProduct_single, mul_one]

private lemma fin_nine_forall_iff {n : ℕ} (hn : n = 9) (P : Fin n → Prop) :
    (∀ k : Fin n, P k) ↔
      P ⟨0, by omega⟩ ∧ P ⟨1, by omega⟩ ∧ P ⟨2, by omega⟩ ∧ P ⟨3, by omega⟩ ∧
        P ⟨4, by omega⟩ ∧ P ⟨5, by omega⟩ ∧ P ⟨6, by omega⟩ ∧ P ⟨7, by omega⟩ ∧
        P ⟨8, by omega⟩ := by
  constructor
  · intro h
    exact ⟨h _, h _, h _, h _, h _, h _, h _, h _, h _⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ k
    subst hn
    fin_cases k <;> assumption

private lemma sum_filter_gt_nine {n : ℕ} (hn : n = 9) (f : Fin n → ℝ) (k : ℕ) (hk : k < n) :
    ∑ j ∈ Finset.univ.filter ((⟨k, hk⟩ : Fin n) < ·), f j =
      ∑ j : Fin 9, if k < j.1 then f ⟨j.1, by omega⟩ else 0 := by
  subst hn
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext j
  simp [Fin.lt_def]

private lemma bcSimilarityFactor_word3 (k : ℕ) (hk : k < (cflDemazureWord 3).length) :
    bcSimilarityFactor 5 ((cflDemazureWord 3)[k]'hk) =
      if k = 0 ∨ k = 2 ∨ k = 5 then 1 else 2 := by
  rw [cflDemazureWord_three_getElem k hk, bcSimilarityFactor_def]
  have hk9 : k < 9 := by rw [length_cflDemazureWord] at hk; exact hk
  have hl : ∀ (i : ℕ) (hi : i < ([4, 3, 4, 2, 3, 4, 1, 2, 0] : List (Fin 5)).length),
      (if (([4, 3, 4, 2, 3, 4, 1, 2, 0] : List (Fin 5))[i]'hi : ℕ) + 1 < 5 then 2 else 1) =
        if i = 0 ∨ i = 2 ∨ i = 5 then 1 else 2 := by
    intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [List.getElem_cons_zero, List.getElem_cons_succ]
  exact hl k _

/-- Explicit 9-inequality description of the type `B_5` highest-weight region along
`cflDemazureWord 3` for `a_1 ω_1 + a_2 ω_3 + a_3 ω_5` (standard Lean axioms). -/
theorem mem_highestWeightRegion_B5_cflDemazureWord_three_iff (a : Fin 3 → ℤ)
    (t : Fin (typeBWord 5 (cflDemazureWord 3)).length → ℝ) :
    t ∈ highestWeightRegion (typeBSimplyConnectedRootDatum 5) (typeBSimplyConnectedBase 5)
        (typeBWord 5 (cflDemazureWord 3)) (bLiftWeight 3 a) ↔
      t ⟨0, by rw [length_typeBWord, length_cflDemazureWord]; decide⟩ ≤
        (a 2 : ℝ) +
          2 * t ⟨1, by rw [length_typeBWord, length_cflDemazureWord]; decide⟩ -
          2 * t ⟨2, by rw [length_typeBWord, length_cflDemazureWord]; decide⟩ +
          2 * t ⟨4, by rw [length_typeBWord, length_cflDemazureWord]; decide⟩ -
          2 * t ⟨5, by rw [length_typeBWord, length_cflDemazureWord]; decide⟩ ∧
      t ⟨1, by rw [length_typeBWord, length_cflDemazureWord]; decide⟩ ≤
        t ⟨2, by rw [length_typeBWord, length_cflDemazureWord]; decide⟩ +
          t ⟨3, by rw [length_typeBWord, length_cflDemazureWord]; decide⟩ -
          2 * t ⟨4, by rw [length_typeBWord, length_cflDemazureWord]; decide⟩ +
          t ⟨5, by rw [length_typeBWord, length_cflDemazureWord]; decide⟩ +
          t ⟨7, by rw [length_typeBWord, length_cflDemazureWord]; decide⟩ ∧
      t ⟨2, by rw [length_typeBWord, length_cflDemazureWord]; decide⟩ ≤
        (a 2 : ℝ) +
          2 * t ⟨4, by rw [length_typeBWord, length_cflDemazureWord]; decide⟩ -
          2 * t ⟨5, by rw [length_typeBWord, length_cflDemazureWord]; decide⟩ ∧
      t ⟨3, by rw [length_typeBWord, length_cflDemazureWord]; decide⟩ ≤
        (a 1 : ℝ) + t ⟨4, by rw [length_typeBWord, length_cflDemazureWord]; decide⟩ +
          t ⟨6, by rw [length_typeBWord, length_cflDemazureWord]; decide⟩ -
          2 * t ⟨7, by rw [length_typeBWord, length_cflDemazureWord]; decide⟩ ∧
      t ⟨4, by rw [length_typeBWord, length_cflDemazureWord]; decide⟩ ≤
        t ⟨5, by rw [length_typeBWord, length_cflDemazureWord]; decide⟩ +
          t ⟨7, by rw [length_typeBWord, length_cflDemazureWord]; decide⟩ ∧
      t ⟨5, by rw [length_typeBWord, length_cflDemazureWord]; decide⟩ ≤ (a 2 : ℝ) ∧
      t ⟨6, by rw [length_typeBWord, length_cflDemazureWord]; decide⟩ ≤
        t ⟨7, by rw [length_typeBWord, length_cflDemazureWord]; decide⟩ +
          t ⟨8, by rw [length_typeBWord, length_cflDemazureWord]; decide⟩ ∧
      t ⟨7, by rw [length_typeBWord, length_cflDemazureWord]; decide⟩ ≤ (a 1 : ℝ) ∧
      t ⟨8, by rw [length_typeBWord, length_cflDemazureWord]; decide⟩ ≤ (a 0 : ℝ) := by
  rw [mem_highestWeightRegion_iff]
  have hlen : (typeBWord 5 (cflDemazureWord 3)).length = 9 := by
    rw [length_typeBWord, length_cflDemazureWord]; decide
  rw [fin_nine_forall_iff hlen]
  simp only [Fin.getElem_fin, getElem_typeBWord, coe_typeBSimpleSupport]
  have heval (k : ℕ) (hk : k < (typeBWord 5 (cflDemazureWord 3)).length) :
      ((typeBSimplyConnectedRootDatum 5).coroot'
          (typeBSimpleIndex 5
            ((cflDemazureWord 3)[k]'(by rw [← length_typeBWord 5]; exact hk)))
          (bLiftWeight 3 a) : ℝ) -
        ∑ j ∈ Finset.univ.filter ((⟨k, hk⟩ : Fin _) < ·),
          ((typeBSimplyConnectedRootDatum 5).coroot'
            (typeBSimpleIndex 5
              ((cflDemazureWord 3)[k]'(by rw [← length_typeBWord 5]; exact hk)))
            ((typeBSimplyConnectedRootDatum 5).root
              (typeBSimpleIndex 5
                ((cflDemazureWord 3)[j.1]'(by rw [← length_typeBWord 5]; exact j.2)))) : ℝ) *
            t j =
      ((typeBSimplyConnectedRootDatum 5).coroot'
          (typeBSimpleIndex 5
            (([4, 3, 4, 2, 3, 4, 1, 2, 0] : List (Fin 5))[k]'(by rw [hlen] at hk; exact hk)))
          (bLiftWeight 3 a) : ℝ) -
        ∑ j : Fin 9,
          if k < j.1 then
            (CartanMatrix.B 5
              (([4, 3, 4, 2, 3, 4, 1, 2, 0] : List (Fin 5))[j.1]'j.2)
              (([4, 3, 4, 2, 3, 4, 1, 2, 0] : List (Fin 5))[k]'(by rw [hlen] at hk; exact hk)) :
                ℝ) *
              t ⟨j.1, by rw [hlen]; exact j.2⟩
          else 0 := by
    have hk' : k < (cflDemazureWord 3).length := by rw [← length_typeBWord 5]; exact hk
    rw [cflDemazureWord_three_getElem k hk', sum_filter_gt_nine hlen]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · have hj' : (j : ℕ) < (cflDemazureWord 3).length := by
        rw [← length_typeBWord 5, hlen]; exact j.2
      rw [typeB5_cartan_eval, cflDemazureWord_three_getElem j.1 hj']
    · rfl
  simp_rw [heval]
  simp only [typeB5_coroot'_bLiftWeight, Fin.sum_univ_succ, Fin.sum_univ_zero,
    CartanMatrix.B, Matrix.of_apply]
  norm_num
  constructor <;> intro h <;> rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Explicit 9-inequality description of the type `C_5` highest-weight region along
`cflDemazureWord 3` for `2a_1 ω_1 + 2a_2 ω_3 + a_3 ω_5` (standard Lean axioms). -/
theorem mem_highestWeightRegion_C5_cflDemazureWord_three_iff (a : Fin 3 → ℤ)
    (x : Fin (typeCWord 5 (cflDemazureWord 3)).length → ℝ) :
    x ∈ highestWeightRegion (typeCSimplyConnectedRootDatum 5) (typeCSimplyConnectedBase 5)
        (typeCWord 5 (cflDemazureWord 3)) (bLiftWeight 3 (cWeightOfBWeight 3 a)) ↔
      x ⟨0, by rw [length_typeCWord, length_cflDemazureWord]; decide⟩ ≤
        (a 2 : ℝ) +
          x ⟨1, by rw [length_typeCWord, length_cflDemazureWord]; decide⟩ -
          2 * x ⟨2, by rw [length_typeCWord, length_cflDemazureWord]; decide⟩ +
          x ⟨4, by rw [length_typeCWord, length_cflDemazureWord]; decide⟩ -
          2 * x ⟨5, by rw [length_typeCWord, length_cflDemazureWord]; decide⟩ ∧
      x ⟨1, by rw [length_typeCWord, length_cflDemazureWord]; decide⟩ ≤
        2 * x ⟨2, by rw [length_typeCWord, length_cflDemazureWord]; decide⟩ +
          x ⟨3, by rw [length_typeCWord, length_cflDemazureWord]; decide⟩ -
          2 * x ⟨4, by rw [length_typeCWord, length_cflDemazureWord]; decide⟩ +
          2 * x ⟨5, by rw [length_typeCWord, length_cflDemazureWord]; decide⟩ +
          x ⟨7, by rw [length_typeCWord, length_cflDemazureWord]; decide⟩ ∧
      x ⟨2, by rw [length_typeCWord, length_cflDemazureWord]; decide⟩ ≤
        (a 2 : ℝ) +
          x ⟨4, by rw [length_typeCWord, length_cflDemazureWord]; decide⟩ -
          2 * x ⟨5, by rw [length_typeCWord, length_cflDemazureWord]; decide⟩ ∧
      x ⟨3, by rw [length_typeCWord, length_cflDemazureWord]; decide⟩ ≤
        2 * (a 1 : ℝ) + x ⟨4, by rw [length_typeCWord, length_cflDemazureWord]; decide⟩ +
          x ⟨6, by rw [length_typeCWord, length_cflDemazureWord]; decide⟩ -
          2 * x ⟨7, by rw [length_typeCWord, length_cflDemazureWord]; decide⟩ ∧
      x ⟨4, by rw [length_typeCWord, length_cflDemazureWord]; decide⟩ ≤
        2 * x ⟨5, by rw [length_typeCWord, length_cflDemazureWord]; decide⟩ +
          x ⟨7, by rw [length_typeCWord, length_cflDemazureWord]; decide⟩ ∧
      x ⟨5, by rw [length_typeCWord, length_cflDemazureWord]; decide⟩ ≤ (a 2 : ℝ) ∧
      x ⟨6, by rw [length_typeCWord, length_cflDemazureWord]; decide⟩ ≤
        x ⟨7, by rw [length_typeCWord, length_cflDemazureWord]; decide⟩ +
          x ⟨8, by rw [length_typeCWord, length_cflDemazureWord]; decide⟩ ∧
      x ⟨7, by rw [length_typeCWord, length_cflDemazureWord]; decide⟩ ≤ 2 * (a 1 : ℝ) ∧
      x ⟨8, by rw [length_typeCWord, length_cflDemazureWord]; decide⟩ ≤ 2 * (a 0 : ℝ) := by
  rw [mem_highestWeightRegion_iff]
  have hlen : (typeCWord 5 (cflDemazureWord 3)).length = 9 := by
    rw [length_typeCWord, length_cflDemazureWord]; decide
  rw [fin_nine_forall_iff hlen]
  simp only [Fin.getElem_fin, getElem_typeCWord, coe_typeCSimpleSupport]
  have heval (k : ℕ) (hk : k < (typeCWord 5 (cflDemazureWord 3)).length) :
      ((typeCSimplyConnectedRootDatum 5).coroot'
          (typeCSimpleIndex 5
            ((cflDemazureWord 3)[k]'(by rw [← length_typeCWord 5]; exact hk)))
          (bLiftWeight 3 (cWeightOfBWeight 3 a)) : ℝ) -
        ∑ j ∈ Finset.univ.filter ((⟨k, hk⟩ : Fin _) < ·),
          ((typeCSimplyConnectedRootDatum 5).coroot'
            (typeCSimpleIndex 5
              ((cflDemazureWord 3)[k]'(by rw [← length_typeCWord 5]; exact hk)))
            ((typeCSimplyConnectedRootDatum 5).root
              (typeCSimpleIndex 5
                ((cflDemazureWord 3)[j.1]'(by rw [← length_typeCWord 5]; exact j.2)))) : ℝ) *
            x j =
      ((typeCSimplyConnectedRootDatum 5).coroot'
          (typeCSimpleIndex 5
            (([4, 3, 4, 2, 3, 4, 1, 2, 0] : List (Fin 5))[k]'(by rw [hlen] at hk; exact hk)))
          (bLiftWeight 3 (cWeightOfBWeight 3 a)) : ℝ) -
        ∑ j : Fin 9,
          if k < j.1 then
            (CartanMatrix.C 5
              (([4, 3, 4, 2, 3, 4, 1, 2, 0] : List (Fin 5))[j.1]'j.2)
              (([4, 3, 4, 2, 3, 4, 1, 2, 0] : List (Fin 5))[k]'(by rw [hlen] at hk; exact hk)) :
                ℝ) *
              x ⟨j.1, by rw [hlen]; exact j.2⟩
          else 0 := by
    have hk' : k < (cflDemazureWord 3).length := by rw [← length_typeCWord 5]; exact hk
    rw [cflDemazureWord_three_getElem k hk', sum_filter_gt_nine hlen]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · have hj' : (j : ℕ) < (cflDemazureWord 3).length := by
        rw [← length_typeCWord 5, hlen]; exact j.2
      rw [typeC5_cartan_eval, cflDemazureWord_three_getElem j.1 hj']
    · rfl
  simp_rw [heval]
  simp only [typeC5_coroot'_bLiftWeight, Fin.sum_univ_succ, Fin.sum_univ_zero,
    CartanMatrix.C, Matrix.of_apply]
  norm_num
  constructor <;> intro h <;> rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Coordinatewise evaluation of `bcSimilarityMap 5 (cflDemazureWord 3)` at indices `0..8`
(standard Lean axioms). -/
theorem bcSimilarityMap_cflDemazureWord_three (t : Fin (cflDemazureWord 3).length → ℝ) :
    bcSimilarityMap 5 (cflDemazureWord 3) t ⟨0, by rw [length_cflDemazureWord]; decide⟩ =
        t ⟨0, by rw [length_cflDemazureWord]; decide⟩ ∧
      bcSimilarityMap 5 (cflDemazureWord 3) t ⟨1, by rw [length_cflDemazureWord]; decide⟩ =
        2 * t ⟨1, by rw [length_cflDemazureWord]; decide⟩ ∧
      bcSimilarityMap 5 (cflDemazureWord 3) t ⟨2, by rw [length_cflDemazureWord]; decide⟩ =
        t ⟨2, by rw [length_cflDemazureWord]; decide⟩ ∧
      bcSimilarityMap 5 (cflDemazureWord 3) t ⟨3, by rw [length_cflDemazureWord]; decide⟩ =
        2 * t ⟨3, by rw [length_cflDemazureWord]; decide⟩ ∧
      bcSimilarityMap 5 (cflDemazureWord 3) t ⟨4, by rw [length_cflDemazureWord]; decide⟩ =
        2 * t ⟨4, by rw [length_cflDemazureWord]; decide⟩ ∧
      bcSimilarityMap 5 (cflDemazureWord 3) t ⟨5, by rw [length_cflDemazureWord]; decide⟩ =
        t ⟨5, by rw [length_cflDemazureWord]; decide⟩ ∧
      bcSimilarityMap 5 (cflDemazureWord 3) t ⟨6, by rw [length_cflDemazureWord]; decide⟩ =
        2 * t ⟨6, by rw [length_cflDemazureWord]; decide⟩ ∧
      bcSimilarityMap 5 (cflDemazureWord 3) t ⟨7, by rw [length_cflDemazureWord]; decide⟩ =
        2 * t ⟨7, by rw [length_cflDemazureWord]; decide⟩ ∧
      bcSimilarityMap 5 (cflDemazureWord 3) t ⟨8, by rw [length_cflDemazureWord]; decide⟩ =
        2 * t ⟨8, by rw [length_cflDemazureWord]; decide⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [bcSimilarityMap_apply]; rw [bcSimilarityFactor_word3]; norm_num)

/-- Direct equivalence of the rank-3 highest-weight regions in types `B_5` and `C_5`
(`\label{ex:weightsB3}`) under `bcSimilarityWordEquiv 5 (cflDemazureWord 3)` (standard Lean
axioms). -/
theorem bcSimilarityWordEquiv_highestWeightRegion_B5_C5_example (a : Fin 3 → ℤ) :
    bcSimilarityWordEquiv 5 (cflDemazureWord 3) ''
        highestWeightRegion (typeBSimplyConnectedRootDatum 5) (typeBSimplyConnectedBase 5)
          (typeBWord 5 (cflDemazureWord 3)) (bLiftWeight 3 a) =
      highestWeightRegion (typeCSimplyConnectedRootDatum 5) (typeCSimplyConnectedBase 5)
        (typeCWord 5 (cflDemazureWord 3)) (bLiftWeight 3 (cWeightOfBWeight 3 a)) := by
  rw [bcSimilarityWordEquiv_image_highestWeightRegion]
  congr 1
  exact bcSimilarityWeight_bLiftWeight 3 a

end ExampleRankThree

section ProjectionCounterexample

private def r2c0 : FFLVIdx 2 := ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, by decide⟩
private def r2c1 : FFLVIdx 2 := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide⟩
private def r2c2 : FFLVIdx 2 := ⟨⟨1, by decide⟩, ⟨1, by decide⟩, by decide, by decide⟩
private def r2c3 : FFLVIdx 2 := ⟨⟨0, by decide⟩, ⟨0, by decide⟩, by decide, by decide⟩

private lemma fflvIdx2_ne_of {c₁ c₂ : FFLVIdx 2}
    (h : ((c₁.row : ℕ), (c₁.col : ℕ)) ≠ ((c₂.row : ℕ), (c₂.col : ℕ))) : c₁ ≠ c₂ :=
  fun heq ↦ h (by rw [heq])

private lemma r2c0_short : r2c0.isShortDiag := by
  rw [FFLVIdx.isShortDiag_iff]; simp [r2c0]

private lemma r2c2_short : r2c2.isShortDiag := by
  rw [FFLVIdx.isShortDiag_iff]; simp [r2c2]

private lemma fflvIdx2_cases (c : FFLVIdx 2) :
    c = r2c0 ∨ c = r2c1 ∨ c = r2c2 ∨ c = r2c3 := by
  rcases c with ⟨⟨r, hr⟩, ⟨col, hcol⟩, hle, hsum⟩
  interval_cases r <;> interval_cases col <;> try (dsimp at hle hsum; omega)
  · right; right; right; rfl
  · right; left; rfl
  · left; rfl
  · right; right; left; rfl

private lemma mem_makhlinLatticePts_rankTwo_spin_iff (z : FFLVIdx 2 → ℤ) :
    z ∈ makhlinLatticePts 2 (Pi.single 1 1) ↔
      z r2c3 = 0 ∧ z r2c1 = 0 ∧ (z r2c0 = 0 ∨ z r2c0 = 1) ∧ (z r2c2 = 0 ∨ z r2c2 = 1) := by
  rw [mem_makhlinLatticePts_iff, mem_makhlinPolytope_iff]
  let lamR : Fin 2 → ℝ := fun i ↦ ((Pi.single 1 1 : Fin 2 → ℤ) i : ℝ)
  constructor
  · rintro ⟨hnonneg, hdyck⟩
    have hz_nonneg : ∀ c, 0 ≤ z c := fun c ↦ by
      have h := hnonneg c
      rw [intCast_apply] at h
      exact_mod_cast h
    let p3 : SymplecticDyckPath 2 :=
      ⟨[r2c3], by decide, by decide, List.isChain_singleton _, Or.inl rfl⟩
    have hp3 := hdyck p3
    have hsum3 : dyckSumB p3 (intCast z) = (z r2c3 : ℝ) := by
      simp [p3, dyckSumB_def, r2c3, FFLVIdx.isShortDiag_iff]
    have hbd3 : dyckBoundB lamR p3 = 0 := by
      rw [dyckBoundB_def, SymplecticDyckPath.startRow_def, SymplecticDyckPath.startCell_def,
        SymplecticDyckPath.endCell_def]
      dsimp only [p3]
      simp [r2c3, Finset.sum_filter, lamR]
    have hc3_le : z r2c3 ≤ 0 := by exact_mod_cast (hsum3 ▸ hbd3 ▸ hp3)
    have hc3 : z r2c3 = 0 := le_antisymm hc3_le (hz_nonneg r2c3)
    let p0 : SymplecticDyckPath 2 :=
      ⟨[r2c3, r2c1, r2c0], by decide, by decide, by decide, Or.inr (by decide)⟩
    have hp0 := hdyck p0
    have hsum0 : dyckSumB p0 (intCast z) = (z r2c1 : ℝ) + (1 / 2 : ℝ) * (z r2c0 : ℝ) := by
      simp only [p0, dyckSumB_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, dyckWeightB_apply, intCast_apply]
      have h3 : ¬ r2c3.isShortDiag := by rw [FFLVIdx.isShortDiag_iff]; simp [r2c3]
      have h1 : ¬ r2c1.isShortDiag := by rw [FFLVIdx.isShortDiag_iff]; simp [r2c1]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h3),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd r2c0_short h), hc3]
      norm_num
    have hbd0 : dyckBoundB lamR p0 = (1 / 2 : ℝ) := by
      rw [dyckBoundB_def, SymplecticDyckPath.startRow_def, SymplecticDyckPath.startCell_def,
        SymplecticDyckPath.endCell_def]
      dsimp only [p0]
      simp [r2c3, r2c0, Finset.sum_filter, lamR]
    have hc1_le : (z r2c1 : ℝ) ≤ (1 / 2 : ℝ) := by
      have := hz_nonneg r2c0
      linarith [show (0 : ℝ) ≤ (z r2c0 : ℝ) by exact_mod_cast this]
    have hc1 : z r2c1 = 0 := by
      have h1 : z r2c1 ≤ 0 := by
        by_contra hgt
        have : (1 : ℝ) ≤ (z r2c1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ z r2c1)
        linarith
      exact le_antisymm h1 (hz_nonneg r2c1)
    have hc0_le : z r2c0 ≤ 1 := by
      have hc1R : (z r2c1 : ℝ) = 0 := by exact_mod_cast hc1
      have : (1 / 2 : ℝ) * (z r2c0 : ℝ) ≤ (1 / 2 : ℝ) := by linarith
      exact_mod_cast (by linarith : (z r2c0 : ℝ) ≤ 1)
    let p2 : SymplecticDyckPath 2 :=
      ⟨[r2c2], by decide, by decide, List.isChain_singleton _, Or.inl rfl⟩
    have hp2 := hdyck p2
    have hsum2 : dyckSumB p2 (intCast z) = (1 / 2 : ℝ) * (z r2c2 : ℝ) := by
      simp [p2, dyckSumB_def, r2c2, FFLVIdx.isShortDiag_iff]
    have hbd2 : dyckBoundB lamR p2 = (1 / 2 : ℝ) := by
      rw [dyckBoundB_def, SymplecticDyckPath.startRow_def, SymplecticDyckPath.startCell_def,
        SymplecticDyckPath.endCell_def]
      dsimp only [p2]
      simp [r2c2, Finset.sum_filter, Fin.sum_univ_two, lamR]
    have hc2_le : z r2c2 ≤ 1 := by exact_mod_cast (by linarith : (z r2c2 : ℝ) ≤ 1)
    refine ⟨hc3, hc1, by have := hz_nonneg r2c0; omega, by have := hz_nonneg r2c2; omega⟩
  · rintro ⟨hc3, hc1, hc0, hc2⟩
    refine ⟨fun c ↦ ?_, fun p ↦ ?_⟩
    · rw [intCast_apply, Int.cast_nonneg_iff]
      rcases fflvIdx2_cases c with rfl | rfl | rfl | rfl
      · rcases hc0 with h | h <;> simp [h]
      · simp [hc1]
      · rcases hc2 with h | h <;> simp [h]
      · simp [hc3]
    · have hnot_both : ¬ (r2c0 ∈ p.cells ∧ r2c2 ∈ p.cells) := by
        rintro ⟨h0, h2⟩
        have hpw := List.pairwise_iff_getElem.mp (isChain_dyckStep_pairwise_coordLe p.isChain)
        obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp h0
        obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp h2
        rcases lt_trichotomy i j with hij | rfl | hji
        · have hle := hpw i j hi hj hij
          rw [hi_eq, hj_eq] at hle
          have hcol : (r2c0.col : ℕ) ≤ r2c2.col := hle.2
          simp [r2c0, r2c2] at hcol
        · exact absurd (hi_eq.symm.trans hj_eq) (fflvIdx2_ne_of (by simp [r2c0, r2c2]))
        · have hle := hpw j i hj hi hji
          rw [hi_eq, hj_eq] at hle
          have hrow : (r2c2.row : ℕ) ≤ r2c0.row := hle.1
          simp [r2c0, r2c2] at hrow
      have hterm_zero : ∀ c ∈ p.cells, c ≠ r2c0 → c ≠ r2c2 →
          dyckWeightB c * intCast z c = 0 := fun c _ h0 h2 ↦ by
        rcases fflvIdx2_cases c with rfl | rfl | rfl | rfl
        · exact absurd rfl h0
        · simp [hc1]
        · exact absurd rfl h2
        · simp [hc3]
      have hsum_le : dyckSumB p (intCast z) ≤
          if (r2c0 ∈ p.cells ∨ r2c2 ∈ p.cells) then (1 / 2 : ℝ) else 0 := by
        have hnodup := p.nodup
        have haux : ∀ l : List (FFLVIdx 2), l.Nodup → ¬ (r2c0 ∈ l ∧ r2c2 ∈ l) →
            (∀ c ∈ l, c ≠ r2c0 → c ≠ r2c2 → dyckWeightB c * intCast z c = 0) →
            (l.map fun c ↦ dyckWeightB c * intCast z c).sum ≤
              if (r2c0 ∈ l ∨ r2c2 ∈ l) then (1 / 2 : ℝ) else 0 := by
          intro l hl_nd hl_nb hl_z
          induction l with
          | nil => simp
          | cons a as ih =>
            rw [List.nodup_cons] at hl_nd
            simp only [List.map_cons, List.sum_cons]
            have ih' := ih hl_nd.2 (fun ⟨h0, h2⟩ ↦ hl_nb ⟨List.mem_cons_of_mem _ h0,
              List.mem_cons_of_mem _ h2⟩) (fun c hc ↦ hl_z c (List.mem_cons_of_mem _ hc))
            by_cases ha0 : a = r2c0
            · subst ha0
              have h0na : r2c0 ∉ as := hl_nd.1
              have h2na : r2c2 ∉ as :=
                fun h2 ↦ hl_nb ⟨List.mem_cons_self, List.mem_cons_of_mem _ h2⟩
              have heq0 : (as.map fun c ↦ dyckWeightB c * intCast z c).sum ≤ 0 := by
                simpa [h0na, h2na] using ih'
              have hw0 : dyckWeightB r2c0 * intCast z r2c0 ≤ 1 / 2 := by
                have hdw : dyckWeightB r2c0 = 1 / 2 := by
                  rw [dyckWeightB_apply, ite_eq_left_iff.mpr (fun h ↦ absurd r2c0_short h)]
                rw [hdw, intCast_apply]
                rcases hc0 with h | h <;> simp [h]
              rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (Or.inl List.mem_cons_self) hnot]
              linarith
            · by_cases ha2 : a = r2c2
              · subst ha2
                have h2na : r2c2 ∉ as := hl_nd.1
                have h0na : r2c0 ∉ as :=
                  fun h0 ↦ hl_nb ⟨List.mem_cons_of_mem _ h0, List.mem_cons_self⟩
                have heq0 : (as.map fun c ↦ dyckWeightB c * intCast z c).sum ≤ 0 := by
                  simpa [h0na, h2na] using ih'
                have hw2 : dyckWeightB r2c2 * intCast z r2c2 ≤ 1 / 2 := by
                  have hdw : dyckWeightB r2c2 = 1 / 2 := by
                    rw [dyckWeightB_apply, ite_eq_left_iff.mpr (fun h ↦ absurd r2c2_short h)]
                  rw [hdw, intCast_apply]
                  rcases hc2 with h | h <;> simp [h]
                rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (Or.inr List.mem_cons_self) hnot]
                linarith
              · have haz : dyckWeightB a * intCast z a = 0 := hl_z a List.mem_cons_self ha0 ha2
                rw [haz, zero_add]
                have hmem_iff :
                    (r2c0 ∈ a :: as ∨ r2c2 ∈ a :: as) ↔ (r2c0 ∈ as ∨ r2c2 ∈ as) := by
                  simp [ha0, ha2, eq_comm]
                simp only [hmem_iff]
                exact ih'
        rw [dyckSumB_def]
        exact haux p.cells hnodup hnot_both hterm_zero
      by_cases hex : r2c0 ∈ p.cells ∨ r2c2 ∈ p.cells
      · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hex hnot] at hsum_le
        have hsum_end : (p.endCell.row : ℕ) + p.endCell.col = 2 := by
          have hend_le : (p.endCell.row : ℕ) + p.endCell.col ≤ 2 := p.endCell.sum_le
          rcases hex with h0 | h2
          · have hbd := p.coord_bounds h0
            have h0v : (r2c0.row : ℕ) + r2c0.col = 2 := rfl
            omega
          · have hbd := p.coord_bounds h2
            have h2v : (r2c2.row : ℕ) + r2c2.col = 2 := rfl
            omega
        have hnot_cond : ¬ ((p.endCell.row : ℕ) = p.endCell.col ∧ (p.endCell.row : ℕ) + 1 < 2) := by
          rintro ⟨h1, h2⟩
          omega
        have hbd : dyckBoundB lamR p = (1 / 2 : ℝ) := by
          rw [dyckBoundB_def]
          dsimp only
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_cond, dite_eq_left (by decide)]
          have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin 2 ↦
              p.startRow ≤ (k : ℕ) ∧ (k : ℕ) + 1 < 2), lamR k = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            have hk0 : k = 0 := Fin.ext (by omega)
            simp [hk0, lamR]
          rw [hzero, zero_add]
          simp [lamR]
        linarith
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hex] at hsum_le
        have hbd : 0 ≤ dyckBoundB lamR p :=
          dyckBoundB_nonneg (fun i ↦ by fin_cases i <;> simp [lamR]) p
        linarith

/-- At `n = 2` and spin weight `\omega_2^{B_2}`, Makhlin's polytope contains exactly 4 integer
lattice points, supported in `{0, 1}` on the short-diagonal cells `(0, 2)` and `(1, 1)`
(standard Lean axioms). -/
theorem ncard_makhlinLatticePts_rankTwo_spin :
    (makhlinLatticePts 2 (Pi.single 1 1)).ncard = 4 := by
  let f : Fin 2 × Fin 2 → (FFLVIdx 2 → ℤ) := fun p c ↦
    if c = r2c0 then (p.1 : ℤ) else if c = r2c2 then (p.2 : ℤ) else 0
  have hf_inj : Function.Injective f := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have h0 := congrFun h r2c0
    have h2 := congrFun h r2c2
    have hne : r2c2 ≠ r2c0 := fflvIdx2_ne_of (by simp [r2c0, r2c2])
    simp only [f, ↓reduceIte, hne] at h0 h2
    exact Prod.ext (Fin.ext (by exact_mod_cast h0)) (Fin.ext (by exact_mod_cast h2))
  have himg : makhlinLatticePts 2 (Pi.single 1 1) = f '' Set.univ := by
    ext z
    rw [mem_makhlinLatticePts_rankTwo_spin_iff, Set.mem_image]
    constructor
    · rintro ⟨hc3, hc1, hc0, hc2⟩
      let a : Fin 2 := if z r2c0 = 0 then 0 else 1
      let b : Fin 2 := if z r2c2 = 0 then 0 else 1
      refine ⟨(a, b), Set.mem_univ _, ?_⟩
      ext c
      rcases fflvIdx2_cases c with rfl | rfl | rfl | rfl
      · suffices (a : ℤ) = z r2c0 by simpa [f]
        dsimp only [a]; rcases hc0 with h | h <;> simp [h]
      · have hne1 : r2c1 ≠ r2c0 := fflvIdx2_ne_of (by simp [r2c1, r2c0])
        have hne2 : r2c1 ≠ r2c2 := fflvIdx2_ne_of (by simp [r2c1, r2c2])
        simp [f, hne1, hne2, hc1]
      · have hne : r2c2 ≠ r2c0 := fflvIdx2_ne_of (by simp [r2c2, r2c0])
        suffices (b : ℤ) = z r2c2 by simpa [f, hne]
        dsimp only [b]; rcases hc2 with h | h <;> simp [h]
      · have hne1 : r2c3 ≠ r2c0 := fflvIdx2_ne_of (by simp [r2c3, r2c0])
        have hne2 : r2c3 ≠ r2c2 := fflvIdx2_ne_of (by simp [r2c3, r2c2])
        simp [f, hne1, hne2, hc3]
    · rintro ⟨⟨a, b⟩, -, rfl⟩
      have hne01 : r2c1 ≠ r2c0 := fflvIdx2_ne_of (by simp [r2c1, r2c0])
      have hne21 : r2c1 ≠ r2c2 := fflvIdx2_ne_of (by simp [r2c1, r2c2])
      have hne03 : r2c3 ≠ r2c0 := fflvIdx2_ne_of (by simp [r2c3, r2c0])
      have hne23 : r2c3 ≠ r2c2 := fflvIdx2_ne_of (by simp [r2c3, r2c2])
      have hne02 : r2c2 ≠ r2c0 := fflvIdx2_ne_of (by simp [r2c2, r2c0])
      refine ⟨by simp [f, hne03, hne23], by simp [f, hne01, hne21], ?_, ?_⟩
      · fin_cases a <;> simp [f]
      · fin_cases b <;> simp [f, hne02]
  rw [himg, Set.InjOn.ncard_image hf_inj.injOn, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fin]

private lemma typeB3_coroot'_straight_eval {eta : Fin 3 → ℤ}
    (hη : eta ∈ (typeBSimplyConnectedRootDatum 3).dominantChamber (typeBSimplyConnectedBase 3))
    {π : LSPath (typeBSimplyConnectedRootDatum 3) (typeBSimplyConnectedBase 3) eta} {w : Fin 3 → ℤ}
    (hpl : π.toPLPath ℚ (ratWeightMap (typeBSimplyConnectedRootDatum 3)) =
      PLPath.straight ℚ (ratWeightMap (typeBSimplyConnectedRootDatum 3) w))
    (s : (typeBSimplyConnectedBase 3).support) :
    ((crystal hη).ε s π : ℚ) = -min 0 ((typeBSimplyConnectedRootDatum 3).coroot' s w : ℚ) ∧
      ((crystal hη).φ s π : ℚ) = ((typeBSimplyConnectedRootDatum 3).coroot' s w : ℚ) -
        min 0 ((typeBSimplyConnectedRootDatum 3).coroot' s w : ℚ) := by
  have hε := crystal_ε_cast hη s π
  have hφ := crystal_φ_cast hη s π
  rw [hpl, PLPath.minHeight_straight, ratCorootForm_apply_ratWeightMap] at hε
  rw [hpl, PLPath.minHeight_straight, PLPath.endpoint_straight,
    ratCorootForm_apply_ratWeightMap] at hφ
  exact ⟨hε, hφ⟩

private lemma typeB3_straight_lower_step {eta : Fin 3 → ℤ}
    (hη : eta ∈ (typeBSimplyConnectedRootDatum 3).dominantChamber (typeBSimplyConnectedBase 3))
    {π : LSPath (typeBSimplyConnectedRootDatum 3) (typeBSimplyConnectedBase 3) eta} {w : Fin 3 → ℤ}
    (hpl : π.toPLPath ℚ (ratWeightMap (typeBSimplyConnectedRootDatum 3)) =
      PLPath.straight ℚ (ratWeightMap (typeBSimplyConnectedRootDatum 3) w))
    (s : (typeBSimplyConnectedBase 3).support)
    (hcor : (typeBSimplyConnectedRootDatum 3).coroot' s w = 1) :
    ∃ π' : LSPath (typeBSimplyConnectedRootDatum 3) (typeBSimplyConnectedBase 3) eta,
      (crystal hη).f s π = some π' ∧
      (crystal hη).ε s π' = 1 ∧
      (crystal hη).stringHead s π' = π ∧
      π'.toPLPath ℚ (ratWeightMap (typeBSimplyConnectedRootDatum 3)) =
        PLPath.straight ℚ (ratWeightMap (typeBSimplyConnectedRootDatum 3)
          (w - (typeBSimplyConnectedRootDatum 3).root s)) := by
  have hstats := typeB3_coroot'_straight_eval hη hpl s
  rw [hcor, Int.cast_one, min_eq_left (by norm_num)] at hstats
  have hε0 : (crystal hη).ε s π = 0 := by
    exact_mod_cast (show ((crystal hη).ε s π : ℚ) = ((0 : ℕ) : ℚ) by
      rw [Nat.cast_zero]; linarith [hstats.1])
  have hφ1 : (crystal hη).φ s π = 1 := by
    exact_mod_cast (show ((crystal hη).φ s π : ℚ) = ((1 : ℕ) : ℚ) by
      rw [Nat.cast_one]; linarith [hstats.2])
  obtain ⟨π', hπ'⟩ := Option.ne_none_iff_exists'.mp
    (((crystal hη).f_ne_none_iff (i := s) (x := π)).mpr (by omega))
  refine ⟨π', hπ', ?_, ?_, ?_⟩
  · have h := (crystal hη).ε_of_f_eq_some hπ'
    omega
  · rw [(crystal hη).stringHead_of_f_eq_some s hπ',
      (crystal hη).stringHead_eq_of_e_eq_none s ((crystal hη).ε_eq_zero_iff.mp hε0)]
  · have hlow := (crystal_f_eq_some_iff hη).mp hπ'
    rw [hpl] at hlow
    have hFv : ratCorootForm (typeBSimplyConnectedRootDatum 3) s
        (ratWeightMap (typeBSimplyConnectedRootDatum 3) w) = 1 := by
      rw [ratCorootForm_apply_ratWeightMap, hcor]; norm_num
    have hlow_eq := PLPath.lower_straight
      (f := ratCorootForm (typeBSimplyConnectedRootDatum 3) s)
      (x := ratWeightMap (typeBSimplyConnectedRootDatum 3)
        ((typeBSimplyConnectedRootDatum 3).root s))
      (by rw [hFv])
    rw [hFv, inv_one, one_smul, sub_self, zero_smul, PLPath.straight_zero, mul_one,
      Module.preReflection_apply, hFv, one_smul, ← map_sub] at hlow_eq
    exact Option.some.inj (hlow.symm.trans hlow_eq)

private lemma typeB3_straight_stringHead_eq_self {eta : Fin 3 → ℤ}
    (hη : eta ∈ (typeBSimplyConnectedRootDatum 3).dominantChamber (typeBSimplyConnectedBase 3))
    {π : LSPath (typeBSimplyConnectedRootDatum 3) (typeBSimplyConnectedBase 3) eta} {w : Fin 3 → ℤ}
    (hpl : π.toPLPath ℚ (ratWeightMap (typeBSimplyConnectedRootDatum 3)) =
      PLPath.straight ℚ (ratWeightMap (typeBSimplyConnectedRootDatum 3) w))
    (s : (typeBSimplyConnectedBase 3).support)
    (hcor : 0 ≤ (typeBSimplyConnectedRootDatum 3).coroot' s w) :
    (crystal hη).ε s π = 0 ∧ (crystal hη).stringHead s π = π := by
  have hε := (typeB3_coroot'_straight_eval hη hpl s).1
  have hmin : min (0 : ℚ) ((typeBSimplyConnectedRootDatum 3).coroot' s w : ℚ) = 0 :=
    min_eq_left (by exact_mod_cast hcor)
  rw [hmin, neg_zero] at hε
  have hε0 : (crystal hη).ε s π = 0 := by exact_mod_cast hε
  exact ⟨hε0, (crystal hη).stringHead_eq_of_e_eq_none s ((crystal hη).ε_eq_zero_iff.mp hε0)⟩

private lemma typeB3_coroot'_apply (i : Fin 3) (v : Fin 3 → ℤ) :
    (typeBSimplyConnectedRootDatum 3).coroot' (typeBSimpleSupport 3 i) v = v i := by
  rw [LinearMap.flip_apply, toLinearMap_typeBSimplyConnectedRootDatum, coe_typeBSimpleSupport,
    coroot_typeBSimpleIndex, dotProduct_single, mul_one]

private lemma typeB3_root_apply (i k : Fin 3) :
    (typeBSimplyConnectedRootDatum 3).root (typeBSimpleSupport 3 i) k = CartanMatrix.B 3 i k := by
  rw [coe_typeBSimpleSupport, root_typeBSimpleIndex]

private lemma stringCoord_mem_projectedStringPolytope_of_longest {ι X Y : Type*}
    [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y) [Finite ι] [P.IsReduced]
    (b : P.Base) {ω tail : List b.support} {η : X} (hη : η ∈ P.dominantChamber b)
    (hlong : (weylCoxeterSystem P b).wordProd (ω ++ tail) = longestWeyl P b)
    (π : LSPath P b η) :
    (fun k : Fin ω.length ↦ ((crystal hη).stringCoord ω π k : ℝ)) ∈
      projectedStringPolytope P b ω tail η := by
  rw [mem_projectedStringPolytope_iff]
  refine ⟨fun k : Fin (ω ++ tail).length ↦ ((crystal hη).stringCoord (ω ++ tail) π k : ℝ),
    stringCoord_mem_stringPolytope P b hη π (stringHeadWord_eq_straight_of_isLongest hη hlong π),
    ?_⟩
  ext k
  have hk_eq : Fin.castLE (by simp : ω.length ≤ (ω ++ tail).length) k =
      (k.castAdd tail.length).cast List.length_append.symm := Fin.ext rfl
  dsimp only
  rw [hk_eq, (crystal hη).stringCoord_append_left ω tail π k]

/-- **Source erratum counterexample**: at `n = 2` and spin weight `\omega_2^{B_2}`,
defining the Demazure string polytope as an unconstrained prefix projection fails. For every
reduced longest-element extension of `cflDemazureWord 2 = [2, 1, 2, 0]` in `B_3`, the
unconstrained projection contains the 4 Demazure lattice tuples `[0,0,0,0]`, `[1,0,0,0]`,
`[0,1,1,0]`, `[1,1,1,0]` together with the non-Demazure tuple `[0,0,0,1]` (coming from a path
outside `crystalDemazureSet`), giving at least 5 lattice points compared to 4 in
`P_{\mathrm{Mak}}^{B_2}(\omega_2)` (standard Lean axioms). -/
theorem errata_unconstrained_projection_counterexample
    (tail : List (Fin 3))
    (hred : (weylCoxeterSystem (typeBSimplyConnectedRootDatum 3)
      (typeBSimplyConnectedBase 3)).IsReduced (typeBWord 3 (cflDemazureWord 2 ++ tail)))
    (hlong : (weylCoxeterSystem (typeBSimplyConnectedRootDatum 3)
      (typeBSimplyConnectedBase 3)).wordProd (typeBWord 3 (cflDemazureWord 2 ++ tail)) =
        longestWeyl (typeBSimplyConnectedRootDatum 3) (typeBSimplyConnectedBase 3)) :
    let P := typeBSimplyConnectedRootDatum 3
    let b := typeBSimplyConnectedBase 3
    let eta : Fin 3 → ℤ := bLiftWeight 2 (Pi.single 1 1)
    let hη : eta ∈ P.dominantChamber b := by
      dsimp only [eta, P, b]
      rw [bLiftWeight_apply]
      exact cflLiftWeight_mem_typeBDominantChamber (n := 2) (fun i ↦ by
        rw [Pi.single_apply]; split_ifs <;> decide)
    let ω := typeBWord 3 (cflDemazureWord 2)
    let w := (weylCoxeterSystem P b).wordProd ω
    let proj := projectedStringPolytope P b ω (typeBWord 3 tail) eta
    (∃ u₀ u₁ u₂ u₃ : LSPath P b eta,
      u₀ ∈ crystalDemazureSet (P := P) (b := b) eta w ∧
      u₁ ∈ crystalDemazureSet (P := P) (b := b) eta w ∧
      u₂ ∈ crystalDemazureSet (P := P) (b := b) eta w ∧
      u₃ ∈ crystalDemazureSet (P := P) (b := b) eta w ∧
      (crystal hη).stringTuple ω u₀ = [0, 0, 0, 0] ∧
      (crystal hη).stringTuple ω u₁ = [1, 0, 0, 0] ∧
      (crystal hη).stringTuple ω u₂ = [0, 1, 1, 0] ∧
      (crystal hη).stringTuple ω u₃ = [1, 1, 1, 0]) ∧
    (∃ u₄ : LSPath P b eta,
      u₄ ∉ crystalDemazureSet (P := P) (b := b) eta w ∧
      (crystal hη).stringTuple ω u₄ = [0, 0, 0, 1] ∧
      (fun k : Fin ω.length ↦ ((crystal hη).stringCoord ω u₄ k : ℝ)) ∈ proj) ∧
    (5 ≤ { z : Fin ω.length → ℤ | intCast z ∈ proj }.ncard ∧
      (makhlinLatticePts 2 (Pi.single 1 1)).ncard <
        { z : Fin ω.length → ℤ | intCast z ∈ proj }.ncard) ∧
    (¬ ∃ f : (FFLVIdx 2 → ℝ) ≃ᵃ[ℝ] (Fin ω.length → ℝ),
      IsUnimodularAffineEquiv f ∧
        f '' makhlinPolytope 2 (fun i ↦ ((Pi.single 1 1 : Fin 2 → ℤ) i : ℝ)) = proj) := by
  intro P b eta hη ω w proj
  have hw2 : cflDemazureWord 2 = [2, 1, 2, 0] := by
    rw [cflDemazureWord_def]
    decide
  let s₀ : b.support := typeBSimpleSupport 3 0
  let s₁ : b.support := typeBSimpleSupport 3 1
  let s₂ : b.support := typeBSimpleSupport 3 2
  have hs0_coroot (v : Fin 3 → ℤ) : P.coroot' s₀ v = v 0 := typeB3_coroot'_apply 0 v
  have hs1_coroot (v : Fin 3 → ℤ) : P.coroot' s₁ v = v 1 := typeB3_coroot'_apply 1 v
  have hs2_coroot (v : Fin 3 → ℤ) : P.coroot' s₂ v = v 2 := typeB3_coroot'_apply 2 v
  have hs0_root (k : Fin 3) : P.root s₀ k = CartanMatrix.B 3 0 k := typeB3_root_apply 0 k
  have hs1_root (k : Fin 3) : P.root s₁ k = CartanMatrix.B 3 1 k := typeB3_root_apply 1 k
  have hs2_root (k : Fin 3) : P.root s₂ k = CartanMatrix.B 3 2 k := typeB3_root_apply 2 k
  have hω_eq : ω = [s₂, s₁, s₂, s₀] := by
    simp [ω, hw2, typeBWord_def, s₀, s₁, s₂]
  have heta_eq : eta = Pi.single 2 1 := by
    ext k
    fin_cases k
    · simpa [eta, bLiftWeight_apply] using cflLiftWeight_even 2 (Pi.single 1 1) 0
    · simpa [eta, bLiftWeight_apply] using cflLiftWeight_odd 2 (Pi.single 1 1) 0 (by decide)
    · simpa [eta, bLiftWeight_apply] using cflLiftWeight_even 2 (Pi.single 1 1) 1
  let u₀ : LSPath P b eta := straight eta
  have hu₀_pl : u₀.toPLPath ℚ (ratWeightMap P) = PLPath.straight ℚ (ratWeightMap P eta) := by
    dsimp only [u₀]
    exact toPLPath_straight ℚ (ratWeightMap P)
  have hu₀_head : ∀ s : b.support, (crystal hη).ε s u₀ = 0 ∧ (crystal hη).stringHead s u₀ = u₀ :=
    fun s ↦ ⟨(crystal hη).ε_eq_zero_iff.mpr ((forall_crystal_e_eq_none_iff hη u₀).mpr rfl s),
      (crystal hη).stringHead_eq_of_e_eq_none s ((forall_crystal_e_eq_none_iff hη u₀).mpr rfl s)⟩
  have hcor2_w0 : P.coroot' s₂ eta = 1 := by
    rw [hs2_coroot, heta_eq, Pi.single_eq_same]
  obtain ⟨u₁, -, hε2_u1, hhead2_u1, hu₁_pl⟩ := typeB3_straight_lower_step hη hu₀_pl s₂ hcor2_w0
  let w₁ : Fin 3 → ℤ := eta - P.root s₂
  have hw1_vals : w₁ 0 = 0 ∧ w₁ 1 = 1 ∧ w₁ 2 = -1 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [w₁, Pi.sub_apply, heta_eq, hs2_root, Pi.single_apply, CartanMatrix.B,
        Matrix.of_apply] <;> decide
  have hcor1_w1 : P.coroot' s₁ w₁ = 1 := by rw [hs1_coroot]; exact hw1_vals.2.1
  have hcor0_w1 : 0 ≤ P.coroot' s₀ w₁ := by rw [hs0_coroot, hw1_vals.1]
  have hu1_0 := typeB3_straight_stringHead_eq_self hη hu₁_pl s₀ hcor0_w1
  have hu1_1 := typeB3_straight_stringHead_eq_self hη hu₁_pl s₁
    (by dsimp only [P, s₁]; rw [hcor1_w1]; decide)
  obtain ⟨u₂, -, hε1_u2, hhead1_u2, hu₂_pl⟩ := typeB3_straight_lower_step hη hu₁_pl s₁ hcor1_w1
  let w₂ : Fin 3 → ℤ := w₁ - P.root s₁
  have hw2_vals : w₂ 0 = 1 ∧ w₂ 1 = -1 ∧ w₂ 2 = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [w₂, w₁, Pi.sub_apply, heta_eq, hs2_root, hs1_root, Pi.single_apply,
        CartanMatrix.B, Matrix.of_apply] <;> decide
  have hcor2_w2 : P.coroot' s₂ w₂ = 1 := by rw [hs2_coroot]; exact hw2_vals.2.2
  have hcor0_w2 : P.coroot' s₀ w₂ = 1 := by rw [hs0_coroot]; exact hw2_vals.1
  have hu2_2 := typeB3_straight_stringHead_eq_self hη hu₂_pl s₂
    (by dsimp only [P, s₂]; rw [hcor2_w2]; decide)
  have hu2_0 := typeB3_straight_stringHead_eq_self hη hu₂_pl s₀
    (by dsimp only [P, s₀]; rw [hcor0_w2]; decide)
  obtain ⟨u₃, -, hε2_u3, hhead2_u3, _⟩ := typeB3_straight_lower_step hη hu₂_pl s₂ hcor2_w2
  obtain ⟨u₄, -, hε0_u4, hhead0_u4, hu₄_pl⟩ := typeB3_straight_lower_step hη hu₂_pl s₀ hcor0_w2
  let w₄ : Fin 3 → ℤ := w₂ - P.root s₀
  have hw4_vals : w₄ 0 = -1 ∧ w₄ 1 = 0 ∧ w₄ 2 = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [w₄, w₂, w₁, Pi.sub_apply, heta_eq, hs2_root, hs1_root, hs0_root,
        Pi.single_apply, CartanMatrix.B, Matrix.of_apply] <;> decide
  have hu4_pl' : u₄.toPLPath ℚ (ratWeightMap P) =
      PLPath.straight ℚ (ratWeightMap P w₄) := hu₄_pl
  have hu4_2 := typeB3_straight_stringHead_eq_self hη hu4_pl' s₂
    (by rw [hs2_coroot, hw4_vals.2.2]; decide)
  have hu4_1 := typeB3_straight_stringHead_eq_self hη hu4_pl' s₁
    (by rw [hs1_coroot, hw4_vals.2.1])
  have ht0 : (crystal hη).stringTuple ω u₀ = [0, 0, 0, 0] := by
    rw [hω_eq]
    simp only [stringTuple_cons, stringTuple_nil, (hu₀_head _).1, (hu₀_head _).2]
  have ht1 : (crystal hη).stringTuple ω u₁ = [1, 0, 0, 0] := by
    rw [hω_eq]
    simp only [stringTuple_cons, stringTuple_nil, hε2_u1, hhead2_u1, (hu₀_head _).1, (hu₀_head _).2]
  have ht2 : (crystal hη).stringTuple ω u₂ = [0, 1, 1, 0] := by
    rw [hω_eq]
    simp only [stringTuple_cons, stringTuple_nil, hu2_2.1, hu2_2.2, hε1_u2, hhead1_u2, hε2_u1,
      hhead2_u1, (hu₀_head _).1, (hu₀_head _).2]
  have ht3 : (crystal hη).stringTuple ω u₃ = [1, 1, 1, 0] := by
    rw [hω_eq]
    simp only [stringTuple_cons, stringTuple_nil, hε2_u3, hhead2_u3, hε1_u2, hhead1_u2, hε2_u1,
      hhead2_u1, (hu₀_head _).1, (hu₀_head _).2]
  have ht4 : (crystal hη).stringTuple ω u₄ = [0, 0, 0, 1] := by
    rw [hω_eq]
    simp only [stringTuple_cons, stringTuple_nil, hu4_2.1, hu4_2.2, hu4_1.1, hu4_1.2,
      hε0_u4, hhead0_u4]
  rw [typeBWord_append] at hred hlong
  have hw_red : (weylCoxeterSystem P b).IsReduced ω := by
    have h : (weylCoxeterSystem P b).IsReduced ((ω ++ typeBWord 3 tail).take ω.length) :=
      hred.take ω.length
    rwa [List.take_left] at h
  have hdem_eq : (weylCoxeterSystem P b).demazureProd ω = w :=
    (weylCoxeterSystem P b).demazureProd_eq_wordProd_of_isReduced hw_red
  have hsh0 : (crystal hη).stringHeadWord ω u₀ = u₀ := by
    rw [hω_eq]
    simp only [stringHeadWord_cons, stringHeadWord_nil, (hu₀_head _).2]
  have hsh1 : (crystal hη).stringHeadWord ω u₁ = u₀ := by
    rw [hω_eq]
    simp only [stringHeadWord_cons, stringHeadWord_nil, hhead2_u1, (hu₀_head _).2]
  have hsh2 : (crystal hη).stringHeadWord ω u₂ = u₀ := by
    rw [hω_eq]
    simp only [stringHeadWord_cons, stringHeadWord_nil, hu2_2.2, hhead1_u2, hhead2_u1,
      (hu₀_head _).2]
  have hsh3 : (crystal hη).stringHeadWord ω u₃ = u₀ := by
    rw [hω_eq]
    simp only [stringHeadWord_cons, stringHeadWord_nil, hhead2_u3, hhead1_u2, hhead2_u1,
      (hu₀_head _).2]
  have hsh4 : (crystal hη).stringHeadWord ω u₄ = u₂ := by
    rw [hω_eq]
    simp only [stringHeadWord_cons, stringHeadWord_nil, hu4_2.2, hu4_1.2, hhead0_u4]
  have hmem0 : u₀ ∈ crystalDemazureSet (P := P) (b := b) eta w := by
    rw [← hdem_eq, mem_crystalDemazureSet_demazureProd_iff_stringHeadWord_eq_straight]
    exact hsh0
  have hmem1 : u₁ ∈ crystalDemazureSet (P := P) (b := b) eta w := by
    rw [← hdem_eq, mem_crystalDemazureSet_demazureProd_iff_stringHeadWord_eq_straight]
    exact hsh1
  have hmem2 : u₂ ∈ crystalDemazureSet (P := P) (b := b) eta w := by
    rw [← hdem_eq, mem_crystalDemazureSet_demazureProd_iff_stringHeadWord_eq_straight]
    exact hsh2
  have hmem3 : u₃ ∈ crystalDemazureSet (P := P) (b := b) eta w := by
    rw [← hdem_eq, mem_crystalDemazureSet_demazureProd_iff_stringHeadWord_eq_straight]
    exact hsh3
  have hnmem4 : u₄ ∉ crystalDemazureSet (P := P) (b := b) eta w := by
    rw [← hdem_eq,
      mem_crystalDemazureSet_demazureProd_iff_stringHeadWord_eq_straight (hlam := hη), hsh4]
    intro heq
    have hwt := congrArg (crystal hη).wt heq
    have hwt2 : (crystal hη).wt u₂ = w₂ := ratWeightMap_injective P <| by
      rw [ratWeightMap_crystal_wt, hu₂_pl, PLPath.endpoint_straight]
    rw [hwt2, crystal_wt_straight] at hwt
    have h0 := congrFun hwt 0
    rw [hw2_vals.1, heta_eq, Pi.single_eq_of_ne (by decide)] at h0
    norm_num at h0
  have hp_mem (u : LSPath P b eta) :
      (fun k : Fin ω.length ↦ ((crystal hη).stringCoord ω u k : ℝ)) ∈ proj :=
    stringCoord_mem_projectedStringPolytope_of_longest P b hη hlong u
  let z₀ : Fin ω.length → ℤ := fun k ↦ ((crystal hη).stringCoord ω u₀ k : ℤ)
  let z₁ : Fin ω.length → ℤ := fun k ↦ ((crystal hη).stringCoord ω u₁ k : ℤ)
  let z₂ : Fin ω.length → ℤ := fun k ↦ ((crystal hη).stringCoord ω u₂ k : ℤ)
  let z₃ : Fin ω.length → ℤ := fun k ↦ ((crystal hη).stringCoord ω u₃ k : ℤ)
  let z₄ : Fin ω.length → ℤ := fun k ↦ ((crystal hη).stringCoord ω u₄ k : ℤ)
  let S : Set (Fin ω.length → ℤ) := { z | intCast z ∈ proj }
  have hS_fin : S.Finite := by
    have hcompact : IsCompact proj := isCompact_projectedStringPolytope P b ω (typeBWord 3 tail) eta
    have heq : S = latticeSet proj 1 := by
      ext z
      simp only [S, Set.mem_ofPred_eq, mem_latticeSet, Nat.cast_one, Set.mem_smul_set, one_smul,
        exists_eq_right, intCast_def]
    rw [heq]
    exact finite_latticeSet_of_isBounded hcompact.isBounded 1
  have hz_mem (u : LSPath P b eta) :
      (fun k : Fin ω.length ↦ ((crystal hη).stringCoord ω u k : ℤ)) ∈ S := by
    change intCast (fun k : Fin ω.length ↦ ((crystal hη).stringCoord ω u k : ℤ)) ∈ proj
    have hcast : intCast (fun k : Fin ω.length ↦ ((crystal hη).stringCoord ω u k : ℤ)) =
        fun k : Fin ω.length ↦ ((crystal hη).stringCoord ω u k : ℝ) := by
      ext k; simp [intCast_apply]
    rw [hcast]
    exact hp_mem u
  have hval (u : LSPath P b eta) (L : List ℕ)
      (hL : (crystal hη).stringTuple ω u = L)
      (k : ℕ) (hk : k < ω.length) :
      ((crystal hη).stringCoord ω u ⟨k, hk⟩ : ℤ) =
        (L[k]'(by rw [← hL, (crystal hη).length_stringTuple]; exact hk) : ℤ) := by
    rw [stringCoord_apply]
    congr 1
    simp [hL]
  have hz01 : z₀ ≠ z₁ := by
    intro h
    have h0 := congrFun h ⟨0, by simp [hω_eq]⟩
    dsimp only [z₀, z₁] at h0
    rw [hval u₀ _ ht0 0 (by simp [hω_eq]), hval u₁ _ ht1 0 (by simp [hω_eq])] at h0
    norm_num at h0
  have hz02 : z₀ ≠ z₂ := by
    intro h
    have h1 := congrFun h ⟨1, by simp [hω_eq]⟩
    dsimp only [z₀, z₂] at h1
    rw [hval u₀ _ ht0 1 (by simp [hω_eq]), hval u₂ _ ht2 1 (by simp [hω_eq])] at h1
    norm_num at h1
  have hz03 : z₀ ≠ z₃ := by
    intro h
    have h0 := congrFun h ⟨0, by simp [hω_eq]⟩
    dsimp only [z₀, z₃] at h0
    rw [hval u₀ _ ht0 0 (by simp [hω_eq]), hval u₃ _ ht3 0 (by simp [hω_eq])] at h0
    norm_num at h0
  have hz04 : z₀ ≠ z₄ := by
    intro h
    have h3 := congrFun h ⟨3, by simp [hω_eq]⟩
    dsimp only [z₀, z₄] at h3
    rw [hval u₀ _ ht0 3 (by simp [hω_eq]), hval u₄ _ ht4 3 (by simp [hω_eq])] at h3
    norm_num at h3
  have hz12 : z₁ ≠ z₂ := by
    intro h
    have h0 := congrFun h ⟨0, by simp [hω_eq]⟩
    dsimp only [z₁, z₂] at h0
    rw [hval u₁ _ ht1 0 (by simp [hω_eq]), hval u₂ _ ht2 0 (by simp [hω_eq])] at h0
    norm_num at h0
  have hz13 : z₁ ≠ z₃ := by
    intro h
    have h1 := congrFun h ⟨1, by simp [hω_eq]⟩
    dsimp only [z₁, z₃] at h1
    rw [hval u₁ _ ht1 1 (by simp [hω_eq]), hval u₃ _ ht3 1 (by simp [hω_eq])] at h1
    norm_num at h1
  have hz14 : z₁ ≠ z₄ := by
    intro h
    have h3 := congrFun h ⟨3, by simp [hω_eq]⟩
    dsimp only [z₁, z₄] at h3
    rw [hval u₁ _ ht1 3 (by simp [hω_eq]), hval u₄ _ ht4 3 (by simp [hω_eq])] at h3
    norm_num at h3
  have hz23 : z₂ ≠ z₃ := by
    intro h
    have h0 := congrFun h ⟨0, by simp [hω_eq]⟩
    dsimp only [z₂, z₃] at h0
    rw [hval u₂ _ ht2 0 (by simp [hω_eq]), hval u₃ _ ht3 0 (by simp [hω_eq])] at h0
    norm_num at h0
  have hz24 : z₂ ≠ z₄ := by
    intro h
    have h3 := congrFun h ⟨3, by simp [hω_eq]⟩
    dsimp only [z₂, z₄] at h3
    rw [hval u₂ _ ht2 3 (by simp [hω_eq]), hval u₄ _ ht4 3 (by simp [hω_eq])] at h3
    norm_num at h3
  have hz34 : z₃ ≠ z₄ := by
    intro h
    have h3 := congrFun h ⟨3, by simp [hω_eq]⟩
    dsimp only [z₃, z₄] at h3
    rw [hval u₃ _ ht3 3 (by simp [hω_eq]), hval u₄ _ ht4 3 (by simp [hω_eq])] at h3
    norm_num at h3
  have hsub : ({z₀, z₁, z₂, z₃, z₄} : Set (Fin ω.length → ℤ)) ⊆ S := by
    intro z hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact hz_mem u₀
    · exact hz_mem u₁
    · exact hz_mem u₂
    · exact hz_mem u₃
    · exact hz_mem u₄
  have hcard5 : ({z₀, z₁, z₂, z₃, z₄} : Set (Fin ω.length → ℤ)).ncard = 5 := by
    rw [Set.ncard_insert_of_notMem (by simp [hz01, hz02, hz03, hz04]),
      Set.ncard_insert_of_notMem (by simp [hz12, hz13, hz14]),
      Set.ncard_insert_of_notMem (by simp [hz23, hz24]),
      Set.ncard_insert_of_notMem (by simp [hz34]),
      Set.ncard_singleton]
  have hle5 : 5 ≤ S.ncard := by
    have := Set.ncard_le_ncard hsub hS_fin
    rwa [hcard5] at this
  have hmak4 : (makhlinLatticePts 2 (Pi.single 1 1)).ncard = 4 :=
    ncard_makhlinLatticePts_rankTwo_spin
  refine ⟨⟨u₀, u₁, u₂, u₃, hmem0, hmem1, hmem2, hmem3, ht0, ht1, ht2, ht3⟩,
    ⟨u₄, hnmem4, ht4, hp_mem u₄⟩,
    ⟨hle5, show (makhlinLatticePts 2 (Pi.single 1 1)).ncard < S.ncard by omega⟩, ?_⟩
  rintro ⟨f, hf, himg⟩
  have hehr := ehrCount_image_affineEquiv hf
    (makhlinPolytope 2 (fun i ↦ ((Pi.single 1 1 : Fin 2 → ℤ) i : ℝ))) 1
  rw [himg] at hehr
  have hehr_mak : ehrCount (makhlinPolytope 2 (fun i ↦ ((Pi.single 1 1 : Fin 2 → ℤ) i : ℝ))) 1 =
      (makhlinLatticePts 2 (Pi.single 1 1)).ncard := by
    rw [ehrCount_def]
    congr 1
    ext z
    simp only [mem_makhlinLatticePts_iff, mem_latticeSet, Nat.cast_one, Set.mem_smul_set, one_smul,
      exists_eq_right, intCast_def]
  have hehr_proj : ehrCount proj 1 = S.ncard := by
    rw [ehrCount_def]
    congr 1
    ext z
    simp only [S, Set.mem_ofPred_eq, mem_latticeSet, Nat.cast_one, Set.mem_smul_set, one_smul,
      exists_eq_right, intCast_def]
  rw [hehr_mak, hehr_proj, hmak4] at hehr
  omega

end ProjectionCounterexample

end Papers.arxiv_2608_23431
