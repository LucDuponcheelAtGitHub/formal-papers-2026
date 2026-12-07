module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuvi Etzion, "Covering Sequences and
   Covering-Sequences Codes", arXiv:2607.14840 (v2), https://arxiv.org/abs/2607.14840. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CoveringSequence
public import PaperLib.InformationTheory.Coding.ProjectiveHamming

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Binary Covering-Sequences Codes from Cyclic Hamming Codes and Self-Dual Sequences

Formalization of Section 3 (`CoverCyclic.tex:392-458`) of Tuvi Etzion, *"Covering Sequences and
Covering-Sequences Codes"* (`arXiv:2607.14840v2`):

1. **Binary cyclic Hamming codes (Section 3.1, `CoverCyclic.tex:402-417`)**:
   `binaryCyclicHammingCode r α`, cyclicity (`binaryCyclicHammingCode_isCyclicCode`), coordinate
   reindexing identification with `TauCeti.projectiveHammingCode (ZMod 2) K`, dimension
   `2 ^ r - 1 - r`, `1`-perfection, and covering radius `1`.
2. **Degenerated words in the binary Hamming code (Lemma 2, `CoverCyclic.tex:419-436`)**:
   `mem_binaryCyclicHammingCode_of_isDegenerated` via Etzion's geometric-series telescoping
   identity, cyclic-orbit CSC realization (`isCoveringSequenceCode_binaryCyclicHammingCode_orbits`),
   orbit-count and extended-length bounds (`card_fullPeriod_orbits_mul_le`,
   `card_degenerated_orbits_lt`, `sum_extendedLength_binaryCyclicHammingCode_lt`), and a concrete
   `r = 2` realization over `GaloisField 2 2`.
3. **Self-dual sequences (Section 3.2, `CoverCyclic.tex:439-456`)**: `bitComplement`,
   `IsSelfDualSequence`, structural characterization `isSelfDualSequence_iff_exists_half_complement`
   (`S = X ++ X̄`), positive/negative witnesses (`[0, 1]`, `[0, 0, 1, 1]`, `¬ [0, 1, 0, 1]`), and
   the `< 5 / 4` asymptotic length bound (`selfDual_csc_extended_length_lt`).

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Finset Function InformationTheory TauCeti

namespace Papers.arxiv_2607_14840

/-! ### Subsection 3.1: Binary cyclic Hamming codes -/

section BinaryCyclicHamming

/-- The binary cyclic Hamming code $\mathcal{H}_2(r)$ of length `2 ^ r - 1` associated to a
primitive element `α : Kˣ` of a finite field `K` of characteristic `2`. -/
def binaryCyclicHammingCode {K : Type*} [Field K] [CharP K 2]
    (r : ℕ) (α : Kˣ) : LinearCode (ZMod 2) (Fin (2 ^ r - 1)) where
  carrier :=
    { x | ∑ i : Fin (2 ^ r - 1), ZMod.castHom (dvd_refl 2) K (x i) * (α : K) ^ (i : ℕ) = 0 }
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change ∑ i : Fin (2 ^ r - 1),
      ZMod.castHom (dvd_refl 2) K ((x + y) i) * (α : K) ^ (i : ℕ) = 0
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    rw [hx, hy, add_zero]
  smul_mem' c {x} hx := by
    change ∑ i : Fin (2 ^ r - 1),
      ZMod.castHom (dvd_refl 2) K ((c • x) i) * (α : K) ^ (i : ℕ) = 0
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]
    rw [hx, mul_zero]

/-- Membership characterization for `binaryCyclicHammingCode`. -/
@[simp, grind =]
theorem mem_binaryCyclicHammingCode_iff {K : Type*} [Field K] [CharP K 2]
    {r : ℕ} {α : Kˣ} {x : Fin (2 ^ r - 1) → ZMod 2} :
    x ∈ binaryCyclicHammingCode r α ↔
      ∑ i : Fin (2 ^ r - 1), ZMod.castHom (dvd_refl 2) K (x i) * (α : K) ^ (i : ℕ) = 0 :=
  Iff.rfl

/-- Definitional expansion of `binaryCyclicHammingCode`. -/
theorem binaryCyclicHammingCode_def {K : Type*} [Field K] [CharP K 2]
    (r : ℕ) (α : Kˣ) :
    (binaryCyclicHammingCode r α : Set (Fin (2 ^ r - 1) → ZMod 2)) =
      { x | ∑ i : Fin (2 ^ r - 1),
        ZMod.castHom (dvd_refl 2) K (x i) * (α : K) ^ (i : ℕ) = 0 } := by
  ext x; exact mem_binaryCyclicHammingCode_iff

private lemma pow_cyclicShiftPerm_symm_mul_pos {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (α : Kˣ) (hα : (α : K) ^ n = 1) (i : Fin n) :
    (α : K) ^ (((cyclicShiftPerm n).symm i : Fin n) : ℕ) * (α : K) = (α : K) ^ (i : ℕ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine Fin.cases ?_ ?_ i
  · rw [cyclicShiftPerm_symm_zero, Fin.val_last, ← pow_succ, hα, Fin.val_zero, pow_zero]
  · intro j; rw [cyclicShiftPerm_symm_succ, Fin.val_castSucc, ← pow_succ, Fin.val_succ]

/-- Whenever `α ^ (2 ^ r - 1) = 1`, `binaryCyclicHammingCode r α` is a cyclic linear code. -/
theorem binaryCyclicHammingCode_isCyclicCode {K : Type*} [Field K] [CharP K 2]
    {r : ℕ} {α : Kˣ} (hαn : α ^ (2 ^ r - 1) = 1) :
    IsCyclicCode (binaryCyclicHammingCode r α) := by
  rw [isCyclicCode_iff]
  intro v hv
  rw [mem_binaryCyclicHammingCode_iff] at hv ⊢
  rcases Nat.eq_zero_or_pos (2 ^ r - 1) with hn0 | hn
  · have hemp : IsEmpty (Fin (2 ^ r - 1)) := by rw [hn0]; infer_instance
    exact Finset.sum_eq_zero fun i _ ↦ hemp.elim i
  · have hα : (α : K) ^ (2 ^ r - 1) = 1 := by
      simpa using congrArg Units.val hαn
    have hsum :
        ∑ i : Fin (2 ^ r - 1),
          ZMod.castHom (dvd_refl 2) K (cyclicShift (ZMod 2) (2 ^ r - 1) v i) *
            (α : K) ^ (i : ℕ) =
        (∑ i : Fin (2 ^ r - 1),
          ZMod.castHom (dvd_refl 2) K (v ((cyclicShiftPerm (2 ^ r - 1)).symm i)) *
            (α : K) ^ (((cyclicShiftPerm (2 ^ r - 1)).symm i : Fin (2 ^ r - 1)) : ℕ)) *
          (α : K) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [cyclicShift_apply, mul_assoc]
      congr 1
      exact (pow_cyclicShiftPerm_symm_mul_pos hn α hα i).symm
    rw [hsum, Equiv.sum_comp (cyclicShiftPerm (2 ^ r - 1)).symm
      (fun j : Fin (2 ^ r - 1) ↦
        ZMod.castHom (dvd_refl 2) K (v j) * (α : K) ^ (j : ℕ)), hv, zero_mul]

private lemma projectivization_zmod_two_mk_eq_iff {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {v w : K} (hv : v ≠ 0) (hw : w ≠ 0) :
    Projectivization.mk (ZMod 2) v hv = Projectivization.mk (ZMod 2) w hw ↔ v = w := by
  rw [Projectivization.mk_eq_mk_iff (ZMod 2) v w hv hw]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun h ↦ ⟨1, by simp [h]⟩⟩
  have ha1 : a = 1 := Subsingleton.elim a 1
  simpa [ha1] using ha.symm

private lemma projectivization_zmod_two_rep {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {v : K} (hv : v ≠ 0) :
    (Projectivization.mk (ZMod 2) v hv).rep = v := by
  have hmk : Projectivization.mk (ZMod 2) (Projectivization.mk (ZMod 2) v hv).rep
      (Projectivization.mk (ZMod 2) v hv).rep_ne_zero =
      Projectivization.mk (ZMod 2) v hv := Projectivization.mk_rep _
  exact (projectivization_zmod_two_mk_eq_iff _ hv).mp hmk

private lemma card_projectivization_zmod_two {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    {r : ℕ} (hcard : Fintype.card K = 2 ^ r) [Fintype (Projectivization (ZMod 2) K)] :
    Fintype.card (Projectivization (ZMod 2) K) = 2 ^ r - 1 := by
  have h := Projectivization.card' (ZMod 2) K
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_zmod, hcard] at h
  omega

/-- Coordinate bijection `Fin (2 ^ r - 1) ≃ Projectivization (ZMod 2) K` sending `i` to the
projective line spanned by `α ^ i` over `ZMod 2`. -/
noncomputable def hammingProjEquiv {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    (r : ℕ) (α : Kˣ) (hcard : Fintype.card K = 2 ^ r) (hα : orderOf α = 2 ^ r - 1)
    [Fintype (Projectivization (ZMod 2) K)] :
    Fin (2 ^ r - 1) ≃ Projectivization (ZMod 2) K := by
  refine Equiv.ofBijective
    (fun i : Fin (2 ^ r - 1) ↦
      Projectivization.mk (ZMod 2) ((α : K) ^ (i : ℕ)) (pow_ne_zero _ α.ne_zero)) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun i j hij ↦ ?_, ?_⟩
  · have hpow : (α : K) ^ (i : ℕ) = (α : K) ^ (j : ℕ) :=
      (projectivization_zmod_two_mk_eq_iff _ _).mp hij
    have hpow' : α ^ (i : ℕ) = α ^ (j : ℕ) := Units.ext (by simpa using hpow)
    have hi : (i : ℕ) < orderOf α := by rw [hα]; exact i.2
    have hj : (j : ℕ) < orderOf α := by rw [hα]; exact j.2
    exact Fin.ext (pow_injOn_Iio_orderOf hi hj hpow')
  · rw [Fintype.card_fin, card_projectivization_zmod_two hcard]

private lemma zmod_two_smul_eq_castHom_mul {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    (b : ZMod 2) (v : K) :
    b • v = ZMod.castHom (dvd_refl 2) K b * v := by
  rcases eq_or_ne b 0 with rfl | hb
  · rw [zero_smul, map_zero, zero_mul]
  · have hb1 : b = 1 := by revert b; decide
    subst hb1; rw [one_smul, map_one, one_mul]

/-- Exact coordinate reindexing identification between `binaryCyclicHammingCode r α` and the
intrinsic projective Hamming code `TauCeti.projectiveHammingCode (ZMod 2) K`. -/
theorem binaryCyclicHammingCode_eq_reindex_projectiveHammingCode
    {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K] [Fintype K]
    {r : ℕ} {α : Kˣ} (hcard : Fintype.card K = 2 ^ r) (hα : orderOf α = 2 ^ r - 1)
    [Fintype (Projectivization (ZMod 2) K)] :
    binaryCyclicHammingCode r α =
      TauCeti.reindex (projectiveHammingCode (ZMod 2) K) (hammingProjEquiv r α hcard hα) := by
  set e := hammingProjEquiv r α hcard hα
  have hrep : ∀ i : Fin (2 ^ r - 1), (e i).rep = (α : K) ^ (i : ℕ) := fun i ↦ by
    dsimp only [e, hammingProjEquiv, Equiv.ofBijective_apply]
    exact projectivization_zmod_two_rep _
  ext y
  rw [mem_binaryCyclicHammingCode_iff, TauCeti.mem_reindex]
  constructor
  · intro hy
    refine ⟨fun p ↦ y (e.symm p), ?_, fun j ↦ by simp⟩
    rw [mem_projectiveHammingCode_iff, ← e.sum_comp (fun p ↦ y (e.symm p) • p.rep)]
    simp only [Equiv.symm_apply_apply]
    simp_rw [hrep, zmod_two_smul_eq_castHom_mul]
    exact hy
  · rintro ⟨x, hx, hxy⟩
    rw [mem_projectiveHammingCode_iff, ← e.sum_comp (fun p ↦ x p • p.rep)] at hx
    simp_rw [hxy, hrep, zmod_two_smul_eq_castHom_mul] at hx
    exact hx

/-- `binaryCyclicHammingCode r α` is permutation equivalent to `projectiveHammingCode (ZMod 2) K`.
-/
theorem isPermutationEquivalent_binaryCyclicHammingCode
    {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K] [Fintype K]
    {r : ℕ} {α : Kˣ} (hcard : Fintype.card K = 2 ^ r) (hα : orderOf α = 2 ^ r - 1)
    [Fintype (Projectivization (ZMod 2) K)] :
    IsPermutationEquivalent (binaryCyclicHammingCode r α) (projectiveHammingCode (ZMod 2) K) := by
  rw [binaryCyclicHammingCode_eq_reindex_projectiveHammingCode hcard hα]
  exact isPermutationEquivalent_reindex _ _

/-- `binaryCyclicHammingCode r α` is monomially equivalent to `projectiveHammingCode (ZMod 2) K`.
-/
theorem isMonomialEquivalent_binaryCyclicHammingCode
    {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K] [Fintype K]
    {r : ℕ} {α : Kˣ} (hcard : Fintype.card K = 2 ^ r) (hα : orderOf α = 2 ^ r - 1)
    [Fintype (Projectivization (ZMod 2) K)] :
    IsMonomialEquivalent (binaryCyclicHammingCode r α) (projectiveHammingCode (ZMod 2) K) :=
  (isPermutationEquivalent_binaryCyclicHammingCode hcard hα).isMonomialEquivalent

private lemma finrank_zmod_two_of_card_pow {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    {r : ℕ} (hcard : Fintype.card K = 2 ^ r) :
    Module.finrank (ZMod 2) K = r := by
  have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card, hcard] at h
  exact Nat.pow_right_injective (by decide : 1 < 2) h.symm

/-- Dimension of the binary cyclic Hamming code: `dim H_2(r) = 2 ^ r - 1 - r`. -/
theorem finrank_binaryCyclicHammingCode {K : Type*} [Field K] [CharP K 2] [Fintype K]
    {r : ℕ} {α : Kˣ} (hcard : Fintype.card K = 2 ^ r) (hα : orderOf α = 2 ^ r - 1) :
    Module.finrank (ZMod 2) (binaryCyclicHammingCode r α) = 2 ^ r - 1 - r := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra' K 2 (dvd_refl 2)
  let _ : Fintype (Projectivization (ZMod 2) K) := Fintype.ofFinite _
  rw [binaryCyclicHammingCode_eq_reindex_projectiveHammingCode hcard hα, finrank_reindex,
    finrank_projectiveHammingCode, card_projectivization_zmod_two hcard,
    finrank_zmod_two_of_card_pow hcard]

/-- Cardinality of the binary cyclic Hamming code: `|H_2(r)| = 2 ^ (2 ^ r - 1 - r)`. -/
theorem natCard_binaryCyclicHammingCode {K : Type*} [Field K] [CharP K 2] [Fintype K]
    {r : ℕ} {α : Kˣ} (hcard : Fintype.card K = 2 ^ r) (hα : orderOf α = 2 ^ r - 1) :
    Nat.card (binaryCyclicHammingCode r α) = 2 ^ (2 ^ r - 1 - r) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_binaryCyclicHammingCode hcard hα,
    Nat.card_eq_fintype_card, ZMod.card]

private lemma hammingDist_comp_equiv_local {α ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq α]
    (e : κ ≃ ι) (x y : ι → α) :
    hammingDist (fun j ↦ x (e j)) (fun j ↦ y (e j)) = hammingDist x y := by
  classical
  refine Finset.card_bij (fun j _ ↦ e j)
    (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj)
    (fun j₁ _ j₂ _ h ↦ e.injective h)
    (fun i hi ↦ ⟨e.symm i, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hi ⊢
      exact hi, Equiv.apply_symm_apply e i⟩)

private lemma isPerfectCode_reindex {F ι κ : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [Fintype κ] (C : LinearCode F ι) (e : κ ≃ ι) {t : ℕ}
    (hC : IsPerfectCode (C : Set (ι → F)) t) :
    IsPerfectCode (TauCeti.reindex C e : Set (κ → F)) t := by
  obtain ⟨hC_disj, hC_cov⟩ := isPerfectCode_iff.mp hC
  rw [isPerfectCode_iff]
  refine ⟨?_, fun y ↦ ?_⟩
  · intro c₁ hc₁ c₂ hc₂ hne
    rw [SetLike.mem_coe, TauCeti.mem_reindex] at hc₁ hc₂
    obtain ⟨x₁, hx₁, hxc₁⟩ := hc₁; obtain ⟨x₂, hx₂, hxc₂⟩ := hc₂
    have hc₁_eq : c₁ = fun j ↦ x₁ (e j) := funext fun j ↦ (hxc₁ j).symm
    have hc₂_eq : c₂ = fun j ↦ x₂ (e j) := funext fun j ↦ (hxc₂ j).symm
    subst hc₁_eq hc₂_eq
    have hxne : x₁ ≠ x₂ := fun h ↦ hne (funext fun j ↦ congrFun h (e j))
    refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
    rw [mem_hammingBall] at hy₁ hy₂
    have hd₁ : hammingDist (fun j ↦ x₁ (e j)) y = hammingDist x₁ (fun i ↦ y (e.symm i)) := by
      simpa using hammingDist_comp_equiv_local e x₁ (fun i ↦ y (e.symm i))
    have hd₂ : hammingDist (fun j ↦ x₂ (e j)) y = hammingDist x₂ (fun i ↦ y (e.symm i)) := by
      simpa using hammingDist_comp_equiv_local e x₂ (fun i ↦ y (e.symm i))
    rw [hd₁] at hy₁; rw [hd₂] at hy₂
    exact Finset.disjoint_left.mp (hC_disj hx₁ hx₂ hxne)
      (mem_hammingBall.mpr hy₁) (mem_hammingBall.mpr hy₂)
  · obtain ⟨x, hx, hxy⟩ := hC_cov (fun i ↦ y (e.symm i))
    refine ⟨fun j ↦ x (e j), (TauCeti.mem_reindex).mpr ⟨x, hx, fun _ ↦ rfl⟩, ?_⟩
    rw [mem_hammingBall] at hxy ⊢
    have hd : hammingDist (fun j ↦ x (e j)) y = hammingDist x (fun i ↦ y (e.symm i)) := by
      simpa using hammingDist_comp_equiv_local e x (fun i ↦ y (e.symm i))
    rwa [hd]

/-- `binaryCyclicHammingCode r α` is a `1`-perfect binary code. -/
theorem isPerfectCode_binaryCyclicHammingCode {K : Type*} [Field K] [CharP K 2] [Fintype K]
    {r : ℕ} {α : Kˣ} (hcard : Fintype.card K = 2 ^ r) (hα : orderOf α = 2 ^ r - 1) :
    IsPerfectCode (binaryCyclicHammingCode r α : Set (Fin (2 ^ r - 1) → ZMod 2)) 1 := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra' K 2 (dvd_refl 2)
  let _ : Fintype (Projectivization (ZMod 2) K) := Fintype.ofFinite _
  rw [binaryCyclicHammingCode_eq_reindex_projectiveHammingCode hcard hα]
  exact isPerfectCode_reindex _ _ isPerfectCode_projectiveHammingCode

private lemma add_two_le_two_pow {r : ℕ} (hr2 : 2 ≤ r) : r + 2 ≤ 2 ^ r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr2
  induction m with
  | zero => decide
  | succ m ih =>
    have hpow : 1 ≤ 2 ^ (2 + m) := Nat.one_le_pow _ _ (by decide)
    have hih := ih (Nat.le_add_right 2 m)
    conv_rhs => rw [show 2 + (m + 1) = (2 + m) + 1 by omega, pow_succ]
    omega

/-- For `2 ≤ r`, `binaryCyclicHammingCode r α` has exact covering radius `1`. -/
theorem coveringRadius_binaryCyclicHammingCode {K : Type*} [Field K] [CharP K 2] [Fintype K]
    {r : ℕ} (hr2 : 2 ≤ r) {α : Kˣ} (hcard : Fintype.card K = 2 ^ r)
    (hα : orderOf α = 2 ^ r - 1) :
    coveringRadius (binaryCyclicHammingCode r α : Set (Fin (2 ^ r - 1) → ZMod 2)) = 1 := by
  have hn : 1 < 2 ^ r - 1 := by
    have h4 : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr2
    omega
  have hr_add := add_two_le_two_pow hr2
  have hnt : (binaryCyclicHammingCode r α : Set (Fin (2 ^ r - 1) → ZMod 2)).Nontrivial := by
    have hgt1 : 1 < Nat.card (binaryCyclicHammingCode r α) := by
      rw [natCard_binaryCyclicHammingCode hcard hα]
      exact Nat.one_lt_two_pow (by omega)
    exact Set.nontrivial_coe_sort.mp (Finite.one_lt_card_iff_nontrivial.mp hgt1)
  exact (isPerfectCode_binaryCyclicHammingCode hcard hα).coveringRadius_eq hnt
    (by simpa using hn)

private def listAt (S : List (ZMod 2)) (i : ℕ) : ZMod 2 :=
  if hi : i < S.length then S[i]'hi else 0

private lemma listAt_eq_getElem {S : List (ZMod 2)} {i : ℕ} (hi : i < S.length) :
    listAt S i = S[i]'hi := by
  simp [listAt, hi]

/-- **Lemma 2 (`CoverCyclic.tex:419-436`)**: every degenerated binary word of
length `2 ^ r - 1` is a codeword in `binaryCyclicHammingCode r α`, proved via Etzion's
geometric-series telescoping identity `(∑_{j=0}^{n/π - 1} α^{jπ}) * α^π = ∑_{j=0}^{n/π - 1} α^{jπ}`.
-/
theorem mem_binaryCyclicHammingCode_of_isDegenerated {K : Type*} [Field K] [CharP K 2]
    {r : ℕ} {α : Kˣ} (hα : orderOf α = 2 ^ r - 1)
    {S : List (ZMod 2)} (hS : S.length = 2 ^ r - 1) (hdeg : IsDegenerated S) :
    (fun i : Fin (2 ^ r - 1) ↦ S[i.1]'(by omega)) ∈ binaryCyclicHammingCode r α := by
  rw [mem_binaryCyclicHammingCode_iff]
  obtain ⟨ℓ, hlt, hper⟩ := hdeg
  have hℓ : 0 < ℓ := hper.1
  have hlt_n : ℓ < 2 ^ r - 1 := by rw [← hS]; exact hlt
  have hdvd : ℓ ∣ 2 ^ r - 1 := by rw [← hS]; exact hper.2.1
  have hSne : S ≠ [] := List.ne_nil_of_length_pos (lt_trans hℓ hlt)
  obtain ⟨_, _, hget⟩ := (hasPeriod_iff_forall_getElem hSne).mp hper
  set n := 2 ^ r - 1
  set q := n / ℓ
  have hℓq : ℓ * q = n := Nat.mul_div_cancel' hdvd
  have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd (lt_trans hℓ hlt_n) hdvd) hℓ
  have hsum_range :
      ∑ i : Fin n, ZMod.castHom (dvd_refl 2) K (S[i.1]'(by omega)) * (α : K) ^ (i : ℕ) =
        ∑ i ∈ Finset.range n, ZMod.castHom (dvd_refl 2) K (listAt S i) * (α : K) ^ i := by
    refine Finset.sum_bij (fun i _ ↦ (i : ℕ)) (fun i _ ↦ Finset.mem_range.mpr i.2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun b hb ↦ ⟨⟨b, Finset.mem_range.mp hb⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ ↦ ?_)
    rw [listAt_eq_getElem (by rw [hS]; exact i.2)]
  have hsplit :
      ∑ i ∈ Finset.range n, ZMod.castHom (dvd_refl 2) K (listAt S i) * (α : K) ^ i =
        (∑ i ∈ Finset.range ℓ, ZMod.castHom (dvd_refl 2) K (listAt S i) * (α : K) ^ i) *
        (∑ j ∈ Finset.range q, ((α : K) ^ ℓ) ^ j) := by
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Eq.symm ((Finset.sum_sigma' (Finset.range q) (fun _ ↦ Finset.range ℓ) _).trans ?_)
    refine Finset.sum_bij (fun p _ ↦ p.1 * ℓ + p.2)
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun m hm ↦ ?_) (fun p hp ↦ ?_)
    · simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      calc p.1 * ℓ + p.2 < p.1 * ℓ + ℓ := Nat.add_lt_add_left hp.2 _
        _ = (p.1 + 1) * ℓ := by ring
        _ ≤ q * ℓ := Nat.mul_le_mul_right ℓ hp.1
        _ = n := by rw [Nat.mul_comm, hℓq]
    · simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have hdiv1 : (p₁.1 * ℓ + p₁.2) / ℓ = p₁.1 := by
        rw [Nat.mul_comm p₁.1 ℓ, Nat.mul_add_div hℓ, Nat.div_eq_of_lt hp₁.2, add_zero]
      have hdiv2 : (p₂.1 * ℓ + p₂.2) / ℓ = p₂.1 := by
        rw [Nat.mul_comm p₂.1 ℓ, Nat.mul_add_div hℓ, Nat.div_eq_of_lt hp₂.2, add_zero]
      have hq_eq : p₁.1 = p₂.1 := by rw [← hdiv1, ← hdiv2, heq]
      have hr_eq : p₁.2 = p₂.2 := by rw [hq_eq] at heq; omega
      exact Sigma.ext hq_eq (heq_of_eq hr_eq)
    · simp only [Finset.mem_range] at hm
      refine ⟨⟨m / ℓ, m % ℓ⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_,
        Finset.mem_range.mpr (Nat.mod_lt m hℓ)⟩, Nat.div_add_mod' m ℓ⟩
      exact (Nat.div_lt_iff_lt_mul hℓ).mpr (by rw [Nat.mul_comm, hℓq]; exact hm)
    · simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have hm_lt : p.1 * ℓ + p.2 < S.length := by
        rw [hS]
        calc p.1 * ℓ + p.2 < (p.1 + 1) * ℓ := by ring_nf; omega
          _ ≤ q * ℓ := Nat.mul_le_mul_right ℓ hp.1
          _ = n := by rw [Nat.mul_comm, hℓq]
      have hp2_lt : p.2 < S.length := by rw [hS]; exact lt_trans hp.2 hlt_n
      have hmod : (p.1 * ℓ + p.2) % ℓ = p.2 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp.2]
      have hS_eq : listAt S (p.1 * ℓ + p.2) = listAt S p.2 := by
        rw [listAt_eq_getElem hm_lt, listAt_eq_getElem hp2_lt]
        simpa [hmod] using hget (p.1 * ℓ + p.2) hm_lt
      rw [hS_eq, mul_assoc, ← pow_mul, ← pow_add, Nat.mul_comm ℓ p.1, Nat.add_comm]
  set G : K := ∑ j ∈ Finset.range q, ((α : K) ^ ℓ) ^ j
  have hαn : (α : K) ^ n = 1 := by
    simpa [hα] using congrArg Units.val (pow_orderOf_eq_one α)
  have htel : G * ((α : K) ^ ℓ) = G := by
    have h1 : G * ((α : K) ^ ℓ) = ∑ j ∈ Finset.range q, ((α : K) ^ ℓ) ^ (j + 1) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ (pow_succ _ j).symm
    have h2 : ∑ j ∈ Finset.range (q + 1), ((α : K) ^ ℓ) ^ j =
        1 + ∑ j ∈ Finset.range q, ((α : K) ^ ℓ) ^ (j + 1) := by
      rw [Finset.sum_range_succ', pow_zero, add_comm]
    have h3 : ∑ j ∈ Finset.range (q + 1), ((α : K) ^ ℓ) ^ j = G + 1 := by
      rw [Finset.sum_range_succ, ← pow_mul, hℓq, hαn]
    have h23 : 1 + ∑ j ∈ Finset.range q, ((α : K) ^ ℓ) ^ (j + 1) = G + 1 := h2.symm.trans h3
    calc G * ((α : K) ^ ℓ) = ∑ j ∈ Finset.range q, ((α : K) ^ ℓ) ^ (j + 1) := h1
      _ = G := by linear_combination h23
  have hne1 : (α : K) ^ ℓ ≠ 1 := by
    intro heq
    have hdvd_ord : orderOf α ∣ ℓ := orderOf_dvd_of_pow_eq_one (Units.ext (by simpa using heq))
    have hle : n ≤ ℓ := by rw [← hα]; exact Nat.le_of_dvd hℓ hdvd_ord
    omega
  have hG : G = 0 := by
    have hmul0 : G * ((α : K) ^ ℓ - 1) = 0 := by linear_combination htel
    exact (mul_eq_zero.mp hmul0).resolve_right (sub_ne_zero.mpr hne1)
  rw [hsum_range, hsplit, hG, mul_zero]

/-- Any cyclic-orbit transversal `T` of `binaryCyclicHammingCode r α` (`2 ≤ r`) forms a
`(2 ^ r - 1, 2 ^ r - 1, 1)`-covering-sequences code over `ZMod 2`. -/
theorem isCoveringSequenceCode_binaryCyclicHammingCode_orbits
    {K : Type*} [Field K] [CharP K 2] [Fintype K]
    {r : ℕ} (hr2 : 2 ≤ r) {α : Kˣ} (hcard : Fintype.card K = 2 ^ r)
    (hα : orderOf α = 2 ^ r - 1)
    {T : Set (List (ZMod 2))}
    (hTsub : T ⊆ List.ofFn '' (binaryCyclicHammingCode r α : Set (Fin (2 ^ r - 1) → ZMod 2)))
    (hTorb : ∀ v ∈ binaryCyclicHammingCode r α, ∃ s ∈ T, List.IsRotated s (List.ofFn v)) :
    IsCoveringSequenceCode T (2 ^ r - 1) (2 ^ r - 1) 1 := by
  have : NeZero (2 ^ r - 1) := ⟨by
    have h4 : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr2
    omega⟩
  have hαn : α ^ (2 ^ r - 1) = 1 := hα ▸ pow_orderOf_eq_one α
  exact isCoveringSequenceCode_of_isCyclicCode_orbits
    (binaryCyclicHammingCode_isCyclicCode hαn)
    (le_of_eq (coveringRadius_binaryCyclicHammingCode hr2 hcard hα))
    hTsub hTorb

/-! ### Orbit counts, extended-word length bound, and `r = 2` concrete instantiation -/

private lemma hasPeriod_of_shift_step {α : Type*} {S : List α} {d : ℕ}
    (hd0 : 0 < d) (hd : d < S.length)
    (hstep : ∀ i (hi : i < S.length),
      S[(i + d) % S.length]'(Nat.mod_lt _ (lt_trans hd0 hd)) = S[i]'hi) :
    HasPeriod S (Nat.gcd d S.length) := by
  have hSne : S ≠ [] := List.ne_nil_of_length_pos (lt_trans hd0 hd)
  have hm : 0 < S.length := lt_trans hd0 hd
  have hiter : ∀ (a i : ℕ) (hi : i < S.length),
      S[(i + a * d) % S.length]'(Nat.mod_lt _ hm) = S[i]'hi := by
    intro a; induction a with
    | zero => intro i hi; simp [Nat.mod_eq_of_lt hi]
    | succ a ih =>
      intro i hi
      have hidx : (i + (a + 1) * d) % S.length = ((i + a * d) % S.length + d) % S.length := by
        rw [Nat.add_mul, one_mul, ← Nat.add_assoc, Nat.mod_add_mod]
      have hcongr : S[(i + (a + 1) * d) % S.length]'(Nat.mod_lt _ hm) =
          S[((i + a * d) % S.length + d) % S.length]'(Nat.mod_lt _ hm) := by congr 1
      rw [hcongr, hstep ((i + a * d) % S.length) (Nat.mod_lt _ hm), ih i hi]
  set g := Nat.gcd d S.length
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hd0
  have hg_dvd : g ∣ S.length := Nat.gcd_dvd_right d S.length
  have hbez := Nat.gcd_eq_gcd_ab d S.length
  set u := Nat.gcdA d S.length
  set v := Nat.gcdB d S.length
  let q : ℕ := u.natAbs + v.natAbs + 1
  have ha_nonneg : 0 ≤ u + (q : ℤ) * (S.length : ℤ) := by
    have : -(u.natAbs : ℤ) ≤ u := by omega
    have h1 : (1 : ℤ) ≤ (S.length : ℤ) := by exact_mod_cast hm
    nlinarith [show (q : ℤ) = (u.natAbs : ℤ) + (v.natAbs : ℤ) + 1 by simp [q]]
  set a : ℕ := (u + (q : ℤ) * (S.length : ℤ)).toNat
  have ha_cast : (a : ℤ) = u + (q : ℤ) * (S.length : ℤ) := Int.toNat_of_nonneg ha_nonneg
  have hmod_eq : (a * d) % S.length = g % S.length := by
    have hz : ((a * d : ℕ) : ℤ) % (S.length : ℤ) = (g : ℤ) % (S.length : ℤ) := by
      have hid : ((a * d : ℕ) : ℤ) = (g : ℤ) + ((q : ℤ) * (d : ℤ) - v) * (S.length : ℤ) := by
        push_cast [ha_cast]; linarith
      rw [hid, Int.add_mul_emod_self_right]
    exact_mod_cast hz
  have hg_step : ∀ i (hi : i < S.length),
      S[(i + g) % S.length]'(Nat.mod_lt _ hm) = S[i]'hi := by
    intro i hi
    have hidx : (i + g) % S.length = (i + a * d) % S.length := by
      calc (i + g) % S.length = (i % S.length + g % S.length) % S.length := Nat.add_mod i g S.length
        _ = (i % S.length + (a * d) % S.length) % S.length := by rw [hmod_eq]
        _ = (i + a * d) % S.length := (Nat.add_mod i (a * d) S.length).symm
    have hcongr : S[(i + g) % S.length]'(Nat.mod_lt _ hm) =
        S[(i + a * d) % S.length]'(Nat.mod_lt _ hm) := by congr 1
    rw [hcongr, hiter a i hi]
  have hg_mult : ∀ (t r₀ : ℕ) (hr₀ : r₀ < g) (hlt : r₀ + t * g < S.length),
      S[r₀ + t * g]'hlt = S[r₀]'(lt_of_lt_of_le hr₀ (Nat.le_of_dvd hm hg_dvd)) := by
    intro t; induction t with
    | zero => intro r₀ hr₀ hlt; simp
    | succ t ih =>
      intro r₀ hr₀ hlt
      have hstep_eq : r₀ + (t + 1) * g = r₀ + t * g + g := by ring
      have hprev : r₀ + t * g < S.length := by omega
      have h1 := hg_step (r₀ + t * g) hprev
      have hmod' : (r₀ + t * g + g) % S.length = r₀ + (t + 1) * g := by
        rw [Nat.mod_eq_of_lt (by omega), hstep_eq]
      have hcongr : S[(r₀ + t * g + g) % S.length]'(Nat.mod_lt _ hm) =
          S[r₀ + (t + 1) * g]'hlt := by congr 1
      rw [← hcongr, h1, ih r₀ hr₀ hprev]
  rw [hasPeriod_iff_forall_getElem hSne]
  refine ⟨hg_pos, hg_dvd, fun i hi ↦ ?_⟩
  have hdiv : i % g + (i / g) * g = i := by rw [Nat.mul_comm]; exact Nat.mod_add_div i g
  have hcongr : S[i]'hi = S[i % g + (i / g) * g]'(by rw [hdiv]; exact hi) := by
    congr 1; exact hdiv.symm
  rw [hcongr, hg_mult (i / g) (i % g) (Nat.mod_lt i hg_pos) (by rw [hdiv]; exact hi)]

private lemma drop_append_take_getElem {α : Type*} (S : List α) {k i : ℕ}
    (hk : k ≤ S.length) (hi : i < S.length) :
    (S.drop k ++ S.take k)[i]'(by
      rw [List.length_append, List.length_drop, List.length_take]; omega) =
      S[(i + k) % S.length]'(Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le i) hi)) := by
  by_cases hik : i + k < S.length
  · rw [List.getElem_append_left (by rw [List.length_drop]; omega), List.getElem_drop]
    congr 1; rw [Nat.mod_eq_of_lt hik]; omega
  · rw [List.getElem_append_right (by rw [List.length_drop]; omega), List.getElem_take]
    congr 1
    rw [show i + k = (i + k - S.length) + S.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), List.length_drop]
    omega

/-- **Full-period orbit bound (`CoverCyclic.tex:412`)**: for any finite set `T` of pairwise
cyclically inequivalent codewords of `binaryCyclicHammingCode r α` (`2 ≤ r`), the subset
`T_full := T.filter IsFullPeriod` satisfies `T_full.card * (2 ^ r - 1) ≤ 2 ^ (2 ^ r - 1 - r)`.
-/
theorem card_fullPeriod_orbits_mul_le {K : Type*} [Field K] [CharP K 2] [Fintype K]
    {r : ℕ} (hr2 : 2 ≤ r) {α : Kˣ} (hcard : Fintype.card K = 2 ^ r)
    (hα : orderOf α = 2 ^ r - 1)
    (T : Finset (List (ZMod 2))) [DecidablePred (IsFullPeriod (α := ZMod 2))]
    (hTsub : ∀ c ∈ T, ∃ v ∈ binaryCyclicHammingCode r α, c = List.ofFn v)
    (hTinj : ∀ c₁ ∈ T, ∀ c₂ ∈ T, List.IsRotated c₁ c₂ → c₁ = c₂) :
    (T.filter IsFullPeriod).card * (2 ^ r - 1) ≤ 2 ^ (2 ^ r - 1 - r) := by
  have hn_pos : 0 < 2 ^ r - 1 := by
    have h4 : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr2
    omega
  have hcyc := binaryCyclicHammingCode_isCyclicCode (hα ▸ pow_orderOf_eq_one α)
  have hc_len : ∀ c ∈ T, c.length = 2 ^ r - 1 := by
    intro c hc; obtain ⟨v, _, rfl⟩ := hTsub c hc; simp
  have hc_mem : ∀ (c : List (ZMod 2)) (hc : c ∈ T) (i : Fin (2 ^ r - 1)),
      (fun j : Fin (2 ^ r - 1) ↦
        c[(i.1 + j.1) % (2 ^ r - 1)]'(by rw [hc_len c hc]; exact Nat.mod_lt _ hn_pos)) ∈
        binaryCyclicHammingCode r α := by
    intro c hc i
    obtain ⟨v, hv, rfl⟩ := hTsub c hc
    have hpow : ∀ k : ℕ, ((cyclicShiftEquiv (ZMod 2) (2 ^ r - 1) ^ k) v) ∈
        binaryCyclicHammingCode r α := by
      intro k; induction k with
      | zero => simpa using hv
      | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hcyc _ ih
    have : NeZero (2 ^ r - 1) := ⟨hn_pos.ne'⟩
    have hrot_mem :
        (fun j : Fin (2 ^ r - 1) ↦
          (List.ofFn v)[(i.1 + j.1) % (2 ^ r - 1)]'(
            by rw [List.length_ofFn]; exact Nat.mod_lt _ hn_pos)) ∈
        cyclicTuples (List.ofFn v) (2 ^ r - 1) :=
      ⟨⟨i.1, by simp [i.2]⟩, funext fun j ↦ by simp [cyclicTuple_apply]⟩
    rw [cyclicTuples_ofFn] at hrot_mem
    obtain ⟨m, hm⟩ := hrot_mem
    rw [hm]; exact hpow m
  let φ : (T.filter IsFullPeriod) × Fin (2 ^ r - 1) → binaryCyclicHammingCode r α :=
    fun p ↦ ⟨fun j : Fin (2 ^ r - 1) ↦
      p.1.1[(p.2.1 + j.1) % (2 ^ r - 1)]'(by
        rw [hc_len p.1.1 (Finset.mem_filter.mp p.1.2).1]; exact Nat.mod_lt _ hn_pos),
      hc_mem p.1.1 (Finset.mem_filter.mp p.1.2).1 p.2⟩
  have hφ_inj : Function.Injective φ := by
    intro ⟨⟨c₁, hc₁⟩, i₁⟩ ⟨⟨c₂, hc₂⟩, i₂⟩ heq
    have hc₁T : c₁ ∈ T := (Finset.mem_filter.mp hc₁).1
    have hc₁_full : IsFullPeriod c₁ := (Finset.mem_filter.mp hc₁).2
    have hc₂T : c₂ ∈ T := (Finset.mem_filter.mp hc₂).1
    have hlen₁ : c₁.length = 2 ^ r - 1 := hc_len c₁ hc₁T
    have hlen₂ : c₂.length = 2 ^ r - 1 := hc_len c₂ hc₂T
    have hcoord : ∀ j : Fin (2 ^ r - 1),
        c₁[(i₁.1 + j.1) % (2 ^ r - 1)]'(by rw [hlen₁]; exact Nat.mod_lt _ hn_pos) =
          c₂[(i₂.1 + j.1) % (2 ^ r - 1)]'(by rw [hlen₂]; exact Nat.mod_lt _ hn_pos) := fun j ↦
      congrFun (congrArg Subtype.val heq) j
    have hrot_eq : c₁.drop i₁.1 ++ c₁.take i₁.1 = c₂.drop i₂.1 ++ c₂.take i₂.1 := by
      refine List.ext_getElem (by
        simp [List.length_drop, List.length_take, hlen₁, hlen₂]) fun j hj₁ hj₂ ↦ ?_
      have hjn : j < 2 ^ r - 1 := by
        simp [List.length_drop, List.length_take, hlen₁] at hj₁; omega
      have h1 := drop_append_take_getElem c₁ (k := i₁.1) (i := j)
        (by rw [hlen₁]; exact le_of_lt i₁.2) (by rw [hlen₁]; exact hjn)
      have h2 := drop_append_take_getElem c₂ (k := i₂.1) (i := j)
        (by rw [hlen₂]; exact le_of_lt i₂.2) (by rw [hlen₂]; exact hjn)
      have hc := hcoord ⟨j, hjn⟩
      have h1' : (c₁.drop i₁.1 ++ c₁.take i₁.1)[j]'hj₁ =
          c₁[(i₁.1 + j) % (2 ^ r - 1)]'(by rw [hlen₁]; exact Nat.mod_lt _ hn_pos) := by
        rw [h1]; congr 1; rw [hlen₁, Nat.add_comm]
      have h2' : (c₂.drop i₂.1 ++ c₂.take i₂.1)[j]'hj₂ =
          c₂[(i₂.1 + j) % (2 ^ r - 1)]'(by rw [hlen₂]; exact Nat.mod_lt _ hn_pos) := by
        rw [h2]; congr 1; rw [hlen₂, Nat.add_comm]
      exact h1'.trans (hc.trans h2'.symm)
    have hrot12 : List.IsRotated c₁ c₂ := by
      have r1 : List.IsRotated (c₁.take i₁.1 ++ c₁.drop i₁.1) (c₁.drop i₁.1 ++ c₁.take i₁.1) :=
        List.isRotated_append
      have r2 : List.IsRotated (c₂.take i₂.1 ++ c₂.drop i₂.1) (c₂.drop i₂.1 ++ c₂.take i₂.1) :=
        List.isRotated_append
      rw [List.take_append_drop] at r1 r2
      exact r1.trans (hrot_eq ▸ r2.symm)
    have hc12 : c₁ = c₂ := hTinj c₁ hc₁T c₂ hc₂T hrot12
    subst hc12
    have hshift : ∀ {a b : ℕ} (hab : a < b) (hb : b < c₁.length)
        (hcd : ∀ j : Fin (2 ^ r - 1),
          c₁[(a + j.1) % (2 ^ r - 1)]'(by rw [hlen₁]; exact Nat.mod_lt _ hn_pos) =
            c₁[(b + j.1) % (2 ^ r - 1)]'(by rw [hlen₁]; exact Nat.mod_lt _ hn_pos)),
        ∀ k (hk : k < c₁.length),
          c₁[(k + (b - a)) % c₁.length]'(
            Nat.mod_lt _ ((Nat.zero_lt_of_lt hab).trans hb)) = c₁[k]'hk := by
      intro a b hab hb hcd k hk
      set n := 2 ^ r - 1
      set j := (k + (n - a)) % n
      have hj : j < n := Nat.mod_lt _ hn_pos
      have hk_n : k < n := by rw [← hlen₁]; exact hk
      have ha_n : a < n := by rw [← hlen₁]; exact hab.trans hb
      have hidx1 : (a + j) % n = k := by
        rw [Nat.add_mod a j n, Nat.mod_mod, ← Nat.add_mod,
          show a + (k + (n - a)) = k + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk_n]
      have hidx2 : (b + j) % n = (k + (b - a)) % c₁.length := by
        rw [hlen₁, Nat.add_mod b j n, Nat.mod_mod, ← Nat.add_mod,
          show b + (k + (n - a)) = (k + (b - a)) + n by omega, Nat.add_mod_right]
      have hc := hcd ⟨j, hj⟩
      have hc1 : c₁[(a + j) % n]'(by rw [hlen₁]; exact Nat.mod_lt _ hn_pos) = c₁[k]'hk := by congr 1
      have hc2 : c₁[(b + j) % n]'(by rw [hlen₁]; exact Nat.mod_lt _ hn_pos) =
          c₁[(k + (b - a)) % c₁.length]'(
            Nat.mod_lt _ ((Nat.zero_lt_of_lt hab).trans hb)) := by congr 1
      exact hc2.symm.trans (hc.symm.trans hc1)
    have hi12 : i₁ = i₂ := by
      by_contra hne
      have hval_ne : i₁.1 ≠ i₂.1 := fun h ↦ hne (Fin.ext h)
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have hst := hshift hlt (by rw [hlen₁]; exact i₂.2) hcoord
        have hper := hasPeriod_of_shift_step (by omega) (by rw [hlen₁]; omega) hst
        exact hc₁_full.2 ⟨Nat.gcd (i₂.1 - i₁.1) c₁.length,
          lt_of_le_of_lt (Nat.gcd_le_left _ (by omega)) (by rw [hlen₁]; omega), hper⟩
      · have hst := hshift hgt (by rw [hlen₁]; exact i₁.2) (fun j ↦ (hcoord j).symm)
        have hper := hasPeriod_of_shift_step (by omega) (by rw [hlen₁]; omega) hst
        exact hc₁_full.2 ⟨Nat.gcd (i₁.1 - i₂.1) c₁.length,
          lt_of_le_of_lt (Nat.gcd_le_left _ (by omega)) (by rw [hlen₁]; omega), hper⟩
    subst hi12; rfl
  let _ : Fintype (binaryCyclicHammingCode r α) := Fintype.ofFinite _
  have hle := Fintype.card_le_of_injective φ hφ_inj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, ← Nat.card_eq_fintype_card,
    natCard_binaryCyclicHammingCode hcard hα] at hle
  exact hle

private noncomputable def binaryListsLt : ℕ → Finset (List (ZMod 2))
  | 0 => ∅
  | m + 1 => binaryListsLt m ∪ ((Finset.univ : Finset (Fin m → ZMod 2)).image List.ofFn)

private lemma card_binaryListsLt (M : ℕ) : (binaryListsLt M).card ≤ 2 ^ M - 1 := by
  induction M with
  | zero => simp [binaryListsLt]
  | succ m ih =>
    calc (binaryListsLt (m + 1)).card
        ≤ (binaryListsLt m).card +
            ((Finset.univ : Finset (Fin m → ZMod 2)).image List.ofFn).card :=
          Finset.card_union_le _ _
      _ ≤ (2 ^ m - 1) + 2 ^ m := by
          have h2 : ((Finset.univ : Finset (Fin m → ZMod 2)).image List.ofFn).card ≤ 2 ^ m :=
            (Finset.card_image_le).trans (by simp [ZMod.card])
          omega
      _ = 2 ^ (m + 1) - 1 := by
          have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
          rw [pow_succ']; omega

private lemma mem_binaryListsLt {M : ℕ} {p : List (ZMod 2)} (hp : p.length < M) :
    p ∈ binaryListsLt M := by
  induction M with
  | zero => omega
  | succ m ih =>
    rw [binaryListsLt, Finset.mem_union]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | heq
    · exact Or.inl (ih hlt)
    · refine Or.inr (Finset.mem_image.mpr ⟨fun i : Fin m ↦ p[i.1]'(by omega),
        Finset.mem_univ _, ?_⟩)
      refine List.ext_getElem (by simp [heq]) fun i hi₁ hi₂ ↦ by simp

/-- **Degenerated orbit bound (`CoverCyclic.tex:411-413`)**: for `2 ≤ r`, any set `T` of binary
sequences of length `2 ^ r - 1` has strictly fewer than `2 ^ (2 ^ (r - 1))` degenerated words.
-/
theorem card_degenerated_orbits_lt {r : ℕ} (hr2 : 2 ≤ r)
    (T : Finset (List (ZMod 2))) [DecidablePred (IsDegenerated (α := ZMod 2))]
    (hTlen : ∀ c ∈ T, c.length = 2 ^ r - 1) :
    (T.filter IsDegenerated).card < 2 ^ (2 ^ (r - 1)) := by
  have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ r), pow_succ']
  have h4 : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr2
  have hn_odd : ¬ 2 ∣ (2 ^ r - 1) := by omega
  have hmp_lt : ∀ c ∈ T.filter IsDegenerated, InformationTheory.minimalPeriod c < 2 ^ (r - 1) := by
    intro c hc
    have hcT : c ∈ T := (Finset.mem_filter.mp hc).1
    have hdeg : IsDegenerated c := (Finset.mem_filter.mp hc).2
    have hlen : c.length = 2 ^ r - 1 := hTlen c hcT
    have hcne : c ≠ [] := List.ne_nil_of_length_pos (by omega)
    set mp := InformationTheory.minimalPeriod c
    have hlt_n : mp < 2 ^ r - 1 := by
      rw [← hlen]; exact (isDegenerated_iff_minimalPeriod_lt hcne).mp hdeg
    have hdvd : mp ∣ 2 ^ r - 1 := by rw [← hlen]; exact minimalPeriod_dvd hcne
    have hpos : 0 < mp := minimalPeriod_pos hcne
    set q := (2 ^ r - 1) / mp
    have hq_mul : mp * q = 2 ^ r - 1 := Nat.mul_div_cancel' hdvd
    have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by rw [hq0, mul_zero] at hq_mul; omega
    have hq_ne1 : q ≠ 1 := fun hq1 ↦ by rw [hq1, mul_one] at hq_mul; omega
    have hq_ne2 : q ≠ 2 := fun hq2 ↦ hn_odd ⟨mp, by rw [← hq_mul, hq2, mul_comm]⟩
    have hq_ge3 : 3 ≤ q := by omega
    have h3mp : 3 * mp ≤ 2 ^ r - 1 := by nlinarith
    have h3mp2 : 3 * mp < 2 * 2 ^ (r - 1) := by omega
    omega
  let Tdeg := T.filter IsDegenerated
  have himg_sub :
      Tdeg.image (fun c ↦ c.take (InformationTheory.minimalPeriod c)) ⊆
        binaryListsLt (2 ^ (r - 1)) := by
    intro p hp
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
    exact mem_binaryListsLt (lt_of_le_of_lt (List.length_take_le _ _) (hmp_lt c hc))
  have hinj :
      Set.InjOn (fun c ↦ c.take (InformationTheory.minimalPeriod c))
        (Tdeg : Set (List (ZMod 2))) := by
    intro c₁ hc₁ c₂ hc₂ hp_eq
    have hc₁T : c₁ ∈ T := (Finset.mem_filter.mp hc₁).1
    have hc₂T : c₂ ∈ T := (Finset.mem_filter.mp hc₂).1
    have hlen₁ : c₁.length = 2 ^ r - 1 := hTlen c₁ hc₁T
    have hlen₂ : c₂.length = 2 ^ r - 1 := hTlen c₂ hc₂T
    have hc₁ne : c₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hc₂ne : c₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hmp_eq : InformationTheory.minimalPeriod c₁ = InformationTheory.minimalPeriod c₂ := by
      have hl1 : (c₁.take (InformationTheory.minimalPeriod c₁)).length =
          InformationTheory.minimalPeriod c₁ := List.length_take_of_le (minimalPeriod_le hc₁ne)
      have hl2 : (c₂.take (InformationTheory.minimalPeriod c₂)).length =
          InformationTheory.minimalPeriod c₂ := List.length_take_of_le (minimalPeriod_le hc₂ne)
      exact hl1.symm.trans ((congrArg List.length hp_eq).trans hl2)
    obtain ⟨_, _, p₁, hp₁len, hrep₁⟩ := hasPeriod_minimalPeriod hc₁ne
    obtain ⟨_, _, p₂, hp₂len, hrep₂⟩ := hasPeriod_minimalPeriod hc₂ne
    have hrec : ∀ {c p : List (ZMod 2)} (hcne : c ≠ [])
        (hlen : p.length = InformationTheory.minimalPeriod c)
        (hrep : c = (List.replicate (c.length / InformationTheory.minimalPeriod c) p).flatten),
        p = c.take (InformationTheory.minimalPeriod c) := by
      intro c p hcne hlen hrep
      have hq_pos : 0 < c.length / InformationTheory.minimalPeriod c :=
        Nat.div_pos (minimalPeriod_le hcne) (minimalPeriod_pos hcne)
      cases hq : c.length / InformationTheory.minimalPeriod c with
      | zero => omega
      | succ k =>
        rw [← hlen]
        conv_rhs => rw [hrep, hq, List.replicate_succ, List.flatten_cons, List.take_left]
    have hp_eq' :
        c₁.take (InformationTheory.minimalPeriod c₁) =
          c₂.take (InformationTheory.minimalPeriod c₂) := hp_eq
    rw [hrep₁, hrep₂, hrec hc₁ne hp₁len hrep₁, hrec hc₂ne hp₂len hrep₂,
      hp_eq', hlen₁, hlen₂, hmp_eq]
  have hcard_le : (T.filter IsDegenerated).card ≤ 2 ^ (2 ^ (r - 1)) - 1 := by
    change Tdeg.card ≤ 2 ^ (2 ^ (r - 1)) - 1
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card himg_sub).trans (card_binaryListsLt _)
  have hpowM : 1 ≤ 2 ^ (2 ^ (r - 1)) := Nat.one_le_pow _ _ (by decide)
  omega

/-- **Extended-word length bound (`CoverCyclic.tex:412-413`)**: extending every orbit representative
`c ∈ T` of `binaryCyclicHammingCode r α` (`2 ≤ r`) by `n - 1 = 2 ^ r - 2` bits yields a
`(2 ^ r - 1, 1)`-covering sequence of total length strictly less than
`2 ^ (2 ^ r - r) + 2 ^ (2 ^ (r - 1) + r + 1)`. -/
theorem sum_extendedLength_binaryCyclicHammingCode_lt
    {K : Type*} [Field K] [CharP K 2] [Fintype K]
    {r : ℕ} (hr2 : 2 ≤ r) {α : Kˣ} (hcard : Fintype.card K = 2 ^ r)
    (hα : orderOf α = 2 ^ r - 1)
    (T : Finset (List (ZMod 2)))
    (hTsub : ∀ c ∈ T, ∃ v ∈ binaryCyclicHammingCode r α, c = List.ofFn v)
    (hTinj : ∀ c₁ ∈ T, ∀ c₂ ∈ T, List.IsRotated c₁ c₂ → c₁ = c₂) :
    ∑ c ∈ T, (InformationTheory.minimalPeriod c + (2 ^ r - 1) - 1) <
      2 ^ (2 ^ r - r) + 2 ^ (2 ^ (r - 1) + r + 1) := by
  classical
  have hn_pos : 0 < 2 ^ r - 1 := by
    have h4 : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr2
    omega
  have hc_len : ∀ c ∈ T, c.length = 2 ^ r - 1 := by
    intro c hc; obtain ⟨v, _, rfl⟩ := hTsub c hc; simp
  have hsplit_sum :
      ∑ c ∈ T, (InformationTheory.minimalPeriod c + (2 ^ r - 1) - 1) =
        ∑ c ∈ T.filter IsFullPeriod, (InformationTheory.minimalPeriod c + (2 ^ r - 1) - 1) +
        ∑ c ∈ T.filter IsDegenerated, (InformationTheory.minimalPeriod c + (2 ^ r - 1) - 1) := by
    have hneg : T.filter (fun c ↦ ¬ IsFullPeriod c) = T.filter IsDegenerated := by
      ext c
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨hcT, hnf⟩ ↦ ⟨hcT, ?_⟩, fun ⟨hcT, hdeg⟩ ↦ ⟨hcT, fun hfull ↦ ?_⟩⟩
      · have hcne : c ≠ [] := List.ne_nil_of_length_pos (by rw [hc_len c hcT]; exact hn_pos)
        have hne : InformationTheory.minimalPeriod c ≠ c.length :=
          fun h ↦ hnf ((isFullPeriod_iff_minimalPeriod_eq hcne).mpr h)
        have hle : InformationTheory.minimalPeriod c ≤ c.length := minimalPeriod_le hcne
        exact (isDegenerated_iff_minimalPeriod_lt hcne).mpr (by omega)
      · exact hfull.2 hdeg
    rw [← hneg]
    exact (Finset.sum_filter_add_sum_filter_not T IsFullPeriod _).symm
  have hfull_sum :
      ∑ c ∈ T.filter IsFullPeriod, (InformationTheory.minimalPeriod c + (2 ^ r - 1) - 1) <
        2 ^ (2 ^ r - r) := by
    have hterm : ∀ c ∈ T.filter IsFullPeriod,
        InformationTheory.minimalPeriod c + (2 ^ r - 1) - 1 = 2 * (2 ^ r - 1) - 1 := by
      intro c hc
      have hcT : c ∈ T := (Finset.mem_filter.mp hc).1
      have hfull : IsFullPeriod c := (Finset.mem_filter.mp hc).2
      rw [(isFullPeriod_iff_minimalPeriod_eq hfull.1).mp hfull, hc_len c hcT]
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    rcases Nat.eq_zero_or_pos (T.filter IsFullPeriod).card with h0 | hpos
    · simp [h0]
    · have hbound := card_fullPeriod_orbits_mul_le hr2 hcard hα T hTsub hTinj
      have hr_add := add_two_le_two_pow hr2
      have hexp_sub : 2 ^ r - r = (2 ^ r - 1 - r) + 1 := by
        generalize 2 ^ r = B at hr_add ⊢; omega
      have hexp : 2 ^ (2 ^ r - r) = 2 * 2 ^ (2 ^ r - 1 - r) := by
        rw [hexp_sub, pow_succ']
      have hlt_mul : (T.filter IsFullPeriod).card * (2 * (2 ^ r - 1) - 1) <
          2 * ((T.filter IsFullPeriod).card * (2 ^ r - 1)) := by
        have h1 : (T.filter IsFullPeriod).card * (2 * (2 ^ r - 1) - 1) +
            (T.filter IsFullPeriod).card =
            2 * ((T.filter IsFullPeriod).card * (2 ^ r - 1)) := by
          have : 2 * (2 ^ r - 1) - 1 + 1 = 2 * (2 ^ r - 1) := by omega
          calc (T.filter IsFullPeriod).card * (2 * (2 ^ r - 1) - 1) +
                (T.filter IsFullPeriod).card
              = (T.filter IsFullPeriod).card * (2 * (2 ^ r - 1) - 1 + 1) := by ring
            _ = (T.filter IsFullPeriod).card * (2 * (2 ^ r - 1)) := by rw [this]
            _ = 2 * ((T.filter IsFullPeriod).card * (2 ^ r - 1)) := by ring
        linarith
      calc (T.filter IsFullPeriod).card * (2 * (2 ^ r - 1) - 1)
          < 2 * ((T.filter IsFullPeriod).card * (2 ^ r - 1)) := hlt_mul
        _ ≤ 2 * 2 ^ (2 ^ r - 1 - r) := Nat.mul_le_mul_left 2 hbound
        _ = 2 ^ (2 ^ r - r) := hexp.symm
  have hdeg_sum :
      ∑ c ∈ T.filter IsDegenerated, (InformationTheory.minimalPeriod c + (2 ^ r - 1) - 1) ≤
        2 ^ (2 ^ (r - 1) + r + 1) := by
    have hterm : ∀ c ∈ T.filter IsDegenerated,
        InformationTheory.minimalPeriod c + (2 ^ r - 1) - 1 ≤ 2 ^ (r + 1) := by
      intro c hc
      have hcT : c ∈ T := (Finset.mem_filter.mp hc).1
      have hdeg : IsDegenerated c := (Finset.mem_filter.mp hc).2
      have hlen : c.length = 2 ^ r - 1 := hc_len c hcT
      have hcne : c ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hlt : InformationTheory.minimalPeriod c < 2 ^ r - 1 := by
        rw [← hlen]; exact (isDegenerated_iff_minimalPeriod_lt hcne).mp hdeg
      have h2r : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
      omega
    have hdeg_lt := card_degenerated_orbits_lt hr2 T hc_len
    calc ∑ c ∈ T.filter IsDegenerated, (InformationTheory.minimalPeriod c + (2 ^ r - 1) - 1)
        ≤ ∑ _c ∈ T.filter IsDegenerated, 2 ^ (r + 1) := Finset.sum_le_sum hterm
      _ = (T.filter IsDegenerated).card * 2 ^ (r + 1) := by simp
      _ ≤ 2 ^ (2 ^ (r - 1)) * 2 ^ (r + 1) := Nat.mul_le_mul_right _ hdeg_lt.le
      _ = 2 ^ (2 ^ (r - 1) + r + 1) := by rw [← pow_add, Nat.add_assoc]
  rw [hsplit_sum]; omega

/-- Concrete `r = 2` instantiation of Section 3.1 over `GaloisField 2 2`: existence of a primitive
element `α` of order `3 = 2 ^ 2 - 1` yielding the `[3, 1, 3]_2` cyclic Hamming code of covering
radius `1`, containing both degenerated words `[0, 0, 0]` and `[1, 1, 1]`. -/
theorem binaryCyclicHammingCode_two_realization :
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (_ : Fintype K) (α : Kˣ),
      Fintype.card K = 4 ∧
      orderOf α = 3 ∧
      IsCyclicCode (binaryCyclicHammingCode 2 α) ∧
      Module.finrank (ZMod 2) (binaryCyclicHammingCode 2 α) = 1 ∧
      coveringRadius (binaryCyclicHammingCode 2 α : Set (Fin 3 → ZMod 2)) = 1 ∧
      (fun _ : Fin 3 ↦ (0 : ZMod 2)) ∈ binaryCyclicHammingCode 2 α ∧
      (fun _ : Fin 3 ↦ (1 : ZMod 2)) ∈ binaryCyclicHammingCode 2 α := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  let _ : DecidableEq (GaloisField 2 2) := Classical.decEq _
  have hcard : Fintype.card (GaloisField 2 2) = 2 ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 2 (by decide)
  obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := (GaloisField 2 2)ˣ)
  have hord : orderOf α = 3 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hα_gen, Nat.card_eq_fintype_card,
      Fintype.card_units, hcard]
    decide
  have hexp : 2 ^ 2 - 1 = 3 := by decide
  have hα3 : α ^ (2 ^ 2 - 1) = 1 := by
    rw [hexp, ← hord]; exact pow_orderOf_eq_one α
  have hdeg0 : IsDegenerated ([0, 0, 0] : List (ZMod 2)) :=
    ⟨1, by decide, ⟨by decide, by decide, ⟨[0], rfl, rfl⟩⟩⟩
  have hdeg1 : IsDegenerated ([1, 1, 1] : List (ZMod 2)) :=
    ⟨1, by decide, ⟨by decide, by decide, ⟨[1], rfl, rfl⟩⟩⟩
  have hm0 := mem_binaryCyclicHammingCode_of_isDegenerated (r := 2) hord (S := [0, 0, 0]) rfl hdeg0
  have hm1 := mem_binaryCyclicHammingCode_of_isDegenerated (r := 2) hord (S := [1, 1, 1]) rfl hdeg1
  refine ⟨GaloisField 2 2, inferInstance, inferInstance, inferInstance, α, hcard, hord,
    binaryCyclicHammingCode_isCyclicCode hα3, ?_, ?_, ?_, ?_⟩
  · simpa using finrank_binaryCyclicHammingCode (r := 2) hcard hord
  · simpa using coveringRadius_binaryCyclicHammingCode (r := 2) (by decide) hcard hord
  · convert hm0 using 1; ext i; fin_cases i <;> rfl
  · convert hm1 using 1; ext i; fin_cases i <;> rfl

end BinaryCyclicHamming

/-! ### Subsection 3.2: Self-dual sequences and `(2^r, 1)`-covering sequences -/

section SelfDualSequences

/-- Bitwise binary complement of a sequence over `ZMod 2`, mapping `0 ↦ 1` and `1 ↦ 0`. -/
def bitComplement (S : List (ZMod 2)) : List (ZMod 2) :=
  S.map fun b ↦ b + 1

/-- Definitional expansion of `bitComplement`. -/
theorem bitComplement_def (S : List (ZMod 2)) :
    bitComplement S = S.map fun b ↦ b + 1 := by
  induction S <;> simp [bitComplement]

/-- Bitwise complementation preserves sequence length. -/
@[simp, grind =]
theorem length_bitComplement (S : List (ZMod 2)) :
    (bitComplement S).length = S.length := by
  simp [bitComplement]

/-- Entrywise evaluation of `bitComplement`. -/
@[simp, grind =]
theorem getElem_bitComplement (S : List (ZMod 2)) (i : ℕ) (hi : i < (bitComplement S).length) :
    (bitComplement S)[i]'hi = S[i]'(by simpa using hi) + 1 := by
  simp [bitComplement]

/-- Bitwise complementation is an involution on binary sequences. -/
@[simp]
theorem bitComplement_bitComplement (S : List (ZMod 2)) :
    bitComplement (bitComplement S) = S := by
  induction S with
  | nil => rfl
  | cons b t ih =>
    have hb : b + 1 + 1 = b := by fin_cases b <;> rfl
    simp only [bitComplement, List.map_cons, hb] at ih ⊢
    exact congrArg (b :: ·) ih

/-- Bitwise complementation distributes over list concatenation. -/
@[simp]
theorem bitComplement_append (u v : List (ZMod 2)) :
    bitComplement (u ++ v) = bitComplement u ++ bitComplement v := by
  simp [bitComplement]

/-- A binary sequence `S : List (ZMod 2)` is a *self-dual sequence* (Etzion, Section 3.2) if it
has full period (`IsFullPeriod S`) and is cyclically invariant under bitwise complementation
(`List.IsRotated S (bitComplement S)`). -/
def IsSelfDualSequence (S : List (ZMod 2)) : Prop :=
  IsFullPeriod S ∧ List.IsRotated S (bitComplement S)

/-- Definitional expansion of `IsSelfDualSequence`. -/
theorem isSelfDualSequence_def (S : List (ZMod 2)) :
    IsSelfDualSequence S ↔ IsFullPeriod S ∧ List.IsRotated S (bitComplement S) :=
  Iff.rfl

/-- **Structural characterization of self-dual sequences (`CoverCyclic.tex:444-445`)**: a binary
sequence `S` is a self-dual sequence if and only if it has full period and decomposes as
`S = X ++ bitComplement X` for a half-length word `X`. -/
theorem isSelfDualSequence_iff_exists_half_complement (S : List (ZMod 2)) :
    IsSelfDualSequence S ↔
      IsFullPeriod S ∧ ∃ X : List (ZMod 2), S = X ++ bitComplement X := by
  rw [isSelfDualSequence_def]
  refine and_congr_right fun hfull ↦ ?_
  constructor
  · intro hrot
    have hSne : S ≠ [] := hfull.1
    have hm : 0 < S.length := List.length_pos_of_ne_nil hSne
    obtain ⟨k, hk_le, hrot_eq⟩ := List.isRotated_iff_mod.mp hrot
    rw [List.rotate_eq_drop_append_take hk_le] at hrot_eq
    have hk : k < S.length := by
      rcases lt_or_eq_of_le hk_le with hlt | rfl
      · exact hlt
      · simp only [List.drop_length, List.take_length, List.nil_append] at hrot_eq
        rcases S with _ | ⟨b, t⟩
        · exact absurd rfl hSne
        · simp only [bitComplement, List.map_cons, List.cons.injEq] at hrot_eq
          fin_cases b <;> cases hrot_eq.1
    have hstep : ∀ i (hi : i < S.length),
        S[(i + k) % S.length]'(Nat.mod_lt _ hm) = S[i]'hi + 1 := by
      intro i hi
      have h1 := drop_append_take_getElem S hk_le hi
      have h2 : (S.drop k ++ S.take k)[i]'(by
          rw [List.length_append, List.length_drop, List.length_take]; omega) =
          (bitComplement S)[i]'(by rw [length_bitComplement]; exact hi) := by congr 1
      rw [getElem_bitComplement] at h2
      exact h1.symm.trans h2
    have hstep2 : ∀ i (hi : i < S.length),
        S[(i + 2 * k) % S.length]'(Nat.mod_lt _ hm) = S[i]'hi := by
      intro i hi
      have hidx : (i + 2 * k) % S.length = ((i + k) % S.length + k) % S.length := by
        rw [show i + 2 * k = (i + k) + k by omega, Nat.mod_add_mod]
      have hcongr : S[(i + 2 * k) % S.length]'(Nat.mod_lt _ hm) =
          S[((i + k) % S.length + k) % S.length]'(Nat.mod_lt _ hm) := by congr 1
      rw [hcongr, hstep ((i + k) % S.length) (Nat.mod_lt _ hm), hstep i hi]
      generalize S[i]'hi = b; fin_cases b <;> rfl
    have hk0 : 0 < k := by
      by_contra hk_not
      have hk_eq : k = 0 := by omega
      have h0 := hstep 0 hm
      simp only [hk_eq, add_zero, Nat.mod_eq_of_lt hm] at h0
      generalize S[0]'hm = b at h0
      fin_cases b <;> cases h0
    have h2k_eq : 2 * k = S.length := by
      by_cases hlt_m : 2 * k < S.length
      · have hper := hasPeriod_of_shift_step (by omega) hlt_m hstep2
        exact False.elim (hfull.2 ⟨Nat.gcd (2 * k) S.length,
          lt_of_le_of_lt (Nat.gcd_le_left _ (by omega)) hlt_m, hper⟩)
      · by_cases heq_m : 2 * k = S.length
        · exact heq_m
        · set d := 2 * k - S.length
          have hstep_d : ∀ i (hi : i < S.length),
              S[(i + d) % S.length]'(Nat.mod_lt _ hm) = S[i]'hi := by
            intro i hi
            have hidx : (i + d) % S.length = (i + 2 * k) % S.length := by
              rw [show i + 2 * k = (i + d) + S.length by omega, Nat.add_mod_right]
            have hcongr : S[(i + d) % S.length]'(Nat.mod_lt _ hm) =
                S[(i + 2 * k) % S.length]'(Nat.mod_lt _ hm) := by congr 1
            rw [hcongr, hstep2 i hi]
          have hper := hasPeriod_of_shift_step (by omega) (by omega) hstep_d
          exact False.elim (hfull.2 ⟨Nat.gcd d S.length,
            lt_of_le_of_lt (Nat.gcd_le_left _ (by omega)) (by omega), hper⟩)
    refine ⟨S.take k, ?_⟩
    have hdrop : S.drop k = bitComplement (S.take k) := by
      refine List.ext_getElem
        (by simp [List.length_drop, List.length_take]; omega) fun i hi₁ hi₂ ↦ ?_
      have hik : i < k := by simp [List.length_drop] at hi₁; omega
      rw [List.getElem_drop, getElem_bitComplement, List.getElem_take]
      have hst := hstep i (by omega)
      have hidx : k + i = (i + k) % S.length := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hcongr : S[k + i]'(by omega) = S[(i + k) % S.length]'(Nat.mod_lt _ hm) := by congr 1
      rw [hcongr, hst]
    rw [← hdrop]
    exact (List.take_append_drop k S).symm
  · rintro ⟨X, rfl⟩
    rw [bitComplement_append, bitComplement_bitComplement]
    exact List.isRotated_append

/-- Every self-dual sequence has even length. -/
theorem even_length_of_isSelfDualSequence {S : List (ZMod 2)} (hS : IsSelfDualSequence S) :
    Even S.length := by
  obtain ⟨_, X, rfl⟩ := (isSelfDualSequence_iff_exists_half_complement S).mp hS
  exact ⟨X.length, by simp⟩

/-- Positive witness: `[0, 1]` is a self-dual sequence of length `2`. -/
theorem isSelfDualSequence_witness_two : IsSelfDualSequence ([0, 1] : List (ZMod 2)) := by
  rw [isSelfDualSequence_iff_exists_half_complement]
  refine ⟨isFullPeriod_of_prime_length (by decide) ?_, [0], rfl⟩
  rintro ⟨a, ha⟩
  fin_cases a <;> cases ha

/-- Positive witness: `[0, 0, 1, 1]` is a self-dual sequence of length `4`. -/
theorem isSelfDualSequence_witness_four : IsSelfDualSequence ([0, 0, 1, 1] : List (ZMod 2)) := by
  rw [isSelfDualSequence_iff_exists_half_complement]
  refine ⟨⟨by decide, ?_⟩, [0, 0], rfl⟩
  rintro ⟨ℓ, hlt, hℓ0, hdvd, p, hplen, hrep⟩
  have hle : ℓ ≤ 3 := by simp at hlt; omega
  interval_cases ℓ
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hplen
    fin_cases a <;> cases hrep
  · rcases p with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> cases hplen
    fin_cases a <;> fin_cases b <;> cases hrep
  · rcases hdvd with ⟨w, hw⟩; simp at hw; omega

/-- Negative witness: `[0, 1, 0, 1]` is cyclically invariant under bitwise complementation but is
degenerated of period `2`, hence not a self-dual sequence. -/
theorem not_isSelfDualSequence_witness_four :
    ¬ IsSelfDualSequence ([0, 1, 0, 1] : List (ZMod 2)) := by
  intro hS
  exact hS.1.2 ⟨2, by decide, ⟨by decide, by decide, ⟨[0, 1], rfl, rfl⟩⟩⟩

/-- **Section 3.2 asymptotic optimality bound (`CoverCyclic.tex:449-452`)**: for `3 ≤ r`,
applying Construction MC to `2 ^ (2 ^ r - 2 * r - 2)` sequences of length `2 ^ (r + 2)` (extending
each by `2 ^ r - 1` bits) yields a `(2 ^ r, 1)_2`-covering sequence of total length strictly less
than `(5 / 4) * 2 ^ (2 ^ r - r)` (within a factor of `1.25` from the optimal `(2^r, 1)_2`-covering
code size `2 ^ (2 ^ r - r)`). -/
theorem selfDual_csc_extended_length_lt {r : ℕ} (hr3 : 3 ≤ r) :
    ((2 ^ (2 ^ r - 2 * r - 2) * (2 ^ (r + 2) + 2 ^ r - 1) : ℕ) : ℝ) <
      (5 / 4 : ℝ) * (2 : ℝ) ^ (2 ^ r - r) := by
  have hexp_ge : 2 * r + 2 ≤ 2 ^ r := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr3
    induction m with
    | zero => decide
    | succ m ih =>
      have hpow : 1 ≤ 2 ^ (3 + m) := Nat.one_le_pow _ _ (by decide)
      have hih := ih (Nat.le_add_right 3 m)
      conv_rhs => rw [show 3 + (m + 1) = (3 + m) + 1 by omega, pow_succ]
      omega
  have h1 : 2 ^ (2 ^ r - 2 * r - 2) * 2 ^ (r + 2) = 2 ^ (2 ^ r - r) := by
    rw [← pow_add]; congr 1; omega
  have h2 : 2 ^ (2 ^ r - 2 * r - 2) * 2 ^ r = 2 ^ (2 ^ r - r - 2) := by
    rw [← pow_add]; congr 1; omega
  have hpos_pow : 1 ≤ 2 ^ (2 ^ r - 2 * r - 2) := Nat.one_le_pow _ _ (by decide)
  have hnat_lt :
      2 ^ (2 ^ r - 2 * r - 2) * (2 ^ (r + 2) + 2 ^ r - 1) <
        2 ^ (2 ^ r - r) + 2 ^ (2 ^ r - r - 2) := by
    have hpos_r : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by decide)
    have hsub : 2 ^ (r + 2) + 2 ^ r - 1 + 1 = 2 ^ (r + 2) + 2 ^ r :=
      Nat.sub_add_cancel (Nat.le_add_left_of_le hpos_r)
    have hmul :
        2 ^ (2 ^ r - 2 * r - 2) * (2 ^ (r + 2) + 2 ^ r - 1) + 2 ^ (2 ^ r - 2 * r - 2) =
          2 ^ (2 ^ r - r) + 2 ^ (2 ^ r - r - 2) := by
      calc 2 ^ (2 ^ r - 2 * r - 2) * (2 ^ (r + 2) + 2 ^ r - 1) + 2 ^ (2 ^ r - 2 * r - 2)
          = 2 ^ (2 ^ r - 2 * r - 2) * ((2 ^ (r + 2) + 2 ^ r - 1) + 1) := by ring
        _ = 2 ^ (2 ^ r - 2 * r - 2) * (2 ^ (r + 2) + 2 ^ r) := by rw [hsub]
        _ = 2 ^ (2 ^ r - 2 * r - 2) * 2 ^ (r + 2) + 2 ^ (2 ^ r - 2 * r - 2) * 2 ^ r := by ring
        _ = 2 ^ (2 ^ r - r) + 2 ^ (2 ^ r - r - 2) := by rw [h1, h2]
    linarith
  have hreal_lt :
      ((2 ^ (2 ^ r - 2 * r - 2) * (2 ^ (r + 2) + 2 ^ r - 1) : ℕ) : ℝ) <
        (2 : ℝ) ^ (2 ^ r - r) + (2 : ℝ) ^ (2 ^ r - r - 2) := by
    exact_mod_cast hnat_lt
  have hquarter : (2 : ℝ) ^ (2 ^ r - r) = 4 * (2 : ℝ) ^ (2 ^ r - r - 2) := by
    have heq : 2 ^ r - r = (2 ^ r - r - 2) + 2 := by omega
    rw [heq, pow_add]; norm_num; ring
  linarith

/-- Total extended length bound for any finite `(2 ^ r, 2 ^ (r + 2), 1)`-CSC `C` of cardinality
`C.card ≤ 2 ^ (2 ^ r - 2 * r - 2)` (`3 ≤ r`): extending each codeword of `C` by `2 ^ r - 1`
bits yields total length strictly less than `(5 / 4) * 2 ^ (2 ^ r - r)`. -/
theorem selfDual_csc_extended_length_le_of_card_le {r : ℕ} (hr3 : 3 ≤ r)
    (C : Finset (List (ZMod 2))) (hcard : C.card ≤ 2 ^ (2 ^ r - 2 * r - 2)) :
    ((C.card * (2 ^ (r + 2) + 2 ^ r - 1) : ℕ) : ℝ) <
      (5 / 4 : ℝ) * (2 : ℝ) ^ (2 ^ r - r) := by
  have hle : ((C.card * (2 ^ (r + 2) + 2 ^ r - 1) : ℕ) : ℝ) ≤
      ((2 ^ (2 ^ r - 2 * r - 2) * (2 ^ (r + 2) + 2 ^ r - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right _ hcard
  exact lt_of_le_of_lt hle (selfDual_csc_extended_length_lt hr3)

end SelfDualSequences

end Papers.arxiv_2607_14840
