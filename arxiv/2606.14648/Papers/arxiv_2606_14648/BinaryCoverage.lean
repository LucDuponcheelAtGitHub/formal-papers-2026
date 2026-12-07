module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Chumpitaz-Flores, My Duong, Juan S.
   Borrero, Kaixun Hua, "Which Directions Matter? Sparse Design for Affine Robust Optimization",
   arXiv:2606.14648 (v1), https://arxiv.org/abs/2606.14648v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14648.Formulation
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Binary Directional Coverage Carrier, Objective, and Encodings (`arXiv:2606.14648v1`)

Lean 4 formalization under standard Lean axioms of the finite `{0, 1}`-valued directional coverage
carrier, Euclidean support-coverage objective, decision language, and row-major Turing-machine
encodings for Sections 4.1 and 4.3 of Pedro Chumpitaz-Flores, My Duong, Juan S. Borrero, and
Kaixun Hua, *Which Directions Matter? Sparse Design for Affine Robust Optimization*
(`arXiv:2606.14648v1`, <https://arxiv.org/abs/2606.14648v1>).

## Main declarations

- **Carrier & Euclidean `{0, 1}` objective**:
  `Papers.arxiv_2606_14648.BinaryDirCoverageInstance`,
  `Papers.arxiv_2606_14648.BinaryDirCoverageInstance.dictVec`,
  `Papers.arxiv_2606_14648.BinaryDirCoverageInstance.dictVec_mem_zero_one`,
  `Papers.arxiv_2606_14648.BinaryDirCoverageInstance.probeVec`,
  `Papers.arxiv_2606_14648.BinaryDirCoverageInstance.probeVec_mem_zero_one`,
  `Papers.arxiv_2606_14648.BinaryDirCoverageInstance.probeSet`,
  `Papers.arxiv_2606_14648.BinaryDirCoverageInstance.binaryCoverageObj`,
  `Papers.arxiv_2606_14648.BinaryDirCoverageInstance.binaryCoverageObj_eq_supportCoverage`,
  `Papers.arxiv_2606_14648.BinaryDirCoverageInstance.IsFeasibleSubset`,
  `Papers.arxiv_2606_14648.BinaryDirCoverageInstance.coverageOfNatFinset`,
  `Papers.arxiv_2606_14648.BinaryDirCoverageInstance.optVal`,
  `Papers.arxiv_2606_14648.BinaryDirCoverageInstance.IsApprox`,
  `Papers.arxiv_2606_14648.binaryDirCoverageDecisionLanguage`.
- **Encodings & polynomial-time combinators**:
  `Papers.arxiv_2606_14648.BinaryDirCoverageInstance.dictFlat`,
  `Papers.arxiv_2606_14648.BinaryDirCoverageInstance.probeFlat`,
  `Papers.arxiv_2606_14648.encodeBinaryDirCoverage`,
  `Papers.arxiv_2606_14648.encodeBinaryDirCoverageDecision`,
  `Papers.arxiv_2606_14648.encodeBinaryDirCoverage_injective`,
  `Papers.arxiv_2606_14648.encodeBinaryDirCoverageDecision_injective`,
  `Papers.arxiv_2606_14648.mkBinaryDirCoverage`.

## Source correspondence

`arXiv:2606.14648v1`: Section 4.1 (`content/1_Method.tex`, Equations (9)–(10)), Section 4.3, and
Appendices D.6, D.7, D.9 (`content/0_appendix_theo_1.tex`).

## Formalization Notes

None.
-/

public section

open Finset
open Computability (ComputableInPolyTime encodeProdList unaryUnit)
open scoped InnerProductSpace

namespace Papers.arxiv_2606_14648

/-! ### 1. Binary Directional Coverage Carrier and Objective -/

/-- Finite `{0, 1}`-valued directional coverage design instance with ambient dimension `p`,
dictionary size `N`, probe-set size `m`, binary indicator tables `dictBits` and `probeBits`, and
selection cardinality budget `budget`. -/
structure BinaryDirCoverageInstance where
  /-- Ambient Euclidean dimension `p`. -/ p : ℕ
  /-- Number `N` of dictionary directions. -/ N : ℕ
  /-- Number `m` of evaluation probe directions. -/ m : ℕ
  /-- Binary coordinate indicators `dictBits i j` for dictionary atom `i`. -/
  dictBits : Fin N → Fin p → Bool
  /-- Binary coordinate indicators `probeBits r j` for probe direction `r`. -/
  probeBits : Fin m → Fin p → Bool
  /-- Cardinality budget `budget` on the selected dictionary subset. -/ budget : ℕ
  deriving DecidableEq

/-- Extensionality for `BinaryDirCoverageInstance`. -/
@[ext]
theorem BinaryDirCoverageInstance.ext {inst₁ inst₂ : BinaryDirCoverageInstance}
    (hp : inst₁.p = inst₂.p) (hN : inst₁.N = inst₂.N) (hm : inst₁.m = inst₂.m)
    (hdict : HEq inst₁.dictBits inst₂.dictBits) (hprobe : HEq inst₁.probeBits inst₂.probeBits)
    (hbudget : inst₁.budget = inst₂.budget) : inst₁ = inst₂ := by
  cases inst₁; cases inst₂; simp only at hp hN hm hdict hprobe hbudget
  subst hp hN hm hbudget; cases hdict; cases hprobe; rfl

noncomputable section EuclideanObjective

namespace BinaryDirCoverageInstance

/-- Euclidean `{0, 1}`-valued dictionary atom `d_i ∈ EuclideanSpace ℝ (Fin inst.p)`. -/
def dictVec (inst : BinaryDirCoverageInstance) (i : Fin inst.N) :
    EuclideanSpace ℝ (Fin inst.p) :=
  WithLp.toLp 2 fun j : Fin inst.p ↦ if inst.dictBits i j then 1 else 0

lemma dictVec_def (inst : BinaryDirCoverageInstance) (i : Fin inst.N) :
    inst.dictVec i =
      WithLp.toLp 2 fun j : Fin inst.p ↦ if inst.dictBits i j then 1 else 0 := by rfl

@[simp, grind =]
lemma dictVec_apply (inst : BinaryDirCoverageInstance) (i : Fin inst.N) (j : Fin inst.p) :
    inst.dictVec i j = if inst.dictBits i j then 1 else 0 := by rfl

/-- Every coordinate of `inst.dictVec i` lies in `{0, 1}`. -/
theorem dictVec_mem_zero_one (inst : BinaryDirCoverageInstance) (i : Fin inst.N)
    (j : Fin inst.p) : inst.dictVec i j = 0 ∨ inst.dictVec i j = 1 := by
  cases h : inst.dictBits i j <;> simp [h]

/-- Euclidean `{0, 1}`-valued probe direction `s_r ∈ EuclideanSpace ℝ (Fin inst.p)`. -/
def probeVec (inst : BinaryDirCoverageInstance) (r : Fin inst.m) :
    EuclideanSpace ℝ (Fin inst.p) :=
  WithLp.toLp 2 fun j : Fin inst.p ↦ if inst.probeBits r j then 1 else 0

lemma probeVec_def (inst : BinaryDirCoverageInstance) (r : Fin inst.m) :
    inst.probeVec r =
      WithLp.toLp 2 fun j : Fin inst.p ↦ if inst.probeBits r j then 1 else 0 := by rfl

@[simp, grind =]
lemma probeVec_apply (inst : BinaryDirCoverageInstance) (r : Fin inst.m) (j : Fin inst.p) :
    inst.probeVec r j = if inst.probeBits r j then 1 else 0 := by rfl

/-- Every coordinate of `inst.probeVec r` lies in `{0, 1}`. -/
theorem probeVec_mem_zero_one (inst : BinaryDirCoverageInstance) (r : Fin inst.m)
    (j : Fin inst.p) : inst.probeVec r j = 0 ∨ inst.probeVec r j = 1 := by
  cases h : inst.probeBits r j <;> simp [h]

/-- Finite probe direction set `T = {probeVec inst r | r ∈ Fin inst.m}`. -/
def probeSet (inst : BinaryDirCoverageInstance) : Finset (EuclideanSpace ℝ (Fin inst.p)) :=
  (Finset.univ : Finset (Fin inst.m)).image inst.probeVec

lemma probeSet_def (inst : BinaryDirCoverageInstance) :
    inst.probeSet = (Finset.univ : Finset (Fin inst.m)).image inst.probeVec := by rfl

@[simp, grind =]
lemma mem_probeSet_iff (inst : BinaryDirCoverageInstance) (s : EuclideanSpace ℝ (Fin inst.p)) :
    s ∈ inst.probeSet ↔ ∃ r : Fin inst.m, inst.probeVec r = s := by simp [probeSet_def]

/-- Directional coverage objective `F(S; T) = |T|⁻¹ ∑_{s ∈ T} dirSupport inst.dictVec S s`. -/
def binaryCoverageObj (inst : BinaryDirCoverageInstance) (S : Finset (Fin inst.N)) : ℝ :=
  ((inst.probeSet).card : ℝ)⁻¹ * ∑ s ∈ inst.probeSet, dirSupport inst.dictVec S s

lemma binaryCoverageObj_def (inst : BinaryDirCoverageInstance) (S : Finset (Fin inst.N)) :
    inst.binaryCoverageObj S =
      ((inst.probeSet).card : ℝ)⁻¹ * ∑ s ∈ inst.probeSet, dirSupport inst.dictVec S s := by rfl

@[simp, grind =]
lemma binaryCoverageObj_empty (inst : BinaryDirCoverageInstance) :
    inst.binaryCoverageObj ∅ = 0 := by simp [binaryCoverageObj_def]

lemma binaryCoverageObj_nonneg (inst : BinaryDirCoverageInstance) (S : Finset (Fin inst.N)) :
    0 ≤ inst.binaryCoverageObj S :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun s _ ↦ dirSupport_nonneg inst.dictVec S s)

/-- Direct bridge connecting `BinaryDirCoverageInstance.binaryCoverageObj` (Equation (10))
to Section 4.1's `supportCoverage` (Equation (9)). -/
theorem binaryCoverageObj_eq_supportCoverage (inst : BinaryDirCoverageInstance)
    (S : Finset (Fin inst.N)) :
    inst.binaryCoverageObj S = supportCoverage inst.dictVec inst.probeSet S := by
  rw [binaryCoverageObj_def, supportCoverage_def]

/-- When `inst.probeVec` is injective, `inst.binaryCoverageObj S` (and hence
`supportCoverage inst.dictVec inst.probeSet S`) equals the uniform average over `Fin inst.m`. -/
theorem binaryCoverageObj_eq_inv_card_mul_sum_of_injective (inst : BinaryDirCoverageInstance)
    (hinj : Function.Injective inst.probeVec) (S : Finset (Fin inst.N)) :
    inst.binaryCoverageObj S =
      (inst.m : ℝ)⁻¹ * ∑ r : Fin inst.m, dirSupport inst.dictVec S (inst.probeVec r) := by
  rw [binaryCoverageObj_def, probeSet_def, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin, Finset.sum_image fun _ _ _ _ h ↦ hinj h]

/-- Feasibility of `S : Finset ℕ`: every `i ∈ S` satisfies `i < inst.N` and `S.card ≤ inst.budget`.
-/
@[expose] def IsFeasibleSubset (inst : BinaryDirCoverageInstance) (S : Finset ℕ) : Prop :=
  (∀ i ∈ S, i < inst.N) ∧ S.card ≤ inst.budget

lemma isFeasibleSubset_def (inst : BinaryDirCoverageInstance) (S : Finset ℕ) :
    inst.IsFeasibleSubset S = ((∀ i ∈ S, i < inst.N) ∧ S.card ≤ inst.budget) := by rfl

@[simp, grind =]
lemma isFeasibleSubset_iff (inst : BinaryDirCoverageInstance) (S : Finset ℕ) :
    inst.IsFeasibleSubset S ↔ (∀ i ∈ S, i < inst.N) ∧ S.card ≤ inst.budget := by rfl

lemma isFeasibleSubset_empty (inst : BinaryDirCoverageInstance) : inst.IsFeasibleSubset ∅ :=
  ⟨by simp, Nat.zero_le inst.budget⟩

/-- Decidability of `BinaryDirCoverageInstance.IsFeasibleSubset`. -/
instance instDecidablePredIsFeasibleSubset (inst : BinaryDirCoverageInstance) :
    DecidablePred inst.IsFeasibleSubset :=
  fun S ↦ inferInstanceAs (Decidable ((∀ i ∈ S, i < inst.N) ∧ S.card ≤ inst.budget))

/-- Directional coverage objective evaluated on the `Fin inst.N` subset induced by `S`. -/
def coverageOfNatFinset (inst : BinaryDirCoverageInstance) (S : Finset ℕ) : ℝ :=
  inst.binaryCoverageObj (Finset.univ.filter fun i : Fin inst.N ↦ i.1 ∈ S)

lemma coverageOfNatFinset_def (inst : BinaryDirCoverageInstance) (S : Finset ℕ) :
    inst.coverageOfNatFinset S =
      inst.binaryCoverageObj (Finset.univ.filter fun i : Fin inst.N ↦ i.1 ∈ S) := by rfl

@[simp, grind =]
lemma coverageOfNatFinset_empty (inst : BinaryDirCoverageInstance) :
    inst.coverageOfNatFinset ∅ = 0 := by simp [coverageOfNatFinset_def]

lemma coverageOfNatFinset_nonneg (inst : BinaryDirCoverageInstance) (S : Finset ℕ) :
    0 ≤ inst.coverageOfNatFinset S := inst.binaryCoverageObj_nonneg _

/-- Finite family of all feasible index subsets `S ⊆ {0, ..., inst.N - 1}` with
`S.card ≤ inst.budget`. -/
def feasibleFinsets (inst : BinaryDirCoverageInstance) : Finset (Finset ℕ) :=
  (Finset.range inst.N).powerset.filter fun S ↦ S.card ≤ inst.budget

lemma feasibleFinsets_def (inst : BinaryDirCoverageInstance) :
    inst.feasibleFinsets =
      (Finset.range inst.N).powerset.filter fun S ↦ S.card ≤ inst.budget := by rfl

@[simp, grind =]
lemma mem_feasibleFinsets_iff (inst : BinaryDirCoverageInstance) (S : Finset ℕ) :
    S ∈ inst.feasibleFinsets ↔ inst.IsFeasibleSubset S := by
  simp [feasibleFinsets_def, Finset.subset_iff]

lemma feasibleFinsets_nonempty (inst : BinaryDirCoverageInstance) :
    inst.feasibleFinsets.Nonempty := ⟨∅, by simp⟩

/-- Optimal directional coverage value over all feasible subsets of `inst`. -/
def optVal (inst : BinaryDirCoverageInstance) : ℝ :=
  inst.feasibleFinsets.sup' inst.feasibleFinsets_nonempty inst.coverageOfNatFinset

lemma optVal_def (inst : BinaryDirCoverageInstance) :
    inst.optVal =
      inst.feasibleFinsets.sup' inst.feasibleFinsets_nonempty inst.coverageOfNatFinset := by rfl

lemma coverageOfNatFinset_le_optVal (inst : BinaryDirCoverageInstance) {S : Finset ℕ}
    (hS : inst.IsFeasibleSubset S) : inst.coverageOfNatFinset S ≤ inst.optVal :=
  Finset.le_sup' inst.coverageOfNatFinset ((inst.mem_feasibleFinsets_iff S).mpr hS)

lemma optVal_le_iff (inst : BinaryDirCoverageInstance) (t : ℝ) :
    inst.optVal ≤ t ↔ ∀ S, inst.IsFeasibleSubset S → inst.coverageOfNatFinset S ≤ t :=
  ⟨fun h _ hS ↦ (inst.coverageOfNatFinset_le_optVal hS).trans h,
   fun h ↦ Finset.sup'_le inst.feasibleFinsets_nonempty inst.coverageOfNatFinset fun S hS ↦
     h S ((inst.mem_feasibleFinsets_iff S).mp hS)⟩

/-- Every `BinaryDirCoverageInstance` admits a feasible subset attaining `inst.optVal`. -/
theorem exists_isFeasibleSubset_coverageOfNatFinset_eq_optVal
    (inst : BinaryDirCoverageInstance) :
    ∃ S, inst.IsFeasibleSubset S ∧ inst.coverageOfNatFinset S = inst.optVal := by
  obtain ⟨S, hS, heq⟩ :=
    Finset.exists_mem_eq_sup' inst.feasibleFinsets_nonempty inst.coverageOfNatFinset
  exact ⟨S, (inst.mem_feasibleFinsets_iff S).mp hS, heq.symm⟩

lemma optVal_nonneg (inst : BinaryDirCoverageInstance) : 0 ≤ inst.optVal :=
  (inst.coverageOfNatFinset_nonneg ∅).trans
    (inst.coverageOfNatFinset_le_optVal inst.isFeasibleSubset_empty)

/-- Predicate asserting that `S : Finset ℕ` is a `c`-approximate solution for `inst`. -/
@[expose] def IsApprox (inst : BinaryDirCoverageInstance) (c : ℝ) (S : Finset ℕ) : Prop :=
  inst.IsFeasibleSubset S ∧ c * inst.optVal ≤ inst.coverageOfNatFinset S

lemma isApprox_def (inst : BinaryDirCoverageInstance) (c : ℝ) (S : Finset ℕ) :
    inst.IsApprox c S =
      (inst.IsFeasibleSubset S ∧ c * inst.optVal ≤ inst.coverageOfNatFinset S) := by rfl

@[simp, grind =]
lemma isApprox_iff (inst : BinaryDirCoverageInstance) (c : ℝ) (S : Finset ℕ) :
    inst.IsApprox c S ↔
      inst.IsFeasibleSubset S ∧ c * inst.optVal ≤ inst.coverageOfNatFinset S := by rfl

end BinaryDirCoverageInstance

/-- Decision language for binary directional coverage design: pairs `(inst, (num, den))` with
`0 < den` and `(num : ℝ) / den ≤ inst.optVal`. -/
def binaryDirCoverageDecisionLanguage : Set (BinaryDirCoverageInstance × (ℕ × ℕ)) :=
  {q | 0 < q.2.2 ∧ (q.2.1 : ℝ) / q.2.2 ≤ q.1.optVal}

lemma binaryDirCoverageDecisionLanguage_def :
    binaryDirCoverageDecisionLanguage =
      {q : BinaryDirCoverageInstance × (ℕ × ℕ) |
        0 < q.2.2 ∧ (q.2.1 : ℝ) / q.2.2 ≤ q.1.optVal} := by rfl

@[simp, grind =]
lemma mem_binaryDirCoverageDecisionLanguage_iff (q : BinaryDirCoverageInstance × (ℕ × ℕ)) :
    q ∈ binaryDirCoverageDecisionLanguage ↔
      0 < q.2.2 ∧ (q.2.1 : ℝ) / q.2.2 ≤ q.1.optVal := by rfl

/-- Existential witness characterization of `binaryDirCoverageDecisionLanguage`. -/
theorem mem_binaryDirCoverageDecisionLanguage_iff_exists
    (q : BinaryDirCoverageInstance × (ℕ × ℕ)) :
    q ∈ binaryDirCoverageDecisionLanguage ↔
      0 < q.2.2 ∧ ∃ S, q.1.IsFeasibleSubset S ∧
        (q.2.1 : ℝ) / q.2.2 ≤ q.1.coverageOfNatFinset S := by
  rw [mem_binaryDirCoverageDecisionLanguage_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨S, hS, hle⟩ ↦
    hle.trans (q.1.coverageOfNatFinset_le_optVal hS)⟩
  obtain ⟨S, hS, heq⟩ := q.1.exists_isFeasibleSubset_coverageOfNatFinset_eq_optVal
  exact ⟨S, hS, heq ▸ h⟩

end EuclideanObjective

/-! ### 2. Row-Major Turing-Machine Encodings and Combinators -/

private lemma getElem?_flatMap_of_length_eq {α β : Type*} (xs : List α) (f : α → List β) (n : ℕ)
    (hlen : ∀ x ∈ xs, (f x).length = n) {i j : ℕ} (hi : i < xs.length) (hj : j < n) :
    (xs.flatMap f)[i * n + j]? = (f xs[i])[j]? := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hx : (f x).length = n := hlen x List.mem_cons_self
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.getElem?_append_left (hx ▸ hj)]
    | succ i' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [show (i' + 1) * n + j = (f x).length + (i' * n + j) by rw [hx, Nat.succ_mul]; omega,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact ih (fun y hy ↦ hlen y (List.mem_cons_of_mem x hy)) (Nat.lt_of_succ_lt_succ hi)

private lemma getD_matrixFlat {R C : ℕ} (M : Fin R → Fin C → Bool) {r c : ℕ}
    (hr : r < R) (hc : c < C) :
    ((List.finRange R).flatMap fun a ↦ (List.finRange C).map fun b ↦ M a b).getD
      (r * C + c) false = M ⟨r, hr⟩ ⟨c, hc⟩ := by
  rw [List.getD_eq_getElem?_getD, getElem?_flatMap_of_length_eq (List.finRange R)
    (fun a ↦ (List.finRange C).map fun b ↦ M a b) C (by simp) (by simpa using hr) hc]
  simp [hc]

namespace BinaryDirCoverageInstance

/-- Row-major flattened Boolean list of `inst.dictBits` of length `inst.N * inst.p`. -/
@[expose] def dictFlat (inst : BinaryDirCoverageInstance) : List Bool :=
  (List.finRange inst.N).flatMap fun i ↦ (List.finRange inst.p).map fun j ↦ inst.dictBits i j

lemma dictFlat_def (inst : BinaryDirCoverageInstance) :
    inst.dictFlat = (List.finRange inst.N).flatMap fun i ↦
      (List.finRange inst.p).map fun j ↦ inst.dictBits i j := by rfl

@[simp, grind =]
theorem length_dictFlat (inst : BinaryDirCoverageInstance) :
    inst.dictFlat.length = inst.N * inst.p := by simp [dictFlat_def]

/-- Indexing into `inst.dictFlat` at `i * inst.p + j` recovers `inst.dictBits ⟨i, hi⟩ ⟨j, hj⟩`. -/
theorem getD_dictFlat (inst : BinaryDirCoverageInstance) {i j : ℕ}
    (hi : i < inst.N) (hj : j < inst.p) :
    inst.dictFlat.getD (i * inst.p + j) false = inst.dictBits ⟨i, hi⟩ ⟨j, hj⟩ :=
  getD_matrixFlat inst.dictBits hi hj

/-- Row-major flattened Boolean list of `inst.probeBits` of length `inst.m * inst.p`. -/
@[expose] def probeFlat (inst : BinaryDirCoverageInstance) : List Bool :=
  (List.finRange inst.m).flatMap fun r ↦ (List.finRange inst.p).map fun j ↦ inst.probeBits r j

lemma probeFlat_def (inst : BinaryDirCoverageInstance) :
    inst.probeFlat = (List.finRange inst.m).flatMap fun r ↦
      (List.finRange inst.p).map fun j ↦ inst.probeBits r j := by rfl

@[simp, grind =]
theorem length_probeFlat (inst : BinaryDirCoverageInstance) :
    inst.probeFlat.length = inst.m * inst.p := by simp [probeFlat_def]

/-- Indexing into `inst.probeFlat` at `r * inst.p + j` recovers `inst.probeBits ⟨r, hr⟩ ⟨j, hj⟩`. -/
theorem getD_probeFlat (inst : BinaryDirCoverageInstance) {r j : ℕ}
    (hr : r < inst.m) (hj : j < inst.p) :
    inst.probeFlat.getD (r * inst.p + j) false = inst.probeBits ⟨r, hr⟩ ⟨j, hj⟩ :=
  getD_matrixFlat inst.probeBits hr hj

end BinaryDirCoverageInstance

/-- Finite tape alphabet for `encodeBinaryDirCoverage`. -/
abbrev BinaryDirCoverageAlphabet : Type := ((((Unit ⊕ Unit) ⊕ Unit) ⊕ Bool) ⊕ Bool) ⊕ Unit

/-- Finite tape alphabet for `encodeBinaryDirCoverageDecision`. -/
abbrev BinaryDirCoverageDecisionAlphabet : Type := BinaryDirCoverageAlphabet ⊕ (Unit ⊕ Unit)

/-- Tagged tuple encoding helper for `BinaryDirCoverageInstance`. -/
abbrev binaryDirCoverageTupleEnc :=
  encodeProdList (encodeProdList (encodeProdList (encodeProdList
    (encodeProdList unaryUnit unaryUnit) unaryUnit) (id : List Bool → List Bool))
    (id : List Bool → List Bool)) unaryUnit

/-- Row-major tagged encoding of `inst : BinaryDirCoverageInstance`. -/
def encodeBinaryDirCoverage (inst : BinaryDirCoverageInstance) :
    List BinaryDirCoverageAlphabet :=
  binaryDirCoverageTupleEnc
    (((((inst.p, inst.N), inst.m), inst.dictFlat), inst.probeFlat), inst.budget)

lemma encodeBinaryDirCoverage_def (inst : BinaryDirCoverageInstance) :
    encodeBinaryDirCoverage inst = binaryDirCoverageTupleEnc
      (((((inst.p, inst.N), inst.m), inst.dictFlat), inst.probeFlat), inst.budget) := by rfl

/-- Tagged encoding of `(inst, (num, den)) : BinaryDirCoverageInstance × (ℕ × ℕ)`. -/
@[expose] def encodeBinaryDirCoverageDecision :
    BinaryDirCoverageInstance × (ℕ × ℕ) → List BinaryDirCoverageDecisionAlphabet :=
  encodeProdList encodeBinaryDirCoverage (encodeProdList unaryUnit unaryUnit)

lemma encodeBinaryDirCoverageDecision_def :
    encodeBinaryDirCoverageDecision =
      encodeProdList encodeBinaryDirCoverage (encodeProdList unaryUnit unaryUnit) := by rfl

private lemma unaryUnit_injective : Function.Injective unaryUnit := fun _ _ h ↦ by
  simpa only [Computability.length_unaryUnit] using congrArg List.length h

private lemma encodeProdList_injective {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    (ha : Function.Injective ea) (hb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have hL : ea a₁ = ea a₂ := by
    simpa [Computability.encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using congrArg (List.filterMap Sum.getLeft?) h
  have hR : eb b₁ = eb b₂ := by
    simpa [Computability.encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using congrArg (List.filterMap Sum.getRight?) h
  exact Prod.ext (ha hL) (hb hR)

/-- The row-major instance encoding `encodeBinaryDirCoverage` is injective. -/
theorem encodeBinaryDirCoverage_injective : Function.Injective encodeBinaryDirCoverage := by
  intro inst₁ inst₂ h
  have hinj := encodeProdList_injective (encodeProdList_injective (encodeProdList_injective
    (encodeProdList_injective (encodeProdList_injective unaryUnit_injective unaryUnit_injective)
      unaryUnit_injective) Function.injective_id) Function.injective_id)
    unaryUnit_injective h
  rcases inst₁ with ⟨p₁, N₁, m₁, d₁, pr₁, b₁⟩; rcases inst₂ with ⟨p₂, N₂, m₂, d₂, pr₂, b₂⟩
  simp only [Prod.mk.injEq] at hinj
  rcases hinj with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hdict⟩, hprobe⟩, rfl⟩
  refine BinaryDirCoverageInstance.ext rfl rfl rfl (heq_of_eq ?_) (heq_of_eq ?_) rfl
  · funext ⟨i, hi⟩ ⟨j, hj⟩
    have h1 := BinaryDirCoverageInstance.getD_dictFlat ⟨p₁, N₁, m₁, d₁, pr₁, b₁⟩ hi hj
    have h2 := BinaryDirCoverageInstance.getD_dictFlat ⟨p₁, N₁, m₁, d₂, pr₂, b₁⟩ hi hj
    exact h1.symm.trans ((congrArg (fun L : List Bool ↦ L.getD (i * p₁ + j) false) hdict).trans h2)
  · funext ⟨r, hr⟩ ⟨j, hj⟩
    have h1 := BinaryDirCoverageInstance.getD_probeFlat ⟨p₁, N₁, m₁, d₁, pr₁, b₁⟩ hr hj
    have h2 := BinaryDirCoverageInstance.getD_probeFlat ⟨p₁, N₁, m₁, d₂, pr₂, b₁⟩ hr hj
    exact h1.symm.trans ((congrArg (fun L : List Bool ↦ L.getD (r * p₁ + j) false) hprobe).trans h2)

/-- The decision encoding `encodeBinaryDirCoverageDecision` is injective. -/
theorem encodeBinaryDirCoverageDecision_injective :
    Function.Injective encodeBinaryDirCoverageDecision :=
  encodeProdList_injective encodeBinaryDirCoverage_injective
    (encodeProdList_injective unaryUnit_injective unaryUnit_injective)

@[simp, grind =]
theorem length_encodeBinaryDirCoverage (inst : BinaryDirCoverageInstance) :
    (encodeBinaryDirCoverage inst).length =
      inst.p + inst.N + inst.m + inst.N * inst.p + inst.m * inst.p + inst.budget := by
  simp [encodeBinaryDirCoverage_def]; omega

@[simp, grind =]
theorem length_encodeBinaryDirCoverageDecision (q : BinaryDirCoverageInstance × (ℕ × ℕ)) :
    (encodeBinaryDirCoverageDecision q).length =
      q.1.p + q.1.N + q.1.m + q.1.N * q.1.p + q.1.m * q.1.p + q.1.budget + q.2.1 + q.2.2 := by
  simp [encodeBinaryDirCoverageDecision_def]; omega

section LocalProjections
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  Computability.computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  Computability.computableInPolyTime_snd ea eb
end LocalProjections

private lemma of_encode_eq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ} (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases Computability.computableInPolyTime_iff.mp hg with ⟨M⟩
  exact Computability.computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

private lemma computableInPolyTime_binaryDirCoverage_tuple :
    ComputableInPolyTime encodeBinaryDirCoverage binaryDirCoverageTupleEnc
      (fun inst ↦ (((((inst.p, inst.N), inst.m), inst.dictFlat), inst.probeFlat), inst.budget)) :=
  (Computability.computableInPolyTime_id
    (id : List BinaryDirCoverageAlphabet → List BinaryDirCoverageAlphabet)).reencode
    fun _ ↦ rfl

/-- Extracting `inst.p` from `encodeBinaryDirCoverage inst` runs in polynomial time. -/
theorem computableInPolyTime_binaryDirCoverage_p :
    ComputableInPolyTime encodeBinaryDirCoverage unaryUnit BinaryDirCoverageInstance.p :=
  (((((computableInPolyTime_binaryDirCoverage_tuple.comp pfst).comp pfst).comp pfst).comp
    pfst).comp pfst).of_eq fun _ ↦ rfl

/-- Extracting `inst.N` from `encodeBinaryDirCoverage inst` runs in polynomial time. -/
theorem computableInPolyTime_binaryDirCoverage_N :
    ComputableInPolyTime encodeBinaryDirCoverage unaryUnit BinaryDirCoverageInstance.N :=
  (((((computableInPolyTime_binaryDirCoverage_tuple.comp pfst).comp pfst).comp pfst).comp
    pfst).comp psnd).of_eq fun _ ↦ rfl

/-- Extracting `inst.m` from `encodeBinaryDirCoverage inst` runs in polynomial time. -/
theorem computableInPolyTime_binaryDirCoverage_m :
    ComputableInPolyTime encodeBinaryDirCoverage unaryUnit BinaryDirCoverageInstance.m :=
  ((((computableInPolyTime_binaryDirCoverage_tuple.comp pfst).comp pfst).comp pfst).comp
    psnd).of_eq fun _ ↦ rfl

/-- Extracting `inst.dictFlat` from `encodeBinaryDirCoverage inst` runs in polynomial time. -/
theorem computableInPolyTime_binaryDirCoverage_dictFlat :
    ComputableInPolyTime encodeBinaryDirCoverage (id : List Bool → List Bool)
      BinaryDirCoverageInstance.dictFlat :=
  (((computableInPolyTime_binaryDirCoverage_tuple.comp pfst).comp pfst).comp psnd).of_eq
    fun _ ↦ rfl

/-- Extracting `inst.probeFlat` from `encodeBinaryDirCoverage inst` runs in polynomial time. -/
theorem computableInPolyTime_binaryDirCoverage_probeFlat :
    ComputableInPolyTime encodeBinaryDirCoverage (id : List Bool → List Bool)
      BinaryDirCoverageInstance.probeFlat :=
  ((computableInPolyTime_binaryDirCoverage_tuple.comp pfst).comp psnd).of_eq fun _ ↦ rfl

/-- Extracting `inst.budget` from `encodeBinaryDirCoverage inst` runs in polynomial time. -/
theorem computableInPolyTime_binaryDirCoverage_budget :
    ComputableInPolyTime encodeBinaryDirCoverage unaryUnit BinaryDirCoverageInstance.budget :=
  (computableInPolyTime_binaryDirCoverage_tuple.comp psnd).of_eq fun _ ↦ rfl

/-- Extracting the instance from `encodeBinaryDirCoverageDecision` runs in polynomial time. -/
theorem computableInPolyTime_binaryDirCoverageDecision_fst :
    ComputableInPolyTime encodeBinaryDirCoverageDecision encodeBinaryDirCoverage Prod.fst :=
  Computability.computableInPolyTime_fst encodeBinaryDirCoverage
    (encodeProdList unaryUnit unaryUnit)

/-- Extracting the threshold numerator from `encodeBinaryDirCoverageDecision` runs in poly time. -/
theorem computableInPolyTime_binaryDirCoverageDecision_num :
    ComputableInPolyTime encodeBinaryDirCoverageDecision unaryUnit (fun q ↦ q.2.1) :=
  (Computability.computableInPolyTime_snd encodeBinaryDirCoverage
    (encodeProdList unaryUnit unaryUnit)).comp pfst

/-- Extracting the threshold denominator from `encodeBinaryDirCoverageDecision` runs in poly time.
-/
theorem computableInPolyTime_binaryDirCoverageDecision_den :
    ComputableInPolyTime encodeBinaryDirCoverageDecision unaryUnit (fun q ↦ q.2.2) :=
  (Computability.computableInPolyTime_snd encodeBinaryDirCoverage
    (encodeProdList unaryUnit unaryUnit)).comp psnd

/-- Polynomial-time constructor combinator for `BinaryDirCoverageInstance`. -/
theorem mkBinaryDirCoverage {X : Type} {Γ : Type} {eX : X → List Γ}
    {f : X → BinaryDirCoverageInstance} {fp fN fm fbudget : X → ℕ}
    {fdict fprobe : X → List Bool}
    (hp : ComputableInPolyTime eX unaryUnit fp) (hN : ComputableInPolyTime eX unaryUnit fN)
    (hm : ComputableInPolyTime eX unaryUnit fm)
    (hdict : ComputableInPolyTime eX (id : List Bool → List Bool) fdict)
    (hprobe : ComputableInPolyTime eX (id : List Bool → List Bool) fprobe)
    (hbudget : ComputableInPolyTime eX unaryUnit fbudget)
    (heq_p : ∀ x, (f x).p = fp x) (heq_N : ∀ x, (f x).N = fN x)
    (heq_m : ∀ x, (f x).m = fm x) (heq_dict : ∀ x, (f x).dictFlat = fdict x)
    (heq_probe : ∀ x, (f x).probeFlat = fprobe x)
    (heq_budget : ∀ x, (f x).budget = fbudget x) :
    ComputableInPolyTime eX encodeBinaryDirCoverage f := by
  have htup := (((((hp.prodMk hN).prodMk hm).prodMk hdict).prodMk hprobe).prodMk hbudget).comp
    ((Computability.computableInPolyTime_id
      (id : List BinaryDirCoverageAlphabet → List BinaryDirCoverageAlphabet)).reencode
      (ea := binaryDirCoverageTupleEnc) (eb := id) fun _ ↦ rfl)
  exact of_encode_eq htup fun x ↦ by
    dsimp only [Function.comp_apply, id_eq]
    rw [encodeBinaryDirCoverage_def, heq_p x, heq_N x, heq_m x, heq_dict x, heq_probe x,
      heq_budget x]

end Papers.arxiv_2606_14648
