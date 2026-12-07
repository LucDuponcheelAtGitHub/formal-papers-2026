module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshul Majumdar, "Universal NP-Hardness of
   Clustering under General Utilities", arXiv:2603.00210 (v1), https://arxiv.org/abs/2603.00210.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Reduction
public import PaperLib.Computability.Complexity.GraphClusteringHardness
public import PaperLib.Computability.Complexity.MetricMedianHardness
public import PaperLib.Statistics.Clustering.PartitionObjectives

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith

/-!
# Universal Clustering Problem: Core Carriers, Assumption 3.2, and `NP` Membership

This module formalizes Sections 3.1 and 3.2 of Angshul Majumdar, *"Universal NP-Hardness of
Clustering under General Utilities"* (`arXiv:2603.00210`), under standard Lean axioms:

- **Metric instances** (`IsMetricInstanceOn`, `isMetricMatrix_iff_isMetricInstanceOn`, `UCPInput`,
  `encUCPInput`): finite rational metric spaces `(V, d)` in both abstract and explicit
  binary-encoded matrix form (`main.tex:385–391`).
- **Explicit cluster-membership certificates and Assumption 3.2** (`IsValidKAssign`,
  `partitionOfAssign`, `PartitionUtilityFamily`, `PolyTimeVerifiable`): array certificates
  `c ∈ [k]^n` (`main.tex:429`), exact bijection onto `kPartitions (Fin n) k`, and polynomial-time
  verifiability of partition utilities on multi-tape Turing machines (`assump:poly_verify`,
  `main.tex:392`, `main.tex:404`).
- **Universal Clustering Problem (`optUCP`, `UCPDecision`) and `NP` membership**
  (`def:ucp` at `main.tex:408`, `def:ucp_decision` at `main.tex:418`, and `prop:ucp_in_np` /
  `ucpDecision_mem_NP` at `main.tex:423`).
-/

public section

namespace Papers.arxiv_2603_00210

open Finset PaperLib PaperLib.Statistics.Clustering PaperLib.Computability.Complexity
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Metric Instances and Explicit-Input Encoding (`main.tex:385–391`) -/

/-- A **metric instance** `(V, d)` (`main.tex:385`): a nonnegative function `d : V → V → ℚ`
satisfying (i) identity of indiscernibles `d i j = 0 ↔ i = j`, (ii) symmetry `d i j = d j i`, and
(iii) the triangle inequality `d i l ≤ d i j + d j l`. -/
@[expose]
def IsMetricInstanceOn {V : Type*} (d : V → V → ℚ) : Prop :=
  (∀ i j : V, 0 ≤ d i j) ∧
  (∀ i j : V, d i j = 0 ↔ i = j) ∧
  (∀ i j : V, d i j = d j i) ∧
  (∀ i j l : V, d i l ≤ d i j + d j l)

/-- Equivalence between `PaperLib.Computability.Complexity.IsMetricMatrix` and `IsMetricInstanceOn`
on `Fin n`. -/
theorem isMetricMatrix_iff_isMetricInstanceOn (n : ℕ) (dist : List (List ℚ)) :
    IsMetricMatrix n dist ↔ IsMetricInstanceOn (fun i j : Fin n ↦ distEntry dist i.1 j.1) :=
  Iff.rfl

/-- Explicit-input instance `(n, dist, k, threshold)` of **UCP-Decision** (`main.tex:390, 418`):
ground set size `n = |V|` in unary (`V = Fin n`), explicit `n × n` rational distance matrix `dist`,
cluster count `k`, and rational utility threshold `T = threshold`. -/
@[ext]
structure UCPInput where
  /-- Dataset cardinality `n = |V|`, encoded in unary. -/
  n : ℕ
  /-- Explicit `n × n` rational distance matrix `{d(i, j)}_{i, j ∈ V}`. -/
  dist : List (List ℚ)
  /-- Target number of clusters `k`. -/
  k : ℕ
  /-- Target utility threshold `T ∈ ℚ`. -/
  threshold : ℚ
  deriving DecidableEq, Repr

/-- Multi-tape Turing-machine encoding of `UCPInput`. -/
enc_structure encUCPInput : UCPInput where
  n : encUnary,
  dist : (encList (encList encRat)),
  k : encNat,
  threshold : encRat

attribute [local fun_prop] encUCPInput_n_polyTime encUCPInput_dist_polyTime
  encUCPInput_k_polyTime encUCPInput_threshold_polyTime encUCPInput_mk_polyTime

/-- Matrix distance function `d : Fin x.n → Fin x.n → ℚ` of an explicit `UCPInput`. -/
@[expose]
def ucpDist (x : UCPInput) (i j : Fin x.n) : ℚ :=
  distEntry x.dist i.1 j.1

/-- Explicit entry formula for `ucpDist`. -/
theorem ucpDist_eq_distEntry (x : UCPInput) (i j : Fin x.n) :
    ucpDist x i j = distEntry x.dist i.1 j.1 := rfl

/-! ### 2. Explicit Cluster-Membership Certificates `c ∈ [k]^n` (`main.tex:428–430`) -/

/-- Validity of an explicit cluster-membership certificate `assign : List ℕ` (`c ∈ [k]^n`) for an
`n`-element dataset and `k` nonempty clusters (`1 ≤ k ≤ n`, `|assign| = n`, every label `< k`, and
every cluster label `a < k` appears at least once). -/
@[expose]
def IsValidKAssign (n k : ℕ) (assign : List ℕ) : Prop :=
  1 ≤ k ∧ k ≤ n ∧ assign.length = n ∧
  (∀ i < n, assign.getD i 0 < k) ∧
  (∀ a < k, ∃ i < n, assign.getD i 0 = a)

/-- Explicit characterization of `IsValidKAssign`. -/
theorem isValidKAssign_iff (n k : ℕ) (assign : List ℕ) :
    IsValidKAssign n k assign ↔
      1 ≤ k ∧ k ≤ n ∧ assign.length = n ∧
      (∀ i < n, assign.getD i 0 < k) ∧
      (∀ a < k, ∃ i < n, assign.getD i 0 = a) := Iff.rfl

/-- Polynomial-time Boolean verifier for `IsValidKAssign n k assign`. -/
def isValidKAssignBool (n k : ℕ) (assign : List ℕ) : Bool :=
  decide (1 ≤ k) && decide (k ≤ n) &&
  decide (assign.length = n) &&
  ((List.range n).all fun i ↦ decide (assign.getD i 0 < k)) &&
  ((List.range n).all fun a ↦
    decide (k ≤ a) || (List.range n).any fun i ↦ decide (assign.getD i 0 = a))

/-- Exact soundness and completeness of `isValidKAssignBool`. -/
theorem isValidKAssignBool_eq_true_iff (n k : ℕ) (assign : List ℕ) :
    isValidKAssignBool n k assign = true ↔ IsValidKAssign n k assign := by
  simp only [isValidKAssignBool, IsValidKAssign, Bool.and_eq_true, Bool.or_eq_true,
    List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨hk1, hkn⟩, hlen⟩, hlt⟩, hsurj⟩
    refine ⟨hk1, hkn, hlen, hlt, fun a ha ↦ ?_⟩
    rcases hsurj a (ha.trans_le hkn) with hge | ⟨i, hi, heq⟩
    · omega
    · exact ⟨i, hi, heq⟩
  · rintro ⟨hk1, hkn, hlen, hlt, hsurj⟩
    refine ⟨⟨⟨⟨hk1, hkn⟩, hlen⟩, hlt⟩, fun a _ ↦ ?_⟩
    by_cases ha : a < k
    · exact Or.inr (hsurj a ha)
    · exact Or.inl (by omega)

/-- `isValidKAssignBool` is computable in polynomial time when `n` is given in unary and `k` in
binary. -/
theorem computableInPolyTime_isValidKAssignBool :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ ↦ isValidKAssignBool p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encNat) (encList encNat)) encBool := by
  let E := encPair (encPair encUnary encNat) (encList encNat)
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ ↦ p.1.1) E encUnary :=
    (fst _ _).comp (fst _ _)
  have hn_bin : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ ↦ p.1.1) E encNat :=
    unary_to_binary.comp hn
  have hk : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ ↦ p.1.2) E encNat :=
    (snd _ _).comp (fst _ _)
  have hasg : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ ↦ p.2) E (encList encNat) :=
    snd _ _
  have hall1 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ ↦
        (List.range p.1.1).all fun i ↦ decide (p.2.getD i 0 < p.1.2)) E encBool :=
    allWithInput (ComputableInPolyTime.range.comp hn)
      (binary_lt' (listGetDWithInput (hasg.comp (fst _ _)) (snd _ _) 0) (hk.comp (fst _ _)))
  have hall2 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ ↦
        (List.range p.1.1).all fun a ↦
          decide (p.1.2 ≤ a) || (List.range p.1.1).any fun i ↦ decide (p.2.getD i 0 = a))
      E encBool := by
    apply allWithInput (ComputableInPolyTime.range.comp hn)
    apply bool_or'
    · exact binary_le' (hk.comp (fst _ _)) (unary_to_binary.comp (snd _ _))
    · apply anyWithInput (ComputableInPolyTime.range.comp (hn.comp (fst _ _)))
      exact decide_eq'
        (listGetDWithInput (hasg.comp ((fst _ _).comp (fst _ _))) (snd _ _) 0)
        (unary_to_binary.comp ((snd _ _).comp (fst _ _)))
  unfold isValidKAssignBool
  exact bool_and'
    (bool_and'
      (bool_and'
        (bool_and' (binary_le' (const 1) hk) (binary_le' hk hn_bin))
        (decide_eq' ((length_list encNat).comp hasg) hn))
      hall1)
    hall2

/-- The `k`-partition of `Fin n` induced by a valid membership array `assign : List ℕ`. -/
@[expose]
def partitionOfAssign {n k : ℕ} {assign : List ℕ} (h : IsValidKAssign n k assign) :
    Finpartition (univ : Finset (Fin n)) where
  parts := (Finset.range k).image fun a ↦ univ.filter fun i : Fin n ↦ assign.getD i.1 0 = a
  supIndep := by
    apply Set.PairwiseDisjoint.supIndep
    intro A hA B hB hAB
    simp only [coe_image, Set.mem_image, mem_coe] at hA hB
    rcases hA with ⟨a₁, _, rfl⟩
    rcases hB with ⟨a₂, _, rfl⟩
    refine Finset.disjoint_left.mpr fun i hi1 hi2 ↦ hAB ?_
    simp only [id_eq, mem_filter, mem_univ, true_and] at hi1 hi2
    rw [← hi1, hi2]
  sup_parts := by
    ext i
    simp only [sup_image, id_eq, Function.comp_def, sup_eq_biUnion, mem_biUnion, mem_range,
      mem_filter, mem_univ, true_and, iff_true]
    exact ⟨assign.getD i.1 0, h.2.2.2.1 i.1 i.2, rfl⟩
  bot_notMem := by
    simp only [bot_eq_empty, mem_image, mem_range]
    rintro ⟨a, ha, hEmpty⟩
    obtain ⟨i, hi, heq⟩ := h.2.2.2.2 a ha
    have hmem : (⟨i, hi⟩ : Fin n) ∈ univ.filter (fun j : Fin n ↦ assign.getD j.1 0 = a) :=
      mem_filter.mpr ⟨mem_univ _, heq⟩
    rw [hEmpty] at hmem
    exact notMem_empty _ hmem

/-- Explicit `parts` formula for `partitionOfAssign`. -/
@[simp]
theorem partitionOfAssign_parts {n k : ℕ} {assign : List ℕ} (h : IsValidKAssign n k assign) :
    (partitionOfAssign h).parts =
      (Finset.range k).image fun a ↦ univ.filter fun i : Fin n ↦ assign.getD i.1 0 = a := rfl

/-- `partitionOfAssign h` always belongs to `kPartitions (Fin n) k`. -/
theorem partitionOfAssign_mem_kPartitions {n k : ℕ} {assign : List ℕ}
    (h : IsValidKAssign n k assign) :
    partitionOfAssign h ∈ kPartitions (Fin n) k := by
  rw [mem_kPartitions_iff]
  dsimp [partitionOfAssign]
  have hinj : Set.InjOn (fun a ↦ univ.filter fun i : Fin n ↦ assign.getD i.1 0 = a)
      (Finset.range k : Set ℕ) := by
    intro a₁ ha₁ a₂ _ hEq
    obtain ⟨i, hi, heq1⟩ := h.2.2.2.2 a₁ (Finset.mem_range.mp ha₁)
    dsimp only at hEq
    have hm1 : (⟨i, hi⟩ : Fin n) ∈ univ.filter (fun j : Fin n ↦ assign.getD j.1 0 = a₁) :=
      mem_filter.mpr ⟨mem_univ _, heq1⟩
    have hm2 : (⟨i, hi⟩ : Fin n) ∈ univ.filter (fun j : Fin n ↦ assign.getD j.1 0 = a₂) := by
      rw [← hEq]; exact hm1
    exact heq1.symm.trans (mem_filter.mp hm2).2
  rw [card_image_of_injOn hinj, card_range]

/-- Every `k`-partition `P ∈ kPartitions (Fin n) k` (for `1 ≤ k`) is represented on the nose by an
explicit membership array `assign : List ℕ` satisfying `IsValidKAssign n k assign` and
`partitionOfAssign h = P`. -/
theorem exists_assign_of_mem_kPartitions {n k : ℕ} (hk1 : 1 ≤ k)
    {P : Finpartition (univ : Finset (Fin n))} (hP : P ∈ kPartitions (Fin n) k) :
    ∃ (assign : List ℕ) (h : IsValidKAssign n k assign), partitionOfAssign h = P := by
  have hkle : k ≤ n := by simpa [Fintype.card_fin] using le_card_of_mem_kPartitions hP
  have hPcard : P.parts.card = k := mem_kPartitions_iff.mp hP
  let e : P.parts ≃ Fin k := P.parts.equivFin.trans (finCongr hPcard)
  have hvpart : ∀ i : Fin n, ∃ C : P.parts, i ∈ C.1 := by
    intro i
    have hi : i ∈ P.parts.sup id := by rw [P.sup_parts]; exact mem_univ i
    rw [sup_eq_biUnion, mem_biUnion] at hi
    rcases hi with ⟨C, hC, hiC⟩
    exact ⟨⟨C, hC⟩, hiC⟩
  let partOf (i : Fin n) : P.parts := Classical.choose (hvpart i)
  have hpartOf_eq : ∀ (C : P.parts) {i : Fin n}, i ∈ C.1 → partOf i = C := by
    intro C i hi
    by_contra hne
    exact Finset.disjoint_left.mp (P.disjoint (partOf i).2 C.2 (Subtype.coe_ne_coe.mpr hne))
      (Classical.choose_spec (hvpart i)) hi
  let assign : List ℕ := List.ofFn fun i : Fin n ↦ (e (partOf i)).1
  have hget : ∀ i : Fin n, assign.getD i.1 0 = (e (partOf i)).1 := by
    intro i
    simp [assign, List.getD_eq_getElem?_getD, i.2]
  have hvalid : IsValidKAssign n k assign := by
    refine ⟨hk1, hkle, List.length_ofFn, fun i hi ↦ ?_, fun a ha ↦ ?_⟩
    · rw [hget ⟨i, hi⟩]
      exact (e (partOf ⟨i, hi⟩)).2
    · let C := e.symm ⟨a, ha⟩
      obtain ⟨i, hiC⟩ := P.nonempty_of_mem_parts C.2
      refine ⟨i.1, i.2, ?_⟩
      rw [hget i, hpartOf_eq C hiC]
      simp [C]
  refine ⟨assign, hvalid, Finpartition.ext ?_⟩
  ext C
  simp only [partitionOfAssign, mem_image, mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩
    let Cp := e.symm ⟨a, ha⟩
    have hEq : (univ.filter fun i : Fin n ↦ assign.getD i.1 0 = a) = Cp.1 := by
      ext i
      simp only [mem_filter, mem_univ, true_and, hget i]
      constructor
      · intro hval
        have hCp : (e Cp).1 = a := by simp [Cp]
        have hpart : partOf i = Cp := e.injective (Fin.ext (hval.trans hCp.symm))
        have hi_mem : i ∈ (partOf i).1 := Classical.choose_spec (hvpart i)
        rwa [hpart] at hi_mem
      · intro hiCp
        rw [hpartOf_eq Cp hiCp]
        simp [Cp]
    rw [hEq]
    exact Cp.2
  · intro hC
    let Cp : P.parts := ⟨C, hC⟩
    refine ⟨(e Cp).1, (e Cp).2, ?_⟩
    ext i
    simp only [mem_filter, mem_univ, true_and, hget i]
    constructor
    · intro hval
      have hpart : partOf i = Cp := e.injective (Fin.ext hval)
      have hi_mem : i ∈ (partOf i).1 := Classical.choose_spec (hvpart i)
      rwa [hpart] at hi_mem
    · intro hiC
      rw [hpartOf_eq Cp hiC]

/-! ### 3. Partition Utilities, Assumption 3.2, UCP, and `NP` Membership (`main.tex:392–430`) -/

/-- A **partition utility** family `U(Π; d) ∈ ℚ` (`main.tex:404`), mapping any finite partition `Π`
of `Fin n` and distance function `d : Fin n → Fin n → ℚ` to a rational utility value. -/
abbrev PartitionUtilityFamily : Type :=
  ∀ {n : ℕ}, Finpartition (univ : Finset (Fin n)) → (Fin n → Fin n → ℚ) → ℚ

/-- **Assumption 3.2 (`assump:poly_verify`, `main.tex:392`)**: polynomial-time verifiability of a
partition utility `U`. There exists a multi-tape Turing-machine polynomial-time evaluator on
`(UCPInput, assign)` whose output coincides with `U(Π; d)` on every valid `k`-cluster membership
array `assign`. -/
@[expose]
def PolyTimeVerifiable (U : PartitionUtilityFamily) : Prop :=
  ∃ evalCode : UCPInput × List ℕ → ℚ,
    ComputableInPolyTime evalCode (encPair encUCPInput (encList encNat)) encRat ∧
    ∀ (x : UCPInput) (assign : List ℕ) (h : IsValidKAssign x.n x.k assign),
      evalCode (x, assign) = U (partitionOfAssign h) (ucpDist x)

/-- **Definition 3.4 (`def:ucp`, `main.tex:408`) — Universal Clustering Problem (UCP)**:
given a finite ground type `V`, a distance/metric `d : V → V → R`, an integer
`k ∈ {1, ..., |V|}`, and a partition utility `U`, the global optimum is
`OPT_UCP(V, d, k; U) := max_{Π : |Π| = k} U(Π; d)`. -/
@[expose]
def optUCP {V R : Type*} [Fintype V] [DecidableEq V] [LinearOrder R]
    (d : V → V → R) (k : ℕ) (U : Finpartition (univ : Finset V) → (V → V → R) → R)
    (hk1 : 1 ≤ k) (hkle : k ≤ Fintype.card V) : R :=
  (kPartitions V k).sup' (nonempty_kPartitions_iff.mpr (Or.inr ⟨hk1, hkle⟩)) fun P ↦ U P d

/-- Explicit `Finset.sup'` expression for `optUCP`. -/
theorem optUCP_eq_sup' {V R : Type*} [Fintype V] [DecidableEq V] [LinearOrder R]
    (d : V → V → R) (k : ℕ) (U : Finpartition (univ : Finset V) → (V → V → R) → R)
    (hk1 : 1 ≤ k) (hkle : k ≤ Fintype.card V) :
    optUCP d k U hk1 hkle =
      (kPartitions V k).sup' (nonempty_kPartitions_iff.mpr (Or.inr ⟨hk1, hkle⟩)) fun P ↦ U P d :=
  rfl

/-- Every `k`-partition `P` has utility at most `optUCP`. -/
theorem le_optUCP {V R : Type*} [Fintype V] [DecidableEq V] [LinearOrder R]
    (d : V → V → R) {k : ℕ} (U : Finpartition (univ : Finset V) → (V → V → R) → R)
    (hk1 : 1 ≤ k) (hkle : k ≤ Fintype.card V)
    {P : Finpartition (univ : Finset V)} (hP : P ∈ kPartitions V k) :
    U P d ≤ optUCP d k U hk1 hkle :=
  le_sup' (fun Q ↦ U Q d) hP

/-- Threshold characterization of `optUCP`: `T ≤ optUCP d k U hk1 hkle` iff some `k`-partition `P`
attains `T ≤ U P d`. -/
theorem le_optUCP_iff {V R : Type*} [Fintype V] [DecidableEq V] [LinearOrder R]
    (d : V → V → R) {k : ℕ} (U : Finpartition (univ : Finset V) → (V → V → R) → R)
    (hk1 : 1 ≤ k) (hkle : k ≤ Fintype.card V) (T : R) :
    T ≤ optUCP d k U hk1 hkle ↔ ∃ P ∈ kPartitions V k, T ≤ U P d := by
  unfold optUCP
  rw [le_sup'_iff]

/-- Attainment of `optUCP`: there always exists an optimal `k`-partition `P ∈ kPartitions V k`
attaining `U P d = optUCP d k U hk1 hkle`. -/
theorem exists_mem_kPartitions_eq_optUCP {V R : Type*} [Fintype V] [DecidableEq V] [LinearOrder R]
    (d : V → V → R) {k : ℕ} (U : Finpartition (univ : Finset V) → (V → V → R) → R)
    (hk1 : 1 ≤ k) (hkle : k ≤ Fintype.card V) :
    ∃ P ∈ kPartitions V k, U P d = optUCP d k U hk1 hkle := by
  obtain ⟨P, hP, heq⟩ :=
    exists_mem_eq_sup' (nonempty_kPartitions_iff.mpr (Or.inr ⟨hk1, hkle⟩)) fun Q ↦ U Q d
  exact ⟨P, hP, heq.symm⟩

/-- **Definition 3.5 (`def:ucp_decision`, `main.tex:418`) — UCP-Decision**:
given an explicit metric instance `(V, d)` (`IsMetricMatrix x.n x.dist`), `k ∈ {1, ..., n}`, and
threshold `T = x.threshold`, decide whether there exists a `k`-partition `Π` such that
`U(Π; d) ≥ T`. -/
@[expose]
def UCPDecision (U : PartitionUtilityFamily) : Set UCPInput :=
  {x | IsMetricMatrix x.n x.dist ∧ 1 ≤ x.k ∧ x.k ≤ x.n ∧
    ∃ P ∈ kPartitions (Fin x.n) x.k, x.threshold ≤ U P (ucpDist x)}

/-- Explicit membership characterization of `UCPDecision`. -/
theorem mem_ucpDecision_iff {U : PartitionUtilityFamily} {x : UCPInput} :
    x ∈ UCPDecision U ↔
      IsMetricMatrix x.n x.dist ∧ 1 ≤ x.k ∧ x.k ≤ x.n ∧
      ∃ P ∈ kPartitions (Fin x.n) x.k, x.threshold ≤ U P (ucpDist x) := Iff.rfl

/-- Equivalence between `UCPDecision U` membership and `x.threshold ≤ optUCP`. -/
theorem mem_ucpDecision_iff_le_optUCP {U : PartitionUtilityFamily} {x : UCPInput}
    (hmet : IsMetricMatrix x.n x.dist) (hk1 : 1 ≤ x.k) (hkle : x.k ≤ x.n) :
    x ∈ UCPDecision U ↔
      x.threshold ≤ optUCP (ucpDist x) x.k U hk1 (by simpa [Fintype.card_fin] using hkle) := by
  rw [le_optUCP_iff]
  exact ⟨fun ⟨_, _, _, hex⟩ ↦ hex, fun hex ↦ ⟨hmet, hk1, hkle, hex⟩⟩

private noncomputable def ucpWitnessPoly : Polynomial ℕ :=
  Polynomial.X * (2 * Polynomial.X + 1) + 5

/-- **Proposition 3.6 (`prop:ucp_in_np`, `main.tex:423`) — Membership in `NP`**:
under Assumption 3.2 (`PolyTimeVerifiable U`), `UCPDecision U` belongs to `NP`. -/
theorem ucpDecision_mem_NP {U : PartitionUtilityFamily} (hU : PolyTimeVerifiable U) :
    UCPDecision U ∈ NP encUCPInput := by
  obtain ⟨evalCode, heval_poly, heval_spec⟩ := hU
  let check (p : UCPInput × List ℕ) : Bool :=
    isMetricMatrixBool p.1.n p.1.dist &&
    isValidKAssignBool p.1.n p.1.k p.2 &&
    decide (p.1.threshold ≤ evalCode p)
  have hcheck_poly :
      ComputableInPolyTime check (encPair encUCPInput (encList encNat)) encBool := by
    let E := encPair encUCPInput (encList encNat)
    have hx : ComputableInPolyTime (fun p : UCPInput × List ℕ ↦ p.1) E encUCPInput := fst _ _
    have hn : ComputableInPolyTime (fun p : UCPInput × List ℕ ↦ p.1.n) E encUnary :=
      encUCPInput_n_polyTime hx
    have hdist : ComputableInPolyTime (fun p : UCPInput × List ℕ ↦ p.1.dist)
        E (encList (encList encRat)) := encUCPInput_dist_polyTime hx
    have hk : ComputableInPolyTime (fun p : UCPInput × List ℕ ↦ p.1.k) E encNat :=
      encUCPInput_k_polyTime hx
    have hT : ComputableInPolyTime (fun p : UCPInput × List ℕ ↦ p.1.threshold) E encRat :=
      encUCPInput_threshold_polyTime hx
    have hasg : ComputableInPolyTime (fun p : UCPInput × List ℕ ↦ p.2) E (encList encNat) :=
      snd _ _
    have hmet := computableInPolyTime_isMetricMatrixBool.comp (hn.prod hdist)
    have hval := computableInPolyTime_isValidKAssignBool.comp ((hn.prod hk).prod hasg)
    exact bool_and' (bool_and' hmet hval) (rat_le' hT heval_poly)
  refine mem_NP_of_check (p := ucpWitnessPoly) (.list .nat) hcheck_poly ?_ ?_
  · intro x assign hchk
    dsimp only [check] at hchk
    simp only [Bool.and_eq_true, isMetricMatrixBool_eq_true_iff,
      isValidKAssignBool_eq_true_iff, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hmet, hval⟩, hge⟩
    rw [heval_spec x assign hval] at hge
    exact ⟨hmet, hval.1, hval.2.1, partitionOfAssign hval,
      partitionOfAssign_mem_kPartitions hval, hge⟩
  · rintro x ⟨hmet, hk1, hkle, P, hPk, hge⟩
    obtain ⟨assign, hval, hPeq⟩ := exists_assign_of_mem_kPartitions hk1 hPk
    refine ⟨assign, ?_, ?_⟩
    · dsimp only [check]
      simp only [Bool.and_eq_true, isMetricMatrixBool_eq_true_iff,
        isValidKAssignBool_eq_true_iff, decide_eq_true_eq]
      rw [heval_spec x assign hval, hPeq]
      exact ⟨⟨hmet, hval⟩, hge⟩
    · set L := (encUCPInput x).length
      have hnL : x.n ≤ L := by
        simpa only [encUnary_apply, List.length_replicate] using encUCPInput_n_length_le x
      have hpoly : ucpWitnessPoly.eval L = L * (2 * L + 1) + 5 := by simp [ucpWitnessPoly]
      rw [hpoly]
      have hlen_nat : ∀ v : ℕ, v < x.n → (encNat v).length ≤ L := by
        intro v hv
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact Nat.size_le.mpr (hv.trans_le (hnL.trans Nat.lt_two_pow_self.le))
      have h1 : (encList encNat assign).length ≤ assign.length * (2 * L + 1) := by
        refine length_encList_le encNat assign (b := L) fun v hv ↦ ?_
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hv
        have hlt_n : idx < x.n := hval.2.2.1 ▸ hidx
        have hgetD : assign.getD idx 0 = assign[idx] := List.getD_eq_getElem assign 0 hidx
        exact hlen_nat _ ((hgetD ▸ hval.2.2.2.1 idx hlt_n).trans_le hkle)
      rw [hval.2.2.1] at h1
      nlinarith

/-! ### 4. Non-Degenerate Witness on a 3-Point Metric Instance -/

/-- Non-degenerate 3-point metric matrix on `Fin 3` (`d(i, j) = 2` for `i ≠ j`). -/
def threePointUniformUCPInput : UCPInput :=
  ⟨3, [[0, 2, 2], [2, 0, 2], [2, 2, 0]], 2, 0⟩

/-- Joint non-vacuity witness for `IsMetricMatrix`, `PolyTimeVerifiable`, and `UCPDecision` on a
3-point metric space (`n = 3, k = 2`). -/
theorem threePointUniformUCPInput_nonvacuous :
    PolyTimeVerifiable (fun {_n} _P _d ↦ (0 : ℚ)) ∧
    threePointUniformUCPInput ∈ UCPDecision (fun {_n} _P _d ↦ (0 : ℚ)) := by
  refine ⟨⟨fun _ ↦ 0, const 0, fun _ _ _ ↦ rfl⟩, ?_⟩
  have hmet : IsMetricMatrix 3 [[0, 2, 2], [2, 0, 2], [2, 2, 0]] := by
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j l ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp
    · fin_cases i <;> fin_cases j <;> simp
    · fin_cases i <;> fin_cases j <;> simp
    · fin_cases i <;> fin_cases j <;> fin_cases l <;> simp
  obtain ⟨P, hP⟩ := (nonempty_kPartitions_iff (V := Fin 3) (k := 2)).mpr
    (Or.inr ⟨by decide, by decide⟩)
  exact ⟨hmet, by decide, by decide, P, hP, le_rfl⟩

end Papers.arxiv_2603_00210
