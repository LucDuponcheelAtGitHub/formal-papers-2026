module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-Ping Deng, Xuanlong Ma, "Notes on
   efficient dominating sets and efficient open dominating sets in circulant graphs",
   arXiv:2610.37167 (v2), https://arxiv.org/abs/2610.37167. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Efficient

import Mathlib.Data.ZMod.QuotientGroup

/-!
# Preliminaries on Subset Direct Sums and Domination in Cayley and Circulant Graphs

Foundational results from Sections 1 and 2 of Yun-Ping Deng and Xuanlong Ma,
*Notes on efficient dominating sets and efficient open dominating sets in circulant graphs*
(`arXiv:2610.37167v2`,
`V3-Efficient-dominating-sets-cayley-graph.tex`), together with
subgroup and congruence characterizations in `ZMod n` used throughout the paper.

## Main declarations

- **Circulant graph cardinality, matching, and parity observations**:
  `card_eq_of_isEfficientDominatingSet_circulantGraph`,
  `card_eq_of_isEfficientOpenDominatingSet_circulantGraph`,
  `isMatchingSet_of_isEfficientOpenDominatingSet_circulantGraph`,
  `isRegularOfDegree_induce_one_of_isEfficientOpenDominatingSet_circulantGraph`,
  `even_ncard_of_isEfficientOpenDominatingSet_circulantGraph`,
  `induce_matching_and_even_ncard_of_isEfficientOpenDominatingSet_circulantGraph`.
- **Subset direct sums, translation stabilizers, and Cayley domination**:
  `isComplement_iff_add_eq_and_sub_inter`,
  `isComplement_iff_add_eq_and_ncard_mul_finite`,
  `isComplement_iff_sub_inter_and_ncard_mul_finite`,
  `isEfficientDominatingSet_cayley_iff_isComplement`,
  `eq_biUnion_coset_stabilizer`,
  `isComplement_insert_zero_iff_quotient_stabilizer`,
  `isComplement_zsmul_of_isCoprime_ncard`,
  `isEfficientOpenDominatingSet_cayley_iff_isComplement`.
- **`ZMod n` subgroup, congruence, and coset domination criteria**:
  `sub_val_modEq_zero_iff_mem_zmultiples`,
  `sub_val_modEq_zero_iff_val_modEq`,
  `ncard_zmultiples_zmod`,
  `eq_zmultiples_of_ncard_addSubgroup_zmod`,
  `not_sub_val_modEq_zero_of_isComplement_coprime`,
  `isComplement_zmultiples_of_not_sub_val_modEq_zero`,
  `exists_coset_isComplement_zmod_iff`,
  `exists_coset_isEfficientDominatingSet_circulantGraph_iff`,
  `exists_coset_isEfficientOpenDominatingSet_circulantGraph_iff`.

## Source correspondence

- Section 1 & Section 3 opening (`V3-Efficient-dominating-sets-cayley-graph.tex`, lines 178–191,
  330–331): `card_eq_of_isEfficientDominatingSet_circulantGraph`,
  `card_eq_of_isEfficientOpenDominatingSet_circulantGraph`,
  `isMatchingSet_of_isEfficientOpenDominatingSet_circulantGraph`,
  `isRegularOfDegree_induce_one_of_isEfficientOpenDominatingSet_circulantGraph`,
  `even_ncard_of_isEfficientOpenDominatingSet_circulantGraph`,
  `induce_matching_and_even_ncard_of_isEfficientOpenDominatingSet_circulantGraph`.
- Section 2, Proposition 2.1 (`\label{pr-2.1}`, lines 260–269):
  `isComplement_iff_add_eq_and_sub_inter`,
  `isComplement_iff_add_eq_and_ncard_mul_finite`,
  `isComplement_iff_sub_inter_and_ncard_mul_finite`.
- Section 2, Lemma 2.2 (`\label{yl-2.2}`, lines 273–277):
  `isEfficientDominatingSet_cayley_iff_isComplement`.
- Section 2, stability subgroup remarks & Lemma 2.3 (`\label{yl-2.3}`, lines 279–291):
  `eq_biUnion_coset_stabilizer`, `isComplement_insert_zero_iff_quotient_stabilizer`
  (with `AddAction.stabilizer`, `Set.IsAddPeriodic`, `Set.IsAddAperiodic`, and
  `AddAction.coe_stabilizer_subset_of_zero_mem`).
- Section 2, Lemma 2.4 (`\label{yl-2.4}`, lines 293–297):
  `isComplement_zsmul_of_isCoprime_ncard`.
- Section 2, Lemma 2.5 (`\label{yl-2.5}`, lines 301–307):
  `exists_coset_isEfficientDominatingSet_circulantGraph_iff`.
- Section 2, Lemma 2.6 (`\label{yl-2.6}`, lines 313–316):
  `isEfficientOpenDominatingSet_cayley_iff_isComplement`.
- Section 2, Lemma 2.7 (`\label{yl-2.7}`, lines 320–325):
  `exists_coset_isEfficientOpenDominatingSet_circulantGraph_iff`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2610_37167

/-! ### 1. Cardinality, Matching, and Parity Observations on Circulant Graphs -/

section CirculantObservations

/-- If a circulant graph on `ZMod n` with loop-free (`0 ∉ S`) symmetric (`-S = S`) connection set
`S` admits an efficient dominating set `D`, then `n = (S.ncard + 1) * D.ncard`. -/
theorem card_eq_of_isEfficientDominatingSet_circulantGraph {n : ℕ} [NeZero n]
    {S D : Set (ZMod n)} (h0 : (0 : ZMod n) ∉ S) (hsym : -S = S)
    (hD : (SimpleGraph.circulantGraph S).IsEfficientDominatingSet D) :
    n = (S.ncard + 1) * D.ncard := by
  have hcomp : AddSubgroup.IsComplement (insert (0 : ZMod n) S) D :=
    (SimpleGraph.isEfficientDominatingSet_circulantGraph_iff_isComplement hsym).mp hD
  have hmul := (AddSubgroup.isComplement_iff_add_eq_and_ncard_mul.mp hcomp).2
  rwa [Nat.card_zmod, Set.ncard_insert_of_notMem h0 S.toFinite] at hmul

/-- If a circulant graph on `ZMod n` with loop-free (`0 ∉ S`) symmetric (`-S = S`) connection set
`S` admits an efficient open dominating set `D`, then `n = S.ncard * D.ncard`. -/
theorem card_eq_of_isEfficientOpenDominatingSet_circulantGraph {n : ℕ} [NeZero n]
    {S D : Set (ZMod n)} (h0 : (0 : ZMod n) ∉ S) (hsym : -S = S)
    (hD : (SimpleGraph.circulantGraph S).IsEfficientOpenDominatingSet D) :
    n = S.ncard * D.ncard := by
  have hcomp : AddSubgroup.IsComplement S D :=
    (SimpleGraph.isEfficientOpenDominatingSet_circulantGraph_iff_isComplement h0 hsym).mp hD
  have hmul := (AddSubgroup.isComplement_iff_add_eq_and_ncard_mul.mp hcomp).2
  rwa [Nat.card_zmod] at hmul

/-- For any efficient open dominating set `D` of a circulant graph on `ZMod n`, the edges of the
circulant graph with both endpoints in `D` form a matching. -/
theorem isMatchingSet_of_isEfficientOpenDominatingSet_circulantGraph {n : ℕ}
    {S D : Set (ZMod n)}
    (hD : (SimpleGraph.circulantGraph S).IsEfficientOpenDominatingSet D) :
    (SimpleGraph.circulantGraph S).IsMatchingSet
      {e ∈ (SimpleGraph.circulantGraph S).edgeSet | (e : Set (ZMod n)) ⊆ D} :=
  hD.isMatchingSet_edgesWithin

/-- Any efficient open dominating finset `D` of a decidable circulant graph on `ZMod n` induces a
`1`-regular subgraph. -/
theorem isRegularOfDegree_induce_one_of_isEfficientOpenDominatingSet_circulantGraph {n : ℕ}
    {S : Set (ZMod n)} [DecidableRel (SimpleGraph.circulantGraph S).Adj]
    {D : Finset (ZMod n)}
    (hD : (SimpleGraph.circulantGraph S).IsEfficientOpenDominatingSet (D : Set (ZMod n))) :
    ((SimpleGraph.circulantGraph S).induce (D : Set (ZMod n))).IsRegularOfDegree 1 :=
  hD.isRegularOfDegree_induce_one

/-- Every efficient open dominating set `D` of a circulant graph on `ZMod n` (`n ≠ 0`) has even
cardinality `D.ncard`. -/
theorem even_ncard_of_isEfficientOpenDominatingSet_circulantGraph {n : ℕ} [NeZero n]
    {S D : Set (ZMod n)}
    (hD : (SimpleGraph.circulantGraph S).IsEfficientOpenDominatingSet D) :
    Even D.ncard := by
  classical
  let DF : Finset (ZMod n) := D.toFinite.toFinset
  have hDF : (DF : Set (ZMod n)) = D := D.toFinite.coe_toFinset
  have hD' : (SimpleGraph.circulantGraph S).IsEfficientOpenDominatingSet (DF : Set (ZMod n)) :=
    hDF.symm ▸ hD
  rw [← hDF, Set.ncard_coe_finset]
  exact hD'.even_card

/-- An efficient open dominating set `D` of a circulant graph on `ZMod n` (`n ≠ 0`) both induces a
matching on its internal edges and has even cardinality `D.ncard`. -/
theorem induce_matching_and_even_ncard_of_isEfficientOpenDominatingSet_circulantGraph {n : ℕ}
    [NeZero n] {S D : Set (ZMod n)}
    (hD : (SimpleGraph.circulantGraph S).IsEfficientOpenDominatingSet D) :
    (SimpleGraph.circulantGraph S).IsMatchingSet
        {e ∈ (SimpleGraph.circulantGraph S).edgeSet | (e : Set (ZMod n)) ⊆ D} ∧
      Even D.ncard :=
  ⟨isMatchingSet_of_isEfficientOpenDominatingSet_circulantGraph hD,
    even_ncard_of_isEfficientOpenDominatingSet_circulantGraph hD⟩

end CirculantObservations

/-! ### 2. Subset Direct Sums, Translation Stabilizers, and Cayley Domination -/

section AbelianPreliminaries

/-- In an abelian group `G`, two subsets `M` and `N` form a subset direct sum
(`AddSubgroup.IsComplement M N`) if and only if `M + N = Set.univ` and `(M - M) ∩ (N - N) = {0}`. -/
theorem isComplement_iff_add_eq_and_sub_inter {G : Type*} [AddCommGroup G] {M N : Set G} :
    AddSubgroup.IsComplement M N ↔ M + N = Set.univ ∧ (M - M) ∩ (N - N) = {0} :=
  AddSubgroup.isComplement_iff_add_eq_and_sub_inter

/-- In a finite abelian group `G`, two subsets `M` and `N` form a subset direct sum
(`AddSubgroup.IsComplement M N`) if and only if `M + N = Set.univ` and
`Nat.card G = M.ncard * N.ncard`. -/
theorem isComplement_iff_add_eq_and_ncard_mul_finite {G : Type*} [AddCommGroup G] [Finite G]
    {M N : Set G} :
    AddSubgroup.IsComplement M N ↔ M + N = Set.univ ∧ Nat.card G = M.ncard * N.ncard :=
  AddSubgroup.isComplement_iff_add_eq_and_ncard_mul

/-- In a finite abelian group `G`, two subsets `M` and `N` form a subset direct sum
(`AddSubgroup.IsComplement M N`) if and only if `(M - M) ∩ (N - N) = {0}` and
`Nat.card G = M.ncard * N.ncard`. -/
theorem isComplement_iff_sub_inter_and_ncard_mul_finite {G : Type*} [AddCommGroup G] [Finite G]
    {M N : Set G} :
    AddSubgroup.IsComplement M N ↔ (M - M) ∩ (N - N) = {0} ∧ Nat.card G = M.ncard * N.ncard :=
  AddSubgroup.isComplement_iff_sub_inter_and_ncard_mul

/-- For a symmetric connection set `S` (`-S = S`) in an abelian group `G`, a subset `D` is an
efficient dominating set of `SimpleGraph.addCayley S` if and only if `insert 0 S` and `D` form a
subset direct sum in `G`. -/
theorem isEfficientDominatingSet_cayley_iff_isComplement {G : Type*} [AddCommGroup G]
    {S D : Set G} (hsym : -S = S) :
    (SimpleGraph.addCayley S).IsEfficientDominatingSet D ↔
      AddSubgroup.IsComplement (insert 0 S) D :=
  SimpleGraph.isEfficientDominatingSet_addCayley_iff_isComplement hsym

/-- Every subset `M` of an abelian group `G` equals the union of the cosets `m + G_M` of its
translation stabilizer `AddAction.stabilizer G M` over `m ∈ M`. -/
theorem eq_biUnion_coset_stabilizer {G : Type*} [AddCommGroup G] (M : Set G) :
    M = ⋃ m ∈ M, ({m} : Set G) + (AddAction.stabilizer G M : Set G) := by
  refine Set.Subset.antisymm (fun m hm ↦ Set.mem_biUnion hm ⟨m, rfl, 0,
    (AddAction.stabilizer G M).zero_mem, add_zero m⟩) ?_
  rintro x hmem
  rcases Set.mem_iUnion₂.mp hmem with ⟨m, hm, _, hm_eq, a, ha, rfl⟩
  rw [Set.mem_singleton_iff.mp hm_eq]
  have hstab : a +ᵥ M = M := AddAction.mem_stabilizer_iff.mp ha
  change m + a ∈ M
  rw [add_comm m a]
  exact hstab ▸ ⟨m, hm, rfl⟩

/-- For subsets `S` and `D` of an abelian group `G`, `insert 0 S` and `D` form a subset direct sum
if and only if their images in `G ⧸ A` (with `D` thickened to `D + A`) form a subset direct sum and
`A ∩ (D - D) = {0}`, where `A = AddAction.stabilizer G (insert 0 S)`. -/
theorem isComplement_insert_zero_iff_quotient_stabilizer {G : Type*} [AddCommGroup G]
    (S D : Set G) :
    AddSubgroup.IsComplement (insert 0 S) D ↔
      AddSubgroup.IsComplement
        ((QuotientAddGroup.mk : G → G ⧸ AddAction.stabilizer G (insert 0 S)) '' insert 0 S)
        ((QuotientAddGroup.mk : G → G ⧸ AddAction.stabilizer G (insert 0 S)) ''
          (D + (AddAction.stabilizer G (insert 0 S) : Set G))) ∧
      (AddAction.stabilizer G (insert 0 S) : Set G) ∩ (D - D) = {0} :=
  AddSubgroup.isComplement_iff_quotient_stabilizer

/-- In a finite abelian group `G`, if `M` and `N` form a subset direct sum and `k : ℤ` is coprime
to `M.ncard`, then the scalar multiple image `(k • ·) '' M` and `N` also form a subset direct
sum. -/
theorem isComplement_zsmul_of_isCoprime_ncard {G : Type*} [AddCommGroup G] [Finite G]
    {M N : Set G} (h : AddSubgroup.IsComplement M N) {k : ℤ}
    (hk : IsCoprime k (M.ncard : ℤ)) :
    AddSubgroup.IsComplement ((k • ·) '' M) N := by
  rw [← Nat.card_coe_set_eq] at hk
  exact h.zsmul_left hk

/-- For a loop-free (`0 ∉ S`) symmetric (`-S = S`) connection set in an abelian group `G`, a
subset `D` is an efficient open dominating set of `SimpleGraph.addCayley S` if and only if `S` and
`D` form a subset direct sum in `G`. -/
theorem isEfficientOpenDominatingSet_cayley_iff_isComplement {G : Type*} [AddCommGroup G]
    {S D : Set G} (h0 : (0 : G) ∉ S) (hsym : -S = S) :
    (SimpleGraph.addCayley S).IsEfficientOpenDominatingSet D ↔ AddSubgroup.IsComplement S D :=
  SimpleGraph.isEfficientOpenDominatingSet_addCayley_iff_isComplement h0 hsym

end AbelianPreliminaries

/-! ### 3. Subgroup, Congruence, and Coset Domination Helpers in `ZMod n` -/

section ZModHelpers

/-- For a divisor `m ∣ n` with `n ≠ 0` and elements `x, y : ZMod n`, the representative value of
`x - y` satisfies `(x - y).val ≡ 0 [MOD m]` if and only if `x - y` belongs to the subgroup
`AddSubgroup.zmultiples (m : ZMod n)`. -/
theorem sub_val_modEq_zero_iff_mem_zmultiples {n m : ℕ} [NeZero n] (hm : m ∣ n)
    {x y : ZMod n} :
    (x - y).val ≡ 0 [MOD m] ↔ x - y ∈ AddSubgroup.zmultiples (m : ZMod n) := by
  rw [Nat.modEq_zero_iff_dvd, AddSubgroup.mem_zmultiples_iff]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨q, ?_⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  · calc (q : ℤ) • (m : ZMod n)
        = ((m * q : ℕ) : ZMod n) := by
            rw [natCast_zsmul, mul_comm]
            simp only [Nat.cast_mul, nsmul_eq_mul]
      _ = ((x - y).val : ZMod n) := by rw [← hq]
      _ = x - y := ZMod.natCast_zmod_val (x - y)
  · have hcast : (((x - y).val : ℤ) : ZMod n) = ((k * (m : ℤ) : ℤ) : ZMod n) := by
      calc (((x - y).val : ℤ) : ZMod n)
          = ((x - y).val : ZMod n) := Int.cast_natCast _
        _ = x - y := ZMod.natCast_zmod_val (x - y)
        _ = k • (m : ZMod n) := hk.symm
        _ = ((k * (m : ℤ) : ℤ) : ZMod n) := by
            simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    have hdvd_n : (n : ℤ) ∣ ((x - y).val : ℤ) - k * (m : ℤ) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast.symm
    have hdvd_m : (m : ℤ) ∣ ((x - y).val : ℤ) - k * (m : ℤ) :=
      (Int.natCast_dvd_natCast.mpr hm).trans hdvd_n
    have hdvd_val : (m : ℤ) ∣ ((x - y).val : ℤ) := by
      have hkm : (m : ℤ) ∣ k * (m : ℤ) := dvd_mul_left (m : ℤ) k
      simpa using dvd_add hdvd_m hkm
    exact Int.natCast_dvd_natCast.mp hdvd_val

/-- For a divisor `m ∣ n` with `n ≠ 0` and elements `x, y : ZMod n`, `(x - y).val ≡ 0 [MOD m]` if
and only if `x.val ≡ y.val [MOD m]`. -/
theorem sub_val_modEq_zero_iff_val_modEq {n m : ℕ} [NeZero n] (hm : m ∣ n) {x y : ZMod n} :
    (x - y).val ≡ 0 [MOD m] ↔ x.val ≡ y.val [MOD m] := by
  rw [← Int.natCast_modEq_iff, ← Int.natCast_modEq_iff]
  have hcast : (((x - y).val : ℤ) : ZMod n) = (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ZMod n) := by
    calc (((x - y).val : ℤ) : ZMod n)
        = ((x - y).val : ZMod n) := Int.cast_natCast _
      _ = x - y := ZMod.natCast_zmod_val (x - y)
      _ = (x.val : ZMod n) - (y.val : ZMod n) := by
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      _ = (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ZMod n) := by
          simp only [Int.cast_sub, Int.cast_natCast]
  have hdvd_n : (n : ℤ) ∣ (((x.val : ℤ) - (y.val : ℤ)) - ((x - y).val : ℤ)) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast
  have hdvd_m : (m : ℤ) ∣ (((x.val : ℤ) - (y.val : ℤ)) - ((x - y).val : ℤ)) :=
    (Int.natCast_dvd_natCast.mpr hm).trans hdvd_n
  have hmeq : ((x - y).val : ℤ) ≡ (x.val : ℤ) - (y.val : ℤ) [ZMOD (m : ℤ)] :=
    Int.modEq_iff_dvd.mpr hdvd_m
  refine ⟨fun h0 ↦ ?_, fun hxy ↦ ?_⟩
  · have hsub : (x.val : ℤ) - (y.val : ℤ) ≡ (0 : ℤ) [ZMOD (m : ℤ)] := hmeq.symm.trans h0
    simpa using hsub.add_right (y.val : ℤ)
  · have hsub : (x.val : ℤ) - (y.val : ℤ) ≡ (0 : ℤ) [ZMOD (m : ℤ)] := by
      simpa using hxy.sub_right (y.val : ℤ)
    exact hmeq.trans hsub

/-- For a divisor `m ∣ n` with `n ≠ 0`, the subgroup `AddSubgroup.zmultiples (m : ZMod n)` has
cardinality `n / m`. -/
theorem ncard_zmultiples_zmod {n m : ℕ} [NeZero n] (hm : m ∣ n) :
    (AddSubgroup.zmultiples (m : ZMod n) : Set (ZMod n)).ncard = n / m := by
  rw [← Nat.card_coe_set_eq]
  change Nat.card (AddSubgroup.zmultiples (m : ZMod n)) = n / m
  rw [Nat.card_zmultiples, ZMod.addOrderOf_coe m (NeZero.ne n), Nat.gcd_eq_right hm]

/-- In `ZMod n` with `n ≠ 0` and `n = m * d`, the unique additive subgroup of cardinality `d` is
`AddSubgroup.zmultiples (m : ZMod n)`. -/
theorem eq_zmultiples_of_ncard_addSubgroup_zmod {n m d : ℕ} [NeZero n] (hn : n = m * d)
    {H : AddSubgroup (ZMod n)} (hH : (H : Set (ZMod n)).ncard = d) :
    H = AddSubgroup.zmultiples (m : ZMod n) := by
  have hm : m ∣ n := ⟨d, hn⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ NeZero.ne n (by simp only [hn, hm0, zero_mul])
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ NeZero.ne n (by simp only [hn, hd0, mul_zero])
  have hcardH : Nat.card H = d := by
    rw [← hH, ← Nat.card_coe_set_eq]
    rfl
  have hsub : (H : Set (ZMod n)) ⊆ (AddSubgroup.zmultiples (m : ZMod n) : Set (ZMod n)) := by
    intro h hh
    have hzeroH : Nat.card H • (⟨h, hh⟩ : H) = 0 := card_nsmul_eq_zero'
    have hzero : d • h = 0 := by
      rw [← hcardH]
      exact congrArg Subtype.val hzeroH
    have hcast0 : ((d * h.val : ℕ) : ZMod n) = 0 := by
      calc ((d * h.val : ℕ) : ZMod n)
          = d • (h.val : ZMod n) := by simp only [Nat.cast_mul, nsmul_eq_mul]
        _ = d • h := by rw [ZMod.natCast_zmod_val]
        _ = 0 := hzero
    have hdvd_n : n ∣ d * h.val := (CharP.cast_eq_zero_iff (ZMod n) n _).mp hcast0
    have hdvd_dm : d * m ∣ d * h.val := by rwa [mul_comm d m, ← hn]
    have hdvd_m : m ∣ h.val := (Nat.mul_dvd_mul_iff_left hd_pos).mp hdvd_dm
    have hmod : (h - 0).val ≡ 0 [MOD m] := by
      rw [sub_zero, Nat.modEq_zero_iff_dvd]
      exact hdvd_m
    simpa using (sub_val_modEq_zero_iff_mem_zmultiples hm (x := h) (y := 0)).mp hmod
  have hncard_zmult : (AddSubgroup.zmultiples (m : ZMod n) : Set (ZMod n)).ncard = d := by
    rw [ncard_zmultiples_zmod hm, hn, Nat.mul_div_cancel_left d hm_pos]
  have hset_eq : (H : Set (ZMod n)) = (AddSubgroup.zmultiples (m : ZMod n) : Set (ZMod n)) :=
    Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
  exact SetLike.coe_set_eq.mp hset_eq

/-- If `A` and `B` form a subset direct sum in `ZMod n` (`n ≠ 0`) with `A.ncard` and `B.ncard`
coprime, then distinct elements `a, a' ∈ A` satisfy `¬ (a - a').val ≡ 0 [MOD A.ncard]`. -/
theorem not_sub_val_modEq_zero_of_isComplement_coprime {n : ℕ} [NeZero n]
    {A B : Set (ZMod n)} (hAB : AddSubgroup.IsComplement A B)
    (hcop : Nat.Coprime A.ncard B.ncard) {a a' : ZMod n}
    (ha : a ∈ A) (ha' : a' ∈ A) (hne : a ≠ a') :
    ¬ (a - a').val ≡ 0 [MOD A.ncard] := by
  have hn : n = A.ncard * B.ncard := by
    have hmul := (AddSubgroup.isComplement_iff_add_eq_and_ncard_mul.mp hAB).2
    rwa [Nat.card_zmod] at hmul
  have hk : IsCoprime (B.ncard : ℤ) (Nat.card A : ℤ) := by
    rw [Nat.card_coe_set_eq]
    exact hcop.symm.isCoprime
  have hinj : Set.InjOn ((B.ncard : ℤ) • · : ZMod n → ZMod n) A := hAB.injOn_zsmul_left hk
  intro hmod
  obtain ⟨q, hq⟩ := Nat.modEq_zero_iff_dvd.mp hmod
  have hsub_zero : ((B.ncard : ℤ) • a : ZMod n) - (B.ncard : ℤ) • a' = 0 := by
    calc ((B.ncard : ℤ) • a : ZMod n) - (B.ncard : ℤ) • a'
        = B.ncard • (a - a') := by rw [← smul_sub, natCast_zsmul]
      _ = B.ncard • ((a - a').val : ZMod n) := by rw [ZMod.natCast_zmod_val]
      _ = ((B.ncard * (a - a').val : ℕ) : ZMod n) := by simp only [Nat.cast_mul, nsmul_eq_mul]
      _ = ((n * q : ℕ) : ZMod n) := by rw [hq, ← mul_assoc, mul_comm B.ncard A.ncard, ← hn]
      _ = 0 := by rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
  exact hne (hinj ha ha' (sub_eq_zero.mp hsub_zero))

/-- If `A : Set (ZMod n)` (`n ≠ 0`) satisfies `A.ncard ∣ n` and no two distinct elements `a, a' ∈ A`
have `(a - a').val ≡ 0 [MOD A.ncard]`, then `A` and `AddSubgroup.zmultiples (A.ncard : ZMod n)` form
a subset direct sum in `ZMod n`. -/
theorem isComplement_zmultiples_of_not_sub_val_modEq_zero {n : ℕ} [NeZero n]
    {A : Set (ZMod n)} (hdvd : A.ncard ∣ n)
    (hmod : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ¬ (a - a').val ≡ 0 [MOD A.ncard]) :
    AddSubgroup.IsComplement A (AddSubgroup.zmultiples (A.ncard : ZMod n) : Set (ZMod n)) := by
  let H : AddSubgroup (ZMod n) := AddSubgroup.zmultiples (A.ncard : ZMod n)
  have hA_pos : 0 < A.ncard := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero (NeZero.ne n))
  obtain ⟨a₀, ha₀⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hA_pos)
  rw [AddSubgroup.isComplement_iff_sub_inter_and_ncard_mul]
  refine ⟨Set.Subset.antisymm ?_ ?_, ?_⟩
  · rintro x ⟨⟨a, ha, a', ha', rfl⟩, ⟨h₁, hh₁, h₂, hh₂, hh_eq⟩⟩
    dsimp only at hh_eq ⊢
    have hxH : a - a' ∈ H := hh_eq ▸ H.sub_mem hh₁ hh₂
    have hzero_mod : (a - a').val ≡ 0 [MOD A.ncard] :=
      (sub_val_modEq_zero_iff_mem_zmultiples hdvd).mpr hxH
    by_cases hne : a = a'
    · simp only [hne, sub_self, Set.mem_singleton_iff]
    · exact False.elim (hmod a ha a' ha' hne hzero_mod)
  · exact Set.singleton_subset_iff.mpr
      ⟨⟨a₀, ha₀, a₀, ha₀, sub_self a₀⟩, ⟨0, H.zero_mem, 0, H.zero_mem, sub_self 0⟩⟩
  · rw [Nat.card_zmod, ncard_zmultiples_zmod hdvd, Nat.mul_div_cancel' hdvd]

/-- For a subset `A` of `ZMod n` (`n ≠ 0`) with `(n : ℤ) = A.ncard * d`, `A` admits a subset
direct-sum complement that is a coset `{x} + H` of an additive subgroup `H` of `ZMod n` if and only
if `¬ (a - a').val ≡ 0 [MOD A.ncard]` for all distinct `a, a' ∈ A`. -/
theorem exists_coset_isComplement_zmod_iff {n : ℕ} [NeZero n] {A : Set (ZMod n)} {d : ℤ}
    (hn : (n : ℤ) = A.ncard * d) :
    (∃ (x : ZMod n) (H : AddSubgroup (ZMod n)),
      AddSubgroup.IsComplement A (({x} : Set (ZMod n)) + (H : Set (ZMod n)))) ↔
      ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ¬ (a - a').val ≡ 0 [MOD A.ncard] := by
  have hn_pos : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hA_pos : 0 < A.ncard := by
    by_contra hle
    have hA0 : A.ncard = 0 := Nat.eq_zero_of_not_pos hle
    rw [hA0, Nat.cast_zero, zero_mul] at hn
    omega
  have hd_nonneg : 0 ≤ d := by
    by_contra hd_neg
    have hprod_neg : (A.ncard : ℤ) * d < 0 :=
       mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hA_pos) (by omega)
    omega
  lift d to ℕ using hd_nonneg
  have hn_nat : n = A.ncard * d := by exact_mod_cast hn
  have hdvd : A.ncard ∣ n := ⟨d, hn_nat⟩
  refine ⟨fun ⟨x, H, hcomp⟩ a ha a' ha' hne hmod ↦ ?_, fun hmod ↦ ?_⟩
  · have hcoset :
        (({x} : Set (ZMod n)) + (H : Set (ZMod n))) + {(-x)} = (H : Set (ZMod n)) := by
      rw [add_assoc, add_comm (H : Set (ZMod n)) {-x}, ← add_assoc,
        Set.singleton_add_singleton, add_neg_cancel, Set.singleton_zero, zero_add]
    have hAH : AddSubgroup.IsComplement A (H : Set (ZMod n)) :=
      hcoset ▸ hcomp.add_singleton_right (-x)
    obtain ⟨hinter, hmul⟩ := AddSubgroup.isComplement_iff_sub_inter_and_ncard_mul.mp hAH
    rw [Nat.card_zmod] at hmul
    have hmul' : A.ncard * d = A.ncard * (H : Set (ZMod n)).ncard := hn_nat.symm.trans hmul
    have hH_card : (H : Set (ZMod n)).ncard = d := Nat.mul_left_cancel hA_pos hmul'.symm
    have hH_eq : H = AddSubgroup.zmultiples (A.ncard : ZMod n) :=
      eq_zmultiples_of_ncard_addSubgroup_zmod hn_nat hH_card
    have hmemH : a - a' ∈ H :=
      hH_eq ▸ (sub_val_modEq_zero_iff_mem_zmultiples hdvd).mp hmod
    have hmem0 : a - a' ∈ (A - A) ∩ ((H : Set (ZMod n)) - (H : Set (ZMod n))) :=
      ⟨⟨a, ha, a', ha', rfl⟩, ⟨a - a', hmemH, 0, H.zero_mem, sub_zero _⟩⟩
    rw [hinter, Set.mem_singleton_iff] at hmem0
    exact hne (sub_eq_zero.mp hmem0)
  · refine ⟨0, AddSubgroup.zmultiples (A.ncard : ZMod n), ?_⟩
    have hzero_coset :
        ({(0 : ZMod n)} : Set (ZMod n)) +
          (AddSubgroup.zmultiples (A.ncard : ZMod n) : Set (ZMod n)) =
        (AddSubgroup.zmultiples (A.ncard : ZMod n) : Set (ZMod n)) := by
      simp only [Set.singleton_zero, zero_add]
    rw [hzero_coset]
    exact isComplement_zmultiples_of_not_sub_val_modEq_zero hdvd hmod

/-- Let `S` be a symmetric (`-S = S`) subset of `ZMod n` (`n ≠ 0`) with
`(n : ℤ) = (insert 0 S).ncard * d`. Then `SimpleGraph.circulantGraph S` admits an efficient
dominating set that is a coset of some additive subgroup of `ZMod n` if and only if
`¬ (s - s').val ≡ 0 [MOD (insert 0 S).ncard]` for all distinct `s, s' ∈ insert 0 S`. -/
theorem exists_coset_isEfficientDominatingSet_circulantGraph_iff {n : ℕ} [NeZero n]
    {S : Set (ZMod n)} {d : ℤ} (hsym : -S = S)
    (hn : (n : ℤ) = (insert (0 : ZMod n) S).ncard * d) :
    (∃ (x : ZMod n) (H : AddSubgroup (ZMod n)),
      (SimpleGraph.circulantGraph S).IsEfficientDominatingSet
        (({x} : Set (ZMod n)) + (H : Set (ZMod n)))) ↔
      ∀ s ∈ insert (0 : ZMod n) S, ∀ s' ∈ insert (0 : ZMod n) S,
        s ≠ s' → ¬ (s - s').val ≡ 0 [MOD (insert (0 : ZMod n) S).ncard] := by
  simp_rw [SimpleGraph.isEfficientDominatingSet_circulantGraph_iff_isComplement hsym]
  exact exists_coset_isComplement_zmod_iff hn

/-- Let `S` be a loop-free (`0 ∉ S`) symmetric (`-S = S`) subset of `ZMod n` (`n ≠ 0`) with
`(n : ℤ) = S.ncard * d`. Then `SimpleGraph.circulantGraph S` admits an efficient open dominating set
that is a coset of some additive subgroup of `ZMod n` if and only if
`¬ (s - s').val ≡ 0 [MOD S.ncard]` for all distinct `s, s' ∈ S`. -/
theorem exists_coset_isEfficientOpenDominatingSet_circulantGraph_iff {n : ℕ} [NeZero n]
    {S : Set (ZMod n)} {d : ℤ} (h0 : (0 : ZMod n) ∉ S) (hsym : -S = S)
    (hn : (n : ℤ) = S.ncard * d) :
    (∃ (x : ZMod n) (H : AddSubgroup (ZMod n)),
      (SimpleGraph.circulantGraph S).IsEfficientOpenDominatingSet
        (({x} : Set (ZMod n)) + (H : Set (ZMod n)))) ↔
      ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → ¬ (s - s').val ≡ 0 [MOD S.ncard] := by
  simp_rw [SimpleGraph.isEfficientOpenDominatingSet_circulantGraph_iff_isComplement h0 hsym]
  exact exists_coset_isComplement_zmod_iff hn

end ZModHelpers

end Papers.arxiv_2610_37167
