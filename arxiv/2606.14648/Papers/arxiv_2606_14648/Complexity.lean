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

public import Papers.arxiv_2606_14648.BinaryCoverage
public import PaperLib.Computability.Complexity.MaxKCover.NPCompleteness
public import PaperLib.Computability.Complexity.MaxKCover.FeigeThreshold
public import PaperLib.Computability.Complexity.MaxKCover.Greedy

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.MaxKCover.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Complexity and Greedy Optimality of Directional Coverage Design (`arXiv:2606.14648v1`)

Lean 4 formalization of Section 4.3 and Appendices D.6, D.7, and D.9 of Pedro Chumpitaz-Flores, My
Duong, Juan S. Borrero, and Kaixun Hua, *Which Directions Matter? Sparse Design for Affine Robust
Optimization* (`arXiv:2606.14648v1`, <https://arxiv.org/abs/2606.14648v1>).

The $\mathrm{NP}$-hardness reduction (`binaryDirCoverageDecisionLanguage_isNPHard`, Theorem 4.3),
the polynomial-time greedy scheme (`binaryGreedyCoverageSet`,
`computableInPolyTime_binaryGreedyCoverageSet`), its $(1 - e^{-1})$ guarantee
(`isApprox_binaryGreedyCoverageSet`, Theorem 4.5), and the non-vacuity witness
(`triangleBinaryDirCoverage_witness`) are proved under standard Lean axioms; the Feige
inapproximability threshold theorems (`binaryDirCoverage_pEqNP_of_polyTime_approx`,
`binaryDirCoverage_hardness_of_approx`, and the hardness half of
`greedy_approximation_optimal_corollary`, corresponding to Theorem 4.4 and Corollary 4.6)
additionally depend on the single external `PaperLib` theorem axiom
`PaperLib.Computability.dinurSteurer_threeSAT_to_setCover` (via
`PaperLib.Computability.Complexity.MaxKCover.feige_maxKCover_inapproximability`).

## Main declarations

- **$\mathrm{NP}$-hardness & approximation hardness**:
  `Papers.arxiv_2606_14648.maxKCoverToBinaryDirCoverage`,
  `Papers.arxiv_2606_14648.coverageOfNatFinset_maxKCoverToBinaryDirCoverage`,
  `Papers.arxiv_2606_14648.optVal_maxKCoverToBinaryDirCoverage`,
  `Papers.arxiv_2606_14648.computableInPolyTime_maxKCoverToBinaryDirCoverage`,
  `Papers.arxiv_2606_14648.polyTimeManyOneReducible_maxKCover_binaryDirCoverage`,
  `Papers.arxiv_2606_14648.binaryDirCoverageDecisionLanguage_isNPHard`,
  `Papers.arxiv_2606_14648.binaryDirCoverage_pEqNP_of_polyTime_approx`,
  `Papers.arxiv_2606_14648.binaryDirCoverage_hardness_of_approx`.
- **Greedy algorithm, optimality & witness**:
  `Papers.arxiv_2606_14648.binaryDirCoverageToMaxKCover`,
  `Papers.arxiv_2606_14648.coverageOfNatFinset_eq_coverCard_div`,
  `Papers.arxiv_2606_14648.binaryGreedyCoverageSet`,
  `Papers.arxiv_2606_14648.binaryGreedyCoverageSet_def`,
  `Papers.arxiv_2606_14648.computableInPolyTime_binaryGreedyCoverageSet`,
  `Papers.arxiv_2606_14648.isApprox_binaryGreedyCoverageSet`,
  `Papers.arxiv_2606_14648.greedy_approximation_optimal_corollary`,
  `Papers.arxiv_2606_14648.triangleBinaryDirCoverage`,
  `Papers.arxiv_2606_14648.triangleBinaryDirCoverage_witness`.

## Source correspondence

`arXiv:2606.14648v1`: Section 4.1 (`content/1_Method.tex`, Equations (9)–(10)), Section 4.3
(Theorems 4.3–4.5, Corollary 4.6), and Appendices D.6, D.7, D.9 (`content/0_appendix_theo_1.tex`).

## Formalization Notes

None.
-/

public section

open Filter Finset
open Computability (ComputableInPolyTime encodeProdList unaryUnit encodeBool)
open PaperLib.Computability.Complexity
open PaperLib.Computability.Complexity.MaxKCover
open scoped InnerProductSpace

namespace Papers.arxiv_2606_14648

/-! ### 1. Local Polynomial-Time and List Combinators -/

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

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  Computability.computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  Computability.computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  Computability.computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp Computability.computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp Computability.computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp Computability.computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp Computability.computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp Computability.computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp Computability.computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp Computability.computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp Computability.computableInPolyTime_list_getD
end LocalCombinators

/-! ### 2. Reduction from Max-$k$-Cover and NP-Hardness -/

/-- Coordinate-overlap count between dictionary atom `i` and probe direction `r`. -/
def BinaryDirCoverageInstance.overlapCount (inst : BinaryDirCoverageInstance)
    (i : Fin inst.N) (r : Fin inst.m) : ℕ :=
  (Finset.univ.filter fun j : Fin inst.p ↦ inst.dictBits i j && inst.probeBits r j).card

/-- Maximum coordinate overlap between dictionary atoms in `S` and probe direction `r`. -/
def BinaryDirCoverageInstance.probeMaxOverlap (inst : BinaryDirCoverageInstance)
    (S : Finset (Fin inst.N)) (r : Fin inst.m) : ℕ :=
  S.sup fun i ↦ inst.overlapCount i r

noncomputable section ReductionAndHardness

private lemma BinaryDirCoverageInstance.inner_dictVec_probeVec (inst : BinaryDirCoverageInstance)
    (i : Fin inst.N) (r : Fin inst.m) :
    ⟪inst.dictVec i, inst.probeVec r⟫_ℝ = (inst.overlapCount i r : ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [star_trivial, BinaryDirCoverageInstance.probeVec_apply,
    BinaryDirCoverageInstance.dictVec_apply, BinaryDirCoverageInstance.overlapCount,
    Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases inst.dictBits i j <;> cases inst.probeBits r j <;> simp

private lemma BinaryDirCoverageInstance.dirSupport_probeVec (inst : BinaryDirCoverageInstance)
    (S : Finset (Fin inst.N)) (r : Fin inst.m) :
    dirSupport inst.dictVec S (inst.probeVec r) = (inst.probeMaxOverlap S r : ℝ) := by
  refine le_antisymm ((dirSupport_le_iff _ _ _ _).mpr ⟨Nat.cast_nonneg _, fun i hi ↦ ?_⟩) ?_
  · rw [inst.inner_dictVec_probeVec i r]
    exact Nat.cast_le.mpr (Finset.le_sup (f := fun j ↦ inst.overlapCount j r) hi)
  · by_cases hS : S.Nonempty
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup S hS fun i ↦ inst.overlapCount i r
      rw [BinaryDirCoverageInstance.probeMaxOverlap, hmax, ← inst.inner_dictVec_probeVec i r]
      exact inner_le_dirSupport inst.dictVec (inst.probeVec r) hi
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp [BinaryDirCoverageInstance.probeMaxOverlap]

end ReductionAndHardness

/-- Canonical polynomial-time reduction mapping a `MaxKCoverInstance` to a
`BinaryDirCoverageInstance` with `{0, 1}` dictionary indicators and canonical basis probes. -/
def maxKCoverToBinaryDirCoverage (I : MaxKCoverInstance) :
    BinaryDirCoverageInstance where
  p := I.n
  N := I.m
  m := I.n
  dictBits := fun i j ↦ decide (j ∈ I.sets i)
  probeBits := fun r j ↦ decide (r.1 = j.1)
  budget := I.k

@[simp] lemma maxKCoverToBinaryDirCoverage_p (I : MaxKCoverInstance) :
    (maxKCoverToBinaryDirCoverage I).p = I.n := by rfl
@[simp] lemma maxKCoverToBinaryDirCoverage_N (I : MaxKCoverInstance) :
    (maxKCoverToBinaryDirCoverage I).N = I.m := by rfl
@[simp] lemma maxKCoverToBinaryDirCoverage_m (I : MaxKCoverInstance) :
    (maxKCoverToBinaryDirCoverage I).m = I.n := by rfl
@[simp] lemma maxKCoverToBinaryDirCoverage_budget (I : MaxKCoverInstance) :
    (maxKCoverToBinaryDirCoverage I).budget = I.k := by rfl

lemma isFeasibleSubset_maxKCoverToBinaryDirCoverage_iff (I : MaxKCoverInstance)
    (J : Finset ℕ) :
    (maxKCoverToBinaryDirCoverage I).IsFeasibleSubset J ↔ I.IsFeasible J := by rfl

private lemma overlapCount_maxKCoverToBinaryDirCoverage (I : MaxKCoverInstance)
    (i : Fin (maxKCoverToBinaryDirCoverage I).N) (r : Fin (maxKCoverToBinaryDirCoverage I).m) :
    (maxKCoverToBinaryDirCoverage I).overlapCount i r =
      if (⟨r.1, r.2⟩ : Fin I.n) ∈ I.sets ⟨i.1, i.2⟩ then 1 else 0 := by
  dsimp only [BinaryDirCoverageInstance.overlapCount, maxKCoverToBinaryDirCoverage]
  let r' : Fin I.n := ⟨r.1, r.2⟩
  let i' : Fin I.m := ⟨i.1, i.2⟩
  change #{j | (decide (j ∈ I.sets i') && decide (r'.1 = j.1)) = true} =
    if r' ∈ I.sets i' then 1 else 0
  have hflt : (Finset.univ.filter fun j : Fin I.n ↦
      decide (j ∈ I.sets i') && decide (r'.1 = j.1)) =
      if r' ∈ I.sets i' then {r'} else ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, Bool.and_eq_true, decide_eq_true_eq, true_and]
    by_cases hr : r' ∈ I.sets i'
    · simp only [hr, ↓reduceIte, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ Fin.ext h.symm, fun h ↦ by subst h; exact ⟨hr, rfl⟩⟩
    · simp only [hr, ↓reduceIte, Finset.notMem_empty, iff_false, not_and]
      exact fun hj hreq ↦ hr (Fin.ext hreq ▸ hj)
  rw [hflt]; split_ifs <;> simp

private lemma probeMaxOverlap_maxKCoverToBinaryDirCoverage
    (I : MaxKCoverInstance) (J : Finset ℕ)
    (r : Fin (maxKCoverToBinaryDirCoverage I).m) :
    (maxKCoverToBinaryDirCoverage I).probeMaxOverlap
      (Finset.univ.filter fun i : Fin (maxKCoverToBinaryDirCoverage I).N ↦ i.1 ∈ J) r =
      if (⟨r.1, r.2⟩ : Fin I.n) ∈ I.coverSet J then 1 else 0 := by
  let S : Finset (Fin (maxKCoverToBinaryDirCoverage I).N) :=
    Finset.univ.filter fun i ↦ i.1 ∈ J
  let r' : Fin I.n := ⟨r.1, r.2⟩
  change (maxKCoverToBinaryDirCoverage I).probeMaxOverlap S r =
    if r' ∈ I.coverSet J then 1 else 0
  by_cases hr : r' ∈ I.coverSet J
  · simp only [hr, ↓reduceIte]
    obtain ⟨i, hiJ, hri⟩ := (I.mem_coverSet_iff J r').mp hr
    have hiS : (⟨i.1, i.2⟩ : Fin (maxKCoverToBinaryDirCoverage I).N) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiJ⟩
    refine le_antisymm (Finset.sup_le fun i' _ ↦ ?_) ?_
    · rw [overlapCount_maxKCoverToBinaryDirCoverage I i' r]; split_ifs <;> omega
    · calc (1 : ℕ) = (maxKCoverToBinaryDirCoverage I).overlapCount ⟨i.1, i.2⟩ r := by
            rw [overlapCount_maxKCoverToBinaryDirCoverage I ⟨i.1, i.2⟩ r, ite_eq_left hri]
        _ ≤ (maxKCoverToBinaryDirCoverage I).probeMaxOverlap S r :=
            Finset.le_sup (f := fun x : Fin (maxKCoverToBinaryDirCoverage I).N ↦
              (maxKCoverToBinaryDirCoverage I).overlapCount x r) hiS
  · simp only [hr, ↓reduceIte]
    dsimp only [BinaryDirCoverageInstance.probeMaxOverlap]
    rw [← Nat.bot_eq_zero, Finset.sup_eq_bot_iff]
    intro i hiS
    have hnot : r' ∉ I.sets ⟨i.1, i.2⟩ :=
      fun hri ↦ hr ((I.mem_coverSet_iff J r').mpr ⟨⟨i.1, i.2⟩, (Finset.mem_filter.mp hiS).2, hri⟩)
    change (maxKCoverToBinaryDirCoverage I).overlapCount i r = ⊥
    rw [Nat.bot_eq_zero, overlapCount_maxKCoverToBinaryDirCoverage I i r, ite_eq_right hnot]

noncomputable section MaxKCoverPreservation

private lemma probeVec_maxKCoverToBinaryDirCoverage_injective
    (I : MaxKCoverInstance) :
    Function.Injective (maxKCoverToBinaryDirCoverage I).probeVec := by
  intro r₁ r₂ h
  have hcoord : (maxKCoverToBinaryDirCoverage I).probeVec r₁ ⟨r₁.1, r₁.2⟩ =
      (maxKCoverToBinaryDirCoverage I).probeVec r₂ ⟨r₁.1, r₁.2⟩ :=
    congrArg (fun v : EuclideanSpace ℝ (Fin (maxKCoverToBinaryDirCoverage I).p) ↦
      v ⟨r₁.1, r₁.2⟩) h
  rw [BinaryDirCoverageInstance.probeVec_apply, BinaryDirCoverageInstance.probeVec_apply]
    at hcoord
  dsimp only [maxKCoverToBinaryDirCoverage] at hcoord
  by_cases heq : r₂.1 = r₁.1
  · exact Fin.ext heq.symm
  · simp [heq] at hcoord

/-- Exact objective-value preservation along `maxKCoverToBinaryDirCoverage`. -/
theorem coverageOfNatFinset_maxKCoverToBinaryDirCoverage
    (I : MaxKCoverInstance) (J : Finset ℕ) :
    (maxKCoverToBinaryDirCoverage I).coverageOfNatFinset J = (I.coverCard J : ℝ) / I.n := by
  rw [BinaryDirCoverageInstance.coverageOfNatFinset_def,
    (maxKCoverToBinaryDirCoverage I).binaryCoverageObj_eq_inv_card_mul_sum_of_injective
      (probeVec_maxKCoverToBinaryDirCoverage_injective I)]
  have hsum : (∑ x : Fin (maxKCoverToBinaryDirCoverage I).m,
      dirSupport (maxKCoverToBinaryDirCoverage I).dictVec
        (Finset.univ.filter fun i : Fin (maxKCoverToBinaryDirCoverage I).N ↦ i.1 ∈ J)
        ((maxKCoverToBinaryDirCoverage I).probeVec x)) =
      ∑ r : Fin I.n, if r ∈ I.coverSet J then (1 : ℝ) else 0 := by
    refine Finset.sum_bij (fun x _ ↦ ⟨x.1, x.2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun r _ ↦ ⟨⟨r.1, r.2⟩, Finset.mem_univ _, rfl⟩) (fun x _ ↦ ?_)
    rw [BinaryDirCoverageInstance.dirSupport_probeVec,
      probeMaxOverlap_maxKCoverToBinaryDirCoverage I J x]
    split_ifs <;> simp
  rw [hsum, maxKCoverToBinaryDirCoverage_m, Finset.sum_boole, Finset.filter_univ_mem,
    div_eq_inv_mul, MaxKCoverInstance.coverCard_def]

/-- Exact optimal-value preservation along `maxKCoverToBinaryDirCoverage`. -/
theorem optVal_maxKCoverToBinaryDirCoverage (I : MaxKCoverInstance) :
    (maxKCoverToBinaryDirCoverage I).optVal = (I.opt : ℝ) / I.n := by
  refine le_antisymm ((BinaryDirCoverageInstance.optVal_le_iff _ _).mpr fun J hJ ↦ ?_) ?_
  · rw [coverageOfNatFinset_maxKCoverToBinaryDirCoverage]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (I.coverCard_le_opt hJ)) (Nat.cast_nonneg I.n)
  · obtain ⟨J, hJ, hcard⟩ := I.exists_isFeasible_coverCard_eq_opt
    rw [← hcard, ← coverageOfNatFinset_maxKCoverToBinaryDirCoverage]
    exact BinaryDirCoverageInstance.coverageOfNatFinset_le_optVal _ hJ

end MaxKCoverPreservation

private lemma probeFlat_maxKCoverToBinaryDirCoverage (I : MaxKCoverInstance) :
    (maxKCoverToBinaryDirCoverage I).probeFlat =
      (List.range (I.n * I.n)).map fun idx ↦ decide (idx / I.n = idx % I.n) := by
  rw [BinaryDirCoverageInstance.probeFlat_def]
  dsimp only [maxKCoverToBinaryDirCoverage]
  refine List.ext_getElem (by simp) fun idx h₁ _ ↦ ?_
  simp only [List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
    List.sum_replicate, smul_eq_mul] at h₁
  have hn : 0 < I.n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h₁
  have hr : idx / I.n < I.n := Nat.div_lt_of_lt_mul h₁
  have hj : idx % I.n < I.n := Nat.mod_lt idx hn
  have hidx : idx = (idx / I.n) * I.n + (idx % I.n) := by
    rw [mul_comm]; exact (Nat.div_add_mod idx I.n).symm
  have hget : ((List.finRange I.n).flatMap fun r ↦
      (List.finRange I.n).map fun j ↦ decide (r.1 = j.1))[idx]? =
      some (decide (idx / I.n = idx % I.n)) := by
    conv_lhs => rw [hidx]
    rw [getElem?_flatMap_of_length_eq (List.finRange I.n)
      (fun r ↦ (List.finRange I.n).map fun j ↦ decide (r.1 = j.1)) I.n
      (by simp) (by simpa using hr) hj]
    simp [hj]
  have hsome : some ((List.finRange I.n).flatMap fun r ↦
      (List.finRange I.n).map fun j ↦ decide (r.1 = j.1))[idx] =
      some (decide (idx / I.n = idx % I.n)) :=
    (List.getElem?_eq_getElem (by
      simp only [List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
        List.sum_replicate, smul_eq_mul]
      exact h₁)).symm.trans hget
  simpa using Option.some.inj hsome

/-- `maxKCoverToBinaryDirCoverage` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_maxKCoverToBinaryDirCoverage :
    ComputableInPolyTime encodeMaxKCover encodeBinaryDirCoverage
      maxKCoverToBinaryDirCoverage := by
  let enc := encodeMaxKCover
  have hn := computableInPolyTime_maxKCover_n
  have hm := computableInPolyTime_maxKCover_m
  have hk := computableInPolyTime_maxKCover_k
  have hdict := computableInPolyTime_maxKCover_incidenceBits
  have hn1 : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun q : MaxKCoverInstance × ℕ ↦ q.1.n) := pfst.comp hn
  have hprobe : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun I ↦ (List.range (I.n * I.n)).map fun idx ↦ decide (idx / I.n = idx % I.n)) :=
    (pmul hn hn).build_bool_list (peq (pdiv psnd hn1) (pmod psnd hn1))
  exact mkBinaryDirCoverage hn hm hn hdict hprobe hk
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun I ↦ by rw [BinaryDirCoverageInstance.dictFlat_def,
      MaxKCoverInstance.incidenceBits_def]; rfl)
    probeFlat_maxKCoverToBinaryDirCoverage (fun _ ↦ rfl)

/-- Decision-level reduction mapping `(I, t)` to `(maxKCoverToBinaryDirCoverage I, (t, max I.n 1))`.
-/
def maxKCoverDecisionToBinaryDirCoverageDecision
    (p : MaxKCoverInstance × ℕ) :
    BinaryDirCoverageInstance × (ℕ × ℕ) :=
  (maxKCoverToBinaryDirCoverage p.1, (p.2, max p.1.n 1))

theorem computableInPolyTime_maxKCoverDecisionToBinaryDirCoverageDecision :
    ComputableInPolyTime encodeMaxKCoverDecision
      encodeBinaryDirCoverageDecision maxKCoverDecisionToBinaryDirCoverageDecision := by
  have hinst := computableInPolyTime_maxKCoverDecision_fst.comp
    computableInPolyTime_maxKCoverToBinaryDirCoverage
  have hnum := computableInPolyTime_maxKCoverDecision_snd
  have hn := computableInPolyTime_maxKCoverDecision_fst.comp
    computableInPolyTime_maxKCover_n
  have hden : ComputableInPolyTime encodeMaxKCoverDecision unaryUnit
      (fun p : MaxKCoverInstance × ℕ ↦ max p.1.n 1) :=
    (ComputableInPolyTime.ite (ple hn (pconst 1)) (pconst 1) hn).of_eq fun p ↦ by
      by_cases h : p.1.n ≤ 1
      · simp [h]
      · have h1 : 1 ≤ p.1.n := by omega
        simp [h, h1]
  exact hinst.prodMk (hnum.prodMk hden)

theorem maxKCoverDecisionToBinaryDirCoverageDecision_mem_iff
    (p : MaxKCoverInstance × ℕ) :
    p ∈ maxKCoverDecisionLanguage ↔
      maxKCoverDecisionToBinaryDirCoverageDecision p ∈ binaryDirCoverageDecisionLanguage := by
  rcases p with ⟨I, t⟩
  rw [mem_maxKCoverDecisionLanguage_iff,
    mem_binaryDirCoverageDecisionLanguage_iff]
  dsimp only [maxKCoverDecisionToBinaryDirCoverageDecision]
  rw [optVal_maxKCoverToBinaryDirCoverage]
  have hden_pos : 0 < max I.n 1 := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right I.n 1)
  refine ⟨fun h ↦ ⟨hden_pos, ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
  · by_cases hn : I.n = 0
    · have hopt0 : I.opt = 0 := opt_eq_zero_of_n_eq_zero hn
      rw [hopt0] at h
      have ht0 : t = 0 := by omega
      simp [hn, ht0]
    · have hn_pos : 0 < I.n := Nat.pos_of_ne_zero hn
      rw [max_eq_left hn_pos]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg I.n)
  · by_cases hn : I.n = 0
    · have hopt0 : I.opt = 0 := opt_eq_zero_of_n_eq_zero hn
      simp only [hn, zero_le, max_eq_right, Nat.cast_one, div_one, Nat.cast_zero, div_zero,
        Nat.cast_nonpos] at h
      omega
    · have hn_pos : 0 < I.n := Nat.pos_of_ne_zero hn
      rw [max_eq_left hn_pos,
        div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn_pos), Nat.cast_le] at h
      exact h

/-- Polynomial-time many-one reduction from `maxKCoverDecisionLanguage` to
`binaryDirCoverageDecisionLanguage`. -/
theorem polyTimeManyOneReducible_maxKCover_binaryDirCoverage :
    Computability.PolyTimeManyOneReducible
      encodeMaxKCoverDecision encodeBinaryDirCoverageDecision
      maxKCoverDecisionLanguage binaryDirCoverageDecisionLanguage :=
  Computability.polyTimeManyOneReducible_iff.mpr
    ⟨maxKCoverDecisionToBinaryDirCoverageDecision,
      computableInPolyTime_maxKCoverDecisionToBinaryDirCoverageDecision,
      maxKCoverDecisionToBinaryDirCoverageDecision_mem_iff⟩

/-- Unconditional $\mathrm{NP}$-hardness of binary directional coverage design
(`binaryDirCoverageDecisionLanguage`). -/
theorem binaryDirCoverageDecisionLanguage_isNPHard :
    Computability.IsNPHard encodeBinaryDirCoverageDecision binaryDirCoverageDecisionLanguage :=
  Computability.IsNPHard.of_threeSAT_reducible
    ((Computability.polyTimeManyOneReducible_threeSAT_independentSet.trans
      polyTimeManyOneReducible_independentSet_maxKCoverDecision).trans
      polyTimeManyOneReducible_maxKCover_binaryDirCoverage)

/-! ### 3. Inapproximability Threshold and Optimality of the Greedy Scheme -/

private lemma maxKCoverToBinaryDirCoverage_preserves_approx
    (I : MaxKCoverInstance) (J : Finset ℕ) (hn : 0 < I.n) {c : ℝ}
    (happrox : (maxKCoverToBinaryDirCoverage I).IsApprox c J) : I.IsApprox c J := by
  rw [BinaryDirCoverageInstance.isApprox_iff,
    isFeasibleSubset_maxKCoverToBinaryDirCoverage_iff,
    optVal_maxKCoverToBinaryDirCoverage,
    coverageOfNatFinset_maxKCoverToBinaryDirCoverage] at happrox
  refine (I.isApprox_iff c J).mpr ⟨happrox.1, ?_⟩
  have hn_pos : (0 : ℝ) < (I.n : ℝ) := Nat.cast_pos.mpr hn
  have hmul := happrox.2
  rw [mul_div_assoc', le_div_iff₀ hn_pos] at hmul
  simpa [div_mul_cancel₀ _ hn_pos.ne'] using hmul

/-- If a deterministic polynomial-time algorithm achieves approximation ratio
`1 - Real.exp (-1) + ε` (`0 < ε`) on `BinaryDirCoverageInstance`, then `PEqNP`. -/
theorem binaryDirCoverage_pEqNP_of_polyTime_approx {ε : ℝ} (hε : 0 < ε)
    {B : BinaryDirCoverageInstance → Finset ℕ}
    (hpoly : ComputableInPolyTime encodeBinaryDirCoverage encodeFinsetNat B)
    (happrox : ∀ inst : BinaryDirCoverageInstance,
      inst.IsApprox (1 - Real.exp (-1) + ε) (B inst)) :
    PEqNP :=
  pEqNP_of_approxPreserving_polyTime_reduction (E := Prod.snd) hε
    computableInPolyTime_maxKCoverToBinaryDirCoverage
    (Computability.computableInPolyTime_snd encodeMaxKCover
      encodeFinsetNat)
    (fun I J hn _ h ↦ maxKCoverToBinaryDirCoverage_preserves_approx I J hn h) hpoly happrox

/-- Hardness of approximation: under `¬ PEqNP`, for every `0 < ε`, no deterministic
polynomial-time algorithm achieves approximation ratio `1 - Real.exp (-1) + ε` on
`BinaryDirCoverageInstance`. -/
theorem binaryDirCoverage_hardness_of_approx (hPNeNP : ¬ PEqNP)
    {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ B : BinaryDirCoverageInstance → Finset ℕ,
      ComputableInPolyTime encodeBinaryDirCoverage encodeFinsetNat B ∧
        ∀ inst : BinaryDirCoverageInstance,
          inst.IsApprox (1 - Real.exp (-1) + ε) (B inst) :=
  not_exists_polyTime_approx_of_approxPreserving_reduction (E := Prod.snd) hPNeNP hε
    computableInPolyTime_maxKCoverToBinaryDirCoverage
    (Computability.computableInPolyTime_snd encodeMaxKCover
      encodeFinsetNat)
    (fun I J hn _ h ↦ maxKCoverToBinaryDirCoverage_preserves_approx I J hn h)

/-- Boolean predicate testing whether probe vectors `r₀` and `r` agree on all coordinates. -/
def eqProbeBits (inst : BinaryDirCoverageInstance) (r₀ r : ℕ) : Bool :=
  (List.range inst.p).all fun j ↦
    inst.probeFlat.getD (r₀ * inst.p + j) false == inst.probeFlat.getD (r * inst.p + j) false

/-- Boolean predicate testing whether probe index `r` is the first occurrence of its vector. -/
def isFirstProbe (inst : BinaryDirCoverageInstance) (r : ℕ) : Bool :=
  (List.range r).all fun r₀ ↦ !(eqProbeBits inst r₀ r)

/-- Deduplicated list of first-occurring probe indices `Fin inst.m` in `inst`. -/
def firstProbes (inst : BinaryDirCoverageInstance) : List (Fin inst.m) :=
  (List.finRange inst.m).filter fun r ↦ isFirstProbe inst r.1

noncomputable section ProbeDedupLemmas

private lemma probeVec_eq_iff (inst : BinaryDirCoverageInstance) (r₀ r : Fin inst.m) :
    inst.probeVec r₀ = inst.probeVec r ↔ inst.probeBits r₀ = inst.probeBits r := by
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ by ext j; simp [h]⟩
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin inst.p) ↦ v j) h
  simp only [BinaryDirCoverageInstance.probeVec_apply] at hj
  cases h₀ : inst.probeBits r₀ j <;> cases h₁ : inst.probeBits r j <;> simp_all

private lemma eqProbeBits_iff (inst : BinaryDirCoverageInstance) {r₀ r : ℕ}
    (hr₀ : r₀ < inst.m) (hr : r < inst.m) :
    eqProbeBits inst r₀ r = true ↔ inst.probeVec ⟨r₀, hr₀⟩ = inst.probeVec ⟨r, hr⟩ := by
  rw [probeVec_eq_iff, eqProbeBits, List.all_eq_true]
  simp only [List.mem_range, beq_iff_eq, funext_iff]
  refine ⟨fun h ⟨j, hj⟩ ↦ ?_, fun h j hj ↦ ?_⟩
  · have hb := h j hj; rwa [inst.getD_probeFlat hr₀ hj, inst.getD_probeFlat hr hj] at hb
  · rw [inst.getD_probeFlat hr₀ hj, inst.getD_probeFlat hr hj]; exact h ⟨j, hj⟩

private lemma isFirstProbe_iff (inst : BinaryDirCoverageInstance) {r : ℕ} (hr : r < inst.m) :
    isFirstProbe inst r = true ↔
      ∀ (r₀ : ℕ) (hr₀ : r₀ < inst.m),
        r₀ < r → inst.probeVec ⟨r₀, hr₀⟩ ≠ inst.probeVec ⟨r, hr⟩ := by
  rw [isFirstProbe, List.all_eq_true]; simp only [List.mem_range, Bool.not_eq_true']
  refine ⟨fun h r₀ hr₀ hlt heq ↦ ?_, fun h r₀ hlt ↦ ?_⟩
  · exact Bool.false_ne_true ((h r₀ hlt).symm.trans ((eqProbeBits_iff inst hr₀ hr).mpr heq))
  · exact Bool.eq_false_iff.mpr fun heq ↦
      h r₀ (hlt.trans hr) hlt ((eqProbeBits_iff inst (hlt.trans hr) hr).mp heq)

private lemma nodup_map_probeVec_firstProbes (inst : BinaryDirCoverageInstance) :
    ((firstProbes inst).map inst.probeVec).Nodup := by
  refine ((List.nodup_finRange inst.m).filter _).map_on fun r₁ hr₁ r₂ hr₂ heq ↦ ?_
  simp only [firstProbes, List.mem_filter, List.mem_finRange, true_and] at hr₁ hr₂
  rcases lt_trichotomy r₁.1 r₂.1 with hlt | heqv | hgt
  · exact absurd heq ((isFirstProbe_iff inst r₂.2).mp hr₂ r₁.1 r₁.2 hlt)
  · exact Fin.ext heqv
  · exact absurd heq.symm ((isFirstProbe_iff inst r₁.2).mp hr₁ r₂.1 r₂.2 hgt)

private lemma exists_firstProbe_probeVec_eq (inst : BinaryDirCoverageInstance) :
    ∀ (r : ℕ) (hr : r < inst.m),
      ∃ r₀ : Fin inst.m, isFirstProbe inst r₀.1 = true ∧
        inst.probeVec r₀ = inst.probeVec ⟨r, hr⟩ := by
  intro r; induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr; cases hf : isFirstProbe inst r
    · have hex : ∃ r₀ < r, eqProbeBits inst r₀ r = true := by
        by_contra hnone; push Not at hnone
        have htr : isFirstProbe inst r = true := List.all_eq_true.mpr fun r₀ hr₀ ↦ by
          rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr (hnone r₀ (List.mem_range.mp hr₀))
        rw [htr] at hf; cases hf
      rcases hex with ⟨r₀, hr₀, heq⟩
      obtain ⟨r₁, hr₁_first, hr₁_eq⟩ := ih r₀ hr₀ (hr₀.trans hr)
      exact ⟨r₁, hr₁_first, hr₁_eq.trans ((eqProbeBits_iff inst (hr₀.trans hr) hr).mp heq)⟩
    · exact ⟨⟨r, hr⟩, hf, rfl⟩

private lemma toFinset_map_probeVec_firstProbes (inst : BinaryDirCoverageInstance) :
    ((firstProbes inst).map inst.probeVec).toFinset = inst.probeSet := by
  ext s
  simp only [List.mem_toFinset, List.mem_map, firstProbes, List.mem_filter, List.mem_finRange,
    true_and, BinaryDirCoverageInstance.mem_probeSet_iff]
  refine ⟨fun ⟨r, _, hs⟩ ↦ ⟨r, hs⟩, fun ⟨r, hs⟩ ↦ ?_⟩
  obtain ⟨r₀, hr₀_first, hr₀_eq⟩ := exists_firstProbe_probeVec_eq inst r.1 r.2
  exact ⟨r₀, hr₀_first, hr₀_eq.trans hs⟩

end ProbeDedupLemmas

private lemma firstProbes_map_val (inst : BinaryDirCoverageInstance) :
    (firstProbes inst).map Fin.val = (List.range inst.m).filter (isFirstProbe inst) := by
  dsimp only [firstProbes]
  have hfin : (List.finRange inst.m).map Fin.val = List.range inst.m :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.filter_map]; rfl

/-- Canonical reduction from `BinaryDirCoverageInstance` to `MaxKCoverInstance` via probe
deduplication and unary threshold coding of `{0, 1}` inner-product overlaps. -/
def binaryDirCoverageToMaxKCover (inst : BinaryDirCoverageInstance) :
    MaxKCoverInstance where
  n := (firstProbes inst).length * inst.p
  m := inst.N
  sets := fun i ↦
    (Finset.univ : Finset (Fin ((firstProbes inst).length * inst.p))).filter fun x ↦
      decide (x.1 % inst.p < inst.overlapCount i
        ((firstProbes inst)[x.1 / inst.p]'(
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.2 (Nat.mul_comm _ _)))))
  k := inst.budget

private lemma mem_sets_binaryDirCoverageToMaxKCover (inst : BinaryDirCoverageInstance)
    (i : Fin inst.N) (x : Fin ((firstProbes inst).length * inst.p)) :
    x ∈ (binaryDirCoverageToMaxKCover inst).sets i ↔
      x.1 % inst.p < inst.overlapCount i ((firstProbes inst)[x.1 / inst.p]'(
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.2 (Nat.mul_comm _ _)))) := by
  change x ∈ (Finset.univ : Finset (Fin ((firstProbes inst).length * inst.p))).filter _ ↔ _
  rw [Finset.mem_filter]; simp

private lemma map_finRange_eq {n m : ℕ} (h : n = m) (f : Fin n → Bool) (g : Fin m → Bool)
    (hfg : ∀ (k : ℕ) (hn : k < n) (hm : k < m), f ⟨k, hn⟩ = g ⟨k, hm⟩) :
    (List.finRange n).map f = (List.finRange m).map g := by
  subst h
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  simp only [List.getElem_map, List.getElem_finRange]
  exact hfg k _ _

private def overlapBits (inst : BinaryDirCoverageInstance) (i r : ℕ) : ℕ :=
  ((List.range inst.p).filter fun j ↦
    inst.dictFlat.getD (i * inst.p + j) false &&
      inst.probeFlat.getD (r * inst.p + j) false).length

private lemma overlapBits_eq_overlapCount (inst : BinaryDirCoverageInstance)
    {i r : ℕ} (hi : i < inst.N) (hr : r < inst.m) :
    overlapBits inst i r = inst.overlapCount ⟨i, hi⟩ ⟨r, hr⟩ := by
  rw [overlapBits, BinaryDirCoverageInstance.overlapCount]
  have hnodup : ((List.range inst.p).filter fun j ↦
      inst.dictFlat.getD (i * inst.p + j) false &&
        inst.probeFlat.getD (r * inst.p + j) false).Nodup :=
    (List.nodup_range (n := inst.p)).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun j hj ↦ ⟨j, by
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hj; exact hj.1⟩)
    (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.val_eq_of_eq h) (fun x hx ↦ ?_)
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hj
    obtain ⟨hj1, hj2⟩ := hj
    rw [inst.getD_dictFlat hi hj1, inst.getD_probeFlat hr hj1] at hj2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj2⟩
  · refine ⟨x.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr x.2, ?_⟩), rfl⟩
    have h2 : (inst.dictBits ⟨i, hi⟩ x && inst.probeBits ⟨r, hr⟩ x) = true :=
      (Finset.mem_filter.mp hx).2
    rwa [← inst.getD_dictFlat hi x.2, ← inst.getD_probeFlat hr x.2] at h2

private lemma filter_flatMap_eq (L : List ℕ) (p : ℕ → Bool) (f : ℕ → List Bool) :
    (L.filter p).flatMap f = L.flatMap fun r ↦ if p r then f r else [] := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : p x = true
    · simp [hx, ih]
    · have hxf : p x = false := Bool.eq_false_iff.mpr hx; simp [hxf, ih]

private lemma incidenceBits_binaryDirCoverageToMaxKCover (inst : BinaryDirCoverageInstance) :
    (binaryDirCoverageToMaxKCover inst).incidenceBits =
      (List.range inst.N).flatMap fun i ↦
        (List.range inst.m).flatMap fun r ↦
          if isFirstProbe inst r then
            (List.range inst.p).map fun t ↦ decide (t < overlapBits inst i r)
          else [] := by
  have hflat : (binaryDirCoverageToMaxKCover inst).incidenceBits =
      (List.finRange inst.N).flatMap fun i ↦
        (List.finRange ((firstProbes inst).length * inst.p)).map fun x ↦
          decide (x.1 % inst.p < inst.overlapCount i ((firstProbes inst)[x.1 / inst.p]'(
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.2 (Nat.mul_comm _ _))))) := by
    rw [MaxKCoverInstance.incidenceBits_def]
    refine List.flatMap_congr fun i _ ↦ map_finRange_eq rfl _ _ fun k _ hm ↦ ?_
    exact decide_eq_decide.mpr (mem_sets_binaryDirCoverageToMaxKCover inst i ⟨k, hm⟩)
  rw [hflat]
  have hfinN : (List.finRange inst.N).map Fin.val = List.range inst.N :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  conv_rhs => rw [← hfinN, List.flatMap_map]
  refine List.flatMap_congr fun i _ ↦ ?_
  rw [← filter_flatMap_eq, ← firstProbes_map_val, List.flatMap_map]
  have hcongr : (firstProbes inst).flatMap
      (fun r ↦ (List.range inst.p).map fun t ↦ decide (t < overlapBits inst i.1 r.1)) =
      (firstProbes inst).flatMap
        (fun r ↦ (List.range inst.p).map fun t ↦ decide (t < inst.overlapCount i r)) :=
    List.flatMap_congr fun r _ ↦ List.map_congr_left fun t _ ↦ by
      rw [overlapBits_eq_overlapCount inst i.2 r.2]
  rw [hcongr]
  refine List.ext_getElem (by simp) fun x hx _ ↦ ?_
  simp only [List.length_map, List.length_finRange] at hx
  have hp : 0 < inst.p := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hx
  have hq : x / inst.p < (firstProbes inst).length :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hx)
  have ht : x % inst.p < inst.p := Nat.mod_lt x hp
  have hx_eq : x = (x / inst.p) * inst.p + (x % inst.p) := by
    rw [mul_comm]; exact (Nat.div_add_mod x inst.p).symm
  have hget : ((firstProbes inst).flatMap
      (fun r ↦ (List.range inst.p).map fun t ↦ decide (t < inst.overlapCount i r)))[x]? =
      some (decide (x % inst.p < inst.overlapCount i ((firstProbes inst)[x / inst.p]'hq))) := by
    conv_lhs => rw [hx_eq]
    rw [getElem?_flatMap_of_length_eq (firstProbes inst)
      (fun r ↦ (List.range inst.p).map fun t ↦ decide (t < inst.overlapCount i r))
      inst.p (by simp) hq ht]
    simp [ht]
  have hsome : some ((firstProbes inst).flatMap
      (fun r ↦ (List.range inst.p).map fun t ↦ decide (t < inst.overlapCount i r)))[x] =
      some (decide (x % inst.p < inst.overlapCount i ((firstProbes inst)[x / inst.p]'hq))) :=
    (List.getElem?_eq_getElem (by
      simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const',
        List.sum_replicate, smul_eq_mul]
      exact hx)).symm.trans hget
  simp only [List.getElem_map, List.getElem_finRange]
  exact (Option.some.inj hsome).symm

/-- `binaryDirCoverageToMaxKCover` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_binaryDirCoverageToMaxKCover :
    ComputableInPolyTime encodeBinaryDirCoverage encodeMaxKCover
      binaryDirCoverageToMaxKCover := by
  let idB := (id : List Bool → List Bool)
  let enc := encodeBinaryDirCoverage
  let enc1 := encodeProdList enc unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  have hp := computableInPolyTime_binaryDirCoverage_p
  have hN := computableInPolyTime_binaryDirCoverage_N
  have hm := computableInPolyTime_binaryDirCoverage_m
  let hprobe3 : ComputableInPolyTime enc3 idB (fun q ↦ q.1.1.1.probeFlat) :=
    (pfst.comp pfst).comp (pfst.comp computableInPolyTime_binaryDirCoverage_probeFlat)
  let hp3 : ComputableInPolyTime enc3 unaryUnit (fun q ↦ q.1.1.1.p) :=
    (pfst.comp pfst).comp (pfst.comp hp)
  let hi3 : ComputableInPolyTime enc3 unaryUnit (fun q ↦ q.1.1.2) :=
    (pfst.comp pfst).comp psnd
  let hr3 : ComputableInPolyTime enc3 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  let hp2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.p) := pfst.comp (pfst.comp hp)
  have heqProbe : ComputableInPolyTime enc2 encodeBool
      (fun q : (BinaryDirCoverageInstance × ℕ) × ℕ ↦ eqProbeBits q.1.1 q.2 q.1.2) :=
    hp2.forall_lt
      ((pgetD hprobe3 (padd (pmul hr3 hp3) psnd)).beq_bool
        (pgetD hprobe3 (padd (pmul hi3 hp3) psnd)))
  have hisFirst1 : ComputableInPolyTime enc1 encodeBool
      (fun q : BinaryDirCoverageInstance × ℕ ↦ isFirstProbe q.1 q.2) :=
    psnd.forall_lt heqProbe.not
  let hisFirst2 : ComputableInPolyTime enc2 encodeBool
      (fun q : (BinaryDirCoverageInstance × ℕ) × ℕ ↦ isFirstProbe q.1.1 q.2) :=
    ((pfst.comp pfst).prodMk psnd).comp hisFirst1
  have hNumProbes : ComputableInPolyTime enc unaryUnit
      (fun inst ↦ (firstProbes inst).length) :=
    (hm.count_lt hisFirst1).of_eq fun inst ↦ by rw [← firstProbes_map_val, List.length_map]
  let hdict3 : ComputableInPolyTime enc3 idB (fun q ↦ q.1.1.1.dictFlat) :=
    (pfst.comp pfst).comp (pfst.comp computableInPolyTime_binaryDirCoverage_dictFlat)
  have hoverlap : ComputableInPolyTime enc2 unaryUnit
      (fun q : (BinaryDirCoverageInstance × ℕ) × ℕ ↦ overlapBits q.1.1 q.1.2 q.2) := by
    refine (hp2.count_lt
      ((pgetD hdict3 (padd (pmul hi3 hp3) psnd)).and
        (pgetD hprobe3 (padd (pmul hr3 hp3) psnd)))).of_eq fun _ ↦ rfl
  let hchunkBits : ComputableInPolyTime enc2 idB
      (fun q : (BinaryDirCoverageInstance × ℕ) × ℕ ↦
        (List.range q.1.1.p).map fun t ↦ decide (t < overlapBits q.1.1 q.1.2 q.2)) :=
    hp2.build_bool_list (plt psnd (pfst.comp hoverlap))
  let hcondChunk := ComputableInPolyTime.ite hisFirst2 hchunkBits (pconst [])
  let hrowBits := (pfst.comp hm).build_flatMap_bool hcondChunk
  let hallBits := hN.build_flatMap_bool hrowBits
  exact MaxKCover.ComputableInPolyTime.mkMaxKCover
    (pmul hNumProbes hp) hN hallBits computableInPolyTime_binaryDirCoverage_budget
    (fun _ ↦ rfl) (fun _ ↦ rfl) incidenceBits_binaryDirCoverageToMaxKCover (fun _ ↦ rfl)

private lemma lt_finset_sup_iff {α : Type*} (S : Finset α) (f : α → ℕ) (t : ℕ) :
    (∃ i ∈ S, t < f i) ↔ t < S.sup f := by
  refine ⟨fun ⟨i, hi, hlt⟩ ↦ lt_of_lt_of_le hlt (Finset.le_sup hi), fun hlt ↦ ?_⟩
  by_cases hS : S.Nonempty
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup S hS f; exact ⟨i, hi, hmax ▸ hlt⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS] at hlt; simp at hlt

private lemma mul_add_lt_mul {q t L p : ℕ} (hq : q < L) (ht : t < p) : q * p + t < L * p :=
  calc q * p + t < q * p + p := Nat.add_lt_add_left ht _
    _ = (q + 1) * p := by rw [Nat.succ_mul]
    _ ≤ L * p := Nat.mul_le_mul_right p hq

private lemma mul_add_div_mod {q t p : ℕ} (ht : t < p) :
    (q * p + t) / p = q ∧ (q * p + t) % p = t :=
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) ht
  ⟨by rw [mul_comm q p, Nat.mul_add_div hp, Nat.div_eq_of_lt ht, Nat.add_zero],
   by rw [mul_comm q p, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]⟩

private lemma coverCard_binaryDirCoverageToMaxKCover (inst : BinaryDirCoverageInstance)
    (J : Finset ℕ) :
    (binaryDirCoverageToMaxKCover inst).coverCard J =
      ∑ q : Fin (firstProbes inst).length,
        inst.probeMaxOverlap (Finset.univ.filter fun i : Fin inst.N ↦ i.1 ∈ J)
          ((firstProbes inst)[q.1]'q.2) := by
  let L := (firstProbes inst).length
  let S : Finset (Fin inst.N) := Finset.univ.filter fun i ↦ i.1 ∈ J
  by_cases hp0 : inst.p = 0
  · have hempty : (binaryDirCoverageToMaxKCover inst).coverSet J = ∅ :=
      Finset.eq_empty_of_forall_notMem fun x _ ↦ by
        have hx := x.2; simp [binaryDirCoverageToMaxKCover, hp0] at hx
    rw [MaxKCoverInstance.coverCard_def, hempty, Finset.card_empty]
    symm; refine Finset.sum_eq_zero fun q _ ↦ Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ ↦ ?_)
    have hle : inst.overlapCount i ((firstProbes inst)[q.1]'q.2) ≤ inst.p :=
      (Finset.card_filter_le (Finset.univ : Finset (Fin inst.p)) _).trans_eq
        (Finset.card_fin inst.p)
    omega
  · let M : Fin L → ℕ := fun q ↦ inst.probeMaxOverlap S ((firstProbes inst)[q.1]'q.2)
    have hM_le : ∀ q : Fin L, M q ≤ inst.p := fun q ↦ Finset.sup_le fun i _ ↦
      (Finset.card_filter_le (Finset.univ : Finset (Fin inst.p)) _).trans_eq
        (Finset.card_fin inst.p)
    have hcard_sigma : Fintype.card (Σ q : Fin L, Fin (M q)) = ∑ q : Fin L, M q := by simp
    rw [MaxKCoverInstance.coverCard_def]
    change ((binaryDirCoverageToMaxKCover inst).coverSet J).card = ∑ q : Fin L, M q
    rw [← hcard_sigma]; symm
    refine Finset.card_bij
      (fun qt _ ↦ ⟨qt.1.1 * inst.p + qt.2.1,
        mul_add_lt_mul qt.1.2 (lt_of_lt_of_le qt.2.2 (hM_le qt.1))⟩)
      (fun qt _ ↦ ?_) (fun qt₁ _ qt₂ _ h ↦ ?_) (fun x hx ↦ ?_)
    · have ht_lt : qt.2.1 < inst.p := lt_of_lt_of_le qt.2.2 (hM_le qt.1)
      obtain ⟨hdiv, hmod⟩ := mul_add_div_mod (q := qt.1.1) ht_lt
      have hsup := qt.2.2
      dsimp only [M, BinaryDirCoverageInstance.probeMaxOverlap, S] at hsup
      rw [← lt_finset_sup_iff] at hsup
      rcases hsup with ⟨i, hiS, hlt⟩
      rw [MaxKCoverInstance.mem_coverSet_iff]
      refine ⟨i, (Finset.mem_filter.mp hiS).2,
        (mem_sets_binaryDirCoverageToMaxKCover inst i _).mpr ?_⟩
      have hq_eq : (⟨(qt.1.1 * inst.p + qt.2.1) / inst.p,
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq
            (mul_add_lt_mul qt.1.2 ht_lt) (Nat.mul_comm _ _))⟩ : Fin L) = qt.1 :=
        Fin.ext hdiv
      rw [hmod, congrArg (fun u : Fin L ↦ (firstProbes inst)[u.1]'u.2) hq_eq]
      exact hlt
    · have hval := Fin.mk.inj h
      obtain ⟨hd₁, _⟩ := mul_add_div_mod (q := qt₁.1.1) (lt_of_lt_of_le qt₁.2.2 (hM_le qt₁.1))
      obtain ⟨hd₂, _⟩ := mul_add_div_mod (q := qt₂.1.1) (lt_of_lt_of_le qt₂.2.2 (hM_le qt₂.1))
      have hq : qt₁.1 = qt₂.1 := Fin.ext (by
        have hd := congrArg (· / inst.p) hval; rwa [hd₁, hd₂] at hd)
      rcases qt₁ with ⟨q₁, t₁⟩; rcases qt₂ with ⟨q₂, t₂⟩
      dsimp only at hq hval; subst hq; congr 1; exact Fin.ext (by omega)
    · have hq : x.1 / inst.p < L :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.2 (Nat.mul_comm _ _))
      rw [MaxKCoverInstance.mem_coverSet_iff] at hx
      rcases hx with ⟨i, hiJ, hxi⟩
      have ht : x.1 % inst.p < M ⟨x.1 / inst.p, hq⟩ := by
        dsimp only [M, BinaryDirCoverageInstance.probeMaxOverlap, S]
        rw [← lt_finset_sup_iff]
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiJ⟩,
          (mem_sets_binaryDirCoverageToMaxKCover inst i x).mp hxi⟩
      refine ⟨⟨⟨x.1 / inst.p, hq⟩, ⟨x.1 % inst.p, ht⟩⟩, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp only; rw [mul_comm]; exact Nat.div_add_mod x.1 inst.p

noncomputable section GreedyAnalysis

/-- Exact objective identity between `inst` and `binaryDirCoverageToMaxKCover inst`. -/
theorem coverageOfNatFinset_eq_coverCard_div (inst : BinaryDirCoverageInstance) (J : Finset ℕ) :
    inst.coverageOfNatFinset J =
      ((binaryDirCoverageToMaxKCover inst).coverCard J : ℝ) / (inst.probeSet).card := by
  let S := Finset.univ.filter fun i : Fin inst.N ↦ i.1 ∈ J
  have hsum_real : (((binaryDirCoverageToMaxKCover inst).coverCard J : ℕ) : ℝ) =
      ∑ s ∈ inst.probeSet, dirSupport inst.dictVec S s := by
    rw [coverCard_binaryDirCoverageToMaxKCover, Nat.cast_sum]
    have hfin_sum : (∑ q : Fin (firstProbes inst).length,
          (inst.probeMaxOverlap S ((firstProbes inst)[q.1]'q.2) : ℝ)) =
        ((firstProbes inst).map fun r ↦ dirSupport inst.dictVec S (inst.probeVec r)).sum := by
      have hcongr : (∑ q : Fin (firstProbes inst).length,
            (inst.probeMaxOverlap S ((firstProbes inst)[q.1]'q.2) : ℝ)) =
          ∑ q : Fin ((firstProbes inst).map fun r ↦
            dirSupport inst.dictVec S (inst.probeVec r)).length,
            ((firstProbes inst).map fun r ↦ dirSupport inst.dictVec S (inst.probeVec r))[q.1] :=
        Finset.sum_bij (fun q _ ↦ ⟨q.1, by simp [q.2]⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun q _ ↦ ⟨⟨q.1, by simpa using q.2⟩, Finset.mem_univ _, rfl⟩)
          (fun q _ ↦ by simp [inst.dirSupport_probeVec])
      rw [hcongr, Fin.sum_univ_getElem]
    rw [hfin_sum, ← toFinset_map_probeVec_firstProbes,
      List.sum_toFinset _ (nodup_map_probeVec_firstProbes inst), List.map_map]
    rfl
  rw [BinaryDirCoverageInstance.coverageOfNatFinset_def,
    BinaryDirCoverageInstance.binaryCoverageObj_def, ← hsum_real, div_eq_inv_mul]

private lemma optVal_eq_opt_div (inst : BinaryDirCoverageInstance) :
    inst.optVal = ((binaryDirCoverageToMaxKCover inst).opt : ℝ) / (inst.probeSet).card := by
  let I := binaryDirCoverageToMaxKCover inst
  have hfeas_iff : ∀ J : Finset ℕ, I.IsFeasible J ↔ inst.IsFeasibleSubset J := fun J ↦ by
    rw [MaxKCoverInstance.isFeasible_iff,
      BinaryDirCoverageInstance.isFeasibleSubset_iff]
    rfl
  refine le_antisymm ((inst.optVal_le_iff _).mpr fun J hJ ↦ ?_) ?_
  · rw [coverageOfNatFinset_eq_coverCard_div]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (I.coverCard_le_opt ((hfeas_iff J).mpr hJ))) (Nat.cast_nonneg _)
  · obtain ⟨J, hJ, hcard⟩ := I.exists_isFeasible_coverCard_eq_opt
    rw [← hcard, ← coverageOfNatFinset_eq_coverCard_div]
    exact inst.coverageOfNatFinset_le_optVal ((hfeas_iff J).mp hJ)

private lemma isApprox_of_binaryDirCoverageToMaxKCover (inst : BinaryDirCoverageInstance)
    {c : ℝ} {J : Finset ℕ} (h : (binaryDirCoverageToMaxKCover inst).IsApprox c J) :
    inst.IsApprox c J := by
  rw [MaxKCoverInstance.isApprox_iff,
    MaxKCoverInstance.isFeasible_iff] at h
  rw [BinaryDirCoverageInstance.isApprox_iff,
    BinaryDirCoverageInstance.isFeasibleSubset_iff, optVal_eq_opt_div,
    coverageOfNatFinset_eq_coverCard_div]
  refine ⟨h.1, ?_⟩
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right h.2 (Nat.cast_nonneg _)

end GreedyAnalysis

/-- Deterministic lexicographic greedy algorithm for `BinaryDirCoverageInstance`. -/
def binaryGreedyCoverageSet (inst : BinaryDirCoverageInstance) : Finset ℕ :=
  greedyMaxKCover (binaryDirCoverageToMaxKCover inst)

lemma binaryGreedyCoverageSet_def (inst : BinaryDirCoverageInstance) :
    binaryGreedyCoverageSet inst =
      greedyMaxKCover (binaryDirCoverageToMaxKCover inst) := by rfl

/-- `binaryGreedyCoverageSet` runs in deterministic polynomial time. -/
theorem computableInPolyTime_binaryGreedyCoverageSet :
    ComputableInPolyTime encodeBinaryDirCoverage encodeFinsetNat
      binaryGreedyCoverageSet :=
  (computableInPolyTime_binaryDirCoverageToMaxKCover.comp
    computableInPolyTime_greedyMaxKCover).of_eq fun _ ↦ rfl

/-- Unconditional worst-case `(1 - Real.exp (-1))`-approximation guarantee for
`binaryGreedyCoverageSet`. -/
theorem isApprox_binaryGreedyCoverageSet (inst : BinaryDirCoverageInstance) :
    inst.IsApprox (1 - Real.exp (-1)) (binaryGreedyCoverageSet inst) :=
  isApprox_of_binaryDirCoverageToMaxKCover inst
    (isApprox_greedyMaxKCover (binaryDirCoverageToMaxKCover inst))

/-- Approximation optimality of the greedy scheme: `binaryGreedyCoverageSet` runs in deterministic
polynomial time and achieves `(1 - Real.exp (-1))`-approximation on every instance, while under
`¬ PEqNP`, no deterministic polynomial-time algorithm achieves a strictly better
worst-case approximation factor `1 - Real.exp (-1) + ε` (`0 < ε`). -/
theorem greedy_approximation_optimal_corollary :
    (ComputableInPolyTime encodeBinaryDirCoverage encodeFinsetNat
        binaryGreedyCoverageSet ∧
      ∀ inst : BinaryDirCoverageInstance,
        inst.IsApprox (1 - Real.exp (-1)) (binaryGreedyCoverageSet inst)) ∧
    (¬ PEqNP → ∀ {ε : ℝ}, 0 < ε →
      ¬ ∃ B : BinaryDirCoverageInstance → Finset ℕ,
        ComputableInPolyTime encodeBinaryDirCoverage encodeFinsetNat B ∧
          ∀ inst : BinaryDirCoverageInstance,
            inst.IsApprox (1 - Real.exp (-1) + ε) (B inst)) :=
  ⟨⟨computableInPolyTime_binaryGreedyCoverageSet, isApprox_binaryGreedyCoverageSet⟩,
    binaryDirCoverage_hardness_of_approx⟩

private lemma greedyMaxKCover_of_three (I : MaxKCoverInstance)
    (hm : I.m = 3) (hk : I.k = 2)
    (h0 : I.coverCard ∅ = 0)
    (h1 : I.coverCard {0} = 2) (h2 : I.coverCard {1} = 2) (h3 : I.coverCard {2} = 2)
    (h01 : I.coverCard {0, 1} = 3) (h02 : I.coverCard {0, 2} = 3) :
    greedyMaxKCover I = {0, 1} := by
  rcases I with ⟨n, m, sets, k⟩; dsimp only at hm hk; subst hm hk
  let J : MaxKCoverInstance := ⟨n, 3, sets, 2⟩
  have hgain0 : ∀ r : Fin 3, J.marginalGain ∅ r = 2 := fun r ↦ by
    have h := J.coverCard_insert_eq_add_marginalGain ∅ r
    rw [insert_empty_eq, h0, zero_add] at h
    fin_cases r <;> simpa [J, h1, h2, h3] using h.symm
  obtain ⟨i₀, _, _, hi₀_min, hstep0⟩ :=
    exists_greedyMaxKCoverStep_eq_insert J ∅ ⟨(0 : Fin 3), Finset.notMem_empty _⟩
  have hi₀ : i₀ = (0 : Fin 3) := Fin.ext (Nat.eq_zero_of_le_zero
    (hi₀_min (0 : Fin 3) (Finset.notMem_empty _) (by rw [hgain0, hgain0])))
  have hv0 : ((0 : Fin 3) : ℕ) = 0 := rfl
  have hv1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have hv2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  rw [hi₀, hv0, insert_empty_eq] at hstep0
  have hgain1 : J.marginalGain {0} (1 : Fin 3) = 1 := by
    have h := J.coverCard_insert_eq_add_marginalGain {0} (1 : Fin 3)
    rw [hv1, Finset.pair_comm 1 0, h1, h01] at h; omega
  have hgain2 : J.marginalGain {0} (2 : Fin 3) = 1 := by
    have h := J.coverCard_insert_eq_add_marginalGain {0} (2 : Fin 3)
    rw [hv2, Finset.pair_comm 2 0, h1, h02] at h; omega
  have hnot1 : (((1 : Fin 3) : ℕ) ∉ ({0} : Finset ℕ)) := by rw [hv1]; simp
  obtain ⟨i₁, hi₁_mem, _, hi₁_min, hstep1⟩ :=
    exists_greedyMaxKCoverStep_eq_insert J {0} ⟨(1 : Fin 3), hnot1⟩
  have hi₁ : i₁ = (1 : Fin 3) := by
    fin_cases i₁
    · simp at hi₁_mem
    · rfl
    · have hle : (2 : Fin 3) ≤ (1 : Fin 3) :=
        hi₁_min (1 : Fin 3) hnot1 (by rw [hgain1]; exact hgain2.symm)
      exact absurd hle (by decide)
  rw [hi₁, hv1, Finset.pair_comm 1 0] at hstep1
  rw [greedyMaxKCover_def]
  change (greedyMaxKCoverStep J)^[2] ∅ = {0, 1}
  rw [Function.iterate_succ_apply', Function.iterate_one, hstep0, hstep1]

/-- Concrete nontrivial binary directional coverage instance induced by
`triangleCoverInstance` on `EuclideanSpace ℝ (Fin 3)` with budget `2`. -/
def triangleBinaryDirCoverage : BinaryDirCoverageInstance :=
  maxKCoverToBinaryDirCoverage triangleCoverInstance

/-- Non-vacuity witness on `triangleBinaryDirCoverage`: genuine `{0, 1}` Euclidean vectors in
`EuclideanSpace ℝ (Fin 3)`, exact optimal value `1`, yes/no decision separation, and exact greedy
selection `{0, 1}` attaining `1`. -/
theorem triangleBinaryDirCoverage_witness :
    triangleBinaryDirCoverage.p = 3 ∧
      triangleBinaryDirCoverage.N = 3 ∧
      triangleBinaryDirCoverage.m = 3 ∧
      triangleBinaryDirCoverage.budget = 2 ∧
      (∀ i j, triangleBinaryDirCoverage.dictVec i j = 0 ∨
        triangleBinaryDirCoverage.dictVec i j = 1) ∧
      (∀ r j, triangleBinaryDirCoverage.probeVec r j = 0 ∨
        triangleBinaryDirCoverage.probeVec r j = 1) ∧
      triangleBinaryDirCoverage.optVal = 1 ∧
      (triangleBinaryDirCoverage, (1, 1)) ∈ binaryDirCoverageDecisionLanguage ∧
      (triangleBinaryDirCoverage, (4, 3)) ∉ binaryDirCoverageDecisionLanguage ∧
      binaryGreedyCoverageSet triangleBinaryDirCoverage = {0, 1} ∧
      triangleBinaryDirCoverage.coverageOfNatFinset
        (binaryGreedyCoverageSet triangleBinaryDirCoverage) = 1 ∧
      triangleBinaryDirCoverage.IsApprox (1 - Real.exp (-1))
        (binaryGreedyCoverageSet triangleBinaryDirCoverage) := by
  have hn3 : triangleCoverInstance.n = 3 := rfl
  have hopt : triangleBinaryDirCoverage.optVal = 1 := by
    rw [triangleBinaryDirCoverage, optVal_maxKCoverToBinaryDirCoverage,
      triangleCoverInstance_hasDistinctSets_and_opt.2, hn3]
    norm_num
  have hyes : (triangleBinaryDirCoverage, (1, 1)) ∈ binaryDirCoverageDecisionLanguage := by
    rw [mem_binaryDirCoverageDecisionLanguage_iff, hopt]; norm_num
  have hno : (triangleBinaryDirCoverage, (4, 3)) ∉ binaryDirCoverageDecisionLanguage := by
    rw [mem_binaryDirCoverageDecisionLanguage_iff, hopt]; norm_num
  have hgreedy : binaryGreedyCoverageSet triangleBinaryDirCoverage = {0, 1} := by
    have hfirst : firstProbes triangleBinaryDirCoverage =
        ([(0 : Fin 3), (1 : Fin 3), (2 : Fin 3)] : List (Fin 3)) := by
      change (List.finRange 3).filter
        (fun r : Fin 3 ↦ isFirstProbe triangleBinaryDirCoverage r.1) =
        [(0 : Fin 3), (1 : Fin 3), (2 : Fin 3)]
      decide
    rw [binaryGreedyCoverageSet_def]
    refine greedyMaxKCover_of_three _ rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (rw [coverCard_binaryDirCoverageToMaxKCover, hfirst]; decide)
  have hcov : triangleBinaryDirCoverage.coverageOfNatFinset
      (binaryGreedyCoverageSet triangleBinaryDirCoverage) = 1 := by
    rw [hgreedy, triangleBinaryDirCoverage, coverageOfNatFinset_maxKCoverToBinaryDirCoverage, hn3]
    have hcard : triangleCoverInstance.coverCard {0, 1} = 3 := by decide
    rw [hcard]; norm_num
  exact ⟨rfl, rfl, rfl, rfl, triangleBinaryDirCoverage.dictVec_mem_zero_one,
    triangleBinaryDirCoverage.probeVec_mem_zero_one, hopt, hyes, hno, hgreedy, hcov,
    isApprox_binaryGreedyCoverageSet triangleBinaryDirCoverage⟩

end Papers.arxiv_2606_14648
