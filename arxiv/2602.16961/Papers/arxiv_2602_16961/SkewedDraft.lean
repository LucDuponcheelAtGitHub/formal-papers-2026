module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Thomas, David Hidary, Arka Pal,
   "Greedy Multi-Path Block Verification for Faster Decoding in Speculative Sampling",
   arXiv:2602.16961 (v1), https://arxiv.org/abs/2602.16961. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Network.BipartiteCoupling
public import Papers.arxiv_2602_16961.Autoregressive

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Pi
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Path Selection Rules, Skewed Draft Distributions, and Feasibility

This module formalizes randomized path selection rules over multiple independently sampled
autoregressive draft blocks, the induced skewed draft distributions, their prefix marginals and
autoregressive conditional factorizations, and the bipartite-coupling characterization of
realizable skewed draft distributions in terms of subset and prefix-antichain submodular bounds.

## Main declarations

* `PathSelectionRule`, `skewedDraft`, `skewedDraft_one`: randomized selection across `K`
  candidate length-`L` draft paths, pointwise evaluation of the resulting skewed draft
  distribution, and reduction to the base autoregressive draft distribution when `K = 1`.
* `skewedPrefixMass`, `skewedBoundedMass`, `sum_skewedPrefixMass_succ`,
  `sum_skewedBoundedMass_antichain`: prefix marginal masses of a length-`L` path distribution,
  one-step marginal summation, and additive mass decomposition over prefix antichains.
* `uniformPMF`, `skewedConditionalModel`, `toReal_skewedConditionalModel_step`,
  `toReal_arDist_skewedConditionalModel_prefix`, `arDist_skewedConditionalModel`,
  `toReal_arDist_skewedConditionalModel_extendNonempty`: uniform fallback distribution,
  autoregressive next-token conditional distributions induced by a joint length-`L` path
  distribution, recovery of all prefix marginals and the full joint distribution, and conditional
  block-concatenation factorization.
* `IsRealizableSkewedDraft`, `isRealizableSkewedDraft_iff_subset`,
  `isRealizableSkewedDraft_iff_antichain`, `isRealizableSkewedDraft_self`: weighted Hall duality
  characterizing skewed draft distributions realizable from `K ≥ 1` independent draft paths via
  power-complement bounds over path subsets and prefix antichains.

## Source correspondence

Formalizes path selection rules, skewed draft distributions, induced autoregressive conditionals,
and skewed draft feasibility (together with its bipartite transport proof) from Thomas, Hidary, and
Pal, "Greedy Multi-Path Block Verification for Faster Decoding in Speculative Sampling"
(`arXiv:2602.16961v2`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_16961

open scoped BigOperators ENNReal

section PathSelectionAndSkewedDraft

/-- A randomized path selection rule mapping `K` candidate length-`L` draft paths to a
probability distribution over the `K` path indices. -/
abbrev PathSelectionRule (V : Type*) (L K : ℕ) := (Fin K → (Fin L → V)) → PMF (Fin K)

/-- The skewed draft distribution over length-`L` token sequences induced by sampling `K`
independent draft paths from `arDist q c L` and selecting one index via `Γ`. -/
noncomputable def skewedDraft {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L K : ℕ) (Γ : PathSelectionRule V L K) :
    PMF (Fin L → V) :=
  (iidPaths q c L K).bind (fun X ↦ (Γ X).map X)

/-- Definitional formula for `skewedDraft`. -/
theorem skewedDraft_def {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L K : ℕ) (Γ : PathSelectionRule V L K) :
    skewedDraft q c L K Γ = (iidPaths q c L K).bind (fun X ↦ (Γ X).map X) :=
  rfl

/-- Pointwise evaluation of `skewedDraft` in `ℝ≥0∞`. -/
@[simp, grind =]
theorem skewedDraft_apply {V : Type*} [Fintype V] [DecidableEq V]
    (q : List V → PMF V) (c : List V) (L K : ℕ) (Γ : PathSelectionRule V L K)
    (Q : Fin L → V) :
    skewedDraft q c L K Γ Q =
      ∑ X : Fin K → (Fin L → V),
        iidPaths q c L K X * ∑ k : Fin K, if X k = Q then Γ X k else 0 := by
  rw [skewedDraft_def, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  congr 1
  rw [PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : X k = Q
  · simp [hk]
  · simp [hk, Ne.symm hk]

/-- Real-valued pointwise probability of a path `Q` under `skewedDraft`. -/
theorem toReal_skewedDraft_apply {V : Type*} [Fintype V] [DecidableEq V]
    (q : List V → PMF V) (c : List V) (L K : ℕ) (Γ : PathSelectionRule V L K)
    (Q : Fin L → V) :
    (skewedDraft q c L K Γ Q).toReal =
      ∑ X : Fin K → (Fin L → V),
        (iidPaths q c L K X).toReal * ∑ k : Fin K, if X k = Q then (Γ X k).toReal else 0 := by
  rw [skewedDraft_apply]
  have hinner_top : ∀ X : Fin K → (Fin L → V),
      (∑ k : Fin K, if X k = Q then Γ X k else 0) ≠ ⊤ := by
    intro X
    refine ENNReal.sum_ne_top.mpr fun k _ ↦ ?_
    split_ifs
    · exact PMF.apply_ne_top (Γ X) k
    · exact ENNReal.zero_ne_top
  rw [ENNReal.toReal_sum fun X _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top (iidPaths q c L K) X) (hinner_top X)]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun k _ ↦ by
    split_ifs
    · exact PMF.apply_ne_top (Γ X) k
    · exact ENNReal.zero_ne_top]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

/-- For a single candidate draft path (`K = 1`), any path selection rule induces `arDist q c L`. -/
theorem skewedDraft_one {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L : ℕ) (Γ : PathSelectionRule V L 1) :
    skewedDraft q c L 1 Γ = arDist q c L := by
  classical
  ext Q
  rw [skewedDraft_apply]
  have hinner : ∀ X : Fin 1 → (Fin L → V),
      (∑ k : Fin 1, if X k = Q then Γ X k else 0) = if X 0 = Q then 1 else 0 := by
    intro X
    rw [Fin.sum_univ_one]
    have hsum1 : Γ X 0 = 1 := by
      have htot : (∑ k : Fin 1, Γ X k) = 1 :=
        (tsum_fintype fun k ↦ Γ X k).symm.trans (Γ X).tsum_coe
      rwa [Fin.sum_univ_one] at htot
    rw [hsum1]
  simp_rw [hinner, iidPaths_apply, Fin.prod_univ_one]
  let e : (Fin 1 → (Fin L → V)) ≃ (Fin L → V) := Equiv.funUnique (Fin 1) (Fin L → V)
  have hsum :
      (∑ X : Fin 1 → (Fin L → V), arDist q c L (X 0) * if X 0 = Q then 1 else 0) =
        ∑ P : Fin L → V, arDist q c L P * if P = Q then 1 else 0 :=
    Fintype.sum_equiv e
      (fun X ↦ arDist q c L (X 0) * if X 0 = Q then 1 else 0)
      (fun P ↦ arDist q c L P * if P = Q then 1 else 0)
      (fun _ ↦ rfl)
  rw [hsum]
  simp

end PathSelectionAndSkewedDraft

section SkewedPrefixMarginalsAndConditionals

/-- Prefix marginal probability of `a : Fin i → V` (`i ≤ L`) under a distribution
`r : PMF (Fin L → V)`. -/
noncomputable def skewedPrefixMass {V : Type*} [Fintype V] {L : ℕ}
    (r : PMF (Fin L → V)) {i : ℕ} (hi : i ≤ L) (a : Fin i → V) : ℝ :=
  let _ := Classical.decEq V
  ∑ Q : Fin L → V with (∀ j : Fin i, Q ⟨j.1, Nat.lt_of_lt_of_le j.2 hi⟩ = a j),
    (r Q).toReal

/-- Definitional formula for `skewedPrefixMass`. -/
theorem skewedPrefixMass_def {V : Type*} [Fintype V] {L : ℕ}
    (r : PMF (Fin L → V)) {i : ℕ} (hi : i ≤ L) (a : Fin i → V) :
    skewedPrefixMass r hi a =
      let _ := Classical.decEq V
      ∑ Q : Fin L → V with (∀ j : Fin i, Q ⟨j.1, Nat.lt_of_lt_of_le j.2 hi⟩ = a j),
        (r Q).toReal :=
  rfl

/-- Evaluation of `skewedPrefixMass` using an ambient `[DecidableEq V]` instance. -/
theorem skewedPrefixMass_apply {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (r : PMF (Fin L → V)) {i : ℕ} (hi : i ≤ L) (a : Fin i → V) :
    skewedPrefixMass r hi a =
      ∑ Q : Fin L → V with (∀ j : Fin i, Q ⟨j.1, Nat.lt_of_lt_of_le j.2 hi⟩ = a j),
        (r Q).toReal := by
  rw [skewedPrefixMass_def]
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  split_ifs <;> rfl

/-- Congruence of `skewedPrefixMass` across equal prefix lengths and pointwise-equal tuples. -/
theorem skewedPrefixMass_congr {V : Type*} [Fintype V] {L i i' : ℕ}
    (r : PMF (Fin L → V)) (hi : i ≤ L) (hi' : i' ≤ L)
    (a : Fin i → V) (a' : Fin i' → V)
    (hlen : i = i') (hval : ∀ j : Fin i, a j = a' ⟨j.1, Nat.lt_of_lt_of_eq j.2 hlen⟩) :
    skewedPrefixMass r hi a = skewedPrefixMass r hi' a' := by
  subst hlen
  have ha : a = a' := funext hval
  subst ha
  rfl

/-- Every prefix marginal mass `skewedPrefixMass r hi a` is nonnegative. -/
theorem skewedPrefixMass_nonneg {V : Type*} [Fintype V] {L : ℕ}
    (r : PMF (Fin L → V)) {i : ℕ} (hi : i ≤ L) (a : Fin i → V) :
    0 ≤ skewedPrefixMass r hi a := by
  classical
  rw [skewedPrefixMass_apply]
  exact Finset.sum_nonneg fun Q _ ↦ ENNReal.toReal_nonneg

/-- The empty prefix marginal mass under any distribution `r : PMF (Fin L → V)` is `1`. -/
@[simp]
theorem skewedPrefixMass_zero {V : Type*} [Fintype V] {L : ℕ}
    (r : PMF (Fin L → V)) :
    skewedPrefixMass r (Nat.zero_le L) Fin.elim0 = 1 := by
  classical
  rw [skewedPrefixMass_apply]
  have hfilt : (Finset.univ.filter fun Q : Fin L → V ↦
      ∀ j : Fin 0, Q ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.zero_le L)⟩ = Fin.elim0 j) =
      Finset.univ := by
    ext Q
    simp
  rw [hfilt, PMF.sum_toReal_eq_one]

/-- The full-length prefix marginal mass at `Q : Fin L → V` equals `(r Q).toReal`. -/
@[simp]
theorem skewedPrefixMass_last {V : Type*} [Fintype V] {L : ℕ}
    (r : PMF (Fin L → V)) (Q : Fin L → V) :
    skewedPrefixMass r le_rfl Q = (r Q).toReal := by
  classical
  rw [skewedPrefixMass_apply]
  have hfilt : (Finset.univ.filter fun P : Fin L → V ↦
      ∀ j : Fin L, P ⟨j.1, Nat.lt_of_lt_of_le j.2 le_rfl⟩ = Q j) = {Q} := by
    ext P
    simp [funext_iff]
  rw [hfilt, Finset.sum_singleton]

/-- Marginalizing `skewedPrefixMass` over the `(i + 1)`-st token recovers the length-`i` prefix
marginal mass. -/
theorem sum_skewedPrefixMass_succ {V : Type*} [Fintype V] {L i : ℕ}
    (r : PMF (Fin L → V)) (hlt : i < L) (a : Fin i → V) :
    (∑ x : V, skewedPrefixMass r hlt (Fin.snoc a x)) =
      skewedPrefixMass r (Nat.le_of_lt hlt) a := by
  classical
  simp_rw [skewedPrefixMass_apply, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  have hpred : ∀ x : V,
      (∀ j : Fin (i + 1),
        Q ⟨j.1, Nat.lt_of_lt_of_le j.2 hlt⟩ = Fin.snoc (α := fun _ ↦ V) a x j) ↔
        (∀ k : Fin i, Q ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_of_lt hlt)⟩ = a k) ∧
          x = Q ⟨i, hlt⟩ := by
    intro x
    constructor
    · intro h
      refine ⟨fun k ↦ ?_, ?_⟩
      · have hk := h k.castSucc
        simpa [Fin.snoc_castSucc] using hk
      · have hlast := h (Fin.last i)
        simpa [Fin.snoc_last] using hlast.symm
    · rintro ⟨hk, rfl⟩ j
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · simp [Fin.snoc_last]
      · simpa [Fin.snoc_castSucc] using hk k
  by_cases ha : ∀ k : Fin i, Q ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_of_lt hlt)⟩ = a k
  · simp [hpred, ha]
  · simp [hpred, ha]

/-- Prefix marginal mass of a bounded sequence `u : BoundedSeq V L` under `r : PMF (Fin L → V)`. -/
noncomputable def skewedBoundedMass {V : Type*} [Fintype V] {L : ℕ}
    (r : PMF (Fin L → V)) (u : BoundedSeq V L) : ℝ :=
  skewedPrefixMass r (Fin.is_le u.1) u.2

/-- Definitional formula for `skewedBoundedMass`. -/
theorem skewedBoundedMass_def {V : Type*} [Fintype V] {L : ℕ}
    (r : PMF (Fin L → V)) (u : BoundedSeq V L) :
    skewedBoundedMass r u = skewedPrefixMass r (Fin.is_le u.1) u.2 :=
  rfl

/-- Pointwise evaluation of `skewedBoundedMass`. -/
@[simp, grind =]
theorem skewedBoundedMass_apply {V : Type*} [Fintype V] {L : ℕ}
    (r : PMF (Fin L → V)) (u : BoundedSeq V L) :
    skewedBoundedMass r u = skewedPrefixMass r (Fin.is_le u.1) u.2 :=
  rfl

/-- Expressing `skewedBoundedMass r u` as the `r`-mass of full length-`L` paths extending `u`. -/
theorem skewedBoundedMass_eq_sum_isPrefix {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (r : PMF (Fin L → V)) (u : BoundedSeq V L) :
    skewedBoundedMass r u =
      ∑ Q : Fin L → V with IsPrefix u (pathPrefix Q (Fin.last L)), (r Q).toReal := by
  rw [skewedBoundedMass_apply, skewedPrefixMass_apply]
  congr 1
  ext Q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isPrefix_iff_le,
    le_pathPrefix_last_iff]
  exact forall_congr' fun j ↦ eq_comm

/-- For any prefix antichain `T : Finset (BoundedSeq V L)`, summing `skewedBoundedMass r` over
`T` equals the total `r`-mass of length-`L` paths having a prefix in `T`. -/
theorem sum_skewedBoundedMass_antichain {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (r : PMF (Fin L → V)) {T : Finset (BoundedSeq V L)} (hT : IsPrefixAntichain T) :
    (∑ u ∈ T, skewedBoundedMass r u) =
      ∑ Q : Fin L → V with (∃ u ∈ T, IsPrefix u (pathPrefix Q (Fin.last L))),
        (r Q).toReal := by
  let fiber : BoundedSeq V L → Finset (Fin L → V) :=
    fun u ↦ Finset.univ.filter (fun Q : Fin L → V ↦ IsPrefix u (pathPrefix Q (Fin.last L)))
  have hunion :
      (Finset.univ.filter fun Q : Fin L → V ↦ ∃ u ∈ T, IsPrefix u (pathPrefix Q (Fin.last L))) =
        T.biUnion fiber := by
    ext Q
    simp [fiber]
  have hdisj : (T : Set (BoundedSeq V L)).PairwiseDisjoint fiber := by
    intro u₁ hu₁ u₂ hu₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro Q hQ₁ hQ₂
    have hp₁ : u₁ ≤ pathPrefix Q (Fin.last L) := (Finset.mem_filter.mp hQ₁).2
    have hp₂ : u₂ ≤ pathPrefix Q (Fin.last L) := (Finset.mem_filter.mp hQ₂).2
    exact hne (eq_of_isPrefix_of_isPrefix hT hu₁ hu₂ hp₁ hp₂)
  rw [hunion, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  exact skewedBoundedMass_eq_sum_isPrefix r u

/-- The uniform probability mass function on a nonempty finite type `V`. -/
noncomputable def uniformPMF (V : Type*) [Fintype V] [Nonempty V] : PMF V :=
  PMF.ofFintype (fun _ : V ↦ (Fintype.card V : ℝ≥0∞)⁻¹)
    (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)])

/-- Definitional formula for `uniformPMF`. -/
theorem uniformPMF_def (V : Type*) [Fintype V] [Nonempty V] :
    uniformPMF V =
      PMF.ofFintype (fun _ : V ↦ (Fintype.card V : ℝ≥0∞)⁻¹)
        (by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
              (ENNReal.natCast_ne_top _)]) :=
  rfl

/-- Pointwise evaluation of `uniformPMF`. -/
@[simp, grind =]
theorem uniformPMF_apply (V : Type*) [Fintype V] [Nonempty V] (x : V) :
    uniformPMF V x = (Fintype.card V : ℝ≥0∞)⁻¹ :=
  rfl

/-- Autoregressive next-token conditional distribution induced by a joint length-`L` path
distribution `r : PMF (Fin L → V)`. -/
noncomputable def skewedConditionalModel {V : Type*} [Fintype V] [Nonempty V]
    (L : ℕ) (r : PMF (Fin L → V)) : List V → PMF V :=
  fun h : List V ↦
    if hlt : h.length < L then
      let a : Fin h.length → V := fun j ↦ h[j.1]
      if hpos : 0 < skewedPrefixMass r hlt.le a then
        PMF.ofFintype
          (fun x : V ↦ ENNReal.ofReal (skewedPrefixMass r hlt (Fin.snoc a x) /
            skewedPrefixMass r hlt.le a))
          (by
            rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
                div_nonneg (skewedPrefixMass_nonneg r hlt (Fin.snoc a x)) hpos.le,
              ← Finset.sum_div, sum_skewedPrefixMass_succ r hlt a, div_self hpos.ne',
              ENNReal.ofReal_one])
      else
        uniformPMF V
    else
      uniformPMF V

/-- Definitional formula for `skewedConditionalModel`. -/
theorem skewedConditionalModel_def {V : Type*} [Fintype V] [Nonempty V]
    (L : ℕ) (r : PMF (Fin L → V)) :
    skewedConditionalModel L r =
      fun h : List V ↦
        if hlt : h.length < L then
          let a : Fin h.length → V := fun j ↦ h[j.1]
          if hpos : 0 < skewedPrefixMass r hlt.le a then
            PMF.ofFintype
              (fun x : V ↦ ENNReal.ofReal (skewedPrefixMass r hlt (Fin.snoc a x) /
                skewedPrefixMass r hlt.le a))
              (by
                rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
                    div_nonneg (skewedPrefixMass_nonneg r hlt (Fin.snoc a x)) hpos.le,
                  ← Finset.sum_div, sum_skewedPrefixMass_succ r hlt a, div_self hpos.ne',
                  ENNReal.ofReal_one])
          else
            uniformPMF V
        else
          uniformPMF V :=
  rfl

/-- Pointwise value of `skewedConditionalModel` when the prefix `h` has length `< L` and strictly
positive marginal mass under `r`. -/
@[simp, grind =]
theorem skewedConditionalModel_apply_of_pos {V : Type*} [Fintype V] [Nonempty V]
    (L : ℕ) (r : PMF (Fin L → V)) {h : List V} (hlt : h.length < L)
    (hpos : 0 < skewedPrefixMass r hlt.le (fun j : Fin h.length ↦ h[j.1])) (x : V) :
    skewedConditionalModel L r h x =
      ENNReal.ofReal
        (skewedPrefixMass r hlt (Fin.snoc (fun j : Fin h.length ↦ h[j.1]) x) /
          skewedPrefixMass r hlt.le (fun j : Fin h.length ↦ h[j.1])) := by
  rw [skewedConditionalModel_def]
  dsimp only
  rw [dite_eq_left hlt, dite_eq_left hpos]
  rfl

/-- `skewedConditionalModel` defaults to `uniformPMF V` when the prefix `h` has zero marginal
mass under `r`. -/
@[simp]
theorem skewedConditionalModel_apply_of_not_pos {V : Type*} [Fintype V] [Nonempty V]
    (L : ℕ) (r : PMF (Fin L → V)) {h : List V} (hlt : h.length < L)
    (hnonpos : ¬ 0 < skewedPrefixMass r hlt.le (fun j : Fin h.length ↦ h[j.1])) :
    skewedConditionalModel L r h = uniformPMF V := by
  rw [skewedConditionalModel_def]
  dsimp only
  rw [dite_eq_left hlt, dite_eq_right hnonpos]

/-- `skewedConditionalModel` defaults to `uniformPMF V` once the context length reaches or
exceeds `L`. -/
@[simp, grind =]
theorem skewedConditionalModel_apply_of_not_lt {V : Type*} [Fintype V] [Nonempty V]
    (L : ℕ) (r : PMF (Fin L → V)) {h : List V} (hle : L ≤ h.length) :
    skewedConditionalModel L r h = uniformPMF V := by
  rw [skewedConditionalModel_def]
  dsimp only
  exact dite_eq_right (Nat.not_lt_of_ge hle)

/-- Single-step conditional probability ratio formula for `skewedConditionalModel` on a prefix
`a : Fin i → V` with positive marginal mass. -/
theorem toReal_skewedConditionalModel_step {V : Type*} [Fintype V] [Nonempty V]
    {L i : ℕ} (r : PMF (Fin L → V)) (hlt : i < L) (a : Fin i → V)
    (hpos : 0 < skewedPrefixMass r hlt.le a) (x : V) :
    (skewedConditionalModel L r (List.ofFn a) x).toReal =
      skewedPrefixMass r hlt (Fin.snoc a x) / skewedPrefixMass r hlt.le a := by
  set h : List V := List.ofFn a
  have hlen : h.length = i := List.length_ofFn
  have hlt' : h.length < L := hlen ▸ hlt
  let a' : Fin h.length → V := fun j ↦ h[j.1]
  have hdenom_eq : skewedPrefixMass r hlt'.le a' = skewedPrefixMass r hlt.le a := by
    refine skewedPrefixMass_congr r hlt'.le hlt.le a' a hlen fun j ↦ ?_
    simp [a', h]
  have hpos' : 0 < skewedPrefixMass r hlt'.le a' := hdenom_eq.symm ▸ hpos
  have hlen_succ : h.length + 1 = i + 1 := congrArg Nat.succ hlen
  have hnum_eq :
      skewedPrefixMass r hlt' (Fin.snoc a' x) = skewedPrefixMass r hlt (Fin.snoc a x) := by
    refine skewedPrefixMass_congr r hlt' hlt (Fin.snoc a' x) (Fin.snoc a x) hlen_succ fun j ↦ ?_
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · have hidx : (⟨(Fin.last h.length).1, Nat.lt_of_lt_of_eq (Fin.last h.length).2 hlen_succ⟩ :
          Fin (i + 1)) = Fin.last i := Fin.ext (by simp [hlen])
      rw [Fin.snoc_last, hidx, Fin.snoc_last]
    · have hidx : (⟨k.castSucc.1, Nat.lt_of_lt_of_eq k.castSucc.2 hlen_succ⟩ : Fin (i + 1)) =
          Fin.castSucc ⟨k.1, Nat.lt_of_lt_of_eq k.2 hlen⟩ := rfl
      rw [Fin.snoc_castSucc, hidx, Fin.snoc_castSucc]
      simp [a', h]
  rw [skewedConditionalModel_apply_of_pos L r hlt' hpos' x, hnum_eq, hdenom_eq]
  exact ENNReal.toReal_ofReal (div_nonneg (skewedPrefixMass_nonneg r hlt (Fin.snoc a x)) hpos.le)

/-- Multiplicative suffix factorization for `arDist (skewedConditionalModel L r)` across
`Fin.append b z`. -/
theorem toReal_arDist_skewedConditionalModel_append {V : Type*} [Fintype V] [Nonempty V]
    {L k m : ℕ} (r : PMF (Fin L → V)) (hkm : k + m ≤ L) (b : Fin k → V) (z : Fin m → V) :
    skewedPrefixMass r hkm (Fin.append b z) =
      skewedPrefixMass r (Nat.le_trans (Nat.le_add_right k m) hkm) b *
        (arDist (skewedConditionalModel L r) (List.ofFn b) m z).toReal := by
  induction m with
  | zero =>
      have hz : z = Fin.elim0 := Subsingleton.elim z Fin.elim0
      subst hz
      rw [arDist_zero, PMF.pure_apply, ite_eq_left rfl, ENNReal.toReal_one, mul_one]
      refine skewedPrefixMass_congr r hkm (Nat.le_trans (Nat.le_add_right k 0) hkm)
        (Fin.append b Fin.elim0) b (Nat.add_zero k) fun j ↦ ?_
      have hj :
          Fin.append b Fin.elim0 j =
            Fin.append b Fin.elim0
              (Fin.castAdd 0 ⟨j.1, Nat.lt_of_lt_of_eq j.2 (Nat.add_zero k)⟩) :=
        congrArg (Fin.append b Fin.elim0) (Fin.ext rfl)
      rw [hj, Fin.append_left]
  | succ m ih =>
      have hz : z = Fin.snoc (Fin.init z) (z (Fin.last m)) := (Fin.snoc_init_self z).symm
      rw [hz, arDist_snoc, ENNReal.toReal_mul, ← mul_assoc]
      have hkm' : k + m ≤ L := Nat.le_of_lt hkm
      have hlt : k + m < L := hkm
      have hih := ih hkm' (Fin.init z)
      have hih' :
          skewedPrefixMass r hkm' (Fin.append b (Fin.init z)) =
            skewedPrefixMass r (Nat.le_trans (Nat.le_add_right k (m + 1)) hkm) b *
              (arDist (skewedConditionalModel L r) (List.ofFn b) m (Fin.init z)).toReal := by
        simpa using hih
      rw [← hih']
      have hlist :
          List.ofFn b ++ List.ofFn (Fin.init z) = List.ofFn (Fin.append b (Fin.init z)) := by
        refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
        simp only [List.length_append, List.length_ofFn] at hj₁
        simp only [List.getElem_append, List.length_ofFn, List.getElem_ofFn]
        split_ifs with hj
        · have hidx : (⟨j, hj₁⟩ : Fin (k + m)) = Fin.castAdd m ⟨j, hj⟩ := Fin.ext rfl
          rw [hidx, Fin.append_left]
        · have hidx : (⟨j, hj₁⟩ : Fin (k + m)) = Fin.natAdd k ⟨j - k, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx, Fin.append_right]
      rw [hlist]
      have hassoc : k + (m + 1) = (k + m) + 1 := (Nat.add_assoc k m 1).symm
      have happend :
          skewedPrefixMass r hkm (Fin.append b (Fin.snoc (Fin.init z) (z (Fin.last m)))) =
            skewedPrefixMass r hlt (Fin.snoc (Fin.append b (Fin.init z)) (z (Fin.last m))) := by
        refine skewedPrefixMass_congr r hkm hlt _ _ hassoc fun j ↦ ?_
        have hsnoc := congrFun (Fin.append_snoc b (Fin.init z) (z (Fin.last m)))
          ⟨j.1, Nat.lt_of_lt_of_eq j.2 hassoc⟩
        simpa using hsnoc
      rw [happend]
      by_cases hpos : 0 < skewedPrefixMass r hkm' (Fin.append b (Fin.init z))
      · rw [toReal_skewedConditionalModel_step r hlt (Fin.append b (Fin.init z)) hpos
          (z (Fin.last m)), mul_div_cancel₀ _ hpos.ne']
      · have hzero : skewedPrefixMass r hkm' (Fin.append b (Fin.init z)) = 0 :=
          le_antisymm (not_lt.mp hpos)
            (skewedPrefixMass_nonneg r hkm' (Fin.append b (Fin.init z)))
        have hsum0 :
            (∑ x : V, skewedPrefixMass r hlt (Fin.snoc (Fin.append b (Fin.init z)) x)) = 0 := by
          rw [sum_skewedPrefixMass_succ r hlt (Fin.append b (Fin.init z)), hzero]
        have hterm0 :
            skewedPrefixMass r hlt (Fin.snoc (Fin.append b (Fin.init z)) (z (Fin.last m))) = 0 :=
          Finset.sum_eq_zero_iff_of_nonneg
            (fun x _ ↦ skewedPrefixMass_nonneg r hlt (Fin.snoc (Fin.append b (Fin.init z)) x))
            |>.mp hsum0 (z (Fin.last m)) (Finset.mem_univ _)
        rw [hzero, zero_mul, hterm0]

/-- Conditional suffix ratio formula for `arDist (skewedConditionalModel L r)` across
`Fin.append b z` when the prefix `b` has positive marginal mass under `r`. -/
theorem toReal_arDist_skewedConditionalModel_append_div {V : Type*} [Fintype V] [Nonempty V]
    {L k m : ℕ} (r : PMF (Fin L → V)) (hkm : k + m ≤ L) (b : Fin k → V) (z : Fin m → V)
    (hpos : 0 < skewedPrefixMass r (Nat.le_trans (Nat.le_add_right k m) hkm) b) :
    (arDist (skewedConditionalModel L r) (List.ofFn b) m z).toReal =
      skewedPrefixMass r hkm (Fin.append b z) /
        skewedPrefixMass r (Nat.le_trans (Nat.le_add_right k m) hkm) b := by
  rw [toReal_arDist_skewedConditionalModel_append r hkm b z, mul_comm,
    mul_div_cancel_right₀ _ hpos.ne']

/-- Every prefix marginal of `arDist (skewedConditionalModel L r) []` up to length `L` recovers
`skewedPrefixMass r`. -/
theorem toReal_arDist_skewedConditionalModel_prefix {V : Type*} [Fintype V] [Nonempty V]
    {L i : ℕ} (r : PMF (Fin L → V)) (hi : i ≤ L) (a : Fin i → V) :
    (arDist (skewedConditionalModel L r) [] i a).toReal = skewedPrefixMass r hi a := by
  have hi0 : 0 + i ≤ L := by omega
  have happ := toReal_arDist_skewedConditionalModel_append r hi0 (Fin.elim0 : Fin 0 → V) a
  have h0 : skewedPrefixMass r (Nat.le_trans (Nat.le_add_right 0 i) hi0)
      (Fin.elim0 : Fin 0 → V) = 1 :=
    skewedPrefixMass_zero r
  have ha : skewedPrefixMass r hi0 (Fin.append (Fin.elim0 : Fin 0 → V) a) =
      skewedPrefixMass r hi a := by
    refine skewedPrefixMass_congr r hi0 hi _ a (Nat.zero_add i) fun j ↦ ?_
    have hj :
        Fin.append (Fin.elim0 : Fin 0 → V) a j =
          Fin.append (Fin.elim0 : Fin 0 → V) a
            (Fin.natAdd 0 ⟨j.1, Nat.lt_of_lt_of_eq j.2 (Nat.zero_add i)⟩) :=
      congrArg (Fin.append (Fin.elim0 : Fin 0 → V) a) (Fin.ext (by simp))
    rw [hj, Fin.append_right]
  rw [h0, one_mul, List.ofFn_zero, ha] at happ
  exact happ.symm

private lemma ennreal_eq_of_toReal_eq {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (h : a.toReal = b.toReal) : a = b := by
  rcases (ENNReal.toReal_eq_toReal_iff a b).mp h with rfl | ⟨_, rfl⟩ | ⟨rfl, _⟩
  · rfl
  · exact absurd rfl hb
  · exact absurd rfl ha

/-- Running `arDist` on `skewedConditionalModel L r` from the empty context for `L` steps
reconstructs `r` identically. -/
theorem arDist_skewedConditionalModel {V : Type*} [Fintype V] [Nonempty V]
    (L : ℕ) (r : PMF (Fin L → V)) :
    arDist (skewedConditionalModel L r) [] L = r := by
  ext Q
  refine ennreal_eq_of_toReal_eq (PMF.apply_ne_top _ Q) (PMF.apply_ne_top r Q) ?_
  rw [toReal_arDist_skewedConditionalModel_prefix r le_rfl Q, skewedPrefixMass_last]

/-- Conditional block-concatenation factorization of `r : PMF (Fin (L + 1) → V)` along a
nonempty prefix `u : NonemptySeq V L` and suffix `z : Fin (L - u.1.1) → V`. -/
theorem toReal_arDist_skewedConditionalModel_extendNonempty
    {V : Type*} [Fintype V] [Nonempty V] {L : ℕ}
    (r : PMF (Fin (L + 1) → V)) (u : NonemptySeq V L) (z : Fin (L - u.1.1) → V) :
    (r (extendNonempty u z)).toReal =
      skewedPrefixMass r (Nat.succ_le_succ (Fin.is_le u.1)) u.2 *
        (arDist (skewedConditionalModel (L + 1) r) (List.ofFn u.2) (L - u.1.1) z).toReal := by
  have hfull : (r (extendNonempty u z)).toReal =
      (arDist (skewedConditionalModel (L + 1) r) [] (L + 1) (extendNonempty u z)).toReal := by
    rw [arDist_skewedConditionalModel (L + 1) r]
  rw [hfull, toReal_arDist_extendNonempty, List.nil_append,
    toReal_arDist_skewedConditionalModel_prefix r (Nat.succ_le_succ (Fin.is_le u.1)) u.2]

/-- Conditional ratio formula for a suffix `z` given a positive-probability nonempty prefix
`u : NonemptySeq V L`. -/
theorem toReal_arDist_skewedConditionalModel_extendNonempty_div
    {V : Type*} [Fintype V] [Nonempty V] {L : ℕ}
    (r : PMF (Fin (L + 1) → V)) (u : NonemptySeq V L) (z : Fin (L - u.1.1) → V)
    (hpos : 0 < skewedPrefixMass r (Nat.succ_le_succ (Fin.is_le u.1)) u.2) :
    (arDist (skewedConditionalModel (L + 1) r) (List.ofFn u.2) (L - u.1.1) z).toReal =
      (r (extendNonempty u z)).toReal /
        skewedPrefixMass r (Nat.succ_le_succ (Fin.is_le u.1)) u.2 := by
  rw [toReal_arDist_skewedConditionalModel_extendNonempty r u z, mul_comm,
    mul_div_cancel_right₀ _ hpos.ne']

end SkewedPrefixMarginalsAndConditionals

section SkewedDraftFeasibility

/-- A distribution `r : PMF (Fin L → V)` is a *realizable skewed draft* for base draft model `q`,
context `c`, and path count `K` if there exists a path selection rule `Γ` inducing `r`. -/
def IsRealizableSkewedDraft {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L K : ℕ) (r : PMF (Fin L → V)) : Prop :=
  ∃ Γ : PathSelectionRule V L K, skewedDraft q c L K Γ = r

/-- Definitional unfolding of `IsRealizableSkewedDraft`. -/
theorem isRealizableSkewedDraft_def {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L K : ℕ) (r : PMF (Fin L → V)) :
    IsRealizableSkewedDraft q c L K r =
      (∃ Γ : PathSelectionRule V L K, skewedDraft q c L K Γ = r) :=
  rfl

/-- Logical equivalence unfolding `IsRealizableSkewedDraft`. -/
@[simp, grind =]
theorem isRealizableSkewedDraft_iff {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L K : ℕ) (r : PMF (Fin L → V)) :
    IsRealizableSkewedDraft q c L K r ↔
      ∃ Γ : PathSelectionRule V L K, skewedDraft q c L K Γ = r :=
  Iff.rfl

private lemma sum_multiplicity_filter_eq {V : Type*} [DecidableEq V]
    {L K : ℕ} (X : Fin K → (Fin L → V)) (fQ : (Fin L → V) → ℝ) (Q : Fin L → V) :
    (∑ k : Fin K,
      if X k = Q then
        fQ (X k) / ((Finset.univ.filter fun k' : Fin K ↦ X k' = X k).card : ℝ)
      else 0) =
      if ∃ k : Fin K, X k = Q then fQ Q else 0 := by
  let S : Finset (Fin K) := Finset.univ.filter fun k : Fin K ↦ X k = Q
  have hterm : ∀ k : Fin K,
      (if X k = Q then
        fQ (X k) / ((Finset.univ.filter fun k' : Fin K ↦ X k' = X k).card : ℝ)
      else 0) = if k ∈ S then fQ Q / (S.card : ℝ) else 0 := by
    intro k
    split_ifs with hk hkS hkS
    · have hS_eq : (Finset.univ.filter fun k' : Fin K ↦ X k' = X k) = S := by
        ext k'
        simp [S, hk]
      rw [hS_eq, hk]
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩) hkS
    · exact absurd (Finset.mem_filter.mp hkS).2 hk
    · rfl
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  split_ifs with hex
  · obtain ⟨k₀, hk₀⟩ := hex
    have hk₀S : k₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀⟩
    have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨k₀, hk₀S⟩).ne'
    exact mul_div_cancel₀ _ hcard
  · have hS0 : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      exact hex ⟨k, (Finset.mem_filter.mp hk).2⟩
    rw [hS0, Finset.card_empty, Nat.cast_zero, zero_mul]

/-- **Skewed draft feasibility over path subsets.** For `K ≥ 1`, a distribution
`r : PMF (Fin L → V)` is realizable as a skewed draft distribution from `K` i.i.d. draws of
`arDist q c L` if and only if every subset `S ⊆ Fin L → V` satisfies
`∑ Q ∈ S, (r Q).toReal ≤ 1 - (1 - ∑ Q ∈ S, (arDist q c L Q).toReal) ^ K`. -/
theorem isRealizableSkewedDraft_iff_subset {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (r : PMF (Fin L → V)) :
    IsRealizableSkewedDraft q c L K r ↔
      ∀ S : Finset (Fin L → V),
        ∑ Q ∈ S, (r Q).toReal ≤ 1 - (1 - ∑ Q ∈ S, (arDist q c L Q).toReal) ^ K := by
  classical
  let R : (Fin L → V) → (Fin K → (Fin L → V)) → Prop := fun Q X ↦ ∃ k : Fin K, X k = Q
  let w₁ : (Fin L → V) → ℝ := fun Q ↦ (r Q).toReal
  let w₂ : (Fin K → (Fin L → V)) → ℝ := fun X ↦ (iidPaths q c L K X).toReal
  have hw₁ : ∀ Q, 0 ≤ w₁ Q := fun _ ↦ ENNReal.toReal_nonneg
  have hw₂ : ∀ X, 0 ≤ w₂ X := fun _ ↦ ENNReal.toReal_nonneg
  have hcoup :
      IsRealizableSkewedDraft q c L K r ↔
        ∃ f : (Fin L → V) → (Fin K → (Fin L → V)) → ℝ,
          TauCeti.IsEdgeSupportedCoupling R w₁ w₂ f := by
    constructor
    · rintro ⟨Γ, rfl⟩
      refine ⟨fun Q X ↦
          w₂ X * ∑ k : Fin K, if X k = Q then (Γ X k).toReal else 0,
        ?_, ?_, ?_, ?_⟩
      · intro Q X
        exact mul_nonneg (hw₂ X)
          (Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      · intro Q X hnot
        have hforall : ∀ k : Fin K, X k ≠ Q := fun k hk ↦ hnot ⟨k, hk⟩
        simp [hforall]
      · intro Q
        exact (toReal_skewedDraft_apply q c L K Γ Q).symm
      · intro X
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hinner : ∀ k : Fin K,
            (∑ Q : Fin L → V, if X k = Q then (Γ X k).toReal else 0) = (Γ X k).toReal := by
          intro k
          have hcomm : (fun Q : Fin L → V ↦ if X k = Q then (Γ X k).toReal else 0) =
              fun Q : Fin L → V ↦ if Q = X k then (Γ X k).toReal else 0 := by
            ext Q
            simp only [eq_comm]
          rw [hcomm, Finset.sum_ite_eq']
          simp
        simp_rw [hinner, PMF.sum_toReal_eq_one (Γ X), mul_one]
    · rintro ⟨f, hf⟩
      let mult : (Fin K → (Fin L → V)) → Fin K → ℕ :=
        fun X k ↦ (Finset.univ.filter fun k' : Fin K ↦ X k' = X k).card
      have hmult_pos : ∀ X k, 0 < mult X k := fun X k ↦
        Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩⟩
      have hsum_mult : ∀ X : Fin K → (Fin L → V),
          (∑ k : Fin K, f (X k) X / (mult X k : ℝ)) = w₂ X := by
        intro X
        have hstep1 :
            (∑ k : Fin K, f (X k) X / (mult X k : ℝ)) =
              ∑ Q : Fin L → V, ∑ k : Fin K,
                if X k = Q then f (X k) X / (mult X k : ℝ) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hcomm : (fun Q : Fin L → V ↦ if X k = Q then f (X k) X / (mult X k : ℝ) else 0) =
              fun Q : Fin L → V ↦ if Q = X k then f (X k) X / (mult X k : ℝ) else 0 := by
            ext Q
            simp only [eq_comm]
          rw [hcomm, Finset.sum_ite_eq']
          simp
        rw [hstep1]
        have hstep2 :
            (∑ Q : Fin L → V, ∑ k : Fin K, if X k = Q then f (X k) X / (mult X k : ℝ) else 0) =
              ∑ Q : Fin L → V, f Q X := by
          refine Finset.sum_congr rfl fun Q _ ↦ ?_
          rw [sum_multiplicity_filter_eq X (fun P ↦ f P X) Q]
          split_ifs with hR
          · rfl
          · exact (hf.eq_zero_of_not_rel hR).symm
        rw [hstep2]
        exact hf.sum_left X
      have hweights : ∀ (X : Fin K → (Fin L → V)) (hpos : 0 < w₂ X),
          (∑ k : Fin K, ENNReal.ofReal ((f (X k) X / (mult X k : ℝ)) / w₂ X)) = 1 := by
        intro X hpos
        have hnn : ∀ k : Fin K, 0 ≤ (f (X k) X / (mult X k : ℝ)) / w₂ X := fun k ↦
          div_nonneg (div_nonneg (hf.nonneg (X k) X) (Nat.cast_nonneg _)) hpos.le
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hnn k, ← Finset.sum_div,
          hsum_mult X, div_self hpos.ne', ENNReal.ofReal_one]
      let Γ : PathSelectionRule V L K := fun X ↦
        if hpos : 0 < w₂ X then
          PMF.ofFintype (fun k : Fin K ↦ ENNReal.ofReal ((f (X k) X / (mult X k : ℝ)) / w₂ X))
            (hweights X hpos)
        else
          PMF.pure ⟨0, hK⟩
      refine ⟨Γ, ?_⟩
      ext Q
      refine ennreal_eq_of_toReal_eq (PMF.apply_ne_top _ Q) (PMF.apply_ne_top r Q) ?_
      rw [toReal_skewedDraft_apply]
      have hterm_eq : ∀ X : Fin K → (Fin L → V),
          w₂ X * (∑ k : Fin K, if X k = Q then (Γ X k).toReal else 0) = f Q X := by
        intro X
        by_cases hpos : 0 < w₂ X
        · have hΓ_eval : ∀ k : Fin K,
              (Γ X k).toReal = (f (X k) X / (mult X k : ℝ)) / w₂ X := by
            intro k
            dsimp only [Γ]
            rw [dite_eq_left hpos, PMF.ofFintype_apply]
            exact ENNReal.toReal_ofReal
              (div_nonneg (div_nonneg (hf.nonneg (X k) X) (Nat.cast_nonneg _)) hpos.le)
          have hinner_eq :
              (∑ k : Fin K, if X k = Q then (Γ X k).toReal else 0) =
                (∑ k : Fin K, if X k = Q then f (X k) X / (mult X k : ℝ) else 0) / w₂ X := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            split_ifs
            · exact hΓ_eval k
            · exact (zero_div _).symm
          rw [hinner_eq, mul_div_cancel₀ _ hpos.ne',
            sum_multiplicity_filter_eq X (fun P ↦ f P X) Q]
          split_ifs with hR
          · rfl
          · exact (hf.eq_zero_of_not_rel hR).symm
        · have hw₂0 : w₂ X = 0 := le_antisymm (not_lt.mp hpos) (hw₂ X)
          have hf0 : f Q X = 0 :=
            Finset.sum_eq_zero_iff_of_nonneg (fun P _ ↦ hf.nonneg P X) |>.mp
              ((hf.sum_left X).trans hw₂0) Q (Finset.mem_univ Q)
          rw [hw₂0, zero_mul, hf0]
      change (∑ X : Fin K → (Fin L → V),
        w₂ X * ∑ k : Fin K, if X k = Q then (Γ X k).toReal else 0) = w₁ Q
      simp_rw [hterm_eq]
      exact hf.sum_right Q
  rw [hcoup, TauCeti.exists_isEdgeSupportedCoupling_iff hw₁ hw₂]
  have hmass : ∑ Q, w₁ Q = ∑ X, w₂ X :=
    (PMF.sum_toReal_eq_one r).trans (PMF.sum_toReal_eq_one (iidPaths q c L K)).symm
  simp only [hmass, true_and]
  constructor
  · intro hhall S
    let N_S : Finset (Fin K → (Fin L → V)) :=
      Finset.univ.filter (fun X : Fin K → (Fin L → V) ↦ ∃ k : Fin K, X k ∈ S)
    have hclosed : ∀ Q ∈ S, ∀ X, R Q X → X ∈ N_S := by
      rintro Q hQ X ⟨k, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ X, ⟨k, hQ⟩⟩
    have hle := hhall S N_S hclosed
    rwa [sum_toReal_iidPaths_exists_mem q c L K S] at hle
  · intro hsub A B hAB
    let N_A : Finset (Fin K → (Fin L → V)) :=
      Finset.univ.filter (fun X : Fin K → (Fin L → V) ↦ ∃ k : Fin K, X k ∈ A)
    have hsub_NA : N_A ⊆ B := by
      intro X hX
      rcases (Finset.mem_filter.mp hX).2 with ⟨k, hkA⟩
      exact hAB (X k) hkA X ⟨k, rfl⟩
    calc
      ∑ Q ∈ A, w₁ Q ≤ 1 - (1 - ∑ Q ∈ A, (arDist q c L Q).toReal) ^ K := hsub A
      _ = ∑ X ∈ N_A, w₂ X := (sum_toReal_iidPaths_exists_mem q c L K A).symm
      _ ≤ ∑ X ∈ B, w₂ X := Finset.sum_le_sum_of_subset_of_nonneg hsub_NA fun X _ _ ↦ hw₂ X

/-- **Skewed draft feasibility over prefix antichains.** For `K ≥ 1`, a distribution
`r : PMF (Fin L → V)` is realizable as a skewed draft distribution from `K` i.i.d. draws of
`arDist q c L` if and only if every prefix antichain `T : Finset (BoundedSeq V L)` satisfies
`∑ u ∈ T, skewedBoundedMass r u ≤ 1 - (1 - ∑ u ∈ T, (arDist q c u.1.1 u.2).toReal) ^ K`. -/
theorem isRealizableSkewedDraft_iff_antichain {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (r : PMF (Fin L → V)) :
    IsRealizableSkewedDraft q c L K r ↔
      ∀ T : Finset (BoundedSeq V L), IsPrefixAntichain T →
        ∑ u ∈ T, skewedBoundedMass r u ≤
          1 - (1 - ∑ u ∈ T, (arDist q c u.1.1 u.2).toReal) ^ K := by
  classical
  rw [isRealizableSkewedDraft_iff_subset q c L hK r]
  constructor
  · intro hsub T hT
    rw [sum_skewedBoundedMass_antichain r hT, ← sum_toReal_arDist_antichain q c L hT]
    exact hsub _
  · intro hant S
    let T : Finset (BoundedSeq V L) := S.map (fullLengthEmb V L)
    have hT : IsPrefixAntichain T := isPrefixAntichain_of_length_eq S
    have hspec := hant T hT
    have hr_eq : (∑ u ∈ T, skewedBoundedMass r u) = ∑ Q ∈ S, (r Q).toReal := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      rw [fullLengthEmb_apply, skewedBoundedMass_apply]
      have hpref_eq :
          skewedPrefixMass r (Fin.is_le (pathPrefix Q (Fin.last L)).1)
              (pathPrefix Q (Fin.last L)).2 =
            skewedPrefixMass r le_rfl Q :=
        skewedPrefixMass_congr r (Fin.is_le (pathPrefix Q (Fin.last L)).1) le_rfl
          (pathPrefix Q (Fin.last L)).2 Q rfl fun _ ↦ rfl
      rw [hpref_eq, skewedPrefixMass_last]
    have hq_eq : (∑ u ∈ T, (arDist q c u.1.1 u.2).toReal) = ∑ Q ∈ S, (arDist q c L Q).toReal :=
      Finset.sum_map _ _ _
    rwa [hr_eq, hq_eq] at hspec

/-- For any `K ≥ 1`, the base autoregressive draft distribution `arDist q c L` is itself a
realizable skewed draft distribution. -/
theorem isRealizableSkewedDraft_self {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    IsRealizableSkewedDraft q c L K (arDist q c L) := by
  rw [isRealizableSkewedDraft_iff_subset q c L hK (arDist q c L)]
  intro S
  set p : ℝ := ∑ Q ∈ S, (arDist q c L Q).toReal
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun Q _ ↦ ENNReal.toReal_nonneg
  have hp1 : p ≤ 1 := by
    calc
      p ≤ ∑ Q : Fin L → V, (arDist q c L Q).toReal :=
        Finset.sum_le_univ_sum_of_nonneg fun Q ↦ ENNReal.toReal_nonneg
      _ = 1 := PMF.sum_toReal_eq_one (arDist q c L)
  have hpow : (1 - p) ^ K ≤ 1 - p := by
    simpa using pow_le_pow_of_le_one (sub_nonneg.mpr hp1) (sub_le_self 1 hp0) hK
  linarith

end SkewedDraftFeasibility

end Papers.arxiv_2602_16961

