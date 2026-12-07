module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Qixin Zhang, Shi Fu, Shengminjie Chen, Chao Qian, and
Dacheng Tao, "When Weak Submodularity Meets Matroids: How Does Standard Greedy
Behave?", arXiv:2610.26967 (v2), https://arxiv.org/abs/2610.26967v2. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Combinatorics.Matroid.BasisExchange
public import PaperLib.Optimization.SubmodularityRatio.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Preliminaries and Partition-Matroid Greedy Template

Foundational definitions and structural lemmas for matroid-constrained weakly submodular
maximization via standard forward greedy, together with the bad/good/auxiliary partition-matroid
template used for upper-bound constructions:

1. **Weak submodularity (`IsWeaklySubmodular`)**: inequality
   `γ * (f C - f A) ≤ ∑ e ∈ C \ A, marginalReturn f e A` for `A ⊆ C`, closure under parameter
   monotonicity, nonnegative scaling, addition of nonnegative modular / cardinality-intersection
   terms, equivalence with `submodularityRatio` for monotone functions (`γ ≤ 1`), and exact
   equivalence between `1`-weak submodularity and `TauCeti.IsSubmodular`.
2. **Standard forward greedy and matroid optimum (`IsForwardGreedySeq`, `matroidOpt`,
   `greedyApproxRatio`, `polyB`)**: step selector `greedyStepElem`, independence/cardinality/base
   invariants, existence of greedy sequences on finite matroids, attainment of `matroidOpt`, the
   worst-case approximation ratio `greedyApproxRatio γ r`, universe transport via
   `Fintype.equivFin`, and bounds on `polyB γ = 2 - γ + γ ^ 2`.
3. **Partition-matroid greedy-forcing template (`UpperGround`, `badGoodPartitionMatroid`,
   `templateObj`)**: ground type `Fin k ⊕ Fin k ⊕ Fin N` partitioned into paired good/bad blocks
   and singleton auxiliary blocks of rank `k + N`, forcing greedy to pick
   `badSet k N ∪ auxSet k N` and yielding `greedyApproxRatio_le_of_templateObj`.

## Main declarations

* `IsWeaklySubmodular`, `isWeaklySubmodular_one_of_isSubmodular`,
  `isWeaklySubmodular_iff_le_submodularityRatio`, `isSubmodular_iff_isWeaklySubmodular_one`.
* `IsForwardGreedySeq`, `greedyStepElem`, `exists_isForwardGreedySeq`, `matroidOpt`,
  `exists_isBase_eq_matroidOpt`, `greedyRatioSet`, `greedyApproxRatio`, `greedyApproxRatio_mono`,
  `greedyApproxRatio_univ_lift`, `polyB`.
* `UpperGround`, `goodSet`, `badSet`, `auxSet`, `badGoodPartitionMatroid`,
  `badGoodPartitionMatroid_rank`, `templateObj`, `isForwardGreedySeq_templateObj_terminal`,
  `greedyApproxRatio_le_of_templateObj`.

## Source correspondence

From `Zhang_Greedy_Weak_Submodularity_arXiv.tex`
(`arXiv:2610.26967v2`):

* `\label{eq:lower-ws}`: `IsWeaklySubmodular`.
* `\label{eq:greedy-rule}`: `IsForwardGreedySeq`, `greedyStepElem`, `exists_isForwardGreedySeq`.
* `\label{eq:R-definition}`: `matroidOpt`, `greedyRatioSet`, `greedyApproxRatio`.
* `\label{sec:upper-bounds}`, `\label{eq:common-template}`: `UpperGround`, `goodSet`, `badSet`,
  `auxSet`, `badGoodPartitionMatroid`, `templateObj`, `isForwardGreedySeq_templateObj_terminal`,
  `greedyApproxRatio_le_of_templateObj`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_26967

/-! ### A. Weak Submodularity -/

section WeakSubmodularity

variable {U : Type*} [DecidableEq U]

/-- A set function `f : Finset U → ℝ` is `γ`-weakly submodular if for all finite subsets
`A ⊆ C`, `γ * (f C - f A) ≤ ∑ e ∈ C \ A, marginalReturn f e A`. -/
def IsWeaklySubmodular (f : Finset U → ℝ) (γ : ℝ) : Prop :=
  ∀ ⦃A C : Finset U⦄, A ⊆ C → γ * (f C - f A) ≤ ∑ e ∈ C \ A, marginalReturn f e A

/-- Definitional equality for `IsWeaklySubmodular`. -/
theorem isWeaklySubmodular_def (f : Finset U → ℝ) (γ : ℝ) :
    IsWeaklySubmodular f γ =
      (∀ ⦃A C : Finset U⦄, A ⊆ C → γ * (f C - f A) ≤ ∑ e ∈ C \ A, marginalReturn f e A) :=
  rfl

/-- Characterization of `IsWeaklySubmodular`. -/
@[simp, grind =]
theorem isWeaklySubmodular_iff {f : Finset U → ℝ} {γ : ℝ} :
    IsWeaklySubmodular f γ ↔
      ∀ ⦃A C : Finset U⦄, A ⊆ C → γ * (f C - f A) ≤ ∑ e ∈ C \ A, marginalReturn f e A :=
  Iff.rfl

namespace IsWeaklySubmodular

/-- Extract the weak submodularity inequality at a nested pair `A ⊆ C`. -/
theorem apply {f : Finset U → ℝ} {γ : ℝ} (hf : IsWeaklySubmodular f γ) {A C : Finset U}
    (hAC : A ⊆ C) : γ * (f C - f A) ≤ ∑ e ∈ C \ A, marginalReturn f e A :=
  hf hAC

/-- Weak submodularity of a monotone set function is downward monotone in the parameter `γ`. -/
theorem mono_param {f : Finset U → ℝ} {γ₁ γ₂ : ℝ} (hf : IsWeaklySubmodular f γ₂)
    (hmono : Monotone f) (hγ : γ₁ ≤ γ₂) : IsWeaklySubmodular f γ₁ := by
  intro A C hAC
  have hdiff : 0 ≤ f C - f A := sub_nonneg.mpr (hmono hAC)
  exact (mul_le_mul_of_nonneg_right hγ hdiff).trans (hf hAC)

/-- Multiplying a `γ`-weakly submodular function by a nonnegative scalar preserves `γ`-weak
submodularity. -/
theorem smul_nonneg {f : Finset U → ℝ} {γ c : ℝ} (hf : IsWeaklySubmodular f γ) (hc : 0 ≤ c) :
    IsWeaklySubmodular (fun S ↦ c * f S) γ := by
  intro A C hAC
  have hmr : ∀ e : U, marginalReturn (fun S ↦ c * f S) e A = c * marginalReturn f e A := by
    intro e
    rw [marginalReturn_def, marginalReturn_def]
    ring
  simp_rw [hmr, ← Finset.mul_sum]
  calc
    γ * (c * f C - c * f A) = c * (γ * (f C - f A)) := by ring
    _ ≤ c * ∑ e ∈ C \ A, marginalReturn f e A := mul_le_mul_of_nonneg_left (hf hAC) hc

/-- Adding a nonnegative modular function `S ↦ ∑ e ∈ S, w e` preserves `γ`-weak submodularity
when `γ ≤ 1`. -/
theorem add_nonneg_modular {f : Finset U → ℝ} {γ : ℝ} (hf : IsWeaklySubmodular f γ)
    {w : U → ℝ} (hw : ∀ e, 0 ≤ w e) (hγ : γ ≤ 1) :
    IsWeaklySubmodular (fun S ↦ f S + ∑ e ∈ S, w e) γ := by
  intro A C hAC
  have hsum_diff : ∑ e ∈ C, w e - ∑ e ∈ A, w e = ∑ e ∈ C \ A, w e :=
    (eq_sub_of_add_eq (Finset.sum_sdiff hAC)).symm
  have hmr : ∀ e ∈ C \ A,
      marginalReturn (fun S ↦ f S + ∑ x ∈ S, w x) e A = marginalReturn f e A + w e := by
    intro e he
    have heA : e ∉ A := (Finset.mem_sdiff.mp he).2
    rw [marginalReturn_add, marginalReturn_finsetSum_of_notMem w heA]
  have hw_nonneg : 0 ≤ ∑ e ∈ C \ A, w e := Finset.sum_nonneg fun e _ ↦ hw e
  have hγw : γ * ∑ e ∈ C \ A, w e ≤ ∑ e ∈ C \ A, w e := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hγ hw_nonneg
  calc
    γ * ((f C + ∑ e ∈ C, w e) - (f A + ∑ e ∈ A, w e))
        = γ * (f C - f A) + γ * (∑ e ∈ C, w e - ∑ e ∈ A, w e) := by ring
    _ = γ * (f C - f A) + γ * ∑ e ∈ C \ A, w e := by rw [hsum_diff]
    _ ≤ (∑ e ∈ C \ A, marginalReturn f e A) + ∑ e ∈ C \ A, w e := add_le_add (hf hAC) hγw
    _ = ∑ e ∈ C \ A, (marginalReturn f e A + w e) := (Finset.sum_add_distrib).symm
    _ = ∑ e ∈ C \ A, marginalReturn (fun S ↦ f S + ∑ x ∈ S, w x) e A :=
        Finset.sum_congr rfl fun e he ↦ (hmr e he).symm

/-- Adding a nonnegative multiple of the intersection cardinality `S ↦ w * (S ∩ B).card`
preserves `γ`-weak submodularity when `γ ≤ 1`. -/
theorem add_nonneg_card_inter {f : Finset U → ℝ} {γ w : ℝ} (hf : IsWeaklySubmodular f γ)
    (hw : 0 ≤ w) (hγ : γ ≤ 1) (B : Finset U) :
    IsWeaklySubmodular (fun S ↦ f S + w * ((S ∩ B).card : ℝ)) γ := by
  let wFn : U → ℝ := fun e ↦ if e ∈ B then w else 0
  have hwFn : ∀ e, 0 ≤ wFn e := fun e ↦ by
    dsimp [wFn]
    split_ifs
    · exact hw
    · exact le_rfl
  have hmod := hf.add_nonneg_modular hwFn hγ
  have heq : (fun S : Finset U ↦ f S + ∑ e ∈ S, wFn e) =
      fun S ↦ f S + w * ((S ∩ B).card : ℝ) := by
    ext S
    have hsum : ∑ e ∈ S, wFn e = w * ((S ∩ B).card : ℝ) := by
      simp [wFn, mul_comm]
    rw [hsum]
  rwa [← heq]

end IsWeaklySubmodular

/-- On a finite ground type `U`, a monotone function `f : Finset U → ℝ` is `γ`-weakly submodular
(for `γ ≤ 1`) if and only if `γ ≤ submodularityRatio f Finset.univ (Fintype.card U)`. -/
theorem isWeaklySubmodular_iff_le_submodularityRatio [Fintype U] {f : Finset U → ℝ}
    (hf : Monotone f) {γ : ℝ} (hγ : γ ≤ 1) :
    IsWeaklySubmodular f γ ↔ γ ≤ submodularityRatio f Finset.univ (Fintype.card U) := by
  constructor
  · intro hws
    refine le_submodularityRatio_of_le_one hγ fun L S _ _ hLS hne0 ↦ ?_
    have hnonneg : 0 ≤ contractSetFn f L S := by
      rw [contractSetFn_def]
      exact sub_nonneg.mpr (hf Finset.subset_union_right)
    have hpos : 0 < contractSetFn f L S := lt_of_le_of_ne hnonneg (Ne.symm hne0)
    refine (le_div_iff₀ hpos).mpr ?_
    have hsub := hws.apply (Finset.subset_union_right (s₁ := S) (s₂ := L))
    rwa [Finset.union_sdiff_cancel_right hLS.symm, ← contractSetFn_def] at hsub
  · intro hle A C hAC
    have hdisj : Disjoint A (C \ A) := Finset.disjoint_sdiff
    have hcard : (C \ A).card ≤ Fintype.card U := Finset.card_le_univ _
    have hmul := hf.submodularityRatio_mul_contractSetFn_le (Finset.subset_univ A) hcard hdisj
    have hcon : contractSetFn f A (C \ A) = f C - f A := by
      rw [contractSetFn_def, Finset.sdiff_union_of_subset hAC]
    rw [hcon] at hmul
    exact (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr (hf hAC))).trans hmul

end WeakSubmodularity

/-- Every submodular set function is `1`-weakly submodular. -/
theorem isWeaklySubmodular_one_of_isSubmodular {U : Type*} [DecidableEq U] {f : Finset U → ℝ}
    (hf : TauCeti.IsSubmodular f) : IsWeaklySubmodular f 1 := by
  intro A C hAC
  have hdisj : ∀ D : Finset U, Disjoint A D →
      f (A ∪ D) - f A ≤ ∑ e ∈ D, marginalReturn f e A := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert e D' heD ih =>
      intro hAD
      rw [Finset.disjoint_insert_right] at hAD
      have heAD' : e ∉ A ∪ D' := by simp [hAD.1, heD]
      have hmr := hf.marginalReturn_le_of_subset Finset.subset_union_left heAD'
      have ih' := ih hAD.2
      rw [Finset.sum_insert heD, Finset.union_insert]
      rw [marginalReturn_def] at hmr
      linarith
  have hD := hdisj (C \ A) Finset.disjoint_sdiff
  rw [Finset.union_sdiff_of_subset hAC] at hD
  simpa only [one_mul] using hD

/-- A set function `f : Finset U → ℝ` is submodular if and only if it is `1`-weakly
submodular. -/
theorem isSubmodular_iff_isWeaklySubmodular_one {U : Type*} [DecidableEq U]
    {f : Finset U → ℝ} :
    TauCeti.IsSubmodular f ↔ IsWeaklySubmodular f 1 := by
  refine ⟨isWeaklySubmodular_one_of_isSubmodular, fun hws ↦ ?_⟩
  rw [isSubmodular_iff_marginalReturn_antitone]
  have hstep : ∀ (A : Finset U) (d e : U), d ∉ A → e ∉ insert d A →
      marginalReturn f e (insert d A) ≤ marginalReturn f e A := by
    intro A d e hdA he_ins
    have hed : e ≠ d := fun heq ↦ he_ins (by simp [heq])
    have heA : e ∉ A := fun hmem ↦ he_ins (Finset.mem_insert_of_mem hmem)
    have hAC : A ⊆ insert e (insert d A) :=
      (Finset.subset_insert d A).trans (Finset.subset_insert e _)
    have hws_pair := hws.apply hAC
    have hsdiff : insert e (insert d A) \ A = ({e, d} : Finset U) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | hxA, hxnot⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hxA hxnot
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, heA⟩
        · exact ⟨Or.inr (Or.inl rfl), hdA⟩
    rw [one_mul, hsdiff, Finset.sum_pair hed] at hws_pair
    simp only [marginalReturn_def] at hws_pair ⊢
    linarith
  intro S T hST e heT
  have hdiff : ∀ D : Finset U, Disjoint S D → e ∉ S ∪ D →
      marginalReturn f e (S ∪ D) ≤ marginalReturn f e S := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _ _
      simp
    | @insert d D' hdD ih =>
      intro hSD heSD
      rw [Finset.disjoint_insert_right] at hSD
      have hdSD' : d ∉ S ∪ D' := by simp [hSD.1, hdD]
      have he_ins : e ∉ insert d (S ∪ D') := by
        simpa [Finset.union_insert] using heSD
      calc
        marginalReturn f e (S ∪ insert d D') = marginalReturn f e (insert d (S ∪ D')) := by
          rw [Finset.union_insert]
        _ ≤ marginalReturn f e (S ∪ D') := hstep (S ∪ D') d e hdSD' he_ins
        _ ≤ marginalReturn f e S := ih hSD.2 (fun hm ↦ he_ins (Finset.mem_insert_of_mem hm))
  have hTS : S ∪ (T \ S) = T := Finset.union_sdiff_of_subset hST
  rw [← hTS]
  exact hdiff (T \ S) Finset.disjoint_sdiff (by rwa [hTS])

/-! ### B. Standard Forward Greedy and Matroid Approximation Ratio -/

section ForwardGreedy

variable {U : Type*} [DecidableEq U]

/-- Predicate expressing that `S : ℕ → Finset U` is a valid `r`-step standard forward greedy
trajectory for maximizing `f` over independent sets of `M`: starting from `S 0 = ∅`, each step
`1 ≤ t ≤ r` adjoins a feasible element `s ∉ S (t - 1)` maximizing `marginalReturn f · (S (t - 1))`
among all elements `e ∉ S (t - 1)` such that `insert e (S (t - 1))` is independent in `M`. -/
def IsForwardGreedySeq (M : Matroid U) (f : Finset U → ℝ) (r : ℕ) (S : ℕ → Finset U) : Prop :=
  S 0 = ∅ ∧ ∀ t, 1 ≤ t → t ≤ r →
    ∃ s : U, s ∉ S (t - 1) ∧ M.Indep (insert s (S (t - 1)) : Set U) ∧
      (∀ e : U, e ∉ S (t - 1) → M.Indep (insert e (S (t - 1)) : Set U) →
        marginalReturn f e (S (t - 1)) ≤ marginalReturn f s (S (t - 1))) ∧
      S t = insert s (S (t - 1))

/-- Definitional equality for `IsForwardGreedySeq`. -/
theorem isForwardGreedySeq_def (M : Matroid U) (f : Finset U → ℝ) (r : ℕ)
    (S : ℕ → Finset U) :
    IsForwardGreedySeq M f r S =
      (S 0 = ∅ ∧ ∀ t, 1 ≤ t → t ≤ r →
        ∃ s : U, s ∉ S (t - 1) ∧ M.Indep (insert s (S (t - 1)) : Set U) ∧
          (∀ e : U, e ∉ S (t - 1) → M.Indep (insert e (S (t - 1)) : Set U) →
            marginalReturn f e (S (t - 1)) ≤ marginalReturn f s (S (t - 1))) ∧
          S t = insert s (S (t - 1))) :=
  rfl

/-- Characterization of `IsForwardGreedySeq`. -/
@[simp, grind =]
theorem isForwardGreedySeq_iff {M : Matroid U} {f : Finset U → ℝ} {r : ℕ}
    {S : ℕ → Finset U} :
    IsForwardGreedySeq M f r S ↔
      S 0 = ∅ ∧ ∀ t, 1 ≤ t → t ≤ r →
        ∃ s : U, s ∉ S (t - 1) ∧ M.Indep (insert s (S (t - 1)) : Set U) ∧
          (∀ e : U, e ∉ S (t - 1) → M.Indep (insert e (S (t - 1)) : Set U) →
            marginalReturn f e (S (t - 1)) ≤ marginalReturn f s (S (t - 1))) ∧
          S t = insert s (S (t - 1)) :=
  Iff.rfl

/-- Initial set of a standard forward greedy sequence is `∅`. -/
theorem IsForwardGreedySeq.init {M : Matroid U} {f : Finset U → ℝ} {r : ℕ}
    {S : ℕ → Finset U} (hS : IsForwardGreedySeq M f r S) : S 0 = ∅ := hS.1

/-- Existence of a greedy step element at iteration `1 ≤ t ≤ r`. -/
theorem IsForwardGreedySeq.step {M : Matroid U} {f : Finset U → ℝ} {r : ℕ}
    {S : ℕ → Finset U} (hS : IsForwardGreedySeq M f r S) {t : ℕ}
    (ht1 : 1 ≤ t) (htr : t ≤ r) :
    ∃ s : U, s ∉ S (t - 1) ∧ M.Indep (insert s (S (t - 1)) : Set U) ∧
      (∀ e : U, e ∉ S (t - 1) → M.Indep (insert e (S (t - 1)) : Set U) →
        marginalReturn f e (S (t - 1)) ≤ marginalReturn f s (S (t - 1))) ∧
      S t = insert s (S (t - 1)) :=
  hS.2 t ht1 htr

/-- Element selected at step `t` (`1 ≤ t ≤ r`) of a standard forward greedy sequence. -/
noncomputable def greedyStepElem {M : Matroid U} {f : Finset U → ℝ} {r : ℕ}
    {S : ℕ → Finset U} (hS : IsForwardGreedySeq M f r S) {t : ℕ}
    (ht1 : 1 ≤ t) (htr : t ≤ r) : U :=
  Classical.choose (hS.step ht1 htr)

/-- The `t`-th greedy element is not in `S (t - 1)`. -/
theorem greedyStepElem_notMem {M : Matroid U} {f : Finset U → ℝ} {r : ℕ}
    {S : ℕ → Finset U} (hS : IsForwardGreedySeq M f r S) {t : ℕ}
    (ht1 : 1 ≤ t) (htr : t ≤ r) : greedyStepElem hS ht1 htr ∉ S (t - 1) :=
  (Classical.choose_spec (hS.step ht1 htr)).1

/-- Adjoining `greedyStepElem hS ht1 htr` to `S (t - 1)` yields an independent set in `M`. -/
theorem greedyStepElem_indep {M : Matroid U} {f : Finset U → ℝ} {r : ℕ}
    {S : ℕ → Finset U} (hS : IsForwardGreedySeq M f r S) {t : ℕ}
    (ht1 : 1 ≤ t) (htr : t ≤ r) :
    M.Indep (insert (greedyStepElem hS ht1 htr) (S (t - 1)) : Set U) :=
  (Classical.choose_spec (hS.step ht1 htr)).2.1

/-- `greedyStepElem hS ht1 htr` maximizes marginal gain over all feasible candidates outside
`S (t - 1)`. -/
theorem greedyStepElem_max {M : Matroid U} {f : Finset U → ℝ} {r : ℕ}
    {S : ℕ → Finset U} (hS : IsForwardGreedySeq M f r S) {t : ℕ}
    (ht1 : 1 ≤ t) (htr : t ≤ r) {e : U} (he_not : e ∉ S (t - 1))
    (he_ind : M.Indep (insert e (S (t - 1)) : Set U)) :
    marginalReturn f e (S (t - 1)) ≤
      marginalReturn f (greedyStepElem hS ht1 htr) (S (t - 1)) :=
  (Classical.choose_spec (hS.step ht1 htr)).2.2.1 e he_not he_ind

/-- `S t` equals `insert (greedyStepElem hS ht1 htr) (S (t - 1))`. -/
theorem greedySeq_eq_insert_greedyStepElem {M : Matroid U} {f : Finset U → ℝ} {r : ℕ}
    {S : ℕ → Finset U} (hS : IsForwardGreedySeq M f r S) {t : ℕ}
    (ht1 : 1 ≤ t) (htr : t ≤ r) :
    S t = insert (greedyStepElem hS ht1 htr) (S (t - 1)) :=
  (Classical.choose_spec (hS.step ht1 htr)).2.2.2

/-- Any element `s ∉ S (t - 1)` satisfying `S t = insert s (S (t - 1))` must equal
`greedyStepElem hS ht1 htr`. -/
theorem greedyStepElem_unique {M : Matroid U} {f : Finset U → ℝ} {r : ℕ}
    {S : ℕ → Finset U} (hS : IsForwardGreedySeq M f r S) {t : ℕ}
    (ht1 : 1 ≤ t) (htr : t ≤ r) {s : U} (hs_not : s ∉ S (t - 1))
    (hs_eq : S t = insert s (S (t - 1))) :
    s = greedyStepElem hS ht1 htr := by
  have hmem : s ∈ insert (greedyStepElem hS ht1 htr) (S (t - 1)) := by
    rw [← greedySeq_eq_insert_greedyStepElem hS ht1 htr, hs_eq]
    exact Finset.mem_insert_self s _
  exact (Finset.mem_insert.mp hmem).resolve_right hs_not

/-- Every prefix `S t` (`t ≤ r`) of a standard forward greedy sequence is independent in `M`. -/
theorem IsForwardGreedySeq.indep {M : Matroid U} {f : Finset U → ℝ} {r : ℕ}
    {S : ℕ → Finset U} (hS : IsForwardGreedySeq M f r S) {t : ℕ} (ht : t ≤ r) :
    M.Indep (S t : Set U) := by
  cases t with
  | zero =>
    rw [hS.init, Finset.coe_empty]
    exact M.empty_indep
  | succ t' =>
    have ht1 : 1 ≤ t' + 1 := Nat.succ_pos t'
    rw [greedySeq_eq_insert_greedyStepElem hS ht1 ht, Finset.coe_insert]
    exact greedyStepElem_indep hS ht1 ht

/-- Every prefix `S t` (`t ≤ r`) of a standard forward greedy sequence has cardinality `t`. -/
theorem IsForwardGreedySeq.card_eq {M : Matroid U} {f : Finset U → ℝ} {r : ℕ}
    {S : ℕ → Finset U} (hS : IsForwardGreedySeq M f r S) {t : ℕ} (ht : t ≤ r) :
    (S t).card = t := by
  induction t with
  | zero => simp [hS.init]
  | succ t' ih =>
    have ht1 : 1 ≤ t' + 1 := Nat.succ_pos t'
    rw [greedySeq_eq_insert_greedyStepElem hS ht1 ht,
      Finset.card_insert_of_notMem (greedyStepElem_notMem hS ht1 ht),
      Nat.add_sub_cancel, ih (Nat.le_of_succ_le ht)]

/-- A standard forward greedy sequence is monotone under inclusion up to step `r`. -/
theorem IsForwardGreedySeq.mono {M : Matroid U} {f : Finset U → ℝ} {r : ℕ}
    {S : ℕ → Finset U} (hS : IsForwardGreedySeq M f r S) {t₁ t₂ : ℕ}
    (h12 : t₁ ≤ t₂) (h2r : t₂ ≤ r) : S t₁ ⊆ S t₂ := by
  induction t₂ with
  | zero =>
    obtain rfl : t₁ = 0 := Nat.eq_zero_of_le_zero h12
    exact Finset.Subset.rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · exact Finset.Subset.rfl
    · have hk : t₁ ≤ k := Nat.lt_succ_iff.mp hlt
      have hsub := ih hk (Nat.le_of_succ_le h2r)
      rw [greedySeq_eq_insert_greedyStepElem hS (Nat.succ_pos k) h2r, Nat.succ_sub_one]
      exact hsub.trans (Finset.subset_insert _ _)

/-- In a finite matroid of rank `r`, the terminal greedy set `S r` is a base. -/
theorem IsForwardGreedySeq.isBase_terminal {M : Matroid U} [M.Finite] {f : Finset U → ℝ}
    {r : ℕ} {S : ℕ → Finset U} (hS : IsForwardGreedySeq M f r S) (hr : M.rank = r) :
    M.IsBase (S r : Set U) := by
  have hInd : M.Indep (S r : Set U) := hS.indep le_rfl
  refine hInd.isBase_of_eRk_ge (S r).finite_toSet ?_
  rw [hInd.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard, hS.card_eq le_rfl,
    ← hr, M.cast_rank_eq]

private lemma exists_forwardGreedyStep (M : Matroid U) [Finite U] (f : Finset U → ℝ)
    (A : Finset U) (hex : ∃ e, e ∉ A ∧ M.Indep (insert e A : Set U)) :
    ∃ s, s ∉ A ∧ M.Indep (insert s A : Set U) ∧
      ∀ e, e ∉ A → M.Indep (insert e A : Set U) →
        marginalReturn f e A ≤ marginalReturn f s A := by
  classical
  cases nonempty_fintype U
  obtain ⟨e₀, he₀_not, he₀_ind⟩ := hex
  let C : Finset U := Finset.univ.filter fun e ↦ e ∉ A ∧ M.Indep (insert e A : Set U)
  have hC : C.Nonempty := ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀_not, he₀_ind⟩⟩
  obtain ⟨s, hsC, hs_max⟩ := Finset.exists_max_image C (fun e ↦ marginalReturn f e A) hC
  have hs_props := (Finset.mem_filter.mp hsC).2
  exact ⟨s, hs_props.1, hs_props.2, fun e he_not he_ind ↦
    hs_max e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_not, he_ind⟩)⟩

private noncomputable def forwardGreedyStep (M : Matroid U) [Finite U]
    (f : Finset U → ℝ) (A : Finset U) : Finset U :=
  @dite _ (∃ e, e ∉ A ∧ M.Indep (insert e A : Set U)) (Classical.propDecidable _)
    (fun h ↦ insert (Classical.choose (exists_forwardGreedyStep M f A h)) A)
    (fun _ ↦ A)

private noncomputable def forwardGreedyBuild (M : Matroid U) [Finite U]
    (f : Finset U → ℝ) : ℕ → Finset U
  | 0 => ∅
  | t + 1 => forwardGreedyStep M f (forwardGreedyBuild M f t)

/-- On any finite ground type `U`, every matroid `M` of rank `r` and objective `f` admit a
standard forward greedy sequence of length `r`. -/
theorem exists_isForwardGreedySeq [Finite U] (M : Matroid U) (f : Finset U → ℝ)
    {r : ℕ} (hr : M.rank = r) :
    ∃ S : ℕ → Finset U, IsForwardGreedySeq M f r S := by
  let S := forwardGreedyBuild M f
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hBr : B.encard = (r : ℕ∞) := by
    rw [hB.encard_eq_eRank, ← M.cast_rank_eq, hr]
  have hinv : ∀ t ≤ r, M.Indep (S t : Set U) ∧ (S t).card = t := by
    intro t ht
    induction t with
    | zero =>
      simp [S, forwardGreedyBuild]
    | succ t' ih =>
      obtain ⟨hInd, hcard⟩ := ih (Nat.le_of_succ_le ht)
      have hlt : (S t' : Set U).encard < B.encard := by
        rw [Set.encard_coe_eq_coe_finsetCard, hcard, hBr]
        exact Nat.cast_lt.mpr ht
      obtain ⟨e₀, he₀B, he₀_ind⟩ := hInd.augment hB.indep hlt
      have hex : ∃ e, e ∉ S t' ∧ M.Indep (insert e (S t') : Set U) :=
        ⟨e₀, he₀B.2, he₀_ind⟩
      let s := Classical.choose (exists_forwardGreedyStep M f (S t') hex)
      have hs_spec := Classical.choose_spec (exists_forwardGreedyStep M f (S t') hex)
      have hstep : S (t' + 1) = insert s (S t') := by
        change forwardGreedyStep M f (S t') = insert s (S t')
        simp only [forwardGreedyStep, hex, ↓reduceDIte, s]
      rw [hstep, Finset.card_insert_of_notMem hs_spec.1, hcard, Finset.coe_insert]
      exact ⟨hs_spec.2.1, rfl⟩
  refine ⟨S, rfl, fun t ht1 htr ↦ ?_⟩
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [Nat.succ_sub_one]
  obtain ⟨hInd, hcard⟩ := hinv t' (Nat.le_of_succ_le htr)
  have hlt : (S t' : Set U).encard < B.encard := by
    rw [Set.encard_coe_eq_coe_finsetCard, hcard, hBr]
    exact Nat.cast_lt.mpr htr
  obtain ⟨e₀, he₀B, he₀_ind⟩ := hInd.augment hB.indep hlt
  have hex : ∃ e, e ∉ S t' ∧ M.Indep (insert e (S t') : Set U) :=
    ⟨e₀, he₀B.2, he₀_ind⟩
  let s := Classical.choose (exists_forwardGreedyStep M f (S t') hex)
  have hs_spec := Classical.choose_spec (exists_forwardGreedyStep M f (S t') hex)
  have hstep : S t'.succ = insert s (S t') := by
    change forwardGreedyStep M f (S t') = insert s (S t')
    simp only [forwardGreedyStep, hex, ↓reduceDIte, s]
  exact ⟨s, hs_spec.1, hs_spec.2.1, hs_spec.2.2, hstep⟩

end ForwardGreedy

section MatroidOptAndRatio

/-- Maximum value of `f : Finset U → ℝ` over all independent subsets `T` of a matroid
`M : Matroid U`. -/
noncomputable def matroidOpt {U : Type*} (M : Matroid U) (f : Finset U → ℝ) : ℝ :=
  sSup (f '' {T : Finset U | M.Indep (T : Set U)})

/-- Definitional equality for `matroidOpt`. -/
theorem matroidOpt_def {U : Type*} (M : Matroid U) (f : Finset U → ℝ) :
    matroidOpt M f = sSup (f '' {T : Finset U | M.Indep (T : Set U)}) :=
  rfl

/-- Every independent finite subset `T` satisfies `f T ≤ matroidOpt M f`. -/
theorem le_matroidOpt_of_indep {U : Type*} [Finite U] {M : Matroid U}
    {f : Finset U → ℝ} {T : Finset U} (hT : M.Indep (T : Set U)) :
    f T ≤ matroidOpt M f := by
  cases nonempty_fintype U
  rw [matroidOpt_def]
  have hbdd : BddAbove (f '' {T : Finset U | M.Indep (T : Set U)}) :=
    (Set.toFinite _).bddAbove
  exact le_csSup hbdd ⟨T, hT, rfl⟩

/-- On a finite ground type `U`, `matroidOpt M f` is attained by some independent subset `T`. -/
theorem exists_indep_eq_matroidOpt {U : Type*} [Finite U]
    (M : Matroid U) (f : Finset U → ℝ) :
    ∃ T : Finset U, M.Indep (T : Set U) ∧ f T = matroidOpt M f := by
  cases nonempty_fintype U
  have hne : (f '' {T : Finset U | M.Indep (T : Set U)}).Nonempty :=
    ⟨f ∅, ∅, by simp, rfl⟩
  have hfin : (f '' {T : Finset U | M.Indep (T : Set U)}).Finite := Set.toFinite _
  obtain ⟨T, hT, hTeq⟩ := hne.csSup_mem hfin
  exact ⟨T, hT, hTeq⟩

/-- When `f` is monotone on a finite ground type `U`, `matroidOpt M f` is attained by a base of
`M`. -/
theorem exists_isBase_eq_matroidOpt {U : Type*} [Finite U]
    (M : Matroid U) {f : Finset U → ℝ} (hf : Monotone f) :
    ∃ B : Finset U, M.IsBase (B : Set U) ∧ f B = matroidOpt M f := by
  classical
  obtain ⟨T, hT, hfT⟩ := exists_indep_eq_matroidOpt M f
  obtain ⟨B', hB', hTB'⟩ := hT.exists_isBase_superset
  let B : Finset U := B'.toFinite.toFinset
  have hB_coe : (B : Set U) = B' := B'.toFinite.coe_toFinset
  have hTB : T ⊆ B := by
    intro x hx
    exact (B'.toFinite.mem_toFinset).mpr (hTB' hx)
  refine ⟨B, hB_coe ▸ hB', le_antisymm ?_ ?_⟩
  · exact le_matroidOpt_of_indep (hB_coe ▸ hB'.indep)
  · rw [← hfT]
    exact hf hTB

/-- For a normalized monotone set function `f`, `0 ≤ matroidOpt M f`. -/
theorem matroidOpt_nonneg {U : Type*} [Finite U] (M : Matroid U)
    {f : Finset U → ℝ} (hf0 : f ∅ = 0) (hf : Monotone f) :
    0 ≤ matroidOpt M f := by
  obtain ⟨B, -, hB⟩ := exists_isBase_eq_matroidOpt M hf
  rw [← hB, ← hf0]
  exact hf (Finset.empty_subset B)

/-- Set of achieved greedy approximation ratios `f (S r) / matroidOpt M f` over all rank-`r`
matroids on finite ground sets `U : Type` with `M.E = Set.univ`, normalized monotone `γ`-weakly
submodular objectives `f` having `0 < matroidOpt M f`, and standard forward greedy sequences `S`. -/
def greedyRatioSet (γ : ℝ) (r : ℕ) : Set ℝ :=
  {q : ℝ | ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (M : Matroid U)
    (f : Finset U → ℝ) (S : ℕ → Finset U),
      M.E = Set.univ ∧ M.rank = r ∧ f ∅ = 0 ∧ Monotone f ∧ IsWeaklySubmodular f γ ∧
      0 < matroidOpt M f ∧ IsForwardGreedySeq M f r S ∧ q = f (S r) / matroidOpt M f}

/-- Definitional equality for `greedyRatioSet`. -/
theorem greedyRatioSet_def (γ : ℝ) (r : ℕ) :
    greedyRatioSet γ r =
      {q : ℝ | ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (M : Matroid U)
        (f : Finset U → ℝ) (S : ℕ → Finset U),
          M.E = Set.univ ∧ M.rank = r ∧ f ∅ = 0 ∧ Monotone f ∧ IsWeaklySubmodular f γ ∧
          0 < matroidOpt M f ∧ IsForwardGreedySeq M f r S ∧
          q = f (S r) / matroidOpt M f} :=
  rfl

/-- Membership characterization for `greedyRatioSet`. -/
@[simp, grind =]
theorem mem_greedyRatioSet_iff {γ : ℝ} {r : ℕ} {q : ℝ} :
    q ∈ greedyRatioSet γ r ↔
      ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (M : Matroid U)
        (f : Finset U → ℝ) (S : ℕ → Finset U),
          M.E = Set.univ ∧ M.rank = r ∧ f ∅ = 0 ∧ Monotone f ∧ IsWeaklySubmodular f γ ∧
          0 < matroidOpt M f ∧ IsForwardGreedySeq M f r S ∧
          q = f (S r) / matroidOpt M f :=
  Iff.rfl

/-- Worst-case approximation ratio `R_gr(γ, r)` of standard forward greedy for maximizing
normalized monotone `γ`-weakly submodular functions over rank-`r` matroids. -/
noncomputable def greedyApproxRatio (γ : ℝ) (r : ℕ) : ℝ :=
  sInf (greedyRatioSet γ r)

/-- Definitional equality for `greedyApproxRatio`. -/
theorem greedyApproxRatio_def (γ : ℝ) (r : ℕ) :
    greedyApproxRatio γ r = sInf (greedyRatioSet γ r) :=
  rfl

/-- For `γ ≤ 1` and `1 ≤ r`, `greedyRatioSet γ r` is nonempty, witnessed by `Matroid.freeOn` on
`Fin r` and cardinality objective `S ↦ (S.card : ℝ)`. -/
theorem greedyRatioSet_nonempty {γ : ℝ} {r : ℕ} (hγ : γ ≤ 1) (hr : 1 ≤ r) :
    (greedyRatioSet γ r).Nonempty := by
  let M : Matroid (Fin r) := Matroid.freeOn Set.univ
  let f : Finset (Fin r) → ℝ := fun S ↦ (S.card : ℝ)
  have hE : M.E = Set.univ := Matroid.freeOn_ground
  have hrM : M.rank = r := by
    rw [Matroid.rank_def, Matroid.eRank_freeOn, Set.encard_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, ENat.toNat_natCast]
  have hf0 : f ∅ = 0 := by simp [f]
  have hf_mono : Monotone f := fun _ _ hAB ↦ Nat.cast_le.mpr (Finset.card_le_card hAB)
  have hf_ws : IsWeaklySubmodular f γ := by
    intro A C hAC
    have hcard : C.card - A.card = (C \ A).card := (Finset.card_sdiff_of_subset hAC).symm
    have hdiff : f C - f A = ((C \ A).card : ℝ) := by
      dsimp [f]
      rw [← hcard, Nat.cast_sub (Finset.card_le_card hAC)]
    have hmr : ∀ e ∈ C \ A, marginalReturn f e A = 1 := by
      intro e he
      have heA : e ∉ A := (Finset.mem_sdiff.mp he).2
      simp [f, marginalReturn_def, Finset.card_insert_of_notMem heA]
    have hsum : ∑ e ∈ C \ A, marginalReturn f e A = ((C \ A).card : ℝ) := by
      rw [Finset.sum_congr rfl hmr, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hdiff, hsum]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg (C \ A).card)
  have hopt : 0 < matroidOpt M f := by
    have huniv : M.Indep ((Finset.univ : Finset (Fin r)) : Set (Fin r)) :=
      Matroid.freeOn_indep_iff.mpr (Set.subset_univ _)
    have hle : (r : ℝ) ≤ matroidOpt M f := by
      simpa [f] using le_matroidOpt_of_indep (f := f) huniv
    exact lt_of_lt_of_le (Nat.cast_pos.mpr hr) hle
  obtain ⟨S, hS⟩ := exists_isForwardGreedySeq M f hrM
  exact ⟨f (S r) / matroidOpt M f, Fin r, inferInstance, inferInstance, M, f, S,
    hE, hrM, hf0, hf_mono, hf_ws, hopt, hS, rfl⟩

/-- `greedyRatioSet γ r` is bounded below by `0`. -/
theorem greedyRatioSet_bddBelow (γ : ℝ) (r : ℕ) : BddBelow (greedyRatioSet γ r) := by
  refine ⟨0, fun q hq ↦ ?_⟩
  rcases mem_greedyRatioSet_iff.mp hq with
    ⟨U, _, _, M, f, S, _, _, hf0, hf_mono, _, hopt, _, rfl⟩
  have hnonneg : 0 ≤ f (S r) := hf0 ▸ hf_mono (Finset.empty_subset _)
  exact div_nonneg hnonneg hopt.le

/-- `greedyApproxRatio γ r` is always nonnegative. -/
theorem greedyApproxRatio_nonneg (γ : ℝ) (r : ℕ) : 0 ≤ greedyApproxRatio γ r := by
  rw [greedyApproxRatio_def]
  refine Real.sInf_nonneg fun q hq ↦ ?_
  rcases mem_greedyRatioSet_iff.mp hq with
    ⟨U, _, _, M, f, S, _, _, hf0, hf_mono, _, hopt, _, rfl⟩
  exact div_nonneg (hf0 ▸ hf_mono (Finset.empty_subset _)) hopt.le

/-- `greedyApproxRatio γ r` is always at most `1`. -/
theorem greedyApproxRatio_le_one (γ : ℝ) (r : ℕ) : greedyApproxRatio γ r ≤ 1 := by
  by_cases hne : (greedyRatioSet γ r).Nonempty
  · obtain ⟨q, hq⟩ := hne
    have hq1 : q ≤ 1 := by
      rcases mem_greedyRatioSet_iff.mp hq with
        ⟨U, _, _, M, f, S, _, _, _, _, _, hopt, hS, rfl⟩
      exact (div_le_one hopt).mpr (le_matroidOpt_of_indep (hS.indep le_rfl))
    exact (csInf_le (greedyRatioSet_bddBelow γ r) hq).trans hq1
  · rw [greedyApproxRatio_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
    exact zero_le_one

/-- Any achieved ratio `q ∈ greedyRatioSet γ r` upper-bounds `greedyApproxRatio γ r`. -/
theorem greedyApproxRatio_le_of_mem {γ : ℝ} {r : ℕ} {q : ℝ} (hq : q ∈ greedyRatioSet γ r) :
    greedyApproxRatio γ r ≤ q :=
  csInf_le (greedyRatioSet_bddBelow γ r) hq

/-- Any lower bound valid for every `q ∈ greedyRatioSet γ r` is a lower bound on
`greedyApproxRatio γ r` when `γ ≤ 1` and `1 ≤ r`. -/
theorem le_greedyApproxRatio_of_forall {γ : ℝ} {r : ℕ} {c : ℝ} (hγ : γ ≤ 1) (hr : 1 ≤ r)
    (hc : ∀ q ∈ greedyRatioSet γ r, c ≤ q) : c ≤ greedyApproxRatio γ r :=
  le_csInf (greedyRatioSet_nonempty hγ hr) hc

/-- `greedyApproxRatio γ r` is monotone in `γ` on `(-∞, 1]` whenever `1 ≤ r`. -/
theorem greedyApproxRatio_mono {γ₁ γ₂ : ℝ} {r : ℕ} (hγ₁₂ : γ₁ ≤ γ₂) (hγ₂ : γ₂ ≤ 1)
    (hr : 1 ≤ r) : greedyApproxRatio γ₁ r ≤ greedyApproxRatio γ₂ r := by
  refine csInf_le_csInf (greedyRatioSet_bddBelow γ₁ r) (greedyRatioSet_nonempty hγ₂ hr) ?_
  intro q hq
  rcases mem_greedyRatioSet_iff.mp hq with
    ⟨U, hfin, hdec, M, f, S, hE, hrM, hf0, hf_mono, hf_ws, hopt, hS, hqeq⟩
  exact ⟨U, hfin, hdec, M, f, S, hE, hrM, hf0, hf_mono, hf_ws.mono_param hf_mono hγ₁₂,
    hopt, hS, hqeq⟩

/-- Universe-polymorphic transport: any valid instance over `(U : Type*)` yields membership of
`f (S r) / matroidOpt M f` in `greedyRatioSet γ r` via `Fintype.equivFin U`. -/
theorem greedyApproxRatio_univ_lift {U : Type*} [Finite U] [DecidableEq U]
    {M : Matroid U} {f : Finset U → ℝ} {S : ℕ → Finset U} {γ : ℝ} {r : ℕ}
    (hE : M.E = Set.univ) (hr : M.rank = r) (hf0 : f ∅ = 0) (hf_mono : Monotone f)
    (hf_ws : IsWeaklySubmodular f γ) (hopt : 0 < matroidOpt M f)
    (hS : IsForwardGreedySeq M f r S) :
    f (S r) / matroidOpt M f ∈ greedyRatioSet γ r := by
  cases nonempty_fintype U
  let e : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  let M' : Matroid (Fin (Fintype.card U)) := M.mapEquiv e
  let f' : Finset (Fin (Fintype.card U)) → ℝ := fun T ↦ f (T.map e.symm.toEmbedding)
  let S' : ℕ → Finset (Fin (Fintype.card U)) := fun t ↦ (S t).map e.toEmbedding
  have hE' : M'.E = Set.univ := by
    rw [Matroid.mapEquiv_ground_eq, hE, Set.image_univ, Equiv.range_eq_univ]
  have hr' : M'.rank = r := by
    have hiso : M.Iso M' := Matroid.Iso.ofEquiv rfl
    rw [← hiso.rank_eq, hr]
  have hf0' : f' ∅ = 0 := by simp [f', hf0]
  have hf_mono' : Monotone f' := fun _ _ hAB ↦ hf_mono (Finset.map_subset_map.mpr hAB)
  have hf_ws' : IsWeaklySubmodular f' γ := by
    intro A C hAC
    let A₀ : Finset U := A.map e.symm.toEmbedding
    let C₀ : Finset U := C.map e.symm.toEmbedding
    have hAC₀ : A₀ ⊆ C₀ := Finset.map_subset_map.mpr hAC
    have hmr_map : ∀ x : Fin (Fintype.card U),
        marginalReturn f' x A = marginalReturn f (e.symm x) A₀ := by
      intro x
      simp only [marginalReturn_def, f', A₀, Finset.map_insert, Equiv.coe_toEmbedding]
    have hsdiff_map : C₀ \ A₀ = (C \ A).map e.symm.toEmbedding := by
      ext y
      simp only [C₀, A₀, Finset.mem_sdiff, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨⟨x, hxC, rfl⟩, hyA⟩
        exact ⟨x, ⟨hxC, fun hxA ↦ hyA ⟨x, hxA, rfl⟩⟩, rfl⟩
      · rintro ⟨x, ⟨hxC, hxA⟩, rfl⟩
        refine ⟨⟨x, hxC, rfl⟩, fun ⟨x', hx'A, hx'eq⟩ ↦ ?_⟩
        exact hxA (e.symm.injective hx'eq ▸ hx'A)
    have hsum_eq : ∑ x ∈ C \ A, marginalReturn f' x A = ∑ y ∈ C₀ \ A₀, marginalReturn f y A₀ := by
      rw [hsdiff_map, Finset.sum_map]
      exact Finset.sum_congr rfl fun x _ ↦ hmr_map x
    rw [hsum_eq]
    exact hf_ws hAC₀
  have hcoe_map_symm : ∀ T : Finset (Fin (Fintype.card U)),
      ((T.map e.symm.toEmbedding : Finset U) : Set U) =
        e.symm '' (T : Set (Fin (Fintype.card U))) := by
    intro T
    ext y
    simp
  have hM'_indep_iff : ∀ T : Finset (Fin (Fintype.card U)),
      M'.Indep (T : Set (Fin (Fintype.card U))) ↔
        M.Indep ((T.map e.symm.toEmbedding : Finset U) : Set U) := by
    intro T
    rw [Matroid.mapEquiv_indep_iff, hcoe_map_symm]
  have himage_eq :
      f' '' {T : Finset (Fin (Fintype.card U)) | M'.Indep (T : Set (Fin (Fintype.card U)))} =
        f '' {T : Finset U | M.Indep (T : Set U)} := by
    ext v
    constructor
    · rintro ⟨T, hT, rfl⟩
      exact ⟨T.map e.symm.toEmbedding, (hM'_indep_iff T).mp hT, rfl⟩
    · rintro ⟨T, hT, rfl⟩
      have hT_back : (T.map e.toEmbedding).map e.symm.toEmbedding = T := by
        ext y
        simp
      refine ⟨T.map e.toEmbedding, (hM'_indep_iff _).mpr (by rwa [hT_back]), ?_⟩
      simp [f', hT_back]
  have hopt_eq : matroidOpt M' f' = matroidOpt M f := by
    rw [matroidOpt_def, matroidOpt_def, himage_eq]
  have hopt' : 0 < matroidOpt M' f' := hopt_eq.symm ▸ hopt
  have hS' : IsForwardGreedySeq M' f' r S' := by
    refine ⟨by simp [S', hS.init], fun t ht1 htr ↦ ?_⟩
    obtain ⟨s, hs_not, hs_ind, hs_max, hs_eq⟩ := hS.step ht1 htr
    have hback : (S' (t - 1)).map e.symm.toEmbedding = S (t - 1) := by
      ext y
      simp [S']
    have hs'_not : e s ∉ S' (t - 1) := by
      simp [S', hs_not]
    have hs'_ind : M'.Indep (insert (e s) (S' (t - 1)) : Set (Fin (Fintype.card U))) := by
      rw [← Finset.coe_insert, hM'_indep_iff, Finset.map_insert, Equiv.coe_toEmbedding,
        e.symm_apply_apply, hback, Finset.coe_insert]
      exact hs_ind
    refine ⟨e s, hs'_not, hs'_ind, fun x hx_not hx_ind ↦ ?_, ?_⟩
    · have hx_symm_not : e.symm x ∉ S (t - 1) := by
        intro hxS
        exact hx_not (Finset.mem_map.mpr ⟨e.symm x, hxS, by simp⟩)
      have hx_symm_ind : M.Indep (insert (e.symm x) (S (t - 1)) : Set U) := by
        rw [← Finset.coe_insert, hM'_indep_iff, Finset.map_insert, Equiv.coe_toEmbedding,
          hback, Finset.coe_insert] at hx_ind
        exact hx_ind
      have hle := hs_max (e.symm x) hx_symm_not hx_symm_ind
      have hmr_x : marginalReturn f' x (S' (t - 1)) = marginalReturn f (e.symm x) (S (t - 1)) := by
        simp [marginalReturn_def, f', Finset.map_insert, hback]
      have hmr_s : marginalReturn f' (e s) (S' (t - 1)) = marginalReturn f s (S (t - 1)) := by
        simp [marginalReturn_def, f', Finset.map_insert, hback]
      rw [hmr_x, hmr_s]
      exact hle
    · simp [S', hs_eq]
  have hSr' : f' (S' r) = f (S r) := by
    have hback : (S' r).map e.symm.toEmbedding = S r := by
      ext y
      simp [S']
    simp [f', hback]
  refine ⟨Fin (Fintype.card U), inferInstance, inferInstance, M', f', S',
    hE', hr', hf0', hf_mono', hf_ws', hopt', hS', ?_⟩
  rw [hSr', hopt_eq]

/-- Auxiliary quadratic polynomial `B_γ = 2 - γ + γ ^ 2` appearing in the approximation bounds. -/
def polyB (γ : ℝ) : ℝ := 2 - γ + γ ^ 2

/-- Definitional equality for `polyB`. -/
theorem polyB_def (γ : ℝ) : polyB γ = 2 - γ + γ ^ 2 := rfl

/-- `polyB γ` is always positive. -/
theorem polyB_pos (γ : ℝ) : 0 < polyB γ := by
  rw [polyB_def]
  nlinarith [sq_nonneg (γ - 1 / 2)]

/-- `polyB γ ≤ 2` whenever `0 ≤ γ ≤ 1`. -/
theorem polyB_le_two {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : polyB γ ≤ 2 := by
  rw [polyB_def]
  nlinarith

/-- Lower bound `7 / 4 ≤ polyB γ` for all `γ : ℝ`. -/
theorem seven_fourths_le_polyB (γ : ℝ) : 7 / 4 ≤ polyB γ := by
  rw [polyB_def]
  nlinarith [sq_nonneg (γ - 1 / 2)]

end MatroidOptAndRatio

/-! ### C. Section 3 Partition Matroid and Greedy-Forcing Template -/

section PartitionTemplate

open scoped Function

/-- Disjoint union ground type `G ⊎ B ⊎ E` for the upper-bound construction: `.inl i` represents
good element `g_i`, `.inr (.inl i)` represents bad element `b_i`, and `.inr (.inr j)` represents
auxiliary element `e_j`. -/
abbrev UpperGround (k N : ℕ) := Fin k ⊕ Fin k ⊕ Fin N

/-- The set `G` of `k` good elements in `UpperGround k N`. -/
def goodSet (k N : ℕ) : Finset (UpperGround k N) :=
  Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

/-- The set `B` of `k` bad elements in `UpperGround k N`. -/
def badSet (k N : ℕ) : Finset (UpperGround k N) :=
  Finset.univ.map
    ⟨fun i ↦ Sum.inr (Sum.inl i), fun _ _ h ↦ Sum.inl_injective (Sum.inr_injective h)⟩

/-- The set `E` of `N` auxiliary elements in `UpperGround k N`. -/
def auxSet (k N : ℕ) : Finset (UpperGround k N) :=
  Finset.univ.map
    ⟨fun j ↦ Sum.inr (Sum.inr j), fun _ _ h ↦ Sum.inr_injective (Sum.inr_injective h)⟩

/-- Membership characterization for `goodSet k N`. -/
@[simp, grind =]
theorem mem_goodSet_iff {k N : ℕ} {x : UpperGround k N} :
    x ∈ goodSet k N ↔ ∃ i : Fin k, x = Sum.inl i := by
  simp [goodSet, eq_comm]

/-- Membership characterization for `badSet k N`. -/
@[simp, grind =]
theorem mem_badSet_iff {k N : ℕ} {x : UpperGround k N} :
    x ∈ badSet k N ↔ ∃ i : Fin k, x = Sum.inr (Sum.inl i) := by
  simp only [badSet, Finset.mem_map, Finset.mem_univ, true_and]
  exact exists_congr fun _ ↦ eq_comm

/-- Membership characterization for `auxSet k N`. -/
@[simp, grind =]
theorem mem_auxSet_iff {k N : ℕ} {x : UpperGround k N} :
    x ∈ auxSet k N ↔ ∃ j : Fin N, x = Sum.inr (Sum.inr j) := by
  simp only [auxSet, Finset.mem_map, Finset.mem_univ, true_and]
  exact exists_congr fun _ ↦ eq_comm

/-- `goodSet k N` and `badSet k N` are disjoint. -/
theorem disjoint_goodSet_badSet (k N : ℕ) : Disjoint (goodSet k N) (badSet k N) := by
  refine Finset.disjoint_left.mpr fun x hx hy ↦ ?_
  rcases x with i | (i | j) <;> simp at hx hy

/-- `goodSet k N` and `auxSet k N` are disjoint. -/
theorem disjoint_goodSet_auxSet (k N : ℕ) : Disjoint (goodSet k N) (auxSet k N) := by
  refine Finset.disjoint_left.mpr fun x hx hy ↦ ?_
  rcases x with i | (i | j) <;> simp at hx hy

/-- `badSet k N` and `auxSet k N` are disjoint. -/
theorem disjoint_badSet_auxSet (k N : ℕ) : Disjoint (badSet k N) (auxSet k N) := by
  refine Finset.disjoint_left.mpr fun x hx hy ↦ ?_
  rcases x with i | (i | j) <;> simp at hx hy

/-- `goodSet k N`, `badSet k N`, and `auxSet k N` partition `Finset.univ`. -/
theorem goodSet_union_badSet_union_auxSet (k N : ℕ) :
    goodSet k N ∪ badSet k N ∪ auxSet k N = Finset.univ := by
  ext x
  rcases x with i | (i | j) <;> simp

/-- Cardinality of `goodSet k N` is `k`. -/
@[simp]
theorem card_goodSet (k N : ℕ) : (goodSet k N).card = k := by
  simp [goodSet]

/-- Cardinality of `badSet k N` is `k`. -/
@[simp]
theorem card_badSet (k N : ℕ) : (badSet k N).card = k := by
  simp [badSet]

/-- Cardinality of `auxSet k N` is `N`. -/
@[simp]
theorem card_auxSet (k N : ℕ) : (auxSet k N).card = N := by
  simp [auxSet]

private lemma pairwise_disjoint_badGoodBlocks (k N : ℕ) :
    Pairwise (Disjoint on
      Sum.elim (fun i : Fin k ↦ ({Sum.inl i, Sum.inr (Sum.inl i)} : Set (UpperGround k N)))
        (fun j : Fin N ↦ ({Sum.inr (Sum.inr j)} : Set (UpperGround k N)))) := by
  intro a b hab
  rcases a with i₁ | j₁ <;> rcases b with i₂ | j₂
  · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> simp_all
  · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rcases hx₁ with rfl | rfl <;> simp_all
  · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rcases hx₂ with rfl | rfl <;> simp_all
  · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    simp_all

/-- Partition matroid on `UpperGround k N` consisting of the `k` paired good/bad blocks
`{g_i, b_i}` and `N` singleton auxiliary blocks `{e_j}`, each of capacity `1`. -/
def badGoodPartitionMatroid (k N : ℕ) : Matroid (UpperGround k N) :=
  Matroid.partitionMatroid Set.univ
    (Sum.elim (fun i : Fin k ↦ {Sum.inl i, Sum.inr (Sum.inl i)})
      (fun j : Fin N ↦ {Sum.inr (Sum.inr j)}))
    (fun _ ↦ 1) (by
      intro a b hab
      rcases a with i₁ | j₁ <;> rcases b with i₂ | j₂
      · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> simp_all
      · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
        rcases hx₁ with rfl | rfl <;> simp_all
      · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
        rcases hx₂ with rfl | rfl <;> simp_all
      · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
        simp_all)

/-- The ground set of `badGoodPartitionMatroid k N` is `Set.univ`. -/
@[simp, grind =]
theorem badGoodPartitionMatroid_ground (k N : ℕ) :
    (badGoodPartitionMatroid k N).E = Set.univ := rfl

/-- A subset `I` is independent in `badGoodPartitionMatroid k N` if and only if it contains at
most one element from each paired block `{g_i, b_i}`. -/
@[simp, grind =]
theorem badGoodPartitionMatroid_indep_iff {k N : ℕ} {I : Set (UpperGround k N)} :
    (badGoodPartitionMatroid k N).Indep I ↔
      ∀ i : Fin k, ¬ (Sum.inl i ∈ I ∧ Sum.inr (Sum.inl i) ∈ I) := by
  have hcov : Set.univ ⊆ ⋃ b : Fin k ⊕ Fin N,
      Sum.elim (fun i : Fin k ↦ ({Sum.inl i, Sum.inr (Sum.inl i)} : Set (UpperGround k N)))
        (fun j : Fin N ↦ ({Sum.inr (Sum.inr j)} : Set (UpperGround k N))) b := by
    intro x _
    rcases x with i | (i | j)
    · exact Set.mem_iUnion.mpr ⟨Sum.inl i, Set.mem_insert _ _⟩
    · exact Set.mem_iUnion.mpr ⟨Sum.inl i, Set.mem_insert_of_mem _ rfl⟩
    · exact Set.mem_iUnion.mpr ⟨Sum.inr j, rfl⟩
  rw [badGoodPartitionMatroid, Matroid.partitionMatroid_indep_iff_of_subset hcov,
    and_iff_right (Set.subset_univ I)]
  constructor
  · intro hcap i ⟨hg, hb⟩
    have hle := hcap (Sum.inl i)
    simp only [Sum.elim_inl, Nat.cast_one, Set.encard_le_one_iff] at hle
    have h1 : Sum.inl i ∈ I ∩ ({Sum.inl i, Sum.inr (Sum.inl i)} : Set (UpperGround k N)) :=
      ⟨hg, Set.mem_insert _ _⟩
    have h2 : Sum.inr (Sum.inl i) ∈
        I ∩ ({Sum.inl i, Sum.inr (Sum.inl i)} : Set (UpperGround k N)) :=
      ⟨hb, Set.mem_insert_of_mem _ rfl⟩
    exact absurd (hle _ _ h1 h2) (by simp)
  · intro hpair b
    rcases b with i | j
    · simp only [Sum.elim_inl, Nat.cast_one, Set.encard_le_one_iff]
      intro x y ⟨hxI, hxB⟩ ⟨hyI, hyB⟩
      rcases hxB with rfl | rfl <;> rcases hyB with rfl | rfl
      · rfl
      · exact absurd ⟨hxI, hyI⟩ (hpair i)
      · exact absurd ⟨hyI, hxI⟩ (hpair i)
      · rfl
    · simp only [Sum.elim_inr, Nat.cast_one]
      exact (Set.encard_le_encard Set.inter_subset_right).trans (by simp)

/-- The set `goodSet k N ∪ auxSet k N` is independent in `badGoodPartitionMatroid k N`. -/
theorem badGoodPartitionMatroid_indep_goodSet_union_auxSet (k N : ℕ) :
    (badGoodPartitionMatroid k N).Indep ((goodSet k N ∪ auxSet k N : Finset _) : Set _) := by
  rw [badGoodPartitionMatroid_indep_iff]
  intro i ⟨_, hb⟩
  simp at hb

/-- The rank of `badGoodPartitionMatroid k N` is `k + N`. -/
theorem badGoodPartitionMatroid_rank (k N : ℕ) :
    (badGoodPartitionMatroid k N).rank = k + N := by
  refine le_antisymm ?_ ?_
  · have hle := Matroid.partitionMatroid_rank_le Set.univ
      (Sum.elim (fun i : Fin k ↦ ({Sum.inl i, Sum.inr (Sum.inl i)} : Set (UpperGround k N)))
        (fun j : Fin N ↦ ({Sum.inr (Sum.inr j)} : Set (UpperGround k N))))
      (fun _ ↦ 1) (pairwise_disjoint_badGoodBlocks k N)
    simpa [badGoodPartitionMatroid] using hle
  · have hInd := badGoodPartitionMatroid_indep_goodSet_union_auxSet k N
    have hcard : (goodSet k N ∪ auxSet k N).card = k + N := by
      rw [Finset.card_union_of_disjoint (disjoint_goodSet_auxSet k N),
        card_goodSet, card_auxSet]
    have hrk := hInd.rk_eq_ncard
    rw [Finset.coe_union, ← Finset.coe_union, Set.ncard_coe_finset, hcard] at hrk
    rw [← hrk]
    exact Matroid.rk_le_rank _ _

/-- Template objective function `f_{w, H}(S) = w * |S ∩ B| + H(|S ∩ G|, |S ∩ E|)` on
`UpperGround k N`. -/
def templateObj (k N : ℕ) (w : ℝ) (H : ℕ → ℕ → ℝ) (S : Finset (UpperGround k N)) : ℝ :=
  w * ((S ∩ badSet k N).card : ℝ) + H (S ∩ goodSet k N).card (S ∩ auxSet k N).card

/-- Definitional equality for `templateObj`. -/
theorem templateObj_def (k N : ℕ) (w : ℝ) (H : ℕ → ℕ → ℝ) :
    templateObj k N w H = fun S ↦
      w * ((S ∩ badSet k N).card : ℝ) + H (S ∩ goodSet k N).card (S ∩ auxSet k N).card :=
  rfl

/-- Pointwise evaluation of `templateObj`. -/
@[simp]
theorem templateObj_apply (k N : ℕ) (w : ℝ) (H : ℕ → ℕ → ℝ)
    (S : Finset (UpperGround k N)) :
    templateObj k N w H S =
      w * ((S ∩ badSet k N).card : ℝ) + H (S ∩ goodSet k N).card (S ∩ auxSet k N).card :=
  rfl

/-- Value of `templateObj` on the bad-and-auxiliary base `badSet k N ∪ auxSet k N`. -/
theorem templateObj_bad_union_aux (k N : ℕ) (w : ℝ) (H : ℕ → ℕ → ℝ) :
    templateObj k N w H (badSet k N ∪ auxSet k N) = w * k + H 0 N := by
  have hb : (badSet k N ∪ auxSet k N) ∩ badSet k N = badSet k N := by
    ext x
    rcases x with i | (i | j) <;> simp
  have hg : (badSet k N ∪ auxSet k N) ∩ goodSet k N = ∅ := by
    ext x
    rcases x with i | (i | j) <;> simp
  have ha : (badSet k N ∪ auxSet k N) ∩ auxSet k N = auxSet k N := by
    ext x
    rcases x with i | (i | j) <;> simp
  rw [templateObj_apply, hb, hg, ha, card_badSet, Finset.card_empty, card_auxSet]

/-- Value of `templateObj` on the good-and-auxiliary base `goodSet k N ∪ auxSet k N`. -/
theorem templateObj_good_union_aux (k N : ℕ) (w : ℝ) (H : ℕ → ℕ → ℝ) :
    templateObj k N w H (goodSet k N ∪ auxSet k N) = H k N := by
  have hb : (goodSet k N ∪ auxSet k N) ∩ badSet k N = ∅ := by
    ext x
    rcases x with i | (i | j) <;> simp
  have hg : (goodSet k N ∪ auxSet k N) ∩ goodSet k N = goodSet k N := by
    ext x
    rcases x with i | (i | j) <;> simp
  have ha : (goodSet k N ∪ auxSet k N) ∩ auxSet k N = auxSet k N := by
    ext x
    rcases x with i | (i | j) <;> simp
  rw [templateObj_apply, hb, hg, ha, Finset.card_empty, Nat.cast_zero, mul_zero, zero_add,
    card_goodSet, card_auxSet]

private lemma inter_bad_good_aux_of_subset_bad {k N : ℕ} {A : Finset (UpperGround k N)}
    (hA : A ⊆ badSet k N) :
    A ∩ badSet k N = A ∧ A ∩ goodSet k N = ∅ ∧ A ∩ auxSet k N = ∅ := by
  refine ⟨Finset.inter_eq_left.mpr hA, ?_, ?_⟩
  · exact Finset.disjoint_iff_inter_eq_empty.mp
      ((disjoint_goodSet_badSet k N).symm.mono_left hA)
  · exact Finset.disjoint_iff_inter_eq_empty.mp
      ((disjoint_badSet_auxSet k N).mono_left hA)

/-- If `0 < w`, `H 0 0 = 0`, `H 1 0 = 0`, and `H 0 1 < w`, then any standard forward greedy
sequence of length `k + N` for `templateObj k N w H` over `badGoodPartitionMatroid k N` ends at
`badSet k N ∪ auxSet k N`. -/
theorem isForwardGreedySeq_templateObj_terminal {k N : ℕ} {w : ℝ} {H : ℕ → ℕ → ℝ}
    {S : ℕ → Finset (UpperGround k N)}
    (hw : 0 < w) (h00 : H 0 0 = 0) (h10 : H 1 0 = 0) (h01 : H 0 1 < w)
    (hS : IsForwardGreedySeq (badGoodPartitionMatroid k N) (templateObj k N w H) (k + N) S) :
    S (k + N) = badSet k N ∪ auxSet k N := by
  have hprefix_bad : ∀ t ≤ k, S t ⊆ badSet k N := by
    intro t ht
    induction t with
    | zero =>
      simp [hS.init]
    | succ t' ih =>
      have ht'k : t' < k := ht
      have ht'_sub : S t' ⊆ badSet k N := ih (Nat.le_of_lt ht'k)
      have hcard_lt : (S t').card < (badSet k N).card := by
        rw [hS.card_eq (Nat.le_of_lt (lt_of_lt_of_le ht'k (Nat.le_add_right k N))), card_badSet]
        exact ht'k
      obtain ⟨b₀, hb₀_bad, hb₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      have hb₀_ind : (badGoodPartitionMatroid k N).Indep (insert b₀ (S t') : Set _) := by
        rw [badGoodPartitionMatroid_indep_iff]
        intro i ⟨hg, _⟩
        rcases Set.mem_insert_iff.mp hg with h_eq | h_mem
        · rw [← h_eq] at hb₀_bad
          simp at hb₀_bad
        · have hmem_bad := ht'_sub (Finset.mem_coe.mp h_mem)
          simp at hmem_bad
      have hS_parts := inter_bad_good_aux_of_subset_bad ht'_sub
      have hf_St' : templateObj k N w H (S t') = w * (S t').card := by
        rw [templateObj_apply, hS_parts.1, hS_parts.2.1, hS_parts.2.2,
          Finset.card_empty, h00, add_zero]
      have hb₀_sub : insert b₀ (S t') ⊆ badSet k N :=
        Finset.insert_subset_iff.mpr ⟨hb₀_bad, ht'_sub⟩
      have hins_parts := inter_bad_good_aux_of_subset_bad hb₀_sub
      have hf_ins : templateObj k N w H (insert b₀ (S t')) = w * ((S t').card + 1) := by
        rw [templateObj_apply, hins_parts.1, hins_parts.2.1, hins_parts.2.2,
          Finset.card_empty, h00, add_zero, Finset.card_insert_of_notMem hb₀_not, Nat.cast_add,
          Nat.cast_one]
      have hmr_b₀ : marginalReturn (templateObj k N w H) b₀ (S t') = w := by
        rw [marginalReturn_def, hf_ins, hf_St']
        ring
      have ht1 : 1 ≤ t' + 1 := Nat.succ_pos t'
      have htr : t' + 1 ≤ k + N := ht.trans (Nat.le_add_right k N)
      let s := greedyStepElem hS ht1 htr
      have hs_not : s ∉ S t' := by
        simpa only [Nat.add_sub_cancel] using greedyStepElem_notMem hS ht1 htr
      have hs_max : w ≤ marginalReturn (templateObj k N w H) s (S t') := by
        have hle := greedyStepElem_max hS ht1 htr hb₀_not hb₀_ind
        simpa only [Nat.add_sub_cancel, hmr_b₀] using hle
      have hs_step : S (t' + 1) = insert s (S t') := by
        simpa only [Nat.add_sub_cancel] using greedySeq_eq_insert_greedyStepElem hS ht1 htr
      rw [hs_step]
      refine Finset.insert_subset_iff.mpr ⟨?_, ht'_sub⟩
      rcases hxs : s with i | (i | j)
      · have hs_not_bad : s ∉ badSet k N := by simp [hxs]
        have hs_not_aux : s ∉ auxSet k N := by simp [hxs]
        have hs_good : s ∈ goodSet k N := by simp [hxs]
        have h1 : insert s (S t') ∩ badSet k N = S t' := by
          rw [Finset.insert_inter_of_notMem hs_not_bad, hS_parts.1]
        have h2 : insert s (S t') ∩ goodSet k N = {s} := by
          rw [Finset.insert_inter_of_mem hs_good, hS_parts.2.1]
          rfl
        have h3 : insert s (S t') ∩ auxSet k N = ∅ := by
          rw [Finset.insert_inter_of_notMem hs_not_aux, hS_parts.2.2]
        have hmr_s : marginalReturn (templateObj k N w H) s (S t') = 0 := by
          rw [marginalReturn_def, templateObj_apply, h1, h2, h3, Finset.card_singleton,
            Finset.card_empty, h10, add_zero, hf_St', sub_self]
        linarith
      · simp
      · have hs_not_bad : s ∉ badSet k N := by simp [hxs]
        have hs_not_good : s ∉ goodSet k N := by simp [hxs]
        have hs_aux : s ∈ auxSet k N := by simp [hxs]
        have h1 : insert s (S t') ∩ badSet k N = S t' := by
          rw [Finset.insert_inter_of_notMem hs_not_bad, hS_parts.1]
        have h2 : insert s (S t') ∩ goodSet k N = ∅ := by
          rw [Finset.insert_inter_of_notMem hs_not_good, hS_parts.2.1]
        have h3 : insert s (S t') ∩ auxSet k N = {s} := by
          rw [Finset.insert_inter_of_mem hs_aux, hS_parts.2.2]
          rfl
        have hmr_s : marginalReturn (templateObj k N w H) s (S t') = H 0 1 := by
          rw [marginalReturn_def, templateObj_apply, h1, h2, h3, Finset.card_empty,
            Finset.card_singleton, hf_St', add_sub_cancel_left]
        linarith
  have hSk_sub : S k ⊆ badSet k N := hprefix_bad k le_rfl
  have hSk_eq : S k = badSet k N := by
    refine Finset.eq_of_subset_of_card_le hSk_sub ?_
    rw [hS.card_eq (Nat.le_add_right k N), card_badSet]
  have hbad_sub : badSet k N ⊆ S (k + N) := by
    rw [← hSk_eq]
    exact hS.mono (Nat.le_add_right k N) le_rfl
  have hterm_ind : (badGoodPartitionMatroid k N).Indep (S (k + N) : Set _) :=
    hS.indep le_rfl
  have hterm_sub : S (k + N) ⊆ badSet k N ∪ auxSet k N := by
    intro x hx
    rcases x with i | (i | j)
    · have hb_mem : Sum.inr (Sum.inl i) ∈ S (k + N) := hbad_sub (by simp)
      exfalso
      exact (badGoodPartitionMatroid_indep_iff.mp hterm_ind) i ⟨hx, hb_mem⟩
    · simp
    · simp
  refine Finset.eq_of_subset_of_card_le hterm_sub ?_
  rw [hS.card_eq le_rfl, Finset.card_union_of_disjoint (disjoint_badSet_auxSet k N),
    card_badSet, card_auxSet]

/-- Upper bound on `greedyApproxRatio γ (k + N)` from any valid monotone `γ`-weakly submodular
instance of `templateObj k N w H` with `0 < w`, `H 0 0 = 0`, `H 1 0 = 0`, `H 0 1 < w`, and
`0 < H k N`. -/
theorem greedyApproxRatio_le_of_templateObj {k N : ℕ} {γ w : ℝ} {H : ℕ → ℕ → ℝ}
    (hw : 0 < w) (h00 : H 0 0 = 0) (h10 : H 1 0 = 0) (h01 : H 0 1 < w)
    (hmono : Monotone (templateObj k N w H))
    (hws : IsWeaklySubmodular (templateObj k N w H) γ)
    (hHpos : 0 < H k N) :
    greedyApproxRatio γ (k + N) ≤ (w * k + H 0 N) / H k N := by
  let M := badGoodPartitionMatroid k N
  let f := templateObj k N w H
  have hf0 : f ∅ = 0 := by simp [f, h00]
  have hr : M.rank = k + N := badGoodPartitionMatroid_rank k N
  have hopt_ge : H k N ≤ matroidOpt M f := by
    rw [← templateObj_good_union_aux k N w H]
    exact le_matroidOpt_of_indep (badGoodPartitionMatroid_indep_goodSet_union_auxSet k N)
  have hopt_pos : 0 < matroidOpt M f := lt_of_lt_of_le hHpos hopt_ge
  obtain ⟨S, hS⟩ := exists_isForwardGreedySeq M f hr
  have hterm : S (k + N) = badSet k N ∪ auxSet k N :=
    isForwardGreedySeq_templateObj_terminal hw h00 h10 h01 hS
  have hf_term : f (S (k + N)) = w * k + H 0 N := by
    rw [hterm]
    exact templateObj_bad_union_aux k N w H
  have hf_nonneg : 0 ≤ f (S (k + N)) := hf0 ▸ hmono (Finset.empty_subset _)
  have hmem : f (S (k + N)) / matroidOpt M f ∈ greedyRatioSet γ (k + N) :=
    ⟨UpperGround k N, inferInstance, inferInstance, M, f, S,
      badGoodPartitionMatroid_ground k N, hr, hf0, hmono, hws, hopt_pos, hS, rfl⟩
  have hle := greedyApproxRatio_le_of_mem hmem
  have hdiv : f (S (k + N)) / matroidOpt M f ≤ (w * k + H 0 N) / H k N := by
    rw [hf_term]
    exact div_le_div_of_nonneg_left (hf_term ▸ hf_nonneg) hHpos hopt_ge
  exact hle.trans hdiv

end PartitionTemplate

end Papers.arxiv_2610_26967

end
