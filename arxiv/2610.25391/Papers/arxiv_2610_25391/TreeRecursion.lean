module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2610_25391.ColoringCore
public import Papers.arxiv_2610_25391.DegeneracyRecoloring
public import Papers.arxiv_2610_25391.TreePaths
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Tree-Coloring Marginal Recursion, Feasibility, and Marginal Bounds

Exact tree marginal recursion (`treeRecWeight`, `treeRecZ`, `treeRecStep`), greedy list-coloring
feasibility extension under degree slack, root-branch coloring decomposition
(`card_tree_properListColorings_filter_root`), exact marginal recursion (`tree_marginal_recursion`),
non-root and root marginal bounds (`tree_nonroot_marginal_le`, `tree_root_marginal_bounds`), and
root-subtree joint marginal and covariance identities (`unpinnedJointMarginal_root_subtree`,
`tree_cov_root_subtree_eq_sum`) for `arXiv:2610.25391v2`.

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Source correspondence

`section/coupling-independence.tex` and
`appendix/CLMM-clarification.tex` (`arXiv:2610.25391v2`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25391

open scoped BigOperators
open Finset SimpleGraph

/-! ### Exact Tree-Coloring Marginal Recursion and Universal Bounds -/

section TreeRecursion

/-- Exact tree marginal recursion weight: `1_{c ∈ L} ∏_{w ∈ I} (1 - p w c)`. -/
noncomputable def treeRecWeight {q : ℕ} (L : Finset (Fin q)) {ι : Type*} (I : Finset ι)
    (p : ι → Fin q → ℝ) (c : Fin q) : ℝ :=
  if c ∈ L then ∏ w ∈ I, (1 - p w c) else 0

lemma treeRecWeight_def {q : ℕ} (L : Finset (Fin q)) {ι : Type*} (I : Finset ι)
    (p : ι → Fin q → ℝ) (c : Fin q) :
    treeRecWeight L I p c = if c ∈ L then ∏ w ∈ I, (1 - p w c) else 0 := rfl

/-- Partition function `Z` of `treeRecStep`. -/
noncomputable def treeRecZ {q : ℕ} (L : Finset (Fin q)) {ι : Type*} (I : Finset ι)
    (p : ι → Fin q → ℝ) : ℝ :=
  ∑ c : Fin q, treeRecWeight L I p c

lemma treeRecZ_def {q : ℕ} (L : Finset (Fin q)) {ι : Type*} (I : Finset ι)
    (p : ι → Fin q → ℝ) : treeRecZ L I p = ∑ c : Fin q, treeRecWeight L I p c := rfl

/-- Normalized marginal `treeRecStep L I p c = treeRecWeight L I p c / treeRecZ L I p`. -/
noncomputable def treeRecStep {q : ℕ} (L : Finset (Fin q)) {ι : Type*} (I : Finset ι)
    (p : ι → Fin q → ℝ) (c : Fin q) : ℝ :=
  treeRecWeight L I p c / treeRecZ L I p

lemma treeRecStep_def {q : ℕ} (L : Finset (Fin q)) {ι : Type*} (I : Finset ι)
    (p : ι → Fin q → ℝ) (c : Fin q) :
    treeRecStep L I p c = treeRecWeight L I p c / treeRecZ L I p := rfl

lemma treeRecZ_eq_sum_mem {q : ℕ} (L : Finset (Fin q)) {ι : Type*} (I : Finset ι)
    (p : ι → Fin q → ℝ) : treeRecZ L I p = ∑ c ∈ L, ∏ w ∈ I, (1 - p w c) := by
  simp [treeRecZ, treeRecWeight, Finset.sum_ite_mem]

lemma treeRecWeight_nonneg {q : ℕ} (L : Finset (Fin q)) {ι : Type*} (I : Finset ι)
    {p : ι → Fin q → ℝ} (hp : ∀ w ∈ I, ∀ c, p w c ≤ 1) (c : Fin q) :
    0 ≤ treeRecWeight L I p c := by
  rw [treeRecWeight_def]; split_ifs
  · exact Finset.prod_nonneg fun w hw ↦ sub_nonneg.mpr (hp w hw c)
  · exact le_rfl

lemma treeRecWeight_le_one {q : ℕ} (L : Finset (Fin q)) {ι : Type*} (I : Finset ι)
    {p : ι → Fin q → ℝ} {c : Fin q}
    (hp0 : ∀ w ∈ I, 0 ≤ p w c) (hp1 : ∀ w ∈ I, p w c ≤ 1) :
    treeRecWeight L I p c ≤ 1 := by
  rw [treeRecWeight_def]; split_ifs
  · exact Finset.prod_le_one₀ (fun w hw ↦ sub_nonneg.mpr (hp1 w hw))
      (fun w hw ↦ sub_le_self 1 (hp0 w hw))
  · exact zero_le_one

/-- Lower bound on `treeRecWeight` from a uniform upper bound `p w c ≤ t ≤ 1`. -/
theorem treeRecWeight_ge_pow {q : ℕ} {L : Finset (Fin q)} {ι : Type*} (I : Finset ι)
    {p : ι → Fin q → ℝ} {c : Fin q} (hc : c ∈ L) {t : ℝ} (ht : t ≤ 1)
    (hp : ∀ w ∈ I, p w c ≤ t) : (1 - t) ^ I.card ≤ treeRecWeight L I p c := by
  rw [treeRecWeight_def]; simp only [hc, ↓reduceIte]
  calc (1 - t) ^ I.card = ∏ _w ∈ I, (1 - t) := by rw [Finset.prod_const]
    _ ≤ ∏ w ∈ I, (1 - p w c) := Finset.prod_le_prod₀
        (fun _ _ ↦ sub_nonneg.mpr ht) fun w hw ↦ sub_le_sub_left (hp w hw) 1

/-- Union-bound lower estimate `1 - ∑_{w ∈ I} f(w) ≤ ∏_{w ∈ I} (1 - f(w))` for `f(w) ∈ [0, 1]`. -/
lemma union_bound_prod_one_sub {ι : Type*} (I : Finset ι) {f : ι → ℝ}
    (hf0 : ∀ w ∈ I, 0 ≤ f w) (hf1 : ∀ w ∈ I, f w ≤ 1) :
    1 - ∑ w ∈ I, f w ≤ ∏ w ∈ I, (1 - f w) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.prod_insert has]
    have ha0 := hf0 a (Finset.mem_insert_self a s)
    have ha1 := hf1 a (Finset.mem_insert_self a s)
    have ih' := ih (fun w hw ↦ hf0 w (Finset.mem_insert_of_mem hw))
      (fun w hw ↦ hf1 w (Finset.mem_insert_of_mem hw))
    have hprod : 0 ≤ ∏ w ∈ s, (1 - f w) :=
      Finset.prod_nonneg fun w hw ↦ sub_nonneg.mpr (hf1 w (Finset.mem_insert_of_mem hw))
    nlinarith [mul_nonneg ha0
      (Finset.sum_nonneg fun w hw ↦ hf0 w (Finset.mem_insert_of_mem hw))]

lemma treeRecZ_ge_sub_card {q : ℕ} (L : Finset (Fin q)) {ι : Type*} (I : Finset ι)
    {p : ι → Fin q → ℝ} (hp0 : ∀ w ∈ I, ∀ c, 0 ≤ p w c) (hp1 : ∀ w ∈ I, ∀ c, p w c ≤ 1)
    (hsum : ∀ w ∈ I, ∑ c : Fin q, p w c ≤ 1) : (L.card : ℝ) - (I.card : ℝ) ≤ treeRecZ L I p := by
  rw [treeRecZ_eq_sum_mem]
  have h1 := Finset.sum_le_sum (s := L) fun c _ ↦
    union_bound_prod_one_sub I (fun w hw ↦ hp0 w hw c) (fun w hw ↦ hp1 w hw c)
  have h3 : ∑ w ∈ I, ∑ c ∈ L, p w c ≤ (I.card : ℝ) := by
    calc ∑ w ∈ I, ∑ c ∈ L, p w c
        ≤ ∑ w ∈ I, (1 : ℝ) := Finset.sum_le_sum fun w hw ↦
          (Finset.sum_le_univ_sum_of_nonneg fun c ↦ hp0 w hw c).trans (hsum w hw)
      _ = (I.card : ℝ) := by simp
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_comm] at h1
  linarith

/-- Upper bound `treeRecZ L I p ≤ |L|` whenever child marginals lie in `[0, 1]`. -/
theorem treeRecZ_le_card {q : ℕ} (L : Finset (Fin q)) {ι : Type*} (I : Finset ι)
    {p : ι → Fin q → ℝ} (hp0 : ∀ w ∈ I, ∀ c, 0 ≤ p w c) (hp1 : ∀ w ∈ I, ∀ c, p w c ≤ 1) :
    treeRecZ L I p ≤ (L.card : ℝ) := by
  rw [treeRecZ_eq_sum_mem]
  calc ∑ c ∈ L, ∏ w ∈ I, (1 - p w c)
      ≤ ∑ _c ∈ L, (1 : ℝ) := Finset.sum_le_sum fun c _ ↦
        Finset.prod_le_one₀ (fun w hw ↦ sub_nonneg.mpr (hp1 w hw c))
          (fun w hw ↦ sub_le_self 1 (hp0 w hw c))
    _ = (L.card : ℝ) := by simp

lemma treeRecStep_le_inv_Z {q : ℕ} (L : Finset (Fin q)) {ι : Type*} (I : Finset ι)
    {p : ι → Fin q → ℝ} (hp0 : ∀ w ∈ I, ∀ c, 0 ≤ p w c) (hp1 : ∀ w ∈ I, ∀ c, p w c ≤ 1)
    (hZ : 0 < treeRecZ L I p) (c : Fin q) : treeRecStep L I p c ≤ 1 / treeRecZ L I p :=
  div_le_div_of_nonneg_right
    (treeRecWeight_le_one L I (fun w hw ↦ hp0 w hw c) (fun w hw ↦ hp1 w hw c)) hZ.le

end TreeRecursion

/-! ### Unpinned Marginal API -/

section UnpinnedMarginalAPI

private lemma card_filter_not_real {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    ((s.filter fun x ↦ ¬ P x).card : ℝ) = (s.card : ℝ) - ((s.filter P).card : ℝ) := by
  have h : ((s.filter P).card : ℝ) + ((s.filter fun x ↦ ¬ P x).card : ℝ) = (s.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := s) P
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

private lemma unpinnedMarginal_eq_div (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset (Fin q)) (v : V) (c : Fin q) :
    unpinnedMarginal G L v c =
      (((properListColorings G L).filter fun f ↦ f v = c).card : ℝ) /
        ((properListColorings G L).card : ℝ) := rfl

private lemma unpinnedJointMarginal_eq_div (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset (Fin q)) (v u : V) (a c : Fin q) :
    unpinnedJointMarginal G L v u a c =
      (((properListColorings G L).filter fun f ↦ f v = a ∧ f u = c).card : ℝ) /
        ((properListColorings G L).card : ℝ) := rfl

private lemma listColoringMarginal_eq_div (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset (Fin q)) (Λ : Finset V) (π : Λ → Fin q) (v : V) (c : Fin q) :
    listColoringMarginal G L Λ π v c =
      (((pinExtensions G L Λ π).filter fun f ↦ f v = c).card : ℝ) /
        ((pinExtensions G L Λ π).card : ℝ) := rfl

private lemma pinExtensions_eq_filter (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset (Fin q)) (Λ : Finset V) (π : Λ → Fin q) :
    pinExtensions G L Λ π = (properListColorings G L).filter fun f ↦ ∀ x : Λ, f x.1 = π x := rfl

lemma unpinnedMarginal_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset (Fin q)) (v : V) (c : Fin q) : 0 ≤ unpinnedMarginal G L v c := by
  rw [unpinnedMarginal_eq_div]; positivity

lemma unpinnedMarginal_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset (Fin q)) (v : V) (c : Fin q) : unpinnedMarginal G L v c ≤ 1 := by
  rw [unpinnedMarginal_eq_div]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (Nat.cast_nonneg _)

/-- Single-site unpinned marginals sum to `1` over `Fin q` on any feasible instance. -/
theorem sum_unpinnedMarginal_eq_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset (Fin q)} (hNe : (properListColorings G L).Nonempty) (v : V) :
    ∑ c : Fin q, unpinnedMarginal G L v c = 1 := by
  simp_rw [unpinnedMarginal_eq_div, ← Finset.sum_div]
  have hsum : (∑ c : Fin q, ((properListColorings G L).filter fun f ↦ f v = c).card) =
      (properListColorings G L).card := by
    simpa [Finset.mem_univ] using (Finset.card_eq_sum_card_fiberwise
      (f := fun f : V → Fin q ↦ f v) (s := properListColorings G L)
      (t := (Finset.univ : Finset (Fin q))) (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [← Nat.cast_sum, hsum, div_self (Nat.cast_pos.mpr (Finset.card_pos.mpr hNe)).ne']

lemma unpinnedMarginal_pos_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset (Fin q)} (hNe : (properListColorings G L).Nonempty) (v : V) (c : Fin q) :
    0 < unpinnedMarginal G L v c ↔ ∃ f ∈ properListColorings G L, f v = c := by
  rw [unpinnedMarginal_eq_div,
    div_pos_iff_of_pos_right (Nat.cast_pos.mpr (Finset.card_pos.mpr hNe)),
    Nat.cast_pos, Finset.card_pos]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f, (Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2⟩,
    fun ⟨f, hf, hfv⟩ ↦ ⟨f, Finset.mem_filter.mpr ⟨hf, hfv⟩⟩⟩

lemma unpinnedJointMarginal_eq_zero_of_marginal_eq_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset (Fin q)} {v u : V} {a : Fin q}
    (h0 : unpinnedMarginal G L v a = 0) (c : Fin q) : unpinnedJointMarginal G L v u a c = 0 := by
  rw [unpinnedMarginal_eq_div] at h0; rw [unpinnedJointMarginal_eq_div]
  by_cases hcard : ((properListColorings G L).card : ℝ) = 0
  · simp [hcard]
  · have hnum0 := Nat.cast_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hcard)
    have hsub : ((properListColorings G L).filter fun f ↦ f v = a ∧ f u = c).card ≤
        ((properListColorings G L).filter fun f ↦ f v = a).card := Finset.card_le_card
      fun _ hf ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2.1⟩
    have hj0 : ((properListColorings G L).filter fun f ↦ f v = a ∧ f u = c).card = 0 := by omega
    simp [hj0]

/-- Marginalizing the left coordinate of `unpinnedJointMarginal` recovers `unpinnedMarginal`. -/
theorem sum_unpinnedJointMarginal_left (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset (Fin q)) (v u : V) (c : Fin q) :
    ∑ a : Fin q, unpinnedJointMarginal G L v u a c = unpinnedMarginal G L u c := by
  simp_rw [unpinnedJointMarginal_eq_div, unpinnedMarginal_eq_div, ← Finset.sum_div]
  have hsum : (∑ a : Fin q, ((properListColorings G L).filter fun f ↦ f v = a ∧ f u = c).card) =
      ((properListColorings G L).filter fun f ↦ f u = c).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun f : V → Fin q ↦ f v)
      (s := (properListColorings G L).filter fun f ↦ f u = c)
      (t := (Finset.univ : Finset (Fin q))) (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun a _ ↦ congr_arg Finset.card
      (by ext f; simp only [Finset.mem_filter]; tauto)
  rw [← Nat.cast_sum, hsum]

/-- Joint marginal at a single site `r = r`. -/
theorem unpinnedJointMarginal_self (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset (Fin q)) (r : V) (a c : Fin q) :
    unpinnedJointMarginal G L r r a c = if a = c then unpinnedMarginal G L r a else 0 := by
  rw [unpinnedJointMarginal_eq_div, unpinnedMarginal_eq_div]
  split_ifs with hac
  · subst hac; simp only [and_self]
  · have hfilt : (properListColorings G L).filter (fun f ↦ f r = a ∧ f r = c) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun _ _ ⟨h1, h2⟩ ↦ hac (h1.symm.trans h2)
    simp [hfilt]

end UnpinnedMarginalAPI

/-! ### Greedy List-Coloring Existence and Feasibility Extension -/

section GreedyListColoring

private lemma degree_induce_set_add_card_filter_not {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Prop) [DecidablePred P]
    {v : V} (hv : P v) :
    (G.induce {x : V | P x}).degree ⟨v, hv⟩ +
      ((G.neighborFinset v).filter fun u ↦ ¬ P u).card = G.degree v := by
  classical
  have hdeg : (G.induce {x : V | P x}).degree ⟨v, hv⟩ = ((G.neighborFinset v).filter P).card := by
    rw [SimpleGraph.degree]
    refine Finset.card_bij (fun (u : {x : V // P x}) _ ↦ u.1)
      (fun u hu ↦ Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u.1).mpr
        (((G.induce {x : V | P x}).mem_neighborFinset ⟨v, hv⟩ u).mp hu), u.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦ ?_
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
    exact ⟨⟨w, hw.2⟩,
      ((G.induce {x : V | P x}).mem_neighborFinset ⟨v, hv⟩ ⟨w, hw.2⟩).mpr hw.1, rfl⟩
  rw [hdeg, Finset.card_filter_add_card_filter_not, SimpleGraph.degree]

/-- Greedy existence of a proper list-coloring whenever `G.degree v < (L v).card` for all `v`. -/
theorem card_properListColorings_nonempty_of_degree_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (L : V → Finset (Fin q))
    (hL : ∀ v : V, G.degree v < (L v).card) : (properListColorings G L).Nonempty :=
  exists_properListColoring_of_degree_add_one G L hL

/-- Greedy extension of a single color `c ∈ L r` whenever every `x ≠ r` satisfies
`G.degree x < (L x).card`. -/
theorem exists_properListColoring_pin_single_of_degree_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (L : V → Finset (Fin q))
    (r : V) {c : Fin q} (hc : c ∈ L r) (hL : ∀ x : V, x ≠ r → G.degree x < (L x).card) :
    ∃ f ∈ properListColorings G L, f r = c := by
  let G' := G.induce {x : V | x ≠ r}
  let L' : {x : V // x ≠ r} → Finset (Fin q) :=
    fun x ↦ if G.Adj r x.1 then (L x.1).erase c else L x.1
  have hL' : ∀ x : {x : V // x ≠ r}, G'.degree x < (L' x).card := fun ⟨x, hx⟩ ↦ by
    have hdeg := degree_induce_set_add_card_filter_not G (fun y ↦ y ≠ r) hx
    have hlt := hL x hx
    by_cases hadj : G.Adj r x
    · have hfilt : ((G.neighborFinset x).filter fun u ↦ ¬ u ≠ r) = {r} := by
        ext u; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, not_not,
          Finset.mem_singleton]
        exact ⟨fun ⟨_, hu⟩ ↦ hu, fun hu ↦ ⟨hu ▸ hadj.symm, hu⟩⟩
      rw [hfilt, Finset.card_singleton] at hdeg
      have he : (L x).card - 1 ≤ ((L x).erase c).card := Finset.pred_card_le_card_erase
      dsimp only [G', L']; simp only [hadj, ↓reduceIte]; omega
    · have hfilt : ((G.neighborFinset x).filter fun u ↦ ¬ u ≠ r) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun u hu hnr ↦
          hadj ((not_not.mp hnr) ▸ (G.mem_neighborFinset x u).mp hu).symm
      rw [hfilt, Finset.card_empty, add_zero] at hdeg
      dsimp only [G', L']; simp only [hadj, ↓reduceIte]; omega
  obtain ⟨g', hg'⟩ := card_properListColorings_nonempty_of_degree_lt G' L' hL'
  rw [mem_properListColorings, isProperListColoring_iff] at hg'
  refine ⟨fun v ↦ if hv : v = r then c else g' ⟨v, hv⟩,
    mem_properListColorings.mpr ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩, by simp⟩
  · by_cases hv : v = r
    · subst hv; simpa using hc
    · have hm := hg'.1 ⟨v, hv⟩; dsimp only [L'] at hm
      split_ifs at hm <;> [exact Finset.mem_of_mem_erase (by simpa [hv] using hm); simpa [hv]]
  · by_cases hu : u = r <;> by_cases hv : v = r
    · subst hu hv; exact False.elim (huv.ne rfl)
    · subst hu; have hm := hg'.1 ⟨v, hv⟩; simp only [L', huv, ↓reduceIte] at hm
      simp only [↓reduceDIte, hv]; exact (Finset.ne_of_mem_erase hm).symm
    · subst hv; have hm := hg'.1 ⟨u, hu⟩; simp only [L', huv.symm, ↓reduceIte] at hm
      simp only [hu, ↓reduceDIte]; exact Finset.ne_of_mem_erase hm
    · simp only [hu, hv, ↓reduceDIte]; exact hg'.2 ⟨u, hu⟩ ⟨v, hv⟩ huv

/-- Effective color lists after pinning `Λ` preserve
`|L^π(v)| - deg_{G[V\Λ]}(v) ≥ |L(v)| - deg_G(v)`. -/
theorem effectiveList_degree_slack {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (L : V → Finset (Fin q))
    (Λ : Finset V) (π : Λ → Fin q) {v : V} (hv : v ∉ Λ) :
    (L v).card + (G.induce {x : V | x ∉ Λ}).degree ⟨v, hv⟩ ≤
      (effectiveList G L Λ π v).card + G.degree v := by
  have h1 := effectiveList_card_add_ge (G := G) (L := L) Λ π v
  have h2 := degree_induce_set_add_card_filter_not G (fun x ↦ x ∉ Λ) hv
  have hfilt : ((G.neighborFinset v).filter fun u ↦ ¬ u ∉ Λ) = G.neighborFinset v ∩ Λ := by
    ext u; simp [Finset.mem_inter]
  rw [hfilt] at h2; omega

/-- Greedy feasibility extension of a feasible pinning `π` on `Λ` by assigning `v ← c` with
`c ∈ effectiveList G L Λ π v`, assuming `G.degree x < (L x).card` on `x ∉ Λ, x ≠ v`. -/
theorem isFeasiblePinning_insert_of_degree_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {L : V → Finset (Fin q)}
    {Λ : Finset V} {π : Λ → Fin q} (hπ : IsFeasiblePinning G L Λ π)
    {v : V} (hv : v ∉ Λ) {c : Fin q} (hc : c ∈ effectiveList G L Λ π v)
    (hL : ∀ x : V, x ∉ Λ → x ≠ v → G.degree x < (L x).card) : IsFeasibleColor G L Λ π v c := by
  classical
  obtain ⟨f₀, hf₀, hf₀π⟩ := hπ
  let G' := G.induce {x : V | x ∉ Λ}
  let L' : {x : V // x ∉ Λ} → Finset (Fin q) := fun x ↦ effectiveList G L Λ π x.1
  have hL' : ∀ x : {x : V // x ∉ Λ}, x ≠ ⟨v, hv⟩ → G'.degree x < (L' x).card := fun ⟨x, hx⟩ hxv ↦ by
    have hslack := effectiveList_degree_slack G L Λ π hx
    have hlt := hL x hx (fun h ↦ hxv (Subtype.ext h))
    dsimp only [G', L']; omega
  obtain ⟨g, hg, hgv⟩ := exists_properListColoring_pin_single_of_degree_lt G' L' ⟨v, hv⟩ hc hL'
  rw [mem_properListColorings, isProperListColoring_iff] at hg
  refine ⟨fun x ↦ if hx : x ∈ Λ then π ⟨x, hx⟩ else g ⟨x, hx⟩, ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩,
    fun x ↦ by simp, by simp [hv, hgv]⟩
  · by_cases hx : x ∈ Λ
    · simpa [hx, ← hf₀π ⟨x, hx⟩] using hf₀.1 x
    · simpa [hx] using (mem_effectiveList_iff.mp (hg.1 ⟨x, hx⟩)).1
  · by_cases hx : x ∈ Λ <;> by_cases hy : y ∈ Λ
    · simpa [hx, hy, ← hf₀π ⟨x, hx⟩, ← hf₀π ⟨y, hy⟩] using hf₀.2 x y hxy
    · simp only [hx, ↓reduceDIte, hy]
      exact (mem_effectiveList_iff.mp (hg.1 ⟨y, hy⟩)).2 ⟨x, hx⟩ hxy.symm
    · simp only [hx, hy, ↓reduceDIte]
      exact ((mem_effectiveList_iff.mp (hg.1 ⟨x, hx⟩)).2 ⟨y, hy⟩ hxy).symm
    · simpa [hx, hy] using hg.2 ⟨x, hx⟩ ⟨y, hy⟩ hxy

/-- A feasible color `c` at `v` under `π` yields a feasible pinning `insertPin Λ π v c`. -/
lemma IsFeasibleColor.insertPin {V : Type*} [DecidableEq V] {G : SimpleGraph V} {q : ℕ}
    {L : V → Finset (Fin q)} {Λ : Finset V} {π : Λ → Fin q} {v : V} {c : Fin q}
    (hc : IsFeasibleColor G L Λ π v c) :
    IsFeasiblePinning G L (insert v Λ)
      (Papers.arxiv_2610_25391.insertPin Λ π v c) := by
  obtain ⟨f, hf, hfπ, hfv⟩ := hc
  refine ⟨f, hf, fun ⟨x, hx⟩ ↦ ?_⟩
  by_cases hxv : x = v
  · subst hxv; rw [insertPin_apply_self, hfv]
  · rw [insertPin_apply_ne _ _ _ _ hx hxv]
    exact hfπ ⟨x, (Finset.mem_insert.mp hx).resolve_left hxv⟩

/-- Restricting a proper list-coloring to any induced subgraph shows nonemptiness. -/
theorem properListColorings_induce_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {L : V → Finset (Fin q)}
    (hL : (properListColorings G L).Nonempty) (S : Set V) [DecidablePred (· ∈ S)] :
    (properListColorings (G.induce S) (fun x ↦ L x.1)).Nonempty := by
  obtain ⟨f, hf⟩ := hL; rw [mem_properListColorings, isProperListColoring_iff] at hf
  exact ⟨fun x ↦ f x.1, mem_properListColorings.mpr ⟨fun x ↦ hf.1 x.1, fun _ _ h ↦ hf.2 _ _ h⟩⟩

/-- Child subtree list-colorings are nonempty when non-root vertices have `T.degree x < |L x|`. -/
theorem subtreeVerts_properListColorings_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {q : ℕ} (L : V → Finset (Fin q))
    (r : V) (hL : ∀ x : V, x ≠ r → T.degree x < (L x).card)
    {w : V} (hw : w ∈ T.neighborFinset r) [DecidablePred (· ∈ subtreeVerts T r w)] :
    (properListColorings (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)).Nonempty := by
  have hadj : T.Adj r w := (T.mem_neighborFinset r w).mp hw
  refine card_properListColorings_nonempty_of_degree_lt _ _ fun ⟨x, hx⟩ ↦ ?_
  have hlt := hL x fun h ↦ not_mem_subtreeVerts_root_of_ne hadj.ne' (h ▸ hx)
  by_cases hxw : x = w
  · subst hxw; have hdeg := subtreeVerts_branch_degree hT hadj
    change (T.induce (subtreeVerts T r x)).degree ⟨x, mem_subtreeVerts_self hT r x⟩ < (L x).card
    omega
  · rw [subtreeVerts_branch_degree_ne hT hadj hx hxw]; exact hlt

end GreedyListColoring

/-! ### Exact Tree Coloring Decomposition and Marginal Recursion -/

section TreeColoringDecomposition

private lemma card_filter_ne_eq_mul_one_sub {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {q : ℕ} (L : W → Finset (Fin q))
    (hNe : (properListColorings H L).Nonempty) (w : W) (c : Fin q) :
    (((properListColorings H L).filter fun g ↦ g w ≠ c).card : ℝ) =
      ((properListColorings H L).card : ℝ) * (1 - unpinnedMarginal H L w c) := by
  have hpos : (0 : ℝ) < (properListColorings H L).card := Nat.cast_pos.mpr (Finset.card_pos.mpr hNe)
  rw [card_filter_not_real (properListColorings H L) (fun g ↦ g w = c), unpinnedMarginal_eq_div]
  field_simp

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]

/-- Exact cardinality decomposition of proper list-colorings on a tree `T` rooted at `r` with
assigned root color `c` and predicate `Q` on each branch. -/
lemma card_tree_properListColorings_filter_root (hT : T.IsTree) {q : ℕ} (L : V → Finset (Fin q))
    (r : V) (c : Fin q) (Q : ∀ w ∈ T.neighborFinset r, (subtreeVerts T r w → Fin q) → Prop)
    [∀ w hw, DecidablePred (Q w hw)] [∀ w : V, DecidablePred (· ∈ subtreeVerts T r w)] :
    ((properListColorings T L).filter fun f ↦ f r = c ∧
        ∀ (w : V) (hw : w ∈ T.neighborFinset r), Q w hw (fun x ↦ f x.1)).card =
      if c ∈ L r then
        ∏ w ∈ (T.neighborFinset r).attach,
          ((properListColorings (T.induce (subtreeVerts T r w.1)) (fun x ↦ L x.1)).filter
            fun g ↦ g ⟨w.1, mem_subtreeVerts_self hT r w.1⟩ ≠ c ∧ Q w.1 w.2 g).card
      else 0 := by
  classical
  by_cases hc : c ∈ L r
  · simp only [hc, ↓reduceIte]; rw [← Finset.card_pi]
    refine Finset.card_bij (fun f _ w _ x ↦ f x.1) (fun f hf ↦ ?_)
      (fun f₁ hf₁ f₂ hf₂ hEq ↦ ?_) (fun g hg ↦ ?_)
    · simp only [Finset.mem_filter, mem_properListColorings, isProperListColoring_iff,
        Finset.mem_pi, Finset.mem_attach, forall_true_left] at hf ⊢
      rcases hf with ⟨hfCol, hfr, hfQ⟩; intro w
      exact ⟨⟨fun x ↦ hfCol.1 x.1, fun x y hxy ↦ hfCol.2 x.1 y.1 hxy⟩,
        fun hwc ↦ hfCol.2 r w.1 ((T.mem_neighborFinset r w.1).mp w.2) (hfr.trans hwc.symm),
        hfQ w.1 w.2⟩
    · simp only [Finset.mem_filter] at hf₁ hf₂; ext u
      by_cases hur : u = r
      · subst hur; exact congr_arg Fin.val (hf₁.2.1.trans hf₂.2.1.symm)
      · obtain ⟨w, ⟨hw, huw⟩, _⟩ := exists_unique_branch_of_ne hT hur
        exact congr_arg Fin.val
          (congr_fun (congr_fun (congr_fun hEq ⟨w, hw⟩) (Finset.mem_univ _)) ⟨u, huw⟩)
    · simp only [Finset.mem_pi, Finset.mem_attach, Finset.mem_filter, mem_properListColorings,
        isProperListColoring_iff, forall_true_left] at hg
      let f : V → Fin q := fun u ↦ if hur : u = r then c else
        let ex := (exists_unique_branch_of_ne hT hur).exists
        g ⟨Classical.choose ex, (Classical.choose_spec ex).1⟩ (Finset.mem_univ _)
          ⟨u, (Classical.choose_spec ex).2⟩
      have hf_branch : ∀ (w : V) (hw : w ∈ T.neighborFinset r) {u : V}
          (hu : u ∈ subtreeVerts T r w), f u = g ⟨w, hw⟩ (Finset.mem_univ _) ⟨u, hu⟩ := by
        intro w hw u hu
        have hur : u ≠ r := fun h ↦
          not_mem_subtreeVerts_root_of_ne ((T.mem_neighborFinset r w).mp hw).ne' (h ▸ hu)
        simp only [f, hur, ↓reduceDIte]
        have hww' := (exists_unique_branch_of_ne hT hur).unique
          (Classical.choose_spec (exists_unique_branch_of_ne hT hur).exists) ⟨hw, hu⟩
        generalize_proofs _ h1 h2; revert h1 h2; rw [hww']; intros; rfl
      refine ⟨f, ?_, funext fun w ↦ funext fun _ ↦ funext fun u ↦ hf_branch w.1 w.2 u.2⟩
      simp only [Finset.mem_filter, mem_properListColorings, isProperListColoring_iff]
      refine ⟨⟨fun u ↦ ?_, fun u v huv ↦ ?_⟩, by simp [f], fun w hw ↦ ?_⟩
      · by_cases hur : u = r
        · subst hur; simpa [f] using hc
        · have hw := Classical.choose_spec (exists_unique_branch_of_ne hT hur).exists
          rw [hf_branch _ hw.1 hw.2]; exact (hg ⟨_, hw.1⟩).1.1 ⟨u, hw.2⟩
      · by_cases hur : u = r <;> by_cases hvr : v = r
        · subst hur hvr; exact False.elim (huv.ne rfl)
        · subst hur; rw [show f u = c by simp [f], hf_branch v ((T.mem_neighborFinset u v).mpr huv)
            (mem_subtreeVerts_self hT u v)]
          exact Ne.symm (hg ⟨v, (T.mem_neighborFinset u v).mpr huv⟩).2.1
        · subst hvr; rw [hf_branch u ((T.mem_neighborFinset v u).mpr huv.symm)
            (mem_subtreeVerts_self hT v u), show f v = c by simp [f]]
          exact (hg ⟨u, (T.mem_neighborFinset v u).mpr huv.symm⟩).2.1
        · obtain ⟨w₁, ⟨hw₁, huw₁⟩, _⟩ := exists_unique_branch_of_ne hT hur
          have hvw₁ := branch_closed_adj_ne_root hT ((T.mem_neighborFinset r w₁).mp hw₁)
            huw₁ huv hvr
          rw [hf_branch w₁ hw₁ huw₁, hf_branch w₁ hw₁ hvw₁]
          exact (hg ⟨w₁, hw₁⟩).1.2 ⟨u, huw₁⟩ ⟨v, hvw₁⟩ huv
      · convert (hg ⟨w, hw⟩).2.2 using 2; exact hf_branch w hw _
  · simp only [hc, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f hf; rw [mem_properListColorings, isProperListColoring_iff] at hf
    rintro ⟨rfl, _⟩; exact hc (hf.1 r)

/-- Specialization of `card_tree_properListColorings_filter_root` with no branch predicate. -/
lemma card_tree_properListColorings_filter_root_eq (hT : T.IsTree) {q : ℕ} (L : V → Finset (Fin q))
    (r : V) (c : Fin q) [∀ w : V, DecidablePred (· ∈ subtreeVerts T r w)] :
    ((properListColorings T L).filter fun f ↦ f r = c).card =
      if c ∈ L r then
        ∏ w ∈ T.neighborFinset r,
          ((properListColorings (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)).filter
            fun g ↦ g ⟨w, mem_subtreeVerts_self hT r w⟩ ≠ c).card
      else 0 := by
  have h := card_tree_properListColorings_filter_root hT L r c (fun _ _ _ ↦ True)
  simp only [implies_true, and_true] at h
  rwa [Finset.prod_attach (T.neighborFinset r) (fun w ↦
    ((properListColorings (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)).filter
      fun g ↦ g ⟨w, mem_subtreeVerts_self hT r w⟩ ≠ c).card)] at h

private lemma card_root_color_eq_prod_treeRecWeight (hT : T.IsTree) {q : ℕ} {L : V → Finset (Fin q)}
    (hL : (properListColorings T L).Nonempty) (r : V) (c : Fin q)
    [∀ w : V, DecidablePred (· ∈ subtreeVerts T r w)] :
    (((properListColorings T L).filter fun f ↦ f r = c).card : ℝ) =
      (∏ w ∈ T.neighborFinset r,
        ((properListColorings (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)).card : ℝ)) *
      treeRecWeight (L r) (T.neighborFinset r)
        (fun w ↦ unpinnedMarginal (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)
          ⟨w, mem_subtreeVerts_self hT r w⟩) c := by
  rw [card_tree_properListColorings_filter_root_eq hT L r c, treeRecWeight_def]
  by_cases hc : c ∈ L r
  · simp only [hc, ↓reduceIte, Nat.cast_prod]
    rw [Finset.prod_congr rfl (fun w _ ↦
      card_filter_ne_eq_mul_one_sub (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)
        (properListColorings_induce_nonempty hL (subtreeVerts T r w)) _ c),
      Finset.prod_mul_distrib]
  · simp [hc]

/-- Exact factorization of `(properListColorings T L).card` into child-subtree counts and
`treeRecZ`. -/
theorem card_tree_properListColorings_eq_prod_treeRecZ (hT : T.IsTree) {q : ℕ}
    {L : V → Finset (Fin q)} (hL : (properListColorings T L).Nonempty) (r : V)
    [∀ w : V, DecidablePred (· ∈ subtreeVerts T r w)] :
    ((properListColorings T L).card : ℝ) =
      (∏ w ∈ T.neighborFinset r,
        ((properListColorings (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)).card : ℝ)) *
      treeRecZ (L r) (T.neighborFinset r)
        (fun w ↦ unpinnedMarginal (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)
          ⟨w, mem_subtreeVerts_self hT r w⟩) := by
  have hsum : (∑ c : Fin q, ((properListColorings T L).filter fun f ↦ f r = c).card) =
      (properListColorings T L).card := by
    simpa [Finset.mem_univ] using (Finset.card_eq_sum_card_fiberwise
      (f := fun f : V → Fin q ↦ f r) (s := properListColorings T L)
      (t := (Finset.univ : Finset (Fin q))) (fun _ _ ↦ Finset.mem_univ _)).symm
  calc ((properListColorings T L).card : ℝ)
      = ∑ c : Fin q, (((properListColorings T L).filter fun f ↦ f r = c).card : ℝ) := by
        rw [← Nat.cast_sum, hsum]
    _ = ∑ c : Fin q, _ :=
        Finset.sum_congr rfl fun c _ ↦ card_root_color_eq_prod_treeRecWeight hT hL r c
    _ = _ := by rw [← Finset.mul_sum, ← treeRecZ_def]

/-- Positivity of `treeRecZ` on any feasible tree instance. -/
theorem treeRecZ_pos_of_nonempty (hT : T.IsTree) {q : ℕ} {L : V → Finset (Fin q)}
    (hL : (properListColorings T L).Nonempty) (r : V)
    [∀ w : V, DecidablePred (· ∈ subtreeVerts T r w)] :
    0 < treeRecZ (L r) (T.neighborFinset r)
      (fun w ↦ unpinnedMarginal (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)
        ⟨w, mem_subtreeVerts_self hT r w⟩) := by
  have hprod_pos : 0 < ∏ w ∈ T.neighborFinset r,
      ((properListColorings (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)).card : ℝ) :=
    Finset.prod_pos fun w _ ↦ Nat.cast_pos.mpr
      (Finset.card_pos.mpr (properListColorings_induce_nonempty hL (subtreeVerts T r w)))
  have hcard_pos : (0 : ℝ) < (properListColorings T L).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hL)
  rw [card_tree_properListColorings_eq_prod_treeRecZ hT hL r] at hcard_pos
  exact pos_of_mul_pos_right hcard_pos hprod_pos.le

/-- Exact tree-coloring marginal recursion at root `r`. -/
theorem tree_marginal_recursion (hT : T.IsTree) {q : ℕ} (L : V → Finset (Fin q))
    (hL : (properListColorings T L).Nonempty) (r : V) (c : Fin q)
    [∀ w : V, DecidablePred (· ∈ subtreeVerts T r w)] :
    unpinnedMarginal T L r c =
      treeRecStep (L r) (T.neighborFinset r)
        (fun w ↦ unpinnedMarginal (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)
          ⟨w, mem_subtreeVerts_self hT r w⟩) c := by
  have hprod_pos : 0 < ∏ w ∈ T.neighborFinset r,
      ((properListColorings (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)).card : ℝ) :=
    Finset.prod_pos fun w _ ↦ Nat.cast_pos.mpr
      (Finset.card_pos.mpr (properListColorings_induce_nonempty hL (subtreeVerts T r w)))
  rw [unpinnedMarginal_eq_div, card_root_color_eq_prod_treeRecWeight hT hL r c,
    card_tree_properListColorings_eq_prod_treeRecZ hT hL r,
    mul_div_mul_left _ _ hprod_pos.ne', treeRecStep_def]

end TreeColoringDecomposition

/-! ### Non-Root and Root Marginal Bounds -/

section TreeMarginalBounds

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj] {q : ℕ}

private lemma tree_root_marginal_le_of_slack (hT : T.IsTree) (L : V → Finset (Fin q))
    (hL : (properListColorings T L).Nonempty) (r : V) {K : ℕ} (hK : 1 ≤ K)
    (hLr : T.degree r + K ≤ (L r).card) (c : Fin q) : unpinnedMarginal T L r c ≤ 1 / (K : ℝ) := by
  classical
  let p : V → Fin q → ℝ := fun w a ↦
    unpinnedMarginal (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)
      ⟨w, mem_subtreeVerts_self hT r w⟩ a
  have hp0 : ∀ w ∈ T.neighborFinset r, ∀ a, 0 ≤ p w a := fun _ _ ↦ unpinnedMarginal_nonneg _ _ _
  have hp1 : ∀ w ∈ T.neighborFinset r, ∀ a, p w a ≤ 1 := fun _ _ ↦ unpinnedMarginal_le_one _ _ _
  have hsum : ∀ w ∈ T.neighborFinset r, ∑ a : Fin q, p w a ≤ 1 := fun w _ ↦
    (sum_unpinnedMarginal_eq_one (properListColorings_induce_nonempty hL (subtreeVerts T r w))
      ⟨w, mem_subtreeVerts_self hT r w⟩).le
  have hZ_sub := treeRecZ_ge_sub_card (L r) (T.neighborFinset r) hp0 hp1 hsum
  have hK_le : (K : ℝ) ≤ ((L r).card : ℝ) - ((T.neighborFinset r).card : ℝ) := by
    rw [← SimpleGraph.degree]
    have : (T.degree r : ℝ) + (K : ℝ) ≤ ((L r).card : ℝ) := by exact_mod_cast hLr
    linarith
  have hKZ : (K : ℝ) ≤ treeRecZ (L r) (T.neighborFinset r) p := hK_le.trans hZ_sub
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  calc unpinnedMarginal T L r c
      = treeRecStep (L r) (T.neighborFinset r) p c := tree_marginal_recursion hT L hL r c
    _ ≤ 1 / treeRecZ (L r) (T.neighborFinset r) p :=
        treeRecStep_le_inv_Z (L r) (T.neighborFinset r) hp0 hp1 (hKpos.trans_le hKZ) c
    _ ≤ 1 / (K : ℝ) := one_div_le_one_div_of_le hKpos hKZ

/-- Non-root child marginal upper bound: if every `x ≠ r` has `|L x| - deg_T(x) ≥ M ≥ 1`, then
on `T_w` (`w ∈ N_T(r)`), the child marginal satisfies `p_w(c) ≤ 1 / (M + 1)`. -/
theorem tree_nonroot_marginal_le (hT : T.IsTree) (L : V → Finset (Fin q)) (r : V) {M : ℕ}
    (hM : 1 ≤ M) (hL : ∀ x : V, x ≠ r → T.degree x + M ≤ (L x).card)
    {w : V} (hw : w ∈ T.neighborFinset r) (c : Fin q)
    [DecidablePred (· ∈ subtreeVerts T r w)] :
    unpinnedMarginal (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)
      ⟨w, mem_subtreeVerts_self hT r w⟩ c ≤ 1 / ((M : ℝ) + 1) := by
  have hadj : T.Adj r w := (T.mem_neighborFinset r w).mp hw
  let Tw := T.induce (subtreeVerts T r w)
  let Lw : subtreeVerts T r w → Finset (Fin q) := fun x ↦ L x.1
  let w₀ : subtreeVerts T r w := ⟨w, mem_subtreeVerts_self hT r w⟩
  have hLw_ne := subtreeVerts_properListColorings_nonempty hT L r
    (fun x hx ↦ Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hM) (hL x hx)) hw
  have hdeg := subtreeVerts_branch_degree hT hadj
  have hwL := hL w hadj.ne'
  have hslack_w : Tw.degree w₀ + (M + 1) ≤ (Lw w₀).card := by
    dsimp only [Tw, Lw, w₀] at *; omega
  simpa only [Nat.cast_add, Nat.cast_one] using
    tree_root_marginal_le_of_slack (subtreeVerts_isTree hT) Lw hLw_ne w₀ (K := M + 1)
      (by omega) hslack_w c

/-- Root recursion weight bounds: when every `x ≠ r` satisfies `|L x| - deg_T(x) ≥ M ≥ 1` and
`c ∈ L r`, `treeRecWeight` at `r` lies in `[(1 - 1 / (M + 1)) ^ deg_T(r), 1]`. -/
theorem tree_root_weight_bounds (hT : T.IsTree) (L : V → Finset (Fin q)) (r : V) {M : ℕ}
    (hM : 1 ≤ M) (hL : ∀ x : V, x ≠ r → T.degree x + M ≤ (L x).card)
    {c : Fin q} (hc : c ∈ L r) [∀ w : V, DecidablePred (· ∈ subtreeVerts T r w)] :
    (1 - 1 / ((M : ℝ) + 1)) ^ (T.degree r) ≤
        treeRecWeight (L r) (T.neighborFinset r)
          (fun w ↦ unpinnedMarginal (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)
            ⟨w, mem_subtreeVerts_self hT r w⟩) c ∧
      treeRecWeight (L r) (T.neighborFinset r)
          (fun w ↦ unpinnedMarginal (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)
            ⟨w, mem_subtreeVerts_self hT r w⟩) c ≤ 1 := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have ht1 : 1 / ((M : ℝ) + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  refine ⟨?_, treeRecWeight_le_one (L r) (T.neighborFinset r)
    (fun _ _ ↦ unpinnedMarginal_nonneg _ _ _ c) (fun _ _ ↦ unpinnedMarginal_le_one _ _ _ c)⟩
  rw [SimpleGraph.degree]
  exact treeRecWeight_ge_pow (T.neighborFinset r) hc ht1
    fun w hw ↦ tree_nonroot_marginal_le hT L r hM hL hw c

/-- Partition-function bounds at root `r`: `|L r| - deg_T(r) ≤ Z ≤ |L r|`. -/
theorem tree_root_Z_bounds (hT : T.IsTree) (L : V → Finset (Fin q))
    (hL : (properListColorings T L).Nonempty) (r : V)
    [∀ w : V, DecidablePred (· ∈ subtreeVerts T r w)] :
    ((L r).card : ℝ) - (T.degree r : ℝ) ≤
        treeRecZ (L r) (T.neighborFinset r)
          (fun w ↦ unpinnedMarginal (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)
            ⟨w, mem_subtreeVerts_self hT r w⟩) ∧
      treeRecZ (L r) (T.neighborFinset r)
          (fun w ↦ unpinnedMarginal (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)
            ⟨w, mem_subtreeVerts_self hT r w⟩) ≤ ((L r).card : ℝ) := by
  let p : V → Fin q → ℝ := fun w a ↦
    unpinnedMarginal (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)
      ⟨w, mem_subtreeVerts_self hT r w⟩ a
  have hp0 : ∀ w ∈ T.neighborFinset r, ∀ a, 0 ≤ p w a := fun _ _ ↦ unpinnedMarginal_nonneg _ _ _
  have hp1 : ∀ w ∈ T.neighborFinset r, ∀ a, p w a ≤ 1 := fun _ _ ↦ unpinnedMarginal_le_one _ _ _
  have hsum : ∀ w ∈ T.neighborFinset r, ∑ a : Fin q, p w a ≤ 1 := fun w _ ↦
    (sum_unpinnedMarginal_eq_one (properListColorings_induce_nonempty hL (subtreeVerts T r w))
      ⟨w, mem_subtreeVerts_self hT r w⟩).le
  refine ⟨?_, treeRecZ_le_card (L r) (T.neighborFinset r) hp0 hp1⟩
  rw [SimpleGraph.degree]; exact treeRecZ_ge_sub_card (L r) (T.neighborFinset r) hp0 hp1 hsum

/-- Root marginal and partition-function bounds under non-root slack `M ≥ 1` and root slack `K ≥ 1`.
-/
theorem tree_root_marginal_bounds (hT : T.IsTree) (L : V → Finset (Fin q)) (r : V) {M K : ℕ}
    (hM : 1 ≤ M) (hK : 1 ≤ K) (hL_nonroot : ∀ x : V, x ≠ r → T.degree x + M ≤ (L x).card)
    (hL_root : T.degree r + K ≤ (L r).card) [∀ w : V, DecidablePred (· ∈ subtreeVerts T r w)] :
    let Z := treeRecZ (L r) (T.neighborFinset r)
      (fun w ↦ unpinnedMarginal (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)
        ⟨w, mem_subtreeVerts_self hT r w⟩)
    (K : ℝ) ≤ Z ∧ Z ≤ ((L r).card : ℝ) ∧
      (∀ c : Fin q,
        unpinnedMarginal T L r c ≤ 1 / Z ∧ unpinnedMarginal T L r c ≤ 1 / (K : ℝ)) ∧
      (∀ c ∈ L r,
        (1 - 1 / ((M : ℝ) + 1)) ^ (T.degree r) / Z ≤ unpinnedMarginal T L r c ∧
        (1 - 1 / ((M : ℝ) + 1)) ^ (T.degree r) / ((L r).card : ℝ) ≤ unpinnedMarginal T L r c) := by
  intro Z
  have hNe : (properListColorings T L).Nonempty :=
    card_properListColorings_nonempty_of_degree_lt T L fun x ↦ by
      by_cases hxr : x = r
      · subst hxr; omega
      · exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hM) (hL_nonroot x hxr)
  obtain ⟨hZ_ge, hZ_le⟩ := tree_root_Z_bounds hT L hNe r
  have hK_le : (K : ℝ) ≤ ((L r).card : ℝ) - (T.degree r : ℝ) := by
    have : (T.degree r : ℝ) + (K : ℝ) ≤ ((L r).card : ℝ) := by exact_mod_cast hL_root
    linarith
  have hKZ : (K : ℝ) ≤ Z := hK_le.trans hZ_ge
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hZpos : 0 < Z := hKpos.trans_le hKZ
  refine ⟨hKZ, hZ_le, fun c ↦ ?_, fun c hc ↦ ?_⟩
  · have hleZ : unpinnedMarginal T L r c ≤ 1 / Z := by
      rw [tree_marginal_recursion hT L hNe r c]
      exact treeRecStep_le_inv_Z (L r) (T.neighborFinset r)
        (fun _ _ ↦ unpinnedMarginal_nonneg _ _ _)
        (fun _ _ ↦ unpinnedMarginal_le_one _ _ _) hZpos c
    exact ⟨hleZ, hleZ.trans (one_div_le_one_div_of_le hKpos hKZ)⟩
  · have hW := (tree_root_weight_bounds hT L r hM hL_nonroot hc).1
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hpow_nn : 0 ≤ (1 - 1 / ((M : ℝ) + 1)) ^ (T.degree r) :=
      pow_nonneg (sub_nonneg.mpr (by rw [div_le_one (by linarith)]; linarith)) _
    have hdivZ : (1 - 1 / ((M : ℝ) + 1)) ^ (T.degree r) / Z ≤ unpinnedMarginal T L r c := by
      rw [tree_marginal_recursion hT L hNe r c, treeRecStep_def]
      exact div_le_div_of_nonneg_right hW hZpos.le
    exact ⟨hdivZ, (div_le_div_of_nonneg_left hpow_nn hZpos hZ_le).trans hdivZ⟩

end TreeMarginalBounds

/-! ### Root-Subtree Joint Marginals and One-Step Covariance Identity -/

section TreeJointMarginals

private lemma effectiveList_singleton_subtreeVerts {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {q : ℕ} (L : V → Finset (Fin q))
    {r w : V} (hadj : T.Adj r w) (a : Fin q) {x : V} (hx : x ∈ subtreeVerts T r w) :
    effectiveList T L {r} (fun _ ↦ a) x = if x = w then (L w).erase a else L x := by
  ext c; rw [mem_effectiveList_iff]
  by_cases hxw : x = w
  · subst hxw; simp only [↓reduceIte, Finset.mem_erase, ne_eq, Subtype.forall, Finset.mem_singleton]
    exact ⟨fun ⟨hcL, hne⟩ ↦ ⟨Ne.symm (hne r rfl hadj.symm), hcL⟩,
      fun ⟨hca, hcL⟩ ↦ ⟨hcL, fun _ _ _ ↦ Ne.symm hca⟩⟩
  · simp only [hxw, ↓reduceIte, Subtype.forall, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun hcL ↦ ⟨hcL, fun z hzr hxz ↦
      False.elim (hxw (adj_root_mem_branch_eq hT hadj hx (hzr ▸ hxz).symm))⟩⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj] {q : ℕ}

private lemma unpinnedMarginal_induce_congr {S : Set V} (d₁ d₂ : DecidablePred (· ∈ S))
    (L : S → Finset (Fin q)) (u : S) (c : Fin q) :
    @unpinnedMarginal S (@Subtype.fintype V (· ∈ S) d₁ inferInstance) _
      (T.induce S) _ q L u c =
    @unpinnedMarginal S (@Subtype.fintype V (· ∈ S) d₂ inferInstance) _
      (T.induce S) _ q L u c := by
  cases Subsingleton.elim d₁ d₂; rfl

private lemma filter_ne_eq_properListColorings_effectiveList (hT : T.IsTree)
    (L : V → Finset (Fin q)) {r w : V} (hadj : T.Adj r w) (a : Fin q)
    [DecidablePred (· ∈ subtreeVerts T r w)] :
    (properListColorings (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)).filter
        (fun g ↦ g ⟨w, mem_subtreeVerts_self hT r w⟩ ≠ a) =
      properListColorings (T.induce (subtreeVerts T r w))
        (fun x ↦ effectiveList T L {r} (fun _ ↦ a) x.1) := by
  ext g; simp only [Finset.mem_filter, mem_properListColorings, isProperListColoring_iff]
  constructor
  · rintro ⟨⟨hgL, hgAdj⟩, hgw⟩; refine ⟨fun ⟨x, hx⟩ ↦ ?_, hgAdj⟩
    rw [effectiveList_singleton_subtreeVerts hT L hadj a hx]
    split_ifs with hxw
    · subst hxw; exact Finset.mem_erase.mpr ⟨hgw, hgL _⟩
    · exact hgL ⟨x, hx⟩
  · rintro ⟨hgEff, hgAdj⟩; refine ⟨⟨fun x ↦ (mem_effectiveList_iff.mp (hgEff x)).1, hgAdj⟩, ?_⟩
    have hw := hgEff ⟨w, mem_subtreeVerts_self hT r w⟩
    rw [effectiveList_singleton_subtreeVerts hT L hadj a (mem_subtreeVerts_self hT r w)] at hw
    simp only [↓reduceIte, Finset.mem_erase, ne_eq] at hw; exact hw.1

private lemma one_sub_child_marginal_ne_zero (hT : T.IsTree) {L : V → Finset (Fin q)}
    (hL : (properListColorings T L).Nonempty) {r w : V} (hw : w ∈ T.neighborFinset r)
    {a : Fin q} (ha0 : unpinnedMarginal T L r a ≠ 0) [DecidablePred (· ∈ subtreeVerts T r w)] :
    1 - unpinnedMarginal (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)
      ⟨w, mem_subtreeVerts_self hT r w⟩ a ≠ 0 := by
  intro h1
  let Tw := T.induce (subtreeVerts T r w)
  let Lw : subtreeVerts T r w → Finset (Fin q) := fun x ↦ L x.1
  let w₀ : subtreeVerts T r w := ⟨w, mem_subtreeVerts_self hT r w⟩
  have hNw_pos : (0 : ℝ) < (properListColorings Tw Lw).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (properListColorings_induce_nonempty hL _))
  have hmarg : unpinnedMarginal Tw Lw w₀ a = 1 := by linarith
  rw [unpinnedMarginal_eq_div, div_eq_one_iff_eq hNw_pos.ne'] at hmarg
  have hadd := Finset.card_filter_add_card_filter_not (s := properListColorings Tw Lw)
    (fun g ↦ g w₀ = a)
  have hcard_eq : ((properListColorings Tw Lw).filter fun g ↦ g w₀ = a).card =
      (properListColorings Tw Lw).card := Nat.cast_injective hmarg
  obtain ⟨f₀, hf₀, hf₀a⟩ := (unpinnedMarginal_pos_iff hL r a).mp
    (lt_of_le_of_ne (unpinnedMarginal_nonneg T L r a) (Ne.symm ha0))
  rw [mem_properListColorings, isProperListColoring_iff] at hf₀
  have hpos : 0 < ((properListColorings Tw Lw).filter fun g ↦ ¬ g w₀ = a).card :=
    Finset.card_pos.mpr ⟨fun x ↦ f₀ x.1, Finset.mem_filter.mpr ⟨mem_properListColorings.mpr
      ⟨fun x ↦ hf₀.1 x.1, fun _ _ h ↦ hf₀.2 _ _ h⟩,
      fun h ↦ hf₀.2 r w ((T.mem_neighborFinset r w).mp hw) (hf₀a.trans h.symm)⟩⟩
  omega

private lemma card_tree_filter_root_branch_mul (hT : T.IsTree) (L : V → Finset (Fin q))
    (r : V) {w : V} (hw : w ∈ T.neighborFinset r) (a : Fin q)
    (P : (subtreeVerts T r w → Fin q) → Prop) [DecidablePred P]
    [∀ x : V, DecidablePred (· ∈ subtreeVerts T r x)] :
    ((properListColorings T L).filter fun f ↦ f r = a ∧ P (fun x ↦ f x.1)).card *
        ((properListColorings (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)).filter
          fun g ↦ g ⟨w, mem_subtreeVerts_self hT r w⟩ ≠ a).card =
      ((properListColorings T L).filter fun f ↦ f r = a).card *
        ((properListColorings (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)).filter
          fun g ↦ g ⟨w, mem_subtreeVerts_self hT r w⟩ ≠ a ∧ P g).card := by
  classical
  let Q : ∀ x ∈ T.neighborFinset r, (subtreeVerts T r x → Fin q) → Prop :=
    fun x _ g ↦ if h : x = w then P (fun y ↦ g ⟨y.1, h ▸ y.2⟩) else True
  have h1 : ((properListColorings T L).filter fun f ↦ f r = a ∧ P (fun x ↦ f x.1)).card =
      if a ∈ L r then
        ∏ x ∈ (T.neighborFinset r).attach,
          ((properListColorings (T.induce (subtreeVerts T r x.1)) (fun y ↦ L y.1)).filter
            fun g ↦ g ⟨x.1, mem_subtreeVerts_self hT r x.1⟩ ≠ a ∧ Q x.1 x.2 g).card
      else 0 := by
    rw [← card_tree_properListColorings_filter_root hT L r a Q]
    congr 1; ext f; simp only [Finset.mem_filter, Q]
    exact and_congr Iff.rfl (and_congr Iff.rfl
      ⟨fun h x _ ↦ by by_cases hxw : x = w <;> simp [hxw, h], fun h ↦ by simpa using h w hw⟩)
  rw [h1, card_tree_properListColorings_filter_root_eq hT L r a]
  by_cases ha : a ∈ L r
  · simp only [ha, ↓reduceIte]
    let N : V → ℕ := fun x ↦
      ((properListColorings (T.induce (subtreeVerts T r x)) (fun y ↦ L y.1)).filter
        fun g ↦ g ⟨x, mem_subtreeVerts_self hT r x⟩ ≠ a).card
    have hprod1 : (∏ x ∈ (T.neighborFinset r).attach,
        ((properListColorings (T.induce (subtreeVerts T r x.1)) (fun y ↦ L y.1)).filter
          fun g ↦ g ⟨x.1, mem_subtreeVerts_self hT r x.1⟩ ≠ a ∧ Q x.1 x.2 g).card) =
        ((properListColorings (T.induce (subtreeVerts T r w)) (fun y ↦ L y.1)).filter
          fun g ↦ g ⟨w, mem_subtreeVerts_self hT r w⟩ ≠ a ∧ P g).card *
        ∏ x ∈ (T.neighborFinset r).attach.erase ⟨w, hw⟩, N x.1 := by
      rw [← Finset.mul_prod_erase (T.neighborFinset r).attach _ (Finset.mem_attach _ ⟨w, hw⟩)]
      refine congrArg₂ (· * ·) (congrArg Finset.card (by ext g; simp [Q]))
        (Finset.prod_congr rfl fun x hx ↦ congrArg Finset.card (by
          have hxw : x.1 ≠ w := fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h)
          ext g; simp [Q, hxw]))
    have hprod2 : (∏ x ∈ T.neighborFinset r, N x) =
        N w * ∏ x ∈ (T.neighborFinset r).attach.erase ⟨w, hw⟩, N x.1 := by
      rw [← Finset.prod_attach (T.neighborFinset r) N,
        ← Finset.mul_prod_erase (T.neighborFinset r).attach (fun x ↦ N x.1)
          (Finset.mem_attach _ ⟨w, hw⟩)]
    change _ * N w = (∏ x ∈ T.neighborFinset r, N x) * _
    rw [hprod1, hprod2]; ring
  · simp [ha]

private lemma card_eff_subtreeVerts (hT : T.IsTree) (L : V → Finset (Fin q)) {r w u : V}
    (hadj : T.Adj r w) (hu : u ∈ subtreeVerts T r w) (a c : Fin q)
    [DecidablePred (· ∈ subtreeVerts T r w)] :
    (((properListColorings (T.induce (subtreeVerts T r w))
        (fun x ↦ effectiveList T L {r} (fun _ ↦ a) x.1)).filter
        fun g ↦ g ⟨u, hu⟩ = c).card : ℝ) =
      (((properListColorings (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)).filter
        fun g ↦ g ⟨w, mem_subtreeVerts_self hT r w⟩ ≠ a ∧ g ⟨u, hu⟩ = c).card : ℝ) ∧
    ((properListColorings (T.induce (subtreeVerts T r w))
        (fun x ↦ effectiveList T L {r} (fun _ ↦ a) x.1)).card : ℝ) =
      (((properListColorings (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)).filter
        fun g ↦ g ⟨w, mem_subtreeVerts_self hT r w⟩ ≠ a).card : ℝ) := by
  refine ⟨congr_arg Nat.cast ?_, congr_arg Nat.cast ?_⟩
  · rw [← filter_ne_eq_properListColorings_effectiveList hT L hadj a, Finset.filter_filter]
  · rw [← filter_ne_eq_properListColorings_effectiveList hT L hadj a]

private lemma unpinnedJointMarginal_root_subtree_aux (hT : T.IsTree) (L : V → Finset (Fin q))
    (hL : (properListColorings T L).Nonempty) (r : V) {w u : V} (hw : w ∈ T.neighborFinset r)
    (hu : u ∈ subtreeVerts T r w) (a c : Fin q)
    [d : ∀ x : V, DecidablePred (· ∈ subtreeVerts T r x)] :
    unpinnedJointMarginal T L r u a c =
      unpinnedMarginal T L r a *
        unpinnedMarginal (T.induce (subtreeVerts T r w))
          (fun x ↦ effectiveList T L {r} (fun _ ↦ a) x.1) ⟨u, hu⟩ c := by
  by_cases ha0 : unpinnedMarginal T L r a = 0
  · rw [unpinnedJointMarginal_eq_zero_of_marginal_eq_zero ha0, ha0, zero_mul]
  · have hadj : T.Adj r w := (T.mem_neighborFinset r w).mp hw
    have hmulR : (((properListColorings T L).filter fun f ↦ f r = a ∧ f u = c).card : ℝ) *
        (((properListColorings (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)).filter
          fun g ↦ g ⟨w, mem_subtreeVerts_self hT r w⟩ ≠ a).card : ℝ) =
        (((properListColorings T L).filter fun f ↦ f r = a).card : ℝ) *
        (((properListColorings (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)).filter
          fun g ↦ g ⟨w, mem_subtreeVerts_self hT r w⟩ ≠ a ∧ g ⟨u, hu⟩ = c).card : ℝ) := by
      exact_mod_cast card_tree_filter_root_branch_mul hT L r hw a (fun g ↦ g ⟨u, hu⟩ = c)
    obtain ⟨hnum_eff, hden_eff⟩ := card_eff_subtreeVerts hT L hadj hu a c
    rw [← hnum_eff, ← hden_eff] at hmulR
    have hT_pos : (0 : ℝ) < (properListColorings T L).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hL)
    obtain ⟨f₀, hf₀, hf₀a⟩ := (unpinnedMarginal_pos_iff hL r a).mp
      (lt_of_le_of_ne (unpinnedMarginal_nonneg T L r a) (Ne.symm ha0))
    rw [mem_properListColorings, isProperListColoring_iff] at hf₀
    have hEff_ne : (properListColorings (T.induce (subtreeVerts T r w))
        (fun x ↦ effectiveList T L {r} (fun _ ↦ a) x.1)).Nonempty := by
      rw [← filter_ne_eq_properListColorings_effectiveList hT L hadj a]
      refine ⟨fun x ↦ f₀ x.1, Finset.mem_filter.mpr ⟨mem_properListColorings.mpr
        ⟨fun x ↦ hf₀.1 x.1, fun _ _ h ↦ hf₀.2 _ _ h⟩,
        fun h ↦ hf₀.2 r w hadj (hf₀a.trans h.symm)⟩⟩
    have hEff_pos : (0 : ℝ) < (properListColorings (T.induce (subtreeVerts T r w))
        (fun x ↦ effectiveList T L {r} (fun _ ↦ a) x.1)).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hEff_ne)
    rw [unpinnedJointMarginal_eq_div, unpinnedMarginal_eq_div, unpinnedMarginal_eq_div]
    field_simp; exact hmulR

/-- Product formula for the two-site joint marginal at `(r, u)` where `u ∈ subtreeVerts T r w`
for `w ∈ N_T(r)`: `μ(r ← a, u ← c) = μ(r ← a) * μ_{T_w}^{r ← a}(u ← c)`. -/
theorem unpinnedJointMarginal_root_subtree (hT : T.IsTree) (L : V → Finset (Fin q))
    (hL : (properListColorings T L).Nonempty) (r : V) {w u : V} (hw : w ∈ T.neighborFinset r)
    (hu : u ∈ subtreeVerts T r w) (a c : Fin q) [dw : DecidablePred (· ∈ subtreeVerts T r w)] :
    unpinnedJointMarginal T L r u a c =
      unpinnedMarginal T L r a *
        unpinnedMarginal (T.induce (subtreeVerts T r w))
          (fun x ↦ effectiveList T L {r} (fun _ ↦ a) x.1) ⟨u, hu⟩ c := by
  let dC : ∀ x : V, DecidablePred (· ∈ subtreeVerts T r x) := fun _ ↦ Classical.decPred _
  rw [unpinnedMarginal_induce_congr dw (dC w)]
  exact unpinnedJointMarginal_root_subtree_aux (d := dC) hT L hL r hw hu a c

/-- General chain-rule factorization `μ(r ← a, u ← c) = μ(r ← a) * μ(u ← c | r ← a)`. -/
theorem unpinnedJointMarginal_eq_mul_listColoringMarginal (G : SimpleGraph V)
    [DecidableRel G.Adj] (L : V → Finset (Fin q)) (r u : V) (a c : Fin q) :
    unpinnedJointMarginal G L r u a c =
      unpinnedMarginal G L r a * listColoringMarginal G L {r} (fun _ ↦ a) u c := by
  rw [unpinnedJointMarginal_eq_div, unpinnedMarginal_eq_div, listColoringMarginal_eq_div]
  have hden : ((pinExtensions G L {r} (fun _ ↦ a)).card : ℝ) =
      (((properListColorings G L).filter fun f ↦ f r = a).card : ℝ) := by
    congr 2; ext f; simp [pinExtensions_eq_filter]
  have hnum : (((pinExtensions G L {r} (fun _ ↦ a)).filter fun f ↦ f u = c).card : ℝ) =
      (((properListColorings G L).filter fun f ↦ f r = a ∧ f u = c).card : ℝ) := by
    congr 2; ext f; simp only [Finset.mem_filter, pinExtensions_eq_filter, Subtype.forall,
      Finset.mem_singleton, forall_eq]; tauto
  rw [hden, hnum]
  by_cases h0 : (((properListColorings G L).filter fun f ↦ f r = a).card : ℝ) = 0
  · have hnat := Nat.cast_eq_zero.mp h0
    have hle : ((properListColorings G L).filter fun f ↦ f r = a ∧ f u = c).card ≤
        ((properListColorings G L).filter fun f ↦ f r = a).card := Finset.card_le_card
      fun _ hf ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2.1⟩
    have hj0 : ((properListColorings G L).filter fun f ↦ f r = a ∧ f u = c).card = 0 := by omega
    simp [h0, hj0]
  · field_simp

/-- On a tree, the conditional marginal `μ(u ← c | r ← a)` for `u ∈ subtreeVerts T r w` equals
the unpinned marginal on `T_w` under the effective list from pinning `r ← a`. -/
theorem listColoringMarginal_root_subtree_eq (hT : T.IsTree) {L : V → Finset (Fin q)}
    (hL : (properListColorings T L).Nonempty) {r w u : V} (hw : w ∈ T.neighborFinset r)
    (hu : u ∈ subtreeVerts T r w) {a : Fin q} (ha : ∃ f ∈ properListColorings T L, f r = a)
    (c : Fin q) [DecidablePred (· ∈ subtreeVerts T r w)] :
    listColoringMarginal T L {r} (fun _ ↦ a) u c =
      unpinnedMarginal (T.induce (subtreeVerts T r w))
        (fun x ↦ effectiveList T L {r} (fun _ ↦ a) x.1) ⟨u, hu⟩ c :=
  mul_left_cancel₀ ((unpinnedMarginal_pos_iff hL r a).mpr ha).ne'
    ((unpinnedJointMarginal_eq_mul_listColoringMarginal T L r u a c).symm.trans
      (unpinnedJointMarginal_root_subtree hT L hL r hw hu a c))

/-- Product formula in terms of unpinned subtree marginals and joint marginals:
`μ(r ← a, u ← c) = μ(r ← a) * (μ_{T_w}(u ← c) - μ_{T_w}(w ← a, u ← c)) / (1 - μ_{T_w}(w ← a))`.
-/
theorem unpinnedJointMarginal_root_subtree_div (hT : T.IsTree) (L : V → Finset (Fin q))
    (hL : (properListColorings T L).Nonempty) (r : V) {w u : V} (hw : w ∈ T.neighborFinset r)
    (hu : u ∈ subtreeVerts T r w) (a c : Fin q) [DecidablePred (· ∈ subtreeVerts T r w)] :
    unpinnedJointMarginal T L r u a c =
      unpinnedMarginal T L r a *
        ((unpinnedMarginal (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1) ⟨u, hu⟩ c -
          unpinnedJointMarginal (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)
            ⟨w, mem_subtreeVerts_self hT r w⟩ ⟨u, hu⟩ a c) /
        (1 - unpinnedMarginal (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)
          ⟨w, mem_subtreeVerts_self hT r w⟩ a)) := by
  rw [unpinnedJointMarginal_root_subtree hT L hL r hw hu a c]
  by_cases ha0 : unpinnedMarginal T L r a = 0
  · simp [ha0]
  · have hadj : T.Adj r w := (T.mem_neighborFinset r w).mp hw
    let Tw := T.induce (subtreeVerts T r w)
    let Lw : subtreeVerts T r w → Finset (Fin q) := fun x ↦ L x.1
    let w₀ : subtreeVerts T r w := ⟨w, mem_subtreeVerts_self hT r w⟩
    let u₀ : subtreeVerts T r w := ⟨u, hu⟩
    have hTw_ne := properListColorings_induce_nonempty hL (subtreeVerts T r w)
    have hNw_pos : (0 : ℝ) < (properListColorings Tw Lw).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hTw_ne)
    have hne_a : 1 - unpinnedMarginal Tw Lw w₀ a ≠ 0 :=
      one_sub_child_marginal_ne_zero hT hL hw ha0
    have hnum_sub :
        (((properListColorings Tw Lw).filter fun g ↦ g w₀ ≠ a ∧ g u₀ = c).card : ℝ) =
        (((properListColorings Tw Lw).filter fun g ↦ g u₀ = c).card : ℝ) -
        (((properListColorings Tw Lw).filter fun g ↦ g w₀ = a ∧ g u₀ = c).card : ℝ) := by
      have h1 := card_filter_not_real
        ((properListColorings Tw Lw).filter fun g ↦ g u₀ = c) (fun g ↦ g w₀ = a)
      simp only [Finset.filter_filter] at h1
      rw [show ((properListColorings Tw Lw).filter fun g ↦ g w₀ ≠ a ∧ g u₀ = c) =
          (properListColorings Tw Lw).filter fun g ↦ g u₀ = c ∧ ¬ g w₀ = a by
        ext g; simp only [Finset.mem_filter]; tauto]
      rw [show ((properListColorings Tw Lw).filter fun g ↦ g w₀ = a ∧ g u₀ = c) =
          (properListColorings Tw Lw).filter fun g ↦ g u₀ = c ∧ g w₀ = a by
        ext g; simp only [Finset.mem_filter]; tauto]
      exact h1
    obtain ⟨heff_num, heff_den⟩ := card_eff_subtreeVerts hT L hadj hu a c
    congr 1
    rw [unpinnedMarginal_eq_div, heff_num, heff_den, hnum_sub,
      card_filter_ne_eq_mul_one_sub Tw Lw hTw_ne w₀ a]
    simp_rw [unpinnedMarginal_eq_div, unpinnedJointMarginal_eq_div] at hne_a ⊢
    dsimp only [Tw, Lw, w₀, u₀] at *; field_simp

/-- Conditional marginal of a child `w ∈ N_T(r)` given `r ← a`. -/
theorem listColoringMarginal_root_child_eq (hT : T.IsTree) {L : V → Finset (Fin q)}
    (hL : (properListColorings T L).Nonempty) {r w : V} (hw : w ∈ T.neighborFinset r)
    {a : Fin q} (ha : ∃ f ∈ properListColorings T L, f r = a) (c : Fin q)
    [DecidablePred (· ∈ subtreeVerts T r w)] :
    listColoringMarginal T L {r} (fun _ ↦ a) w c =
      if c = a then 0 else
        unpinnedMarginal (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)
          ⟨w, mem_subtreeVerts_self hT r w⟩ c /
        (1 - unpinnedMarginal (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)
          ⟨w, mem_subtreeVerts_self hT r w⟩ a) := by
  have hj := unpinnedJointMarginal_root_subtree_div hT L hL r hw (mem_subtreeVerts_self hT r w) a c
  rw [unpinnedJointMarginal_eq_mul_listColoringMarginal] at hj
  rw [mul_left_cancel₀ ((unpinnedMarginal_pos_iff hL r a).mpr ha).ne' hj,
    unpinnedJointMarginal_self]
  by_cases hca : c = a
  · subst hca; simp
  · simp [hca, Ne.symm hca]

/-- Exact one-step covariance-Jacobian identity on a tree for `u ∈ subtreeVerts T r w`. -/
theorem tree_cov_root_subtree_eq_sum (hT : T.IsTree) (L : V → Finset (Fin q))
    (hL : (properListColorings T L).Nonempty) (r : V) {w u : V} (hw : w ∈ T.neighborFinset r)
    (hu : u ∈ subtreeVerts T r w) (a c : Fin q) [DecidablePred (· ∈ subtreeVerts T r w)] :
    unpinnedJointMarginal T L r u a c - unpinnedMarginal T L r a * unpinnedMarginal T L u c =
      ∑ b : Fin q,
        (unpinnedMarginal T L r a *
          (unpinnedMarginal T L r b /
            (1 - unpinnedMarginal (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)
              ⟨w, mem_subtreeVerts_self hT r w⟩ b) -
            (if a = b then (1 : ℝ) else 0) /
            (1 - unpinnedMarginal (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)
              ⟨w, mem_subtreeVerts_self hT r w⟩ a))) *
        (unpinnedJointMarginal (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)
            ⟨w, mem_subtreeVerts_self hT r w⟩ ⟨u, hu⟩ b c -
          unpinnedMarginal (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)
            ⟨w, mem_subtreeVerts_self hT r w⟩ b *
          unpinnedMarginal (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1) ⟨u, hu⟩ c) := by
  by_cases ha0 : unpinnedMarginal T L r a = 0
  · rw [unpinnedJointMarginal_eq_zero_of_marginal_eq_zero ha0, ha0]; simp
  · let Tw := T.induce (subtreeVerts T r w)
    let Lw : subtreeVerts T r w → Finset (Fin q) := fun x ↦ L x.1
    let w₀ : subtreeVerts T r w := ⟨w, mem_subtreeVerts_self hT r w⟩
    let u₀ : subtreeVerts T r w := ⟨u, hu⟩
    let d : Fin q → ℝ := fun b ↦
      (unpinnedJointMarginal Tw Lw w₀ u₀ b c -
        unpinnedMarginal Tw Lw w₀ b * unpinnedMarginal Tw Lw u₀ c) /
      (1 - unpinnedMarginal Tw Lw w₀ b)
    have hjoint : ∀ b : Fin q, unpinnedJointMarginal T L r u b c =
        unpinnedMarginal T L r b * (unpinnedMarginal Tw Lw u₀ c - d b) := fun b ↦ by
      by_cases hb0 : unpinnedMarginal T L r b = 0
      · rw [unpinnedJointMarginal_eq_zero_of_marginal_eq_zero hb0, hb0, zero_mul]
      · rw [unpinnedJointMarginal_root_subtree_div hT L hL r hw hu b c]
        have h1 := one_sub_child_marginal_ne_zero hT hL hw hb0
        congr 1; dsimp only [d, Tw, Lw, w₀, u₀] at h1 ⊢; field_simp; ring
    have hu_sum : unpinnedMarginal T L u c =
        unpinnedMarginal Tw Lw u₀ c - ∑ b : Fin q, unpinnedMarginal T L r b * d b := by
      rw [← sum_unpinnedJointMarginal_left T L r u c]
      simp_rw [hjoint, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        sum_unpinnedMarginal_eq_one hL r, one_mul]
    have hterm : ∀ b : Fin q,
        (unpinnedMarginal T L r a *
          (unpinnedMarginal T L r b / (1 - unpinnedMarginal Tw Lw w₀ b) -
            (if a = b then (1 : ℝ) else 0) / (1 - unpinnedMarginal Tw Lw w₀ a))) *
        (unpinnedJointMarginal Tw Lw w₀ u₀ b c -
          unpinnedMarginal Tw Lw w₀ b * unpinnedMarginal Tw Lw u₀ c) =
        unpinnedMarginal T L r a * (unpinnedMarginal T L r b * d b) -
          (if a = b then unpinnedMarginal T L r a * d a else 0) := fun b ↦ by
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, d]; ring
      · simp only [hab, ↓reduceIte, d]; ring
    rw [hjoint a, hu_sum, Finset.sum_congr rfl fun b _ ↦ hterm b, Finset.sum_sub_distrib,
      Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    ring

end TreeJointMarginals

end Papers.arxiv_2610_25391
