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

public import Papers.arxiv_2606_22922.Defs

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Algebra.Category.GradedModuleCat.Free
import TauCeti.Algebra.Category.GradedModuleCat.DegreeQuotient
import TauCeti.Algebra.Homology.Ext.Presentation
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Linear Presentation of Equigenerated Squarefree Monomial Ideals

This module formalizes the multidegree Schreyer syzygy basis, the combinatorial edge-reduction
characterization of linear presentation, and the Dao–Eisenbud graph characterization of linear
presentation for `arXiv:2606.22922v1`:

1. **Multidegree decomposition and Schreyer syzygy basis**:
   `indicatorExp` and `syzygyMod_eq_span_syzygyGen` showing that the Schreyer syzygies
   `syzygyGen R S u v` span `syzygyMod R S` over any commutative ring `R`.
2. **Walk-in-union characterization of reducible edges**:
   `isReducibleEdge_iff_walk_in_union` showing that over any nontrivial commutative ring `R`, an
   edge `(u, v)` is reducible iff `u` and `v` are joined by a walk in `generatorGraph S` whose
   vertices are all subsets of `u.1.1 ∪ v.1.1`.
3. **Characterization of linear presentation**:
   `thm_reducible`, `irredHeuristic_eq_zero_iff_isLinearlyPresented`, and `dao2022linearity` over
   any field `k` (in the same universe as `V`).

## Main declarations

* `Papers.arxiv_2606_22922.indicatorExp`,
  `Papers.arxiv_2606_22922.syzygyMod_eq_span_syzygyGen`.
* `Papers.arxiv_2606_22922.isReducibleEdge_iff_walk_in_union`.
* `Papers.arxiv_2606_22922.thm_reducible`,
  `Papers.arxiv_2606_22922.irredHeuristic_eq_zero_iff_isLinearlyPresented`,
  `Papers.arxiv_2606_22922.dao2022linearity`.

## Source correspondence

Corresponds to `arXiv:2606.22922v1`:
- `src/appendices/linear_ideals.tex` (`\label{eq:basis}`, lines 67–70):
  `indicatorExp`, `syzygyMod_eq_span_syzygyGen`.
- `src/appendices/linear_ideals.tex` (lines 132–137):
  `isReducibleEdge_iff_walk_in_union`.
- `src/appendices/linear_ideals.tex` (`\label{thm:reducible}`, lines 17–25, 139–142) and
  `src/search_algorithms.tex` (`\label{eq:heuristic}`, lines 57–60):
  `thm_reducible`, `irredHeuristic_eq_zero_iff_isLinearlyPresented`, `dao2022linearity`.

## Source notes

None for the results in this module (the Edge Reduction Algorithm discrepancy in
`src/appendices/linear_ideals.tex` and the nonempty first-syzygy degree-set assumption in
`src/appendices/rl_generated.tex` are documented under `## Formalization Notes` in
`Papers/arxiv_2606_22922/README.md`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2606_22922

/-! ### 1. Multidegree (`V →₀ ℕ`) and Schreyer Syzygy Basis -/

section SchreyerBasis

/-- Indicator exponent vector `∑ i ∈ s, Finsupp.single i 1 : V →₀ ℕ` of a finite subset `s`. -/
noncomputable def indicatorExp {V : Type*} (s : Finset V) : V →₀ ℕ :=
  s.sum fun i ↦ Finsupp.single i 1

/-- Definitional formula for `indicatorExp`. -/
theorem indicatorExp_def {V : Type*} (s : Finset V) :
    indicatorExp s = s.sum fun i ↦ Finsupp.single i 1 := (rfl)

/-- The indicator exponent of the empty set is `0`. -/
@[simp]
theorem indicatorExp_empty {V : Type*} : indicatorExp (∅ : Finset V) = 0 := by
  simp [indicatorExp_def]

/-- Evaluation of `indicatorExp s` at a variable `i : V`. -/
@[simp, grind =]
theorem indicatorExp_apply {V : Type*} [DecidableEq V] (s : Finset V) (i : V) :
    indicatorExp s i = if i ∈ s then 1 else 0 := by
  simp [indicatorExp_def, Finset.sum_apply, Finsupp.single_apply]

/-- Support of `indicatorExp s`. -/
@[simp]
theorem support_indicatorExp {V : Type*} (s : Finset V) : (indicatorExp s).support = s := by
  rw [indicatorExp_def, MvPolynomial.support_finset_sum_single_one]

/-- Degree of `indicatorExp s` equals `s.card`. -/
@[simp]
theorem degree_indicatorExp {V : Type*} (s : Finset V) : (indicatorExp s).degree = s.card := by
  classical
  simp [indicatorExp_def, map_sum, Finsupp.degree_single]

/-- `indicatorExp s ≤ μ` iff `s ⊆ μ.support`. -/
theorem indicatorExp_le_iff {V : Type*} {s : Finset V} {μ : V →₀ ℕ} :
    indicatorExp s ≤ μ ↔ s ⊆ μ.support := by
  rw [indicatorExp_def, MvPolynomial.finset_sum_single_one_le_iff, Finset.coe_subset]

/-- `indicatorExp` converts disjoint unions into sums. -/
theorem indicatorExp_union {V : Type*} [DecidableEq V] {s t : Finset V} (h : Disjoint s t) :
    indicatorExp (s ∪ t) = indicatorExp s + indicatorExp t := by
  rw [indicatorExp_def, Finset.sum_union h, ← indicatorExp_def, ← indicatorExp_def]

private lemma squarefreeMonomial_eq_monomial_indicatorExp {V : Type*} (R : Type*) [CommSemiring R]
    (s : Finset V) :
    MvPolynomial.squarefreeMonomial R s = MvPolynomial.monomial (indicatorExp s) (1 : R) := by
  rw [indicatorExp_def, MvPolynomial.squarefreeMonomial_eq_monomial]

private lemma coeff_mul_monomial_one {V : Type*} {R : Type*} [CommSemiring R]
    (p : MvPolynomial V R) (α μ : V →₀ ℕ) :
    (p * MvPolynomial.monomial α (1 : R)).coeff μ = if α ≤ μ then p.coeff (μ - α) else 0 := by
  classical
  rw [MvPolynomial.coeff_mul]
  split_ifs with hα
  · rw [Finset.sum_eq_single (μ - α, α)]
    · simp
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab
      rw [MvPolynomial.coeff_monomial]
      split_ifs with hb
      · subst hb
        exfalso
        apply hne
        refine Prod.ext ?_ rfl
        ext v
        have hv := congrArg (fun f : V →₀ ℕ ↦ f v) hab
        simp only [Finsupp.add_apply, Finsupp.tsub_apply] at hv ⊢
        omega
      · simp
    · intro hmem
      exfalso
      apply hmem
      rw [Finset.mem_antidiagonal]
      ext v
      have hv := hα v
      simp only [Finsupp.add_apply, Finsupp.tsub_apply]
      omega
  · refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    rw [MvPolynomial.coeff_monomial]
    split_ifs with hb
    · exfalso
      apply hα
      intro v
      have hv := congrArg (fun f : V →₀ ℕ ↦ f v) hab
      simp only [Finsupp.add_apply] at hv
      have hbv : α v = b v := congrArg (fun f : V →₀ ℕ ↦ f v) hb
      omega
    · simp

private lemma coeff_syzygyMap_eq_zero_of_mem {V : Type*} {R : Type*} [CommRing R] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} {c : S → MvPolynomial V R}
    (hc : c ∈ syzygyMod R S) (μ : V →₀ ℕ) :
    ∑ u ∈ Finset.univ.filter (fun u : S ↦ indicatorExp u.1.1 ≤ μ),
      (c u).coeff (μ - indicatorExp u.1.1) = 0 := by
  classical
  have hsum : ∑ u : S, c u * MvPolynomial.squarefreeMonomial R u.1.1 = 0 :=
    (mem_syzygyMod_iff R).mp hc
  have hcoeff := congrArg (fun p : MvPolynomial V R ↦ p.coeff μ) hsum
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_sum,
    squarefreeMonomial_eq_monomial_indicatorExp, coeff_mul_monomial_one] at hcoeff
  simpa only [Finset.sum_filter] using hcoeff

private lemma tsub_indicatorExp_union_add_sdiff {V : Type*} [DecidableEq V] {a b : Finset V}
    {μ : V →₀ ℕ} (ha : indicatorExp a ≤ μ) (hb : indicatorExp b ≤ μ) :
    (μ - indicatorExp (a ∪ b)) + indicatorExp (a \ b) = μ - indicatorExp b := by
  have hunion : indicatorExp (a ∪ b) = indicatorExp (a \ b) + indicatorExp b := by
    rw [← indicatorExp_union disjoint_sdiff_self_left, Finset.sdiff_union_self_eq_union]
  have hle : indicatorExp (a ∪ b) ≤ μ :=
    indicatorExp_le_iff.mpr (Finset.union_subset (indicatorExp_le_iff.mp ha)
      (indicatorExp_le_iff.mp hb))
  ext v
  have h1 := hle v
  have h2 := congrArg (fun f : V →₀ ℕ ↦ f v) hunion
  simp only [Finsupp.add_apply, Finsupp.tsub_apply] at h1 h2 ⊢
  omega

/-- Over any commutative ring `R`, the Schreyer syzygies `syzygyGen R S u v` span `syzygyMod R S`
(`eq:basis`). -/
theorem syzygyMod_eq_span_syzygyGen {V : Type*} [DecidableEq V] (R : Type*) [CommRing R]
    {d : ℕ} (S : Finset {s : Finset V // s.card = d}) :
    syzygyMod R S =
      Submodule.span (MvPolynomial V R) (Set.range fun e : S × S ↦ syzygyGen R S e.1 e.2) := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro c hc
    let M : Finset (V →₀ ℕ) :=
      Finset.univ.biUnion fun u : S ↦ (c u).support.image fun β ↦ β + indicatorExp u.1.1
    let cDeg (μ : V →₀ ℕ) : S → MvPolynomial V R := fun u ↦
      if indicatorExp u.1.1 ≤ μ then
        MvPolynomial.monomial (μ - indicatorExp u.1.1) ((c u).coeff (μ - indicatorExp u.1.1))
      else 0
    have hc_eq : c = ∑ μ ∈ M, cDeg μ := by
      ext u β
      simp only [Finset.sum_apply, MvPolynomial.coeff_sum]
      by_cases hβ : β ∈ (c u).support
      · have hμ_mem : β + indicatorExp u.1.1 ∈ M :=
          Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, Finset.mem_image.mpr ⟨β, hβ, rfl⟩⟩
        rw [Finset.sum_eq_single (β + indicatorExp u.1.1)]
        · have hle : indicatorExp u.1.1 ≤ β + indicatorExp u.1.1 := le_add_self
          simp only [cDeg, hle, ↓reduceIte, add_tsub_cancel_right, MvPolynomial.coeff_monomial]
        · intro μ _ hμne
          simp only [cDeg]
          split_ifs with hle
          · rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
            intro hsub
            exfalso
            apply hμne
            rw [← hsub]
            ext v
            have hv := hle v
            simp only [Finsupp.add_apply, Finsupp.tsub_apply]
            omega
          · rfl
        · intro hnot; exact absurd hμ_mem hnot
      · have h0 : (c u).coeff β = 0 := MvPolynomial.notMem_support_iff.mp hβ
        rw [h0]
        symm
        refine Finset.sum_eq_zero fun μ _ ↦ ?_
        simp only [cDeg]
        split_ifs with hle
        · rw [MvPolynomial.coeff_monomial]
          split_ifs with hsub
          · subst hsub; exact h0
          · rfl
        · rfl
    rw [hc_eq]
    refine Submodule.sum_mem _ fun μ _ ↦ ?_
    let Sμ : Finset S := Finset.univ.filter fun u : S ↦ indicatorExp u.1.1 ≤ μ
    by_cases hSne : Sμ.Nonempty
    · obtain ⟨u₀, hu₀⟩ := hSne
      have hu₀_le : indicatorExp u₀.1.1 ≤ μ := (Finset.mem_filter.mp hu₀).2
      have hspan_mem :
          (∑ u ∈ Sμ,
              MvPolynomial.monomial (μ - indicatorExp (u₀.1.1 ∪ u.1.1))
                  ((c u).coeff (μ - indicatorExp u.1.1)) •
                syzygyGen R S u₀ u) ∈
            Submodule.span (MvPolynomial V R)
              (Set.range fun e : S × S ↦ syzygyGen R S e.1 e.2) :=
        Submodule.sum_mem _ fun u _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨(u₀, u), rfl⟩)
      suffices hEq :
          (∑ u ∈ Sμ,
              MvPolynomial.monomial (μ - indicatorExp (u₀.1.1 ∪ u.1.1))
                  ((c u).coeff (μ - indicatorExp u.1.1)) •
                syzygyGen R S u₀ u) = cDeg μ by
        exact hEq ▸ hspan_mem
      ext w
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, syzygyGen_apply, mul_sub]
      rw [Finset.sum_sub_distrib]
      have hterm₁ : ∀ u ∈ Sμ,
          MvPolynomial.monomial (μ - indicatorExp (u₀.1.1 ∪ u.1.1))
              ((c u).coeff (μ - indicatorExp u.1.1)) *
            (if w = u then MvPolynomial.squarefreeMonomial R (u₀.1.1 \ u.1.1) else 0) =
            if w = u then cDeg μ w else 0 := fun u hu ↦ by
        have hu_le : indicatorExp u.1.1 ≤ μ := (Finset.mem_filter.mp hu).2
        split_ifs with hwu
        · subst hwu
          rw [squarefreeMonomial_eq_monomial_indicatorExp, MvPolynomial.monomial_mul_monomial,
            mul_one, tsub_indicatorExp_union_add_sdiff hu₀_le hu_le]
          simp [cDeg, hu_le]
        · simp
      have hterm₂ : ∀ u ∈ Sμ,
          MvPolynomial.monomial (μ - indicatorExp (u₀.1.1 ∪ u.1.1))
              ((c u).coeff (μ - indicatorExp u.1.1)) *
            (if w = u₀ then MvPolynomial.squarefreeMonomial R (u.1.1 \ u₀.1.1) else 0) =
            if w = u₀ then
              MvPolynomial.monomial (μ - indicatorExp u₀.1.1)
                ((c u).coeff (μ - indicatorExp u.1.1))
            else 0 := fun u hu ↦ by
        have hu_le : indicatorExp u.1.1 ≤ μ := (Finset.mem_filter.mp hu).2
        split_ifs with hwu
        · rw [squarefreeMonomial_eq_monomial_indicatorExp, MvPolynomial.monomial_mul_monomial,
            mul_one, Finset.union_comm u₀.1.1 u.1.1,
            tsub_indicatorExp_union_add_sdiff hu_le hu₀_le]
        · simp
      rw [Finset.sum_congr rfl hterm₁, Finset.sum_congr rfl hterm₂]
      have hsum₂ :
          (∑ u ∈ Sμ,
            if w = u₀ then
              MvPolynomial.monomial (μ - indicatorExp u₀.1.1)
                ((c u).coeff (μ - indicatorExp u.1.1))
            else 0) = 0 := by
        split_ifs with hwu
        · rw [← map_sum, coeff_syzygyMap_eq_zero_of_mem hc μ, MvPolynomial.monomial_zero]
        · simp
      rw [hsum₂, sub_zero]
      by_cases hw : w ∈ Sμ
      · rw [Finset.sum_eq_single w]
        · simp
        · intro u _ huw
          simp [huw.symm]
        · intro hnot; exact absurd hw hnot
      · have hw_le : ¬ indicatorExp w.1.1 ≤ μ := fun hle ↦
          hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hle⟩)
        have hsum0 : (∑ u ∈ Sμ, if w = u then cDeg μ w else 0) = 0 :=
          Finset.sum_eq_zero fun u hu ↦ by
            have hne : w ≠ u := fun heq ↦ hw (heq ▸ hu)
            simp [hne]
        rw [hsum0]
        simp [cDeg, hw_le]
    · have hc0 : cDeg μ = 0 := by
        ext w
        have hw_le : ¬ indicatorExp w.1.1 ≤ μ := fun hle ↦
          hSne ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hle⟩⟩
        simp [cDeg, hw_le]
      rw [hc0]
      exact Submodule.zero_mem _
  · rintro _ ⟨e, rfl⟩
    exact mem_syzygyMod_syzygyGen R S e.1 e.2

end SchreyerBasis

/-! ### 2. Walk-in-Union Characterization of `IsReducibleEdge` -/

section WalkCharacterization

private def liftWalkToUnion {V : Type*} [DecidableEq V] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} (W : Finset V) :
    ∀ {a b : S} (p : (SimpleGraph.generatorGraph S).Walk a b)
      (ha : a.1.1 ⊆ W) (hb : b.1.1 ⊆ W),
      (∀ z ∈ p.support, z.1.1 ⊆ W) →
      ((SimpleGraph.generatorGraph S).induce {x : S | x.1.1 ⊆ W}).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons (v := c) hadj q, _, hb, hmem =>
    have hc : c.1.1 ⊆ W := hmem c (by simp)
    .cons (v := ⟨c, hc⟩) (SimpleGraph.induce_adj.mpr hadj)
      (liftWalkToUnion W q hc hb fun z hz ↦ hmem z (by simp [hz]))

private lemma mapWalkFromSubgraph {V : Type*} [DecidableEq V] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} (W : Finset V) {a b : S}
    {ha : a.1.1 ⊆ W} {hb : b.1.1 ⊆ W}
    (w : ((SimpleGraph.generatorGraph S).induce {x : S | x.1.1 ⊆ W}).Walk ⟨a, ha⟩ ⟨b, hb⟩) :
    ∃ p : (SimpleGraph.generatorGraph S).Walk a b, ∀ z ∈ p.support, z.1.1 ⊆ W := by
  refine ⟨w.map ⟨Subtype.val, fun h ↦ SimpleGraph.induce_adj.mp h⟩, fun z hz ↦ ?_⟩
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
  obtain ⟨y, _, rfl⟩ := hz
  exact y.2

private lemma sdiff_union_sdiff_eq_sdiff {V : Type*} [DecidableEq V] {a b W : Finset V}
    (ha : a ⊆ W) : (W \ (a ∪ b)) ∪ (a \ b) = W \ b := by
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (⟨hxW, hxab⟩ | ⟨hxa, hxb⟩)
    · exact ⟨hxW, fun hxb ↦ hxab (Or.inr hxb)⟩
    · exact ⟨ha hxa, hxb⟩
  · rintro ⟨hxW, hxb⟩
    by_cases hxa : x ∈ a
    · exact Or.inr ⟨hxa, hxb⟩
    · exact Or.inl ⟨hxW, fun h ↦ h.elim hxa hxb⟩

private lemma squarefreeMonomial_sdiff_smul_syzygyGen {V : Type*} [DecidableEq V]
    (R : Type*) [CommRing R] {d : ℕ} (S : Finset {s : Finset V // s.card = d})
    {W : Finset V} {a b : S} (ha : a.1.1 ⊆ W) (hb : b.1.1 ⊆ W) :
    MvPolynomial.squarefreeMonomial R (W \ (a.1.1 ∪ b.1.1)) • syzygyGen R S a b =
      MvPolynomial.squarefreeMonomial R (W \ b.1.1) • Pi.single b 1 -
        MvPolynomial.squarefreeMonomial R (W \ a.1.1) • Pi.single a 1 := by
  rw [syzygyGen_def, smul_sub, smul_smul, smul_smul]
  have hdisj₁ : Disjoint (W \ (a.1.1 ∪ b.1.1)) (a.1.1 \ b.1.1) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      (Finset.mem_sdiff.mp hx₁).2 (Finset.mem_union_left _ (Finset.mem_sdiff.mp hx₂).1)
  have hdisj₂ : Disjoint (W \ (a.1.1 ∪ b.1.1)) (b.1.1 \ a.1.1) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      (Finset.mem_sdiff.mp hx₁).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hx₂).1)
  rw [← MvPolynomial.squarefreeMonomial_union R hdisj₁,
    ← MvPolynomial.squarefreeMonomial_union R hdisj₂,
    sdiff_union_sdiff_eq_sdiff ha, Finset.union_comm a.1.1 b.1.1,
    sdiff_union_sdiff_eq_sdiff hb]

private lemma squarefreeMonomial_sdiff_smul_syzygyGen_mem_of_walk {V : Type*} [DecidableEq V]
    (R : Type*) [CommRing R] {d : ℕ} (S : Finset {s : Finset V // s.card = d})
    {W : Finset V} :
    ∀ {a b : S} (w : (SimpleGraph.generatorGraph S).Walk a b),
      (∀ x ∈ w.support, x.1.1 ⊆ W) →
      MvPolynomial.squarefreeMonomial R (W \ (a.1.1 ∪ b.1.1)) • syzygyGen R S a b ∈
        Submodule.span (MvPolynomial V R)
          ((fun e : S × S ↦ syzygyGen R S e.1 e.2) '' (levelEdges S 1 : Set (S × S)))
  | a, _, .nil, _ => by simp
  | a, b, .cons (v := c) hadj q, hmem => by
    have ha : a.1.1 ⊆ W := hmem a (by simp)
    have hc : c.1.1 ⊆ W := hmem c (by simp)
    have hb : b.1.1 ⊆ W := hmem b (SimpleGraph.Walk.end_mem_support _)
    have hadj_mem : syzygyGen R S a c ∈
        Submodule.span (MvPolynomial V R)
          ((fun e : S × S ↦ syzygyGen R S e.1 e.2) '' (levelEdges S 1 : Set (S × S))) :=
      Submodule.subset_span ⟨(a, c), mem_levelEdges_one_iff_adj.mpr hadj, rfl⟩
    have hstep := Submodule.smul_mem _
      (MvPolynomial.squarefreeMonomial R (W \ (a.1.1 ∪ c.1.1))) hadj_mem
    have hq := squarefreeMonomial_sdiff_smul_syzygyGen_mem_of_walk R S q
      fun x hx ↦ hmem x (by simp [hx])
    have hsum := Submodule.add_mem _ hstep hq
    have heq :
        MvPolynomial.squarefreeMonomial R (W \ (a.1.1 ∪ c.1.1)) • syzygyGen R S a c +
          MvPolynomial.squarefreeMonomial R (W \ (c.1.1 ∪ b.1.1)) • syzygyGen R S c b =
          MvPolynomial.squarefreeMonomial R (W \ (a.1.1 ∪ b.1.1)) • syzygyGen R S a b := by
      rw [squarefreeMonomial_sdiff_smul_syzygyGen R S ha hc,
        squarefreeMonomial_sdiff_smul_syzygyGen R S hc hb,
        squarefreeMonomial_sdiff_smul_syzygyGen R S ha hb]
      abel
    exact heq ▸ hsum

/-- Over any nontrivial commutative ring `R`, an edge `(u, v)` is reducible iff `u` and `v` are
joined by a walk in `generatorGraph S` whose vertices are all subsets of `u.1.1 ∪ v.1.1`
(`src/appendices/linear_ideals.tex:132-137`). -/
theorem isReducibleEdge_iff_walk_in_union {V : Type*} [DecidableEq V] (R : Type*)
    [CommRing R] [Nontrivial R] {d : ℕ} (S : Finset {s : Finset V // s.card = d}) (u v : S) :
    IsReducibleEdge R S u v ↔
      ∃ w : (SimpleGraph.generatorGraph S).Walk u v, ∀ x ∈ w.support, x.1.1 ⊆ u.1.1 ∪ v.1.1 := by
  classical
  constructor
  · intro hred
    rcases eq_or_ne u v with rfl | huv
    · exact ⟨.nil, fun x hx ↦ by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        subst hx; exact Finset.subset_union_left⟩
    obtain ⟨r, hr⟩ := (isReducibleEdge_iff_exists_coeff R S u v).mp hred
    let W : Finset V := u.1.1 ∪ v.1.1
    let μ : V →₀ ℕ := indicatorExp W
    let G₀ := (SimpleGraph.generatorGraph S).induce {x : S | x.1.1 ⊆ W}
    have huW : u.1.1 ⊆ W := Finset.subset_union_left
    have hvW : v.1.1 ⊆ W := Finset.subset_union_right
    by_contra! hnowalk
    have hnotReach : ¬ G₀.Reachable ⟨u, huW⟩ ⟨v, hvW⟩ := fun ⟨w⟩ ↦ by
      obtain ⟨p, hp⟩ := mapWalkFromSubgraph W w
      obtain ⟨x, hx, hnx⟩ := hnowalk p
      exact hnx (hp x hx)
    let C : Finset S := Finset.univ.filter fun w : S ↦
      ∃ hw : w.1.1 ⊆ W, G₀.Reachable ⟨u, huW⟩ ⟨w, hw⟩
    have huC : u ∈ C :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, huW, SimpleGraph.Reachable.refl _⟩
    have hvC : v ∉ C := fun hvmem ↦ hnotReach (Finset.mem_filter.mp hvmem).2.2
    have hcoeff_sum_lhs :
        ∑ w ∈ C, (syzygyGen R S u v w).coeff (μ - indicatorExp w.1.1) = (-1 : R) := by
      rw [Finset.sum_eq_single u]
      · have hle : indicatorExp (v.1.1 \ u.1.1) ≤ μ - indicatorExp u.1.1 := by
          intro x
          simp only [μ, indicatorExp_apply, Finsupp.tsub_apply, Finset.mem_sdiff, Finset.mem_union,
            W]
          by_cases hxv : x ∈ v.1.1 <;> by_cases hxu : x ∈ u.1.1 <;> simp [hxv, hxu]
        have hsyz_u :
            syzygyGen R S u v u = - MvPolynomial.squarefreeMonomial R (v.1.1 \ u.1.1) := by
          simp [syzygyGen_apply, huv]
        rw [hsyz_u, MvPolynomial.coeff_neg,
          squarefreeMonomial_eq_monomial_indicatorExp, MvPolynomial.coeff_monomial,
          ite_eq_left_iff.mpr]
        intro hne
        exfalso
        apply hne
        ext x
        simp only [μ, indicatorExp_apply, Finsupp.tsub_apply, Finset.mem_sdiff, Finset.mem_union,
          W]
        by_cases hxu : x ∈ u.1.1 <;> by_cases hxv : x ∈ v.1.1 <;> simp [hxu, hxv]
      · intro w hw hwu
        have hwv : w ≠ v := fun heq ↦ hvC (heq ▸ hw)
        simp [syzygyGen_apply, hwv, hwu]
      · intro hnot; exact absurd huC hnot
    have hterm_rhs : ∀ (w : S) (e : S × S),
        e ∈ levelEdges S 1 → w.1.1 ⊆ W →
        (r e * syzygyGen R S e.1 e.2 w).coeff (μ - indicatorExp w.1.1) =
          (if e.1.1.1 ⊆ W ∧ e.2.1.1 ⊆ W then
            (if w = e.2 then (r e).coeff (μ - indicatorExp (e.1.1.1 ∪ e.2.1.1)) else 0) -
              (if w = e.1 then (r e).coeff (μ - indicatorExp (e.1.1.1 ∪ e.2.1.1)) else 0)
          else 0) := fun w e he hwW ↦ by
      have hadj_e : (SimpleGraph.generatorGraph S).Adj e.1 e.2 :=
        mem_levelEdges_one_iff_adj.mp he
      have hne_e : e.1 ≠ e.2 := hadj_e.ne
      have hw_le : indicatorExp w.1.1 ≤ μ := by
        rwa [indicatorExp_le_iff, support_indicatorExp]
      by_cases hwe₂ : w = e.2
      · subst hwe₂
        have hsyz : syzygyGen R S e.1 e.2 e.2 =
            MvPolynomial.squarefreeMonomial R (e.1.1.1 \ e.2.1.1) := by
          simp [syzygyGen_apply, hne_e.symm]
        rw [hsyz, squarefreeMonomial_eq_monomial_indicatorExp, coeff_mul_monomial_one]
        by_cases he₁W : e.1.1.1 ⊆ W
        · have he₁_le : indicatorExp e.1.1.1 ≤ μ := by
            rwa [indicatorExp_le_iff, support_indicatorExp]
          have hle_diff : indicatorExp (e.1.1.1 \ e.2.1.1) ≤ μ - indicatorExp e.2.1.1 := by
            intro x
            have h1 := he₁_le x
            simp only [indicatorExp_apply, Finsupp.tsub_apply, Finset.mem_sdiff] at h1 ⊢
            by_cases hx₁ : x ∈ e.1.1.1 <;> by_cases hx₂ : x ∈ e.2.1.1
            · simp [hx₁, hx₂]
            · simpa [hx₁, hx₂] using h1
            · simp [hx₁, hx₂]
            · simp [hx₁, hx₂]
          have hW_true : (e.1.1.1 ⊆ W ∧ e.2.1.1 ⊆ W) = True := eq_true ⟨he₁W, hwW⟩
          simp only [hle_diff, ↓reduceIte, hW_true, hne_e.symm, sub_zero]
          congr 1
          ext x
          have h1 := he₁_le x
          have h2 := hw_le x
          simp only [indicatorExp_apply, Finsupp.tsub_apply, Finset.mem_sdiff, Finset.mem_union]
            at h1 h2 ⊢
          by_cases hx₁ : x ∈ e.1.1.1 <;> by_cases hx₂ : x ∈ e.2.1.1
          · simp [hx₁, hx₂]
          · simp [hx₁, hx₂]
          · simp [hx₁, hx₂]
          · simp [hx₁, hx₂]
        · have hnot_le : ¬ indicatorExp (e.1.1.1 \ e.2.1.1) ≤ μ - indicatorExp e.2.1.1 := by
            intro hle_diff
            apply he₁W
            intro x hx₁
            by_cases hx₂ : x ∈ e.2.1.1
            · exact hwW hx₂
            · have hle_x := hle_diff x
              simp only [indicatorExp_apply, Finsupp.tsub_apply, Finset.mem_sdiff, hx₁, hx₂,
                not_false_eq_true, and_self, ↓reduceIte, Nat.sub_zero] at hle_x
              have hx_le_μ : indicatorExp {x} ≤ μ := by
                intro y
                by_cases hy : y = x
                · subst hy; simpa [indicatorExp_apply] using hle_x
                · simp [indicatorExp_apply, hy]
              exact (support_indicatorExp W ▸ indicatorExp_le_iff.mp hx_le_μ)
                (Finset.mem_singleton_self x)
          have hW_false : (e.1.1.1 ⊆ W ∧ e.2.1.1 ⊆ W) = False := eq_false (fun h ↦ he₁W h.1)
          simp only [hnot_le, ↓reduceIte, hW_false]
      · by_cases hwe₁ : w = e.1
        · subst hwe₁
          have hsyz : syzygyGen R S e.1 e.2 e.1 =
              - MvPolynomial.squarefreeMonomial R (e.2.1.1 \ e.1.1.1) := by
            simp [syzygyGen_apply, hne_e]
          rw [hsyz, mul_neg, MvPolynomial.coeff_neg,
            squarefreeMonomial_eq_monomial_indicatorExp, coeff_mul_monomial_one]
          by_cases he₂W : e.2.1.1 ⊆ W
          · have he₂_le : indicatorExp e.2.1.1 ≤ μ := by
              rwa [indicatorExp_le_iff, support_indicatorExp]
            have hle_diff : indicatorExp (e.2.1.1 \ e.1.1.1) ≤ μ - indicatorExp e.1.1.1 := by
              intro x
              have h2 := he₂_le x
              simp only [indicatorExp_apply, Finsupp.tsub_apply, Finset.mem_sdiff] at h2 ⊢
              by_cases hx₁ : x ∈ e.1.1.1 <;> by_cases hx₂ : x ∈ e.2.1.1
              · simp [hx₁, hx₂]
              · simp [hx₁, hx₂]
              · simpa [hx₁, hx₂] using h2
              · simp [hx₁, hx₂]
            have hW_true : (e.1.1.1 ⊆ W ∧ e.2.1.1 ⊆ W) = True := eq_true ⟨hwW, he₂W⟩
            simp only [hle_diff, ↓reduceIte, hW_true, hne_e, zero_sub]
            congr 2
            ext x
            have h1 := hw_le x
            have h2 := he₂_le x
            simp only [indicatorExp_apply, Finsupp.tsub_apply, Finset.mem_sdiff, Finset.mem_union]
              at h1 h2 ⊢
            by_cases hx₁ : x ∈ e.1.1.1 <;> by_cases hx₂ : x ∈ e.2.1.1
            · simp [hx₁, hx₂]
            · simp [hx₁, hx₂]
            · simp [hx₁, hx₂]
            · simp [hx₁, hx₂]
          · have hnot_le : ¬ indicatorExp (e.2.1.1 \ e.1.1.1) ≤ μ - indicatorExp e.1.1.1 := by
              intro hle_diff
              apply he₂W
              intro x hx₂
              by_cases hx₁ : x ∈ e.1.1.1
              · exact hwW hx₁
              · have hle_x := hle_diff x
                simp only [indicatorExp_apply, Finsupp.tsub_apply, Finset.mem_sdiff, hx₂, hx₁,
                  not_false_eq_true, and_self, ↓reduceIte, Nat.sub_zero] at hle_x
                have hx_le_μ : indicatorExp {x} ≤ μ := by
                  intro y
                  by_cases hy : y = x
                  · subst hy; simpa [indicatorExp_apply] using hle_x
                  · simp [indicatorExp_apply, hy]
                exact (support_indicatorExp W ▸ indicatorExp_le_iff.mp hx_le_μ)
                  (Finset.mem_singleton_self x)
            have hW_false : (e.1.1.1 ⊆ W ∧ e.2.1.1 ⊆ W) = False := eq_false (fun h ↦ he₂W h.2)
            simp only [hnot_le, ↓reduceIte, neg_zero, hW_false]
        · have hsyz : syzygyGen R S e.1 e.2 w = 0 := by
            simp [syzygyGen_apply, hwe₂, hwe₁]
          simp [hsyz, hwe₂, hwe₁]
    have hcoeff_sum_rhs :
        ∑ w ∈ C, (∑ e ∈ levelEdges S 1, r e • syzygyGen R S e.1 e.2 w).coeff
          (μ - indicatorExp w.1.1) = 0 := by
      simp only [MvPolynomial.coeff_sum, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have hterm_e : ∀ w ∈ C,
          (r e * syzygyGen R S e.1 e.2 w).coeff (μ - indicatorExp w.1.1) =
            (if e.1.1.1 ⊆ W ∧ e.2.1.1 ⊆ W then
              (if w = e.2 then (r e).coeff (μ - indicatorExp (e.1.1.1 ∪ e.2.1.1)) else 0) -
                (if w = e.1 then (r e).coeff (μ - indicatorExp (e.1.1.1 ∪ e.2.1.1)) else 0)
            else 0) := fun w hw ↦ hterm_rhs w e he (Finset.mem_filter.mp hw).2.1
      rw [Finset.sum_congr rfl hterm_e]
      by_cases hW : e.1.1.1 ⊆ W ∧ e.2.1.1 ⊆ W
      · have hW_true : (e.1.1.1 ⊆ W ∧ e.2.1.1 ⊆ W) = True := eq_true hW
        simp only [hW_true, ite_true]
        have hadj₀ : G₀.Adj ⟨e.1, hW.1⟩ ⟨e.2, hW.2⟩ :=
          SimpleGraph.induce_adj.mpr (mem_levelEdges_one_iff_adj.mp he)
        have hC_iff : e.1 ∈ C ↔ e.2 ∈ C := by
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, hr₁⟩ ↦ ⟨hW.2, hr₁.trans (SimpleGraph.Adj.reachable hadj₀)⟩,
            fun ⟨_, hr₂⟩ ↦ ⟨hW.1, hr₂.trans (SimpleGraph.Adj.reachable hadj₀.symm)⟩⟩
        rw [Finset.sum_sub_distrib]
        by_cases he₁C : e.1 ∈ C
        · have he₂C : e.2 ∈ C := hC_iff.mp he₁C
          rw [Finset.sum_ite_eq' C e.2, Finset.sum_ite_eq' C e.1]
          simp [he₁C, he₂C]
        · have he₂C : e.2 ∉ C := fun h ↦ he₁C (hC_iff.mpr h)
          rw [Finset.sum_ite_eq' C e.2, Finset.sum_ite_eq' C e.1]
          simp [he₁C, he₂C]
      · have hW_false : (e.1.1.1 ⊆ W ∧ e.2.1.1 ⊆ W) = False := eq_false hW
        simp [hW_false]
    have hEq_sum : (-1 : R) = 0 := by
      have h1 : ∑ w ∈ C, (syzygyGen R S u v w).coeff (μ - indicatorExp w.1.1) =
          ∑ w ∈ C, (∑ e ∈ levelEdges S 1, r e • syzygyGen R S e.1 e.2 w).coeff
            (μ - indicatorExp w.1.1) :=
        Finset.sum_congr rfl fun w _ ↦ by
          have hrw := congrArg (fun c : S → MvPolynomial V R ↦
            (c w).coeff (μ - indicatorExp w.1.1)) hr
          simpa only [Finset.sum_apply, Pi.smul_apply] using hrw
      rw [hcoeff_sum_lhs, hcoeff_sum_rhs] at h1
      exact h1
    exact one_ne_zero (neg_eq_zero.mp hEq_sum)
  · rintro ⟨w, hw⟩
    rw [isReducibleEdge_def]
    have hmem := squarefreeMonomial_sdiff_smul_syzygyGen_mem_of_walk R S w hw
    simpa only [Finset.sdiff_self, MvPolynomial.squarefreeMonomial_empty, one_smul] using hmem

end WalkCharacterization

/-! ### 3. Characterization of Linear Presentation -/

section LinearPresentationCharacterization

open CategoryTheory CategoryTheory.Abelian

universe u

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private lemma span_indicatorExp_eq_squarefreeMonomialIdeal {V : Type u} (k : Type u) [Field k]
    {d : ℕ} (S : Finset {s : Finset V // s.card = d}) :
    MvPolynomial.squarefreeMonomialIdeal k S =
      Ideal.span ((fun β : V →₀ ℕ ↦ MvPolynomial.monomial β (1 : k)) ''
        ((fun s : {s : Finset V // s.card = d} ↦ indicatorExp s.1) ''
          (S : Set {s : Finset V // s.card = d}))) := by
  rw [MvPolynomial.squarefreeMonomialIdeal_def]
  congr 1
  ext p
  simp only [Set.mem_image, Finset.mem_coe, exists_exists_and_eq_and]
  exact exists_congr fun s ↦ and_congr_right fun _ ↦ by
    rw [squarefreeMonomial_eq_monomial_indicatorExp]

private noncomputable def presGen {V : Type u} (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (u : S) :
    (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
      (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S)).grading.piece (d : ℤ) :=
  ⟨⟨MvPolynomial.squarefreeMonomial k u.1.1,
      MvPolynomial.squarefreeMonomial_mem_squarefreeMonomialIdeal k u.2⟩, by
    rw [TauCeti.GradedModuleCat.mem_ofIdeal_piece_iff]
    dsimp only
    rw [squarefreeMonomial_eq_monomial_indicatorExp,
      show (d : ℤ) = ((indicatorExp u.1.1).degree : ℤ) by rw [degree_indicatorExp, u.1.2]]
    exact TauCeti.monomial_mem_mvPolynomialGrade V k (indicatorExp u.1.1) 1⟩

private noncomputable def presMap {V : Type u} (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) (fun _ : S ↦ (d : ℤ)) ⟶
      TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
        (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S) :=
  TauCeti.GradedModuleCat.freeLift (presGen k S)

private lemma presMap_surjective {V : Type u} (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    Function.Surjective (presMap k S).hom := by
  rw [presMap, TauCeti.GradedModuleCat.freeLift_surjective_iff]
  refine top_unique fun y _ ↦ ?_
  rcases y with ⟨f, hf⟩
  have hf' : f ∈ Ideal.span (MvPolynomial.squarefreeMonomial k ''
      (Subtype.val '' (S : Set {s : Finset V // s.card = d}))) := by
    simpa only [MvPolynomial.squarefreeMonomialIdeal_def] using hf
  let J := TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
    (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S)
  let U : Submodule (MvPolynomial V k) J :=
    Submodule.span (MvPolynomial V k) (Set.range fun u : S ↦ (presGen k S u : J))
  have hmem : ∀ (g : MvPolynomial V k)
      (hg : g ∈ Ideal.span (MvPolynomial.squarefreeMonomial k ''
        (Subtype.val '' (S : Set {s : Finset V // s.card = d})))),
      (⟨g, by simpa only [MvPolynomial.squarefreeMonomialIdeal_def] using hg⟩ : J) ∈ U := by
    intro g hg
    refine Submodule.span_induction
      (p := fun g hg ↦ (⟨g, by
        simpa only [MvPolynomial.squarefreeMonomialIdeal_def] using hg⟩ : J) ∈ U)
      ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    · exact U.zero_mem
    · intro a b ha hb haU hbU
      exact U.add_mem haU hbU
    · intro r a ha haU
      exact U.smul_mem r haU
  exact hmem f hf'

private noncomputable def presShortComplex {V : Type u} (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    ShortComplex (TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)) :=
  ShortComplex.mk (TauCeti.GradedModuleCat.kernelι (presMap k S)) (presMap k S)
    (TauCeti.GradedModuleCat.kernelι_comp (presMap k S))

private lemma presShortComplex_shortExact {V : Type u} (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) : (presShortComplex k S).ShortExact where
  exact := TauCeti.GradedModuleCat.exact_iff.mpr
    (LinearMap.exact_subtype_ker_map (presMap k S).hom)
  mono_f := (TauCeti.GradedModuleCat.mono_iff_injective _).mpr (Submodule.subtype_injective _)
  epi_g := (TauCeti.GradedModuleCat.epi_iff_surjective _).mpr (presMap_surjective k S)

private noncomputable def presFreeEquiv {V : Type u} (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) (fun _ : S ↦ (d : ℤ)) ≃ₗ[
      MvPolynomial V k] (S → MvPolynomial V k) :=
  DirectSum.linearEquivFunOnFintype (MvPolynomial V k) S (fun _ ↦ MvPolynomial V k)

private lemma coe_presMap_eq_syzygyMap {V : Type u} (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d})
    (c : TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) (fun _ : S ↦ (d : ℤ))) :
    ((presMap k S).hom c).1 = syzygyMap k S (presFreeEquiv k S c) := by
  classical
  let A := MvPolynomial V k
  let lhsMap : TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k)
      (fun _ : S ↦ (d : ℤ)) →ₗ[A] A :=
    (MvPolynomial.squarefreeMonomialIdeal k S).subtype.comp (presMap k S).hom
  let rhsMap : TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k)
      (fun _ : S ↦ (d : ℤ)) →ₗ[A] A :=
    (syzygyMap k S).comp (presFreeEquiv k S).toLinearMap
  have heq : lhsMap = rhsMap := by
    apply DirectSum.linearMap_ext
    intro u
    apply LinearMap.ext_ring
    dsimp only [lhsMap, rhsMap, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearEquiv.coe_coe]
    have hsingle : presFreeEquiv k S (DirectSum.lof A S (fun _ ↦ A) u 1) = Pi.single u 1 := by
      ext w
      simp only [presFreeEquiv, DirectSum.linearEquivFunOnFintype_apply,
        DirectSum.lof_eq_of, DirectSum.of_apply, Pi.single_apply]
      by_cases huw : u = w <;> simp [huw, eq_comm]
    change ((presMap k S).hom (DirectSum.lof A S (fun _ ↦ A) u 1)).1 =
      syzygyMap k S (presFreeEquiv k S (DirectSum.lof A S (fun _ ↦ A) u 1))
    rw [presMap, TauCeti.GradedModuleCat.freeLift_lof, one_smul, hsingle, syzygyMap_single]
    rfl
  exact LinearMap.congr_fun heq c

private noncomputable def presKerEquivSyzygyMod {V : Type u} (k : Type u) [Field k]
    {d : ℕ} (S : Finset {s : Finset V // s.card = d}) :
    (presShortComplex k S).X₁ ≃ₗ[MvPolynomial V k] syzygyMod k S where
  toFun c := ⟨presFreeEquiv k S c.1, (mem_syzygyMod_iff k).mpr <| by
    rw [← syzygyMap_apply, ← coe_presMap_eq_syzygyMap k S c.1, LinearMap.mem_ker.mp c.2]
    rfl⟩
  invFun z := ⟨(presFreeEquiv k S).symm z.1, LinearMap.mem_ker.mpr <| Subtype.ext <| by
    rw [coe_presMap_eq_syzygyMap k S, (presFreeEquiv k S).apply_symm_apply, syzygyMap_apply]
    exact (mem_syzygyMod_iff k).mp z.2⟩
  left_inv c := Subtype.ext ((presFreeEquiv k S).symm_apply_apply c.1)
  right_inv z := Subtype.ext ((presFreeEquiv k S).apply_symm_apply z.1)
  map_add' c₁ c₂ := Subtype.ext ((presFreeEquiv k S).map_add c₁.1 c₂.1)
  map_smul' r c := Subtype.ext ((presFreeEquiv k S).map_smul r c.1)

private noncomputable def presGenKer {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (u v : S) : (presShortComplex k S).X₁ :=
  (presKerEquivSyzygyMod k S).symm ⟨syzygyGen k S u v, mem_syzygyMod_syzygyGen k S u v⟩

private lemma presGenKer_coord {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (u v w : S) :
    (presGenKer k S u v).1 w = syzygyGen k S u v w := by
  have h : presFreeEquiv k S (presGenKer k S u v).1 = syzygyGen k S u v :=
    congrArg Subtype.val ((presKerEquivSyzygyMod k S).apply_symm_apply
      ⟨syzygyGen k S u v, mem_syzygyMod_syzygyGen k S u v⟩)
  exact congrArg (fun f : S → MvPolynomial V k ↦ f w) h

private lemma span_presGenKer_eq_top {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    Submodule.span (MvPolynomial V k) (Set.range fun e : S × S ↦ presGenKer k S e.1 e.2) = ⊤ := by
  refine top_unique fun x _ ↦ ?_
  have hx : ((presKerEquivSyzygyMod k S x) : S → MvPolynomial V k) ∈
      Submodule.span (MvPolynomial V k) (Set.range fun e : S × S ↦ syzygyGen k S e.1 e.2) := by
    rw [← syzygyMod_eq_span_syzygyGen]
    exact (presKerEquivSyzygyMod k S x).2
  rw [Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨r, hr⟩ := hx
  have hx_eq : x = ∑ e : S × S, r e • presGenKer k S e.1 e.2 := by
    apply (presKerEquivSyzygyMod k S).injective
    rw [map_sum]
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [presGenKer, map_smul, LinearEquiv.apply_symm_apply, SetLike.val_smul]
    exact hr.symm
  rw [hx_eq]
  exact Submodule.sum_mem _ fun e _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)

private lemma mem_presKer_piece_iff {V : Type u} (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) {p : ℤ} {c : (presShortComplex k S).X₁} :
    c ∈ (presShortComplex k S).X₁.grading.piece p ↔
      ∀ w : S, c.1 w ∈ TauCeti.mvPolynomialGrade V k (p - (d : ℤ)) :=
  (TauCeti.InternalGrading.mem_ker_piece _ _).trans
    (TauCeti.GradedModuleCat.mem_free_piece_iff _ _ p c.1)

private lemma presGenKer_mem_piece {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) {u v : S} {l : ℕ}
    (hl : (u.1.1 \ v.1.1).card = l) :
    presGenKer k S u v ∈ (presShortComplex k S).X₁.grading.piece ((d : ℤ) + (l : ℤ)) := by
  rw [mem_presKer_piece_iff]
  intro w
  rw [presGenKer_coord, syzygyGen_apply, add_sub_cancel_left]
  have hmem₁ : MvPolynomial.squarefreeMonomial k (u.1.1 \ v.1.1) ∈
      TauCeti.mvPolynomialGrade V k (l : ℤ) := by
    rw [squarefreeMonomial_eq_monomial_indicatorExp, ← hl, ← degree_indicatorExp]
    exact TauCeti.monomial_mem_mvPolynomialGrade V k _ 1
  have hmem₂ : MvPolynomial.squarefreeMonomial k (v.1.1 \ u.1.1) ∈
      TauCeti.mvPolynomialGrade V k (l : ℤ) := by
    have hl' : (v.1.1 \ u.1.1).card = l :=
      (card_sdiff_comm_of_card_eq u.1 v.1).symm.trans hl
    rw [squarefreeMonomial_eq_monomial_indicatorExp, ← hl', ← degree_indicatorExp]
    exact TauCeti.monomial_mem_mvPolynomialGrade V k _ 1
  refine Submodule.sub_mem _ ?_ ?_
  · split_ifs
    · exact hmem₁
    · exact Submodule.zero_mem _
  · split_ifs
    · exact hmem₂
    · exact Submodule.zero_mem _

private lemma presKer_piece_eq_bot_of_le {V : Type u} (k : Type u) [Field k]
    {d : ℕ} (S : Finset {s : Finset V // s.card = d}) {p : ℤ} (hp : p ≤ (d : ℤ)) :
    (presShortComplex k S).X₁.grading.piece p = ⊥ := by
  classical
  refine (Submodule.eq_bot_iff _).mpr fun c hc ↦ ?_
  rw [mem_presKer_piece_iff] at hc
  rcases lt_or_eq_of_le hp with hlt | rfl
  · refine Subtype.ext (DFinsupp.ext fun u ↦ ?_)
    have hu := hc u
    rw [TauCeti.mvPolynomialGrade_of_neg V k (sub_neg.mpr hlt), Submodule.mem_bot] at hu
    change c.1 u = 0
    exact hu
  · have hc0 : ∀ u : S, c.1 u = MvPolynomial.C (MvPolynomial.constantCoeff (c.1 u)) := fun u ↦ by
      have hu := hc u
      rw [sub_self] at hu
      exact (congrArg Subtype.val
        ((TauCeti.mvPolynomialGradeZeroRingEquiv V k).left_inv ⟨c.1 u, hu⟩)).symm
    have hsyz : (∑ u : S, c.1 u * MvPolynomial.squarefreeMonomial k u.1.1) = 0 :=
      (mem_syzygyMod_iff k).mp (presKerEquivSyzygyMod k S c).2
    refine Subtype.ext (DFinsupp.ext fun w ↦ ?_)
    change c.1 w = 0
    rw [hc0 w]
    have hcoeff := congrArg (fun p : MvPolynomial V k ↦ p.coeff (indicatorExp w.1.1)) hsyz
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_sum] at hcoeff
    have hterm : ∀ u : S,
        (c.1 u * MvPolynomial.squarefreeMonomial k u.1.1).coeff (indicatorExp w.1.1) =
          if u = w then MvPolynomial.constantCoeff (c.1 u) else 0 := fun u ↦ by
      have hind : indicatorExp u.1.1 = indicatorExp w.1.1 ↔ u = w :=
        ⟨fun h ↦ Subtype.ext (Subtype.ext (by
          simpa only [support_indicatorExp] using congrArg Finsupp.support h)),
         fun h ↦ h ▸ rfl⟩
      conv_lhs =>
        rw [hc0 u, squarefreeMonomial_eq_monomial_indicatorExp, MvPolynomial.C_apply,
          MvPolynomial.monomial_mul_monomial, zero_add, mul_one, MvPolynomial.coeff_monomial]
      simp only [hind]
    rw [Finset.sum_congr rfl (fun u _ ↦ hterm u), Finset.sum_ite_eq' Finset.univ w,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ w) h)] at hcoeff
    rw [hcoeff, map_zero]

private lemma subsingleton_hom_presKer_of_le {V : Type u} (k : Type u) [Field k]
    {d : ℕ} (S : Finset {s : Finset V // s.card = d}) {j : ℤ} (hj : j ≤ (d : ℤ)) :
    Subsingleton
      ((presShortComplex k S).X₁ ⟶ (TauCeti.mvPolynomialResidueObj V k).shiftObj j) := by
  classical
  refine subsingleton_of_forall_eq 0 fun f ↦ TauCeti.GradedModuleCat.hom_ext <|
    LinearMap.ext fun x ↦ ?_
  rw [TauCeti.GradedModuleCat.hom_zero, LinearMap.zero_apply,
    ← DirectSum.sum_support_decompose (presShortComplex k S).X₁.grading.piece x, map_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  by_cases hp : p ≤ (d : ℤ)
  · rw [(Submodule.eq_bot_iff _).mp (presKer_piece_eq_bot_of_le k S hp) _
      (DirectSum.decompose (presShortComplex k S).X₁.grading.piece x p).2, map_zero]
  · have him := TauCeti.GradedModuleCat.map_mem f
      (DirectSum.decompose (presShortComplex k S).X₁.grading.piece x p).2
    rw [TauCeti.GradedModuleCat.mem_shiftObj_piece_iff] at him
    exact (Submodule.eq_bot_iff _).mp
      (TauCeti.mvPolynomialResidueObj_piece_eq_bot V k (by omega : p - j ≠ 0)) _ him

private lemma subsingleton_hom_presFree_of_ne {V : Type u} (k : Type u) [Field k]
    {d : ℕ} (S : Finset {s : Finset V // s.card = d}) {j : ℤ} (hj : j ≠ (d : ℤ)) :
    Subsingleton
      ((presShortComplex k S).X₂ ⟶ (TauCeti.mvPolynomialResidueObj V k).shiftObj j) := by
  refine subsingleton_of_forall_eq 0 fun f ↦ TauCeti.GradedModuleCat.free_hom_ext fun u ↦ ?_
  have hmem := TauCeti.GradedModuleCat.map_mem f
    (TauCeti.GradedModuleCat.freeGenerator_mem_free_piece
      (𝒜 := TauCeti.mvPolynomialGrade V k) (d := fun _ : S ↦ (d : ℤ)) u)
  rw [TauCeti.GradedModuleCat.mem_shiftObj_piece_iff] at hmem
  change f.hom (TauCeti.GradedModuleCat.freeGenerator u) = 0
  exact (Submodule.eq_bot_iff _).mp
    (TauCeti.mvPolynomialResidueObj_piece_eq_bot V k (sub_ne_zero.mpr hj.symm)) _ hmem

private noncomputable def ext1EquivHomPresKer {V : Type u} (k : Type u) [Field k]
    {d : ℕ} (S : Finset {s : Finset V // s.card = d}) {j : ℤ} (hj : j ≠ (d : ℤ)) :
    TauCeti.GradedExt.{u}
        (TauCeti.GradedModuleCat.shift (TauCeti.mvPolynomialGrade V k))
        (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
          (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S))
        (TauCeti.mvPolynomialResidueObj V k) 1 j ≃ₗ[k]
      ((presShortComplex k S).X₁ ⟶ (TauCeti.mvPolynomialResidueObj V k).shiftObj j) := by
  let 𝒜 := TauCeti.mvPolynomialGrade V k
  let K := TauCeti.mvPolynomialResidueObj V k
  let Yj := ((TauCeti.GradedModuleCat.shift 𝒜) ^ j).functor.obj K
  have hProjMod : Module.Projective (MvPolynomial V k)
      (DirectSum S fun _ : S ↦ MvPolynomial V k) := inferInstance
  have hProj : Projective (presShortComplex k S).X₂ :=
    let _ : Module.Projective (MvPolynomial V k) (presShortComplex k S).X₂ := hProjMod
    TauCeti.GradedModuleCat.projective_of_module_projective _
  have hSubFreeShift : Subsingleton ((presShortComplex k S).X₂ ⟶ Yj) :=
    let _ := subsingleton_hom_presFree_of_ne k S hj
    (TauCeti.GradedModuleCat.homShiftPowEquiv 𝒜
      (presShortComplex k S).X₂ K j).toEquiv.subsingleton
  have hRangeBot : (Linear.leftComp k Yj (presShortComplex k S).f).range = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr ?_
    rintro _ ⟨g, rfl⟩
    rw [hSubFreeShift.elim g 0, map_zero]
  let eQuot : TauCeti.HomCokernel k (presShortComplex k S).f Yj ≃ₗ[k]
      ((presShortComplex k S).X₁ ⟶ Yj) :=
    (LinearEquiv.ofBijective ((Linear.leftComp k Yj (presShortComplex k S).f).range.mkQ)
      ⟨(LinearMap.ker_eq_bot.mp (by rw [Submodule.ker_mkQ, hRangeBot])),
        Submodule.mkQ_surjective _⟩).symm
  exact (TauCeti.homCokernelEquivExt k (presShortComplex_shortExact k S) Yj).symm.trans
    (eQuot.trans (TauCeti.GradedModuleCat.homShiftPowEquiv 𝒜 (presShortComplex k S).X₁ K j))

private lemma moduleFinite_hom_presKer {V : Type u} (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (j : ℤ) :
    Module.Finite k
      ((presShortComplex k S).X₁ ⟶ (TauCeti.mvPolynomialResidueObj V k).shiftObj j) := by
  classical
  let ev : ((presShortComplex k S).X₁ ⟶ (TauCeti.mvPolynomialResidueObj V k).shiftObj j) →ₗ[k]
      (S × S → k) :=
    { toFun := fun f e ↦
        TauCeti.mvPolynomialResidueAlgEquiv V k (f.hom (presGenKer k S e.1 e.2))
      map_add' := fun f g ↦ funext fun e ↦ by simp
      map_smul' := fun r f ↦ funext fun e ↦ by simp }
  refine Module.Finite.of_injective ev ?_
  intro f g hfg
  apply TauCeti.GradedModuleCat.hom_ext
  rw [← sub_eq_zero]
  refine LinearMap.ker_eq_top.mp (top_unique ?_)
  rw [← span_presGenKer_eq_top k S, Submodule.span_le]
  rintro _ ⟨e, rfl⟩
  have he := congrFun hfg e
  dsimp only [ev] at he
  simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  exact (TauCeti.mvPolynomialResidueAlgEquiv V k).injective he

private lemma polyBetti_one_eq_zero_of_le {V : Type u} (k : Type u) [Field k]
    {d : ℕ} (S : Finset {s : Finset V // s.card = d}) {j : ℤ} (hj : j ≤ (d : ℤ)) :
    TauCeti.polyBetti
      (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
        (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S)) 1 j = 0 := by
  let 𝒜 := TauCeti.mvPolynomialGrade V k
  let K := TauCeti.mvPolynomialResidueObj V k
  let Yj := ((TauCeti.GradedModuleCat.shift 𝒜) ^ j).functor.obj K
  have hProjMod : Module.Projective (MvPolynomial V k)
      (DirectSum S fun _ : S ↦ MvPolynomial V k) := inferInstance
  have hProj : Projective (presShortComplex k S).X₂ :=
    let _ : Module.Projective (MvPolynomial V k) (presShortComplex k S).X₂ := hProjMod
    TauCeti.GradedModuleCat.projective_of_module_projective _
  have hSubHom : Subsingleton ((presShortComplex k S).X₁ ⟶ Yj) :=
    let _ := subsingleton_hom_presKer_of_le k S hj
    (TauCeti.GradedModuleCat.homShiftPowEquiv 𝒜
      (presShortComplex k S).X₁ K j).toEquiv.subsingleton
  have hSubQuot : Subsingleton (TauCeti.HomCokernel k (presShortComplex k S).f Yj) :=
    (Submodule.mkQ_surjective _).subsingleton
  have hSubExt : Subsingleton (TauCeti.GradedExt.{u}
      (TauCeti.GradedModuleCat.shift (TauCeti.mvPolynomialGrade V k))
      (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
        (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S))
      (TauCeti.mvPolynomialResidueObj V k) 1 j) :=
    (TauCeti.homCokernelEquivExt k (presShortComplex_shortExact k S) Yj).symm.toEquiv.subsingleton
  let _ := hSubExt
  rw [TauCeti.polyBetti_def]
  exact Module.finrank_zero_of_subsingleton

private lemma polyBetti_one_eq_zero_iff_subsingleton_of_ne {V : Type u} (k : Type u) [Field k]
    {d : ℕ} (S : Finset {s : Finset V // s.card = d}) {j : ℤ} (hj : j ≠ (d : ℤ)) :
    TauCeti.polyBetti
        (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
          (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S)) 1 j = 0 ↔
      Subsingleton
        ((presShortComplex k S).X₁ ⟶ (TauCeti.mvPolynomialResidueObj V k).shiftObj j) := by
  classical
  let e := ext1EquivHomPresKer k S hj
  have hfinHom : Module.Finite k
      ((presShortComplex k S).X₁ ⟶ (TauCeti.mvPolynomialResidueObj V k).shiftObj j) :=
    moduleFinite_hom_presKer k S j
  have hfinExt : Module.Finite k (TauCeti.GradedExt.{u}
      (TauCeti.GradedModuleCat.shift (TauCeti.mvPolynomialGrade V k))
      (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
        (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S))
      (TauCeti.mvPolynomialResidueObj V k) 1 j) :=
    Module.Finite.equiv e.symm
  rw [TauCeti.polyBetti_def, Module.finrank_zero_iff]
  exact e.toEquiv.subsingleton_congr

private noncomputable def projDeg {V : Type u} [DecidableEq V] (k : Type u) [CommRing k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (μ : V →₀ ℕ) :
    (S → MvPolynomial V k) →ₗ[k] (S → MvPolynomial V k) where
  toFun c w :=
    if indicatorExp w.1.1 ≤ μ then
      MvPolynomial.monomial (μ - indicatorExp w.1.1)
        (MvPolynomial.lcoeff k (μ - indicatorExp w.1.1) (c w))
    else 0
  map_add' c₁ c₂ := by
    ext w
    simp only [Pi.add_apply]
    split_ifs <;> simp [map_add]
  map_smul' r c := by
    ext w
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [map_smul]

private lemma projDeg_apply {V : Type u} [DecidableEq V] (k : Type u) [CommRing k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (μ : V →₀ ℕ)
    (c : S → MvPolynomial V k) (w : S) :
    projDeg k S μ c w =
      if indicatorExp w.1.1 ≤ μ then
        MvPolynomial.monomial (μ - indicatorExp w.1.1) ((c w).coeff (μ - indicatorExp w.1.1))
      else 0 := rfl

private lemma projDeg_mul_syzygyGen_eq_zero_or_mem {V : Type u} [DecidableEq V] (k : Type u)
    [Field k] {d : ℕ} (S : Finset {s : Finset V // s.card = d})
    {u v : S} (hmin : ∀ e : S × S, 1 < (e.1.1.1 \ e.2.1.1).card →
      ¬ IsReducibleEdge k S e.1 e.2 → (u.1.1 ∪ v.1.1).card ≤ (e.1.1.1 ∪ e.2.1.1).card) :
    let W := u.1.1 ∪ v.1.1
    let μ := indicatorExp W
    let E1 : Submodule (MvPolynomial V k) (S → MvPolynomial V k) :=
      Submodule.span (MvPolynomial V k)
        ((fun e : S × S ↦ syzygyGen k S e.1 e.2) '' (levelEdges S 1 : Set (S × S)))
    ∀ (q : MvPolynomial V k) (a b : S), MvPolynomial.constantCoeff q = 0 →
      projDeg k S μ (q • syzygyGen k S a b) ∈ E1 := by
  classical
  intro W μ E1 q a b hq0
  have hmemE1_of_lt : ∀ a' b' : S, (a'.1.1 ∪ b'.1.1).card < W.card →
      syzygyGen k S a' b' ∈ E1 := fun a' b' hlt ↦ by
    rcases lt_trichotomy (a'.1.1 \ b'.1.1).card 1 with h0 | h1 | hgt
    · have hc0 : (a'.1.1 \ b'.1.1).card = 0 := Nat.lt_one_iff.mp h0
      have hsub : a'.1.1 ⊆ b'.1.1 :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hc0)
      have heq : a' = b' :=
        Subtype.ext (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [a'.1.2, b'.1.2])))
      subst heq
      rw [syzygyGen_self]
      exact E1.zero_mem
    · exact Submodule.subset_span ⟨(a', b'), mem_levelEdges_iff.mpr h1, rfl⟩
    · by_contra hnot
      rw [← isReducibleEdge_def] at hnot
      have hle := hmin (a', b') hgt hnot
      dsimp only [W] at hlt
      dsimp only at hle
      omega
  by_cases hsub : a.1.1 ∪ b.1.1 ⊂ W
  · have hE1 : syzygyGen k S a b ∈ E1 := hmemE1_of_lt a b (Finset.card_lt_card hsub)
    have haμ : indicatorExp a.1.1 ≤ μ := indicatorExp_le_iff.mpr (by
      rw [support_indicatorExp]; exact Finset.subset_union_left.trans hsub.subset)
    have hbμ : indicatorExp b.1.1 ≤ μ := indicatorExp_le_iff.mpr (by
      rw [support_indicatorExp]; exact Finset.subset_union_right.trans hsub.subset)
    have hpair : ∀ {x y : S}, indicatorExp x.1.1 ≤ μ → indicatorExp y.1.1 ≤ μ →
        indicatorExp (x.1.1 \ y.1.1) ≤ μ - indicatorExp y.1.1 ∧
          (μ - indicatorExp y.1.1) - indicatorExp (x.1.1 \ y.1.1) =
            μ - indicatorExp (x.1.1 ∪ y.1.1) := fun {x y} hxμ hyμ ↦ by
      have hts := tsub_indicatorExp_union_add_sdiff hxμ hyμ
      refine ⟨fun z ↦ ?_, by rw [← hts, add_tsub_cancel_right]⟩
      have hz := congrArg (fun f : V →₀ ℕ ↦ f z) hts
      simp only [Finsupp.add_apply] at hz
      omega
    let P : MvPolynomial V k :=
      MvPolynomial.monomial (μ - indicatorExp (a.1.1 ∪ b.1.1))
        (q.coeff (μ - indicatorExp (a.1.1 ∪ b.1.1)))
    have heq : projDeg k S μ (q • syzygyGen k S a b) = P • syzygyGen k S a b := by
      funext w
      rcases eq_or_ne a b with rfl | hab
      · simp
      by_cases hwb : w = b
      · rw [hwb]
        simp only [projDeg_apply, Pi.smul_apply, smul_eq_mul, hbμ, ↓reduceIte,
          syzygyGen_apply, hab.symm, sub_zero,
          squarefreeMonomial_eq_monomial_indicatorExp, coeff_mul_monomial_one]
        obtain ⟨hdiff, hsub_exp⟩ := hpair haμ hbμ
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdiff h), hsub_exp,
          MvPolynomial.monomial_mul_monomial, mul_one,
          tsub_indicatorExp_union_add_sdiff haμ hbμ]
      · by_cases hwa : w = a
        · rw [hwa]
          simp only [projDeg_apply, Pi.smul_apply, smul_eq_mul, haμ, ↓reduceIte,
            syzygyGen_apply, hab, zero_sub, mul_neg, MvPolynomial.coeff_neg,
            squarefreeMonomial_eq_monomial_indicatorExp, coeff_mul_monomial_one]
          obtain ⟨hdiff, hsub_exp⟩ := hpair hbμ haμ
          rw [Finset.union_comm b.1.1 a.1.1] at hsub_exp
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdiff h), hsub_exp, map_neg,
            MvPolynomial.monomial_mul_monomial, mul_one,
            Finset.union_comm a.1.1 b.1.1, tsub_indicatorExp_union_add_sdiff hbμ haμ]
        · simp only [projDeg_apply, Pi.smul_apply, smul_eq_mul, syzygyGen_apply, hwb, hwa,
            ↓reduceIte, sub_self, mul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
            MvPolynomial.monomial_zero]
          split_ifs <;> rfl
    rw [heq]
    exact E1.smul_mem P hE1
  · have hzero : projDeg k S μ (q • syzygyGen k S a b) = 0 := by
      funext w
      rcases eq_or_ne a b with rfl | hab
      · simp [projDeg_apply]
      have hkill : ∀ (x y : S), ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
          indicatorExp x.1.1 ≤ μ →
          (q * MvPolynomial.squarefreeMonomial k (y.1.1 \ x.1.1)).coeff
            (μ - indicatorExp x.1.1) = 0 := fun x y hxy hxμ ↦ by
        rw [squarefreeMonomial_eq_monomial_indicatorExp, coeff_mul_monomial_one]
        split_ifs with hdiff
        · have hxW : x.1.1 ⊆ W := by
            rwa [indicatorExp_le_iff, support_indicatorExp] at hxμ
          have hyW : y.1.1 ⊆ W := by
            intro t ht
            by_cases htx : t ∈ x.1.1
            · exact hxW htx
            · have ht_le := hdiff t
              simp only [indicatorExp_apply, Finsupp.tsub_apply, Finset.mem_sdiff, ht, htx,
                not_false_eq_true, and_self, ↓reduceIte, Nat.sub_zero] at ht_le
              have htμ : 1 ≤ μ t := by omega
              simp only [μ, indicatorExp_apply] at htμ
              by_contra htW
              simp [htW] at htμ
          have hunionW : a.1.1 ∪ b.1.1 ⊆ W := by
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Finset.union_subset hxW hyW
            · exact Finset.union_subset hyW hxW
          have hW_eq : a.1.1 ∪ b.1.1 = W := by
            by_contra hne
            exact hsub (Finset.ssubset_iff_subset_ne.mpr ⟨hunionW, hne⟩)
          have hxy_eq : x.1.1 ∪ y.1.1 = W := by
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hW_eq
            · rw [Finset.union_comm]; exact hW_eq
          have hμ_eq : μ = indicatorExp (y.1.1 \ x.1.1) + indicatorExp x.1.1 := by
            dsimp only [μ]
            rw [← hxy_eq, Finset.union_comm, ← Finset.sdiff_union_self_eq_union,
              indicatorExp_union disjoint_sdiff_self_left]
          have hsub0 : (μ - indicatorExp x.1.1) - indicatorExp (y.1.1 \ x.1.1) = 0 := by
            rw [hμ_eq, add_tsub_cancel_right, tsub_self]
          rw [hsub0, ← MvPolynomial.constantCoeff_eq, hq0]
        · rfl
      by_cases hwb : w = b
      · rw [hwb]
        simp only [projDeg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          syzygyGen_apply, hab.symm, ↓reduceIte, sub_zero]
        split_ifs with hμb
        · rw [hkill b a (Or.inr ⟨rfl, rfl⟩) hμb, MvPolynomial.monomial_zero]
        · rfl
      · by_cases hwa : w = a
        · rw [hwa]
          simp only [projDeg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            syzygyGen_apply, hab, ↓reduceIte, zero_sub, mul_neg, MvPolynomial.coeff_neg]
          split_ifs with hμa
          · rw [hkill a b (Or.inl ⟨rfl, rfl⟩) hμa, neg_zero, MvPolynomial.monomial_zero]
          · rfl
        · simp only [projDeg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            syzygyGen_apply, hwb, hwa, ↓reduceIte, sub_self, mul_zero,
            AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.monomial_zero]
          split_ifs <;> rfl
    rw [hzero]
    exact E1.zero_mem

private lemma exists_ne_zero_hom_presKer_of_irreducible {V : Type u} [DecidableEq V] (k : Type u)
    [Field k] {d : ℕ} (S : Finset {s : Finset V // s.card = d}) {u v : S}
    (huv_gt : 1 < (u.1.1 \ v.1.1).card) (huv_irred : ¬ IsReducibleEdge k S u v)
    (hmin : ∀ e : S × S, 1 < (e.1.1.1 \ e.2.1.1).card →
      ¬ IsReducibleEdge k S e.1 e.2 → (u.1.1 ∪ v.1.1).card ≤ (e.1.1.1 ∪ e.2.1.1).card) :
    ∃ ψ : (presShortComplex k S).X₁ ⟶
        (TauCeti.mvPolynomialResidueObj V k).shiftObj ((u.1.1 ∪ v.1.1).card : ℤ),
      ψ ≠ 0 := by
  classical
  let W := u.1.1 ∪ v.1.1
  let μ := indicatorExp W
  let j : ℤ := (W.card : ℤ)
  let E1 : Submodule (MvPolynomial V k) (S → MvPolynomial V k) :=
    Submodule.span (MvPolynomial V k)
      ((fun e : S × S ↦ syzygyGen k S e.1 e.2) '' (levelEdges S 1 : Set (S × S)))
  have huv_ne : u ≠ v := by rintro rfl; simp at huv_gt
  have huμ : indicatorExp u.1.1 ≤ μ :=
    indicatorExp_le_iff.mpr (by rw [support_indicatorExp]; exact Finset.subset_union_left)
  have hvμ : indicatorExp v.1.1 ≤ μ :=
    indicatorExp_le_iff.mpr (by rw [support_indicatorExp]; exact Finset.subset_union_right)
  have hμv : μ - indicatorExp v.1.1 = indicatorExp (u.1.1 \ v.1.1) := by
    ext x
    simp only [μ, W, indicatorExp_apply, Finsupp.tsub_apply, Finset.mem_union, Finset.mem_sdiff]
    by_cases hxu : x ∈ u.1.1 <;> by_cases hxv : x ∈ v.1.1 <;> simp [hxu, hxv]
  have hμu : μ - indicatorExp u.1.1 = indicatorExp (v.1.1 \ u.1.1) := by
    ext x
    simp only [μ, W, indicatorExp_apply, Finsupp.tsub_apply, Finset.mem_union, Finset.mem_sdiff]
    by_cases hxu : x ∈ u.1.1 <;> by_cases hxv : x ∈ v.1.1 <;> simp [hxu, hxv]
  have hproj_uv : projDeg k S μ (syzygyGen k S u v) = syzygyGen k S u v := by
    funext w
    by_cases hwv : w = v
    · rw [hwv]
      simp only [projDeg_apply, hvμ, ↓reduceIte, hμv, syzygyGen_apply, huv_ne.symm,
        sub_zero, squarefreeMonomial_eq_monomial_indicatorExp, MvPolynomial.coeff_monomial,
        ↓reduceIte]
    · by_cases hwu : w = u
      · rw [hwu]
        simp only [projDeg_apply, huμ, ↓reduceIte, hμu, syzygyGen_apply, huv_ne, zero_sub,
          squarefreeMonomial_eq_monomial_indicatorExp, MvPolynomial.coeff_neg,
          MvPolynomial.coeff_monomial, ↓reduceIte, map_neg]
      · simp only [projDeg_apply, syzygyGen_apply, hwv, hwu, ↓reduceIte, sub_self,
          AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.monomial_zero]
        split_ifs <;> rfl
  let toA : (presShortComplex k S).X₁ →ₗ[k] (S → MvPolynomial V k) :=
    ((syzygyMod k S).subtype.restrictScalars k).comp
      ((presKerEquivSyzygyMod k S).toLinearMap.restrictScalars k)
  let Q := (S → MvPolynomial V k) ⧸ E1.restrictScalars k
  let Φ : (presShortComplex k S).X₁ →ₗ[k] Q :=
    (E1.restrictScalars k).mkQ.comp ((projDeg k S μ).comp toA)
  have htoA_gen : toA (presGenKer k S u v) = syzygyGen k S u v := by
    simp [toA, presGenKer]
  have hΦ_ne : Φ (presGenKer k S u v) ≠ 0 := by
    simp only [Φ, LinearMap.comp_apply, Submodule.mkQ_apply, htoA_gen, hproj_uv]
    rw [ne_eq, Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem]
    rwa [← isReducibleEdge_def]
  obtain ⟨ℓ, hℓ_ne, _⟩ := Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule k Q))
    (by simpa using hΦ_ne)
  let φ : (presShortComplex k S).X₁ →ₗ[k] k := ℓ.comp Φ
  have hφ_ideal : ∀ (a : MvPolynomial V k) (x : (presShortComplex k S).X₁),
      a ∈ TauCeti.idealOfVars V k → φ (a • x) = 0 := fun a x ha ↦ by
    have hax : toA (a • x) = a • toA x := by
      change ((presKerEquivSyzygyMod k S (a • x)) : S → MvPolynomial V k) =
        a • ((presKerEquivSyzygyMod k S x) : S → MvPolynomial V k)
      rw [map_smul, SetLike.val_smul]
    have hx_span : toA x ∈
        Submodule.span (MvPolynomial V k) (Set.range fun e : S × S ↦ syzygyGen k S e.1 e.2) := by
      rw [← syzygyMod_eq_span_syzygyGen]
      exact (presKerEquivSyzygyMod k S x).2
    rw [Submodule.mem_span_range_iff_exists_fun] at hx_span
    obtain ⟨r, hr⟩ := hx_span
    have ha0 : MvPolynomial.constantCoeff a = 0 := by
      change a ∈ MvPolynomial.idealOfVars V k at ha
      rw [← MvPolynomial.ker_constantCoeff] at ha
      exact RingHom.mem_ker.mp ha
    have hmemE1 : projDeg k S μ (toA (a • x)) ∈ E1 := by
      rw [hax, ← hr, Finset.smul_sum, map_sum]
      refine E1.sum_mem fun e _ ↦ ?_
      rw [smul_smul]
      refine projDeg_mul_syzygyGen_eq_zero_or_mem k S hmin (a * r e) e.1 e.2 ?_
      rw [map_mul, ha0, zero_mul]
    have hΦ0 : Φ (a • x) = 0 := by
      simp only [Φ, LinearMap.comp_apply, Submodule.mkQ_apply]
      rw [Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem]
      exact hmemE1
    simp [φ, hΦ0]
  have hφ_smul : ∀ (a : MvPolynomial V k) (x : (presShortComplex k S).X₁),
      φ (a • x) = MvPolynomial.constantCoeff a * φ x := fun a x ↦ by
    have hsub : a - MvPolynomial.C (MvPolynomial.constantCoeff a) ∈ TauCeti.idealOfVars V k := by
      change a - MvPolynomial.C (MvPolynomial.constantCoeff a) ∈ MvPolynomial.idealOfVars V k
      rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker, map_sub,
        MvPolynomial.constantCoeff_C, sub_self]
    have h0 := hφ_ideal (a - MvPolynomial.C (MvPolynomial.constantCoeff a)) x hsub
    rw [sub_smul, map_sub, sub_eq_zero] at h0
    rw [h0, ← MvPolynomial.algebraMap_eq,
      algebraMap_smul (MvPolynomial V k) (MvPolynomial.constantCoeff a) x, map_smul,
      smul_eq_mul]
  have hφ_piece : ∀ {p : ℤ}, p ≠ j → ∀ x ∈ (presShortComplex k S).X₁.grading.piece p,
      φ x = 0 := fun {p} hpj x hx ↦ by
    have hproj0 : projDeg k S μ (toA x) = 0 := by
      funext w
      simp only [projDeg_apply, Pi.zero_apply]
      split_ifs with hwμ
      · have hx_piece : (x.1 w) ∈ TauCeti.mvPolynomialGrade V k (p - (d : ℤ)) :=
          (mem_presKer_piece_iff k S).mp hx w
        have htoA_w : toA x w = x.1 w := rfl
        have hdeg_sum : (μ - indicatorExp w.1.1).degree + d = W.card := by
          have hdeg := congrArg Finsupp.degree (add_tsub_cancel_of_le hwμ)
          rw [map_add, degree_indicatorExp, w.1.2, degree_indicatorExp] at hdeg
          omega
        have hcoeff0 : (x.1 w).coeff (μ - indicatorExp w.1.1) = 0 := by
          rcases lt_or_ge (p - (d : ℤ)) 0 with hneg | hnonneg
          · rw [TauCeti.mvPolynomialGrade_of_neg V k hneg, Submodule.mem_bot] at hx_piece
            simp [hx_piece]
          · lift (p - (d : ℤ)) to ℕ using hnonneg with m hm
            rw [TauCeti.mvPolynomialGrade_natCast,
              MvPolynomial.mem_homogeneousSubmodule] at hx_piece
            have hmne : (μ - indicatorExp w.1.1).degree ≠ m := by intro heq; apply hpj; omega
            exact hx_piece.coeff_eq_zero hmne
        rw [htoA_w, hcoeff0, MvPolynomial.monomial_zero]
      · rfl
    simp [φ, Φ, hproj0]
  let K := TauCeti.mvPolynomialResidueObj V k
  let f₀ : (presShortComplex k S).X₁ →ₗ[MvPolynomial V k] K :=
    { toFun := fun x ↦ (TauCeti.mvPolynomialResidueAlgEquiv V k).symm (φ x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun a x ↦ by
        have hy : (TauCeti.mvPolynomialResidueAlgEquiv V k).symm (φ x) =
            Ideal.Quotient.mk (TauCeti.idealOfVars V k) (MvPolynomial.C (φ x)) :=
          (TauCeti.mvPolynomialResidueAlgEquiv V k).injective (by
            rw [AlgEquiv.apply_symm_apply, TauCeti.mvPolynomialResidueAlgEquiv_mk,
              MvPolynomial.constantCoeff_C])
        apply (TauCeti.mvPolynomialResidueAlgEquiv V k).injective
        rw [AlgEquiv.apply_symm_apply]
        change φ (a • x) = TauCeti.mvPolynomialResidueAlgEquiv V k
          (a • (TauCeti.mvPolynomialResidueAlgEquiv V k).symm (φ x))
        rw [hy]
        change φ (a • x) = TauCeti.mvPolynomialResidueAlgEquiv V k
          (Ideal.Quotient.mk (TauCeti.idealOfVars V k) (a * MvPolynomial.C (φ x)))
        rw [TauCeti.mvPolynomialResidueAlgEquiv_mk, map_mul, MvPolynomial.constantCoeff_C,
          hφ_smul] }
  let ψ : (presShortComplex k S).X₁ ⟶ K.shiftObj j :=
    TauCeti.GradedModuleCat.ofHom (M := (presShortComplex k S).X₁) (N := K.shiftObj j) f₀ <|
      TauCeti.LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
        rw [add_zero, TauCeti.GradedModuleCat.mem_shiftObj_piece_iff]
        by_cases hpj : p = j
        · subst hpj
          rw [sub_self, TauCeti.mem_quotientIdealGrading_piece_iff]
          refine ⟨MvPolynomial.C (φ x), ?_, ?_⟩
          · rw [← Nat.cast_zero, TauCeti.mvPolynomialGrade_natCast,
              MvPolynomial.mem_homogeneousSubmodule]
            exact MvPolynomial.isHomogeneous_C V (φ x)
          · apply (TauCeti.mvPolynomialResidueAlgEquiv V k).injective
            rw [TauCeti.mvPolynomialResidueAlgEquiv_mk, MvPolynomial.constantCoeff_C]
            change _ = TauCeti.mvPolynomialResidueAlgEquiv V k
              ((TauCeti.mvPolynomialResidueAlgEquiv V k).symm (φ x))
            rw [AlgEquiv.apply_symm_apply]
        · have hx0 : φ x = 0 := hφ_piece hpj x hx
          have hf0 : f₀ x = 0 := by simp [f₀, hx0]
          rw [hf0]
          exact Submodule.zero_mem _
  refine ⟨ψ, fun h0 ↦ hℓ_ne ?_⟩
  have h0' :=
    LinearMap.congr_fun (congrArg TauCeti.GradedModuleCat.Hom.hom h0) (presGenKer k S u v)
  simp only [ψ, f₀, LinearMap.coe_mk, AddHom.coe_mk,
    TauCeti.GradedModuleCat.hom_zero, LinearMap.zero_apply] at h0'
  exact (map_eq_zero_iff _ (TauCeti.mvPolynomialResidueAlgEquiv V k).symm.injective).mp h0'

/-- An equigenerated squarefree monomial ideal `squarefreeMonomialIdeal k S` of degree `d` is
linearly presented iff every edge of level `l > 1` is reducible (`thm:reducible`). -/
theorem thm_reducible {V k : Type u} [DecidableEq V] [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    MvPolynomial.IsLinearlyPresented
        (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
          (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S)) d ↔
      ∀ e : S × S, 1 < (e.1.1.1 \ e.2.1.1).card → IsReducibleEdge k S e.1 e.2 := by
  classical
  let B : Set (V →₀ ℕ) :=
    (fun s : {s : Finset V // s.card = d} ↦ indicatorExp s.1) ''
      (S : Set {s : Finset V // s.card = d})
  have hdeg : ∀ β ∈ B, β.degree = d := by
    rintro _ ⟨s, _, rfl⟩
    rw [degree_indicatorExp, s.2]
  rw [MvPolynomial.isLinearlyPresented_of_span_same_degree_iff hdeg
    (span_indicatorExp_eq_squarefreeMonomialIdeal k S)]
  constructor
  · intro hBetti
    by_contra hnot
    push Not at hnot
    let bad : Finset (S × S) := Finset.univ.filter fun e : S × S ↦
      1 < (e.1.1.1 \ e.2.1.1).card ∧ ¬ IsReducibleEdge k S e.1 e.2
    have hbad : bad.Nonempty := by
      obtain ⟨e, he1, he2⟩ := hnot
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he1, he2⟩⟩
    obtain ⟨emin, hemin_mem, hemin_le⟩ :=
      Finset.exists_min_image bad (fun e : S × S ↦ (e.1.1.1 ∪ e.2.1.1).card) hbad
    have hemin_spec := (Finset.mem_filter.mp hemin_mem).2
    have hmin : ∀ e : S × S, 1 < (e.1.1.1 \ e.2.1.1).card →
        ¬ IsReducibleEdge k S e.1 e.2 →
        (emin.1.1.1 ∪ emin.2.1.1).card ≤ (e.1.1.1 ∪ e.2.1.1).card := fun e he1 he2 ↦
      hemin_le e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he1, he2⟩)
    obtain ⟨ψ, hψ⟩ := exists_ne_zero_hom_presKer_of_irreducible k S hemin_spec.1 hemin_spec.2 hmin
    have hW_card : d + 2 ≤ (emin.1.1.1 ∪ emin.2.1.1).card := by
      have hunion : emin.2.1.1 ∪ (emin.1.1.1 \ emin.2.1.1) = emin.1.1.1 ∪ emin.2.1.1 := by
        rw [Finset.union_comm, Finset.sdiff_union_self_eq_union]
      rw [← hunion, Finset.card_union_of_disjoint disjoint_sdiff_self_right, emin.2.1.2]
      omega
    let j : ℤ := ((emin.1.1.1 ∪ emin.2.1.1).card : ℤ)
    have hj1 : j ≠ (d : ℤ) + 1 := by omega
    have hj0 : j ≠ (d : ℤ) := by omega
    have hSub : Subsingleton
        ((presShortComplex k S).X₁ ⟶ (TauCeti.mvPolynomialResidueObj V k).shiftObj j) :=
      (polyBetti_one_eq_zero_iff_subsingleton_of_ne k S hj0).mp (hBetti j hj1)
    exact hψ (hSub.elim ψ 0)
  · intro hred j hj1
    rcases le_or_gt j (d : ℤ) with hle | hgt
    · exact polyBetti_one_eq_zero_of_le k S hle
    · have hj0 : j ≠ (d : ℤ) := ne_of_gt hgt
      rw [polyBetti_one_eq_zero_iff_subsingleton_of_ne k S hj0]
      refine subsingleton_of_forall_eq 0 fun f ↦ TauCeti.GradedModuleCat.hom_ext <|
        LinearMap.ker_eq_top.mp (top_unique ?_)
      rw [← span_presGenKer_eq_top k S, Submodule.span_le]
      rintro _ ⟨e, rfl⟩
      dsimp only
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hlvl1 : ∀ e' ∈ levelEdges S 1, f.hom (presGenKer k S e'.1 e'.2) = 0 := fun e' he' ↦ by
        have hmem := TauCeti.GradedModuleCat.map_mem f
          (presGenKer_mem_piece k S (mem_levelEdges_iff.mp he'))
        rw [TauCeti.GradedModuleCat.mem_shiftObj_piece_iff] at hmem
        exact (Submodule.eq_bot_iff _).mp
          (TauCeti.mvPolynomialResidueObj_piece_eq_bot V k (by push_cast; omega)) _ hmem
      rcases lt_trichotomy (e.1.1.1 \ e.2.1.1).card 1 with hlt | h1 | hgt1
      · have heq : e.1 = e.2 :=
          Subtype.ext (Subtype.ext (Finset.eq_of_subset_of_card_le
            (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hlt)))
            (by rw [e.1.1.2, e.2.1.2])))
        have h0 : presGenKer k S e.1 e.2 = 0 := by
          apply (presKerEquivSyzygyMod k S).injective
          apply Subtype.ext
          simp [presGenKer, heq]
        rw [h0, map_zero]
      · exact hlvl1 e (mem_levelEdges_iff.mpr h1)
      · obtain ⟨r, hr⟩ := (isReducibleEdge_iff_exists_coeff k S e.1 e.2).mp (hred e hgt1)
        have hgen : presGenKer k S e.1 e.2 =
            ∑ e' ∈ levelEdges S 1, r e' • presGenKer k S e'.1 e'.2 := by
          apply (presKerEquivSyzygyMod k S).injective
          rw [map_sum]
          apply Subtype.ext
          rw [Submodule.coe_sum]
          simp only [presGenKer, map_smul, LinearEquiv.apply_symm_apply, SetLike.val_smul]
          exact hr
        rw [hgen, map_sum]
        refine Finset.sum_eq_zero fun e' he' ↦ ?_
        rw [map_smul, hlvl1 e' he', smul_zero]

/-- The irreducible-edge heuristic `irredHeuristic k S` vanishes iff `squarefreeMonomialIdeal k S`
is linearly presented (`eq:heuristic`, `thm:reducible`). -/
theorem irredHeuristic_eq_zero_iff_isLinearlyPresented {V k : Type u} [DecidableEq V] [Field k]
    {d : ℕ} (S : Finset {s : Finset V // s.card = d}) :
    irredHeuristic k S = 0 ↔
      MvPolynomial.IsLinearlyPresented
        (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
          (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S)) d :=
  (irredHeuristic_eq_zero_iff).trans (thm_reducible S).symm

/-- **Dao–Eisenbud characterization of linear presentation**: for a nonempty family `S` of
`d`-subsets of `V`, `generatorGraph S` lies in `\mathcal{G}(d, n)` iff the equigenerated
squarefree monomial ideal `squarefreeMonomialIdeal k S` is linearly presented (`dao2022linearity`).
-/
theorem dao2022linearity {V k : Type u} [DecidableEq V] [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (hS : S.Nonempty) :
    SimpleGraph.inCalG (SimpleGraph.generatorGraph S) Subtype.val ↔
      MvPolynomial.IsLinearlyPresented
        (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
          (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S)) d := by
  rw [thm_reducible S, SimpleGraph.inCalG_iff]
  constructor
  · rintro ⟨hconn, -, hsub⟩ e _
    rw [SimpleGraph.isSubsetLocallyConnected_iff] at hsub
    exact (isReducibleEdge_iff_walk_in_union k S e.1 e.2).mpr
      (hsub e.1 e.2 (hconn.preconnected e.1 e.2))
  · intro hred
    have hwalk : ∀ u v : S,
        ∃ w : (SimpleGraph.generatorGraph S).Walk u v,
          ∀ x ∈ w.support, x.1.1 ⊆ u.1.1 ∪ v.1.1 := fun u v ↦ by
      rcases lt_trichotomy (u.1.1 \ v.1.1).card 1 with hlt | h1 | hgt
      · have heq : u = v :=
          Subtype.ext (Subtype.ext (Finset.eq_of_subset_of_card_le
            (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hlt)))
            (by rw [u.1.2, v.1.2])))
        subst heq
        exact ⟨.nil, fun x hx ↦ by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
          subst hx; exact Finset.subset_union_left⟩
      · have hadj : (SimpleGraph.generatorGraph S).Adj u v :=
          mem_levelEdges_one_iff_adj.mp (mem_levelEdges_iff (S := S) (e := (u, v)).mpr h1)
        refine ⟨.cons hadj .nil, fun x hx ↦ ?_⟩
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Finset.subset_union_left
        · exact Finset.subset_union_right
      · exact (isReducibleEdge_iff_walk_in_union k S u v).mp (hred (u, v) hgt)
    have hpre : (SimpleGraph.generatorGraph S).Preconnected := fun u v ↦ ⟨(hwalk u v).choose⟩
    let _ : Nonempty S := let ⟨s, hs⟩ := hS; ⟨⟨s, hs⟩⟩
    exact ⟨⟨hpre⟩, Subtype.val_injective,
      (SimpleGraph.isSubsetLocallyConnected_iff _ _).mpr fun u v _ ↦ hwalk u v⟩

end LinearPresentationCharacterization

end Papers.arxiv_2606_22922
