module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Luckraz, "Time Structure in
   Infinite Extensive Games", arXiv:2606.26582 (v3), https://arxiv.org/abs/2606.26582v3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26582.FigureGamesCounterexamples
public import Papers.arxiv_2606_26582.QuotientTimeStructure
public import Papers.arxiv_2606_26582.TransitiveReduction

/-!
# Explicit Counterexamples for Source Discrepancies (`arXiv:2606.26582v3`)

Explicit, compiling counterexamples on genuine combinatorial and order-theoretic carriers for
compiled-source discrepancies identified in Shravan Luckraz, "Time Structure in Infinite Extensive
Games" (`arXiv:2606.26582v3`, `newtreeinfinite.tex`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See
`FiniteAndDiamondErrata.lean` for Errata 3, 4, and 8, `ContinuumErrataCounterexamples.lean` for
Errata 5–7, `BorelKrnCounterexample.lean` for Erratum 9
(`erratum9_app_krn_borelGraph_no_selector`), and `Papers/arxiv_2606_26582/README.md`
(`## Formalization Notes`) for detailed notes on all discrepancies.

## Main declarations

- Erratum 1 (`\label{sec:quotient}`, Prop "Well-definedness"):
  `cycleDigraph_three_symRel_iff`, `erratum1_sec3_cycleDigraph_three_not_antisymm`,
  `erratum1_sec3_cycleDigraph_three_scc_antisymm`.
- Erratum 2 (`\label{sec:finite}`, Thm "Finite corrected characterization" & App. "Finite
  uniqueness"): `twoCycleDigraph`, `twoCycleDigraph_symRel`,
  `erratum2a_sec4_strongTime_fails_on_twoCycle`,
  `erratum2a_sec4_twoCycleDigraph_weak_not_strong`, `parallelLiftDigraph`, `parallelLiftLeft`,
  `parallelLiftRight`, `parallelLiftDigraph_symRel_iff`, `parallelLiftDigraph_symRel_iff_scc`,
  `erratum2b_sec4_parallel_lift_nonunique`.
-/

public section

namespace Papers.arxiv_2606_26582

open Function Relation Set

/-! ### Erratum 1: Section 3, Antisymmetry on `SymQuot` -/

section Erratum1

/-- In the directed 3-cycle `cycleDigraph 3`, there are no self-loops or symmetric 2-cycles, so
`symRel (cycleDigraph 3)` collapses to vertex equality. -/
theorem cycleDigraph_three_symRel_iff (u v : Fin 3) :
    symRel (cycleDigraph 3) u v ↔ u = v := by
  constructor
  · intro h
    rw [symRel_iff] at h
    induction h with
    | rel a b hab =>
      rw [symGen_iff] at hab
      rcases hab with rfl | ⟨h₁, h₂⟩
      · rfl
      · rw [cycleDigraph_adj] at h₁ h₂
        fin_cases a <;> fin_cases b <;> simp_all
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · rintro rfl
    exact symRel_refl (cycleDigraph 3) u

/-- **Erratum 1** (Sec 3 Prop "Well-definedness"): on `cycleDigraph 3`, `SymQuot.le` is not
antisymmetric; distinct classes `[0]` and `[1]` satisfy `[0] ≼ [1]` and `[1] ≼ [0]`. -/
theorem erratum1_sec3_cycleDigraph_three_not_antisymm :
    ∃ x y : SymQuot (cycleDigraph 3),
      SymQuot.le (cycleDigraph 3) x y ∧
      SymQuot.le (cycleDigraph 3) y x ∧
      x ≠ y := by
  refine ⟨SymQuot.mk (cycleDigraph 3) 0, SymQuot.mk (cycleDigraph 3) 1,
    SymQuot.le_mk_iff.mpr (cycleDigraph_reachable 0 1),
    SymQuot.le_mk_iff.mpr (cycleDigraph_reachable 1 0), ?_⟩
  intro h
  rw [SymQuot.mk_eq_mk_iff, cycleDigraph_three_symRel_iff] at h
  exact absurd h (by decide)

/-- In contrast to `SymQuot`, the strongly connected component quotient `(cycleDigraph 3).SCC` is
a singleton (`Subsingleton`) and unconditionally antisymmetric. -/
theorem erratum1_sec3_cycleDigraph_three_scc_antisymm :
    Subsingleton (cycleDigraph 3).SCC ∧
      ∀ C₁ C₂ : (cycleDigraph 3).SCC, C₁ ≤ C₂ → C₂ ≤ C₁ → C₁ = C₂ := by
  refine ⟨⟨fun C₁ C₂ ↦ ?_⟩, scc_le_antisymm (cycleDigraph 3)⟩
  obtain ⟨u, rfl⟩ := (cycleDigraph 3).toSCC_surjective C₁
  obtain ⟨v, rfl⟩ := (cycleDigraph 3).toSCC_surjective C₂
  exact (cycleDigraph 3).toSCC_eq_iff.mpr
    ⟨reachable_iff.mp (cycleDigraph_reachable u v),
     reachable_iff.mp (cycleDigraph_reachable v u)⟩

end Erratum1

/-! ### Erratum 2: Section 4, Strong Time & Lifting Uniqueness -/

section Erratum2

/-- Complete loopless digraph on `Fin 2` (symmetric 2-cycle `0 ↔ 1`). -/
def twoCycleDigraph : Digraph (Fin 2) where
  Adj u v := u ≠ v

/-- Definitional expansion of `twoCycleDigraph`. -/
lemma twoCycleDigraph_def :
    twoCycleDigraph = ⟨fun u v : Fin 2 ↦ u ≠ v⟩ := by
  unfold twoCycleDigraph
  rfl

/-- Adjacency characterization for `twoCycleDigraph`. -/
@[simp, grind =]
lemma twoCycleDigraph_adj (u v : Fin 2) :
    twoCycleDigraph.Adj u v ↔ u ≠ v := by
  unfold twoCycleDigraph
  rfl

/-- Both vertices of `twoCycleDigraph` lie in the same `symRel`-class. -/
theorem twoCycleDigraph_symRel (u v : Fin 2) :
    symRel twoCycleDigraph u v := by
  by_cases huv : u = v
  · subst huv; exact symRel_refl twoCycleDigraph u
  · exact symRel_of_adj_symm ((twoCycleDigraph_adj u v).mpr huv)
      ((twoCycleDigraph_adj v u).mpr (Ne.symm huv))

/-- **Erratum 2a** (Sec 4 Thm "Finite corrected characterization", part 1):
`figTrees2Game.infoDigraph` is finite and has acyclic quotient `SymQuot`, yet admits no strong
time structure (only a weak time structure). -/
theorem erratum2a_sec4_strongTime_fails_on_twoCycle :
    Finite Fig2Info ∧
      SymQuot.IsAcyclic figTrees2Game.infoDigraph ∧
      (¬ ∃ f : Fig2Info → ℝ, IsStrongTimeStructure figTrees2Game.infoDigraph f) ∧
      (∃ f : Fig2Info → ℝ, IsWeakTimeStructure figTrees2Game.infoDigraph f) := by
  let e : Fig2Info ≃ Fin 3 :=
    { toFun := fun i ↦ match i with | .chance => 0 | .I => 1 | .II => 2
      invFun := fun k ↦ match k with | 0 => .chance | 1 => .I | 2 => .II
      left_inv := fun i ↦ by cases i <;> rfl
      right_inv := fun k ↦ by fin_cases k <;> rfl }
  exact ⟨Finite.of_equiv (Fin 3) e.symm, figTrees2Game_symQuot_isAcyclic,
    figTrees2Game_not_exists_isStrongTimeStructure, figTrees2Game_exists_isWeakTimeStructure⟩

/-- Minimal 2-vertex companion for Erratum 2a: `twoCycleDigraph` has a singleton `SymQuot`
(hence acyclic), admits a weak time structure, and admits no strong time structure. -/
theorem erratum2a_sec4_twoCycleDigraph_weak_not_strong :
    SymQuot.IsAcyclic twoCycleDigraph ∧
      (¬ ∃ f : Fin 2 → ℝ, IsStrongTimeStructure twoCycleDigraph f) ∧
      (∃ f : Fin 2 → ℝ, IsWeakTimeStructure twoCycleDigraph f) := by
  have hsub : Subsingleton (SymQuot twoCycleDigraph) := ⟨fun x y ↦ by
    induction x using SymQuot.ind with
    | h u =>
      induction y using SymQuot.ind with
      | h v => exact SymQuot.sound (twoCycleDigraph_symRel u v)⟩
  refine ⟨SymQuot.isAcyclic_iff_antisymm.mpr fun x y _ _ ↦ Subsingleton.elim x y, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have hstr := isStrongTimeStructure_iff.mp hf
    exact lt_asymm (hstr ((twoCycleDigraph_adj 0 1).mpr (by decide)))
      (hstr ((twoCycleDigraph_adj 1 0).mpr (by decide)))
  · refine ⟨fun _ ↦ 0, isWeakTimeStructure_iff.mpr ⟨fun _ _ _ ↦ le_rfl, fun u v hne _ ↦ ?_⟩⟩
    exact (hne (SymQuot.sound (twoCycleDigraph_symRel u v))).elim

/-- Finite 3-vertex digraph with a symmetric 2-cycle `0 ↔ 1` and two parallel cross-class arcs
`0 → 2` and `1 → 2`. -/
def parallelLiftDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)

/-- Definitional expansion of `parallelLiftDigraph`. -/
lemma parallelLiftDigraph_def :
    parallelLiftDigraph =
      ⟨fun u v : Fin 3 ↦
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)⟩ := by
  unfold parallelLiftDigraph
  rfl

/-- Adjacency characterization for `parallelLiftDigraph`. -/
@[simp, grind =]
lemma parallelLiftDigraph_adj (u v : Fin 3) :
    parallelLiftDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) := by
  unfold parallelLiftDigraph
  rfl

/-- Spanning subdigraph of `parallelLiftDigraph` retaining `0 ↔ 1` and the left cross-class arc
`0 → 2`. -/
def parallelLiftLeft : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2)

/-- Definitional expansion of `parallelLiftLeft`. -/
lemma parallelLiftLeft_def :
    parallelLiftLeft =
      ⟨fun u v : Fin 3 ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2)⟩ := by
  unfold parallelLiftLeft
  rfl

/-- Adjacency characterization for `parallelLiftLeft`. -/
@[simp, grind =]
lemma parallelLiftLeft_adj (u v : Fin 3) :
    parallelLiftLeft.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) := by
  unfold parallelLiftLeft
  rfl

/-- Spanning subdigraph of `parallelLiftDigraph` retaining `0 ↔ 1` and the right cross-class arc
`1 → 2`. -/
def parallelLiftRight : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2)

/-- Definitional expansion of `parallelLiftRight`. -/
lemma parallelLiftRight_def :
    parallelLiftRight =
      ⟨fun u v : Fin 3 ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2)⟩ := by
  unfold parallelLiftRight
  rfl

/-- Adjacency characterization for `parallelLiftRight`. -/
@[simp, grind =]
lemma parallelLiftRight_adj (u v : Fin 3) :
    parallelLiftRight.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) := by
  unfold parallelLiftRight
  rfl

/-- Exact characterization of `symRel parallelLiftDigraph`: `{0, 1}` and `{2}` are the two
equivalence classes. -/
theorem parallelLiftDigraph_symRel_iff (u v : Fin 3) :
    symRel parallelLiftDigraph u v ↔ u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
  constructor
  · intro h
    rw [symRel_iff] at h
    induction h with
    | rel a b hab =>
      rw [symGen_iff] at hab
      rcases hab with rfl | ⟨h₁, h₂⟩
      · exact Or.inl rfl
      · rw [parallelLiftDigraph_adj] at h₁ h₂
        fin_cases a <;> fin_cases b <;> simp_all
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih =>
      rcases ih with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    | trans a b c _ _ ih₁ ih₂ =>
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact symRel_refl parallelLiftDigraph _
    · exact symRel_of_adj_symm (by simp) (by simp)
    · exact symRel_of_adj_symm (by simp) (by simp)

private lemma parallelLiftDigraph_reach_two {w : Fin 3}
    (h : Reachable parallelLiftDigraph 2 w) : w = 2 := by
  rw [reachable_iff] at h
  rcases ReflTransGen.cases_head h with rfl | ⟨z, h2z, -⟩
  · rfl
  · rw [parallelLiftDigraph_adj] at h2z
    fin_cases z <;> simp_all

/-- On `parallelLiftDigraph`, `symRel` coincides with mutual reachability, so `SymQuot` coincides
with the strongly connected component quotient `parallelLiftDigraph.SCC` (also refuting uniqueness
up to internal SCC edges in the Appendix "Finite uniqueness" theorem). -/
theorem parallelLiftDigraph_symRel_iff_scc (u v : Fin 3) :
    symRel parallelLiftDigraph u v ↔
      Reachable parallelLiftDigraph u v ∧ Reachable parallelLiftDigraph v u := by
  refine ⟨symRel_reachable, fun ⟨huv, hvu⟩ ↦ ?_⟩
  rw [parallelLiftDigraph_symRel_iff]
  fin_cases u <;> fin_cases v
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact absurd (parallelLiftDigraph_reach_two hvu) (by decide)
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inl rfl
  · exact absurd (parallelLiftDigraph_reach_two hvu) (by decide)
  · exact absurd (parallelLiftDigraph_reach_two huv) (by decide)
  · exact absurd (parallelLiftDigraph_reach_two huv) (by decide)
  · exact Or.inl rfl

private lemma parallelLiftLeft_isTR :
    IsDigraphTransitiveReduction parallelLiftDigraph parallelLiftLeft := by
  rw [isDigraphTransitiveReduction_iff]
  have hle : parallelLiftLeft ≤ parallelLiftDigraph := fun u v h ↦ by
    rw [parallelLiftLeft_adj] at h
    rw [parallelLiftDigraph_adj]
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  have hreach : ∀ u v : Fin 3,
      Reachable parallelLiftLeft u v ↔ Reachable parallelLiftDigraph u v := by
    intro u v
    refine ⟨fun h ↦ reachable_iff.mpr (ReflTransGen.mono hle u v (reachable_iff.mp h)),
      fun h ↦ ?_⟩
    rw [reachable_iff] at h
    induction h with
    | refl => exact reachable_refl parallelLiftLeft u
    | @tail b c _ hbc ih =>
      rw [parallelLiftDigraph_adj] at hbc
      refine ih.trans ?_
      rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Reachable.single (by simp)
      · exact Reachable.single (by simp)
      · exact Reachable.single (by simp)
      · exact (Reachable.single (by simp : parallelLiftLeft.Adj 1 0)).trans
          (Reachable.single (by simp : parallelLiftLeft.Adj 0 2))
  refine ⟨hle, hreach, fun H' hH'le hH'reach ↦ le_antisymm hH'le fun u v huv ↦ ?_⟩
  rw [parallelLiftLeft_adj] at huv
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h01 : Reachable H' 0 1 := (hH'reach 0 1).mpr (Reachable.single (by simp))
    rcases ReflTransGen.cases_head (reachable_iff.mp h01) with h01' | ⟨w, h0w, hw1⟩
    · exact absurd h01' (by decide)
    · have hw := (parallelLiftLeft_adj 0 w).mp (hH'le h0w)
      fin_cases w
      · simp at hw
      · exact h0w
      · have : (1 : Fin 3) = 2 := parallelLiftDigraph_reach_two
          (reachable_iff.mpr (ReflTransGen.mono (hH'le.trans hle) 2 1 hw1))
        exact absurd this (by decide)
  · have h10 : Reachable H' 1 0 := (hH'reach 1 0).mpr (Reachable.single (by simp))
    rcases ReflTransGen.cases_head (reachable_iff.mp h10) with h10' | ⟨w, h1w, -⟩
    · exact absurd h10' (by decide)
    · have hw := (parallelLiftLeft_adj 1 w).mp (hH'le h1w)
      fin_cases w
      · exact h1w
      · simp at hw
      · simp at hw
  · have h02 : Reachable H' 0 2 := (hH'reach 0 2).mpr (Reachable.single (by simp))
    rcases ReflTransGen.cases_tail (reachable_iff.mp h02) with h02' | ⟨w, -, hw2⟩
    · exact absurd h02' (by decide)
    · have hw := (parallelLiftLeft_adj w 2).mp (hH'le hw2)
      fin_cases w
      · exact hw2
      · simp at hw
      · simp at hw

private lemma parallelLiftRight_isTR :
    IsDigraphTransitiveReduction parallelLiftDigraph parallelLiftRight := by
  rw [isDigraphTransitiveReduction_iff]
  have hle : parallelLiftRight ≤ parallelLiftDigraph := fun u v h ↦ by
    rw [parallelLiftRight_adj] at h
    rw [parallelLiftDigraph_adj]
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  have hreach : ∀ u v : Fin 3,
      Reachable parallelLiftRight u v ↔ Reachable parallelLiftDigraph u v := by
    intro u v
    refine ⟨fun h ↦ reachable_iff.mpr (ReflTransGen.mono hle u v (reachable_iff.mp h)),
      fun h ↦ ?_⟩
    rw [reachable_iff] at h
    induction h with
    | refl => exact reachable_refl parallelLiftRight u
    | @tail b c _ hbc ih =>
      rw [parallelLiftDigraph_adj] at hbc
      refine ih.trans ?_
      rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Reachable.single (by simp)
      · exact Reachable.single (by simp)
      · exact (Reachable.single (by simp : parallelLiftRight.Adj 0 1)).trans
          (Reachable.single (by simp : parallelLiftRight.Adj 1 2))
      · exact Reachable.single (by simp)
  refine ⟨hle, hreach, fun H' hH'le hH'reach ↦ le_antisymm hH'le fun u v huv ↦ ?_⟩
  rw [parallelLiftRight_adj] at huv
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h01 : Reachable H' 0 1 := (hH'reach 0 1).mpr (Reachable.single (by simp))
    rcases ReflTransGen.cases_head (reachable_iff.mp h01) with h01' | ⟨w, h0w, -⟩
    · exact absurd h01' (by decide)
    · have hw := (parallelLiftRight_adj 0 w).mp (hH'le h0w)
      fin_cases w
      · simp at hw
      · exact h0w
      · simp at hw
  · have h10 : Reachable H' 1 0 := (hH'reach 1 0).mpr (Reachable.single (by simp))
    rcases ReflTransGen.cases_head (reachable_iff.mp h10) with h10' | ⟨w, h1w, hw0⟩
    · exact absurd h10' (by decide)
    · have hw := (parallelLiftRight_adj 1 w).mp (hH'le h1w)
      fin_cases w
      · exact h1w
      · simp at hw
      · have : (0 : Fin 3) = 2 := parallelLiftDigraph_reach_two
          (reachable_iff.mpr (ReflTransGen.mono (hH'le.trans hle) 2 0 hw0))
        exact absurd this (by decide)
  · have h12 : Reachable H' 1 2 := (hH'reach 1 2).mpr (Reachable.single (by simp))
    rcases ReflTransGen.cases_tail (reachable_iff.mp h12) with h12' | ⟨w, -, hw2⟩
    · exact absurd h12' (by decide)
    · have hw := (parallelLiftRight_adj w 2).mp (hH'le hw2)
      fin_cases w
      · simp at hw
      · exact hw2
      · simp at hw

/-- **Erratum 2b** (Sec 4 Thm "Finite corrected characterization", part 2): even when
`SymQuot.IsAcyclic` holds, lifting the quotient transitive reduction to `V` is not unique up to
internal edges; `parallelLiftLeft` and `parallelLiftRight` are distinct digraph transitive
reductions of `parallelLiftDigraph` differing on cross-class arcs `(0, 2)` and `(1, 2)`. -/
theorem erratum2b_sec4_parallel_lift_nonunique :
    SymQuot.IsAcyclic parallelLiftDigraph ∧
      parallelLiftLeft ≤ parallelLiftDigraph ∧
      parallelLiftRight ≤ parallelLiftDigraph ∧
      IsDigraphTransitiveReduction parallelLiftDigraph parallelLiftLeft ∧
      IsDigraphTransitiveReduction parallelLiftDigraph parallelLiftRight ∧
      parallelLiftLeft ≠ parallelLiftRight ∧
      parallelLiftLeft.Adj 0 2 ∧
      ¬ parallelLiftRight.Adj 0 2 ∧
      SymQuot.mk parallelLiftDigraph 0 ≠ SymQuot.mk parallelLiftDigraph 2 ∧
      SymQuot.mk parallelLiftDigraph 1 ≠ SymQuot.mk parallelLiftDigraph 2 := by
  have hacyc : SymQuot.IsAcyclic parallelLiftDigraph := by
    rw [symQuot_isAcyclic_iff_reachable_symRel]
    intro u v huv hvu
    fin_cases u <;> fin_cases v
    · exact (parallelLiftDigraph_symRel_iff 0 0).mpr (Or.inl rfl)
    · exact (parallelLiftDigraph_symRel_iff 0 1).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact absurd (parallelLiftDigraph_reach_two hvu) (by decide)
    · exact (parallelLiftDigraph_symRel_iff 1 0).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact (parallelLiftDigraph_symRel_iff 1 1).mpr (Or.inl rfl)
    · exact absurd (parallelLiftDigraph_reach_two hvu) (by decide)
    · exact absurd (parallelLiftDigraph_reach_two huv) (by decide)
    · exact absurd (parallelLiftDigraph_reach_two huv) (by decide)
    · exact (parallelLiftDigraph_symRel_iff 2 2).mpr (Or.inl rfl)
  have hne : parallelLiftLeft ≠ parallelLiftRight := fun heq ↦ by
    have h1 : parallelLiftLeft.Adj 0 2 := by simp
    rw [heq] at h1
    simp at h1
  have hmk02 : SymQuot.mk parallelLiftDigraph 0 ≠ SymQuot.mk parallelLiftDigraph 2 := by
    intro h
    rw [SymQuot.mk_eq_mk_iff, parallelLiftDigraph_symRel_iff] at h
    rcases h with h | ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  have hmk12 : SymQuot.mk parallelLiftDigraph 1 ≠ SymQuot.mk parallelLiftDigraph 2 := by
    intro h
    rw [SymQuot.mk_eq_mk_iff, parallelLiftDigraph_symRel_iff] at h
    rcases h with h | ⟨h, _⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
  exact ⟨hacyc, (isDigraphTransitiveReduction_iff.mp parallelLiftLeft_isTR).1,
    (isDigraphTransitiveReduction_iff.mp parallelLiftRight_isTR).1,
    parallelLiftLeft_isTR, parallelLiftRight_isTR, hne, by simp, by simp, hmk02, hmk12⟩

end Erratum2

end Papers.arxiv_2606_26582
