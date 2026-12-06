module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anushko Chattopadhyay, Ambuj, Rakesh Das,
   Smritikana Patra, Chitrak Roychowdhury, Manik Banik, Amit Mukherjee, "Conclusive
   Identification Via Noisy Classical Channel: Superactivation and Quantum Advantage",
   arXiv:2604.00089 (v1), https://arxiv.org/abs/2604.00089v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2604_00089.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Five-Vertex Support Graphs and Classical-Assisted Conclusive Identification Superactivation

Formalization of the six five-vertex SNFC support graphs $\mathtt{S}_1, \dots, \mathtt{S}_6$
and their classical-assisted conclusive identification superactivation properties from
`arXiv:2604.00089v1`, proved strictly under standard Lean axioms. Vertex `i : Fin 5` denotes
source vertex `i + 1`.

## Main declarations

- `supportGraphS1` .. `supportGraphS6`, `supportGraphS1_eq_cycleGraph`,
  `ediam_le_two_of_supportGraphS1_le`, `ediam_supportGraphs_le_two`,
  `snfc_fiveVertex_unassisted_zero`.
- `coloringS1toS4`, `properColoringS4`, `coloringS5toS6`, `properColoringS6`,
  `chromaticNumber_supportGraphS1` .. `chromaticNumber_supportGraphS6`.
- `lemma1_ciClassicalAssisted_S1`, `remark1_properColoring_S1toS4`, `remark2_case1`,
  `remark2_case2`, `table1_S1_decoder`, `table2a_S4_decoder`, `table2b_S6_decoder`.
- `degree_supportGraphs`, `card_edgeFinset_supportGraphs`, `obs3_S4_S5_comparison`.

## Source correspondence

In `arXiv.tex` (`arXiv:2604.00089v1`):
- Section 3.1 Eq. (37) (`arXiv.tex:366–422`): `supportGraphS1` .. `supportGraphS6`,
  `supportGraphS1_eq_cycleGraph`, `snfc_fiveVertex_unassisted_zero`.
- Section 3.2 Question 2 (`arXiv.tex:460–468`) and Section 3.3 Lemma 1 (`arXiv.tex:473–522`):
  `lemma1_ciClassicalAssisted_S1`.
- Section 3.3 Table 1 (`arXiv.tex:484–518`): `table1_S1_decoder`.
- Section 3.3 Remark 1 (`arXiv.tex:524–533`): `properColoringS4`,
  `remark1_properColoring_S1toS4`.
- Section 3.3 Remark 2 (`arXiv.tex:535–542`): `remark2_case1`, `remark2_case2`.
- Section 3.3 Observation 3 (`arXiv.tex:547–556`): `obs3_S4_S5_comparison`.
- Appendix A1 Table 3(a)–(b) (`arXiv.tex:1569–1675`, third compiled table):
  `table2a_S4_decoder`, `table2b_S6_decoder`.

## Formalization notes

- In Appendix A1 Table 3(b) (`arXiv.tex:1654–1658`), input `4` (0-indexed `3`) has
  degree `4` in `S₆` and hence closed neighborhood `{1, 2, 3, 4, 5}`; row L1655 prints a
  duplicate `1` where output `2` (0-indexed `1`) is intended. `table2b_S6_decoder` verifies all
  five genuine outputs `0, 1, 2, 3, 4` for input `3`, all conclusively decoding to `some 3`.
-/

public section

namespace Papers.arxiv_2604_00089

open InformationTheory
open scoped BigOperators SimpleGraph

/-! ### 1. The Six Five-Vertex Support Graphs -/

section SupportGraphs

private def addChord (G : SimpleGraph (Fin 5)) (a b : Fin 5) (hab : a ≠ b) :
    SimpleGraph (Fin 5) where
  Adj u v := G.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)
  symm := ⟨fun _ _ h ↦ h.elim (fun h ↦ Or.inl h.symm)
    (fun h ↦ Or.inr (h.elim (fun ⟨rfl, rfl⟩ ↦ Or.inr ⟨rfl, rfl⟩)
      (fun ⟨rfl, rfl⟩ ↦ Or.inl ⟨rfl, rfl⟩)))⟩
  loopless := ⟨fun u h ↦ h.elim (G.loopless.irrefl u)
    (fun h ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ hab rfl) (fun ⟨rfl, rfl⟩ ↦ hab rfl))⟩

/-- Five-vertex cycle support graph $\mathtt{S}_1 \cong \mathtt{C}_5$ with edges
`{0,1}, {1,2}, {2,3}, {3,4}, {4,0}`. -/
@[nolint defsWithUnderscore]
def supportGraphS1 : SimpleGraph (Fin 5) where
  Adj u v := u - v = 1 ∨ v - u = 1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Definitional unfolding of `supportGraphS1`. -/
theorem supportGraphS1_def (u v : Fin 5) :
    supportGraphS1.Adj u v = (u - v = 1 ∨ v - u = 1) := by rfl

/-- Adjacency characterization for `supportGraphS1`. -/
@[simp, grind =] theorem supportGraphS1_adj (u v : Fin 5) :
    supportGraphS1.Adj u v ↔ u - v = 1 ∨ v - u = 1 := by rfl

/-- Decidable adjacency for `supportGraphS1`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelSupportGraphS1Adj : DecidableRel supportGraphS1.Adj :=
  fun u v ↦ decidable_of_iff (u - v = 1 ∨ v - u = 1) (supportGraphS1_adj u v).symm

/-- `supportGraphS1` coincides identically with `SimpleGraph.cycleGraph 5`. -/
theorem supportGraphS1_eq_cycleGraph : supportGraphS1 = SimpleGraph.cycleGraph 5 := by
  ext u v; rw [supportGraphS1_adj, SimpleGraph.cycleGraph_adj]

/-- Five-vertex support graph $\mathtt{S}_2$: $\mathtt{S}_1$ with chord `{0, 2}`. -/
@[nolint defsWithUnderscore]
def supportGraphS2 : SimpleGraph (Fin 5) := addChord supportGraphS1 0 2 (by decide)

/-- Definitional unfolding of `supportGraphS2`. -/
theorem supportGraphS2_def (u v : Fin 5) :
    supportGraphS2.Adj u v = (supportGraphS1.Adj u v ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)) := by
  rfl

/-- Adjacency characterization for `supportGraphS2`. -/
@[simp, grind =] theorem supportGraphS2_adj (u v : Fin 5) :
    supportGraphS2.Adj u v ↔ supportGraphS1.Adj u v ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by
  rfl

/-- Decidable adjacency for `supportGraphS2`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelSupportGraphS2Adj : DecidableRel supportGraphS2.Adj :=
  fun u v ↦ decidable_of_iff _ (supportGraphS2_adj u v).symm

/-- Five-vertex support graph $\mathtt{S}_3$: $\mathtt{S}_2$ with chord `{0, 3}`. -/
@[nolint defsWithUnderscore]
def supportGraphS3 : SimpleGraph (Fin 5) := addChord supportGraphS2 0 3 (by decide)

/-- Definitional unfolding of `supportGraphS3`. -/
theorem supportGraphS3_def (u v : Fin 5) :
    supportGraphS3.Adj u v = (supportGraphS2.Adj u v ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0)) := by
  rfl

/-- Adjacency characterization for `supportGraphS3`. -/
@[simp, grind =] theorem supportGraphS3_adj (u v : Fin 5) :
    supportGraphS3.Adj u v ↔ supportGraphS2.Adj u v ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) := by
  rfl

/-- Decidable adjacency for `supportGraphS3`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelSupportGraphS3Adj : DecidableRel supportGraphS3.Adj :=
  fun u v ↦ decidable_of_iff _ (supportGraphS3_adj u v).symm

/-- Five-vertex support graph $\mathtt{S}_4$: $\mathtt{S}_3$ with chord `{1, 4}`. -/
@[nolint defsWithUnderscore]
def supportGraphS4 : SimpleGraph (Fin 5) := addChord supportGraphS3 1 4 (by decide)

/-- Definitional unfolding of `supportGraphS4`. -/
theorem supportGraphS4_def (u v : Fin 5) :
    supportGraphS4.Adj u v = (supportGraphS3.Adj u v ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1)) := by
  rfl

/-- Adjacency characterization for `supportGraphS4`. -/
@[simp, grind =] theorem supportGraphS4_adj (u v : Fin 5) :
    supportGraphS4.Adj u v ↔ supportGraphS3.Adj u v ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) := by
  rfl

/-- Decidable adjacency for `supportGraphS4`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelSupportGraphS4Adj : DecidableRel supportGraphS4.Adj :=
  fun u v ↦ decidable_of_iff _ (supportGraphS4_adj u v).symm

/-- Five-vertex support graph $\mathtt{S}_5$: $\mathtt{S}_3$ with chord `{1, 3}` (equivalently
$\mathtt{S}_1$ plus chords `{0,2}, {0,3}, {1,3}`, forming a 4-clique on `{0,1,2,3}`). -/
@[nolint defsWithUnderscore]
def supportGraphS5 : SimpleGraph (Fin 5) := addChord supportGraphS3 1 3 (by decide)

/-- Definitional unfolding of `supportGraphS5`. -/
theorem supportGraphS5_def (u v : Fin 5) :
    supportGraphS5.Adj u v = (supportGraphS3.Adj u v ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)) := by
  rfl

/-- Adjacency characterization for `supportGraphS5`. -/
@[simp, grind =] theorem supportGraphS5_adj (u v : Fin 5) :
    supportGraphS5.Adj u v ↔ supportGraphS3.Adj u v ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := by
  rfl

/-- Decidable adjacency for `supportGraphS5`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelSupportGraphS5Adj : DecidableRel supportGraphS5.Adj :=
  fun u v ↦ decidable_of_iff _ (supportGraphS5_adj u v).symm

/-- Five-vertex support graph $\mathtt{S}_6$: $\mathtt{K}_5$ minus the single edge `{2, 4}`. -/
@[nolint defsWithUnderscore]
def supportGraphS6 : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ¬ ((u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h' ↦ h.2 (h'.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩)
    (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `supportGraphS6`. -/
theorem supportGraphS6_def (u v : Fin 5) :
    supportGraphS6.Adj u v = (u ≠ v ∧ ¬ ((u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2))) := by rfl

/-- Adjacency characterization for `supportGraphS6`. -/
@[simp, grind =] theorem supportGraphS6_adj (u v : Fin 5) :
    supportGraphS6.Adj u v ↔ u ≠ v ∧ ¬ ((u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2)) := by rfl

/-- Decidable adjacency for `supportGraphS6`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelSupportGraphS6Adj : DecidableRel supportGraphS6.Adj :=
  fun u v ↦ decidable_of_iff _ (supportGraphS6_adj u v).symm

/-- Subgraph inclusion `supportGraphS1 ≤ supportGraphS2`. -/
theorem supportGraphS1_le_S2 : supportGraphS1 ≤ supportGraphS2 :=
  fun _ _ h ↦ (supportGraphS2_adj _ _).mpr (Or.inl h)

/-- Subgraph inclusion `supportGraphS2 ≤ supportGraphS3`. -/
theorem supportGraphS2_le_S3 : supportGraphS2 ≤ supportGraphS3 :=
  fun _ _ h ↦ (supportGraphS3_adj _ _).mpr (Or.inl h)

/-- Subgraph inclusion `supportGraphS3 ≤ supportGraphS4`. -/
theorem supportGraphS3_le_S4 : supportGraphS3 ≤ supportGraphS4 :=
  fun _ _ h ↦ (supportGraphS4_adj _ _).mpr (Or.inl h)

/-- Subgraph inclusion `supportGraphS3 ≤ supportGraphS5`. -/
theorem supportGraphS3_le_S5 : supportGraphS3 ≤ supportGraphS5 :=
  fun _ _ h ↦ (supportGraphS5_adj _ _).mpr (Or.inl h)

/-- Subgraph inclusion `supportGraphS1 ≤ supportGraphS5`. -/
theorem supportGraphS1_le_S5 : supportGraphS1 ≤ supportGraphS5 :=
  supportGraphS1_le_S2.trans (supportGraphS2_le_S3.trans supportGraphS3_le_S5)

/-- Subgraph inclusion `supportGraphS4 ≤ supportGraphS6`. -/
theorem supportGraphS4_le_S6 : supportGraphS4 ≤ supportGraphS6 := by
  intro u v h; fin_cases u <;> fin_cases v <;> simp_all

/-- Subgraph inclusion `supportGraphS5 ≤ supportGraphS6`. -/
theorem supportGraphS5_le_S6 : supportGraphS5 ≤ supportGraphS6 := by
  intro u v h; fin_cases u <;> fin_cases v <;> simp_all

/-- Any supergraph `G` of the 5-cycle `supportGraphS1` on `Fin 5` has extended diameter at
most `2`. -/
theorem ediam_le_two_of_supportGraphS1_le {G : SimpleGraph (Fin 5)} (h : supportGraphS1 ≤ G) :
    G.ediam ≤ 2 := by
  rw [SimpleGraph.ediam_le_iff]
  intro u v
  have hstep : u = v ∨ supportGraphS1.Adj u v ∨
      ∃ w : Fin 5, supportGraphS1.Adj u w ∧ supportGraphS1.Adj w v := by
    fin_cases u <;> fin_cases v <;> decide
  rcases hstep with rfl | hadj | ⟨w, huw, hwv⟩
  · simp
  · exact (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl (h hadj))).trans (by norm_num)
  · calc G.edist u v ≤ G.edist u w + G.edist w v := G.edist_triangle
      _ ≤ 1 + 1 := add_le_add
        (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl (h huw)))
        (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl (h hwv)))
      _ = 2 := by norm_num

/-- All six five-vertex support graphs have extended diameter at most `2`. -/
theorem ediam_supportGraphs_le_two :
    supportGraphS1.ediam ≤ 2 ∧ supportGraphS2.ediam ≤ 2 ∧ supportGraphS3.ediam ≤ 2 ∧
      supportGraphS4.ediam ≤ 2 ∧ supportGraphS5.ediam ≤ 2 ∧ supportGraphS6.ediam ≤ 2 :=
  ⟨ediam_le_two_of_supportGraphS1_le le_rfl,
    ediam_le_two_of_supportGraphS1_le supportGraphS1_le_S2,
    ediam_le_two_of_supportGraphS1_le (supportGraphS1_le_S2.trans supportGraphS2_le_S3),
    ediam_le_two_of_supportGraphS1_le
      (supportGraphS1_le_S2.trans (supportGraphS2_le_S3.trans supportGraphS3_le_S4)),
    ediam_le_two_of_supportGraphS1_le supportGraphS1_le_S5,
    ediam_le_two_of_supportGraphS1_le (supportGraphS1_le_S5.trans supportGraphS5_le_S6)⟩

/-- No supergraph of `supportGraphS1` on `Fin 5` has any isolated vertex. -/
theorem not_isIsolated_of_supportGraphS1_le {G : SimpleGraph (Fin 5)} (h : supportGraphS1 ≤ G)
    (x : Fin 5) : ¬ G.IsIsolated x := fun hiso ↦
  hiso (x + 1) (h ((supportGraphS1_adj x (x + 1)).mpr (Or.inr (add_sub_cancel_left x 1))))

/-- Every SNFC channel on `Fin 5` whose support graph contains `supportGraphS1` has complete
confusability graph `K₅`, zero single-shot zero-error capacity, and zero unassisted conclusive
identification index. -/
theorem snfc_fiveVertex_unassisted_zero_of_S1_le {N : DiscreteChannel (Fin 5) (Fin 5)}
    (hN : IsSNFC N) (hS : supportGraphS1 ≤ supportGraph N) :
    confusabilityGraph N = ⊤ ∧ singleShotZeroErrorCap N = 0 ∧ ciUnassisted N = 0 := by
  have htop : confusabilityGraph N = ⊤ :=
    (prop3_confusabilityGraph_eq_top_iff_ediam_le_two hN).mpr
      (ediam_le_two_of_supportGraphS1_le hS)
  exact ⟨htop,
    (singleShotZeroErrorCap_eq_zero_iff_confusabilityGraph_eq_top N).mpr htop,
    (ciUnassisted_eq_zero_iff_no_isolated hN).mpr (not_isIsolated_of_supportGraphS1_le hS)⟩

/-- Any SNFC channel with support graph in `{S₁, S₂, S₃, S₄, S₅, S₆}` has confusability graph
`⊤`, zero single-shot zero-error capacity, and zero unassisted conclusive identification index. -/
theorem snfc_fiveVertex_unassisted_zero {N : DiscreteChannel (Fin 5) (Fin 5)} (hN : IsSNFC N)
    (hS : supportGraph N ∈ ({supportGraphS1, supportGraphS2, supportGraphS3, supportGraphS4,
      supportGraphS5, supportGraphS6} : Set (SimpleGraph (Fin 5)))) :
    confusabilityGraph N = ⊤ ∧ singleShotZeroErrorCap N = 0 ∧ ciUnassisted N = 0 := by
  have hle : supportGraphS1 ≤ supportGraph N := by
    rcases hS with h | h | h | h | h | h
    · rw [h]
    · rw [h]; exact supportGraphS1_le_S2
    · rw [h]; exact supportGraphS1_le_S2.trans supportGraphS2_le_S3
    · rw [h]; exact supportGraphS1_le_S2.trans (supportGraphS2_le_S3.trans supportGraphS3_le_S4)
    · rw [h]; exact supportGraphS1_le_S5
    · rw [h]; exact supportGraphS1_le_S5.trans supportGraphS5_le_S6
  exact snfc_fiveVertex_unassisted_zero_of_S1_le hN hle

end SupportGraphs

/-! ### 2. Explicit Colorings, Chromatic Numbers, and Superactivation -/

section ColoringsAndSuperactivation

/-- Explicit 3-coloring map `Fin 5 → Fin 3` for `S₁..S₄`: `0 ↦ 0 (R)`, `1 ↦ 2 (B)`,
`2 ↦ 1 (G)`, `3 ↦ 2 (B)`, `4 ↦ 1 (G)`. -/
@[nolint defsWithUnderscore]
def coloringS1toS4 : Fin 5 → Fin 3 := ![0, 2, 1, 2, 1]

/-- Definitional unfolding of `coloringS1toS4`. -/
theorem coloringS1toS4_def : coloringS1toS4 = ![0, 2, 1, 2, 1] := by rfl

/-- Explicit vertex values of `coloringS1toS4`. -/
@[simp] theorem coloringS1toS4_eval :
    coloringS1toS4 0 = 0 ∧ coloringS1toS4 1 = 2 ∧ coloringS1toS4 2 = 1 ∧
      coloringS1toS4 3 = 2 ∧ coloringS1toS4 4 = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `coloringS1toS4` is a proper 3-coloring of `supportGraphS4`. -/
@[nolint defsWithUnderscore]
def properColoringS4 : supportGraphS4.Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk coloringS1toS4 fun {u v} hadj ↦ by
    fin_cases u <;> fin_cases v <;> simp_all

/-- Definitional unfolding of `properColoringS4`. -/
theorem properColoringS4_def : (properColoringS4 : Fin 5 → Fin 3) = coloringS1toS4 := by rfl

/-- Pointwise evaluation of `properColoringS4`. -/
@[simp] theorem properColoringS4_apply (x : Fin 5) :
    properColoringS4 x = coloringS1toS4 x := by rfl

/-- `supportGraphS4` is 3-colorable. -/
theorem colorable_supportGraphS4 : supportGraphS4.Colorable 3 := ⟨properColoringS4⟩

/-- `coloringS1toS4` is a valid proper 3-coloring for every graph in `{S₁, S₂, S₃, S₄}`, since
each is a subgraph of `S₄`. -/
theorem remark1_properColoring_S1toS4 {G : SimpleGraph (Fin 5)}
    (hG : G ∈ ({supportGraphS1, supportGraphS2, supportGraphS3, supportGraphS4} :
      Set (SimpleGraph (Fin 5)))) :
    G ≤ supportGraphS4 ∧ ∀ u v : Fin 5, G.Adj u v → coloringS1toS4 u ≠ coloringS1toS4 v := by
  have hle : G ≤ supportGraphS4 := by
    rcases hG with rfl | rfl | rfl | rfl
    · exact supportGraphS1_le_S2.trans (supportGraphS2_le_S3.trans supportGraphS3_le_S4)
    · exact supportGraphS2_le_S3.trans supportGraphS3_le_S4
    · exact supportGraphS3_le_S4
    · exact le_rfl
  exact ⟨hle, fun u v hadj ↦ properColoringS4.valid (hle hadj)⟩

/-- The 5-cycle `supportGraphS1` is not 2-colorable. -/
theorem not_colorable_two_supportGraphS1 : ¬ supportGraphS1.Colorable 2 := by
  rintro ⟨C⟩
  have h01 := Fin.val_ne_of_ne (C.valid (by decide : supportGraphS1.Adj 0 1))
  have h12 := Fin.val_ne_of_ne (C.valid (by decide : supportGraphS1.Adj 1 2))
  have h23 := Fin.val_ne_of_ne (C.valid (by decide : supportGraphS1.Adj 2 3))
  have h34 := Fin.val_ne_of_ne (C.valid (by decide : supportGraphS1.Adj 3 4))
  have h40 := Fin.val_ne_of_ne (C.valid (by decide : supportGraphS1.Adj 4 0))
  have := (C 0).isLt; have := (C 1).isLt; have := (C 2).isLt
  have := (C 3).isLt; have := (C 4).isLt; omega

/-- The chromatic number of `supportGraphS1` is `3`. -/
theorem chromaticNumber_supportGraphS1 : supportGraphS1.chromaticNumber = 3 :=
  SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
    ⟨colorable_supportGraphS4.mono_left
      (supportGraphS1_le_S2.trans (supportGraphS2_le_S3.trans supportGraphS3_le_S4)),
      not_colorable_two_supportGraphS1⟩

/-- The chromatic number of `supportGraphS2` is `3`. -/
theorem chromaticNumber_supportGraphS2 : supportGraphS2.chromaticNumber = 3 :=
  SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
    ⟨colorable_supportGraphS4.mono_left (supportGraphS2_le_S3.trans supportGraphS3_le_S4),
      fun h ↦ not_colorable_two_supportGraphS1 (h.mono_left supportGraphS1_le_S2)⟩

/-- The chromatic number of `supportGraphS3` is `3`. -/
theorem chromaticNumber_supportGraphS3 : supportGraphS3.chromaticNumber = 3 :=
  SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
    ⟨colorable_supportGraphS4.mono_left supportGraphS3_le_S4,
      fun h ↦ not_colorable_two_supportGraphS1
        (h.mono_left (supportGraphS1_le_S2.trans supportGraphS2_le_S3))⟩

/-- The chromatic number of `supportGraphS4` is `3`. -/
theorem chromaticNumber_supportGraphS4 : supportGraphS4.chromaticNumber = 3 :=
  SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
    ⟨colorable_supportGraphS4, fun h ↦ not_colorable_two_supportGraphS1
      (h.mono_left
        (supportGraphS1_le_S2.trans (supportGraphS2_le_S3.trans supportGraphS3_le_S4)))⟩

/-- Explicit 4-coloring map `Fin 5 → Fin 4` for `S₅` and `S₆`: `0 ↦ 0 (R)`, `1 ↦ 2 (B)`,
`2 ↦ 1 (G)`, `3 ↦ 3 (M)`, `4 ↦ 1 (G)`. -/
@[nolint defsWithUnderscore]
def coloringS5toS6 : Fin 5 → Fin 4 := ![0, 2, 1, 3, 1]

/-- Definitional unfolding of `coloringS5toS6`. -/
theorem coloringS5toS6_def : coloringS5toS6 = ![0, 2, 1, 3, 1] := by rfl

/-- Explicit vertex values of `coloringS5toS6`. -/
@[simp] theorem coloringS5toS6_eval :
    coloringS5toS6 0 = 0 ∧ coloringS5toS6 1 = 2 ∧ coloringS5toS6 2 = 1 ∧
      coloringS5toS6 3 = 3 ∧ coloringS5toS6 4 = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `coloringS5toS6` is a proper 4-coloring of `supportGraphS6`. -/
@[nolint defsWithUnderscore]
def properColoringS6 : supportGraphS6.Coloring (Fin 4) :=
  SimpleGraph.Coloring.mk coloringS5toS6 fun {u v} hadj ↦ by
    fin_cases u <;> fin_cases v <;> simp_all

/-- Definitional unfolding of `properColoringS6`. -/
theorem properColoringS6_def : (properColoringS6 : Fin 5 → Fin 4) = coloringS5toS6 := by rfl

/-- Pointwise evaluation of `properColoringS6`. -/
@[simp] theorem properColoringS6_apply (x : Fin 5) :
    properColoringS6 x = coloringS5toS6 x := by rfl

/-- `supportGraphS6` is 4-colorable. -/
theorem colorable_supportGraphS6 : supportGraphS6.Colorable 4 := ⟨properColoringS6⟩

/-- The vertices `{0, 1, 2, 3}` form a 4-clique in `supportGraphS5`. -/
theorem isClique_supportGraphS5_four :
    supportGraphS5.IsClique ({0, 1, 2, 3} : Set (Fin 5)) := by
  intro u hu v hv hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | decide

/-- `supportGraphS5` is not 3-colorable because `{0, 1, 2, 3}` is a 4-clique. -/
theorem not_colorable_three_supportGraphS5 : ¬ supportGraphS5.Colorable 3 := by
  rintro ⟨C⟩
  have h01 := Fin.val_ne_of_ne (C.valid (by decide : supportGraphS5.Adj 0 1))
  have h02 := Fin.val_ne_of_ne (C.valid (by decide : supportGraphS5.Adj 0 2))
  have h03 := Fin.val_ne_of_ne (C.valid (by decide : supportGraphS5.Adj 0 3))
  have h12 := Fin.val_ne_of_ne (C.valid (by decide : supportGraphS5.Adj 1 2))
  have h13 := Fin.val_ne_of_ne (C.valid (by decide : supportGraphS5.Adj 1 3))
  have h23 := Fin.val_ne_of_ne (C.valid (by decide : supportGraphS5.Adj 2 3))
  have := (C 0).isLt; have := (C 1).isLt; have := (C 2).isLt; have := (C 3).isLt; omega

/-- The chromatic number of `supportGraphS5` is `4`. -/
theorem chromaticNumber_supportGraphS5 : supportGraphS5.chromaticNumber = 4 :=
  SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
    ⟨colorable_supportGraphS6.mono_left supportGraphS5_le_S6, not_colorable_three_supportGraphS5⟩

/-- The chromatic number of `supportGraphS6` is `4`. -/
theorem chromaticNumber_supportGraphS6 : supportGraphS6.chromaticNumber = 4 :=
  SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
    ⟨colorable_supportGraphS6, fun h ↦ not_colorable_three_supportGraphS5
      (h.mono_left supportGraphS5_le_S6)⟩

private lemma snfc_fiveVertex_classification {N : DiscreteChannel (Fin 5) (Fin 5)}
    (hN : IsSNFC N) (hle : supportGraphS1 ≤ supportGraph N) {c : ℕ}
    (hchi : (supportGraph N).chromaticNumber = c) :
    ciUnassisted N = 0 ∧
      singleShotZeroErrorCap N = 0 ∧
      ciClassicalAssisted ⟨N, hN⟩ c = 5 ∧
      (∀ k < c, ciClassicalAssisted ⟨N, hN⟩ k < 5) ∧
      superactivationGap ⟨N, hN⟩ = 5 - c := by
  have hun := snfc_fiveVertex_unassisted_zero_of_S1_le hN hle
  have htheo := theo1_ciClassicalAssisted_chromaticNumber hN
  have hgap := superactivationGap_eq_card_sub_chromaticNumber hN
  rw [hchi, ENat.toNat_natCast, Fintype.card_fin] at htheo hgap
  exact ⟨hun.2.2, hun.2.1, htheo.1, htheo.2, hgap⟩

/-- Superactivation of conclusive identification for any SNFC channel with support graph
`supportGraphS1`: unassisted conclusive identification and zero-error capacity vanish, while
3-letter classical assistance achieves full conclusive identification of all 5 inputs, strictly
exceeding the sum of individual indices and requiring at least 3 classical letters. -/
theorem lemma1_ciClassicalAssisted_S1 {N : DiscreteChannel (Fin 5) (Fin 5)}
    (hN : IsSNFC N) (hS : supportGraph N = supportGraphS1) :
    ciUnassisted N = 0 ∧
      singleShotZeroErrorCap N = 0 ∧
      ciClassicalAssisted ⟨N, hN⟩ 3 = 5 ∧
      (∀ k < 3, ciClassicalAssisted ⟨N, hN⟩ k < 5) ∧
      ciUnassisted N + ciUnassisted (noiselessClassicalChannel 3) <
        ciClassicalAssisted ⟨N, hN⟩ 3 := by
  have hc := snfc_fiveVertex_classification hN (hS ▸ le_rfl)
    (hS ▸ chromaticNumber_supportGraphS1)
  refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, ?_⟩
  rw [hc.1, ciUnassisted_noiselessClassicalChannel, hc.2.2.1]; omega

/-- Full classical-assistance classification for SNFC channels whose support graph lies in
`{S₁, S₂, S₃, S₄}`: 3-letter assistance identifies all 5 inputs, strictly fewer than 3 letters
cannot, and the superactivation gap is `2`. -/
theorem remark2_case1 {N : DiscreteChannel (Fin 5) (Fin 5)} (hN : IsSNFC N)
    (hS : supportGraph N ∈ ({supportGraphS1, supportGraphS2, supportGraphS3, supportGraphS4} :
      Set (SimpleGraph (Fin 5)))) :
    ciUnassisted N = 0 ∧
      singleShotZeroErrorCap N = 0 ∧
      ciClassicalAssisted ⟨N, hN⟩ 3 = 5 ∧
      (∀ k < 3, ciClassicalAssisted ⟨N, hN⟩ k < 5) ∧
      superactivationGap ⟨N, hN⟩ = 2 := by
  rcases hS with h | h | h | h
  · exact snfc_fiveVertex_classification hN (h ▸ le_rfl) (h ▸ chromaticNumber_supportGraphS1)
  · exact snfc_fiveVertex_classification hN (h ▸ supportGraphS1_le_S2)
      (h ▸ chromaticNumber_supportGraphS2)
  · exact snfc_fiveVertex_classification hN
      (h ▸ supportGraphS1_le_S2.trans supportGraphS2_le_S3)
      (h ▸ chromaticNumber_supportGraphS3)
  · exact snfc_fiveVertex_classification hN
      (h ▸ supportGraphS1_le_S2.trans (supportGraphS2_le_S3.trans supportGraphS3_le_S4))
      (h ▸ chromaticNumber_supportGraphS4)

/-- Full classical-assistance classification for SNFC channels whose support graph lies in
`{S₅, S₆}`: 4-letter assistance identifies all 5 inputs, strictly fewer than 4 letters cannot,
and the superactivation gap is `1`. -/
theorem remark2_case2 {N : DiscreteChannel (Fin 5) (Fin 5)} (hN : IsSNFC N)
    (hS : supportGraph N ∈ ({supportGraphS5, supportGraphS6} : Set (SimpleGraph (Fin 5)))) :
    ciUnassisted N = 0 ∧
      singleShotZeroErrorCap N = 0 ∧
      ciClassicalAssisted ⟨N, hN⟩ 4 = 5 ∧
      (∀ k < 4, ciClassicalAssisted ⟨N, hN⟩ k < 5) ∧
      superactivationGap ⟨N, hN⟩ = 1 := by
  rcases hS with h | h
  · exact snfc_fiveVertex_classification hN (h ▸ supportGraphS1_le_S5)
      (h ▸ chromaticNumber_supportGraphS5)
  · exact snfc_fiveVertex_classification hN
      (h ▸ supportGraphS1_le_S5.trans supportGraphS5_le_S6)
      (h ▸ chromaticNumber_supportGraphS6)

end ColoringsAndSuperactivation

/-! ### 3. Explicit Row-by-Row Decoder Table Verifications -/

section DecoderTables

private lemma coloringDecoder_eq_some_decide {β : ℕ} {N : DiscreteChannel (Fin 5) (Fin 5)}
    {G : SimpleGraph (Fin 5)} (hN : IsSNFC N) (hS : supportGraph N = G)
    (E : Fin 5 → Fin β) (x y : Fin 5)
    (h : (x = y ∨ G.Adj x y) ∧
      ∀ x' : Fin 5, E x' = E x → (x' = y ∨ G.Adj x' y) → x' = x := by decide) :
    coloringDecoder N E (y, E x) = some x := by
  rw [coloringDecoder_eq_some_iff]
  refine ⟨rfl, (ne_zero_iff_eq_or_supportGraph_adj_of_isSNFC hN).mpr (hS ▸ h.1),
    fun x' hEx' hx' ↦ h.2 x' hEx' (hS ▸ (ne_zero_iff_eq_or_supportGraph_adj_of_isSNFC hN).mp hx')⟩

private lemma coloringDecoder_eq_none_decide {β : ℕ} {N : DiscreteChannel (Fin 5) (Fin 5)}
    {G : SimpleGraph (Fin 5)} (hN : IsSNFC N) (hS : supportGraph N = G)
    (E : Fin 5 → Fin β) (x y : Fin 5)
    (h : ∃ x₁ x₂ : Fin 5, x₁ ≠ x₂ ∧ E x₁ = E x ∧ E x₂ = E x ∧
      (x₁ = y ∨ G.Adj x₁ y) ∧ (x₂ = y ∨ G.Adj x₂ y) := by decide) :
    coloringDecoder N E (y, E x) = none := by
  obtain ⟨x₁, x₂, hne, hE1, hE2, h1, h2⟩ := h
  cases hdec : coloringDecoder N E (y, E x) with
  | none => rfl
  | some z =>
    have hspec := (coloringDecoder_eq_some_iff N E y (E x) z).mp hdec
    have hx1 : x₁ = z := hspec.2.2 x₁ hE1
      ((ne_zero_iff_eq_or_supportGraph_adj_of_isSNFC hN).mpr (hS ▸ h1))
    have hx2 : x₂ = z := hspec.2.2 x₂ hE2
      ((ne_zero_iff_eq_or_supportGraph_adj_of_isSNFC hN).mpr (hS ▸ h2))
    exact absurd (hx1.trans hx2.symm) hne

/-- Complete row-by-row verification of the 15 `(input, output, color)` entries for
`coloringDecoder N coloringS1toS4` on any SNFC channel with support graph `supportGraphS1`. -/
theorem table1_S1_decoder {N : DiscreteChannel (Fin 5) (Fin 5)}
    (hN : IsSNFC N) (hS : supportGraph N = supportGraphS1) :
    -- Input 0 (source 1), color R (0): outputs 4, 0, 1
    coloringDecoder N coloringS1toS4 (4, coloringS1toS4 0) = some 0 ∧
      coloringDecoder N coloringS1toS4 (0, coloringS1toS4 0) = some 0 ∧
      coloringDecoder N coloringS1toS4 (1, coloringS1toS4 0) = some 0 ∧
    -- Input 1 (source 2), color B (2): outputs 0, 1, 2
      coloringDecoder N coloringS1toS4 (0, coloringS1toS4 1) = some 1 ∧
      coloringDecoder N coloringS1toS4 (1, coloringS1toS4 1) = some 1 ∧
      coloringDecoder N coloringS1toS4 (2, coloringS1toS4 1) = none ∧
    -- Input 2 (source 3), color G (1): outputs 1, 2, 3
      coloringDecoder N coloringS1toS4 (1, coloringS1toS4 2) = some 2 ∧
      coloringDecoder N coloringS1toS4 (2, coloringS1toS4 2) = some 2 ∧
      coloringDecoder N coloringS1toS4 (3, coloringS1toS4 2) = none ∧
    -- Input 3 (source 4), color B (2): outputs 2, 3, 4
      coloringDecoder N coloringS1toS4 (2, coloringS1toS4 3) = none ∧
      coloringDecoder N coloringS1toS4 (3, coloringS1toS4 3) = some 3 ∧
      coloringDecoder N coloringS1toS4 (4, coloringS1toS4 3) = some 3 ∧
    -- Input 4 (source 5), color G (1): outputs 3, 4, 0
      coloringDecoder N coloringS1toS4 (3, coloringS1toS4 4) = none ∧
      coloringDecoder N coloringS1toS4 (4, coloringS1toS4 4) = some 4 ∧
      coloringDecoder N coloringS1toS4 (0, coloringS1toS4 4) = some 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | exact coloringDecoder_eq_some_decide hN hS coloringS1toS4 _ _
    | exact coloringDecoder_eq_none_decide hN hS coloringS1toS4 _ _

/-- Complete row-by-row verification of all 21 `(input, output, color)` entries for
`coloringDecoder N coloringS1toS4` on any SNFC channel with support graph `supportGraphS4`. -/
theorem table2a_S4_decoder {N : DiscreteChannel (Fin 5) (Fin 5)}
    (hN : IsSNFC N) (hS : supportGraph N = supportGraphS4) :
    -- Input 0 (source 1), color R (0): outputs 0, 1, 2, 3, 4
    coloringDecoder N coloringS1toS4 (0, coloringS1toS4 0) = some 0 ∧
      coloringDecoder N coloringS1toS4 (1, coloringS1toS4 0) = some 0 ∧
      coloringDecoder N coloringS1toS4 (2, coloringS1toS4 0) = some 0 ∧
      coloringDecoder N coloringS1toS4 (3, coloringS1toS4 0) = some 0 ∧
      coloringDecoder N coloringS1toS4 (4, coloringS1toS4 0) = some 0 ∧
    -- Input 1 (source 2), color B (2): outputs 0, 1, 2, 4
      coloringDecoder N coloringS1toS4 (0, coloringS1toS4 1) = none ∧
      coloringDecoder N coloringS1toS4 (1, coloringS1toS4 1) = some 1 ∧
      coloringDecoder N coloringS1toS4 (2, coloringS1toS4 1) = none ∧
      coloringDecoder N coloringS1toS4 (4, coloringS1toS4 1) = none ∧
    -- Input 2 (source 3), color G (1): outputs 0, 1, 2, 3
      coloringDecoder N coloringS1toS4 (0, coloringS1toS4 2) = none ∧
      coloringDecoder N coloringS1toS4 (1, coloringS1toS4 2) = none ∧
      coloringDecoder N coloringS1toS4 (2, coloringS1toS4 2) = some 2 ∧
      coloringDecoder N coloringS1toS4 (3, coloringS1toS4 2) = none ∧
    -- Input 3 (source 4), color B (2): outputs 0, 2, 3, 4
      coloringDecoder N coloringS1toS4 (0, coloringS1toS4 3) = none ∧
      coloringDecoder N coloringS1toS4 (2, coloringS1toS4 3) = none ∧
      coloringDecoder N coloringS1toS4 (3, coloringS1toS4 3) = some 3 ∧
      coloringDecoder N coloringS1toS4 (4, coloringS1toS4 3) = none ∧
    -- Input 4 (source 5), color G (1): outputs 0, 1, 3, 4
      coloringDecoder N coloringS1toS4 (0, coloringS1toS4 4) = none ∧
      coloringDecoder N coloringS1toS4 (1, coloringS1toS4 4) = none ∧
      coloringDecoder N coloringS1toS4 (3, coloringS1toS4 4) = none ∧
      coloringDecoder N coloringS1toS4 (4, coloringS1toS4 4) = some 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | exact coloringDecoder_eq_some_decide hN hS coloringS1toS4 _ _
    | exact coloringDecoder_eq_none_decide hN hS coloringS1toS4 _ _

/-- Complete row-by-row verification of all 23 `(input, output, color)` entries for
`coloringDecoder N coloringS5toS6` on any SNFC channel with support graph `supportGraphS6`.
For input `3`, all five outputs `0, 1, 2, 3, 4` lie in `outputRange N 3` and decode to
`some 3`. -/
theorem table2b_S6_decoder {N : DiscreteChannel (Fin 5) (Fin 5)}
    (hN : IsSNFC N) (hS : supportGraph N = supportGraphS6) :
    -- Input 0 (source 1), color R (0): outputs 0, 1, 2, 3, 4
    coloringDecoder N coloringS5toS6 (0, coloringS5toS6 0) = some 0 ∧
      coloringDecoder N coloringS5toS6 (1, coloringS5toS6 0) = some 0 ∧
      coloringDecoder N coloringS5toS6 (2, coloringS5toS6 0) = some 0 ∧
      coloringDecoder N coloringS5toS6 (3, coloringS5toS6 0) = some 0 ∧
      coloringDecoder N coloringS5toS6 (4, coloringS5toS6 0) = some 0 ∧
    -- Input 1 (source 2), color B (2): outputs 0, 1, 2, 3, 4
      coloringDecoder N coloringS5toS6 (0, coloringS5toS6 1) = some 1 ∧
      coloringDecoder N coloringS5toS6 (1, coloringS5toS6 1) = some 1 ∧
      coloringDecoder N coloringS5toS6 (2, coloringS5toS6 1) = some 1 ∧
      coloringDecoder N coloringS5toS6 (3, coloringS5toS6 1) = some 1 ∧
      coloringDecoder N coloringS5toS6 (4, coloringS5toS6 1) = some 1 ∧
    -- Input 2 (source 3), color G (1): outputs 0, 1, 2, 3
      coloringDecoder N coloringS5toS6 (0, coloringS5toS6 2) = none ∧
      coloringDecoder N coloringS5toS6 (1, coloringS5toS6 2) = none ∧
      coloringDecoder N coloringS5toS6 (2, coloringS5toS6 2) = some 2 ∧
      coloringDecoder N coloringS5toS6 (3, coloringS5toS6 2) = none ∧
    -- Input 3 (source 4), color M (3): outputs 0, 1, 2, 3, 4
    -- (Note: arXiv.tex Table 3(b) L1655 prints a duplicate `1` where output `2`, 0-indexed `1`,
    -- is intended.)
      coloringDecoder N coloringS5toS6 (0, coloringS5toS6 3) = some 3 ∧
      coloringDecoder N coloringS5toS6 (1, coloringS5toS6 3) = some 3 ∧
      coloringDecoder N coloringS5toS6 (2, coloringS5toS6 3) = some 3 ∧
      coloringDecoder N coloringS5toS6 (3, coloringS5toS6 3) = some 3 ∧
      coloringDecoder N coloringS5toS6 (4, coloringS5toS6 3) = some 3 ∧
    -- Input 4 (source 5), color G (1): outputs 0, 1, 3, 4
      coloringDecoder N coloringS5toS6 (0, coloringS5toS6 4) = none ∧
      coloringDecoder N coloringS5toS6 (1, coloringS5toS6 4) = none ∧
      coloringDecoder N coloringS5toS6 (3, coloringS5toS6 4) = none ∧
      coloringDecoder N coloringS5toS6 (4, coloringS5toS6 4) = some 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩ <;>
    first
    | exact coloringDecoder_eq_some_decide hN hS coloringS5toS6 _ _
    | exact coloringDecoder_eq_none_decide hN hS coloringS5toS6 _ _

end DecoderTables

/-! ### 4. Edge Counts, Degree Sequences, and Comparison of `S₄` and `S₅` -/

section DegreeAndEdgeComparison

private lemma degree_eq_card_filter (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj] (v : Fin 5) :
    G.degree v = (Finset.univ.filter fun w : Fin 5 ↦ G.Adj v w).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact congrArg Finset.card (Finset.ext fun w ↦ by simp)

private lemma card_edgeFinset_of_sum_degrees (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    {m : ℕ} (hsum : G.degree 0 + G.degree 1 + G.degree 2 + G.degree 3 + G.degree 4 = 2 * m) :
    G.edgeFinset.card = m := by
  have hhs := G.sum_degrees_eq_twice_card_edges
  rw [Fin.sum_univ_five] at hhs; omega

/-- Exact vertex degree sequences of all six five-vertex support graphs `S₁..S₆`. -/
theorem degree_supportGraphs :
    (supportGraphS1.degree 0 = 2 ∧ supportGraphS1.degree 1 = 2 ∧ supportGraphS1.degree 2 = 2 ∧
      supportGraphS1.degree 3 = 2 ∧ supportGraphS1.degree 4 = 2) ∧
    (supportGraphS2.degree 0 = 3 ∧ supportGraphS2.degree 1 = 2 ∧ supportGraphS2.degree 2 = 3 ∧
      supportGraphS2.degree 3 = 2 ∧ supportGraphS2.degree 4 = 2) ∧
    (supportGraphS3.degree 0 = 4 ∧ supportGraphS3.degree 1 = 2 ∧ supportGraphS3.degree 2 = 3 ∧
      supportGraphS3.degree 3 = 3 ∧ supportGraphS3.degree 4 = 2) ∧
    (supportGraphS4.degree 0 = 4 ∧ supportGraphS4.degree 1 = 3 ∧ supportGraphS4.degree 2 = 3 ∧
      supportGraphS4.degree 3 = 3 ∧ supportGraphS4.degree 4 = 3) ∧
    (supportGraphS5.degree 0 = 4 ∧ supportGraphS5.degree 1 = 3 ∧ supportGraphS5.degree 2 = 3 ∧
      supportGraphS5.degree 3 = 4 ∧ supportGraphS5.degree 4 = 2) ∧
    (supportGraphS6.degree 0 = 4 ∧ supportGraphS6.degree 1 = 4 ∧ supportGraphS6.degree 2 = 3 ∧
      supportGraphS6.degree 3 = 4 ∧ supportGraphS6.degree 4 = 3) := by
  simp only [degree_eq_card_filter]; decide

/-- Exact edge counts of all six five-vertex support graphs: `5, 6, 7, 8, 8, 9`. -/
theorem card_edgeFinset_supportGraphs :
    supportGraphS1.edgeFinset.card = 5 ∧ supportGraphS2.edgeFinset.card = 6 ∧
      supportGraphS3.edgeFinset.card = 7 ∧ supportGraphS4.edgeFinset.card = 8 ∧
      supportGraphS5.edgeFinset.card = 8 ∧ supportGraphS6.edgeFinset.card = 9 := by
  have hd := degree_supportGraphs
  exact ⟨card_edgeFinset_of_sum_degrees _ (by omega),
    card_edgeFinset_of_sum_degrees _ (by omega),
    card_edgeFinset_of_sum_degrees _ (by omega),
    card_edgeFinset_of_sum_degrees _ (by omega),
    card_edgeFinset_of_sum_degrees _ (by omega),
    card_edgeFinset_of_sum_degrees _ (by omega)⟩

/-- Comparison of `supportGraphS4` and `supportGraphS5`: both extend the 5-cycle
`supportGraphS1` by 3 chords to 8 edges, yet have distinct degree sequences (`[4, 3, 3, 3, 3]`
versus `[4, 3, 3, 4, 2]`) and distinct chromatic numbers (`3` versus `4`), so their canonical
SNFC channel realizations require 3-letter versus 4-letter classical assistance for full
conclusive identification. -/
theorem obs3_S4_S5_comparison :
    supportGraphS1.edgeFinset.card = 5 ∧
      supportGraphS4.edgeFinset.card = 8 ∧
      supportGraphS5.edgeFinset.card = 8 ∧
      (supportGraphS4.edgeFinset \ supportGraphS1.edgeFinset).card = 3 ∧
      (supportGraphS5.edgeFinset \ supportGraphS1.edgeFinset).card = 3 ∧
      (supportGraphS4.degree 0 = 4 ∧ supportGraphS4.degree 1 = 3 ∧
        supportGraphS4.degree 2 = 3 ∧ supportGraphS4.degree 3 = 3 ∧
        supportGraphS4.degree 4 = 3) ∧
      (supportGraphS5.degree 0 = 4 ∧ supportGraphS5.degree 1 = 3 ∧
        supportGraphS5.degree 2 = 3 ∧ supportGraphS5.degree 3 = 4 ∧
        supportGraphS5.degree 4 = 2) ∧
      supportGraphS4.chromaticNumber = 3 ∧
      supportGraphS5.chromaticNumber = 4 ∧
      ciClassicalAssisted ⟨snfcOfGraph supportGraphS4, isSNFC_snfcOfGraph supportGraphS4⟩ 3 = 5 ∧
      ciClassicalAssisted ⟨snfcOfGraph supportGraphS5, isSNFC_snfcOfGraph supportGraphS5⟩ 3 < 5 ∧
      ciClassicalAssisted
        ⟨snfcOfGraph supportGraphS5, isSNFC_snfcOfGraph supportGraphS5⟩ 4 = 5 := by
  have hS14 : supportGraphS1 ≤ supportGraphS4 :=
    supportGraphS1_le_S2.trans (supportGraphS2_le_S3.trans supportGraphS3_le_S4)
  have he := card_edgeFinset_supportGraphs
  have hd := degree_supportGraphs
  have hchords4 : (supportGraphS4.edgeFinset \ supportGraphS1.edgeFinset).card = 3 := by
    rw [Finset.card_sdiff_of_subset (SimpleGraph.edgeFinset_mono hS14), he.2.2.2.1, he.1]
  have hchords5 : (supportGraphS5.edgeFinset \ supportGraphS1.edgeFinset).card = 3 := by
    rw [Finset.card_sdiff_of_subset (SimpleGraph.edgeFinset_mono supportGraphS1_le_S5),
      he.2.2.2.2.1, he.1]
  have hS4 := remark2_case1 (isSNFC_snfcOfGraph supportGraphS4)
    (by simp [supportGraph_snfcOfGraph])
  have hS5 := remark2_case2 (isSNFC_snfcOfGraph supportGraphS5)
    (by simp [supportGraph_snfcOfGraph])
  exact ⟨he.1, he.2.2.2.1, he.2.2.2.2.1, hchords4, hchords5, hd.2.2.2.1, hd.2.2.2.2.1,
    chromaticNumber_supportGraphS4, chromaticNumber_supportGraphS5,
    hS4.2.2.1, hS5.2.2.2.1 3 (by omega), hS5.2.2.1⟩

end DegreeAndEdgeComparison

end Papers.arxiv_2604_00089
