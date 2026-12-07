module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Kakatelis, "An upper bound on the
   proper hat guessing number of graphs", arXiv:2610.04124v2, https://arxiv.org/abs/2610.04124.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HatGuessing
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Auxiliary Bipartite Graph for the Proper Hat Guessing Game

Formalizes the expectation bound, the auxiliary bipartite graph `H`, and its degree and
edge-count bounds from Ioannis Kakatelis,
*An upper bound on the proper hat guessing number of graphs*
(`arXiv:2610.04124v2`, 2026-10-06), `main.tex`:

- Expectation bound `Papers.arxiv_2610_04124.exp_correctCount_le`.
- Auxiliary bipartite graph `Papers.arxiv_2610_04124.auxGraph` (`H`), partition `X`, `Y`,
  `Papers.arxiv_2610_04124.sum_card_X_add_card_Y_eq`, and weighted average ratio bound
  `Papers.arxiv_2610_04124.weightedXSum_div_sumX_le`.
- Edge double-counting `Papers.arxiv_2610_04124.card_edgeFinset_auxGraph_eq_sum_X1`,
  `Papers.arxiv_2610_04124.card_edgeFinset_auxGraph_eq_sum_not_X1`, and
  `Papers.arxiv_2610_04124.card_edgeFinset_auxGraph_eq_sum_X`,
  right-side degree upper bound `Papers.arxiv_2610_04124.degree_auxGraph_le_of_mem_X`, left-side
  degree lower bound
  `Papers.arxiv_2610_04124.card_sub_one_sub_maxDegree_le_degree_auxGraph`, and
  edge-count sandwich `Papers.arxiv_2610_04124.edgeFinset_auxGraph_bounds`.

## Formalization Notes

In `main.tex` Sections 2–3, Claim 3.4 (`main.tex:218–221`) and Lemma 3.2 (`main.tex:196–198`) omit
the neighbor-avoiding normalization condition `SimpleGraph.HatStrategy.AvoidsNeighbors` (available
without loss via `SimpleGraph.HatStrategy.IsProperWinning.exists_avoidsNeighbors`), and Claim 3.3
(`main.tex:203–206`) omits either `2 < k` or `SimpleGraph.HatStrategy.AvoidsNeighbors`.
The explicit normalized forms are proved here, and the corresponding counterexamples appear in
`Papers.arxiv_2610_04124.Errata`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2610_04124

section CorrectCountAndExpectation

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}

/-- The number `R_S(c)` of vertices that guess their own hat color correctly under proper
`k`-coloring `c` and strategy `S`. -/
def correctCount (S : G.HatStrategy (Fin k)) (c : G.Coloring (Fin k)) : ℕ :=
  #{u : V | S.eval c u = c u}

/-- Definitional expansion of `Papers.arxiv_2610_04124.correctCount`. -/
theorem correctCount_def (S : G.HatStrategy (Fin k)) (c : G.Coloring (Fin k)) :
    correctCount S c = #{u : V | S.eval c u = c u} := by rfl

@[simp, grind <=]
theorem correctCount_le_card (S : G.HatStrategy (Fin k)) (c : G.Coloring (Fin k)) :
    correctCount S c ≤ Fintype.card V :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_univ)

/-- Every proper winning strategy produces at least one correct guess on every proper
`k`-coloring. -/
theorem one_le_correctCount_of_isProperWinning {S : G.HatStrategy (Fin k)}
    (hS : S.IsProperWinning) (c : G.Coloring (Fin k)) : 1 ≤ correctCount S c := by
  obtain ⟨u, hu⟩ := hS c
  exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩

/-- **Expected correct guesses** $\mathbb{E}[R_S(c)]$ for a uniformly chosen proper `k`-coloring
`c` of `G`. -/
noncomputable def expectedCorrectGuesses (G : SimpleGraph V) (S : G.HatStrategy (Fin k)) : ℝ :=
  (∑ c : G.Coloring (Fin k), (correctCount S c : ℝ)) / Fintype.card (G.Coloring (Fin k))

/-- Definitional expansion of `Papers.arxiv_2610_04124.expectedCorrectGuesses`. -/
theorem expectedCorrectGuesses_def (G : SimpleGraph V) (S : G.HatStrategy (Fin k)) :
    expectedCorrectGuesses G S =
      (∑ c : G.Coloring (Fin k), (correctCount S c : ℝ)) / Fintype.card (G.Coloring (Fin k)) := by
  rfl

/-- **Expectation upper bound**: whenever `G.maxDegree < k`,
`expectedCorrectGuesses G S ≤ Fintype.card V / (k - G.maxDegree)`. -/
theorem exp_correctCount_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : G.HatStrategy (Fin k)) (hk : G.maxDegree < k) :
    expectedCorrectGuesses G S ≤
      (Fintype.card V : ℝ) / ((k : ℝ) - (G.maxDegree : ℝ)) := by
  rw [expectedCorrectGuesses_def]
  have hne : Nonempty (G.Coloring (Fin k)) := SimpleGraph.nonempty_coloring_of_maxDegree_lt G hk
  have hC_pos : (0 : ℝ) < Fintype.card (G.Coloring (Fin k)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) - (G.maxDegree : ℝ) := by
    have : (G.maxDegree : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hk
    linarith
  have hnat : ((k - G.maxDegree : ℕ) : ℝ) *
      ∑ c : G.Coloring (Fin k), (correctCount S c : ℝ) ≤
      (Fintype.card V : ℝ) * Fintype.card (G.Coloring (Fin k)) := by
    exact_mod_cast SimpleGraph.sum_correctGuesses_le G S hk.le
  rw [Nat.cast_sub hk.le] at hnat
  rw [div_le_div_iff₀ hC_pos hk_pos]
  linarith

end CorrectCountAndExpectation

section AuxiliaryBipartiteGraph

variable {V : Type*} [Fintype V]

/-- The set `X₁` of proper `k`-colorings on which `S` obtains exactly one correct guess. -/
noncomputable def X1 (G : SimpleGraph V) {k : ℕ} (S : G.HatStrategy (Fin k)) :
    Finset (G.Coloring (Fin k)) :=
  Finset.univ.filter fun c ↦ correctCount S c = 1

/-- Definitional expansion of `Papers.arxiv_2610_04124.X1`. -/
theorem X1_def (G : SimpleGraph V) {k : ℕ} (S : G.HatStrategy (Fin k)) :
    X1 G S = Finset.univ.filter fun c ↦ correctCount S c = 1 := by rfl

@[simp, grind =]
theorem mem_X1_iff {G : SimpleGraph V} {k : ℕ} {S : G.HatStrategy (Fin k)}
    {c : G.Coloring (Fin k)} : c ∈ X1 G S ↔ correctCount S c = 1 := by
  simp [X1_def]

/-- Directed adjacency from `c ∈ X₁` to `c' ∉ X₁` in the auxiliary bipartite graph `H`:
there exists `u` satisfying (P1)–(P3) of Section 2. -/
def auxDirAdj (G : SimpleGraph V) {k : ℕ} (S : G.HatStrategy (Fin k))
    (c c' : G.Coloring (Fin k)) : Prop :=
  c ∈ X1 G S ∧ c' ∉ X1 G S ∧
    ∃ u : V, (∀ v : V, S.eval c v = c v → u ≠ v ∧ ¬ G.Adj u v) ∧
      (∀ w : V, w ≠ u → c w = c' w) ∧ S.eval c' u = c' u

/-- Definitional expansion of `Papers.arxiv_2610_04124.auxDirAdj`. -/
theorem auxDirAdj_def (G : SimpleGraph V) {k : ℕ} (S : G.HatStrategy (Fin k))
    (c c' : G.Coloring (Fin k)) :
    auxDirAdj G S c c' = (c ∈ X1 G S ∧ c' ∉ X1 G S ∧
      ∃ u : V, (∀ v : V, S.eval c v = c v → u ≠ v ∧ ¬ G.Adj u v) ∧
        (∀ w : V, w ≠ u → c w = c' w) ∧ S.eval c' u = c' u) := by rfl

/-- The auxiliary bipartite simple graph `H` on the vertex set `G.Coloring (Fin k)`. -/
def auxGraph (G : SimpleGraph V) {k : ℕ} (S : G.HatStrategy (Fin k)) :
    SimpleGraph (G.Coloring (Fin k)) where
  Adj c₁ c₂ := auxDirAdj G S c₁ c₂ ∨ auxDirAdj G S c₂ c₁
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ h1.2.1 h1.1) (fun h2 ↦ h2.2.1 h2.1)⟩

@[simp, grind =]
theorem auxGraph_adj_iff {G : SimpleGraph V} {k : ℕ} {S : G.HatStrategy (Fin k)}
    {c₁ c₂ : G.Coloring (Fin k)} :
    (auxGraph G S).Adj c₁ c₂ ↔ auxDirAdj G S c₁ c₂ ∨ auxDirAdj G S c₂ c₁ := by exact Iff.rfl

/-- Characterization of edges between `c ∈ X₁` and `c' ∉ X₁` in `H`. -/
theorem auxGraph_adj_of_mem_X1 {G : SimpleGraph V} {k : ℕ} {S : G.HatStrategy (Fin k)}
    {c c' : G.Coloring (Fin k)} (hc : c ∈ X1 G S) :
    (auxGraph G S).Adj c c' ↔ auxDirAdj G S c c' := by
  exact ⟨fun h ↦ h.elim id fun h' ↦ absurd hc h'.2.1, Or.inl⟩

/-- Every edge of `auxGraph G S` crosses between `X1 G S` and its complement. -/
theorem mem_X1_xor_of_auxGraph_adj {G : SimpleGraph V} {k : ℕ} {S : G.HatStrategy (Fin k)}
    {c₁ c₂ : G.Coloring (Fin k)} (hadj : (auxGraph G S).Adj c₁ c₂) :
    (c₁ ∈ X1 G S ∧ c₂ ∉ X1 G S) ∨ (c₂ ∈ X1 G S ∧ c₁ ∉ X1 G S) := by
  exact hadj.elim (fun h ↦ Or.inl ⟨h.1, h.2.1⟩) (fun h ↦ Or.inr ⟨h.1, h.2.1⟩)

/-- No two colorings in `X₁` are adjacent in `H`. -/
theorem not_auxGraph_adj_of_mem_X1 {G : SimpleGraph V} {k : ℕ} {S : G.HatStrategy (Fin k)}
    {c₁ c₂ : G.Coloring (Fin k)} (h1 : c₁ ∈ X1 G S) (h2 : c₂ ∈ X1 G S) :
    ¬ (auxGraph G S).Adj c₁ c₂ := fun hadj ↦
  (mem_X1_xor_of_auxGraph_adj hadj).elim (fun h ↦ h.2 h2) (fun h ↦ h.2 h1)

/-- No two colorings outside `X₁` are adjacent in `H`. -/
theorem not_auxGraph_adj_of_notMem_X1 {G : SimpleGraph V} {k : ℕ} {S : G.HatStrategy (Fin k)}
    {c₁ c₂ : G.Coloring (Fin k)} (h1 : c₁ ∉ X1 G S) (h2 : c₂ ∉ X1 G S) :
    ¬ (auxGraph G S).Adj c₁ c₂ := fun hadj ↦
  (mem_X1_xor_of_auxGraph_adj hadj).elim (fun h ↦ h1 h.1) (fun h ↦ h2 h.1)

/-- The partition pieces `Xᵢ`: `X 1 = X₁`, and for `i ≥ 2`, `Xᵢ` consists of all proper
colorings with `R_S(c) = i` and positive `H`-degree. -/
noncomputable def X (G : SimpleGraph V) {k : ℕ} (S : G.HatStrategy (Fin k))
    [DecidableRel (auxGraph G S).Adj] (i : ℕ) : Finset (G.Coloring (Fin k)) :=
  if i = 1 then X1 G S
  else Finset.univ.filter fun c ↦ correctCount S c = i ∧ (auxGraph G S).degree c ≠ 0

/-- Definitional expansion of `Papers.arxiv_2610_04124.X`. -/
theorem X_def (G : SimpleGraph V) {k : ℕ} (S : G.HatStrategy (Fin k))
    [DecidableRel (auxGraph G S).Adj] (i : ℕ) :
    X G S i = if i = 1 then X1 G S
      else Finset.univ.filter fun c ↦ correctCount S c = i ∧ (auxGraph G S).degree c ≠ 0 := by rfl

@[simp]
theorem X_one (G : SimpleGraph V) {k : ℕ} (S : G.HatStrategy (Fin k))
    [DecidableRel (auxGraph G S).Adj] : X G S 1 = X1 G S := by rfl

@[simp]
theorem mem_X_of_two_le {G : SimpleGraph V} {k : ℕ} {S : G.HatStrategy (Fin k)}
    [DecidableRel (auxGraph G S).Adj] {i : ℕ} (hi : 2 ≤ i) {c : G.Coloring (Fin k)} :
    c ∈ X G S i ↔ correctCount S c = i ∧ (auxGraph G S).degree c ≠ 0 := by
  have hne : i ≠ 1 := by omega
  simp [X_def, hne]

/-- The set `Y` of excluded proper colorings not belonging to `Xᵢ` for any `1 ≤ i ≤ n`. -/
noncomputable def Y (G : SimpleGraph V) {k : ℕ} (S : G.HatStrategy (Fin k))
    [DecidableRel (auxGraph G S).Adj] : Finset (G.Coloring (Fin k)) :=
  Finset.univ.filter fun c ↦
    correctCount S c ≠ 1 ∧ (correctCount S c < 2 ∨ (auxGraph G S).degree c = 0)

/-- Definitional expansion of `Papers.arxiv_2610_04124.Y`. -/
theorem Y_def (G : SimpleGraph V) {k : ℕ} (S : G.HatStrategy (Fin k))
    [DecidableRel (auxGraph G S).Adj] :
    Y G S = Finset.univ.filter fun c ↦
      correctCount S c ≠ 1 ∧ (correctCount S c < 2 ∨ (auxGraph G S).degree c = 0) := by rfl

/-- Characterization of membership in `Y` as avoiding every `Xᵢ` for `1 ≤ i ≤ |V|`. -/
theorem mem_Y_iff_notMem_X {G : SimpleGraph V} {k : ℕ} {S : G.HatStrategy (Fin k)}
    [DecidableRel (auxGraph G S).Adj] {c : G.Coloring (Fin k)} :
    c ∈ Y G S ↔ ∀ i ∈ Finset.Icc 1 (Fintype.card V), c ∉ X G S i := by
  simp only [Y_def, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
  refine ⟨fun ⟨hne1, hlt_or⟩ i ⟨hi1, _⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hi : i = 1
    · subst hi; simp [hne1]
    · have hi2 : 2 ≤ i := by omega
      rw [mem_X_of_two_le hi2]
      rintro ⟨hrc, hdeg⟩
      rcases hlt_or with hlt | h0
      · omega
      · exact hdeg h0
  · refine ⟨fun h1 ↦ ?_, ?_⟩
    · have hcard : 1 ≤ Fintype.card V := h1 ▸ correctCount_le_card S c
      exact h 1 ⟨le_rfl, hcard⟩ (by simp [h1])
    · by_cases hlt : correctCount S c < 2
      · exact Or.inl hlt
      · right
        by_contra hdeg
        have hrc2 : 2 ≤ correctCount S c := by omega
        have hrc_le : correctCount S c ≤ Fintype.card V := correctCount_le_card S c
        have hnot := h (correctCount S c) ⟨by omega, hrc_le⟩
        exact hnot ((mem_X_of_two_le hrc2).mpr ⟨rfl, hdeg⟩)

/-- Every `c ∈ Y` achieves at least `2` correct guesses under a proper winning strategy. -/
theorem two_le_correctCount_of_mem_Y {G : SimpleGraph V} {k : ℕ} {S : G.HatStrategy (Fin k)}
    [DecidableRel (auxGraph G S).Adj] (hS : S.IsProperWinning) {c : G.Coloring (Fin k)}
    (hc : c ∈ Y G S) : 2 ≤ correctCount S c := by
  have h1 := one_le_correctCount_of_isProperWinning hS c
  simp only [Y_def, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  omega

/-- Distinct pieces `X i` and `X j` (`i ≠ j`) are disjoint. -/
theorem disjoint_X {G : SimpleGraph V} {k : ℕ} {S : G.HatStrategy (Fin k)}
    [DecidableRel (auxGraph G S).Adj] {i j : ℕ} (hij : i ≠ j) : Disjoint (X G S i) (X G S j) := by
  rw [Finset.disjoint_left]
  intro c hci hcj
  by_cases hi1 : i = 1 <;> by_cases hj1 : j = 1
  · exact hij (hi1.trans hj1.symm)
  · subst hi1; simp only [X_one, mem_X1_iff] at hci
    by_cases hj0 : j = 0
    · subst hj0; simp [X_def] at hcj; omega
    · simp only [mem_X_of_two_le (by omega : 2 ≤ j)] at hcj; omega
  · subst hj1; simp only [X_one, mem_X1_iff] at hcj
    by_cases hi0 : i = 0
    · subst hi0; simp [X_def] at hci; omega
    · simp only [mem_X_of_two_le (by omega : 2 ≤ i)] at hci; omega
  · by_cases hi2 : 2 ≤ i <;> by_cases hj2 : 2 ≤ j
    · simp only [mem_X_of_two_le hi2] at hci
      simp only [mem_X_of_two_le hj2] at hcj
      exact hij (hci.1.symm.trans hcj.1)
    · have hj0 : j = 0 := by omega
      subst hj0
      simp only [mem_X_of_two_le hi2] at hci
      simp [X_def] at hcj
      omega
    · have hi0 : i = 0 := by omega
      subst hi0
      simp [X_def] at hci
      simp only [mem_X_of_two_le hj2] at hcj
      omega
    · omega

/-- Every proper coloring `c` with `1 ≤ correctCount S c` and `(auxGraph G S).degree c ≠ 0` lies
in `X G S (correctCount S c)`, and more generally either `c ∈ Y` or there is a unique
`i ∈ Icc 1 |V|` with `c ∈ X G S i`. -/
private lemma exists_unique_X_or_mem_Y {G : SimpleGraph V} {k : ℕ} {S : G.HatStrategy (Fin k)}
    [DecidableRel (auxGraph G S).Adj] (c : G.Coloring (Fin k)) :
    (c ∈ Y G S ∧ ∀ i ∈ Finset.Icc 1 (Fintype.card V), c ∉ X G S i) ∨
      (c ∉ Y G S ∧ ∃ i ∈ Finset.Icc 1 (Fintype.card V), c ∈ X G S i ∧
        ∀ j ∈ Finset.Icc 1 (Fintype.card V), c ∈ X G S j → j = i) := by
  by_cases hcY : c ∈ Y G S
  · exact Or.inl ⟨hcY, mem_Y_iff_notMem_X.mp hcY⟩
  · right
    have hex : ∃ i ∈ Finset.Icc 1 (Fintype.card V), c ∈ X G S i := by
      by_contra hno
      push Not at hno
      exact hcY (mem_Y_iff_notMem_X.mpr hno)
    obtain ⟨i, hi_mem, hci⟩ := hex
    refine ⟨hcY, i, hi_mem, hci, fun j _ hcj ↦ ?_⟩
    by_contra hne
    exact (Finset.disjoint_left.mp (disjoint_X hne) hcj hci).elim

/-- **Partition cardinality identity** (Section 2):
`∑_{i=1}^n |Xᵢ| + |Y| = |C(G, k)|`. -/
theorem sum_card_X_add_card_Y_eq (G : SimpleGraph V) {k : ℕ} (S : G.HatStrategy (Fin k))
    [DecidableRel (auxGraph G S).Adj] :
    (∑ i ∈ Finset.Icc 1 (Fintype.card V), #(X G S i)) + #(Y G S) =
      Fintype.card (G.Coloring (Fin k)) := by
  classical
  have hpart : (Finset.univ : Finset (G.Coloring (Fin k))) =
      (Finset.Icc 1 (Fintype.card V)).biUnion (X G S) ∪ Y G S := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, true_iff]
    rcases exists_unique_X_or_mem_Y (S := S) c with ⟨hcY, _⟩ | ⟨_, i, hi, hci, _⟩
    · exact Or.inr hcY
    · exact Or.inl ⟨i, hi, hci⟩
  have hdisjUnion : Disjoint ((Finset.Icc 1 (Fintype.card V)).biUnion (X G S)) (Y G S) := by
    rw [Finset.disjoint_left]
    intro c hcb hcY
    rcases Finset.mem_biUnion.mp hcb with ⟨i, hi, hci⟩
    exact mem_Y_iff_notMem_X.mp hcY i hi hci
  have hcard : Fintype.card (G.Coloring (Fin k)) =
      #(Finset.univ : Finset (G.Coloring (Fin k))) := Finset.card_univ.symm
  rw [hcard, hpart, Finset.card_union_of_disjoint hdisjUnion, Finset.card_biUnion]
  intro i _ j _ hij
  exact disjoint_X hij

/-- Decomposition of total correct guesses along the partition `X₁, …, Xₙ, Y`. -/
theorem sum_correctCount_eq_weightedXSum_add_Y (G : SimpleGraph V) {k : ℕ}
    (S : G.HatStrategy (Fin k)) [DecidableRel (auxGraph G S).Adj] :
    ∑ c : G.Coloring (Fin k), correctCount S c =
      (∑ i ∈ Finset.Icc 1 (Fintype.card V), i * #(X G S i)) +
        ∑ c ∈ Y G S, correctCount S c := by
  classical
  have hind : ∀ c : G.Coloring (Fin k),
      correctCount S c =
        (∑ i ∈ Finset.Icc 1 (Fintype.card V), if c ∈ X G S i then i else 0) +
          if c ∈ Y G S then correctCount S c else 0 := fun c ↦ by
    rcases exists_unique_X_or_mem_Y (S := S) c with ⟨hcY, hno⟩ | ⟨hcY, i, hi, hci, huniq⟩
    · have hzero : ∑ j ∈ Finset.Icc 1 (Fintype.card V), (if c ∈ X G S j then j else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [hno j hj]
      rw [hzero, zero_add]
      simp [hcY]
    · have hif : ∀ j ∈ Finset.Icc 1 (Fintype.card V),
          (if c ∈ X G S j then j else 0) = if j = i then i else 0 := fun j hj ↦ by
        by_cases hji : j = i
        · subst hji; simp [hci]
        · have hnot : c ∉ X G S j := fun hcj ↦ hji (huniq j hj hcj)
          simp [hnot, hji]
      rw [Finset.sum_congr rfl hif, Finset.sum_ite_eq' _ i]
      simp only [hi, ↓reduceIte, hcY, add_zero]
      by_cases hi1 : i = 1
      · subst hi1; simp only [X_one, mem_X1_iff] at hci; exact hci
      · have hi2 : 2 ≤ i := by
          have := (Finset.mem_Icc.mp hi).1
          omega
        exact ((mem_X_of_two_le hi2).mp hci).1
  calc ∑ c : G.Coloring (Fin k), correctCount S c
      = ∑ c : G.Coloring (Fin k),
          ((∑ i ∈ Finset.Icc 1 (Fintype.card V), if c ∈ X G S i then i else 0) +
            if c ∈ Y G S then correctCount S c else 0) :=
        Finset.sum_congr rfl fun c _ ↦ hind c
    _ = (∑ c : G.Coloring (Fin k),
            ∑ i ∈ Finset.Icc 1 (Fintype.card V), if c ∈ X G S i then i else 0) +
          ∑ c : G.Coloring (Fin k), if c ∈ Y G S then correctCount S c else 0 :=
        Finset.sum_add_distrib
    _ = (∑ i ∈ Finset.Icc 1 (Fintype.card V), i * #(X G S i)) +
          ∑ c ∈ Y G S, correctCount S c := by
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter,
            Finset.univ_inter, smul_eq_mul, mul_comm]
        · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma card_X1_pos_of_exp_lt_two_aux (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {S : G.HatStrategy (Fin k)} (hS : S.IsProperWinning) (hk : G.maxDegree < k)
    (hlt : (Fintype.card V : ℝ) / ((k : ℝ) - (G.maxDegree : ℝ)) < 2) :
    0 < #(X1 G S) := by
  by_contra hemp
  have hX0 : X1 G S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hemp)
  have htwo : ∀ c : G.Coloring (Fin k), (2 : ℝ) ≤ (correctCount S c : ℝ) := fun c ↦ by
    have h1 := one_le_correctCount_of_isProperWinning hS c
    have hc_not : c ∉ X1 G S := by simp [hX0]
    have hne : correctCount S c ≠ 1 := fun heq ↦ hc_not (mem_X1_iff.mpr heq)
    exact_mod_cast (by omega : 2 ≤ correctCount S c)
  have hneC : Nonempty (G.Coloring (Fin k)) := SimpleGraph.nonempty_coloring_of_maxDegree_lt G hk
  have hC_pos : (0 : ℝ) < Fintype.card (G.Coloring (Fin k)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hexp_ge : (2 : ℝ) ≤ expectedCorrectGuesses G S := by
    rw [expectedCorrectGuesses_def, le_div_iff₀ hC_pos]
    calc (2 : ℝ) * Fintype.card (G.Coloring (Fin k))
        = ∑ _c : G.Coloring (Fin k), (2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ c : G.Coloring (Fin k), (correctCount S c : ℝ) := Finset.sum_le_sum fun c _ ↦ htwo c
  linarith [exp_correctCount_le G S hk]

/-- Under `S.IsProperWinning`, `G.maxDegree < k`, and `n / (k - Δ) < 2`, the set `X₁` is
nonempty. -/
theorem pos_card_X1_of_lt_two (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    {S : G.HatStrategy (Fin k)} (hS : S.IsProperWinning) (hk : G.maxDegree < k)
    (hlt : (Fintype.card V : ℝ) / ((k : ℝ) - (G.maxDegree : ℝ)) < 2) :
    0 < #(X1 G S) :=
  card_X1_pos_of_exp_lt_two_aux G hS hk hlt

/-- Under `S.IsProperWinning`, `G.maxDegree < k`, and `n / (k - Δ) < 2`, the sum
`∑_{i=1}^n |Xᵢ|` is strictly positive. -/
theorem pos_sum_card_X_of_lt_two (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    {S : G.HatStrategy (Fin k)} [DecidableRel (auxGraph G S).Adj] (hS : S.IsProperWinning)
    (hk : G.maxDegree < k) (hlt : (Fintype.card V : ℝ) / ((k : ℝ) - (G.maxDegree : ℝ)) < 2) :
    0 < ∑ i ∈ Finset.Icc 1 (Fintype.card V), #(X G S i) := by
  have hV_nonempty : Nonempty V := hS.nonempty
  have h1 : 1 ∈ Finset.Icc 1 (Fintype.card V) := Finset.mem_Icc.mpr ⟨le_rfl, Fintype.card_pos⟩
  calc 0 < #(X1 G S) := pos_card_X1_of_lt_two G hS hk hlt
    _ = #(X G S 1) := rfl
    _ ≤ ∑ i ∈ Finset.Icc 1 (Fintype.card V), #(X G S i) :=
        Finset.single_le_sum (f := fun i ↦ #(X G S i)) (fun _ _ ↦ Nat.zero_le _) h1

/-- **Weighted `X`-sum ratio bound**:
if `S.IsProperWinning`, `G.maxDegree < k`, and `n / (k - Δ) < 2`, then
`(∑_{i=1}^n i |Xᵢ|) / (∑_{i=1}^n |Xᵢ|) ≤ n / (k - Δ)`. -/
theorem weightedXSum_div_sumX_le (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    {S : G.HatStrategy (Fin k)} [DecidableRel (auxGraph G S).Adj] (hS : S.IsProperWinning)
    (hk : G.maxDegree < k) (hlt : (Fintype.card V : ℝ) / ((k : ℝ) - (G.maxDegree : ℝ)) < 2) :
    (∑ i ∈ Finset.Icc 1 (Fintype.card V), (i : ℝ) * #(X G S i)) /
        (∑ i ∈ Finset.Icc 1 (Fintype.card V), (#(X G S i) : ℝ)) ≤
      (Fintype.card V : ℝ) / ((k : ℝ) - (G.maxDegree : ℝ)) := by
  let r : ℝ := (Fintype.card V : ℝ) / ((k : ℝ) - (G.maxDegree : ℝ))
  let A : ℝ := ∑ i ∈ Finset.Icc 1 (Fintype.card V), (#(X G S i) : ℝ)
  let W : ℝ := ∑ i ∈ Finset.Icc 1 (Fintype.card V), (i : ℝ) * #(X G S i)
  have hA_pos : 0 < A := by
    dsimp only [A]
    exact_mod_cast pos_sum_card_X_of_lt_two G hS hk hlt
  have hneC : Nonempty (G.Coloring (Fin k)) := SimpleGraph.nonempty_coloring_of_maxDegree_lt G hk
  have hC_pos : (0 : ℝ) < Fintype.card (G.Coloring (Fin k)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hexp : ∑ c : G.Coloring (Fin k), (correctCount S c : ℝ) ≤
      r * Fintype.card (G.Coloring (Fin k)) := by
    have h0 := exp_correctCount_le G S hk
    rw [expectedCorrectGuesses_def, div_le_iff₀ hC_pos] at h0
    exact h0
  have hsum : (∑ c : G.Coloring (Fin k), (correctCount S c : ℝ)) =
      W + ∑ c ∈ Y G S, (correctCount S c : ℝ) := by
    dsimp only [W]
    exact_mod_cast sum_correctCount_eq_weightedXSum_add_Y G S
  have hpart : A + (#(Y G S) : ℝ) = Fintype.card (G.Coloring (Fin k)) := by
    dsimp only [A]
    exact_mod_cast sum_card_X_add_card_Y_eq G S
  have hY_ge : (2 : ℝ) * #(Y G S) ≤ ∑ c ∈ Y G S, (correctCount S c : ℝ) := by
    calc (2 : ℝ) * #(Y G S) = ∑ _c ∈ Y G S, (2 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ c ∈ Y G S, (correctCount S c : ℝ) :=
          Finset.sum_le_sum fun c hc ↦ by
            exact_mod_cast two_le_correctCount_of_mem_Y hS hc
  have hrY : r * #(Y G S) ≤ 2 * #(Y G S) :=
    mul_le_mul_of_nonneg_right hlt.le (Nat.cast_nonneg _)
  rw [← hpart, mul_add] at hexp
  have hWA : W ≤ r * A := by linarith
  exact (div_le_iff₀ hA_pos).mpr hWA

end AuxiliaryBipartiteGraph

section BipartiteDoubleCounting

variable {V : Type*} [Fintype V]

/-- **Double counting across `X₁`**:
`#(auxGraph G S).edgeFinset = ∑ c ∈ X1 G S, (auxGraph G S).degree c`. -/
theorem card_edgeFinset_auxGraph_eq_sum_X1 (G : SimpleGraph V) {k : ℕ}
    (S : G.HatStrategy (Fin k)) [DecidableRel (auxGraph G S).Adj]
    [Fintype (auxGraph G S).edgeSet] :
    #(auxGraph G S).edgeFinset = ∑ c ∈ X1 G S, (auxGraph G S).degree c := by
  classical
  let X1c : Finset (G.Coloring (Fin k)) := Finset.univ.filter fun c ↦ c ∉ X1 G S
  let E := ((X1 G S) ×ˢ X1c).filter fun p : G.Coloring (Fin k) × G.Coloring (Fin k) ↦
    (auxGraph G S).Adj p.1 p.2
  have hequiv : E ≃ (auxGraph G S).edgeFinset :=
    { toFun := fun p ↦
        ⟨s(p.1.1, p.1.2), by
          have hp := (Finset.mem_filter.mp p.2).2
          simpa using hp⟩
      invFun := fun e ↦
        let p : G.Coloring (Fin k) × G.Coloring (Fin k) :=
          Classical.choose (show ∃ p ∈ E, s(p.1, p.2) = e.1 by
            rcases e with ⟨e_val, he⟩
            rw [SimpleGraph.mem_edgeFinset] at he
            induction e_val using Sym2.ind with | _ a b =>
            have hadj : (auxGraph G S).Adj a b := by simpa using he
            rcases mem_X1_xor_of_auxGraph_adj hadj with ⟨ha, hb⟩ | ⟨hb, ha⟩
            · refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ?_⟩, hadj⟩, rfl⟩
              simpa [X1c] using hb
            · refine ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ?_⟩, hadj.symm⟩,
                Sym2.eq_swap⟩
              simpa [X1c] using ha)
        ⟨p, (Classical.choose_spec (show ∃ p ∈ E, s(p.1, p.2) = e.1 by
          rcases e with ⟨e_val, he⟩
          rw [SimpleGraph.mem_edgeFinset] at he
          induction e_val using Sym2.ind with | _ a b =>
          have hadj : (auxGraph G S).Adj a b := by simpa using he
          rcases mem_X1_xor_of_auxGraph_adj hadj with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ?_⟩, hadj⟩, rfl⟩
            simpa [X1c] using hb
          · refine ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ?_⟩, hadj.symm⟩,
              Sym2.eq_swap⟩
            simpa [X1c] using ha)).1⟩
      left_inv := fun ⟨p, hp⟩ ↦ by
        dsimp only
        have hspec := Classical.choose_spec (show ∃ q ∈ E, s(q.1, q.2) = s(p.1, p.2) from
          ⟨p, hp, rfl⟩)
        set q := Classical.choose (show ∃ q ∈ E, s(q.1, q.2) = s(p.1, p.2) from ⟨p, hp, rfl⟩)
        have hqE : q ∈ E := hspec.1
        have hsym : s(q.1, q.2) = s(p.1, p.2) := hspec.2
        have hq_left : q.1 ∈ X1 G S := (Finset.mem_product.mp (Finset.mem_filter.mp hqE).1).1
        have hq_right : q.2 ∉ X1 G S :=
          (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hqE).1).2).2
        have hp_left : p.1 ∈ X1 G S := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        have hp_right : p.2 ∉ X1 G S :=
          (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).2
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Subtype.ext (Prod.ext h1 h2)
        · exact absurd (h1 ▸ hq_left) hp_right
      right_inv := fun e ↦ by
        dsimp only
        have hspec := Classical.choose_spec (show ∃ p ∈ E, s(p.1, p.2) = e.1 by
          rcases e with ⟨e_val, he⟩
          rw [SimpleGraph.mem_edgeFinset] at he
          induction e_val using Sym2.ind with | _ a b =>
          have hadj : (auxGraph G S).Adj a b := by simpa using he
          rcases mem_X1_xor_of_auxGraph_adj hadj with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ?_⟩, hadj⟩, rfl⟩
            simpa [X1c] using hb
          · refine ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ?_⟩, hadj.symm⟩,
              Sym2.eq_swap⟩
            simpa [X1c] using ha)
        exact Subtype.ext hspec.2 }
  have hE_card : #E = Fintype.card (auxGraph G S).edgeFinset := by
    rw [← Fintype.card_coe E]
    exact Fintype.card_congr hequiv
  rw [Fintype.card_coe] at hE_card
  rw [← hE_card]
  have hsum : #E = ∑ c ∈ X1 G S, #{c' ∈ X1c | (auxGraph G S).Adj c c'} := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun p : G.Coloring (Fin k) × G.Coloring (Fin k) ↦ p.1)
      (s := E) (t := X1 G S) fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun c' hc' ↦ ?_)
    · simp only [Finset.mem_filter, E, Finset.mem_product] at hp
      exact Finset.mem_filter.mpr ⟨hp.1.1.2, hp.2 ▸ hp.1.2⟩
    · simp only [Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) heq
    · simp only [Finset.mem_filter] at hc'
      exact ⟨(c, c'), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc, hc'.1⟩, hc'.2⟩, rfl⟩, rfl⟩
  rw [hsum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [← (auxGraph G S).card_neighborFinset_eq_degree c]
  congr 1
  ext c'
  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, X1c, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hmem ↦ not_auxGraph_adj_of_mem_X1 hc hmem h, h⟩⟩

/-- **Double counting across `C \ X₁`**:
`#(auxGraph G S).edgeFinset = ∑ c' ∈ Finset.univ.filter (· ∉ X1 G S), (auxGraph G S).degree c'`. -/
theorem card_edgeFinset_auxGraph_eq_sum_not_X1 (G : SimpleGraph V) {k : ℕ}
    (S : G.HatStrategy (Fin k)) [DecidableRel (auxGraph G S).Adj]
    [Fintype (auxGraph G S).edgeSet] :
    #(auxGraph G S).edgeFinset =
      ∑ c' ∈ Finset.univ.filter (fun c ↦ c ∉ X1 G S), (auxGraph G S).degree c' := by
  classical
  rw [card_edgeFinset_auxGraph_eq_sum_X1]
  let X1c : Finset (G.Coloring (Fin k)) := Finset.univ.filter fun c ↦ c ∉ X1 G S
  have hswap :
      ∑ c ∈ X1 G S, #{c' ∈ X1c | (auxGraph G S).Adj c c'} =
        ∑ c' ∈ X1c, #{c ∈ X1 G S | (auxGraph G S).Adj c c'} := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hL : ∑ c ∈ X1 G S, (auxGraph G S).degree c =
      ∑ c ∈ X1 G S, #{c' ∈ X1c | (auxGraph G S).Adj c c'} := by
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [← (auxGraph G S).card_neighborFinset_eq_degree c]
    congr 1; ext c'
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, X1c, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨fun hc' ↦ not_auxGraph_adj_of_mem_X1 hc hc' h, h⟩, fun h ↦ h.2⟩
  have hR : ∑ c' ∈ X1c, (auxGraph G S).degree c' =
      ∑ c' ∈ X1c, #{c ∈ X1 G S | (auxGraph G S).Adj c c'} := by
    refine Finset.sum_congr rfl fun c' hc' ↦ ?_
    have hc'not : c' ∉ X1 G S := (Finset.mem_filter.mp hc').2
    rw [← (auxGraph G S).card_neighborFinset_eq_degree c']
    congr 1; ext c
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    refine ⟨fun h ↦ ⟨?_, h.symm⟩, fun h ↦ h.2.symm⟩
    rcases mem_X1_xor_of_auxGraph_adj h with ⟨hc', _⟩ | ⟨hc, _⟩
    · exact absurd hc' hc'not
    · exact hc
  exact hL.trans (hswap.trans hR.symm)

/-- **Double counting across `X₂, …, Xₙ`**: under a proper winning strategy, the edges of `H`
equal the degree sum over `⋃ i ∈ Icc 2 n, X G S i`. -/
theorem card_edgeFinset_auxGraph_eq_sum_X {G : SimpleGraph V} {k : ℕ}
    {S : G.HatStrategy (Fin k)} [DecidableRel (auxGraph G S).Adj]
    [Fintype (auxGraph G S).edgeSet] (hS : S.IsProperWinning) :
    #(auxGraph G S).edgeFinset =
      ∑ i ∈ Finset.Icc 2 (Fintype.card V), ∑ c' ∈ X G S i, (auxGraph G S).degree c' := by
  classical
  rw [card_edgeFinset_auxGraph_eq_sum_not_X1 G S]
  let X1c := Finset.univ.filter fun c : G.Coloring (Fin k) ↦ c ∉ X1 G S
  let U := (Finset.Icc 2 (Fintype.card V)).biUnion (X G S)
  have hU_sub : U ⊆ X1c := by
    intro c' hc'
    rcases Finset.mem_biUnion.mp hc' with ⟨i, hi, hci⟩
    have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
    have hrc : correctCount S c' = i := ((mem_X_of_two_le hi2).mp hci).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ c', fun h1 ↦ by
      rw [mem_X1_iff] at h1; omega⟩
  have hzero : ∀ c' ∈ X1c, c' ∉ U → (auxGraph G S).degree c' = 0 := by
    intro c' hc'X hc'U
    by_contra hdeg
    have hc'not : c' ∉ X1 G S := (Finset.mem_filter.mp hc'X).2
    have h1 : 1 ≤ correctCount S c' := one_le_correctCount_of_isProperWinning hS c'
    have hne1 : correctCount S c' ≠ 1 := fun heq ↦ hc'not (mem_X1_iff.mpr heq)
    have hi2 : 2 ≤ correctCount S c' := by omega
    have hle : correctCount S c' ≤ Fintype.card V := correctCount_le_card S c'
    exact hc'U (Finset.mem_biUnion.mpr ⟨correctCount S c', Finset.mem_Icc.mpr ⟨hi2, hle⟩,
      (mem_X_of_two_le hi2).mpr ⟨rfl, hdeg⟩⟩)
  have hsplit : ∑ c' ∈ X1c, (auxGraph G S).degree c' = ∑ c' ∈ U, (auxGraph G S).degree c' := by
    rw [← Finset.sum_sdiff hU_sub]
    have hzero_sum : ∑ c' ∈ X1c \ U, (auxGraph G S).degree c' = 0 :=
      Finset.sum_eq_zero fun c' hc' ↦ hzero c' (Finset.mem_sdiff.mp hc').1
        (Finset.mem_sdiff.mp hc').2
    omega
  rw [hsplit, Finset.sum_biUnion]
  intro i _ j _ hij
  exact disjoint_X hij

omit [Fintype V] in
private lemma eval_eq_of_eqOn_ne {G : SimpleGraph V} {k : ℕ} (S : G.HatStrategy (Fin k))
    {c c' : V → Fin k} {u v : V} (hne : v ≠ u) (hneg : ¬ G.Adj u v)
    (heq : ∀ w : V, w ≠ u → c w = c' w) :
    S.eval c v = S.eval c' v ∧ c v = c' v := by
  refine ⟨S.eval_eq_of_eqOn_neighborSet fun w hadj ↦ heq w fun hwu ↦ ?_, heq v hne⟩
  rw [hwu] at hadj
  exact hneg hadj.symm

private lemma auxDirAdj_witness_spec {G : SimpleGraph V} {k : ℕ} {S : G.HatStrategy (Fin k)}
    {c c' : G.Coloring (Fin k)} (hadj : auxDirAdj G S c c') :
    ∃ u : V, (∀ v : V, S.eval c v = c v → u ≠ v ∧ ¬ G.Adj u v) ∧
      (∀ w : V, w ≠ u → c w = c' w) ∧ S.eval c' u = c' u ∧ c u ≠ c' u := by
  classical
  obtain ⟨hc1, _, u, hp1, hp2, hp3⟩ := hadj
  refine ⟨u, hp1, hp2, hp3, fun heq ↦ ?_⟩
  have heval : S.eval c u = S.eval c' u :=
    S.eval_eq_of_eqOn_neighborSet fun w hwu ↦ hp2 w (G.ne_of_adj hwu).symm
  have hcu : S.eval c u = c u := heval.trans (hp3.trans heq.symm)
  have hpos : 0 < #(Finset.univ.filter fun v : V ↦ S.eval c v = c v) := by
    rw [← correctCount_def, mem_X1_iff.mp hc1]
    exact zero_lt_one
  obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp hpos
  have hv : S.eval c v = c v := (Finset.mem_filter.mp hv_mem).2
  have huv : u = v := by
    by_contra hne
    have hcard : correctCount S c = 1 := mem_X1_iff.mp hc1
    have h2 : 2 ≤ #{u, v} := by rw [Finset.card_pair hne]
    have hsub : #{u, v} ≤ correctCount S c := by
      rw [correctCount_def]
      refine Finset.card_le_card fun x hx ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [hcu, hv]
    omega
  exact (hp1 v hv).1 huv

private lemma exists_witness_of_neighbor {G : SimpleGraph V} {k : ℕ} {S : G.HatStrategy (Fin k)}
    {c c' : G.Coloring (Fin k)} (hc'not : c' ∉ X1 G S) (hadj : (auxGraph G S).Adj c' c) :
    ∃ u : V, u ∈ Finset.univ.filter (fun x ↦ S.eval c' x = c' x) ∧
      (∀ w : V, w ≠ u → c w = c' w) ∧ c u ≠ c' u ∧ c ∈ X1 G S := by
  have hadj' : auxDirAdj G S c c' := by
    rcases hadj with h | h
    · exact absurd h.1 hc'not
    · exact h
  obtain ⟨u, _, hp2, hp3, hne⟩ := auxDirAdj_witness_spec hadj'
  exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hp3⟩, hp2, hne, hadj'.1⟩

private lemma not_mem_fiber_of_isolated_other {G : SimpleGraph V} {k : ℕ}
    {S : G.HatStrategy (Fin k)} (hS : S.IsProperWinning) (hk : 2 ≤ k)
    {c c' : G.Coloring (Fin k)} (hc1 : c ∈ X1 G S) {u v : V} (huv : u ≠ v)
    (hiso : ∀ w : V, ¬ G.Adj u w) (heval_u : S.eval c' u = c' u)
    (hp2 : ∀ w : V, w ≠ v → c w = c' w) : False := by
  classical
  have ⟨heval, hcu_eq⟩ := eval_eq_of_eqOn_ne S huv (fun h ↦ hiso v h.symm) hp2
  have hwin_u : S.eval c u = c u := heval.trans (heval_u.trans hcu_eq.symm)
  have hother : ∀ w : V, w ≠ u → S.eval c w ≠ c w := fun w hwu hw ↦ by
    have hcard : correctCount S c = 1 := mem_X1_iff.mp hc1
    have h2 : 2 ≤ #{w, u} := by rw [Finset.card_pair hwu]
    have hsub : #{w, u} ≤ correctCount S c := by
      rw [correctCount_def]
      refine Finset.card_le_card fun x hx ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [hw, hwin_u]
    omega
  have hex : ∃ b : Fin k, b ≠ S.eval c u := by
    by_cases h0 : (⟨0, by omega⟩ : Fin k) = S.eval c u
    · refine ⟨⟨1, hk⟩, fun heq ↦ ?_⟩
      have hval := congrArg Fin.val (heq.trans h0.symm)
      dsimp at hval; omega
    · exact ⟨⟨0, by omega⟩, h0⟩
  obtain ⟨b, hb⟩ := hex
  let c'' : G.Coloring (Fin k) :=
    SimpleGraph.Coloring.mk (fun x ↦ if x = u then b else c x) fun {x y} hxy ↦ by
      by_cases hx : x = u
      · exact False.elim (hiso y (hx ▸ hxy))
      · by_cases hy : y = u
        · exact False.elim (hiso x (hy ▸ hxy.symm))
        · simp only [hx, hy, ↓reduceIte]; exact c.valid hxy
  obtain ⟨w, hw⟩ := hS c''
  have heval'' : S.eval c'' w = S.eval c w :=
    S.eval_eq_of_eqOn_neighborSet fun y hy ↦ by
      have hyu : y ≠ u := fun heq ↦ hiso w (heq ▸ hy.symm)
      change (if y = u then b else c y) = c y
      simp [hyu]
  by_cases hwu : w = u
  · subst hwu
    have hc''w : c'' w = b := by change (if w = w then b else c w) = b; simp
    exact hb (hc''w.symm.trans (hw.symm.trans heval''))
  · have hc''w : c'' w = c w := by change (if w = u then b else c w) = c w; simp [hwu]
    exact hother w hwu (heval''.symm.trans (hw.trans hc''w))

private lemma fin2_eq_of_ne_ne : ∀ x y z : Fin 2, x ≠ z → y ≠ z → x = y := by
  decide

private lemma degree_auxGraph_le_small_k {G : SimpleGraph V} {k : ℕ}
    {S : G.HatStrategy (Fin k)} [DecidableRel (auxGraph G S).Adj]
    (hS : S.IsProperWinning) (havoid : S.AvoidsNeighbors) (hk : k ≤ 2) {i : ℕ}
    (hi : 2 ≤ i) {c' : G.Coloring (Fin k)} (hc' : c' ∈ X G S i) : False := by
  classical
  have hdeg : (auxGraph G S).degree c' ≠ 0 := ((mem_X_of_two_le hi).mp hc').2
  have hneV : Nonempty V := hS.nonempty
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · have hk0' : k = 0 := by omega
    subst hk0'
    exact Fin.elim0 (c' (Classical.arbitrary V))
  · by_cases hV1 : Fintype.card V ≤ 1
    · have hrc : correctCount S c' = i := ((mem_X_of_two_le hi).mp hc').1
      have hle := correctCount_le_card S c'
      omega
    · have hX1_empty : X1 G S = ∅ := Finset.eq_empty_of_forall_notMem fun c hc1 ↦ by
        rw [mem_X1_iff, correctCount_def] at hc1
        have hall : (Finset.univ.filter fun u : V ↦ S.eval c u = c u) = Finset.univ :=
          Finset.filter_eq_self.mpr fun u _ ↦ Subsingleton.elim _ _
        rw [hall, Finset.card_univ] at hc1
        omega
      have hdeg0 : (auxGraph G S).degree c' = 0 := by
        rw [← (auxGraph G S).card_neighborFinset_eq_degree c', Finset.card_eq_zero]
        refine Finset.eq_empty_of_forall_notMem fun c hc ↦ ?_
        have hc'not : c' ∉ X1 G S := fun h ↦ by simp [hX1_empty] at h
        obtain ⟨_, _, _, _, hc1⟩ := exists_witness_of_neighbor hc'not
          (((auxGraph G S).mem_neighborFinset c' c).mp hc)
        simp [hX1_empty] at hc1
      exact hdeg hdeg0
  · have hk_eq : k = 2 := by omega
    subst hk_eq
    by_cases hedge : ∃ a b : V, G.Adj a b
    · obtain ⟨a, b, hadj⟩ := hedge
      have hab : a ≠ b := G.ne_of_adj hadj
      have hX1_empty : X1 G S = ∅ := Finset.eq_empty_of_forall_notMem fun c hc1 ↦ by
        have ha : S.eval c a = c a :=
          fin2_eq_of_ne_ne _ _ _ (havoid c a ⟨b, hadj⟩) (c.valid hadj)
        have hb : S.eval c b = c b :=
          fin2_eq_of_ne_ne _ _ _ (havoid c b ⟨a, hadj.symm⟩) (c.valid hadj.symm)
        have hcard : correctCount S c = 1 := mem_X1_iff.mp hc1
        have h2 : 2 ≤ #{a, b} := by rw [Finset.card_pair hab]
        have hsub : #{a, b} ≤ correctCount S c := by
          rw [correctCount_def]
          refine Finset.card_le_card fun x hx ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [ha, hb]
        omega
      have hdeg0 : (auxGraph G S).degree c' = 0 := by
        rw [← (auxGraph G S).card_neighborFinset_eq_degree c', Finset.card_eq_zero]
        refine Finset.eq_empty_of_forall_notMem fun c hc ↦ ?_
        have hc'not : c' ∉ X1 G S := fun h ↦ by simp [hX1_empty] at h
        obtain ⟨_, _, _, _, hc1⟩ := exists_witness_of_neighbor hc'not
          (((auxGraph G S).mem_neighborFinset c' c).mp hc)
        simp [hX1_empty] at hc1
      exact hdeg hdeg0
    · push Not at hedge
      have hbot : G = ⊥ := by ext x y; exact ⟨fun h ↦ absurd h (hedge x y), False.elim⟩
      have hwin2 : G.HasProperWinningStrategy 2 := ⟨by decide, S, hS⟩
      have hle2 : 2 ≤ G.properHatGuessingNumber :=
        (SimpleGraph.hasProperWinningStrategy_iff_pos_le.mp hwin2).2
      rw [hbot, SimpleGraph.properHatGuessingNumber_bot] at hle2
      omega

/-- **Right-side degree upper bound in `H`**: for any `c' ∈ Xᵢ` with `i ≥ 2`, if `S` is
proper winning and either `2 < k` or `S.AvoidsNeighbors`, then
`(auxGraph G S).degree c' ≤ i * (k - 2)`. -/
theorem degree_auxGraph_le_of_mem_X {G : SimpleGraph V} {k : ℕ} {S : G.HatStrategy (Fin k)}
    [DecidableRel (auxGraph G S).Adj] (hS : S.IsProperWinning)
    (hk : 2 < k ∨ S.AvoidsNeighbors) {i : ℕ} (hi : 2 ≤ i) {c' : G.Coloring (Fin k)}
    (hc' : c' ∈ X G S i) :
    (auxGraph G S).degree c' ≤ i * (k - 2) := by
  classical
  by_cases hk2 : k ≤ 2
  · rcases hk with hlt | havoid
    · omega
    · exact (degree_auxGraph_le_small_k hS havoid hk2 hi hc').elim
  · have hk_gt : 2 < k := by omega
    have hc'_spec := (mem_X_of_two_le hi).mp hc'
    have hc'not : c' ∉ X1 G S := by
      rw [mem_X1_iff]; omega
    let W' : Finset V := Finset.univ.filter fun u ↦ S.eval c' u = c' u
    have hW'_card : #W' = i := hc'_spec.1
    let fiber : V → Finset (G.Coloring (Fin k)) := fun u ↦
      ((auxGraph G S).neighborFinset c').filter fun c ↦ c u ≠ c' u
    have hcover : (auxGraph G S).neighborFinset c' ⊆ W'.biUnion fiber := by
      intro c hc
      obtain ⟨u, huW, _, hne, _⟩ :=
        exists_witness_of_neighbor hc'not (((auxGraph G S).mem_neighborFinset c' c).mp hc)
      exact Finset.mem_biUnion.mpr ⟨u, huW, Finset.mem_filter.mpr ⟨hc, hne⟩⟩
    have hfiber_agree : ∀ {u : V} {c : G.Coloring (Fin k)}, c ∈ fiber u →
        (∀ w : V, w ≠ u → c w = c' w) ∧ c ∈ X1 G S := by
      intro u c hcf
      have hmem := Finset.mem_filter.mp hcf
      obtain ⟨u₀, _, hp2, _, hc1⟩ :=
        exists_witness_of_neighbor hc'not (((auxGraph G S).mem_neighborFinset c' c).mp hmem.1)
      have hu_eq : u = u₀ := by
        by_contra hne
        exact hmem.2 (hp2 u hne)
      rw [hu_eq]
      exact ⟨hp2, hc1⟩
    have hfiber_le_sub_one : ∀ u : V, #(fiber u) ≤ k - 1 := fun u ↦ by
      have hinj : Set.InjOn (fun c : G.Coloring (Fin k) ↦ c u) (fiber u) := by
        intro c₁ hc₁ c₂ hc₂ heq
        have h1 := (hfiber_agree hc₁).1
        have h2 := (hfiber_agree hc₂).1
        refine DFunLike.ext _ _ fun w ↦ ?_
        by_cases hwu : w = u
        · subst hwu; exact heq
        · exact (h1 w hwu).trans (h2 w hwu).symm
      have himg : (fiber u).image (fun c : G.Coloring (Fin k) ↦ c u) ⊆
          (Finset.univ : Finset (Fin k)).erase (c' u) := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨c, hcf, rfl⟩
        exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hcf).2, Finset.mem_univ _⟩
      calc #(fiber u) = #((fiber u).image fun c : G.Coloring (Fin k) ↦ c u) :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ #((Finset.univ : Finset (Fin k)).erase (c' u)) := Finset.card_le_card himg
        _ = k - 1 := by simp [Finset.card_erase_of_mem]
    have hfiber_noniso : ∀ u : V, (∃ w : V, G.Adj u w) → #(fiber u) ≤ k - 2 := by
      intro u ⟨w, hadj⟩
      have hinj : Set.InjOn (fun c : G.Coloring (Fin k) ↦ c u) (fiber u) := by
        intro c₁ hc₁ c₂ hc₂ heq
        have h1 := (hfiber_agree hc₁).1
        have h2 := (hfiber_agree hc₂).1
        refine DFunLike.ext _ _ fun x ↦ ?_
        by_cases hxu : x = u
        · subst hxu; exact heq
        · exact (h1 x hxu).trans (h2 x hxu).symm
      have hwu : w ≠ u := (G.ne_of_adj hadj).symm
      have himg : (fiber u).image (fun c : G.Coloring (Fin k) ↦ c u) ⊆
          ((Finset.univ : Finset (Fin k)).erase (c' u)).erase (c' w) := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨c, hcf, rfl⟩
        have hc_agree := (hfiber_agree hcf).1
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hcf).2,
          Finset.mem_univ _⟩⟩
        rw [← hc_agree w hwu]
        exact c.valid hadj
      have hcw_mem : c' w ∈ (Finset.univ : Finset (Fin k)).erase (c' u) :=
        Finset.mem_erase.mpr ⟨(c'.valid hadj).symm, Finset.mem_univ _⟩
      calc #(fiber u) = #((fiber u).image fun c : G.Coloring (Fin k) ↦ c u) :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ #(((Finset.univ : Finset (Fin k)).erase (c' u)).erase (c' w)) :=
            Finset.card_le_card himg
        _ = #((Finset.univ : Finset (Fin k)).erase (c' u)) - 1 :=
            Finset.card_erase_of_mem hcw_mem
        _ = k - 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            omega
    have hdeg_sum : (auxGraph G S).degree c' ≤ ∑ u ∈ W', #(fiber u) := by
      rw [← (auxGraph G S).card_neighborFinset_eq_degree c']
      exact (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    by_cases hiso_ex : ∃ u ∈ W', ∀ w : V, ¬ G.Adj u w
    · obtain ⟨u, huW, hiso⟩ := hiso_ex
      by_cases hi3 : 3 ≤ i
      · have hfiber_iso_empty : ∀ x ∈ W', (∀ w : V, ¬ G.Adj x w) → fiber x = ∅ := by
          intro x hxW hxiso
          refine Finset.eq_empty_of_forall_notMem fun c hcf ↦ ?_
          have ⟨hagree, hc1⟩ := hfiber_agree hcf
          have hsub : W'.erase x ⊆ Finset.univ.filter fun y ↦ S.eval c y = c y := by
            intro y hy
            have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
            have hyW : S.eval c' y = c' y := (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2
            have ⟨heval, hyeq⟩ := eval_eq_of_eqOn_ne S hyx (fun h ↦ hxiso y h) hagree
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, heval.trans (hyW.trans hyeq.symm)⟩
          have hcard_erase : #(W'.erase x) = i - 1 := by
            rw [Finset.card_erase_of_mem hxW, hW'_card]
          have hcard_c : 2 ≤ correctCount S c := by
            have := Finset.card_le_card hsub
            rw [correctCount_def, hcard_erase] at *
            omega
          have h1 := mem_X1_iff.mp hc1
          omega
        calc (auxGraph G S).degree c'
            ≤ ∑ x ∈ W', #(fiber x) := hdeg_sum
          _ ≤ ∑ _x ∈ W', (k - 2) := Finset.sum_le_sum fun x hx ↦ by
              by_cases hex : ∃ w : V, G.Adj x w
              · exact hfiber_noniso x hex
              · push Not at hex
                simp [hfiber_iso_empty x hx hex]
          _ = i * (k - 2) := by rw [Finset.sum_const, hW'_card, smul_eq_mul]
      · have hi2 : i = 2 := by omega
        have hW'_erase : #(W'.erase u) = 1 := by
          rw [Finset.card_erase_of_mem huW, hW'_card, hi2]
        obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hW'_erase
        have hv_mem : v ∈ W'.erase u := hv_eq ▸ Finset.mem_singleton_self v
        have hvu : v ≠ u := (Finset.mem_erase.mp hv_mem).1
        have hfv : fiber v = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun c hcf ↦ ?_
          have ⟨hagree, hc1⟩ := hfiber_agree hcf
          have heval_u : S.eval c' u = c' u := (Finset.mem_filter.mp huW).2
          exact not_mem_fiber_of_isolated_other hS (by omega) hc1 hvu.symm hiso heval_u hagree
        have hW'_eq : W' = insert u {v} := by
          rw [← hv_eq, Finset.insert_erase huW]
        calc (auxGraph G S).degree c'
            ≤ ∑ x ∈ W', #(fiber x) := hdeg_sum
          _ = #(fiber u) + #(fiber v) := by
              rw [hW'_eq, Finset.sum_pair hvu.symm]
          _ ≤ (k - 1) + 0 := Nat.add_le_add (hfiber_le_sub_one u) (by simp [hfv])
          _ ≤ 2 * (k - 2) := by omega
          _ = i * (k - 2) := by rw [hi2]
    · push Not at hiso_ex
      calc (auxGraph G S).degree c'
          ≤ ∑ x ∈ W', #(fiber x) := hdeg_sum
        _ ≤ ∑ _x ∈ W', (k - 2) := Finset.sum_le_sum fun x hx ↦ hfiber_noniso x (hiso_ex x hx)
        _ = i * (k - 2) := by rw [Finset.sum_const, hW'_card, smul_eq_mul]

/-- **Left-side degree lower bound in `H`**: under neighbor-avoiding normalization, every
`c ∈ X₁` satisfies `(auxGraph G S).degree c ≥ Fintype.card V - 1 - G.maxDegree`. -/
theorem card_sub_one_sub_maxDegree_le_degree_auxGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {S : G.HatStrategy (Fin k)} [DecidableRel (auxGraph G S).Adj]
    (havoid : S.AvoidsNeighbors) {c : G.Coloring (Fin k)} (hc : c ∈ X1 G S) :
    Fintype.card V - 1 - G.maxDegree ≤ (auxGraph G S).degree c := by
  classical
  have hrc1 : correctCount S c = 1 := mem_X1_iff.mp hc
  have hpos : 0 < #(Finset.univ.filter fun x : V ↦ S.eval c x = c x) := by
    rw [← correctCount_def, hrc1]
    exact zero_lt_one
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  have hwin_v : S.eval c v = c v := (Finset.mem_filter.mp hv).2
  have hv_uniq : ∀ x : V, S.eval c x = c x → x = v := fun x hx ↦ by
    by_contra hne
    have h2 : 2 ≤ #{x, v} := by rw [Finset.card_pair hne]
    have hsub : #{x, v} ≤ correctCount S c := by
      rw [correctCount_def]
      refine Finset.card_le_card fun y hy ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> simp [hx, hwin_v]
    omega
  let T : Finset V := Finset.univ \ insert v (G.neighborFinset v)
  have hT_prop : ∀ u ∈ T, u ≠ v ∧ ¬ G.Adj u v := fun u hu ↦ by
    have hnot : u ∉ insert v (G.neighborFinset v) := (Finset.mem_sdiff.mp hu).2
    rw [Finset.mem_insert, G.mem_neighborFinset] at hnot
    push Not at hnot
    exact ⟨hnot.1, fun hadj ↦ hnot.2 hadj.symm⟩
  let colMap : ∀ u ∈ T, G.Coloring (Fin k) := fun u _ ↦
    SimpleGraph.Coloring.mk (fun x ↦ if x = u then S.eval c u else c x) fun {x y} hxy ↦ by
      by_cases hx : x = u <;> by_cases hy : y = u
      · rw [hx, hy] at hxy; exact (G.loopless.irrefl u hxy).elim
      · simp only [hx, hy, ↓reduceIte]
        exact havoid c u ⟨y, hx ▸ hxy⟩
      · simp only [hx, hy, ↓reduceIte]
        exact (havoid c u ⟨x, hy ▸ hxy.symm⟩).symm
      · simp only [hx, hy, ↓reduceIte]
        exact c.valid hxy
  have hcol_adj : ∀ u (hu : u ∈ T), colMap u hu ∈ (auxGraph G S).neighborFinset c := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset, auxGraph_adj_of_mem_X1 hc]
    obtain ⟨huv, hneg⟩ := hT_prop u hu
    have hagree : ∀ w : V, w ≠ u → c w = colMap u hu w := fun w hwu ↦ by
      change c w = if w = u then S.eval c u else c w
      simp [hwu]
    have heval_u : S.eval (colMap u hu) u = S.eval c u :=
      S.eval_eq_of_eqOn_neighborSet fun w hw ↦ (hagree w (G.ne_of_adj hw).symm).symm
    have hwin_u' : S.eval (colMap u hu) u = colMap u hu u := by
      rw [heval_u]
      change S.eval c u = if u = u then S.eval c u else c u
      simp
    have ⟨heval_v, hv_eq⟩ := eval_eq_of_eqOn_ne S huv.symm hneg hagree
    have hwin_v' : S.eval (colMap u hu) v = colMap u hu v :=
      heval_v.symm.trans (hwin_v.trans hv_eq)
    have h2 : 2 ≤ correctCount S (colMap u hu) := by
      have hcard2 : 2 ≤ #{u, v} := by rw [Finset.card_pair huv]
      rw [correctCount_def]
      refine hcard2.trans (Finset.card_le_card fun x hx ↦ ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [hwin_u', hwin_v']
    have hnotX1 : colMap u hu ∉ X1 G S := fun h1 ↦ by
      rw [mem_X1_iff] at h1; omega
    refine ⟨hc, hnotX1, u, fun x hx ↦ ?_, hagree, hwin_u'⟩
    rw [hv_uniq x hx]
    exact ⟨huv, hneg⟩
  have hcard_le : #T ≤ (auxGraph G S).degree c := by
    rw [← (auxGraph G S).card_neighborFinset_eq_degree c]
    refine Finset.card_le_card_of_injOn (fun u ↦
      if hu : u ∈ T then colMap u hu else c) (fun u hu ↦ ?_)
      (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_)
    · dsimp only
      split_ifs with hu'
      · exact hcol_adj u hu'
      · exact absurd hu hu'
    · have hu₁' : u₁ ∈ T := hu₁
      have hu₂' : u₂ ∈ T := hu₂
      simp only [hu₁', hu₂', ↓reduceDIte] at heq
      by_contra hne
      have h1 : colMap u₁ hu₁' u₁ = colMap u₂ hu₂' u₁ := DFunLike.congr_fun heq u₁
      have hleft : colMap u₁ hu₁' u₁ = S.eval c u₁ := by
        change (if u₁ = u₁ then S.eval c u₁ else c u₁) = S.eval c u₁
        simp
      have hright : colMap u₂ hu₂' u₁ = c u₁ := by
        change (if u₁ = u₂ then S.eval c u₂ else c u₁) = c u₁
        simp [hne]
      exact (hT_prop u₁ hu₁').1 (hv_uniq u₁ (hleft.symm.trans (h1.trans hright)))
  have hT_card : Fintype.card V - 1 - G.maxDegree ≤ #T := by
    have hsub : insert v (G.neighborFinset v) ⊆ Finset.univ := Finset.subset_univ _
    have hcs := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V)
      (insert v (G.neighborFinset v))
    rw [Finset.card_univ, Finset.inter_eq_right.mpr hsub,
      Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      G.card_neighborFinset_eq_degree v] at hcs
    have hdeg := G.degree_le_maxDegree v
    dsimp [T]
    omega
  exact hT_card.trans hcard_le

/-- **Edge-count bounds for `H`**: under a proper winning neighbor-avoiding strategy,
`(n - 1 - Δ)|X₁| ≤ e(H) ≤ ∑_{i=2}^n i(k - 2)|Xᵢ|` in `ℝ`. -/
theorem edgeFinset_auxGraph_bounds {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {S : G.HatStrategy (Fin k)} [DecidableRel (auxGraph G S).Adj]
    [Fintype (auxGraph G S).edgeSet] (hS : S.IsProperWinning) (havoid : S.AvoidsNeighbors) :
    ((Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ)) * (#(X1 G S) : ℝ) ≤
        (#(auxGraph G S).edgeFinset : ℝ) ∧
      (#(auxGraph G S).edgeFinset : ℝ) ≤
        ∑ i ∈ Finset.Icc 2 (Fintype.card V),
          (i : ℝ) * ((k : ℝ) - 2) * (#(X G S i) : ℝ) := by
  have hneV : Nonempty V := hS.nonempty
  have hV_pos : 0 < Fintype.card V := Fintype.card_pos
  have hmax_le : G.maxDegree ≤ Fintype.card V - 1 :=
    G.maxDegree_le_of_forall_degree_le _ fun v ↦ Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
  have hcast : ((Fintype.card V - 1 - G.maxDegree : ℕ) : ℝ) =
      (Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ) := by
    rw [Nat.cast_sub hmax_le, Nat.cast_sub hV_pos]
    norm_num
  refine ⟨?_, ?_⟩
  · have hnat : (Fintype.card V - 1 - G.maxDegree) * #(X1 G S) ≤
        #(auxGraph G S).edgeFinset := by
      rw [card_edgeFinset_auxGraph_eq_sum_X1]
      calc (Fintype.card V - 1 - G.maxDegree) * #(X1 G S)
          = ∑ _c ∈ X1 G S, (Fintype.card V - 1 - G.maxDegree) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ c ∈ X1 G S, (auxGraph G S).degree c :=
            Finset.sum_le_sum fun c hc ↦
              card_sub_one_sub_maxDegree_le_degree_auxGraph havoid hc
    rw [← hcast]
    exact_mod_cast hnat
  · by_cases hk2 : k ≤ 2
    · have hX_empty : ∀ i ∈ Finset.Icc 2 (Fintype.card V), X G S i = ∅ := fun i hi ↦
        Finset.eq_empty_of_forall_notMem fun c' hc' ↦
          degree_auxGraph_le_small_k hS havoid hk2 (Finset.mem_Icc.mp hi).1 hc'
      have he0 : #(auxGraph G S).edgeFinset = 0 := by
        rw [card_edgeFinset_auxGraph_eq_sum_X hS]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [hX_empty i hi]
        simp
      have hr0 : ∑ i ∈ Finset.Icc 2 (Fintype.card V),
          (i : ℝ) * ((k : ℝ) - 2) * (#(X G S i) : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [hX_empty i hi]
        simp
      rw [he0, hr0]
      norm_num
    · have hk_gt : 2 ≤ k := by omega
      have hcast_k : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
        rw [Nat.cast_sub hk_gt]
        norm_num
      have hnat : #(auxGraph G S).edgeFinset ≤
          ∑ i ∈ Finset.Icc 2 (Fintype.card V), i * (k - 2) * #(X G S i) := by
        rw [card_edgeFinset_auxGraph_eq_sum_X hS]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        calc ∑ c' ∈ X G S i, (auxGraph G S).degree c'
            ≤ ∑ _c' ∈ X G S i, i * (k - 2) := Finset.sum_le_sum fun c' hc' ↦
              degree_auxGraph_le_of_mem_X hS (Or.inr havoid) (Finset.mem_Icc.mp hi).1 hc'
          _ = i * (k - 2) * #(X G S i) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hreal : (#(auxGraph G S).edgeFinset : ℝ) ≤
          ∑ i ∈ Finset.Icc 2 (Fintype.card V), (i : ℝ) * ((k - 2 : ℕ) : ℝ) * (#(X G S i) : ℝ) := by
        exact_mod_cast hnat
      simpa only [hcast_k] using hreal

end BipartiteDoubleCounting

end Papers.arxiv_2610_04124
