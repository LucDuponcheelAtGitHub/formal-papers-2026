module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romina Yalovetzky, Martin J. A. Schuetz,
   Zichang He, Jiayu Shen, Yue Sun, Rudy Raymond, Shauna Sahay, Kishore Perla, Ruben S. Andrist,
   Grant Salton, Helmut G. Katzgraber, Roger Bongiovanni, Niraj Kumar, Rob Otter,
   "Quantum-Informed Portfolio Selection: An End-to-End Pipeline Validated on Trapped-Ion
   Hardware with Real Market Data", arXiv:2607.01037 (v2), https://arxiv.org/abs/2607.01037.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.SimplicialReduction
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2607_01037.FrozenNodes
public import Papers.arxiv_2607_01037.MarketGraph
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Errata Witnesses, Boundary Sharpness, and Figure 2 Verification

Concrete witnesses and explicit counterexamples for `arXiv:2607.01037` (v1) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Triangular prism `K_3 □ K_2` (`triangularPrismGraph`)**: a 3-regular irreducible simplicial
   kernel realized as the thresholded market correlation graph of a strictly positive-definite
   covariance matrix `I + (1 / 3) A` at threshold `λ = 1 / 6`. With a uniform-by-size sampling
   PMF (`triangularPrismPMF`), every hypothesis of Theorem 2 (`theo:prob_frozen`, Appendix D,
   lines 1012–1110) holds while both the uniform coefficient identity `P(E_{MIS-1} | MIS-1) = 1/ℍ`
   and the literal lower bounds (eq. (14) and the double-sum display) fail even in non-strict
   form (`1 < 5 / 3`).
2. **4-cycle `cycleGraph 4`**: an irreducible simplicial kernel with zero codimension-1 MIS
   overlap (`|M₁ ∩ M₂| + 2 ≤ α`), demonstrating both joint non-vacuity of the repaired theorem
   `theorem_prob_frozen_uniform_invHardness` and sharpness of `≥` over literal `>` (`1 = 1`).
3. **Figure 2 illustrative 8-node graph (`fig:algo_diagram`, Section III, lines 317–360)**:
   complete verification of Step 1 simplicial reduction (`[0]`), the 6-node irreducible kernel
   `fig2Kernel` (`indepNum = 3`, `D_MIS = 2`, `D_{MIS-1} = 8`, `|E_{MIS-1}| = 5 < 6`), Iteration 2
   simplicial reduction `[7, 5]` to `∅`, `α = 4`, optimal MIS `{0, 3, 5, 7}`, and local-search
   swap portfolios `{1, 3, 5, 7}` and `{0, 3, 6, 7}`.
-/

open scoped BigOperators NNReal ENNReal

public section

namespace Papers.arxiv_2607_01037

open Matrix SimpleGraph

/-! ### Shared Finite-Graph and Two-Tier PMF Helpers -/

private lemma inter_pair_card_le_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) {a b : V} (hab : G.Adj a b) :
    (I ∩ {a, b}).card ≤ 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hlt
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl
  · exact hxy rfl
  · exact hI (Finset.mem_coe.mpr hx.1) (Finset.mem_coe.mpr hy.1) hxy hab
  · exact hI (Finset.mem_coe.mpr hx.1) (Finset.mem_coe.mpr hy.1) hxy hab.symm
  · exact hxy rfl

private lemma misSubOneFinsets_eq_singletons {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hα : G.indepNum = 2) :
    misSubOneFinsets G = Finset.univ.image (fun v : V ↦ ({v} : Finset V)) := by
  ext I
  rw [mem_misSubOneFinsets, hα]
  simp only [Nat.reduceSub, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, hcard⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
    exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩
    refine ⟨fun x hx y hy hxy ↦ ?_, Finset.card_singleton v⟩
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact (hxy (hx.trans hy.symm)).elim

private lemma supportedOnIndepSets_two_tier {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (P : PMF (Finset V)) (w2 w1 : ℝ≥0∞)
    (hP : ∀ I : Finset V,
      P I = if I ∈ misFinsets G then w2 else if I ∈ misSubOneFinsets G then w1 else 0) :
    SupportedOnIndepSets G P := by
  rw [supportedOnIndepSets_iff]
  intro I hI
  rw [hP I] at hI
  by_cases hm : I ∈ misFinsets G
  · exact ((mem_misFinsets G).mp hm).isIndepSet
  · by_cases hs : I ∈ misSubOneFinsets G
    · exact ((mem_misSubOneFinsets G).mp hs).1
    · exfalso; simp [hm, hs] at hI

private lemma uniformOnCard_two_tier {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (P : PMF (Finset V)) (hα : G.indepNum = 2) (w2 w1 : ℝ≥0∞)
    (hP : ∀ I : Finset V,
      P I = if I ∈ misFinsets G then w2 else if I ∈ misSubOneFinsets G then w1 else 0) :
    ∀ k : ℕ, UniformOnCard G P k := by
  intro k
  rw [uniformOnCard_iff]
  intro I₁ hI₁ I₂ hI₂
  obtain ⟨hI₁ind, hI₁c⟩ := (mem_indepFinsetsOfCard G).mp hI₁
  obtain ⟨hI₂ind, hI₂c⟩ := (mem_indepFinsetsOfCard G).mp hI₂
  have hle1 : k ≤ 2 := hα ▸ hI₁c ▸ hI₁ind.card_le_indepNum
  rcases k with _ | _ | _ | k
  · have hm1 : I₁ ∉ misFinsets G := fun h ↦ by
      have := card_eq_indepNum_of_mem_misFinsets G h; omega
    have hm2 : I₂ ∉ misFinsets G := fun h ↦ by
      have := card_eq_indepNum_of_mem_misFinsets G h; omega
    have hs1 : I₁ ∉ misSubOneFinsets G := fun h ↦ by
      have := ((mem_misSubOneFinsets G).mp h).2; omega
    have hs2 : I₂ ∉ misSubOneFinsets G := fun h ↦ by
      have := ((mem_misSubOneFinsets G).mp h).2; omega
    simp [hP, hm1, hm2, hs1, hs2]
  · have hs1 : I₁ ∈ misSubOneFinsets G := (mem_misSubOneFinsets G).mpr ⟨hI₁ind, by omega⟩
    have hs2 : I₂ ∈ misSubOneFinsets G := (mem_misSubOneFinsets G).mpr ⟨hI₂ind, by omega⟩
    have hdisj := disjoint_misSubOneFinsets_misFinsets G (by omega)
    simp [hP, Finset.disjoint_left.mp hdisj hs1, Finset.disjoint_left.mp hdisj hs2, hs1, hs2]
  · have hm1 : I₁ ∈ misFinsets G :=
      (mem_misFinsets G).mpr ⟨hI₁ind, fun _ hT ↦ by have := hT.card_le_indepNum; omega⟩
    have hm2 : I₂ ∈ misFinsets G :=
      (mem_misFinsets G).mpr ⟨hI₂ind, fun _ hT ↦ by have := hT.card_le_indepNum; omega⟩
    simp [hP, hm1, hm2]
  · omega

private lemma frozenSamplingProb_eq_one_of_frozen {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {P : PMF (Finset V)} (hfroz : inSetFrozenNodes G = Finset.univ)
    (hempty : P ∅ = 0) :
    frozenSamplingProb P (uniformNodeFrozenProb G) = 1 := by
  rw [frozenSamplingProb_def]
  have hsum : ∑ I : Finset V, (P I).toReal * uniformNodeFrozenProb G I =
      ∑ I : Finset V, (P I).toReal := by
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    by_cases hI : I.Nonempty
    · have hvalid := (isValidFrozenDrawRule_iff G (uniformNodeFrozenProb G)).mp
        (isValidFrozenDrawRule_uniformNodeFrozenProb G)
      rw [hvalid.2 I hI (hfroz ▸ Finset.subset_univ I), mul_one]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hI, hempty, ENNReal.toReal_zero, zero_mul]
  rw [hsum, sum_pmf_toReal_eq_one]

/-! ### Part 1: Triangular Prism `K_3 □ K_2` and Theorem 2 Disproofs -/

/-- The triangular prism graph `K_3 □ K_2` on `Fin 6`, consisting of two triangles `{0, 1, 2}`
and `{3, 4, 5}` joined by the matching `0-3`, `1-4`, `2-5`. -/
def triangularPrismGraph : SimpleGraph (Fin 6) where
  Adj i j :=
    (i.val < 3 ∧ j.val < 3 ∧ i ≠ j) ∨
    (3 ≤ i.val ∧ 3 ≤ j.val ∧ i ≠ j) ∨
    (i.val + 3 = j.val ∨ j.val + 3 = i.val)
  symm := ⟨fun _ _ h ↦ by rcases h with h1 | h2 | h3 <;> tauto⟩
  loopless := ⟨fun i h ↦ by
    rcases h with ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | (h1 | h2)
    · exact hne rfl
    · exact hne rfl
    · omega
    · omega⟩

/-- Decidable adjacency instance for `triangularPrismGraph`. -/
instance instDecidableRelTriangularPrismGraphAdj :
    DecidableRel triangularPrismGraph.Adj := fun i j ↦
  inferInstanceAs (Decidable
    ((i.val < 3 ∧ j.val < 3 ∧ i ≠ j) ∨
     (3 ≤ i.val ∧ 3 ≤ j.val ∧ i ≠ j) ∨
     (i.val + 3 = j.val ∨ j.val + 3 = i.val)))

/-- Adjacency characterization for `triangularPrismGraph`. -/
@[simp]
theorem triangularPrismGraph_adj (i j : Fin 6) :
    triangularPrismGraph.Adj i j ↔
      (i.val < 3 ∧ j.val < 3 ∧ i ≠ j) ∨
      (3 ≤ i.val ∧ 3 ≤ j.val ∧ i ≠ j) ∨
      (i.val + 3 = j.val ∨ j.val + 3 = i.val) := by rfl

/-- `triangularPrismGraph` is 3-regular. -/
theorem triangularPrismGraph_regular : ∀ v : Fin 6, triangularPrismGraph.degree v = 3 := by
  intro v; fin_cases v <;> decide

/-- `triangularPrismGraph` is an irreducible simplicial kernel. -/
theorem triangularPrismGraph_isSimplicialKernel : triangularPrismGraph.IsSimplicialKernel := by
  rw [isSimplicialKernel_iff]
  intro v hv
  fin_cases v
  · exact absurd (hv (x := 1) (y := 3) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hv (x := 0) (y := 4) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hv (x := 0) (y := 5) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hv (x := 0) (y := 4) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hv (x := 1) (y := 3) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hv (x := 2) (y := 3) (by decide) (by decide) (by decide)) (by decide)

/-- Realization covariance matrix `I + (1 / 3) * A(triangularPrismGraph)`. -/
noncomputable def triangularPrismCov : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 else if triangularPrismGraph.Adj i j then 1 / 3 else 0

/-- Definitional expansion of `triangularPrismCov`. -/
theorem triangularPrismCov_def :
    triangularPrismCov =
      Matrix.of (fun i j ↦
        if i = j then (1 : ℝ) else if triangularPrismGraph.Adj i j then 1 / 3 else 0) := by
  rfl

/-- Entrywise evaluation of `triangularPrismCov`. -/
@[simp]
theorem triangularPrismCov_apply (i j : Fin 6) :
    triangularPrismCov i j =
      if i = j then 1 else if triangularPrismGraph.Adj i j then 1 / 3 else 0 := by
  rfl

/-- `triangularPrismCov` is symmetric. -/
theorem triangularPrismCov_isSymm : triangularPrismCov.IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, triangularPrismCov_apply]
  by_cases hji : j = i
  · subst hji; simp
  · have hij : i ≠ j := Ne.symm hji
    have hadj : triangularPrismGraph.Adj j i ↔ triangularPrismGraph.Adj i j :=
      triangularPrismGraph.adj_comm j i
    simp only [hji, hij, ↓reduceIte, hadj]

/-- `triangularPrismCov` is positive semidefinite via an explicit sum-of-squares identity. -/
theorem triangularPrismCov_posSemidef : triangularPrismCov.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr triangularPrismCov_isSymm) fun x ↦ ?_
  have hsq :
      star x ⬝ᵥ (triangularPrismCov *ᵥ x) =
        (1 / 3 : ℝ) *
          ((x 0 + x 1 + x 2) ^ 2 + (x 3 + x 4 + x 5) ^ 2 +
            (x 0 + x 3) ^ 2 + (x 1 + x 4) ^ 2 + (x 2 + x 5) ^ 2 +
            x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2) := by
    simp only [dotProduct, mulVec, star_trivial, triangularPrismCov_apply,
      Fin.sum_univ_six, Fin.isValue]
    norm_num [show ∀ a b : Fin 6, triangularPrismGraph.Adj a b ↔
      (a.val < 3 ∧ b.val < 3 ∧ a ≠ b) ∨ (3 ≤ a.val ∧ 3 ≤ b.val ∧ a ≠ b) ∨
      (a.val + 3 = b.val ∨ b.val + 3 = a.val) from triangularPrismGraph_adj]
    ring
  rw [hsq]; positivity

/-- All diagonal variances of `triangularPrismCov` are strictly positive. -/
theorem triangularPrismCov_diag_pos : ∀ i : Fin 6, 0 < triangularPrismCov i i := fun i ↦ by
  simp [triangularPrismCov_apply]

/-- Thresholding the correlation matrix of `triangularPrismCov` at `λ = 1 / 6` yields
`triangularPrismGraph`. -/
theorem covMarketGraph_triangularPrismCov_eq :
    covMarketGraph triangularPrismCov triangularPrismCov_isSymm (1 / 6) =
      triangularPrismGraph := by
  ext i j
  rw [covMarketGraph_adj, correlationCoeff_def]
  have hsqrt : Real.sqrt (triangularPrismCov i i * triangularPrismCov j j) = 1 := by
    simp [triangularPrismCov_apply]
  rw [hsqrt, div_one, triangularPrismCov_apply]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hadj : triangularPrismGraph.Adj i j
    · simp only [hij, hadj, ↓reduceIte, ne_eq, not_false_eq_true, true_and, iff_true]; norm_num
    · simp only [hij, hadj, ↓reduceIte, abs_zero, ne_eq, not_false_eq_true, true_and, iff_false]
      norm_num

private lemma triangularPrism_tri_le_one {I : Finset (Fin 6)}
    (hI : triangularPrismGraph.IsIndepSet (I : Set (Fin 6)))
    {a b c : Fin 6} (hab : triangularPrismGraph.Adj a b)
    (hac : triangularPrismGraph.Adj a c) (hbc : triangularPrismGraph.Adj b c) :
    (I ∩ {a, b, c}).card ≤ 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hlt
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx hy
  have hadj : triangularPrismGraph.Adj x y := by
    rcases hx.2 with rfl | rfl | rfl <;> rcases hy.2 with rfl | rfl | rfl
    all_goals first
      | exact (hxy rfl).elim | exact hab | exact hac | exact hab.symm
      | exact hbc | exact hac.symm | exact hbc.symm
  exact hI (Finset.mem_coe.mpr hx.1) (Finset.mem_coe.mpr hy.1) hxy hadj

private lemma triangularPrism_card_le_two {I : Finset (Fin 6)}
    (hI : triangularPrismGraph.IsIndepSet (I : Set (Fin 6))) : I.card ≤ 2 := by
  have htop : (I ∩ {0, 1, 2}).card ≤ 1 :=
    triangularPrism_tri_le_one hI (by decide) (by decide) (by decide)
  have hbot : (I ∩ {3, 4, 5}).card ≤ 1 :=
    triangularPrism_tri_le_one hI (by decide) (by decide) (by decide)
  have hunion : ({0, 1, 2} : Finset (Fin 6)) ∪ {3, 4, 5} = Finset.univ := by decide
  calc I.card
      = (I ∩ ({0, 1, 2} ∪ {3, 4, 5})).card := by rw [hunion, Finset.inter_univ]
    _ = (I ∩ {0, 1, 2} ∪ I ∩ {3, 4, 5}).card := by rw [Finset.inter_union_distrib_left]
    _ ≤ (I ∩ {0, 1, 2}).card + (I ∩ {3, 4, 5}).card := Finset.card_union_le _ _
    _ ≤ 2 := by omega

/-- The independence number of `triangularPrismGraph` is `2`. -/
theorem triangularPrismGraph_indepNum : triangularPrismGraph.indepNum = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM⟩ := triangularPrismGraph.maximumIndepSet_exists
    rw [← triangularPrismGraph.maximumIndepSet_card_eq_indepNum M hM]
    exact triangularPrism_card_le_two hM.isIndepSet
  · have hind : triangularPrismGraph.IsIndepSet (({0, 4} : Finset (Fin 6)) : Set (Fin 6)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact (hxy rfl).elim | decide
    simpa [show ({0, 4} : Finset (Fin 6)).card = 2 by decide] using hind.card_le_indepNum

/-- Exact enumeration of the 6 maximum independent sets of `triangularPrismGraph`. -/
theorem triangularPrismGraph_misFinsets :
    misFinsets triangularPrismGraph =
      ({{0, 4}, {0, 5}, {1, 3}, {1, 5}, {2, 3}, {2, 4}} : Finset (Finset (Fin 6))) := by
  ext I
  rw [mem_misFinsets]
  constructor
  · intro hI
    have hcard : I.card = 2 :=
      (triangularPrismGraph.maximumIndepSet_card_eq_indepNum I hI).trans
        triangularPrismGraph_indepNum
    have htop : (I ∩ {0, 1, 2}).card ≤ 1 :=
      triangularPrism_tri_le_one hI.isIndepSet (by decide) (by decide) (by decide)
    have hbot : (I ∩ {3, 4, 5}).card ≤ 1 :=
      triangularPrism_tri_le_one hI.isIndepSet (by decide) (by decide) (by decide)
    have hunion : ({0, 1, 2} : Finset (Fin 6)) ∪ {3, 4, 5} = Finset.univ := by decide
    have hle : I.card ≤ (I ∩ {0, 1, 2}).card + (I ∩ {3, 4, 5}).card := by
      calc I.card
          = (I ∩ ({0, 1, 2} ∪ {3, 4, 5})).card := by rw [hunion, Finset.inter_univ]
        _ = (I ∩ {0, 1, 2} ∪ I ∩ {3, 4, 5}).card := by rw [Finset.inter_union_distrib_left]
        _ ≤ (I ∩ {0, 1, 2}).card + (I ∩ {3, 4, 5}).card := Finset.card_union_le _ _
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : (I ∩ {0, 1, 2}).card = 1)
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by omega : (I ∩ {3, 4, 5}).card = 1)
    have hx_mem := Finset.mem_inter.mp (by rw [hx]; exact Finset.mem_singleton_self x)
    have hy_mem := Finset.mem_inter.mp (by rw [hy]; exact Finset.mem_singleton_self y)
    have hxT := hx_mem.2; have hyB := hy_mem.2
    have hxy : x ≠ y := fun heq ↦ by subst heq; fin_cases x <;> simp_all
    have hIeq : I = {x, y} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> first | exact hx_mem.1 | exact hy_mem.1
      · rw [hcard, Finset.card_pair hxy]
    have hnadj := hI.isIndepSet (Finset.mem_coe.mpr hx_mem.1) (Finset.mem_coe.mpr hy_mem.1) hxy
    subst hIeq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxT hyB
    rcases hxT with rfl | rfl | rfl <;> rcases hyB with rfl | rfl | rfl <;>
      first | exact (hnadj (by decide)).elim | decide
  · intro hmem
    have hind : triangularPrismGraph.IsIndepSet (I : Set (Fin 6)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · intro x hx y hy hxy
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            first | exact (hxy rfl).elim | decide
    have hcard : I.card = 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact ⟨hind, fun _ hT ↦ hcard ▸ triangularPrism_card_le_two hT⟩

/-- The MIS degeneracy of `triangularPrismGraph` is `6`. -/
theorem triangularPrismGraph_misDegeneracy : misDegeneracy triangularPrismGraph = 6 := by
  rw [misDegeneracy_def, triangularPrismGraph_misFinsets]; decide

/-- The suboptimal independent sets of size `1` in `triangularPrismGraph` are all 6 singletons. -/
theorem triangularPrismGraph_misSubOneFinsets :
    misSubOneFinsets triangularPrismGraph =
      Finset.univ.image (fun v : Fin 6 ↦ ({v} : Finset (Fin 6))) :=
  misSubOneFinsets_eq_singletons triangularPrismGraph triangularPrismGraph_indepNum

/-- The suboptimal degeneracy `D_{MIS-1}` of `triangularPrismGraph` is `6`. -/
theorem triangularPrismGraph_misSubOneDegeneracy :
    misSubOneDegeneracy triangularPrismGraph = 6 := by
  rw [misSubOneDegeneracy_def, triangularPrismGraph_misSubOneFinsets,
    Finset.card_image_of_injective _ Finset.singleton_injective]
  simp

/-- Every suboptimal independent set of size `1` in `triangularPrismGraph` is extendable. -/
theorem triangularPrismGraph_extendable_eq :
    extendableMisSubOneFinsets triangularPrismGraph = misSubOneFinsets triangularPrismGraph := by
  refine Finset.Subset.antisymm (extendableMisSubOneFinsets_subset _) fun I hI ↦ ?_
  rw [triangularPrismGraph_misSubOneFinsets, Finset.mem_image] at hI
  rcases hI with ⟨v, _, rfl⟩
  rw [mem_extendableMisSubOneFinsets]
  fin_cases v
  · exact ⟨{0, 4}, by rw [triangularPrismGraph_misFinsets]; decide, 4, by decide, by decide⟩
  · exact ⟨{1, 3}, by rw [triangularPrismGraph_misFinsets]; decide, 3, by decide, by decide⟩
  · exact ⟨{2, 3}, by rw [triangularPrismGraph_misFinsets]; decide, 3, by decide, by decide⟩
  · exact ⟨{1, 3}, by rw [triangularPrismGraph_misFinsets]; decide, 1, by decide, by decide⟩
  · exact ⟨{0, 4}, by rw [triangularPrismGraph_misFinsets]; decide, 0, by decide, by decide⟩
  · exact ⟨{0, 5}, by rw [triangularPrismGraph_misFinsets]; decide, 0, by decide, by decide⟩

/-- The number of extendable suboptimal sets `|E_{MIS-1}|` in `triangularPrismGraph` is `6`. -/
theorem triangularPrismGraph_extendable_card :
    (extendableMisSubOneFinsets triangularPrismGraph).card = 6 := by
  rw [triangularPrismGraph_extendable_eq, ← misSubOneDegeneracy_def,
    triangularPrismGraph_misSubOneDegeneracy]

/-- Every vertex of `triangularPrismGraph` is an in-set frozen node. -/
theorem triangularPrismGraph_inSetFrozenNodes :
    inSetFrozenNodes triangularPrismGraph = Finset.univ := by
  ext v
  simp only [mem_inSetFrozenNodes, Finset.mem_univ, iff_true]
  fin_cases v
  · exact ⟨{0, 4}, (mem_misFinsets _).mp (by rw [triangularPrismGraph_misFinsets]; decide),
      by decide⟩
  · exact ⟨{1, 3}, (mem_misFinsets _).mp (by rw [triangularPrismGraph_misFinsets]; decide),
      by decide⟩
  · exact ⟨{2, 3}, (mem_misFinsets _).mp (by rw [triangularPrismGraph_misFinsets]; decide),
      by decide⟩
  · exact ⟨{1, 3}, (mem_misFinsets _).mp (by rw [triangularPrismGraph_misFinsets]; decide),
      by decide⟩
  · exact ⟨{0, 4}, (mem_misFinsets _).mp (by rw [triangularPrismGraph_misFinsets]; decide),
      by decide⟩
  · exact ⟨{0, 5}, (mem_misFinsets _).mp (by rw [triangularPrismGraph_misFinsets]; decide),
      by decide⟩

/-- The inverse hardness parameter `1 / ℍ` of `triangularPrismGraph` is `2`. -/
theorem triangularPrismGraph_invHardnessParam : invHardnessParam triangularPrismGraph = 2 := by
  rw [invHardnessParam_def, triangularPrismGraph_misDegeneracy, triangularPrismGraph_indepNum,
    triangularPrismGraph_misSubOneDegeneracy]
  norm_num

/-- The hardness parameter `ℍ` of `triangularPrismGraph` is `1 / 2`. -/
theorem triangularPrismGraph_hardnessParam : hardnessParam triangularPrismGraph = 1 / 2 := by
  rw [hardnessParam_def, triangularPrismGraph_misDegeneracy, triangularPrismGraph_indepNum,
    triangularPrismGraph_misSubOneDegeneracy]
  norm_num

private noncomputable def triangularPrismMass (I : Finset (Fin 6)) : ℝ≥0∞ :=
  if I ∈ misFinsets triangularPrismGraph then ((1 / 18 : ℝ≥0) : ℝ≥0∞)
  else if I ∈ misSubOneFinsets triangularPrismGraph then ((1 / 9 : ℝ≥0) : ℝ≥0∞)
  else 0

private lemma triangularPrismMass_sum :
    ∑ I ∈ misFinsets triangularPrismGraph ∪ misSubOneFinsets triangularPrismGraph,
        triangularPrismMass I = 1 := by
  have hdisj : Disjoint (misFinsets triangularPrismGraph) (misSubOneFinsets triangularPrismGraph) :=
    (disjoint_misSubOneFinsets_misFinsets triangularPrismGraph
      (by rw [triangularPrismGraph_indepNum]; omega)).symm
  have h1 : ∑ I ∈ misFinsets triangularPrismGraph, triangularPrismMass I =
      (6 : ℝ≥0∞) * ((1 / 18 : ℝ≥0) : ℝ≥0∞) :=
    calc ∑ I ∈ misFinsets triangularPrismGraph, triangularPrismMass I
        = ∑ _I ∈ misFinsets triangularPrismGraph, ((1 / 18 : ℝ≥0) : ℝ≥0∞) :=
          Finset.sum_congr rfl fun I hI ↦ by simp [triangularPrismMass, hI]
      _ = (misDegeneracy triangularPrismGraph : ℝ≥0∞) * ((1 / 18 : ℝ≥0) : ℝ≥0∞) := by
          rw [Finset.sum_const, nsmul_eq_mul, misDegeneracy_def]
      _ = (6 : ℝ≥0∞) * ((1 / 18 : ℝ≥0) : ℝ≥0∞) := by
          rw [triangularPrismGraph_misDegeneracy]; norm_num
  have h2 : ∑ I ∈ misSubOneFinsets triangularPrismGraph, triangularPrismMass I =
      (6 : ℝ≥0∞) * ((1 / 9 : ℝ≥0) : ℝ≥0∞) :=
    calc ∑ I ∈ misSubOneFinsets triangularPrismGraph, triangularPrismMass I
        = ∑ _I ∈ misSubOneFinsets triangularPrismGraph, ((1 / 9 : ℝ≥0) : ℝ≥0∞) :=
          Finset.sum_congr rfl fun I hI ↦ by
            simp [triangularPrismMass, Finset.disjoint_right.mp hdisj hI, hI]
      _ = (misSubOneDegeneracy triangularPrismGraph : ℝ≥0∞) * ((1 / 9 : ℝ≥0) : ℝ≥0∞) := by
          rw [Finset.sum_const, nsmul_eq_mul, misSubOneDegeneracy_def]
      _ = (6 : ℝ≥0∞) * ((1 / 9 : ℝ≥0) : ℝ≥0∞) := by
          rw [triangularPrismGraph_misSubOneDegeneracy]; norm_num
  rw [Finset.sum_union hdisj, h1, h2]
  exact_mod_cast (by norm_num : (6 : ℝ≥0) * (1 / 18 : ℝ≥0) + 6 * (1 / 9 : ℝ≥0) = 1)

/-- Uniform-by-cardinality PMF on `Finset (Fin 6)` giving mass `1 / 18` to each of the 6 MISs
and `1 / 9` to each of the 6 singleton independent sets of `triangularPrismGraph`. -/
noncomputable def triangularPrismPMF : PMF (Finset (Fin 6)) :=
  PMF.ofFinset triangularPrismMass
    (misFinsets triangularPrismGraph ∪ misSubOneFinsets triangularPrismGraph)
    triangularPrismMass_sum fun I hI ↦ by
      simp only [Finset.mem_union, not_or] at hI
      simp [triangularPrismMass, hI.1, hI.2]

/-- Evaluation of `triangularPrismPMF` on any subset `I`. -/
@[simp]
theorem triangularPrismPMF_apply (I : Finset (Fin 6)) :
    triangularPrismPMF I =
      if I ∈ misFinsets triangularPrismGraph then ((1 / 18 : ℝ≥0) : ℝ≥0∞)
      else if I ∈ misSubOneFinsets triangularPrismGraph then ((1 / 9 : ℝ≥0) : ℝ≥0∞)
      else 0 := by rfl

/-- `triangularPrismPMF` is supported exclusively on independent sets of `triangularPrismGraph`. -/
theorem supportedOnIndepSets_triangularPrismPMF :
    SupportedOnIndepSets triangularPrismGraph triangularPrismPMF :=
  supportedOnIndepSets_two_tier triangularPrismGraph triangularPrismPMF
    ((1 / 18 : ℝ≥0) : ℝ≥0∞) ((1 / 9 : ℝ≥0) : ℝ≥0∞) triangularPrismPMF_apply

/-- `triangularPrismPMF` is uniform across independent sets of every fixed cardinality `k`. -/
theorem uniformOnCard_triangularPrismPMF :
    ∀ k : ℕ, UniformOnCard triangularPrismGraph triangularPrismPMF k :=
  uniformOnCard_two_tier triangularPrismGraph triangularPrismPMF triangularPrismGraph_indepNum
    ((1 / 18 : ℝ≥0) : ℝ≥0∞) ((1 / 9 : ℝ≥0) : ℝ≥0∞) triangularPrismPMF_apply

/-- `probMIS triangularPrismGraph triangularPrismPMF = 1 / 3`. -/
theorem probMIS_triangularPrismPMF :
    probMIS triangularPrismGraph triangularPrismPMF = 1 / 3 := by
  rw [probMIS_def, eventProb_def]
  have hsum : ∑ I ∈ misFinsets triangularPrismGraph, (triangularPrismPMF I).toReal =
      ∑ _I ∈ misFinsets triangularPrismGraph, (1 / 18 : ℝ) :=
    Finset.sum_congr rfl fun I hI ↦ by simp [hI]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, ← misDegeneracy_def,
    triangularPrismGraph_misDegeneracy]
  norm_num

/-- `probMisSubOne triangularPrismGraph triangularPrismPMF = 2 / 3`. -/
theorem probMisSubOne_triangularPrismPMF :
    probMisSubOne triangularPrismGraph triangularPrismPMF = 2 / 3 := by
  rw [probMisSubOne_def, eventProb_def]
  have hdisj := disjoint_misSubOneFinsets_misFinsets triangularPrismGraph
    (by rw [triangularPrismGraph_indepNum]; omega)
  have hsum : ∑ I ∈ misSubOneFinsets triangularPrismGraph, (triangularPrismPMF I).toReal =
      ∑ _I ∈ misSubOneFinsets triangularPrismGraph, (1 / 9 : ℝ) :=
    Finset.sum_congr rfl fun I hI ↦ by simp [Finset.disjoint_left.mp hdisj hI, hI]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, ← misSubOneDegeneracy_def,
    triangularPrismGraph_misSubOneDegeneracy]
  norm_num

/-- `probMisSubOneGivenNonMIS triangularPrismGraph triangularPrismPMF = 1`. -/
theorem probMisSubOneGivenNonMIS_triangularPrismPMF :
    probMisSubOneGivenNonMIS triangularPrismGraph triangularPrismPMF = 1 := by
  rw [probMisSubOneGivenNonMIS_eq _ _ (by rw [triangularPrismGraph_indepNum]; omega),
    probMisSubOne_triangularPrismPMF, probMIS_triangularPrismPMF]
  norm_num

/-- `probExtendableGivenMisSubOne triangularPrismGraph triangularPrismPMF = 1`. -/
theorem probExtendableGivenMisSubOne_triangularPrismPMF :
    probExtendableGivenMisSubOne triangularPrismGraph triangularPrismPMF = 1 := by
  rw [probExtendableGivenMisSubOne_eq_of_uniform _ _
      (uniformOnCard_triangularPrismPMF (triangularPrismGraph.indepNum - 1))
      (by rw [probMisSubOne_triangularPrismPMF]; norm_num),
    triangularPrismGraph_extendable_card, triangularPrismGraph_misSubOneDegeneracy]
  norm_num

/-- `overcountedExtendableProb triangularPrismGraph triangularPrismPMF = 2`. -/
theorem overcountedExtendableProb_triangularPrismPMF :
    overcountedExtendableProb triangularPrismGraph triangularPrismPMF = 2 := by
  rw [overcountedExtendableProb_eq_invHardnessParam_of_uniform _ _
      (uniformOnCard_triangularPrismPMF (triangularPrismGraph.indepNum - 1))
      (by rw [probMisSubOne_triangularPrismPMF]; norm_num),
    triangularPrismGraph_invHardnessParam]

/-- `frozenSamplingProb triangularPrismPMF (uniformNodeFrozenProb triangularPrismGraph) = 1`. -/
theorem frozenSamplingProb_triangularPrismPMF :
    frozenSamplingProb triangularPrismPMF (uniformNodeFrozenProb triangularPrismGraph) = 1 := by
  refine frozenSamplingProb_eq_one_of_frozen triangularPrismGraph_inSetFrozenNodes ?_
  have hm : (∅ : Finset (Fin 6)) ∉ misFinsets triangularPrismGraph := fun h ↦ by
    have := card_eq_indepNum_of_mem_misFinsets triangularPrismGraph h
    rw [triangularPrismGraph_indepNum] at this; simp at this
  have hs : (∅ : Finset (Fin 6)) ∉ misSubOneFinsets triangularPrismGraph := fun h ↦ by
    have := ((mem_misSubOneFinsets triangularPrismGraph).mp h).2
    rw [triangularPrismGraph_indepNum] at this; simp at this
  simp [hm, hs]

/-- Disproof of the literal Theorem 2 uniform identity `P(E_{MIS-1} | MIS-1) = 1 / ℍ`
(Appendix D, lines 1022 and 1091): on `triangularPrismGraph` with `triangularPrismPMF`,
`1 ≠ 2`. -/
theorem errata_theorem_prob_frozen_uniform_identity_false :
    probExtendableGivenMisSubOne triangularPrismGraph triangularPrismPMF ≠
      invHardnessParam triangularPrismGraph := by
  rw [probExtendableGivenMisSubOne_triangularPrismPMF, triangularPrismGraph_invHardnessParam]
  norm_num

/-- Disproof of the `1 / ℍ` lower bound in Theorem 2 eq. (14) (Appendix D, line 1024), even in
non-strict `≥` form: `1 < 5 / 3`. -/
theorem errata_theorem_prob_frozen_invHardness_bound_false :
    ¬ (frozenSamplingProb triangularPrismPMF (uniformNodeFrozenProb triangularPrismGraph) ≥
        probMIS triangularPrismGraph triangularPrismPMF +
          invHardnessParam triangularPrismGraph *
            probMisSubOneGivenNonMIS triangularPrismGraph triangularPrismPMF *
            (1 - probMIS triangularPrismGraph triangularPrismPMF)) := by
  rw [frozenSamplingProb_triangularPrismPMF, probMIS_triangularPrismPMF,
    triangularPrismGraph_invHardnessParam, probMisSubOneGivenNonMIS_triangularPrismPMF]
  norm_num

/-- Disproof of the literal strict `>` inequality in Theorem 2 eq. (14) (Appendix D, line 1024). -/
theorem errata_theorem_prob_frozen_invHardness_strict_bound_false :
    ¬ (frozenSamplingProb triangularPrismPMF (uniformNodeFrozenProb triangularPrismGraph) >
        probMIS triangularPrismGraph triangularPrismPMF +
          invHardnessParam triangularPrismGraph *
            probMisSubOneGivenNonMIS triangularPrismGraph triangularPrismPMF *
            (1 - probMIS triangularPrismGraph triangularPrismPMF)) :=
  fun hgt ↦ errata_theorem_prob_frozen_invHardness_bound_false hgt.le

/-- Disproof of the overcounted double-sum lower bound in Theorem 2 (Appendix D, lines 1016–1017),
even in non-strict `≥` form: `1 < 5 / 3`. -/
theorem errata_theorem_prob_frozen_overcounted_bound_false :
    ¬ (frozenSamplingProb triangularPrismPMF (uniformNodeFrozenProb triangularPrismGraph) ≥
        probMIS triangularPrismGraph triangularPrismPMF +
          overcountedExtendableProb triangularPrismGraph triangularPrismPMF *
            probMisSubOneGivenNonMIS triangularPrismGraph triangularPrismPMF *
            (1 - probMIS triangularPrismGraph triangularPrismPMF)) := by
  rw [frozenSamplingProb_triangularPrismPMF, probMIS_triangularPrismPMF,
    overcountedExtendableProb_triangularPrismPMF, probMisSubOneGivenNonMIS_triangularPrismPMF]
  norm_num

/-- Bundled witness theorem packaging all standing domain and sampling hypotheses together with
the strict violations (`1 < 5 / 3`) of both literal displays in Theorem 2 (`theo:prob_frozen`). -/
theorem errata_theorem_prob_frozen_disproof_bundle :
    triangularPrismGraph.IsSimplicialKernel ∧
      (∀ v : Fin 6, triangularPrismGraph.degree v = 3) ∧
      triangularPrismCov.PosSemidef ∧
      (∀ i : Fin 6, 0 < triangularPrismCov i i) ∧
      ((1 / 6 : ℝ) ∈ Set.Icc (0 : ℝ) 1) ∧
      covMarketGraph triangularPrismCov triangularPrismCov_isSymm (1 / 6) =
        triangularPrismGraph ∧
      SupportedOnIndepSets triangularPrismGraph triangularPrismPMF ∧
      (∀ k : ℕ, UniformOnCard triangularPrismGraph triangularPrismPMF k) ∧
      IsValidFrozenDrawRule triangularPrismGraph (uniformNodeFrozenProb triangularPrismGraph) ∧
      0 < probMIS triangularPrismGraph triangularPrismPMF ∧
      probMIS triangularPrismGraph triangularPrismPMF < 1 ∧
      probMisSubOneGivenNonMIS triangularPrismGraph triangularPrismPMF = 1 ∧
      probExtendableGivenMisSubOne triangularPrismGraph triangularPrismPMF ≠
        invHardnessParam triangularPrismGraph ∧
      frozenSamplingProb triangularPrismPMF (uniformNodeFrozenProb triangularPrismGraph) <
        probMIS triangularPrismGraph triangularPrismPMF +
          overcountedExtendableProb triangularPrismGraph triangularPrismPMF *
            probMisSubOneGivenNonMIS triangularPrismGraph triangularPrismPMF *
            (1 - probMIS triangularPrismGraph triangularPrismPMF) ∧
      frozenSamplingProb triangularPrismPMF (uniformNodeFrozenProb triangularPrismGraph) <
        probMIS triangularPrismGraph triangularPrismPMF +
          invHardnessParam triangularPrismGraph *
            probMisSubOneGivenNonMIS triangularPrismGraph triangularPrismPMF *
            (1 - probMIS triangularPrismGraph triangularPrismPMF) := by
  refine ⟨triangularPrismGraph_isSimplicialKernel, triangularPrismGraph_regular,
    triangularPrismCov_posSemidef, triangularPrismCov_diag_pos, ⟨by norm_num, by norm_num⟩,
    covMarketGraph_triangularPrismCov_eq, supportedOnIndepSets_triangularPrismPMF,
    uniformOnCard_triangularPrismPMF,
    isValidFrozenDrawRule_uniformNodeFrozenProb triangularPrismGraph, ?_, ?_,
    probMisSubOneGivenNonMIS_triangularPrismPMF,
    errata_theorem_prob_frozen_uniform_identity_false, ?_, ?_⟩
  · rw [probMIS_triangularPrismPMF]; norm_num
  · rw [probMIS_triangularPrismPMF]; norm_num
  · rw [frozenSamplingProb_triangularPrismPMF, probMIS_triangularPrismPMF,
      overcountedExtendableProb_triangularPrismPMF, probMisSubOneGivenNonMIS_triangularPrismPMF]
    norm_num
  · rw [frozenSamplingProb_triangularPrismPMF, probMIS_triangularPrismPMF,
      triangularPrismGraph_invHardnessParam, probMisSubOneGivenNonMIS_triangularPrismPMF]
    norm_num

/-- Existential counterexample witness showing that the literal hypotheses of Theorem 2 admit a
3-regular simplicial-kernel market graph violating both literal bounds. -/
theorem exists_theorem_prob_frozen_counterexample :
    ∃ (G : SimpleGraph (Fin 6)) (P : PMF (Finset (Fin 6))) (q : Finset (Fin 6) → ℝ),
      G.IsSimplicialKernel ∧ SupportedOnIndepSets G P ∧ (∀ k, UniformOnCard G P k) ∧
        IsValidFrozenDrawRule G q ∧ 0 < probMIS G P ∧ probMIS G P < 1 ∧
        frozenSamplingProb P q <
          probMIS G P +
            invHardnessParam G * probMisSubOneGivenNonMIS G P * (1 - probMIS G P) := by
  have hb := errata_theorem_prob_frozen_disproof_bundle
  exact ⟨triangularPrismGraph, triangularPrismPMF, uniformNodeFrozenProb triangularPrismGraph,
    hb.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ### Part 2: 4-Cycle `cycleGraph 4` Sharpness and Non-Vacuity -/

private lemma cycleGraph_four_card_le_two {I : Finset (Fin 4)}
    (hI : (cycleGraph 4).IsIndepSet (I : Set (Fin 4))) : I.card ≤ 2 := by
  have h01 := inter_pair_card_le_one hI (by decide : (cycleGraph 4).Adj 0 1)
  have h23 := inter_pair_card_le_one hI (by decide : (cycleGraph 4).Adj 2 3)
  have hunion : ({0, 1} : Finset (Fin 4)) ∪ {2, 3} = Finset.univ := by decide
  calc I.card
      = (I ∩ ({0, 1} ∪ {2, 3})).card := by rw [hunion, Finset.inter_univ]
    _ = (I ∩ {0, 1} ∪ I ∩ {2, 3}).card := by rw [Finset.inter_union_distrib_left]
    _ ≤ (I ∩ {0, 1}).card + (I ∩ {2, 3}).card := Finset.card_union_le _ _
    _ ≤ 2 := by omega

/-- The independence number of `cycleGraph 4` is `2`. -/
theorem cycleGraph_four_indepNum : (cycleGraph 4).indepNum = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM⟩ := (cycleGraph 4).maximumIndepSet_exists
    rw [← (cycleGraph 4).maximumIndepSet_card_eq_indepNum M hM]
    exact cycleGraph_four_card_le_two hM.isIndepSet
  · have hind : (cycleGraph 4).IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact (hxy rfl).elim | decide
    simpa [show ({0, 2} : Finset (Fin 4)).card = 2 by decide] using hind.card_le_indepNum

/-- The maximum independent sets of `cycleGraph 4` are `{0, 2}` and `{1, 3}`. -/
theorem cycleGraph_four_misFinsets :
    misFinsets (cycleGraph 4) = ({{0, 2}, {1, 3}} : Finset (Finset (Fin 4))) := by
  ext I
  rw [mem_misFinsets]
  constructor
  · intro hI
    have hcard : I.card = 2 :=
      ((cycleGraph 4).maximumIndepSet_card_eq_indepNum I hI).trans cycleGraph_four_indepNum
    obtain ⟨a, b, hab0, rfl⟩ := Finset.card_eq_two.mp hcard
    have hIpair : ∃ u v : Fin 4, u < v ∧ ({a, b} : Finset (Fin 4)) = {u, v} := by
      rcases lt_or_gt_of_ne hab0 with hlt | hlt
      · exact ⟨a, b, hlt, rfl⟩
      · exact ⟨b, a, hlt, Finset.pair_comm a b⟩
    rcases hIpair with ⟨u, v, huv, heq⟩
    rw [heq]
    have hnadj : ¬ (cycleGraph 4).Adj u v :=
      hI.isIndepSet (by rw [heq]; simp) (by rw [heq]; simp) huv.ne
    fin_cases u <;> fin_cases v <;>
      first | exact absurd huv (by decide) | exact (hnadj (by decide)).elim | decide
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hind : (cycleGraph 4).IsIndepSet (I : Set (Fin 4)) := by
      rcases hmem with rfl | rfl <;>
        · intro x hx y hy hxy
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            first | exact (hxy rfl).elim | decide
    have hcard : I.card = 2 := by rcases hmem with rfl | rfl <;> decide
    exact ⟨hind, fun _ hT ↦ hcard ▸ cycleGraph_four_card_le_two hT⟩

/-- `misDegeneracy (cycleGraph 4) = 2`. -/
theorem cycleGraph_four_misDegeneracy : misDegeneracy (cycleGraph 4) = 2 := by
  rw [misDegeneracy_def, cycleGraph_four_misFinsets]; decide

/-- The suboptimal sets of size `1` in `cycleGraph 4` are the 4 singletons. -/
theorem cycleGraph_four_misSubOneFinsets :
    misSubOneFinsets (cycleGraph 4) =
      Finset.univ.image (fun v : Fin 4 ↦ ({v} : Finset (Fin 4))) :=
  misSubOneFinsets_eq_singletons (cycleGraph 4) cycleGraph_four_indepNum

/-- `misSubOneDegeneracy (cycleGraph 4) = 4`. -/
theorem cycleGraph_four_misSubOneDegeneracy : misSubOneDegeneracy (cycleGraph 4) = 4 := by
  rw [misSubOneDegeneracy_def, cycleGraph_four_misSubOneFinsets,
    Finset.card_image_of_injective _ Finset.singleton_injective]
  simp

/-- Distinct MIS solutions of `cycleGraph 4` are disjoint, hence satisfy `|M₁ ∩ M₂| + 2 ≤ α`. -/
theorem cycleGraph_four_mis_pairwise_sep :
    ∀ M₁ ∈ misFinsets (cycleGraph 4), ∀ M₂ ∈ misFinsets (cycleGraph 4), M₁ ≠ M₂ →
      (M₁ ∩ M₂).card + 2 ≤ (cycleGraph 4).indepNum := by
  intro M₁ hM₁ M₂ hM₂ hne
  rw [cycleGraph_four_misFinsets] at hM₁ hM₂
  rw [cycleGraph_four_indepNum]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hM₁ hM₂
  rcases hM₁ with rfl | rfl <;> rcases hM₂ with rfl | rfl <;>
    first | exact (hne rfl).elim | decide

/-- `(extendableMisSubOneFinsets (cycleGraph 4)).card = 4`. -/
theorem cycleGraph_four_extendable_card :
    (extendableMisSubOneFinsets (cycleGraph 4)).card = 4 := by
  have heq := (card_extendableMisSubOne_eq_iff (cycleGraph 4)).mpr cycleGraph_four_mis_pairwise_sep
  rw [heq, cycleGraph_four_misDegeneracy, cycleGraph_four_indepNum]

/-- `invHardnessParam (cycleGraph 4) = 1`. -/
theorem cycleGraph_four_invHardnessParam : invHardnessParam (cycleGraph 4) = 1 := by
  rw [invHardnessParam_def, cycleGraph_four_misDegeneracy, cycleGraph_four_indepNum,
    cycleGraph_four_misSubOneDegeneracy]
  norm_num

/-- Every vertex of `cycleGraph 4` is an in-set frozen node. -/
theorem cycleGraph_four_inSetFrozenNodes :
    inSetFrozenNodes (cycleGraph 4) = Finset.univ := by
  ext v
  simp only [mem_inSetFrozenNodes, Finset.mem_univ, iff_true]
  fin_cases v
  · exact ⟨{0, 2}, (mem_misFinsets _).mp (by rw [cycleGraph_four_misFinsets]; decide), by decide⟩
  · exact ⟨{1, 3}, (mem_misFinsets _).mp (by rw [cycleGraph_four_misFinsets]; decide), by decide⟩
  · exact ⟨{0, 2}, (mem_misFinsets _).mp (by rw [cycleGraph_four_misFinsets]; decide), by decide⟩
  · exact ⟨{1, 3}, (mem_misFinsets _).mp (by rw [cycleGraph_four_misFinsets]; decide), by decide⟩

private noncomputable def cycleGraphFourMass (I : Finset (Fin 4)) : ℝ≥0∞ :=
  if I ∈ misFinsets (cycleGraph 4) then ((1 / 4 : ℝ≥0) : ℝ≥0∞)
  else if I ∈ misSubOneFinsets (cycleGraph 4) then ((1 / 8 : ℝ≥0) : ℝ≥0∞)
  else 0

private lemma cycleGraphFourMass_sum :
    ∑ I ∈ misFinsets (cycleGraph 4) ∪ misSubOneFinsets (cycleGraph 4),
        cycleGraphFourMass I = 1 := by
  have hdisj : Disjoint (misFinsets (cycleGraph 4)) (misSubOneFinsets (cycleGraph 4)) :=
    (disjoint_misSubOneFinsets_misFinsets (cycleGraph 4)
      (by rw [cycleGraph_four_indepNum]; omega)).symm
  have h1 : ∑ I ∈ misFinsets (cycleGraph 4), cycleGraphFourMass I =
      (2 : ℝ≥0∞) * ((1 / 4 : ℝ≥0) : ℝ≥0∞) :=
    calc ∑ I ∈ misFinsets (cycleGraph 4), cycleGraphFourMass I
        = ∑ _I ∈ misFinsets (cycleGraph 4), ((1 / 4 : ℝ≥0) : ℝ≥0∞) :=
          Finset.sum_congr rfl fun I hI ↦ by simp [cycleGraphFourMass, hI]
      _ = (misDegeneracy (cycleGraph 4) : ℝ≥0∞) * ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
          rw [Finset.sum_const, nsmul_eq_mul, misDegeneracy_def]
      _ = (2 : ℝ≥0∞) * ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
          rw [cycleGraph_four_misDegeneracy]; norm_num
  have h2 : ∑ I ∈ misSubOneFinsets (cycleGraph 4), cycleGraphFourMass I =
      (4 : ℝ≥0∞) * ((1 / 8 : ℝ≥0) : ℝ≥0∞) :=
    calc ∑ I ∈ misSubOneFinsets (cycleGraph 4), cycleGraphFourMass I
        = ∑ _I ∈ misSubOneFinsets (cycleGraph 4), ((1 / 8 : ℝ≥0) : ℝ≥0∞) :=
          Finset.sum_congr rfl fun I hI ↦ by
            simp [cycleGraphFourMass, Finset.disjoint_right.mp hdisj hI, hI]
      _ = (misSubOneDegeneracy (cycleGraph 4) : ℝ≥0∞) * ((1 / 8 : ℝ≥0) : ℝ≥0∞) := by
          rw [Finset.sum_const, nsmul_eq_mul, misSubOneDegeneracy_def]
      _ = (4 : ℝ≥0∞) * ((1 / 8 : ℝ≥0) : ℝ≥0∞) := by
          rw [cycleGraph_four_misSubOneDegeneracy]; norm_num
  rw [Finset.sum_union hdisj, h1, h2]
  exact_mod_cast (by norm_num : (2 : ℝ≥0) * (1 / 4 : ℝ≥0) + 4 * (1 / 8 : ℝ≥0) = 1)

/-- Uniform-by-cardinality PMF on `Finset (Fin 4)` assigning mass `1 / 4` to `{0, 2}` and
`{1, 3}`, and `1 / 8` to each singleton of `cycleGraph 4`. -/
noncomputable def cycleGraphFourPMF : PMF (Finset (Fin 4)) :=
  PMF.ofFinset cycleGraphFourMass
    (misFinsets (cycleGraph 4) ∪ misSubOneFinsets (cycleGraph 4))
    cycleGraphFourMass_sum fun I hI ↦ by
      simp only [Finset.mem_union, not_or] at hI
      simp [cycleGraphFourMass, hI.1, hI.2]

/-- Evaluation of `cycleGraphFourPMF` on any subset `I`. -/
@[simp]
theorem cycleGraphFourPMF_apply (I : Finset (Fin 4)) :
    cycleGraphFourPMF I =
      if I ∈ misFinsets (cycleGraph 4) then ((1 / 4 : ℝ≥0) : ℝ≥0∞)
      else if I ∈ misSubOneFinsets (cycleGraph 4) then ((1 / 8 : ℝ≥0) : ℝ≥0∞)
      else 0 := by rfl

/-- `cycleGraphFourPMF` is supported exclusively on independent sets of `cycleGraph 4`. -/
theorem supportedOnIndepSets_cycleGraphFourPMF :
    SupportedOnIndepSets (cycleGraph 4) cycleGraphFourPMF :=
  supportedOnIndepSets_two_tier (cycleGraph 4) cycleGraphFourPMF
    ((1 / 4 : ℝ≥0) : ℝ≥0∞) ((1 / 8 : ℝ≥0) : ℝ≥0∞) cycleGraphFourPMF_apply

/-- `cycleGraphFourPMF` is uniform across independent sets of every cardinality `k`. -/
theorem uniformOnCard_cycleGraphFourPMF :
    ∀ k : ℕ, UniformOnCard (cycleGraph 4) cycleGraphFourPMF k :=
  uniformOnCard_two_tier (cycleGraph 4) cycleGraphFourPMF cycleGraph_four_indepNum
    ((1 / 4 : ℝ≥0) : ℝ≥0∞) ((1 / 8 : ℝ≥0) : ℝ≥0∞) cycleGraphFourPMF_apply

/-- `probMIS (cycleGraph 4) cycleGraphFourPMF = 1 / 2`. -/
theorem probMIS_cycleGraphFourPMF : probMIS (cycleGraph 4) cycleGraphFourPMF = 1 / 2 := by
  rw [probMIS_def, eventProb_def]
  have hsum : ∑ I ∈ misFinsets (cycleGraph 4), (cycleGraphFourPMF I).toReal =
      ∑ _I ∈ misFinsets (cycleGraph 4), (1 / 4 : ℝ) :=
    Finset.sum_congr rfl fun I hI ↦ by simp [hI]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, ← misDegeneracy_def, cycleGraph_four_misDegeneracy]
  norm_num

/-- `probMisSubOne (cycleGraph 4) cycleGraphFourPMF = 1 / 2`. -/
theorem probMisSubOne_cycleGraphFourPMF :
    probMisSubOne (cycleGraph 4) cycleGraphFourPMF = 1 / 2 := by
  rw [probMisSubOne_def, eventProb_def]
  have hdisj := disjoint_misSubOneFinsets_misFinsets (cycleGraph 4)
    (by rw [cycleGraph_four_indepNum]; omega)
  have hsum : ∑ I ∈ misSubOneFinsets (cycleGraph 4), (cycleGraphFourPMF I).toReal =
      ∑ _I ∈ misSubOneFinsets (cycleGraph 4), (1 / 8 : ℝ) :=
    Finset.sum_congr rfl fun I hI ↦ by simp [Finset.disjoint_left.mp hdisj hI, hI]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, ← misSubOneDegeneracy_def,
    cycleGraph_four_misSubOneDegeneracy]
  norm_num

/-- `probMisSubOneGivenNonMIS (cycleGraph 4) cycleGraphFourPMF = 1`. -/
theorem probMisSubOneGivenNonMIS_cycleGraphFourPMF :
    probMisSubOneGivenNonMIS (cycleGraph 4) cycleGraphFourPMF = 1 := by
  rw [probMisSubOneGivenNonMIS_eq _ _ (by rw [cycleGraph_four_indepNum]; omega),
    probMisSubOne_cycleGraphFourPMF, probMIS_cycleGraphFourPMF]
  norm_num

/-- `frozenSamplingProb cycleGraphFourPMF (uniformNodeFrozenProb (cycleGraph 4)) = 1`. -/
theorem frozenSamplingProb_cycleGraphFourPMF :
    frozenSamplingProb cycleGraphFourPMF (uniformNodeFrozenProb (cycleGraph 4)) = 1 := by
  refine frozenSamplingProb_eq_one_of_frozen cycleGraph_four_inSetFrozenNodes ?_
  have hm : (∅ : Finset (Fin 4)) ∉ misFinsets (cycleGraph 4) := fun h ↦ by
    have := card_eq_indepNum_of_mem_misFinsets (cycleGraph 4) h
    rw [cycleGraph_four_indepNum] at this; simp at this
  have hs : (∅ : Finset (Fin 4)) ∉ misSubOneFinsets (cycleGraph 4) := fun h ↦ by
    have := ((mem_misSubOneFinsets (cycleGraph 4)).mp h).2
    rw [cycleGraph_four_indepNum] at this; simp at this
  simp [hm, hs]

/-- Sharpness counterexample: even on the simplicial kernel `cycleGraph 4` with zero MIS
overcounting (`invHardnessParam = 1`) and `P_MIS = 1 / 2 < 1`, the literal strict inequality `>`
in Theorem 2 eq. (14) fails (`1 = 1`). -/
theorem errata_theorem_prob_frozen_strict_ineq_false :
    ¬ (frozenSamplingProb cycleGraphFourPMF (uniformNodeFrozenProb (cycleGraph 4)) >
        probMIS (cycleGraph 4) cycleGraphFourPMF +
          invHardnessParam (cycleGraph 4) *
            probMisSubOneGivenNonMIS (cycleGraph 4) cycleGraphFourPMF *
            (1 - probMIS (cycleGraph 4) cycleGraphFourPMF)) := by
  rw [frozenSamplingProb_cycleGraphFourPMF, probMIS_cycleGraphFourPMF,
    cycleGraph_four_invHardnessParam, probMisSubOneGivenNonMIS_cycleGraphFourPMF]
  norm_num

/-- Joint non-vacuity and sharpness of the repaired Theorem 2
`theorem_prob_frozen_uniform_invHardness` on `(cycleGraph 4, cycleGraphFourPMF)`. -/
theorem theorem_prob_frozen_uniform_invHardness_nonvacuous :
    (cycleGraph 4).IsSimplicialKernel ∧
      2 ≤ (cycleGraph 4).indepNum ∧
      IsValidFrozenDrawRule (cycleGraph 4) (uniformNodeFrozenProb (cycleGraph 4)) ∧
      SupportedOnIndepSets (cycleGraph 4) cycleGraphFourPMF ∧
      (∀ k : ℕ, UniformOnCard (cycleGraph 4) cycleGraphFourPMF k) ∧
      0 < probMIS (cycleGraph 4) cycleGraphFourPMF ∧
      probMIS (cycleGraph 4) cycleGraphFourPMF < 1 ∧
      0 < probMisSubOne (cycleGraph 4) cycleGraphFourPMF ∧
      (∀ M₁ ∈ misFinsets (cycleGraph 4), ∀ M₂ ∈ misFinsets (cycleGraph 4), M₁ ≠ M₂ →
        (M₁ ∩ M₂).card + 2 ≤ (cycleGraph 4).indepNum) ∧
      probMIS (cycleGraph 4) cycleGraphFourPMF +
        invHardnessParam (cycleGraph 4) *
          probMisSubOneGivenNonMIS (cycleGraph 4) cycleGraphFourPMF *
          (1 - probMIS (cycleGraph 4) cycleGraphFourPMF) =
        frozenSamplingProb cycleGraphFourPMF (uniformNodeFrozenProb (cycleGraph 4)) := by
  refine ⟨isSimplicialKernel_cycleGraph_four, by rw [cycleGraph_four_indepNum],
    isValidFrozenDrawRule_uniformNodeFrozenProb (cycleGraph 4),
    supportedOnIndepSets_cycleGraphFourPMF, uniformOnCard_cycleGraphFourPMF, ?_, ?_, ?_,
    cycleGraph_four_mis_pairwise_sep, ?_⟩
  · rw [probMIS_cycleGraphFourPMF]; norm_num
  · rw [probMIS_cycleGraphFourPMF]; norm_num
  · rw [probMisSubOne_cycleGraphFourPMF]; norm_num
  · rw [frozenSamplingProb_cycleGraphFourPMF, probMIS_cycleGraphFourPMF,
      cycleGraph_four_invHardnessParam, probMisSubOneGivenNonMIS_cycleGraphFourPMF]
    norm_num

/-! ### Part 3: Figure 2 Illustrative 8-Node Graph and 6-Node Kernel (`fig:algo_diagram`) -/

/-- The illustrative 8-node graph from Figure 2 (`fig:algo_diagram`, Section III), with 0-based
vertices `0..7` corresponding to paper labels `1..8`. -/
def fig2Graph : SimpleGraph (Fin 8) where
  Adj i j :=
    (i, j) ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (2, 6), (2, 7), (4, 7)] :
      List (Fin 8 × Fin 8)) ∨
    (j, i) ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (2, 6), (2, 7), (4, 7)] :
      List (Fin 8 × Fin 8))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> revert h <;> decide⟩

/-- Decidable adjacency instance for `fig2Graph`. -/
instance instDecidableRelFig2GraphAdj : DecidableRel fig2Graph.Adj := fun i j ↦
  inferInstanceAs (Decidable
    ((i, j) ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (2, 6), (2, 7), (4, 7)] :
      List (Fin 8 × Fin 8)) ∨
     (j, i) ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (2, 6), (2, 7), (4, 7)] :
      List (Fin 8 × Fin 8))))

/-- Adjacency characterization for `fig2Graph`. -/
@[simp]
theorem fig2Graph_adj (i j : Fin 8) :
    fig2Graph.Adj i j ↔
      (i, j) ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (2, 6), (2, 7), (4, 7)] :
        List (Fin 8 × Fin 8)) ∨
      (j, i) ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (2, 6), (2, 7), (4, 7)] :
        List (Fin 8 × Fin 8)) := by rfl

/-- Iteration 1 simplicial step on `fig2Graph`: vertex `0` (node 1) has degree `1`, is
simplicial, and `[0]` is a valid simplicial trace from `Set.univ`. -/
theorem fig2Graph_step1_simplicial :
    fig2Graph.degree 0 = 1 ∧
      fig2Graph.IsSimplicial 0 ∧
      fig2Graph.IsSimplicialTrace Set.univ [0] := by
  have hdeg : fig2Graph.degree 0 = 1 := by decide
  have hsimp : fig2Graph.IsSimplicial 0 := isSimplicial_of_degree_le_one (by omega)
  have htrace : fig2Graph.IsSimplicialTrace Set.univ [0] := by
    rw [isSimplicialTrace_cons]
    refine ⟨Set.mem_univ 0, ?_, isSimplicialTrace_nil _ _⟩
    intro x hx y hy hxy
    exfalso
    have hx1 : x.1 = 1 := by
      have h0x : fig2Graph.Adj 0 x.1 := hx
      obtain ⟨vx, hvx⟩ := x; fin_cases vx <;> simp_all
    have hy1 : y.1 = 1 := by
      have h0y : fig2Graph.Adj 0 y.1 := hy
      obtain ⟨vy, hvy⟩ := y; fin_cases vy <;> simp_all
    exact hxy (Subtype.ext (hx1.trans hy1.symm))
  exact ⟨hdeg, hsimp, htrace⟩

/-- The residual 6-node kernel obtained after removing `N[0] = {0, 1}` from `fig2Graph`. -/
def fig2Kernel :
    SimpleGraph {w : Fin 8 // w ∉ fig2Graph.setClosedNeighborSet {v | v ∈ ([0] : List (Fin 8))}} :=
  fig2Graph.induce (fig2Graph.setClosedNeighborSet {v | v ∈ ([0] : List (Fin 8))})ᶜ

/-- Definitional expansion of `fig2Kernel`. -/
theorem fig2Kernel_def :
    fig2Kernel =
      fig2Graph.induce (fig2Graph.setClosedNeighborSet {v | v ∈ ([0] : List (Fin 8))})ᶜ := by
  rfl

/-- Concrete 6-node graph on `Fin 6` representing vertices `{3, 4, 5, 6, 7, 8}` (0-based `0..5`)
of the Figure 2 kernel. -/
def fig2Kernel6 : SimpleGraph (Fin 6) where
  Adj i j :=
    (i, j) ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (0, 5), (2, 5)] : List (Fin 6 × Fin 6)) ∨
    (j, i) ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (0, 5), (2, 5)] : List (Fin 6 × Fin 6))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> revert h <;> decide⟩

/-- Decidable adjacency instance for `fig2Kernel6`. -/
instance instDecidableRelFig2Kernel6Adj : DecidableRel fig2Kernel6.Adj := fun i j ↦
  inferInstanceAs (Decidable
    ((i, j) ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (0, 5), (2, 5)] : List (Fin 6 × Fin 6)) ∨
     (j, i) ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (0, 5), (2, 5)] : List (Fin 6 × Fin 6))))

/-- Adjacency characterization for `fig2Kernel6`. -/
@[simp]
theorem fig2Kernel6_adj (i j : Fin 6) :
    fig2Kernel6.Adj i j ↔
      (i, j) ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (0, 5), (2, 5)] :
        List (Fin 6 × Fin 6)) ∨
      (j, i) ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (0, 5), (2, 5)] :
        List (Fin 6 × Fin 6)) := by rfl

private lemma mem_setClosedNeighborSet_zero_iff (w : Fin 8) :
    w ∈ fig2Graph.setClosedNeighborSet {v | v ∈ ([0] : List (Fin 8))} ↔ w = 0 ∨ w = 1 := by
  rw [fig2Graph.mem_setClosedNeighborSet]
  fin_cases w <;> simp

/-- Explicit graph isomorphism `fig2Kernel ≃g fig2Kernel6` shifting vertex indices by `-2`. -/
def fig2KernelIso : fig2Kernel ≃g fig2Kernel6 where
  toFun x := ⟨x.1.val - 2, by have hx := (mem_setClosedNeighborSet_zero_iff x.1).not.mp x.2; omega⟩
  invFun y := ⟨⟨y.val + 2, by omega⟩, by
    rw [mem_setClosedNeighborSet_zero_iff]; fin_cases y <;> decide⟩
  left_inv x := by
    have hx := (mem_setClosedNeighborSet_zero_iff x.1).not.mp x.2
    ext; dsimp; omega
  right_inv y := by ext; dsimp; omega
  map_rel_iff' := by
    intro a b
    have ha := (mem_setClosedNeighborSet_zero_iff a.1).not.mp a.2
    have hb := (mem_setClosedNeighborSet_zero_iff b.1).not.mp b.2
    rcases a with ⟨va, _⟩; rcases b with ⟨vb, _⟩
    change fig2Kernel6.Adj ⟨va.val - 2, _⟩ ⟨vb.val - 2, _⟩ ↔ fig2Graph.Adj va vb
    fin_cases va <;> fin_cases vb <;> simp_all

/-- `fig2Kernel6` is an irreducible simplicial kernel. -/
theorem fig2Kernel6_isSimplicialKernel : fig2Kernel6.IsSimplicialKernel := by
  rw [isSimplicialKernel_iff]
  intro v hv
  fin_cases v
  · exact absurd (hv (x := 1) (y := 4) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hv (x := 0) (y := 2) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hv (x := 1) (y := 3) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hv (x := 2) (y := 4) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hv (x := 0) (y := 3) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hv (x := 0) (y := 2) (by decide) (by decide) (by decide)) (by decide)

/-- The residual Figure 2 kernel `fig2Kernel` is an irreducible simplicial kernel. -/
theorem fig2Kernel_isSimplicialKernel : fig2Kernel.IsSimplicialKernel :=
  (fig2KernelIso.isSimplicialKernel_iff).mpr fig2Kernel6_isSimplicialKernel

private lemma fig2Kernel6_card_le_three {I : Finset (Fin 6)}
    (hI : fig2Kernel6.IsIndepSet (I : Set (Fin 6))) : I.card ≤ 3 := by
  have h05 := inter_pair_card_le_one hI (by decide : fig2Kernel6.Adj 0 5)
  have h12 := inter_pair_card_le_one hI (by decide : fig2Kernel6.Adj 1 2)
  have h34 := inter_pair_card_le_one hI (by decide : fig2Kernel6.Adj 3 4)
  have hunion : ({0, 5} : Finset (Fin 6)) ∪ {1, 2} ∪ {3, 4} = Finset.univ := by decide
  calc I.card
      = (I ∩ ({0, 5} ∪ {1, 2} ∪ {3, 4})).card := by rw [hunion, Finset.inter_univ]
    _ = ((I ∩ {0, 5} ∪ I ∩ {1, 2}) ∪ I ∩ {3, 4}).card := by
        simp only [Finset.inter_union_distrib_left]
    _ ≤ (I ∩ {0, 5} ∪ I ∩ {1, 2}).card + (I ∩ {3, 4}).card := Finset.card_union_le _ _
    _ ≤ ((I ∩ {0, 5}).card + (I ∩ {1, 2}).card) + (I ∩ {3, 4}).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 3 := by omega

/-- `fig2Kernel6.indepNum = 3`. -/
theorem fig2Kernel6_indepNum : fig2Kernel6.indepNum = 3 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM⟩ := fig2Kernel6.maximumIndepSet_exists
    rw [← fig2Kernel6.maximumIndepSet_card_eq_indepNum M hM]
    exact fig2Kernel6_card_le_three hM.isIndepSet
  · have hind : fig2Kernel6.IsIndepSet (({1, 3, 5} : Finset (Fin 6)) : Set (Fin 6)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact (hxy rfl).elim | decide
    simpa [show ({1, 3, 5} : Finset (Fin 6)).card = 3 by decide] using hind.card_le_indepNum

/-- The maximum independent sets of `fig2Kernel6` are `{1, 3, 5}` (paper `{4, 6, 8}`) and
`{1, 4, 5}` (paper `{4, 7, 8}`). -/
theorem fig2Kernel6_misFinsets :
    misFinsets fig2Kernel6 = ({{1, 3, 5}, {1, 4, 5}} : Finset (Finset (Fin 6))) := by
  ext I
  rw [mem_misFinsets]
  constructor
  · intro hI
    have hcard : I.card = 3 :=
      (fig2Kernel6.maximumIndepSet_card_eq_indepNum I hI).trans fig2Kernel6_indepNum
    have h05 := inter_pair_card_le_one hI.isIndepSet (by decide : fig2Kernel6.Adj 0 5)
    have h12 := inter_pair_card_le_one hI.isIndepSet (by decide : fig2Kernel6.Adj 1 2)
    have h34 := inter_pair_card_le_one hI.isIndepSet (by decide : fig2Kernel6.Adj 3 4)
    have hunion : ({0, 5} : Finset (Fin 6)) ∪ {1, 2} ∪ {3, 4} = Finset.univ := by decide
    have hle : I.card ≤ (I ∩ {0, 5}).card + (I ∩ {1, 2}).card + (I ∩ {3, 4}).card := by
      calc I.card
          = (I ∩ ({0, 5} ∪ {1, 2} ∪ {3, 4})).card := by rw [hunion, Finset.inter_univ]
        _ = ((I ∩ {0, 5} ∪ I ∩ {1, 2}) ∪ I ∩ {3, 4}).card := by
            simp only [Finset.inter_union_distrib_left]
        _ ≤ (I ∩ {0, 5} ∪ I ∩ {1, 2}).card + (I ∩ {3, 4}).card := Finset.card_union_le _ _
        _ ≤ (I ∩ {0, 5}).card + (I ∩ {1, 2}).card + (I ∩ {3, 4}).card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by omega : (I ∩ {0, 5}).card = 1)
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (by omega : (I ∩ {1, 2}).card = 1)
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (by omega : (I ∩ {3, 4}).card = 1)
    have ha_mem := Finset.mem_inter.mp (by rw [ha]; exact Finset.mem_singleton_self a)
    have hb_mem := Finset.mem_inter.mp (by rw [hb]; exact Finset.mem_singleton_self b)
    have hc_mem := Finset.mem_inter.mp (by rw [hc]; exact Finset.mem_singleton_self c)
    have ha2 := ha_mem.2; have hb2 := hb_mem.2; have hc2 := hc_mem.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha2 hb2 hc2
    have hab : a ≠ b := by rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl <;> decide
    have hac : a ≠ c := by rcases ha2 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> decide
    have hbc : b ≠ c := by rcases hb2 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> decide
    have hIeq : I = {a, b, c} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;>
          first | exact ha_mem.1 | exact hb_mem.1 | exact hc_mem.1
      · rw [hcard, Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    have hn_ab := hI.isIndepSet (Finset.mem_coe.mpr ha_mem.1) (Finset.mem_coe.mpr hb_mem.1) hab
    have hn_ac := hI.isIndepSet (Finset.mem_coe.mpr ha_mem.1) (Finset.mem_coe.mpr hc_mem.1) hac
    have hn_bc := hI.isIndepSet (Finset.mem_coe.mpr hb_mem.1) (Finset.mem_coe.mpr hc_mem.1) hbc
    subst hIeq
    rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl <;> rcases hc2 with rfl | rfl <;>
      first
        | exact (hn_ab (by decide)).elim | exact (hn_ac (by decide)).elim
        | exact (hn_bc (by decide)).elim | decide
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hind : fig2Kernel6.IsIndepSet (I : Set (Fin 6)) := by
      rcases hmem with rfl | rfl <;>
        · intro x hx y hy hxy
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            first | exact (hxy rfl).elim | decide
    have hcard : I.card = 3 := by rcases hmem with rfl | rfl <;> decide
    exact ⟨hind, fun _ hT ↦ hcard ▸ fig2Kernel6_card_le_three hT⟩

/-- `misDegeneracy fig2Kernel6 = 2`. -/
theorem fig2Kernel6_misDegeneracy : misDegeneracy fig2Kernel6 = 2 := by
  rw [misDegeneracy_def, fig2Kernel6_misFinsets]; decide

/-- `misSubOneDegeneracy fig2Kernel6 = 8`. -/
theorem fig2Kernel6_misSubOneDegeneracy : misSubOneDegeneracy fig2Kernel6 = 8 := by
  let pairs : Finset (Fin 6 × Fin 6) :=
    Finset.univ.filter fun p : Fin 6 × Fin 6 ↦ p.1 < p.2 ∧ ¬ fig2Kernel6.Adj p.1 p.2
  have himg :
      misSubOneFinsets fig2Kernel6 = pairs.image (fun p ↦ ({p.1, p.2} : Finset (Fin 6))) := by
    ext I
    rw [mem_misSubOneFinsets, fig2Kernel6_indepNum, Finset.mem_image]
    constructor
    · rintro ⟨hI, hcard⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩, rfl⟩
        exact hI (by simp) (by simp) hab
      · refine ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩, Finset.pair_comm b a⟩
        exact hI (by simp) (by simp) hab.symm
    · rintro ⟨⟨a, b⟩, hp, rfl⟩
      obtain ⟨_, hlt, hnadj⟩ := Finset.mem_filter.mp hp
      refine ⟨?_, Finset.card_pair hlt.ne⟩
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact (hxy rfl).elim | exact hnadj | exact fun h ↦ hnadj h.symm
  have hinj :
      Set.InjOn (fun p : Fin 6 × Fin 6 ↦ ({p.1, p.2} : Finset (Fin 6)))
        (pairs : Set (Fin 6 × Fin 6)) := by
    intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
    dsimp only at heq
    have h1 : a₁ < b₁ := (Finset.mem_filter.mp hp₁).2.1
    have h2 : a₂ < b₂ := (Finset.mem_filter.mp hp₂).2.1
    have hmem₁ : a₁ = a₂ ∨ a₁ = b₂ := by
      have h : a₁ ∈ ({a₂, b₂} : Finset (Fin 6)) := by rw [← heq]; simp
      simpa using h
    have hmem₂ : b₁ = a₂ ∨ b₁ = b₂ := by
      have h : b₁ ∈ ({a₂, b₂} : Finset (Fin 6)) := by rw [← heq]; simp
      simpa using h
    rcases hmem₁ with rfl | rfl <;> rcases hmem₂ with heq2 | rfl
    · exact False.elim (lt_irrefl _ (heq2 ▸ h1))
    · rfl
    · exact False.elim (lt_asymm (heq2 ▸ h1) h2)
    · exact False.elim (lt_irrefl _ h1)
  rw [misSubOneDegeneracy_def, himg, Finset.card_image_of_injOn hinj]; decide

/-- `(extendableMisSubOneFinsets fig2Kernel6).card = 5 < 6 = D_MIS · α`, confirming the Theorem 2
overcounting on `{1, 5}` (paper `{4, 8}`) in Figure 2's own kernel. -/
theorem fig2Kernel6_extendable_card : (extendableMisSubOneFinsets fig2Kernel6).card = 5 := by
  have hext :
      extendableMisSubOneFinsets fig2Kernel6 =
        ({{3, 5}, {1, 5}, {1, 3}, {4, 5}, {1, 4}} : Finset (Finset (Fin 6))) := by
    ext I
    rw [mem_extendableMisSubOneFinsets]
    constructor
    · rintro ⟨M, hM, v, hv, rfl⟩
      rw [fig2Kernel6_misFinsets] at hM
      simp only [Finset.mem_insert, Finset.mem_singleton] at hM
      rcases hM with rfl | rfl <;> fin_cases v <;>
        first | exact absurd hv (by decide) | decide
    · intro hI
      simp only [Finset.mem_insert, Finset.mem_singleton] at hI
      rcases hI with rfl | rfl | rfl | rfl | rfl
      · exact ⟨{1, 3, 5}, by rw [fig2Kernel6_misFinsets]; decide, 1, by decide, by decide⟩
      · exact ⟨{1, 3, 5}, by rw [fig2Kernel6_misFinsets]; decide, 3, by decide, by decide⟩
      · exact ⟨{1, 3, 5}, by rw [fig2Kernel6_misFinsets]; decide, 5, by decide, by decide⟩
      · exact ⟨{1, 4, 5}, by rw [fig2Kernel6_misFinsets]; decide, 1, by decide, by decide⟩
      · exact ⟨{1, 4, 5}, by rw [fig2Kernel6_misFinsets]; decide, 5, by decide, by decide⟩
  rw [hext]; decide

/-- Ground-truth in-set and out-set frozen nodes of `fig2Kernel6`: `{1, 3, 4, 5}` (paper
`{4, 6, 7, 8}`) and `{0, 2}` (paper `{3, 5}`). -/
theorem fig2Kernel6_frozenNodes :
    inSetFrozenNodes fig2Kernel6 = ({1, 3, 4, 5} : Finset (Fin 6)) ∧
      outSetFrozenNodes fig2Kernel6 = ({0, 2} : Finset (Fin 6)) := by
  have hin : inSetFrozenNodes fig2Kernel6 = ({1, 3, 4, 5} : Finset (Fin 6)) := by
    ext v; rw [mem_inSetFrozenNodes]; simp_rw [← mem_misFinsets, fig2Kernel6_misFinsets]
    fin_cases v <;> decide
  have hout : outSetFrozenNodes fig2Kernel6 = ({0, 2} : Finset (Fin 6)) := by
    ext v; rw [mem_outSetFrozenNodes, hin]; fin_cases v <;> decide
  exact ⟨hin, hout⟩

/-- Bundled summary of all Figure 2 kernel invariants on `fig2Kernel6`. -/
theorem fig2Kernel_invariants :
    fig2Kernel6.indepNum = 3 ∧
      misFinsets fig2Kernel6 = ({{1, 3, 5}, {1, 4, 5}} : Finset (Finset (Fin 6))) ∧
      misDegeneracy fig2Kernel6 = 2 ∧
      misSubOneDegeneracy fig2Kernel6 = 8 ∧
      (extendableMisSubOneFinsets fig2Kernel6).card = 5 ∧
      inSetFrozenNodes fig2Kernel6 = ({1, 3, 4, 5} : Finset (Fin 6)) ∧
      outSetFrozenNodes fig2Kernel6 = ({0, 2} : Finset (Fin 6)) :=
  ⟨fig2Kernel6_indepNum, fig2Kernel6_misFinsets, fig2Kernel6_misDegeneracy,
    fig2Kernel6_misSubOneDegeneracy, fig2Kernel6_extendable_card, fig2Kernel6_frozenNodes.1,
    fig2Kernel6_frozenNodes.2⟩

/-- Iteration 2 of Figure 2: after selecting frozen node `3` (paper node 4) and removing
`N[3] = {2, 3, 4}` (paper `{3, 4, 5}`), the remaining set `{5, 6, 7}` admits the simplicial trace
`[7, 5]` reducing to `∅`. -/
theorem fig2Graph_iteration2_simplicialTrace :
    (fig2Graph.remSet Set.univ [0]) \ fig2Graph.closedNeighborSet 3 = ({5, 6, 7} : Set (Fin 8)) ∧
      fig2Graph.IsSimplicialTrace ({5, 6, 7} : Set (Fin 8)) [7, 5] ∧
      fig2Graph.remSet ({5, 6, 7} : Set (Fin 8)) [7, 5] = ∅ := by
  have hrem0 :
      (fig2Graph.remSet Set.univ [0]) \ fig2Graph.closedNeighborSet 3 =
        ({5, 6, 7} : Set (Fin 8)) := by
    ext w
    simp only [remSet_cons, remSet_nil, Set.mem_sdiff, Set.mem_univ, true_and,
      mem_closedNeighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases w <;> decide
  have htrace : fig2Graph.IsSimplicialTrace ({5, 6, 7} : Set (Fin 8)) [7, 5] := by
    rw [isSimplicialTrace_cons]
    refine ⟨by simp, ?_, ?_⟩
    · intro x hx y hy hxy
      exfalso
      have h7x : fig2Graph.Adj 7 x.1 := hx
      have hxmem := x.2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxmem
      rcases hxmem with h | h | h <;> rw [h] at h7x <;> exact absurd h7x (by decide)
    · rw [isSimplicialTrace_cons]
      refine ⟨by simp, ?_, isSimplicialTrace_nil _ _⟩
      intro x hx y hy hxy
      exfalso
      have h5x : fig2Graph.Adj 5 x.1 := hx
      have h5y : fig2Graph.Adj 5 y.1 := hy
      have hxmem : x.1 ∈ ({5, 6, 7} : Set (Fin 8)) \ fig2Graph.closedNeighborSet 7 := x.2
      have hymem : y.1 ∈ ({5, 6, 7} : Set (Fin 8)) \ fig2Graph.closedNeighborSet 7 := y.2
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
        mem_closedNeighborSet] at hxmem hymem
      have hx6 : x.1 = 6 := by
        rcases hxmem.1 with h | h | h
        · rw [h] at h5x; exact absurd h5x (by decide)
        · exact h
        · exact (hxmem.2 (Or.inl h)).elim
      have hy6 : y.1 = 6 := by
        rcases hymem.1 with h | h | h
        · rw [h] at h5y; exact absurd h5y (by decide)
        · exact h
        · exact (hymem.2 (Or.inl h)).elim
      exact hxy (Subtype.ext (hx6.trans hy6.symm))
  have hrem2 : fig2Graph.remSet ({5, 6, 7} : Set (Fin 8)) [7, 5] = ∅ := by
    ext w
    simp only [remSet_cons, remSet_nil, Set.mem_sdiff, Set.mem_insert_iff,
      Set.mem_singleton_iff, mem_closedNeighborSet, Set.mem_empty_iff_false, iff_false]
    fin_cases w <;> decide
  exact ⟨hrem0, htrace, hrem2⟩

private lemma fig2Kernel_indepNum : fig2Kernel.indepNum = 3 := by
  rw [← fig2Kernel.cliqueNum_compl, SimpleGraph.cliqueNum_congr fig2KernelIso.compl,
    fig2Kernel6.cliqueNum_compl, fig2Kernel6_indepNum]

/-- The independence number of the 8-node Figure 2 graph `fig2Graph` is `4`. -/
theorem fig2Graph_indepNum : fig2Graph.indepNum = 4 := by
  have hstep := fig2Graph_step1_simplicial.2.2.indepNum_eq_length_add_univ
  rw [List.length_singleton, ← fig2Kernel_def, fig2Kernel_indepNum] at hstep
  exact hstep

private lemma isMaximumIndepSet_fig2Graph_of_card_four {I : Finset (Fin 8)}
    (hI : fig2Graph.IsIndepSet (I : Set (Fin 8))) (hcard : I.card = 4) :
    fig2Graph.IsMaximumIndepSet I :=
  ⟨hI, fun _ hT ↦ hcard ▸ fig2Graph_indepNum ▸ hT.card_le_indepNum⟩

/-- `I* = {0, 3, 5, 7}` (paper `{1, 4, 6, 8}`) and the two Figure 2(e) swap portfolios
`{1, 3, 5, 7}` (`1 ↔ 2`) and `{0, 3, 6, 7}` (`6 ↔ 7`) are all maximum independent sets of
`fig2Graph` of size `4`, together with Iteration 2's simplicial reduction. -/
theorem fig2Graph_iteration2_and_mis :
    ((fig2Graph.remSet Set.univ [0]) \ fig2Graph.closedNeighborSet 3 =
        ({5, 6, 7} : Set (Fin 8)) ∧
      fig2Graph.IsSimplicialTrace ({5, 6, 7} : Set (Fin 8)) [7, 5] ∧
      fig2Graph.remSet ({5, 6, 7} : Set (Fin 8)) [7, 5] = ∅) ∧
    fig2Graph.indepNum = 4 ∧
    fig2Graph.IsMaximumIndepSet ({0, 3, 5, 7} : Finset (Fin 8)) ∧
    fig2Graph.IsMaximumIndepSet ({1, 3, 5, 7} : Finset (Fin 8)) ∧
    fig2Graph.IsMaximumIndepSet ({0, 3, 6, 7} : Finset (Fin 8)) := by
  have h1 : fig2Graph.IsMaximumIndepSet ({0, 3, 5, 7} : Finset (Fin 8)) := by
    refine isMaximumIndepSet_fig2Graph_of_card_four ?_ (by decide)
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first | exact (hxy rfl).elim | decide
  have h2 : fig2Graph.IsMaximumIndepSet ({1, 3, 5, 7} : Finset (Fin 8)) := by
    refine isMaximumIndepSet_fig2Graph_of_card_four ?_ (by decide)
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first | exact (hxy rfl).elim | decide
  have h3 : fig2Graph.IsMaximumIndepSet ({0, 3, 6, 7} : Finset (Fin 8)) := by
    refine isMaximumIndepSet_fig2Graph_of_card_four ?_ (by decide)
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first | exact (hxy rfl).elim | decide
  exact ⟨fig2Graph_iteration2_simplicialTrace, fig2Graph_indepNum, h1, h2, h3⟩

end Papers.arxiv_2607_01037
