module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thieu Khang Nguyen, Thu Huong Dang,
   Truong-Son Hy, "A Hybrid Matheuristic Framework for the Chinese Postman Problem with
   Load-Dependent Costs", arXiv:2607.22542v1, https://arxiv.org/abs/2607.22542. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2607_22542.Defs
public import Papers.arxiv_2607_22542.DynamicProgramming
public import Papers.arxiv_2607_22542.TourDecomposition
public import Papers.arxiv_2607_22542.Witnesses

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Ant Colony Optimization for the Chinese Postman Problem with Load-Dependent Costs

Formalization of the Ant Colony Optimization (ACO) metaheuristic for CPP-LC, corresponding to
Section 4 of Thieu Khang Nguyen, Thu Huong Dang, and Truong-Son Hy,
*"A Hybrid Matheuristic Framework for the Chinese Postman Problem with Load-Dependent Costs"*
(`arXiv:2607.22542v1`, `main.tex`).

## Main declarations

- **State space**: `AcoState`, `acoStartVertex`, `acoEndVertex`,
  `card_dart_eq_two_mul_card_edgeFinset`, `card_acoState`.
- **Attractiveness & transition probabilities**: `acoAttractivenessRadicand`, `acoAttractiveness`,
  `acoAttractiveness_nonneg`, `acoAttractiveness_radicand_nonneg`,
  `acoAttractiveness_pos_of_len_pos`, `acoUnvisited`, `card_acoUnvisited`, `acoTransitionWeight`,
  `acoTransitionProb`, `sum_acoTransitionProb_eq_one`, `acoTransitionWeight_pos`.
- **Sampling, pheromone update, & ACO loop**: `acoSelectByThreshold`, `acoRouletteChoose`,
  `exists_unvisited_dart_of_transitionWeight_pos`, `acoSampleStep`, `acoSampleStep_roulette_mem`,
  `acoSampleRoute`, `acoSampleRoute_length`, `acoSampleRoute_perm_edges`, `acoEdgeUsed`,
  `acoPheromoneDeposit`, `acoPheromoneUpdate`, `acoPheromoneUpdate_pos`,
  `acoPheromoneUpdate_le_of_cost_lb`, `acoPheromoneSeq_le_geometric`, `acoRunState`, `acoRun`,
  `acoRun_perm_edges`, `dpCost_acoRun_le_init`, `tourOptVal_le_dpCost_acoRun`,
  `acoRunState_pheromone_pos`, `acoRunState_pheromone_le_geometric`.

## Source correspondence

Anchored to `main.tex`, Section 4 (`main.tex:548-643`):
state space `\mathcal{S}` (`AcoState`, `card_acoState`), transition
probabilities Eq. (20) (`main.tex:561-563`; `acoUnvisited`, `acoTransitionWeight`,
`acoTransitionProb`, `sum_acoTransitionProb_eq_one`), attractiveness
Eqs. (21)–(22) (`main.tex:568-577`; `acoAttractiveness`), sampling
Algorithm 6 (`main.tex:624-642`; `acoSampleRoute`), pheromone update Eq. (23) (`main.tex:581-584`;
`acoPheromoneDeposit`, `acoPheromoneUpdate`), and Algorithm 5 (`main.tex:600-622`; `acoRun`).

## Formalization Notes

`acoTransitionProb` and `acoPheromoneDeposit` guard division by zero when total weight or route
cost is nonpositive, and `acoSampleRoute` / `acoRun` parameterize the randomized ant selector
(`choose`) and initial incumbent sequence (`initSeq`) explicitly. See
`README.md#formalization-notes` for full details.
-/

public section

namespace Papers.arxiv_2607_22542

section StateSpace

/-- ACO state space on `G`: `none` is the depot state and `some d` is directed dart `d`. -/
abbrev AcoState {V : Type*} (G : SimpleGraph V) := Option G.Dart

/-- Start vertex associated with an ACO state (`I.depot` for `none`, `d.fst` for `some d`). -/
@[expose]
def acoStartVertex {V : Type*} {G : SimpleGraph V} (I : CppLcInstance G) : AcoState G → V
  | none => I.depot | some d => d.fst

/-- End vertex associated with an ACO state (`I.depot` for `none`, `d.snd` for `some d`). -/
@[expose]
def acoEndVertex {V : Type*} {G : SimpleGraph V} (I : CppLcInstance G) : AcoState G → V
  | none => I.depot | some d => d.snd

@[simp, grind =] lemma acoStartVertex_none {V : Type*} {G : SimpleGraph V} (I : CppLcInstance G) :
    acoStartVertex I none = I.depot := rfl
@[simp, grind =] lemma acoStartVertex_some {V : Type*} {G : SimpleGraph V} (I : CppLcInstance G)
    (d : G.Dart) : acoStartVertex I (some d) = d.fst := rfl
@[simp, grind =] lemma acoEndVertex_none {V : Type*} {G : SimpleGraph V} (I : CppLcInstance G) :
    acoEndVertex I none = I.depot := rfl
@[simp, grind =] lemma acoEndVertex_some {V : Type*} {G : SimpleGraph V} (I : CppLcInstance G)
    (d : G.Dart) : acoEndVertex I (some d) = d.snd := rfl

/-- The number of directed darts on a finite simple graph equals twice its edge count. -/
theorem card_dart_eq_two_mul_card_edgeFinset {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] : Fintype.card G.Dart = 2 * G.edgeFinset.card :=
  G.dart_card_eq_twice_card_edges

/-- The ACO state space on a finite graph with `m` edges has cardinality `2m + 1`. -/
theorem card_acoState {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    Fintype.card (AcoState G) = 2 * G.edgeFinset.card + 1 :=
  Fintype.card_option.trans (by rw [card_dart_eq_two_mul_card_edgeFinset G])

end StateSpace

section Attractiveness

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- Radicand inside ACO move attractiveness from state `s` to state `t`. -/
noncomputable def acoAttractivenessRadicand (I : CppLcInstance G) (D : V → V → ℝ) :
    AcoState G → AcoState G → ℝ
  | _, none => 0
  | some d, some d' => (I.curbWeight + I.demand d'.edge) * D d.snd d'.fst +
      (I.curbWeight + I.demand d'.edge / 2) * I.len d'.edge
  | none, some d' => (I.curbWeight + I.totalDemand) * D I.depot d'.fst +
      (I.curbWeight + I.totalDemand - I.demand d'.edge / 2) * I.len d'.edge

/-- A priori ACO move attractiveness from `s` to `t` under distances `D` (`0` at `none`). -/
@[expose]
noncomputable def acoAttractiveness (I : CppLcInstance G) (D : V → V → ℝ) :
    AcoState G → AcoState G → ℝ
  | _, none => 0
  | some d, some d' => Real.sqrt ((I.curbWeight + I.demand d'.edge) * D d.snd d'.fst +
      (I.curbWeight + I.demand d'.edge / 2) * I.len d'.edge)
  | none, some d' => Real.sqrt ((I.curbWeight + I.totalDemand) * D I.depot d'.fst +
      (I.curbWeight + I.totalDemand - I.demand d'.edge / 2) * I.len d'.edge)

@[simp, grind =] lemma acoAttractiveness_none_right (I : CppLcInstance G) (D : V → V → ℝ)
    (s : AcoState G) : acoAttractiveness I D s none = 0 := by cases s <;> rfl

lemma acoAttractiveness_some_some (I : CppLcInstance G) (D : V → V → ℝ) (d d' : G.Dart) :
    acoAttractiveness I D (some d) (some d') =
      Real.sqrt ((I.curbWeight + I.demand d'.edge) * D d.snd d'.fst +
        (I.curbWeight + I.demand d'.edge / 2) * I.len d'.edge) := rfl

lemma acoAttractiveness_none_some (I : CppLcInstance G) (D : V → V → ℝ) (d' : G.Dart) :
    acoAttractiveness I D none (some d') =
      Real.sqrt ((I.curbWeight + I.totalDemand) * D I.depot d'.fst +
        (I.curbWeight + I.totalDemand - I.demand d'.edge / 2) * I.len d'.edge) := rfl

lemma acoAttractiveness_eq_sqrt_radicand (I : CppLcInstance G) (D : V → V → ℝ)
    (s t : AcoState G) :
    acoAttractiveness I D s t = Real.sqrt (acoAttractivenessRadicand I D s t) := by
  cases s <;> cases t <;>
    simp [acoAttractiveness_none_right I, acoAttractiveness_some_some I,
      acoAttractiveness_none_some I, acoAttractivenessRadicand]

/-- ACO move attractiveness is everywhere nonnegative. -/
theorem acoAttractiveness_nonneg (I : CppLcInstance G) (D : V → V → ℝ) (s t : AcoState G) :
    0 ≤ acoAttractiveness I D s t :=
  acoAttractiveness_eq_sqrt_radicand I D s t ▸ Real.sqrt_nonneg _

private lemma demand_le_totalDemand (I : CppLcInstance G) (d : G.Dart) :
    I.demand d.edge ≤ I.totalDemand :=
  I.totalDemand_def ▸ Finset.single_le_sum
    (fun e he ↦ I.demand_nonneg e (SimpleGraph.mem_edgeFinset.mp he))
    (SimpleGraph.mem_edgeFinset.mpr d.edge_mem)

/-- Whenever `D` is nonnegative, the attractiveness radicand is nonnegative. -/
theorem acoAttractiveness_radicand_nonneg (I : CppLcInstance G) {D : V → V → ℝ}
    (hD : ∀ u v, 0 ≤ D u v) (s t : AcoState G) : 0 ≤ acoAttractivenessRadicand I D s t := by
  cases s <;> cases t with
  | none => simp [acoAttractivenessRadicand]
  | some d' =>
    have := I.demand_nonneg d'.edge d'.edge_mem; have := demand_le_totalDemand I d'
    have := I.curbWeight_nonneg; have := I.totalDemand_nonneg
    exact add_nonneg (mul_nonneg (by linarith) (hD _ _))
      (mul_nonneg (by linarith) (I.len_nonneg d'.edge d'.edge_mem))

/-- Move attractiveness toward `some d'` is strictly positive when `D ≥ 0`, `I.len d'.edge > 0`,
and `I.curbWeight + I.demand d'.edge / 2 > 0`. -/
theorem acoAttractiveness_pos_of_len_pos (I : CppLcInstance G) {D : V → V → ℝ}
    (hD : ∀ u v, 0 ≤ D u v) (s : AcoState G) {d' : G.Dart}
    (hlen : 0 < I.len d'.edge) (hw : 0 < I.curbWeight + I.demand d'.edge / 2) :
    0 < acoAttractiveness I D s (some d') := by
  rw [acoAttractiveness_eq_sqrt_radicand, Real.sqrt_pos]
  have hd := I.demand_nonneg d'.edge d'.edge_mem; have hdQ := demand_le_totalDemand I d'
  cases s with
  | none =>
    have := mul_nonneg (add_nonneg I.curbWeight_nonneg I.totalDemand_nonneg) (hD I.depot d'.fst)
    have := mul_pos (by linarith : 0 < I.curbWeight + I.totalDemand - I.demand d'.edge / 2) hlen
    change 0 < _ + _; linarith
  | some d =>
    have := mul_nonneg (add_nonneg I.curbWeight_nonneg hd) (hD d.snd d'.fst)
    have := mul_pos hw hlen; change 0 < _ + _; linarith

end Attractiveness

section TransitionProbabilities

variable {V : Type*}

/-- Set of unvisited directed edge states whose underlying edge is outside `visited`. -/
@[expose]
def acoUnvisited (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (visited : Finset (Sym2 V)) : Finset (AcoState G) :=
  (Finset.univ.filter (fun d : G.Dart ↦ d.edge ∉ visited)).image some

lemma acoUnvisited_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (visited : Finset (Sym2 V)) : acoUnvisited G visited =
      (Finset.univ.filter (fun d : G.Dart ↦ d.edge ∉ visited)).image some := rfl

@[simp, grind =] lemma mem_acoUnvisited_some {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {visited : Finset (Sym2 V)} {d : G.Dart} :
    some d ∈ acoUnvisited G visited ↔ d.edge ∉ visited := by simp [acoUnvisited]

@[simp] lemma notMem_acoUnvisited_none {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {visited : Finset (Sym2 V)} :
    (none : AcoState G) ∉ acoUnvisited G visited := by simp [acoUnvisited]

/-- Number of unvisited directed states equals twice the number of unvisited edges. -/
theorem card_acoUnvisited (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {visited : Finset (Sym2 V)} (hsub : visited ⊆ G.edgeFinset) :
    (acoUnvisited G visited).card = 2 * (G.edgeFinset.card - visited.card) := by
  rw [acoUnvisited_def, Finset.card_image_of_injective _ (Option.some_injective _)]
  rw [Finset.card_eq_sum_card_fiberwise (f := SimpleGraph.Dart.edge) (t := G.edgeFinset \ visited)
    (fun d hd ↦ Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr d.edge_mem,
      (Finset.mem_filter.mp hd).2⟩)]
  have hfib : ∀ e ∈ G.edgeFinset \ visited, (Finset.filter (fun d : G.Dart ↦ d.edge = e)
      (Finset.univ.filter (fun d : G.Dart ↦ d.edge ∉ visited))).card = 2 := fun e he ↦ by
    have : Finset.filter (fun d : G.Dart ↦ d.edge = e)
        (Finset.univ.filter (fun d : G.Dart ↦ d.edge ∉ visited)) =
        Finset.univ.filter (fun d : G.Dart ↦ d.edge = e) := by
      ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (Finset.mem_sdiff.mp he).2, h⟩⟩
    rw [this]
    exact G.dart_edge_fiber_card e (SimpleGraph.mem_edgeFinset.mp (Finset.sdiff_subset he))
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm,
    Finset.card_sdiff_of_subset hsub]

lemma acoUnvisited_nonempty_of_ssubset (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {visited : Finset (Sym2 V)} (hvis : visited ⊂ G.edgeFinset) :
    (acoUnvisited G visited).Nonempty := by
  obtain ⟨e, heG, he_not⟩ := Finset.exists_of_ssubset hvis
  induction e using Sym2.ind with | _ u v =>
    exact ⟨some ⟨(u, v), SimpleGraph.mem_edgeFinset.mp heG⟩, mem_acoUnvisited_some.mpr he_not⟩

variable {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Total transition weight `∑_{t' ∈ U(s)} τ_{st'} η_{st'}` normalizing `acoTransitionProb`. -/
@[expose]
noncomputable def acoTransitionWeight (τ η : AcoState G → AcoState G → ℝ)
    (visited : Finset (Sym2 V)) (s : AcoState G) : ℝ :=
  ∑ t' ∈ acoUnvisited G visited, τ s t' * η s t'

lemma acoTransitionWeight_def (τ η : AcoState G → AcoState G → ℝ)
    (visited : Finset (Sym2 V)) (s : AcoState G) :
    acoTransitionWeight τ η visited s = ∑ t' ∈ acoUnvisited G visited, τ s t' * η s t' := rfl

/-- Transition probability `p(t ∣ s)` over unvisited states, returning `0` outside
`acoUnvisited G visited` or when total weight is nonpositive. -/
@[expose]
noncomputable def acoTransitionProb (τ η : AcoState G → AcoState G → ℝ)
    (visited : Finset (Sym2 V)) (s t : AcoState G) : ℝ :=
  if t ∈ acoUnvisited G visited ∧ 0 < acoTransitionWeight τ η visited s then
    (τ s t * η s t) / acoTransitionWeight τ η visited s
  else 0

lemma acoTransitionProb_def (τ η : AcoState G → AcoState G → ℝ)
    (visited : Finset (Sym2 V)) (s t : AcoState G) : acoTransitionProb τ η visited s t =
      if t ∈ acoUnvisited G visited ∧ 0 < acoTransitionWeight τ η visited s then
        (τ s t * η s t) / acoTransitionWeight τ η visited s else 0 := rfl

/-- Transition probabilities are nonnegative when `τ` and `η` are nonnegative. -/
theorem acoTransitionProb_nonneg (τ η : AcoState G → AcoState G → ℝ)
    (hτ : ∀ s' t', 0 ≤ τ s' t') (hη : ∀ s' t', 0 ≤ η s' t')
    (visited : Finset (Sym2 V)) (s t : AcoState G) : 0 ≤ acoTransitionProb τ η visited s t := by
  rw [acoTransitionProb_def]; split_ifs with h
  exacts [div_nonneg (mul_nonneg (hτ s t) (hη s t)) h.2.le, le_rfl]

/-- Transition probability to any state outside `acoUnvisited G visited` is zero. -/
theorem acoTransitionProb_eq_zero_of_notMem (τ η : AcoState G → AcoState G → ℝ)
    (visited : Finset (Sym2 V)) (s : AcoState G) {t : AcoState G}
    (ht : t ∉ acoUnvisited G visited) : acoTransitionProb τ η visited s t = 0 := by
  simp [acoTransitionProb_def, ht]

/-- Transition probabilities over unvisited states sum to `1` when total weight is positive. -/
theorem sum_acoTransitionProb_eq_one (τ η : AcoState G → AcoState G → ℝ)
    (visited : Finset (Sym2 V)) (s : AcoState G) (hw : 0 < acoTransitionWeight τ η visited s) :
    ∑ t ∈ acoUnvisited G visited, acoTransitionProb τ η visited s t = 1 := by
  have hterm : ∀ t ∈ acoUnvisited G visited, acoTransitionProb τ η visited s t =
      (τ s t * η s t) * (acoTransitionWeight τ η visited s)⁻¹ := fun t ht ↦ by
    simp [acoTransitionProb_def, ht, hw, div_eq_mul_inv]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← acoTransitionWeight_def,
    mul_inv_cancel₀ hw.ne']

/-- Every transition probability is at most `1` when `τ` and `η` are nonnegative. -/
theorem acoTransitionProb_le_one (τ η : AcoState G → AcoState G → ℝ)
    (hτ : ∀ s' t', 0 ≤ τ s' t') (hη : ∀ s' t', 0 ≤ η s' t')
    (visited : Finset (Sym2 V)) (s t : AcoState G) : acoTransitionProb τ η visited s t ≤ 1 := by
  by_cases h : t ∈ acoUnvisited G visited ∧ 0 < acoTransitionWeight τ η visited s
  · rw [← sum_acoTransitionProb_eq_one τ η visited s h.2]
    exact Finset.single_le_sum (fun t' _ ↦ acoTransitionProb_nonneg τ η hτ hη visited s t') h.1
  · simp [acoTransitionProb_def, h]

/-- Total transition weight is strictly positive when unvisited edges remain and `τ`, `η` are
strictly positive on unvisited directed states. -/
theorem acoTransitionWeight_pos (τ η : AcoState G → AcoState G → ℝ)
    (visited : Finset (Sym2 V)) (hvis : visited ⊂ G.edgeFinset) (s : AcoState G)
    (hτ : ∀ d : G.Dart, d.edge ∉ visited → 0 < τ s (some d))
    (hη : ∀ d : G.Dart, d.edge ∉ visited → 0 < η s (some d)) :
    0 < acoTransitionWeight τ η visited s := by
  rw [acoTransitionWeight_def]
  refine Finset.sum_pos (fun t' ht' ↦ ?_) (acoUnvisited_nonempty_of_ssubset G hvis)
  rcases Finset.mem_image.mp (acoUnvisited_def G visited ▸ ht') with ⟨d, hd, rfl⟩
  have hd_not : d.edge ∉ visited := (Finset.mem_filter.mp hd).2
  exact mul_pos (hτ d hd_not) (hη d hd_not)

end TransitionProbabilities

section Sampling

variable {V : Type*}

/-- Cumulative-threshold (roulette-wheel) selector along candidate list `xs`. -/
noncomputable def acoSelectByThreshold {α : Type*} (p : α → ℝ) (u : ℝ) : List α → Option α
  | [] => none
  | x :: xs => if u < p x then some x else acoSelectByThreshold p (u - p x) xs

lemma acoSelectByThreshold_mem_and_lt {α : Type*} (p : α → ℝ) :
    ∀ (xs : List α) (u : ℝ), (∀ x ∈ xs, 0 ≤ p x) → 0 ≤ u → u < (xs.map p).sum →
      ∃ x ∈ xs, acoSelectByThreshold p u xs = some x ∧ 0 < p x
  | [], _, _, _, hsum => by simp at hsum; linarith
  | x :: xs, u, hp, hu, hsum => by
    by_cases hlt : u < p x
    · exact ⟨x, List.mem_cons_self, by simp [acoSelectByThreshold, hlt], hu.trans_lt hlt⟩
    · simp only [List.map_cons, List.sum_cons] at hsum
      obtain ⟨y, hy, hsel, hpos⟩ := acoSelectByThreshold_mem_and_lt p xs (u - p x)
        (fun z hz ↦ hp z (List.mem_cons_of_mem x hz)) (sub_nonneg.mpr (le_of_not_gt hlt))
        (by linarith)
      exact ⟨y, List.mem_cons_of_mem x hy, by simp [acoSelectByThreshold, hlt, hsel], hpos⟩

/-- Roulette-wheel choice operator over `darts`, selecting the first unvisited dart whose
cumulative transition probability exceeds `u`. -/
noncomputable def acoRouletteChoose {G : SimpleGraph V} [DecidableEq V]
    (darts : List G.Dart) (u : ℝ) (p : AcoState G → ℝ) (U : Finset (AcoState G)) : Option G.Dart :=
  let cand := darts.filter (fun d ↦ decide (some d ∈ U))
  match acoSelectByThreshold (fun d ↦ p (some d)) u cand with
  | some d => some d | none => cand.head?

/-- Probability-threshold selection guarantee: when `visited ⊂ G.edgeFinset`, `τ` and `η` are
nonnegative, and `0 < acoTransitionWeight τ η visited s`, there exists an unvisited dart `d`
with strictly positive transition probability. -/
theorem exists_unvisited_dart_of_transitionWeight_pos {G : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (τ η : AcoState G → AcoState G → ℝ) (visited : Finset (Sym2 V))
    (hvis : visited ⊂ G.edgeFinset) (hτ : ∀ s' t', 0 ≤ τ s' t') (hη : ∀ s' t', 0 ≤ η s' t')
    (s : AcoState G) (hw : 0 < acoTransitionWeight τ η visited s) :
    ∃ d : G.Dart, some d ∈ acoUnvisited G visited ∧
      0 < acoTransitionProb τ η visited s (some d) := by
  obtain ⟨t, ht_mem, ht_max⟩ := Finset.exists_max_image (acoUnvisited G visited)
    (acoTransitionProb τ η visited s) (acoUnvisited_nonempty_of_ssubset G hvis)
  have hsum : (1 : ℝ) ≤ (acoUnvisited G visited).card • acoTransitionProb τ η visited s t := by
    rw [← sum_acoTransitionProb_eq_one τ η visited s hw]
    exact Finset.sum_le_card_nsmul _ _ _ fun t' ht' ↦ ht_max t' ht'
  have hpos : 0 < acoTransitionProb τ η visited s t := by
    rcases eq_or_lt_of_le (acoTransitionProb_nonneg τ η hτ hη visited s t) with h0 | hpos
    · rw [← h0, smul_zero] at hsum; linarith
    · exact hpos
  rcases Finset.mem_image.mp (acoUnvisited_def G visited ▸ ht_mem) with ⟨d, _, rfl⟩
  exact ⟨d, ht_mem, hpos⟩

variable {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Single ant sampling step applying `choose` to `acoTransitionProb τ η visited s` and
`acoUnvisited G visited` with an unvisited-dart validity guard. -/
noncomputable def acoSampleStep (choose : (AcoState G → ℝ) → Finset (AcoState G) → Option G.Dart)
    (τ η : AcoState G → AcoState G → ℝ) (visited : Finset (Sym2 V)) (s : AcoState G) :
    Option G.Dart :=
  let fallback : Option G.Dart :=
    if h : (Finset.univ.filter (fun d' : G.Dart ↦ d'.edge ∉ visited)).Nonempty then
      some (Classical.choose h)
    else none
  match choose (acoTransitionProb τ η visited s) (acoUnvisited G visited) with
  | some d => if d.edge ∉ visited then some d else fallback
  | none => fallback

private lemma acoSampleStep_spec (choose : (AcoState G → ℝ) → Finset (AcoState G) → Option G.Dart)
    (τ η : AcoState G → AcoState G → ℝ) {visited : Finset (Sym2 V)}
    (hvis : visited ⊂ G.edgeFinset) (s : AcoState G) :
    ∃ d : G.Dart, acoSampleStep choose τ η visited s = some d ∧ d.edge ∉ visited := by
  obtain ⟨t₀, ht₀⟩ := acoUnvisited_nonempty_of_ssubset G hvis
  rcases Finset.mem_image.mp (acoUnvisited_def G visited ▸ ht₀) with ⟨d₀, hd₀, _⟩
  have hne : (Finset.univ.filter (fun d' : G.Dart ↦ d'.edge ∉ visited)).Nonempty := ⟨d₀, hd₀⟩
  have hch : (Classical.choose hne).edge ∉ visited :=
    (Finset.mem_filter.mp (Classical.choose_spec hne)).2
  rw [acoSampleStep]
  cases choose (acoTransitionProb τ η visited s) (acoUnvisited G visited) with
  | none => exact ⟨Classical.choose hne, by simp [hne], hch⟩
  | some d => by_cases hd : d.edge ∉ visited <;> [exact ⟨d, by simp [hd], hd⟩;
      exact ⟨Classical.choose hne, by simp [hd, hne], hch⟩]

private lemma sum_toFinset_le_sum_map {α : Type*} [DecidableEq α] (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) : ∀ xs : List α, ∑ x ∈ xs.toFinset, f x ≤ (xs.map f).sum
  | [] => by simp
  | x :: xs => by
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases hx : x ∈ xs.toFinset
    · rw [Finset.insert_eq_of_mem hx]; linarith [sum_toFinset_le_sum_map f hf xs, hf x]
    · rw [Finset.sum_insert hx]; linarith [sum_toFinset_le_sum_map f hf xs]

/-- When `darts` covers every dart of `G`, `0 ≤ u < 1`, `τ ≥ 0`, `η ≥ 0`, and total transition
weight is positive, `acoSampleStep (acoRouletteChoose darts u)` selects an unvisited dart with
strictly positive transition probability. -/
theorem acoSampleStep_roulette_mem (darts : List G.Dart) (hcov : ∀ d : G.Dart, d ∈ darts)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (τ η : AcoState G → AcoState G → ℝ)
    (hτ : ∀ s' t', 0 ≤ τ s' t') (hη : ∀ s' t', 0 ≤ η s' t')
    (visited : Finset (Sym2 V)) (s : AcoState G) (hw : 0 < acoTransitionWeight τ η visited s) :
    ∃ d : G.Dart, d.edge ∉ visited ∧
      acoSampleStep (acoRouletteChoose darts u) τ η visited s = some d ∧
      0 < acoTransitionProb τ η visited s (some d) := by
  let p := acoTransitionProb τ η visited s
  let cand := darts.filter (fun d ↦ decide (some d ∈ acoUnvisited G visited))
  have hsub : acoUnvisited G visited ⊆ cand.toFinset.image some := fun t ht ↦ by
    rcases Finset.mem_image.mp (acoUnvisited_def G visited ▸ ht) with ⟨d, _, rfl⟩
    exact Finset.mem_image.mpr ⟨d, List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨hcov d, decide_eq_true ht⟩), rfl⟩
  have hsum_le : (1 : ℝ) ≤ (cand.map (fun d ↦ p (some d))).sum := by
    rw [← sum_acoTransitionProb_eq_one τ η visited s hw]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
      acoTransitionProb_nonneg τ η hτ hη visited s _).trans ?_
    rw [Finset.sum_image (fun a _ b _ h ↦ Option.some_injective _ h)]
    exact sum_toFinset_le_sum_map (fun d ↦ p (some d))
      (fun d ↦ acoTransitionProb_nonneg τ η hτ hη visited s (some d)) cand
  obtain ⟨d, hd_cand, hsel, hpos⟩ := acoSelectByThreshold_mem_and_lt (fun d ↦ p (some d)) cand u
    (fun d _ ↦ acoTransitionProb_nonneg τ η hτ hη visited s (some d)) hu0 (hu1.trans_le hsum_le)
  have hd_not : d.edge ∉ visited :=
    mem_acoUnvisited_some.mp (of_decide_eq_true (List.mem_filter.mp hd_cand).2)
  have hch : acoRouletteChoose darts u p (acoUnvisited G visited) = some d := by
    change (match acoSelectByThreshold (fun x ↦ p (some x)) u cand with
      | some x => some x | none => cand.head?) = some d
    rw [hsel]
  refine ⟨d, hd_not, ?_, hpos⟩; rw [acoSampleStep, hch]; simp [hd_not]

/-- Recursive helper constructing `r` remaining dart transitions from state `s` and `visited`. -/
noncomputable def acoSampleRouteAux
    (choose : ℕ → (AcoState G → ℝ) → Finset (AcoState G) → Option G.Dart)
    (τ η : AcoState G → AcoState G → ℝ) :
    ℕ → ℕ → AcoState G → Finset (Sym2 V) → List G.Dart
  | 0, _, _, _ => []
  | r + 1, step, s, visited =>
    match acoSampleStep (choose step) τ η visited s with
    | none => []
    | some d => d :: acoSampleRouteAux choose τ η r (step + 1) (some d) (insert d.edge visited)

variable (G) in
/-- Ant sampling procedure constructing an `m`-step covering dart sequence from `none`. -/
noncomputable def acoSampleRoute
    (choose : ℕ → (AcoState G → ℝ) → Finset (AcoState G) → Option G.Dart)
    (τ η : AcoState G → AcoState G → ℝ) : List G.Dart :=
  acoSampleRouteAux choose τ η G.edgeFinset.card 0 none ∅

private lemma acoSampleRouteAux_length_and_perm
    (choose : ℕ → (AcoState G → ℝ) → Finset (AcoState G) → Option G.Dart)
    (τ η : AcoState G → AcoState G → ℝ) :
    ∀ (r step : ℕ) (s : AcoState G) (visited : Finset (Sym2 V)),
      visited ⊆ G.edgeFinset → r + visited.card = G.edgeFinset.card →
      (acoSampleRouteAux choose τ η r step s visited).length = r ∧
      ((acoSampleRouteAux choose τ η r step s visited).map SimpleGraph.Dart.edge).Perm
        (G.edgeFinset \ visited).toList
  | 0, _, _, visited, hsub, hcard => by
    have : G.edgeFinset \ visited = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr
      (Finset.eq_of_subset_of_card_le hsub (by omega)).symm.subset
    simp [acoSampleRouteAux, this]
  | r + 1, step, s, visited, hsub, hcard => by
    have hvis : visited ⊂ G.edgeFinset :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by rw [heq] at hcard; omega⟩
    obtain ⟨d, hstep, hd_not⟩ := acoSampleStep_spec (choose step) τ η hvis s
    obtain ⟨ih_len, ih_perm⟩ := acoSampleRouteAux_length_and_perm choose τ η r (step + 1)
      (some d) (insert d.edge visited)
      (Finset.insert_subset (SimpleGraph.mem_edgeFinset.mpr d.edge_mem) hsub)
      (by rw [Finset.card_insert_of_notMem hd_not]; omega)
    have hperm : (d.edge :: (G.edgeFinset \ insert d.edge visited).toList).Perm
        (G.edgeFinset \ visited).toList := by
      refine (List.perm_ext_iff_of_nodup
        (List.nodup_cons.mpr ⟨by simp, Finset.nodup_toList _⟩) (Finset.nodup_toList _)).mpr ?_
      intro e; simp only [List.mem_cons, Finset.mem_toList, Finset.mem_sdiff, Finset.mem_insert]
      exact ⟨fun h ↦ h.elim (fun he ↦ he ▸ ⟨SimpleGraph.mem_edgeFinset.mpr d.edge_mem, hd_not⟩)
          fun ⟨h1, h2⟩ ↦ ⟨h1, fun hv ↦ h2 (Or.inr hv)⟩,
        fun ⟨h1, h2⟩ ↦ (eq_or_ne e d.edge).elim Or.inl fun hn ↦ Or.inr ⟨h1, fun hv ↦ hv.elim hn h2⟩⟩
    exact ⟨by simp [acoSampleRouteAux, hstep, ih_len], by
      simp only [acoSampleRouteAux, hstep, List.map_cons]
      exact (List.Perm.cons d.edge ih_perm).trans hperm⟩

variable (G) in
/-- Any sampled ant route has length equal to `G.edgeFinset.card`. -/
theorem acoSampleRoute_length
    (choose : ℕ → (AcoState G → ℝ) → Finset (AcoState G) → Option G.Dart)
    (τ η : AcoState G → AcoState G → ℝ) :
    (acoSampleRoute G choose τ η).length = G.edgeFinset.card :=
  (acoSampleRouteAux_length_and_perm choose τ η G.edgeFinset.card 0 none ∅
    (Finset.empty_subset _) (by simp)).1

variable (G) in
/-- The undirected edges of any sampled ant route permute `G.edgeFinset.toList`. -/
theorem acoSampleRoute_perm_edges
    (choose : ℕ → (AcoState G → ℝ) → Finset (AcoState G) → Option G.Dart)
    (τ η : AcoState G → AcoState G → ℝ) :
    ((acoSampleRoute G choose τ η).map SimpleGraph.Dart.edge).Perm G.edgeFinset.toList := by
  rw [acoSampleRoute]
  simpa using (acoSampleRouteAux_length_and_perm choose τ η G.edgeFinset.card 0 none ∅
    (Finset.empty_subset _) (by simp)).2

end Sampling

section PheromoneAndAlgorithm

variable {V : Type*}

/-- Predicate holding when transition `(s, t)` appears in the state path of `L` from `none`. -/
@[expose]
def acoEdgeUsed {G : SimpleGraph V} (L : List G.Dart) (s t : AcoState G) : Prop :=
  (s, t) ∈ List.zip (none :: L.map some) (L.map some)

lemma acoEdgeUsed_def {G : SimpleGraph V} (L : List G.Dart) (s t : AcoState G) :
    acoEdgeUsed L s t = ((s, t) ∈ List.zip (none :: L.map some) (L.map some)) := rfl

lemma acoEdgeUsed_iff {G : SimpleGraph V} (L : List G.Dart) (s t : AcoState G) :
    acoEdgeUsed L s t ↔ (s, t) ∈ List.zip (none :: L.map some) (L.map some) := Iff.rfl

@[simp] lemma acoEdgeUsed_nil {G : SimpleGraph V} (s t : AcoState G) :
    acoEdgeUsed ([] : List G.Dart) s t ↔ False := by simp [acoEdgeUsed_def]

/-- Amount of pheromone deposited on transition `(s, t)` by ant sequence `L`: `C / √(dpCost I D L)`
when `(s, t)` is used and `0 < dpCost I D L`, and `0` otherwise. -/
noncomputable def acoPheromoneDeposit {G : SimpleGraph V} (I : CppLcInstance G) (D : V → V → ℝ)
    (C : ℝ) (L : List G.Dart) (s t : AcoState G) : ℝ := by
  classical
  exact if acoEdgeUsed L s t ∧ 0 < dpCost I D L then C / Real.sqrt (dpCost I D L) else 0

lemma acoPheromoneDeposit_of_pos {G : SimpleGraph V} (I : CppLcInstance G) (D : V → V → ℝ)
    (C : ℝ) {L : List G.Dart} {s t : AcoState G} (hused : acoEdgeUsed L s t)
    (hpos : 0 < dpCost I D L) : acoPheromoneDeposit I D C L s t = C / Real.sqrt (dpCost I D L) := by
  classical
  change (if acoEdgeUsed L s t ∧ 0 < dpCost I D L then C / Real.sqrt (dpCost I D L) else 0) = _
  simp [hused, hpos]

lemma acoPheromoneDeposit_of_not {G : SimpleGraph V} (I : CppLcInstance G) (D : V → V → ℝ)
    (C : ℝ) {L : List G.Dart} {s t : AcoState G} (h : ¬(acoEdgeUsed L s t ∧ 0 < dpCost I D L)) :
    acoPheromoneDeposit I D C L s t = 0 := by
  classical
  change (if acoEdgeUsed L s t ∧ 0 < dpCost I D L then C / Real.sqrt (dpCost I D L) else 0) = 0
  simp [h]

/-- Pheromone deposit is nonnegative whenever `0 ≤ C`. -/
theorem acoPheromoneDeposit_nonneg {G : SimpleGraph V} (I : CppLcInstance G) (D : V → V → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (L : List G.Dart) (s t : AcoState G) :
    0 ≤ acoPheromoneDeposit I D C L s t := by
  classical
  by_cases h : acoEdgeUsed L s t ∧ 0 < dpCost I D L
  · rw [acoPheromoneDeposit_of_pos I D C h.1 h.2]; exact div_nonneg hC (Real.sqrt_nonneg _)
  · rw [acoPheromoneDeposit_of_not I D C h]

/-- Updated pheromone matrix `(1 - ρ) τ_{st} + ∑_a Δτ^a_{st}`. -/
@[expose]
noncomputable def acoPheromoneUpdate {G : SimpleGraph V} (I : CppLcInstance G) (D : V → V → ℝ)
    (ρ C : ℝ) (ants : List (List G.Dart)) (τ : AcoState G → AcoState G → ℝ)
    (s t : AcoState G) : ℝ :=
  (1 - ρ) * τ s t + (ants.map (fun L ↦ acoPheromoneDeposit I D C L s t)).sum

lemma acoPheromoneUpdate_def {G : SimpleGraph V} (I : CppLcInstance G) (D : V → V → ℝ)
    (ρ C : ℝ) (ants : List (List G.Dart)) (τ : AcoState G → AcoState G → ℝ) (s t : AcoState G) :
    acoPheromoneUpdate I D ρ C ants τ s t =
      (1 - ρ) * τ s t + (ants.map (fun L ↦ acoPheromoneDeposit I D C L s t)).sum := rfl

/-- Pheromone levels stay strictly positive after update when `ρ < 1`, `0 ≤ C`, and `τ > 0`. -/
theorem acoPheromoneUpdate_pos {G : SimpleGraph V} (I : CppLcInstance G) (D : V → V → ℝ)
    {ρ C : ℝ} (hρ : ρ < 1) (hC : 0 ≤ C) (ants : List (List G.Dart))
    {τ : AcoState G → AcoState G → ℝ} (hτ : ∀ s' t', 0 < τ s' t') (s t : AcoState G) :
    0 < acoPheromoneUpdate I D ρ C ants τ s t := by
  rw [acoPheromoneUpdate_def]
  have hsum : 0 ≤ (ants.map (fun L ↦ acoPheromoneDeposit I D C L s t)).sum :=
    List.sum_nonneg fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨L, _, rfl⟩; exact acoPheromoneDeposit_nonneg I D hC L s t
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hρ) (hτ s t)) hsum

private lemma list_map_sum_le_mul {α : Type*} (f : α → ℝ) (b : ℝ) :
    ∀ (xs : List α), (∀ x ∈ xs, f x ≤ b) → (xs.map f).sum ≤ (xs.length : ℝ) * b
  | [], _ => by simp
  | x :: xs, hx => by
    have := hx x List.mem_cons_self
    have := list_map_sum_le_mul f b xs fun y hy ↦ hx y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]; linarith

/-- Single-step pheromone upper bound when every ant sequence has cost at least `0 < zMin`. -/
theorem acoPheromoneUpdate_le_of_cost_lb {G : SimpleGraph V} (I : CppLcInstance G)
    (D : V → V → ℝ) (ρ : ℝ) {C zMin : ℝ} (hC : 0 ≤ C) (hz : 0 < zMin)
    (ants : List (List G.Dart)) (hants : ∀ L ∈ ants, zMin ≤ dpCost I D L)
    (τ : AcoState G → AcoState G → ℝ) (s t : AcoState G) :
    acoPheromoneUpdate I D ρ C ants τ s t ≤
      (1 - ρ) * τ s t + (ants.length : ℝ) * (C / Real.sqrt zMin) := by
  rw [acoPheromoneUpdate_def]
  refine add_le_add_right (list_map_sum_le_mul _ _ ants fun L hL ↦ ?_) _
  classical
  by_cases h : acoEdgeUsed L s t ∧ 0 < dpCost I D L
  · rw [acoPheromoneDeposit_of_pos I D C h.1 h.2]
    exact div_le_div_of_nonneg_left hC (Real.sqrt_pos.mpr hz) (Real.sqrt_le_sqrt (hants L hL))
  · rw [acoPheromoneDeposit_of_not I D C h]; exact div_nonneg hC (Real.sqrt_nonneg _)

/-- Multi-iteration geometric bound for any sequence obeying `τ (k + 1) ≤ (1 - ρ) * τ k + B`
with `0 < ρ ≤ 1` and initial value `ε`. -/
theorem acoPheromoneSeq_le_geometric {ρ ε B : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (τ : ℕ → ℝ) (h0 : τ 0 = ε) (hstep : ∀ k, τ (k + 1) ≤ (1 - ρ) * τ k + B) :
    ∀ k : ℕ, τ k ≤ (1 - ρ) ^ k * ε + (1 - (1 - ρ) ^ k) * (B / ρ)
  | 0 => by simp [h0]
  | k + 1 => by
    have ih := acoPheromoneSeq_le_geometric hρ_pos hρ_le τ h0 hstep k
    calc τ (k + 1) ≤ (1 - ρ) * τ k + B := hstep k
      _ ≤ (1 - ρ) * ((1 - ρ) ^ k * ε + (1 - (1 - ρ) ^ k) * (B / ρ)) + B :=
        add_le_add_left (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hρ_le)) B
      _ = (1 - ρ) ^ (k + 1) * ε + (1 - (1 - ρ) ^ (k + 1)) * (B / ρ) := by
        have hne : ρ ≠ 0 := hρ_pos.ne'; field_simp; ring

/-- Update the incumbent best dart sequence across a list of ant routes via `dpCost I D`. -/
noncomputable def acoUpdateBest {G : SimpleGraph V} (I : CppLcInstance G) (D : V → V → ℝ) :
    List G.Dart → List (List G.Dart) → List G.Dart
  | best, [] => best
  | best, L :: Ls =>
    acoUpdateBest I D (if dpCost I D L < dpCost I D best then L else best) Ls

private lemma dpCost_acoUpdateBest_le {G : SimpleGraph V} (I : CppLcInstance G) (D : V → V → ℝ) :
    ∀ (ants : List (List G.Dart)) (best : List G.Dart),
      dpCost I D (acoUpdateBest I D best ants) ≤ dpCost I D best
  | [], _ => le_rfl
  | L :: Ls, best => by
    rw [acoUpdateBest]; refine (dpCost_acoUpdateBest_le I D Ls _).trans ?_
    split_ifs with h <;> [exact h.le; exact le_rfl]

private lemma acoUpdateBest_perm_edges {G : SimpleGraph V} (I : CppLcInstance G) (D : V → V → ℝ)
    {t : List (Sym2 V)} :
    ∀ (ants : List (List G.Dart)) (best : List G.Dart),
      (best.map SimpleGraph.Dart.edge).Perm t →
      (∀ L ∈ ants, (L.map SimpleGraph.Dart.edge).Perm t) →
      ((acoUpdateBest I D best ants).map SimpleGraph.Dart.edge).Perm t
  | [], _, hb, _ => hb
  | L :: Ls, best, hb, hants => by
    rw [acoUpdateBest]
    refine acoUpdateBest_perm_edges I D Ls _ ?_ (fun L' hL' ↦ hants L' (List.mem_cons_of_mem L hL'))
    split_ifs <;> [exact hants L List.mem_cons_self; exact hb]

private lemma orientedTailCost_cons_cons' {G : SimpleGraph V} (I : CppLcInstance G) (D : V → V → ℝ)
    (d₁ d₂ : G.Dart) (L'' : List G.Dart) (dir : Fin (d₁ :: d₂ :: L'').length → Bool) :
    orientedTailCost I D (d₁ :: d₂ :: L'') dir =
      I.serviceCost d₁.edge (suffixDemand I (d₁ :: d₂ :: L'')) +
        D (orientedDart d₁ (dir 0)).snd (orientedDart d₂ (dir 1)).fst *
          (I.curbWeight + suffixDemand I (d₂ :: L'')) +
        orientedTailCost I D (d₂ :: L'') (fun k ↦ dir k.succ) := by
  rw [orientedTailCost_def]; dsimp only [List.length_cons]
  rw [Fin.sum_univ_succ, orientedTailCost_def]; congr 1
  · simp [add_assoc]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Fin.val_succ, orientedDart_edge, Fin.getElem_fin]
    have hd1 : (d₁ :: d₂ :: L'')[k.val + 1]'(Nat.succ_lt_succ k.isLt) =
        (d₂ :: L'')[k.val]'k.isLt := rfl
    simp_rw [hd1, show (d₁ :: d₂ :: L'').drop (k.val + 1) = (d₂ :: L'').drop k.val from rfl,
      show (d₁ :: d₂ :: L'').drop (k.val + 1 + 1) = (d₂ :: L'').drop (k.val + 1) from rfl]
    split_ifs with h1 h2
    exacts [rfl, absurd (Nat.lt_of_succ_lt_succ h1) h2,
      absurd (Nat.succ_lt_succ ‹_›) h1, rfl]

private noncomputable def scheduledWalkCost {G : SimpleGraph V} [DecidableRel G.Adj]
    (I : CppLcInstance G) (u : V) : (L' : List G.Dart) → (Fin L'.length → Bool) → ℝ
  | [], _ => I.shortestDist u I.depot * I.curbWeight
  | d :: L'', dir =>
    let d' := orientedDart d (dir 0)
    I.shortestDist u d'.fst * (I.curbWeight + suffixDemand I (d :: L'')) +
      I.serviceCost d'.edge (suffixDemand I (d :: L'')) +
      scheduledWalkCost I d'.snd L'' (fun k ↦ dir k.succ)

private lemma scheduledWalkCost_cons_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (I : CppLcInstance G) (u : V) (d : G.Dart) (L'' : List G.Dart)
    (dir : Fin (d :: L'').length → Bool) :
    scheduledWalkCost I u (d :: L'') dir =
      I.shortestDist u (orientedDart d (dir 0)).fst *
          (I.curbWeight + suffixDemand I (d :: L'')) +
        orientedTailCost I I.shortestDist (d :: L'') dir := by
  induction L'' generalizing u d with
  | nil => simp [scheduledWalkCost, orientedTailCost_def, add_assoc]
  | cons d₂ L''' ih =>
    rw [scheduledWalkCost, ih _ d₂ (fun k ↦ dir k.succ), orientedTailCost_cons_cons']
    have hfst : (orientedDart d₂ (dir (Fin.succ 0))).fst = (orientedDart d₂ (dir 1)).fst := rfl
    rw [orientedDart_edge, hfst]; ring

variable {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Recursive ACO iteration loop executing `k` remaining iterations from index `iter`. -/
noncomputable def acoRunAux (I : CppLcInstance G) (D : V → V → ℝ) (ρ C : ℝ) (pMax : ℕ)
    (choose : ℕ → ℕ → ℕ → (AcoState G → ℝ) → Finset (AcoState G) → Option G.Dart)
    (η : AcoState G → AcoState G → ℝ) :
    ℕ → ℕ → List G.Dart → (AcoState G → AcoState G → ℝ) →
      List G.Dart × (AcoState G → AcoState G → ℝ)
  | 0, _, best, τ => (best, τ)
  | k + 1, iter, best, τ =>
    let ants := (List.range pMax).map (fun a ↦ acoSampleRoute G (choose iter a) τ η)
    acoRunAux I D ρ C pMax choose η k (iter + 1) (acoUpdateBest I D best ants)
      (acoPheromoneUpdate I D ρ C ants τ)

/-- Final state `(bestSeq, finalPheromone)` produced by `kMax` ACO iterations starting from
`initSeq` and uniform pheromone `ε`. -/
noncomputable def acoRunState (I : CppLcInstance G) (D : V → V → ℝ) (ρ ε C : ℝ) (kMax pMax : ℕ)
    (choose : ℕ → ℕ → ℕ → (AcoState G → ℝ) → Finset (AcoState G) → Option G.Dart)
    (initSeq : List G.Dart) : List G.Dart × (AcoState G → AcoState G → ℝ) :=
  acoRunAux I D ρ C pMax choose (acoAttractiveness I D) kMax 0 initSeq (fun _ _ ↦ ε)

/-- Best covering dart sequence returned by `kMax` iterations of the ACO algorithm. -/
noncomputable def acoRun (I : CppLcInstance G) (D : V → V → ℝ) (ρ ε C : ℝ) (kMax pMax : ℕ)
    (choose : ℕ → ℕ → ℕ → (AcoState G → ℝ) → Finset (AcoState G) → Option G.Dart)
    (initSeq : List G.Dart) : List G.Dart :=
  (acoRunState I D ρ ε C kMax pMax choose initSeq).1

private lemma acoRunAux_perm (I : CppLcInstance G) (D : V → V → ℝ) (ρ C : ℝ) (pMax : ℕ)
    (choose : ℕ → ℕ → ℕ → (AcoState G → ℝ) → Finset (AcoState G) → Option G.Dart)
    (η : AcoState G → AcoState G → ℝ) :
    ∀ (k iter : ℕ) (best : List G.Dart) (τ : AcoState G → AcoState G → ℝ),
      (best.map SimpleGraph.Dart.edge).Perm G.edgeFinset.toList →
      ((acoRunAux I D ρ C pMax choose η k iter best τ).1.map SimpleGraph.Dart.edge).Perm
        G.edgeFinset.toList
  | 0, _, _, _, hperm => hperm
  | k + 1, iter, best, τ, hperm => by
    rw [acoRunAux]
    refine acoRunAux_perm I D ρ C pMax choose η k (iter + 1) _ _
      (acoUpdateBest_perm_edges I D _ best hperm fun L hL ↦ ?_)
    rcases List.mem_map.mp hL with ⟨a, _, rfl⟩; exact acoSampleRoute_perm_edges G _ τ η

private lemma dpCost_acoRunAux_le (I : CppLcInstance G) (D : V → V → ℝ) (ρ C : ℝ) (pMax : ℕ)
    (choose : ℕ → ℕ → ℕ → (AcoState G → ℝ) → Finset (AcoState G) → Option G.Dart)
    (η : AcoState G → AcoState G → ℝ) :
    ∀ (k iter : ℕ) (best : List G.Dart) (τ : AcoState G → AcoState G → ℝ),
      dpCost I D (acoRunAux I D ρ C pMax choose η k iter best τ).1 ≤ dpCost I D best
  | 0, _, _, _ => le_rfl
  | k + 1, iter, best, τ => by
    rw [acoRunAux]
    exact (dpCost_acoRunAux_le I D ρ C pMax choose η k (iter + 1) _ _).trans
      (dpCost_acoUpdateBest_le I D _ best)

/-- If `initSeq` covers every edge of `G` once, then so does the sequence returned by `acoRun`. -/
theorem acoRun_perm_edges (I : CppLcInstance G) (D : V → V → ℝ) (ρ ε C : ℝ) (kMax pMax : ℕ)
    (choose : ℕ → ℕ → ℕ → (AcoState G → ℝ) → Finset (AcoState G) → Option G.Dart)
    {initSeq : List G.Dart}
    (hinit : (initSeq.map SimpleGraph.Dart.edge).Perm G.edgeFinset.toList) :
    ((acoRun I D ρ ε C kMax pMax choose initSeq).map SimpleGraph.Dart.edge).Perm
      G.edgeFinset.toList :=
  acoRunAux_perm I D ρ C pMax choose (acoAttractiveness I D) kMax 0 initSeq (fun _ _ ↦ ε) hinit

/-- The DP cost of the sequence returned by `acoRun` never exceeds `dpCost I D initSeq`. -/
theorem dpCost_acoRun_le_init (I : CppLcInstance G) (D : V → V → ℝ) (ρ ε C : ℝ) (kMax pMax : ℕ)
    (choose : ℕ → ℕ → ℕ → (AcoState G → ℝ) → Finset (AcoState G) → Option G.Dart)
    (initSeq : List G.Dart) :
    dpCost I D (acoRun I D ρ ε C kMax pMax choose initSeq) ≤ dpCost I D initSeq :=
  dpCost_acoRunAux_le I D ρ C pMax choose (acoAttractiveness I D) kMax 0 initSeq (fun _ _ ↦ ε)

private lemma walkTraversalAux_deadhead_le (I : CppLcInstance G) {u v : V} (p : G.Walk u v) :
    ∀ (c : ℝ) (sAct sSch : Finset (Sym2 V)) (lAct lSch : ℝ),
      sSch ⊆ sAct → sAct ⊆ G.edgeFinset →
      lAct + ∑ e ∈ sAct, I.demand e = I.totalDemand →
      lSch + ∑ e ∈ sSch, I.demand e = I.totalDemand →
      let res := walkTraversalAux I (c, sAct, lAct) p.darts
      res.1 ≤ c + p.weight I.adjLen * (I.curbWeight + lSch) ∧ sSch ⊆ res.2.1 ∧
        res.2.1 ⊆ G.edgeFinset ∧ res.2.2 + ∑ e ∈ res.2.1, I.demand e = I.totalDemand := by
  induction p with
  | nil => intro c sAct sSch lAct _ hss hsa hla _; simp [hss, hsa, hla]
  | @cons a b _ hadj q ih =>
    intro c sAct sSch lAct lSch hss hsa hla hls
    let d : G.Dart := ⟨(a, b), hadj⟩
    have := Finset.sum_le_sum_of_subset_of_nonneg hss
      fun e he _ ↦ I.demand_nonneg e (SimpleGraph.mem_edgeFinset.mp (hsa he))
    have hload_le : lAct ≤ lSch := by linarith
    have hlen_nn : 0 ≤ I.len s(a, b) := I.len_adj_nonneg hadj
    by_cases hd : d.edge ∈ sAct
    · obtain ⟨ic, iss, isa, ila⟩ :=
        ih (c + I.deadheadCost d.edge lAct) sAct sSch lAct lSch hss hsa hla hls
      have hstep : I.deadheadCost d.edge lAct ≤ I.adjLen a b * (I.curbWeight + lSch) := by
        rw [I.deadheadCost_def, I.adjLen_of_adj hadj]
        exact mul_le_mul_of_nonneg_left (add_le_add_right hload_le _) hlen_nn
      rw [SimpleGraph.Walk.darts_cons, walkTraversalAux_cons_mem I _ _ _ hd,
        SimpleGraph.Walk.weight_cons]
      exact ⟨ic.trans (by linarith), iss, isa, ila⟩
    · have hla' : lAct - I.demand d.edge + ∑ e ∈ insert d.edge sAct, I.demand e = I.totalDemand :=
        by rw [Finset.sum_insert hd]; linarith
      obtain ⟨ic, iss, isa, ila⟩ := ih (c + I.serviceCost d.edge lAct) (insert d.edge sAct)
        sSch (lAct - I.demand d.edge) lSch (hss.trans (Finset.subset_insert _ _))
        (Finset.insert_subset (SimpleGraph.mem_edgeFinset.mpr d.edge_mem) hsa) hla' hls
      have hstep : I.serviceCost d.edge lAct ≤ I.adjLen a b * (I.curbWeight + lSch) := by
        rw [I.serviceCost_def, I.adjLen_of_adj hadj]
        exact mul_le_mul_of_nonneg_left (by linarith [I.demand_nonneg d.edge d.edge_mem]) hlen_nn
      rw [SimpleGraph.Walk.darts_cons, walkTraversalAux_cons_notMem I _ _ _ hd,
        SimpleGraph.Walk.weight_cons]
      exact ⟨ic.trans (by linarith), iss, isa, ila⟩

private lemma walkTraversalAux_single_service_le (I : CppLcInstance G) (d : G.Dart) (c : ℝ)
    (sAct sSch : Finset (Sym2 V)) (lAct lSch : ℝ) (hss : sSch ⊆ sAct) (hsa : sAct ⊆ G.edgeFinset)
    (hnot_sch : d.edge ∉ sSch) (hla : lAct + ∑ e ∈ sAct, I.demand e = I.totalDemand)
    (hls : lSch + ∑ e ∈ sSch, I.demand e = I.totalDemand) :
    let res := walkTraversalAux I (c, sAct, lAct) [d]
    res.1 ≤ c + I.serviceCost d.edge lSch ∧ insert d.edge sSch ⊆ res.2.1 ∧
      res.2.1 ⊆ G.edgeFinset ∧ res.2.2 + ∑ e ∈ res.2.1, I.demand e = I.totalDemand := by
  have hlen := I.len_nonneg d.edge d.edge_mem; have := I.demand_nonneg d.edge d.edge_mem
  by_cases hd : d.edge ∈ sAct
  · rw [walkTraversalAux_cons_mem I _ _ _ hd, walkTraversalAux_nil]
    have hsub := Finset.insert_subset hd hss
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun e he _ ↦ I.demand_nonneg e (SimpleGraph.mem_edgeFinset.mp (hsa he))
    rw [Finset.sum_insert hnot_sch] at this; refine ⟨?_, hsub, hsa, hla⟩
    rw [I.deadheadCost_def, I.serviceCost_def]
    linarith [mul_le_mul_of_nonneg_left
      (by linarith : I.curbWeight + lAct ≤ I.curbWeight + lSch - I.demand d.edge / 2) hlen]
  · rw [walkTraversalAux_cons_notMem I _ _ _ hd, walkTraversalAux_nil]
    have := Finset.sum_le_sum_of_subset_of_nonneg hss
      fun e he _ ↦ I.demand_nonneg e (SimpleGraph.mem_edgeFinset.mp (hsa he))
    refine ⟨?_, Finset.insert_subset_insert d.edge hss,
      Finset.insert_subset (SimpleGraph.mem_edgeFinset.mpr d.edge_mem) hsa,
      by rw [Finset.sum_insert hd]; linarith⟩
    rw [I.serviceCost_def, I.serviceCost_def]
    linarith [mul_le_mul_of_nonneg_left (by linarith :
      I.curbWeight + lAct - I.demand d.edge / 2 ≤ I.curbWeight + lSch - I.demand d.edge / 2) hlen]

private lemma exists_walk_cost_le_scheduledWalkCost (I : CppLcInstance G) (hG : G.Connected) :
    ∀ (L' : List G.Dart) (u : V) (dir : Fin L'.length → Bool)
      (c : ℝ) (sAct sSch : Finset (Sym2 V)) (lAct : ℝ),
      sSch ⊆ sAct → sAct ⊆ G.edgeFinset → lAct + ∑ e ∈ sAct, I.demand e = I.totalDemand →
      (∀ d ∈ L', d.edge ∉ sSch) → (L'.map SimpleGraph.Dart.edge).Nodup →
      suffixDemand I L' + ∑ e ∈ sSch, I.demand e = I.totalDemand →
      ∃ w : G.Walk u I.depot, (∀ d ∈ L', d.edge ∈ w.edges) ∧
        (walkTraversalAux I (c, sAct, lAct) w.darts).1 ≤ c + scheduledWalkCost I u L' dir
  | [], u, _, c, sAct, sSch, lAct, hss, hsa, hla, _, _, hls => by
    obtain ⟨p, _, hp⟩ := I.exists_isPath_weight_eq_shortestDist hG u I.depot
    rw [suffixDemand_nil, zero_add] at hls
    have hdh := walkTraversalAux_deadhead_le I p c sAct sSch lAct 0 hss hsa hla (by simpa using hls)
    exact ⟨p, fun _ hm ↦ by simp at hm, by rw [scheduledWalkCost, ← hp]; simpa using hdh.1⟩
  | d :: L'', u, dir, c, sAct, sSch, lAct, hss, hsa, hla, hnot_sch, hnodup, hls => by
    let d' := orientedDart d (dir 0)
    obtain ⟨p, _, hp⟩ := I.exists_isPath_weight_eq_shortestDist hG u d'.fst
    have hdh := walkTraversalAux_deadhead_le I p c sAct sSch lAct (suffixDemand I (d :: L''))
      hss hsa hla hls
    set st₁ := walkTraversalAux I (c, sAct, lAct) p.darts
    have hnot_d : d'.edge ∉ sSch := by simpa [d'] using hnot_sch d List.mem_cons_self
    have hsvc := walkTraversalAux_single_service_le I d' st₁.1 st₁.2.1 sSch st₁.2.2
      (suffixDemand I (d :: L'')) hdh.2.1 hdh.2.2.1 hnot_d hdh.2.2.2 hls
    set st₂ := walkTraversalAux I st₁ [d']
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hnot'' : ∀ x ∈ L'', x.edge ∉ insert d'.edge sSch := fun x hx hm ↦
      (Finset.mem_insert.mp hm).elim
        (fun heq ↦ hnodup.1 ((orientedDart_edge d (dir 0) ▸ heq) ▸ List.mem_map.mpr ⟨x, hx, rfl⟩))
        (hnot_sch x (List.mem_cons_of_mem d hx))
    have hls'' : suffixDemand I L'' + ∑ e ∈ insert d'.edge sSch, I.demand e = I.totalDemand := by
      rw [Finset.sum_insert hnot_d, orientedDart_edge]; rw [suffixDemand_cons] at hls; linarith
    obtain ⟨w'', hw''_edges, hw''_cost⟩ := exists_walk_cost_le_scheduledWalkCost I hG L'' d'.snd
      (fun k ↦ dir k.succ) st₂.1 st₂.2.1 (insert d'.edge sSch) st₂.2.2
      hsvc.2.1 hsvc.2.2.1 hsvc.2.2.2 hnot'' hnodup.2 hls''
    refine ⟨p.append (SimpleGraph.Walk.cons d'.adj w''), fun x hx ↦ ?_, ?_⟩
    · rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons, List.mem_append,
        List.mem_cons]
      exact (List.mem_cons.mp hx).elim (fun h ↦ Or.inr (Or.inl (by simp [d', h])))
        fun h ↦ Or.inr (Or.inr (hw''_edges x h))
    · have hdarts : (p.append (SimpleGraph.Walk.cons d'.adj w'')).darts =
          p.darts ++ ([d'] ++ w''.darts) := by simp [SimpleGraph.Walk.darts_append]
      rw [hdarts, walkTraversalAux_append, walkTraversalAux_append, scheduledWalkCost]
      have : st₁.1 ≤ c + I.shortestDist u d'.fst * (I.curbWeight + suffixDemand I (d :: L'')) :=
        hp ▸ hdh.1
      linarith [hsvc.1, hw''_cost]

/-- Any covering dart list `L` whose edges permute `G.edgeFinset.toList` has DP cost at least
`I.tourOptVal`. -/
theorem tourOptVal_le_dpCost_of_perm_edges (I : CppLcInstance G) (hG : G.Connected)
    {L : List G.Dart} (hperm : (L.map SimpleGraph.Dart.edge).Perm G.edgeFinset.toList) :
    I.tourOptVal ≤ dpCost I I.shortestDist L := by
  cases L with
  | nil =>
    have hempty : G.edgeFinset = ∅ := by
      have hlen := hperm.length_eq; simp at hlen; exact Finset.card_eq_zero.mp hlen.symm
    have hcov : IsCoveringTour G I.depot (SimpleGraph.Walk.nil : G.Walk I.depot I.depot) :=
      fun e he ↦ by have h := SimpleGraph.mem_edgeFinset.mpr he; rw [hempty] at h; simp at h
    have hcost : I.walkCost (SimpleGraph.Walk.nil : G.Walk I.depot I.depot) = 0 := by
      rw [I.walkCost_def, I.walkTraversal_def, SimpleGraph.Walk.darts_nil, walkTraversalAux_nil]
    rw [dpCost_nil, ← hcost]; exact I.tourOptVal_le_walkCost hcov
  | cons d L'' =>
    obtain ⟨dir, hdir⟩ := exists_dir_orientedSeqCost_eq_dpCost I I.shortestDist (d :: L'')
    have hnodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
    have hsd : suffixDemand I (d :: L'') + ∑ e ∈ (∅ : Finset (Sym2 V)), I.demand e =
        I.totalDemand := by
      have hsd_eq : ∀ Ls : List G.Dart,
          suffixDemand I Ls = ((Ls.map SimpleGraph.Dart.edge).map I.demand).sum := fun Ls ↦ by
        induction Ls with | nil => simp | cons x xs ih => simp [ih]
      have htoFin : G.edgeFinset.toList.toFinset = G.edgeFinset := by ext e; simp
      rw [Finset.sum_empty, add_zero, hsd_eq, (hperm.map I.demand).sum_eq,
        ← List.sum_toFinset _ (Finset.nodup_toList _), htoFin, I.totalDemand_def]
    obtain ⟨w, hw_edges, hw_cost⟩ := exists_walk_cost_le_scheduledWalkCost I hG (d :: L'') I.depot
      dir 0 ∅ ∅ I.totalDemand (Finset.empty_subset _) (Finset.empty_subset _) (by simp)
      (fun _ _ ↦ Finset.notMem_empty _) hnodup hsd
    have hcov : IsCoveringTour G I.depot w := fun e he ↦ by
      have hm : e ∈ (d :: L'').map SimpleGraph.Dart.edge :=
        hperm.mem_iff.mpr (Finset.mem_toList.mpr (SimpleGraph.mem_edgeFinset.mpr he))
      rcases List.mem_map.mp hm with ⟨x, hx, rfl⟩; exact hw_edges x hx
    have hwalk_le : I.walkCost w ≤ dpCost I I.shortestDist (d :: L'') := by
      rw [I.walkCost_def, I.walkTraversal_def, ← hdir, orientedSeqCost_cons]
      simpa [scheduledWalkCost_cons_eq] using hw_cost
    exact (I.tourOptVal_le_walkCost hcov).trans hwalk_le

/-- The sequence returned by `acoRun` with shortest-path distances has DP cost bounded below by
`I.tourOptVal`. -/
theorem tourOptVal_le_dpCost_acoRun (I : CppLcInstance G) (hm : 0 < G.edgeFinset.card)
    (hG : G.Connected) (ρ ε C : ℝ) (kMax pMax : ℕ)
    (choose : ℕ → ℕ → ℕ → (AcoState G → ℝ) → Finset (AcoState G) → Option G.Dart)
    {initSeq : List G.Dart}
    (hinit : (initSeq.map SimpleGraph.Dart.edge).Perm G.edgeFinset.toList) :
    I.tourOptVal ≤
      dpCost I I.shortestDist (acoRun I I.shortestDist ρ ε C kMax pMax choose initSeq) := by
  have hperm := acoRun_perm_edges I I.shortestDist ρ ε C kMax pMax choose hinit
  cases hL : acoRun I I.shortestDist ρ ε C kMax pMax choose initSeq with
  | nil => have hlen := hperm.length_eq; rw [hL] at hlen; simp at hlen; omega
  | cons d L'' => exact tourOptVal_le_dpCost_of_perm_edges I hG (hL ▸ hperm)

/-- Pheromone matrix after `acoRunState` stays strictly positive when `ρ < 1`, `0 ≤ C`, `0 < ε`. -/
theorem acoRunState_pheromone_pos (I : CppLcInstance G) (D : V → V → ℝ) {ρ ε C : ℝ}
    (hρ : ρ < 1) (hε : 0 < ε) (hC : 0 ≤ C) (kMax pMax : ℕ)
    (choose : ℕ → ℕ → ℕ → (AcoState G → ℝ) → Finset (AcoState G) → Option G.Dart)
    (initSeq : List G.Dart) (s t : AcoState G) :
    0 < (acoRunState I D ρ ε C kMax pMax choose initSeq).2 s t := by
  have haux : ∀ (k iter : ℕ) (best : List G.Dart) (τ : AcoState G → AcoState G → ℝ),
      (∀ s' t', 0 < τ s' t') → ∀ s' t',
      0 < (acoRunAux I D ρ C pMax choose (acoAttractiveness I D) k iter best τ).2 s' t' := by
    intro k; induction k with
    | zero => intro _ _ _ hτ s' t'; exact hτ s' t'
    | succ k ih =>
      intro iter best τ hτ s' t'; rw [acoRunAux]
      exact ih _ _ _ (acoPheromoneUpdate_pos I D hρ hC _ hτ) s' t'
  exact haux kMax 0 initSeq (fun _ _ ↦ ε) (fun _ _ ↦ hε) s t

private lemma acoRunAux_succ_eq (I : CppLcInstance G) (D : V → V → ℝ) (ρ C : ℝ) (pMax : ℕ)
    (choose : ℕ → ℕ → ℕ → (AcoState G → ℝ) → Finset (AcoState G) → Option G.Dart)
    (η : AcoState G → AcoState G → ℝ) :
    ∀ (m iter : ℕ) (b : List G.Dart) (τ : AcoState G → AcoState G → ℝ),
      acoRunAux I D ρ C pMax choose η (m + 1) iter b τ =
        let prev := acoRunAux I D ρ C pMax choose η m iter b τ
        let ants := (List.range pMax).map (fun a ↦ acoSampleRoute G (choose (iter + m) a) prev.2 η)
        (acoUpdateBest I D prev.1 ants, acoPheromoneUpdate I D ρ C ants prev.2)
  | 0, _, _, _ => by simp [acoRunAux]
  | m + 1, iter, b, τ => by
    change acoRunAux I D ρ C pMax choose η (m + 1) (iter + 1) _ _ = _
    rw [acoRunAux_succ_eq I D ρ C pMax choose η m (iter + 1)]
    simp only [Nat.add_assoc, Nat.add_comm 1 m, acoRunAux]

/-- Multi-iteration geometric pheromone upper bound on `(acoRunState I I.shortestDist ...).2 s t`
under a positive tour cost lower bound `0 < zMin ≤ I.tourOptVal`. -/
theorem acoRunState_pheromone_le_geometric (I : CppLcInstance G) (hG : G.Connected) {ρ ε C zMin : ℝ}
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1) (hC : 0 ≤ C) (hz : 0 < zMin) (hz_le : zMin ≤ I.tourOptVal)
    (kMax pMax : ℕ) (choose : ℕ → ℕ → ℕ → (AcoState G → ℝ) → Finset (AcoState G) → Option G.Dart)
    (initSeq : List G.Dart) (s t : AcoState G) :
    (acoRunState I I.shortestDist ρ ε C kMax pMax choose initSeq).2 s t ≤
      (1 - ρ) ^ kMax * ε +
        (1 - (1 - ρ) ^ kMax) * (((pMax : ℝ) * (C / Real.sqrt zMin)) / ρ) := by
  let stateAt : ℕ → List G.Dart × (AcoState G → AcoState G → ℝ) := fun k ↦
    acoRunAux I I.shortestDist ρ C pMax choose (acoAttractiveness I I.shortestDist)
      k 0 initSeq (fun _ _ ↦ ε)
  refine acoPheromoneSeq_le_geometric hρ_pos hρ_le (fun k ↦ (stateAt k).2 s t) rfl ?_ kMax
  intro k
  have hrec := congrArg Prod.snd (acoRunAux_succ_eq I I.shortestDist ρ C pMax choose
    (acoAttractiveness I I.shortestDist) k 0 initSeq (fun _ _ ↦ ε))
  dsimp only [Nat.zero_add] at hrec; change (stateAt (k + 1)).2 s t ≤ _; rw [hrec]
  let ants := (List.range pMax).map
    (fun a ↦ acoSampleRoute G (choose k a) (stateAt k).2 (acoAttractiveness I I.shortestDist))
  have hants_lb : ∀ L ∈ ants, zMin ≤ dpCost I I.shortestDist L := fun L hL ↦ by
    rcases List.mem_map.mp hL with ⟨a, _, rfl⟩
    exact hz_le.trans (tourOptVal_le_dpCost_of_perm_edges I hG
      (acoSampleRoute_perm_edges G (choose k a) (stateAt k).2 _))
  have hlen : (ants.length : ℝ) = (pMax : ℝ) := by simp [ants]
  simpa [hlen] using acoPheromoneUpdate_le_of_cost_lb I I.shortestDist ρ hC hz ants hants_lb
    (stateAt k).2 s t

end PheromoneAndAlgorithm

section TriangleEvaluation

/-- Concrete oriented dart `(0, 1)` on `triangleGraph`. -/
def triD01 : triangleGraph.Dart := ⟨(0, 1), by decide⟩
/-- Concrete oriented dart `(0, 2)` on `triangleGraph`. -/
def triD02 : triangleGraph.Dart := ⟨(0, 2), by decide⟩
/-- Concrete oriented dart `(1, 2)` on `triangleGraph`. -/
def triD12 : triangleGraph.Dart := ⟨(1, 2), by decide⟩
/-- Concrete oriented dart `(1, 0)` on `triangleGraph`. -/
def triD10 : triangleGraph.Dart := ⟨(1, 0), by decide⟩
/-- Concrete oriented dart `(2, 0)` on `triangleGraph`. -/
def triD20 : triangleGraph.Dart := ⟨(2, 0), by decide⟩
/-- Concrete oriented dart `(2, 1)` on `triangleGraph`. -/
def triD21 : triangleGraph.Dart := ⟨(2, 1), by decide⟩

/-- Explicit dart ordering on `triangleGraph` used for concrete evaluation. -/
def triangleDartOrder : List triangleGraph.Dart := [triD01, triD02, triD12, triD10, triD20, triD21]

/-- Alternative covering dart sequence on `triangleGraph` serving the longest edge first. -/
def triangleAltSeq : List triangleGraph.Dart := [triD02, triD01, triD12]

private lemma triangleInstance_len_vals :
    triangleInstance.len s(0, 1) = 2 ∧ triangleInstance.len s(1, 2) = 3 ∧
    triangleInstance.len s(0, 2) = 10 := by
  have h12 : (s((1 : Fin 3), 2) = s(0, 1)) = False := eq_false (by decide)
  have h02a : (s((0 : Fin 3), 2) = s(0, 1)) = False := eq_false (by decide)
  have h02b : (s((0 : Fin 3), 2) = s(1, 2)) = False := eq_false (by decide)
  refine ⟨?_, ?_, ?_⟩
  · change (if s((0 : Fin 3), 1) = s(0, 1) then (2 : ℝ) else if s((0 : Fin 3), 1) = s(1, 2)
      then 3 else if s((0 : Fin 3), 1) = s(0, 2) then 10 else 0) = 2; simp only [↓reduceIte]
  · change (if s((1 : Fin 3), 2) = s(0, 1) then (2 : ℝ) else if s((1 : Fin 3), 2) = s(1, 2)
      then 3 else if s((1 : Fin 3), 2) = s(0, 2) then 10 else 0) = 3; simp only [h12, ↓reduceIte]
  · change (if s((0 : Fin 3), 2) = s(0, 1) then (2 : ℝ) else if s((0 : Fin 3), 2) = s(1, 2)
      then 3 else if s((0 : Fin 3), 2) = s(0, 2) then 10 else 0) = 10
    simp only [h02a, h02b, ↓reduceIte]

private lemma triangleInstance_demand_vals :
    triangleInstance.demand s(0, 1) = 3 ∧ triangleInstance.demand s(1, 2) = 1 ∧
    triangleInstance.demand s(0, 2) = 2 := by
  have h12 : (s((1 : Fin 3), 2) = s(0, 1)) = False := eq_false (by decide)
  have h02a : (s((0 : Fin 3), 2) = s(0, 1)) = False := eq_false (by decide)
  have h02b : (s((0 : Fin 3), 2) = s(1, 2)) = False := eq_false (by decide)
  refine ⟨?_, ?_, ?_⟩
  · change (if s((0 : Fin 3), 1) = s(0, 1) then (3 : ℝ) else if s((0 : Fin 3), 1) = s(1, 2)
      then 1 else if s((0 : Fin 3), 1) = s(0, 2) then 2 else 0) = 3; simp only [↓reduceIte]
  · change (if s((1 : Fin 3), 2) = s(0, 1) then (3 : ℝ) else if s((1 : Fin 3), 2) = s(1, 2)
      then 1 else if s((1 : Fin 3), 2) = s(0, 2) then 2 else 0) = 1; simp only [h12, ↓reduceIte]
  · change (if s((0 : Fin 3), 2) = s(0, 1) then (3 : ℝ) else if s((0 : Fin 3), 2) = s(1, 2)
      then 1 else if s((0 : Fin 3), 2) = s(0, 2) then 2 else 0) = 2
    simp only [h02a, h02b, ↓reduceIte]

private lemma triangleInstance_totalDemand_val : triangleInstance.totalDemand = 6 := by
  rw [CppLcInstance.totalDemand_def]
  have hset : triangleGraph.edgeFinset = {s(0, 1), s(1, 2), s(0, 2)} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  obtain ⟨hd01, hd12, hd02⟩ := triangleInstance_demand_vals; rw [hd01, hd12, hd02]; norm_num

/-- Exact attractiveness evaluation on `triangleInstance`: moving from `none` to `(1, 0)` equals
`√25 = 5`. -/
theorem acoAttractiveness_triangleInstance_none_one_zero :
    acoAttractiveness triangleInstance triangleInstance.shortestDist none (some triD10) = 5 := by
  rw [acoAttractiveness_none_some]
  have hdepot : triangleInstance.depot = 0 := rfl; have hW : triangleInstance.curbWeight = 1 := rfl
  have hedge : triD10.edge = s(0, 1) := by decide
  have hfst : triD10.fst = 1 := rfl
  obtain ⟨hl01, _, _⟩ := triangleInstance_len_vals
  obtain ⟨hd01, _, _⟩ := triangleInstance_demand_vals
  rw [hdepot, hW, hedge, hfst, triangleInstance_totalDemand_val, hl01, hd01,
    triangleInstance_shortestDist_zero_one]
  rw [show (1 + 6) * 2 + (1 + 6 - 3 / 2) * 2 = (5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma triangleInstance_attractiveness_pos (s : AcoState triangleGraph)
    (d : triangleGraph.Dart) :
    0 < acoAttractiveness triangleInstance triangleInstance.shortestDist s (some d) := by
  refine acoAttractiveness_pos_of_len_pos triangleInstance triangleInstance.shortestDist_nonneg
    s ?_ ?_
  · obtain ⟨hl01, hl12, hl02⟩ := triangleInstance_len_vals
    have hset : triangleGraph.edgeFinset = {s(0, 1), s(1, 2), s(0, 2)} := by decide
    have hcases : d.edge = s(0, 1) ∨ d.edge = s(1, 2) ∨ d.edge = s(0, 2) := by
      simpa [hset] using SimpleGraph.mem_edgeFinset.mpr d.edge_mem
    rcases hcases with h | h | h <;> rw [h] <;> linarith
  · have := triangleInstance.demand_nonneg d.edge d.edge_mem
    have hW : triangleInstance.curbWeight = 1 := rfl; linarith

private lemma acoSampleStep_roulette_zero
    {τ η : AcoState triangleGraph → AcoState triangleGraph → ℝ}
    (visited : Finset (Sym2 (Fin 3))) (s : AcoState triangleGraph) (d : triangleGraph.Dart)
    (ds : List triangleGraph.Dart)
    (hfilt : triangleDartOrder.filter (fun x ↦ decide (x.edge ∉ visited)) = d :: ds)
    (hpos : 0 < acoTransitionProb τ η visited s (some d)) :
    acoSampleStep (acoRouletteChoose triangleDartOrder 0) τ η visited s = some d := by
  have hfilt' : triangleDartOrder.filter
      (fun x ↦ decide (some x ∈ acoUnvisited triangleGraph visited)) = d :: ds := by
    rw [← hfilt]; congr 1; ext x; simp [mem_acoUnvisited_some]
  have hd_not : d.edge ∉ visited :=
    of_decide_eq_true (List.mem_filter.mp (hfilt ▸ List.mem_cons_self :
      d ∈ triangleDartOrder.filter (fun x ↦ decide (x.edge ∉ visited)))).2
  have hchoose : acoRouletteChoose triangleDartOrder 0 (acoTransitionProb τ η visited s)
      (acoUnvisited triangleGraph visited) = some d := by
    rw [acoRouletteChoose, hfilt']; simp [acoSelectByThreshold, hpos]
  rw [acoSampleStep, hchoose]; simp [hd_not]

/-- Concrete evaluation of `acoSampleRoute` on `triangleInstance` using `acoRouletteChoose` at
threshold `0`: for any strictly positive `τ`, sampling produces `triangleCounterSeq`. -/
theorem acoSampleRoute_triangleInstance
    (τ : AcoState triangleGraph → AcoState triangleGraph → ℝ) (hτ : ∀ s t, 0 < τ s t) :
    acoSampleRoute triangleGraph (fun _ ↦ acoRouletteChoose triangleDartOrder 0) τ
        (acoAttractiveness triangleInstance triangleInstance.shortestDist) =
      triangleCounterSeq := by
  let η := acoAttractiveness triangleInstance triangleInstance.shortestDist
  have hcard : triangleGraph.edgeFinset.card = 3 := by decide
  have hprob : ∀ (visited : Finset (Sym2 (Fin 3))) (s : AcoState triangleGraph)
      (d : triangleGraph.Dart), visited ⊂ triangleGraph.edgeFinset → d.edge ∉ visited →
      0 < acoTransitionProb τ η visited s (some d) := fun visited s d hvis hd_not ↦ by
    have hw := acoTransitionWeight_pos τ η visited hvis s (fun x _ ↦ hτ s (some x))
      (fun x _ ↦ triangleInstance_attractiveness_pos s x)
    rw [acoTransitionProb_def]
    simp only [mem_acoUnvisited_some.mpr hd_not, hw, and_self, ↓reduceIte]
    exact div_pos (mul_pos (hτ s (some d)) (triangleInstance_attractiveness_pos s d)) hw
  have h0 := acoSampleStep_roulette_zero ∅ none triD01 [triD02, triD12, triD10, triD20, triD21]
    (by decide) (hprob ∅ none triD01 (by decide) (by decide))
  have h1 := acoSampleStep_roulette_zero (insert triD01.edge ∅) (some triD01) triD02
    [triD12, triD20, triD21] (by decide)
    (hprob (insert triD01.edge ∅) (some triD01) triD02 (by decide) (by decide))
  have h2 := acoSampleStep_roulette_zero (insert triD02.edge (insert triD01.edge ∅)) (some triD02)
    triD12 [triD21] (by decide)
    (hprob (insert triD02.edge (insert triD01.edge ∅)) (some triD02) triD12 (by decide) (by decide))
  rw [acoSampleRoute, hcard, acoSampleRouteAux, h0]; dsimp only
  rw [acoSampleRouteAux, h1]; dsimp only
  rw [acoSampleRouteAux, h2]; dsimp only
  rw [acoSampleRouteAux]; rfl

private lemma dpCost_triangleAltSeq :
    dpCost triangleInstance triangleInstance.shortestDist triangleAltSeq = 191 / 2 := by
  have hdepot : triangleInstance.depot = 0 := rfl; have hW : triangleInstance.curbWeight = 1 := rfl
  obtain ⟨hl01, hl12, hl02⟩ := triangleInstance_len_vals
  obtain ⟨hd01, hd12, hd02⟩ := triangleInstance_demand_vals
  have h01 := triangleInstance_shortestDist_zero_one
  have h10 := (triangleInstance.shortestDist_symm 1 0).trans h01
  have h12 := triangleInstance_shortestDist_one_two
  have h21 := (triangleInstance.shortestDist_symm 2 1).trans h12
  have h02 := triangleInstance_shortestDist_zero_two
  have h20 := (triangleInstance.shortestDist_symm 2 0).trans h02
  have he02 : triD02.edge = s(0, 2) := by decide
  have he01 : triD01.edge = s(0, 1) := by decide
  have he12 : triD12.edge = s(1, 2) := by decide
  change dpCost triangleInstance triangleInstance.shortestDist [triD02, triD01, triD12] = 191 / 2
  simp only [dpCost_cons, dpTailCost_cons_cons, dpTailCost_singleton, suffixDemand_cons,
    suffixDemand_nil, CppLcInstance.serviceCost_def, hdepot, hW, he02, he01, he12, hl01, hl12,
    hl02, hd01, hd12, hd02]
  dsimp only [triD02, triD01, triD12]
  simp only [CppLcInstance.shortestDist_self, h01, h10, h12, h21, h02, h20]
  norm_num

/-- Concrete 2-iteration evaluation of `acoRun` on `triangleInstance` starting from
`triangleAltSeq`: ACO strictly improves the initial sequence to `triangleCounterSeq` with exact
cost `111 / 2`. -/
theorem acoRun_triangleInstance :
    let choose := fun (_ _ _ : ℕ) ↦ acoRouletteChoose triangleDartOrder 0
    let out := acoRun triangleInstance triangleInstance.shortestDist (4 / 5) (1 / 1000) 1
      2 1 choose triangleAltSeq
    out = triangleCounterSeq ∧
    dpCost triangleInstance triangleInstance.shortestDist out = 111 / 2 ∧
    dpCost triangleInstance triangleInstance.shortestDist out <
      dpCost triangleInstance triangleInstance.shortestDist triangleAltSeq := by
  intro choose out
  have hlt : dpCost triangleInstance triangleInstance.shortestDist triangleCounterSeq <
      dpCost triangleInstance triangleInstance.shortestDist triangleAltSeq := by
    rw [dpCost_triangleCounterSeq, dpCost_triangleAltSeq]; norm_num
  have hτ0 : ∀ s t : AcoState triangleGraph, 0 < (fun _ _ ↦ (1 / 1000 : ℝ)) s t :=
    fun _ _ ↦ by norm_num
  have hs0 := acoSampleRoute_triangleInstance _ hτ0
  let τ1 := acoPheromoneUpdate triangleInstance triangleInstance.shortestDist (4 / 5) 1
    [triangleCounterSeq] (fun _ _ ↦ (1 / 1000 : ℝ))
  have hτ1 : ∀ s t : AcoState triangleGraph, 0 < τ1 s t :=
    acoPheromoneUpdate_pos triangleInstance triangleInstance.shortestDist
      (by norm_num : (4 / 5 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1) [triangleCounterSeq] hτ0
  have hs1 := acoSampleRoute_triangleInstance τ1 hτ1
  have hout : out = triangleCounterSeq := by
    change (acoRunState triangleInstance triangleInstance.shortestDist (4 / 5) (1 / 1000) 1
      2 1 choose triangleAltSeq).1 = triangleCounterSeq
    rw [acoRunState, acoRunAux, List.range_one, List.map_cons, List.map_nil, hs0, acoUpdateBest,
      acoUpdateBest]
    simp only [hlt, ↓reduceIte]
    change (acoRunAux triangleInstance triangleInstance.shortestDist (4 / 5) 1 1 choose
      (acoAttractiveness triangleInstance triangleInstance.shortestDist) 1 1
      triangleCounterSeq τ1).1 = triangleCounterSeq
    rw [acoRunAux, List.range_one, List.map_cons, List.map_nil, hs1, acoUpdateBest, acoUpdateBest]
    simp only [lt_irrefl, ↓reduceIte, acoRunAux]
  exact ⟨hout, hout ▸ dpCost_triangleCounterSeq, hout ▸ hlt⟩

end TriangleEvaluation

attribute [nolint defsWithUnderscore]
  AcoState acoStartVertex acoEndVertex acoAttractivenessRadicand acoAttractiveness
  acoUnvisited acoTransitionWeight acoTransitionProb acoSelectByThreshold acoRouletteChoose
  acoSampleStep acoSampleRouteAux acoSampleRoute acoEdgeUsed acoPheromoneDeposit
  acoPheromoneUpdate acoUpdateBest acoRunAux acoRunState acoRun triD01 triD10 triD12 triD21
  triD02 triD20 triangleDartOrder triangleAltSeq

end Papers.arxiv_2607_22542
