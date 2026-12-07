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

public import Papers.arxiv_2610_04124.AuxiliaryGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Source Discrepancies and Concrete Counterexamples (`arXiv:2610.04124v2`)

Formalizes compiling counterexamples on genuine finite `SimpleGraph` carriers satisfying the
standing assumptions of Ioannis Kakatelis, *An upper bound on the proper hat guessing number of
graphs* (`arXiv:2610.04124v2`, 2026-10-06), `main.tex`, documenting the
exact hypotheses required in `Papers.arxiv_2610_04124.AuxiliaryGraph` and
`Papers.arxiv_2610_04124.MainBound`:

1. Unnormalized proper winning strategies without `SimpleGraph.HatStrategy.AvoidsNeighbors`:
   on `SimpleGraph.pathGraph 4` (`n = 4`, `Δ = 2`, `k = 3`), an unnormalized proper winning strategy
   yields `c ∈ X₁` with `deg_H(c) = 0 < 1 = n - 1 - Δ`, `e(H) = 0 < (n - 1 - Δ)|X₁|`, and
   strict failure of Lemma 3.5 (`main.tex:240–242`).
2. Small color count `k = 2` without neighbor avoidance: on `K₂ ⊔ K₁` (`Fin 3`, edge `0 ~ 1`,
   `Δ = 1`, `k = 2`), an unnormalized proper winning strategy yields `c' ∈ X₂` with
   `deg_H(c') ≥ 1 > 2 * (k - 2) = 0`, `e(H) > ∑_{i=2}^3 i(k-2)|Xᵢ|`, and zero denominator
   `k - 2 = 0`.
3. Negative radicand in Theorem 1.1 (`main.tex:117–120`) and its proof at
   `(n, Δ) ∈ {(2, 0), (3, 0)}`: on `⊥ : SimpleGraph (Fin 2)` and `⊥ : SimpleGraph (Fin 3)`,
   `2n² + 2nΔ - 10n + 9 = -3 < 0`, so real square root is undefined there;
   `Papers.arxiv_2610_04124.properHatGuessingNumber_le` adds the guard `0 ≤ 2n² + 2nΔ - 10n + 9`,
   while `HG_P(⊥) = 1`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2610_04124

section CounterexamplePath4

private lemma path4_adj_01 : (SimpleGraph.pathGraph 4).Adj 0 1 := by
  simp [SimpleGraph.pathGraph_adj]

private lemma path4_adj_10 : (SimpleGraph.pathGraph 4).Adj 1 0 := by
  simp [SimpleGraph.pathGraph_adj]

private lemma path4_adj_12 : (SimpleGraph.pathGraph 4).Adj 1 2 := by
  simp [SimpleGraph.pathGraph_adj]

private lemma path4_adj_21 : (SimpleGraph.pathGraph 4).Adj 2 1 := by
  simp [SimpleGraph.pathGraph_adj]

private lemma path4_adj_23 : (SimpleGraph.pathGraph 4).Adj 2 3 := by
  simp [SimpleGraph.pathGraph_adj]

private def path4Strategy : (SimpleGraph.pathGraph 4).HatStrategy (Fin 3) where
  guess u σ :=
    if h0 : u = 0 then σ ⟨1, h0 ▸ path4_adj_01⟩ + 1
    else if h1 : u = 1 then σ ⟨0, h1 ▸ path4_adj_10⟩ + 1
    else if h2 : u = 2 then σ ⟨1, h2 ▸ path4_adj_21⟩
    else σ ⟨2, by fin_cases u <;> simp_all [SimpleGraph.pathGraph_adj]⟩

private lemma fin3_adj_rule (a b : Fin 3) (hne : a ≠ b) : b + 1 = a ∨ a + 1 = b := by
  revert a b
  decide

private lemma path4Strategy_isProperWinning : path4Strategy.IsProperWinning := fun c ↦ by
  rcases fin3_adj_rule (c 0) (c 1) (c.valid path4_adj_01) with h0 | h1
  · exact ⟨0, by simpa [path4Strategy, SimpleGraph.HatStrategy.eval_mk] using h0⟩
  · exact ⟨1, by simpa [path4Strategy, SimpleGraph.HatStrategy.eval_mk] using h1⟩

private def path4WitnessColoring : (SimpleGraph.pathGraph 4).Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk ![0, 2, 0, 1] fun {x y} hxy ↦ by
    fin_cases x <;> fin_cases y <;> simp [SimpleGraph.pathGraph_adj] at hxy ⊢

private lemma path4Strategy_not_eval_2_3 (c : (SimpleGraph.pathGraph 4).Coloring (Fin 3)) :
    path4Strategy.eval c 2 ≠ c 2 ∧ path4Strategy.eval c 3 ≠ c 3 := by
  refine ⟨?_, ?_⟩
  · have h : path4Strategy.eval c 2 = c 1 := rfl
    rw [h]
    exact c.valid path4_adj_12
  · have h : path4Strategy.eval c 3 = c 2 := rfl
    rw [h]
    exact c.valid path4_adj_23

private lemma path4WitnessColoring_mem_X1 :
    path4WitnessColoring ∈ X1 (SimpleGraph.pathGraph 4) path4Strategy := by
  classical
  rw [mem_X1_iff, correctCount_def]
  have hfilter : (Finset.univ.filter fun u : Fin 4 ↦
      path4Strategy.eval path4WitnessColoring u = path4WitnessColoring u) = {0} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases u <;> decide
  rw [hfilter, Finset.card_singleton]

private lemma path4Strategy_degree_zero_of_mem_X1
    [DecidableRel (auxGraph (SimpleGraph.pathGraph 4) path4Strategy).Adj]
    {c : (SimpleGraph.pathGraph 4).Coloring (Fin 3)}
    (hc : c ∈ X1 (SimpleGraph.pathGraph 4) path4Strategy) :
    (auxGraph (SimpleGraph.pathGraph 4) path4Strategy).degree c = 0 := by
  classical
  rw [← (auxGraph (SimpleGraph.pathGraph 4) path4Strategy).card_neighborFinset_eq_degree c,
    Finset.card_eq_zero]
  refine Finset.eq_empty_of_forall_notMem fun c' hc' ↦ ?_
  have hadj : (auxGraph (SimpleGraph.pathGraph 4) path4Strategy).Adj c c' :=
    ((auxGraph (SimpleGraph.pathGraph 4) path4Strategy).mem_neighborFinset c c').mp hc'
  have hdir : auxDirAdj (SimpleGraph.pathGraph 4) path4Strategy c c' :=
    (auxGraph_adj_of_mem_X1 hc).mp hadj
  rw [auxDirAdj_def] at hdir
  obtain ⟨_, _, u, hp1, _, hp3⟩ := hdir
  have hnot23 := path4Strategy_not_eval_2_3 c'
  obtain ⟨v, hv⟩ := path4Strategy_isProperWinning c
  obtain ⟨huv, hneg⟩ := hp1 v hv
  have hnot23_c := path4Strategy_not_eval_2_3 c
  have hu01 : u = 0 ∨ u = 1 := by
    fin_cases u
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hp3 hnot23.1
    · exact absurd hp3 hnot23.2
  have hv01 : v = 0 ∨ v = 1 := by
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hv hnot23_c.1
    · exact absurd hv hnot23_c.2
  rcases hu01 with rfl | rfl <;> rcases hv01 with rfl | rfl
  · exact huv rfl
  · exact hneg path4_adj_01
  · exact hneg path4_adj_10
  · exact huv rfl

/-- **Counterexample 1 (`pathGraph 4`, `k = 3`)**: an unnormalized proper winning strategy on `P₄`
satisfies all standing assumptions (`n = 4`, `Δ = 2`, `2 < k`, `Δ < k`), yet violates
Claim 3.4 (`main.tex:218–221`), Lemma 3.2 (LHS, `main.tex:196–198`), and Lemma 3.5
(`main.tex:240–242`). -/
theorem path4_counterexample_unnormalized :
    (SimpleGraph.pathGraph 4).maxDegree = 2 ∧
      ∃ S : (SimpleGraph.pathGraph 4).HatStrategy (Fin 3),
        S.IsProperWinning ∧ ¬ S.AvoidsNeighbors ∧
        ∀ [DecidableRel (auxGraph (SimpleGraph.pathGraph 4) S).Adj]
          [Fintype (auxGraph (SimpleGraph.pathGraph 4) S).edgeSet],
          (∃ c ∈ X1 (SimpleGraph.pathGraph 4) S,
            (auxGraph (SimpleGraph.pathGraph 4) S).degree c <
              Fintype.card (Fin 4) - 1 - (SimpleGraph.pathGraph 4).maxDegree) ∧
          (#(auxGraph (SimpleGraph.pathGraph 4) S).edgeFinset : ℝ) <
            ((Fintype.card (Fin 4) : ℝ) - 1 - ((SimpleGraph.pathGraph 4).maxDegree : ℝ)) *
              (#(X1 (SimpleGraph.pathGraph 4) S) : ℝ) ∧
          ∑ i ∈ Finset.Icc 1 (Fintype.card (Fin 4)),
              (i : ℝ) * (#(X (SimpleGraph.pathGraph 4) S i) : ℝ) <
            (∑ i ∈ Finset.Icc 1 (Fintype.card (Fin 4)), (#(X (SimpleGraph.pathGraph 4) S i) : ℝ)) +
              (1 / 2 : ℝ) * (#(X1 (SimpleGraph.pathGraph 4) S) : ℝ) *
                (((Fintype.card (Fin 4) : ℝ) - 1 - ((SimpleGraph.pathGraph 4).maxDegree : ℝ)) /
                  ((3 : ℝ) - 2)) := by
  have hΔ : (SimpleGraph.pathGraph 4).maxDegree = 2 := by decide
  refine ⟨hΔ, path4Strategy, path4Strategy_isProperWinning, fun havoid ↦ ?_, ?_⟩
  · have hcoll := havoid path4WitnessColoring 2 ⟨1, path4_adj_21⟩
    revert hcoll
    decide
  · intro instDec instFin
    have hc0_mem := path4WitnessColoring_mem_X1
    have hc0_deg0 := path4Strategy_degree_zero_of_mem_X1 hc0_mem
    have hX1_pos : 0 < #(X1 (SimpleGraph.pathGraph 4) path4Strategy) :=
      Finset.card_pos.mpr ⟨path4WitnessColoring, hc0_mem⟩
    have hedge0 : #(auxGraph (SimpleGraph.pathGraph 4) path4Strategy).edgeFinset = 0 := by
      rw [card_edgeFinset_auxGraph_eq_sum_X1]
      exact Finset.sum_eq_zero fun c hc ↦ path4Strategy_degree_zero_of_mem_X1 hc
    have hX_empty : ∀ i ∈ Finset.Icc 2 (Fintype.card (Fin 4)),
        X (SimpleGraph.pathGraph 4) path4Strategy i = ∅ := by
      intro i hi
      have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
      refine Finset.eq_empty_of_forall_notMem fun c' hc' ↦ ?_
      have hdeg_ne : (auxGraph (SimpleGraph.pathGraph 4) path4Strategy).degree c' ≠ 0 :=
        ((mem_X_of_two_le hi2).mp hc').2
      have hc'not : c' ∉ X1 (SimpleGraph.pathGraph 4) path4Strategy := by
        rw [mem_X1_iff]
        have := ((mem_X_of_two_le hi2).mp hc').1
        omega
      rw [← (auxGraph (SimpleGraph.pathGraph 4) path4Strategy).card_neighborFinset_eq_degree c']
        at hdeg_ne
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hdeg_ne)
      have hadj : (auxGraph (SimpleGraph.pathGraph 4) path4Strategy).Adj c' c :=
        ((auxGraph (SimpleGraph.pathGraph 4) path4Strategy).mem_neighborFinset c' c).mp hc
      have hc1 : c ∈ X1 (SimpleGraph.pathGraph 4) path4Strategy := by
        rcases mem_X1_xor_of_auxGraph_adj hadj with ⟨hc'1, _⟩ | ⟨hc1, _⟩
        · exact absurd hc'1 hc'not
        · exact hc1
      have hdegc0 := path4Strategy_degree_zero_of_mem_X1 hc1
      rw [← (auxGraph (SimpleGraph.pathGraph 4) path4Strategy).card_neighborFinset_eq_degree c,
        Finset.card_eq_zero] at hdegc0
      have hcmem : c' ∈ (auxGraph (SimpleGraph.pathGraph 4) path4Strategy).neighborFinset c :=
        ((auxGraph (SimpleGraph.pathGraph 4) path4Strategy).mem_neighborFinset c c').mpr hadj.symm
      rw [hdegc0] at hcmem
      exact Finset.notMem_empty c' hcmem
    have hIcc : Finset.Icc 1 (Fintype.card (Fin 4)) =
        insert 1 (Finset.Icc 2 (Fintype.card (Fin 4))) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert, Fintype.card_fin]
      omega
    have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 (Fintype.card (Fin 4)) := by
      simp only [Finset.mem_Icc]
      omega
    have hsum1 :
        ∑ i ∈ Finset.Icc 1 (Fintype.card (Fin 4)),
            (i : ℝ) * (#(X (SimpleGraph.pathGraph 4) path4Strategy i) : ℝ) =
          (#(X1 (SimpleGraph.pathGraph 4) path4Strategy) : ℝ) := by
      rw [hIcc, Finset.sum_insert hnot1, X_one]
      have hzero :
          ∑ i ∈ Finset.Icc 2 (Fintype.card (Fin 4)),
              (i : ℝ) * (#(X (SimpleGraph.pathGraph 4) path4Strategy i) : ℝ) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hX_empty i hi]; simp
      rw [hzero, add_zero]
      norm_num
    have hsum2 :
        ∑ i ∈ Finset.Icc 1 (Fintype.card (Fin 4)),
            (#(X (SimpleGraph.pathGraph 4) path4Strategy i) : ℝ) =
          (#(X1 (SimpleGraph.pathGraph 4) path4Strategy) : ℝ) := by
      rw [hIcc, Finset.sum_insert hnot1, X_one]
      have hzero :
          ∑ i ∈ Finset.Icc 2 (Fintype.card (Fin 4)),
              (#(X (SimpleGraph.pathGraph 4) path4Strategy i) : ℝ) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hX_empty i hi]; simp
      rw [hzero, add_zero]
    have hX1_pos_r : (0 : ℝ) < (#(X1 (SimpleGraph.pathGraph 4) path4Strategy) : ℝ) :=
      Nat.cast_pos.mpr hX1_pos
    have hcoef1 : ((Fintype.card (Fin 4) : ℝ) - 1 - ((SimpleGraph.pathGraph 4).maxDegree : ℝ)) =
        (1 : ℝ) := by
      rw [hΔ, Fintype.card_fin]
      norm_num
    refine ⟨⟨path4WitnessColoring, hc0_mem, by rw [hc0_deg0, hΔ, Fintype.card_fin]; omega⟩,
      ?_, ?_⟩
    · rw [hedge0, hcoef1, one_mul, Nat.cast_zero]
      exact hX1_pos_r
    · rw [hsum1, hsum2, hcoef1]
      rw [show ((3 : ℝ) - 2) = 1 by norm_num, div_one]
      linarith

end CounterexamplePath4

section CounterexampleSmallK

private def edgePlusIso : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  symm :=
    ⟨fun _ _ h ↦ h.elim (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩) (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩)⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩

private instance : DecidableRel edgePlusIso.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)))

private def edgePlusIsoStrategy : edgePlusIso.HatStrategy (Fin 2) where
  guess u σ :=
    if h0 : u = 0 then 1 - σ ⟨1, by simp [edgePlusIso, h0]⟩
    else if h1 : u = 1 then σ ⟨0, by simp [edgePlusIso, h1]⟩
    else 0

private lemma edgePlusIsoStrategy_isProperWinning :
    edgePlusIsoStrategy.IsProperWinning := fun c ↦ by
  refine ⟨0, ?_⟩
  have h01 : c 0 ≠ c 1 := c.valid (by simp [edgePlusIso])
  change 1 - c 1 = c 0
  generalize c 0 = a at h01 ⊢
  generalize c 1 = b at h01 ⊢
  revert a b h01
  decide

private def k2Color011 : edgePlusIso.Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk ![0, 1, 1] fun {x y} hxy ↦ by
    fin_cases x <;> fin_cases y <;> simp [edgePlusIso] at hxy ⊢

private def k2Color010 : edgePlusIso.Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk ![0, 1, 0] fun {x y} hxy ↦ by
    fin_cases x <;> fin_cases y <;> simp [edgePlusIso] at hxy ⊢

private lemma k2Color011_mem_X1 : k2Color011 ∈ X1 edgePlusIso edgePlusIsoStrategy := by
  classical
  rw [mem_X1_iff, correctCount_def]
  have hfilter : (Finset.univ.filter fun u : Fin 3 ↦
      edgePlusIsoStrategy.eval k2Color011 u = k2Color011 u) = {0} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases u <;> decide
  rw [hfilter, Finset.card_singleton]

private lemma k2Color010_correctCount : correctCount edgePlusIsoStrategy k2Color010 = 2 := by
  classical
  rw [correctCount_def]
  have hfilter : (Finset.univ.filter fun u : Fin 3 ↦
      edgePlusIsoStrategy.eval k2Color010 u = k2Color010 u) = {0, 2} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases u <;> decide
  rw [hfilter]
  decide

/-- **Counterexample 2 (`K₂ ⊔ K₁`, `k = 2`)**: with `k = 2` colors and an unnormalized proper
winning strategy (`Δ = 1 < 2 = k`), Claim 3.3 (`main.tex:203–206`) and the RHS of Lemma 3.2
(`main.tex:196–198`) fail strictly, and `(k : ℝ) - 2 = 0` gives a zero denominator in
Equation (1) (`main.tex:245–247`) and Lemma 3.5 (`main.tex:240–242`). -/
theorem k2_plus_k1_counterexample_k_two :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj), G.maxDegree = 1 ∧
      ∃ S : G.HatStrategy (Fin 2),
        S.IsProperWinning ∧ ¬ S.AvoidsNeighbors ∧
        ∀ [DecidableRel (auxGraph G S).Adj]
          [Fintype (auxGraph G S).edgeSet],
          (∃ c' ∈ X G S 2, 2 * (2 - 2) < (auxGraph G S).degree c') ∧
          ∑ i ∈ Finset.Icc 2 (Fintype.card (Fin 3)),
              (i : ℝ) * ((2 : ℝ) - 2) * (#(X G S i) : ℝ) <
            (#(auxGraph G S).edgeFinset : ℝ) := by
  have hΔ : edgePlusIso.maxDegree = 1 := by decide
  refine ⟨edgePlusIso, inferInstance, hΔ, edgePlusIsoStrategy, edgePlusIsoStrategy_isProperWinning,
    fun havoid ↦ ?_, ?_⟩
  · have hcoll := havoid k2Color010 1 ⟨0, by simp [edgePlusIso]⟩
    revert hcoll
    decide
  · intro instDec instFin
    have hadj_dir : auxDirAdj edgePlusIso edgePlusIsoStrategy k2Color011 k2Color010 := by
      rw [auxDirAdj_def]
      refine ⟨k2Color011_mem_X1, fun h1 ↦ ?_, 2, fun v hv ↦ ?_, fun w hw ↦ ?_, ?_⟩
      · rw [mem_X1_iff, k2Color010_correctCount] at h1
        omega
      · fin_cases v
        · exact ⟨by decide, by simp [edgePlusIso]⟩
        · revert hv
          decide
        · revert hv
          decide
      · fin_cases w
        · decide
        · decide
        · exact absurd rfl hw
      · decide
    have hadj : (auxGraph edgePlusIso edgePlusIsoStrategy).Adj k2Color010 k2Color011 :=
      (auxGraph_adj_iff).mpr (Or.inr hadj_dir)
    have hdeg_pos : 0 < (auxGraph edgePlusIso edgePlusIsoStrategy).degree k2Color010 := by
      rw [← (auxGraph edgePlusIso edgePlusIsoStrategy).card_neighborFinset_eq_degree k2Color010]
      exact Finset.card_pos.mpr ⟨k2Color011,
        ((auxGraph edgePlusIso edgePlusIsoStrategy).mem_neighborFinset _ _).mpr hadj⟩
    have hc'mem : k2Color010 ∈ X edgePlusIso edgePlusIsoStrategy 2 :=
      (mem_X_of_two_le le_rfl).mpr ⟨k2Color010_correctCount, hdeg_pos.ne'⟩
    have hedge_pos : 0 < #(auxGraph edgePlusIso edgePlusIsoStrategy).edgeFinset := by
      rw [Finset.card_pos]
      exact ⟨s(k2Color010, k2Color011),
        (auxGraph edgePlusIso edgePlusIsoStrategy).mem_edgeFinset.mpr hadj⟩
    have hrhs_zero :
        ∑ i ∈ Finset.Icc 2 (Fintype.card (Fin 3)),
            (i : ℝ) * ((2 : ℝ) - 2) * (#(X edgePlusIso edgePlusIsoStrategy i) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      ring
    refine ⟨⟨k2Color010, hc'mem, by omega⟩, ?_⟩
    rw [hrhs_zero]
    exact_mod_cast hedge_pos

end CounterexampleSmallK

section NegativeRadicand

/-- **Negative-radicand witness (`n ∈ {2, 3}`, `Δ = 0`)**: on the edgeless graphs on `2` and `3`
vertices, the radicand `2n² + 2nΔ - 10n + 9` in Theorem 1.1 (`main.tex:117–120`) and its proof
equals `-3 < 0`, so the real square root is undefined on those graphs while `HG_P(⊥) = 1`. -/
theorem radicand_neg_on_bot_fin_two_and_three :
    let G2 : SimpleGraph (Fin 2) := ⊥
    let G3 : SimpleGraph (Fin 3) := ⊥
    2 * (Fintype.card (Fin 2) : ℝ) ^ 2 +
        2 * (Fintype.card (Fin 2) : ℝ) * (G2.maxDegree : ℝ) -
        10 * (Fintype.card (Fin 2) : ℝ) + 9 = -3 ∧
      2 * (Fintype.card (Fin 3) : ℝ) ^ 2 +
        2 * (Fintype.card (Fin 3) : ℝ) * (G3.maxDegree : ℝ) -
        10 * (Fintype.card (Fin 3) : ℝ) + 9 = -3 ∧
      (G2.properHatGuessingNumber : ℝ) = 1 ∧ (G3.properHatGuessingNumber : ℝ) = 1 := by
  have h2Δ : (⊥ : SimpleGraph (Fin 2)).maxDegree = 0 := by decide
  have h3Δ : (⊥ : SimpleGraph (Fin 3)).maxDegree = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h2Δ, Fintype.card_fin]; norm_num
  · rw [h3Δ, Fintype.card_fin]; norm_num
  · rw [SimpleGraph.properHatGuessingNumber_bot]; norm_num
  · rw [SimpleGraph.properHatGuessingNumber_bot]; norm_num

end NegativeRadicand

end Papers.arxiv_2610_04124
