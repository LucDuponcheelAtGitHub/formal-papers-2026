module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Anzhi Sheng, Xin Mao, Can Chen,
   "Maximum-Entropy Random Walks on Hypergraphs", arXiv:2603.12098 (v2),
   https://arxiv.org/abs/2603.12098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12098.UniformBroadcastCounterexamples
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Non-Uniform Broadcasting and Broadcast Sinkhorn (Items 2a-2b, 3a)

Constructs concrete counterexamples on the canonical hypergraph, simplex, and tensor carriers
of `Defs.lean` witnessing zero-weight non-uniqueness (`2a`), failure of a shared arity-independent
scaling vector `v` across mixed arities (`2b`), multiplicative gauge non-uniqueness of Sinkhorn
fixed points (accommodated in `v2` Proposition 3, `main.tex:439-441`), and Slater-feasible failure
of one-step marginal exactness at `k = 3` on `completeOneTail3x4` (`3a`, `v2` `main.tex:433`,
`456-463`). All theorems use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2603_12098

open Finset BigOperators Matrix Convexity

/-! ### Non-Uniform Broadcasting Counterexamples (`Formalization Notes` 2a-2b) -/

private def mkOneTail3Edge : Fin 3 → DirectedHyperedge (Fin 3)
  | 0 => ⟨{0}, {1, 2}, by decide, by decide, by decide⟩
  | 1 => ⟨{1}, {0, 2}, by decide, by decide, by decide⟩
  | 2 => ⟨{2}, {0, 1}, by decide, by decide, by decide⟩

private lemma mkOneTail3Edge_injective : Function.Injective mkOneTail3Edge := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [mkOneTail3Edge, DirectedHyperedge.ext_iff]

private def completeOneTail3x3Edges : Finset (DirectedHyperedge (Fin 3)) :=
  (Finset.univ : Finset (Fin 3)).map ⟨mkOneTail3Edge, mkOneTail3Edge_injective⟩

/-- Complete `3`-uniform one-tail directed hypergraph on `Fin 3` (`3` hyperedges). -/
def completeOneTail3x3 : DirectedHypergraph (Fin 3) where
  edges := (completeOneTail3x3Edges : Set (DirectedHyperedge (Fin 3)))

/-- Mixed-arity target distribution `(3/10, 3/10, 2/5)` on `Fin 3`. -/
noncomputable def mixedProb3 : Fin 3 → ℝ := ![3 / 10, 3 / 10, 2 / 5]

/-- Exact global minimizer of `nonuniformPivotBroadcastKL` on `(completeDigraph3,
completeOneTail3x3)` with `lam = (1/2, 1/2)` and `mixedProb3`. -/
noncomputable def mixedOptimalKernel : LayeredTensor 3
  | 2 => fun j ↦ match j 0, j 1 with
    | 0, 1 => 2 / 9 | 0, 2 => 8 / 9 | 1, 0 => 2 / 9
    | 1, 2 => 8 / 9 | 2, 0 => 1 / 2 | 2, 1 => 1 / 2 | _, _ => 0
  | 3 => fun j ↦ if j 0 ≠ j 1 ∧ j 0 ≠ j 2 ∧ j 1 ≠ j 2 then if j 0 = 2 then 1 / 2 else 4 / 9
    else 0
  | _ => 0

/-- Explicit entrywise formula for `broadcastAdjTensor 3 3 completeOneTail3x3`. -/
theorem broadcastAdjTensor_3_3_apply (j : Fin 3 → Fin 3) :
    broadcastAdjTensor 3 3 completeOneTail3x3 j =
      if j 0 ≠ j 1 ∧ j 0 ≠ j 2 ∧ j 1 ≠ j 2 then 1 / 2 else 0 := by
  classical
  have hdeg (v : Fin 3) : directedOutDegree completeOneTail3x3 v = 1 := by
    rw [completeOneTail3x3, directedOutDegree_apply, ncard_filter_coe_finset,
      completeOneTail3x3Edges, Finset.filter_map, Finset.card_map]
    revert v
    decide
  have hrec (a b c : Fin 3) : receiverFinset ![a, b, c] = {b, c} := by
    have hf : (Finset.univ.filter fun i : Fin 3 ↦ 0 < i.val) = {1, 2} := by decide
    rw [receiverFinset_apply, hf, Finset.image_insert, Finset.image_singleton]; rfl
  have hex (a : Fin 3) (S : Finset (Fin 3)) :
      (∃ e ∈ completeOneTail3x3.edges, e.tail = {a} ∧ e.head = S) ↔
      ∃ i : Fin 3, (mkOneTail3Edge i).tail = {a} ∧ (mkOneTail3Edge i).head = S := by
    constructor
    · rintro ⟨e, he, het, heh⟩
      rw [completeOneTail3x3, Finset.mem_coe, completeOneTail3x3Edges, Finset.mem_map] at he
      rcases he with ⟨i, _, rfl⟩
      exact ⟨i, het, heh⟩
    · rintro ⟨i, hit, hih⟩
      exact ⟨mkOneTail3Edge i,
        Finset.mem_coe.mpr (Finset.mem_map_of_mem _ (Finset.mem_univ i)), hit, hih⟩
  have hdec : ∀ x y z : Fin 3,
      (#({y, z} : Finset (Fin 3)) = 2 ∧
        ∃ i : Fin 3, (mkOneTail3Edge i).tail = {x} ∧ (mkOneTail3Edge i).head = {y, z}) ↔
      x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    decide
  have hmem (a b c : Fin 3) : (#(receiverFinset ![a, b, c]) = 2 ∧
      ∃ e ∈ completeOneTail3x3.edges, e.tail = {a} ∧ e.head = receiverFinset ![a, b, c]) ↔
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    rw [hrec, hex, hdec]
  rw [← fin3_eta j, congr_fun (broadcastAdjTensor_def 3 3 completeOneTail3x3) ![j 0, j 1, j 2]]
  simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.reduceSub, Nat.factorial_two, Nat.cast_ofNat]
  have hdeg0 : directedOutDegree completeOneTail3x3 (![j 0, j 1, j 2] ⟨0, Nat.zero_lt_succ 2⟩) =
      1 := hdeg _
  have hm' := hmem (j 0) (j 1) (j 2)
  change (if #(receiverFinset ![j 0, j 1, j 2]) = 2 ∧ ∃ e ∈ completeOneTail3x3.edges,
      e.tail = {j 0} ∧ e.head = receiverFinset ![j 0, j 1, j 2] then
        (1 : ℝ) / ((directedOutDegree completeOneTail3x3
          (![j 0, j 1, j 2] ⟨0, Nat.zero_lt_succ 2⟩) : ℝ) * 2)
      else 0) = _
  rw [hdeg0, Nat.cast_one, one_mul]
  exact if_congr hm' rfl rfl

private lemma mixedOptimalKernel_three_apply (j : Fin 3 → Fin 3) :
    mixedOptimalKernel 3 j =
      if j 0 ≠ j 1 ∧ j 0 ≠ j 2 ∧ j 1 ≠ j 2 then if j 0 = 2 then 1 / 2 else 4 / 9 else 0 := by
  rfl

/-- Zero-weight non-uniqueness in non-uniform broadcasting: when `K = 3`, `lam 2 = 1`, and
`lam 3 = 0` (`lam ≥ 0`, `∑_{k=2}^3 lam k = 1`), `NonuniformBroadcastFeasible` admits distinct
global minimizers of both `nonuniformBroadcastKL` and `nonuniformPivotBroadcastKL`. -/
theorem nonuniform_broadcast_zero_weight_nonunique :
    let lam : ℕ → ℝ := fun k ↦ if k = 2 then 1 else 0
    let A : LayeredTensor 4 := fun k ↦
      if h2 : k = 2 then h2 ▸ broadcastAdjTensor 2 4 bridgeHypergraph
      else if h3 : k = 3 then h3 ▸ broadcastAdjTensor 3 4 completeOneTailHypergraph3x4
      else 0
    (∀ k ∈ Finset.Icc 2 3, 0 ≤ lam k) ∧ (∑ k ∈ Finset.Icc 2 3, lam k = 1) ∧
      ∃ B₁ ∈ NonuniformBroadcastFeasible 3 4 lam uniformProb4 A,
      ∃ B₂ ∈ NonuniformBroadcastFeasible 3 4 lam uniformProb4 A,
        B₁ ≠ B₂ ∧
        (∀ B ∈ NonuniformBroadcastFeasible 3 4 lam uniformProb4 A,
          nonuniformBroadcastKL 3 4 lam B₁ A ≤ nonuniformBroadcastKL 3 4 lam B A ∧
          nonuniformBroadcastKL 3 4 lam B₂ A ≤ nonuniformBroadcastKL 3 4 lam B A) ∧
        (∀ B ∈ NonuniformBroadcastFeasible 3 4 lam uniformProb4 A,
          nonuniformPivotBroadcastKL 3 4 lam uniformProb4 B₁ A ≤
            nonuniformPivotBroadcastKL 3 4 lam uniformProb4 B A ∧
          nonuniformPivotBroadcastKL 3 4 lam uniformProb4 B₂ A ≤
            nonuniformPivotBroadcastKL 3 4 lam uniformProb4 B A) := by
  intro lam A
  have hIcc : (Finset.Icc 2 3 : Finset ℕ) = {2, 3} := by decide
  have h1a := broadcast_boundary_no_pos_scaling
  have h34 := completeOneTailHypergraph3_4_sanity
  let B₁ : LayeredTensor 4 := fun k ↦ if h2 : k = 2 then h2 ▸ bridgeOptimalKernel else 0
  let B₂ : LayeredTensor 4 := fun k ↦ if h2 : k = 2 then h2 ▸ bridgeOptimalKernel
    else if h3 : k = 3 then h3 ▸ broadcastAdjTensor 3 4 completeOneTailHypergraph3x4 else 0
  rcases mem_broadcastFeasible_iff.mp h1a.2.2.2.1 with ⟨hAdm2, hSupp2⟩
  rcases mem_broadcastAdmissible_iff.mp hAdm2 with ⟨hnn2, hfs2, hrow2, hst2⟩
  rcases mem_broadcastAdmissible_iff.mp h34.2.2 with ⟨hnn3, hfs3, _, _⟩
  have hB₁_2 : B₁ 2 = bridgeOptimalKernel := by simp [B₁]
  have hB₂_2 : B₂ 2 = bridgeOptimalKernel := by simp [B₂]
  have mkFeas (B : LayeredTensor 4) (hB2 : B 2 = bridgeOptimalKernel)
      (hB3 : IsNonnegTensor (B 3) ∧ IsFrontSymmetric (B 3) ∧ SupportSubset (B 3) (A 3))
      (hOut : ∀ k ∉ Finset.Icc 2 3, B k = 0) :
      B ∈ NonuniformBroadcastFeasible 3 4 lam uniformProb4 A := by
    refine mem_nonuniformBroadcastFeasible_iff.mpr
      ⟨mem_nonuniformBroadcastAdmissible_iff.mpr ⟨fun k hk ↦ ?_, fun a ↦ ?_, ?_⟩,
        fun k hk ↦ ?_, hOut⟩
    · rw [hIcc] at hk; fin_cases hk
      · exact hB2 ▸ ⟨hnn2, hfs2⟩
      · exact ⟨hB3.1, hB3.2.1⟩
    · rw [hIcc, Finset.sum_pair (by decide)]
      simp only [lam, ↓reduceIte, one_mul, Nat.reduceEqDiff, zero_mul, add_zero, hB2]
      exact hrow2 a
    · ext r; rw [nonuniformBroadcastStep_apply, hIcc, Finset.sum_pair (by decide)]
      simp only [lam, ↓reduceIte, one_mul, Nat.reduceEqDiff, zero_mul, add_zero, hB2]
      exact congr_fun hst2 r
    · rw [hIcc] at hk; fin_cases hk
      · simpa [A, hB2] using hSupp2
      · exact hB3.2.2
  have hB₁_feas : B₁ ∈ NonuniformBroadcastFeasible 3 4 lam uniformProb4 A := mkFeas B₁
    hB₁_2 ⟨isNonnegTensor_iff.mpr fun _ ↦ le_rfl,
      isFrontSymmetric_iff.mpr fun _ _ _ ↦ rfl, supportSubset_iff.mpr fun j _ ↦ by simp [B₁]⟩
    fun k hk ↦ by
      rw [hIcc] at hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [B₁, hk.1]
  have hB₂_feas : B₂ ∈ NonuniformBroadcastFeasible 3 4 lam uniformProb4 A := mkFeas B₂
    hB₂_2 ⟨by simpa [B₂] using hnn3, by simpa [B₂] using hfs3,
      supportSubset_iff.mpr fun j h0 ↦ by simpa [B₂, A] using h0⟩
    fun k hk ↦ by
      rw [hIcc] at hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [B₂, hk.1, hk.2]
  have hne : B₁ ≠ B₂ := fun heq ↦ by
    have hrow0 := broadcastRowSum_broadcastAdjTensor h34.1 (h34.2.1 0)
    have hcon := congr_arg (fun T : LayeredTensor 4 ↦ broadcastRowSum (T 3) 0) heq
    simp only [B₁, B₂, Nat.reduceEqDiff, ↓reduceDIte] at hcon
    rw [hrow0, broadcastRowSum_of_pos (by omega)] at hcon; simp at hcon
  have hB2_uniq (B : LayeredTensor 4)
      (hB : B ∈ NonuniformBroadcastFeasible 3 4 lam uniformProb4 A) :
      B 2 = bridgeOptimalKernel := by
    rcases mem_nonuniformBroadcastFeasible_iff.mp hB with ⟨hAdm, hSupp, _⟩
    rcases mem_nonuniformBroadcastAdmissible_iff.mp hAdm with ⟨hl, hrow, hstep⟩
    refine h1a.2.2.2.2.1 (B 2) (mem_broadcastFeasible_iff.mpr ⟨mem_broadcastAdmissible_iff.mpr
      ⟨(hl 2 (by decide)).1, (hl 2 (by decide)).2,
        fun a ↦ by have ha := hrow a; rw [hIcc, Finset.sum_pair (by decide)] at ha
                   simpa [lam] using ha,
        by ext r; have hr := congr_fun hstep r
           rw [nonuniformBroadcastStep_apply, hIcc, Finset.sum_pair (by decide)] at hr
           simpa [lam] using hr⟩,
      by simpa [A] using hSupp 2 (by decide)⟩)
  refine ⟨fun k hk ↦ by rw [hIcc] at hk; fin_cases hk <;> norm_num [lam],
    by rw [hIcc, Finset.sum_pair (by decide)]; norm_num [lam], B₁, hB₁_feas, B₂, hB₂_feas, hne,
    fun B hB ↦ by
      have hB2 := hB2_uniq B hB
      simp only [nonuniformBroadcastKL_apply, hIcc,
        Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), lam]
      norm_num [hB₁_2, hB₂_2, hB2],
    fun B hB ↦ by
      have hB2 := hB2_uniq B hB
      simp only [nonuniformPivotBroadcastKL_apply, hIcc,
        Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), lam]
      norm_num [hB₁_2, hB₂_2, hB2]⟩

/-- Failure of shared receiver scaling `v` across arities `k = 2` and `k = 3`: with positive
weights `lam 2 = 1/2, lam 3 = 1/2`, complete `2`- and `3`-uniform one-tail hypergraphs on `Fin 3`,
and `mixedProb3 = (3/10, 3/10, 2/5)`, `mixedOptimalKernel` lies in the Slater relative interior
and is the unique global minimizer of `nonuniformPivotBroadcastKL`, yet admits no vectors `(u, v)`
satisfying `mixedOptimalKernel k = broadcastScale (broadcastPrior mixedProb3 (A k)) u v` for both
`k = 2` and `k = 3`. -/
theorem nonuniform_broadcast_no_shared_v :
    let lam : ℕ → ℝ := fun k ↦ if k = 2 ∨ k = 3 then 1 / 2 else 0
    let A : LayeredTensor 3 := fun k ↦
      if h2 : k = 2 then h2 ▸ broadcastAdjTensor 2 3 completeDigraph3
      else if h3 : k = 3 then h3 ▸ broadcastAdjTensor 3 3 completeOneTail3x3 else 0
    IsOneTailUniform 2 completeDigraph3 ∧ IsOneTailUniform 3 completeOneTail3x3 ∧
      (∀ k ∈ Finset.Icc 2 3, 0 < lam k) ∧ (∑ k ∈ Finset.Icc 2 3, lam k = 1) ∧
      mixedProb3 ∈ PosProbSimplex 3 ∧
      mixedOptimalKernel ∈ NonuniformBroadcastFeasible 3 3 lam mixedProb3 A ∧
      HasSameSupport (mixedOptimalKernel 2) (A 2) ∧
      HasSameSupport (mixedOptimalKernel 3) (A 3) ∧
      (∀ B ∈ NonuniformBroadcastFeasible 3 3 lam mixedProb3 A,
        nonuniformPivotBroadcastKL 3 3 lam mixedProb3 mixedOptimalKernel A ≤
          nonuniformPivotBroadcastKL 3 3 lam mixedProb3 B A ∧
        (nonuniformPivotBroadcastKL 3 3 lam mixedProb3 B A ≤
          nonuniformPivotBroadcastKL 3 3 lam mixedProb3 mixedOptimalKernel A →
          B = mixedOptimalKernel)) ∧
      ¬ ∃ u v : Fin 3 → ℝ, ∀ k ∈ Finset.Icc 2 3,
        mixedOptimalKernel k = broadcastScale (broadcastPrior mixedProb3 (A k)) u v := by
  intro lam A
  have hIcc : (Finset.Icc 2 3 : Finset ℕ) = {2, 3} := by decide
  have hA2_val (a b : Fin 3) : A 2 ![a, b] = if a = b then 0 else 1 / 2 := by
    simp only [A, ↓reduceDIte]; exact broadcastAdjTensor_K3_apply a b
  have hA3_val (j : Fin 3 → Fin 3) :
      A 3 j = if j 0 ≠ j 1 ∧ j 0 ≠ j 2 ∧ j 1 ≠ j 2 then 1 / 2 else 0 := by
    simp only [A, Nat.reduceEqDiff, ↓reduceDIte]; exact broadcastAdjTensor_3_3_apply j
  have hm3_sw (a b c : Fin 3) :
      mixedOptimalKernel 3 ![a, c, b] = mixedOptimalKernel 3 ![a, b, c] := by
    simp only [mixedOptimalKernel]; split_ifs <;> simp_all [ne_comm]
  have hFeas : mixedOptimalKernel ∈ NonuniformBroadcastFeasible 3 3 lam mixedProb3 A := by
    refine mem_nonuniformBroadcastFeasible_iff.mpr
      ⟨mem_nonuniformBroadcastAdmissible_iff.mpr ⟨fun k hk ↦ ?_, fun a ↦ ?_, ?_⟩,
        fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rw [hIcc] at hk; fin_cases hk
      · refine ⟨isNonnegTensor_iff.mpr fun j ↦ ?_, isFrontSymmetric_two _⟩
        have hpt (a b : Fin 3) : 0 ≤ mixedOptimalKernel 2 ![a, b] := by
          fin_cases a <;> fin_cases b <;> norm_num [mixedOptimalKernel]
        rw [← fin2_eta j]; exact hpt (j 0) (j 1)
      · exact ⟨isNonnegTensor_iff.mpr fun j ↦ by
            simp only [mixedOptimalKernel]; split_ifs <;> norm_num,
          isFrontSymmetric_three_of_swap _ hm3_sw⟩
    · rw [hIcc, Finset.sum_pair (by decide), broadcastRowSum_two, broadcastRowSum_three]
      fin_cases a <;> norm_num [Fin.sum_univ_three, lam, mixedOptimalKernel]
    · ext r; rw [nonuniformBroadcastStep_apply, hIcc, Finset.sum_pair (by decide),
        broadcastStep_two, broadcastStep_three]
      fin_cases r <;> norm_num [Fin.sum_univ_three, lam, mixedOptimalKernel, mixedProb3]
    · rw [hIcc] at hk; fin_cases hk
      · refine supportSubset_iff.mpr fun j h0 ↦ ?_
        have hpt (a b : Fin 3) : A 2 ![a, b] = 0 → mixedOptimalKernel 2 ![a, b] = 0 := fun h ↦ by
          rw [hA2_val] at h; fin_cases a <;> fin_cases b <;> simp_all [mixedOptimalKernel]
        rw [← fin2_eta j] at h0 ⊢; exact hpt (j 0) (j 1) h0
      · refine supportSubset_iff.mpr fun j h0 ↦ ?_
        have hpt (a b c : Fin 3) : A 3 ![a, b, c] = 0 → mixedOptimalKernel 3 ![a, b, c] = 0 := by
          rw [hA3_val, mixedOptimalKernel_three_apply]
          intro h; by_cases hc : a ≠ b ∧ a ≠ c ∧ b ≠ c
          · simp [hc] at h
          · simp [hc]
        rw [← fin3_eta j] at h0 ⊢; exact hpt (j 0) (j 1) (j 2) h0
    · rw [hIcc] at hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rcases k with _ | _ | _ | _ | k <;>
        first | exact absurd rfl hk.1 | exact absurd rfl hk.2 | rfl
  have hSame2 : HasSameSupport (mixedOptimalKernel 2) (A 2) := hasSameSupport_iff.mpr fun j ↦ by
    have hpt (a b : Fin 3) : mixedOptimalKernel 2 ![a, b] = 0 ↔ A 2 ![a, b] = 0 := by
      rw [hA2_val]; fin_cases a <;> fin_cases b <;> norm_num [mixedOptimalKernel]
    rw [← fin2_eta j]; exact hpt (j 0) (j 1)
  have hSame3 : HasSameSupport (mixedOptimalKernel 3) (A 3) := hasSameSupport_iff.mpr fun j ↦ by
    have hpt (a b c : Fin 3) : mixedOptimalKernel 3 ![a, b, c] = 0 ↔ A 3 ![a, b, c] = 0 := by
      rw [hA3_val, mixedOptimalKernel_three_apply]
      by_cases hc : a ≠ b ∧ a ≠ c ∧ b ≠ c
      · by_cases ha2 : a = 2 <;> simp [hc, ha2]
      · simp [hc]
    rw [← fin3_eta j]; exact hpt (j 0) (j 1) (j 2)
  have hOpt : ∀ B ∈ NonuniformBroadcastFeasible 3 3 lam mixedProb3 A,
      nonuniformPivotBroadcastKL 3 3 lam mixedProb3 mixedOptimalKernel A ≤
        nonuniformPivotBroadcastKL 3 3 lam mixedProb3 B A ∧
      (nonuniformPivotBroadcastKL 3 3 lam mixedProb3 B A ≤
        nonuniformPivotBroadcastKL 3 3 lam mixedProb3 mixedOptimalKernel A →
        B = mixedOptimalKernel) := by
    intro B hB
    rcases mem_nonuniformBroadcastFeasible_iff.mp hB with ⟨hAdm, hSupp, hOut⟩
    rcases mem_nonuniformBroadcastAdmissible_iff.mp hAdm with ⟨hl, _, _⟩
    have hnn2 := isNonnegTensor_iff.mp (hl 2 (by decide)).1
    have hnn3 := isNonnegTensor_iff.mp (hl 3 (by decide)).1
    have hswB (a b c : Fin 3) : B 3 ![a, c, b] = B 3 ![a, b, c] := by
      have h1 := (isFrontSymmetric_iff.mp (hl 3 (by decide)).2) (Equiv.swap (1 : Fin 3) 2)
        (fun i hi ↦ by
          have hi0 : i = 0 := Fin.ext (by omega)
          subst hi0; decide) ![a, b, c]
      refine Eq.trans ?_ h1; congr 1; funext i; fin_cases i <;> rfl
    let α : ℝ := Real.log (4 / 9); let β : ℝ := Real.log 2
    have hl49 : Real.log (4 / 9 : ℝ) = α := rfl
    have hl169 : Real.log (16 / 9 : ℝ) = α + 2 * β := by
      dsimp only [α, β]; rw [show (16 / 9 : ℝ) = (4 / 9) * 2 ^ 2 by norm_num,
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
    have hl89 : Real.log (8 / 9 : ℝ) = α + β := by
      dsimp only [α, β]; rw [show (8 / 9 : ℝ) = (4 / 9) * 2 by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
    have hLin (T : LayeredTensor 3) (hTa : T ∈ NonuniformBroadcastAdmissible 3 3 lam mixedProb3)
        (hTs2 : SupportSubset (T 2) (A 2)) (hTs3 : SupportSubset (T 3) (A 3))
        (hTsw : ∀ a b c : Fin 3, T 3 ![a, c, b] = T 3 ![a, b, c]) :
        (1 / 2 : ℝ) * (∑ j : Fin 2 → Fin 3, mixedProb3 (j 0) * T 2 j *
            (Real.log (mixedOptimalKernel 2 j / A 2 j) + 1)) +
          (1 / 2) * (∑ j : Fin 3 → Fin 3, mixedProb3 (j 0) * T 3 j *
            (Real.log (mixedOptimalKernel 3 j / A 3 j) + 1)) =
        (∑ a : Fin 3, mixedProb3 a * (if a = 2 then 1 else α + 1)) + 2 * β * mixedProb3 2 := by
      rcases mem_nonuniformBroadcastAdmissible_iff.mp hTa with ⟨_, hTr, hTs⟩
      have h2t (a b : Fin 3) : mixedProb3 a * T 2 ![a, b] *
            (Real.log (mixedOptimalKernel 2 ![a, b] / A 2 ![a, b]) + 1) =
          mixedProb3 a * (if a = 2 then 1 else α + 1) * T 2 ![a, b] +
            (if b = 2 then 2 * β * (mixedProb3 a * T 2 ![a, b]) else 0) := by
        by_cases hab : a = b
        · subst hab; simp [supportSubset_iff.mp hTs2 ![a, a] (by simp [hA2_val])]
        · rw [hA2_val]; fin_cases a <;> fin_cases b <;>
            first | exact absurd rfl hab |
              (dsimp only [mixedOptimalKernel]; norm_num [Real.log_one]; done) |
              (dsimp only [mixedOptimalKernel]; norm_num [Real.log_one];
                simp only [hl49, hl169]; ring)
      have h3t (a b c : Fin 3) : mixedProb3 a * T 3 ![a, b, c] *
            (Real.log (mixedOptimalKernel 3 ![a, b, c] / A 3 ![a, b, c]) + 1) =
          mixedProb3 a * (if a = 2 then 1 else α + 1) * T 3 ![a, b, c] +
            (if b = 2 then β * (mixedProb3 a * T 3 ![a, b, c]) else 0) +
            (if c = 2 then β * (mixedProb3 a * T 3 ![a, b, c]) else 0) := by
        by_cases hd : a ≠ b ∧ a ≠ c ∧ b ≠ c
        · have hm_val : mixedOptimalKernel 3 ![a, b, c] / A 3 ![a, b, c] =
              if a = 2 then 1 else 8 / 9 := by
            rw [hA3_val, mixedOptimalKernel_three_apply]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              hd.1, hd.2.1, hd.2.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
            by_cases ha2 : a = 2 <;> simp [ha2]; norm_num
          have h2' : a = 2 ∨ b = 2 ∨ c = 2 := by
            have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
            have h1 : a.val ≠ b.val := fun h ↦ hd.1 (Fin.ext h)
            have h2 : a.val ≠ c.val := fun h ↦ hd.2.1 (Fin.ext h)
            have h3 : b.val ≠ c.val := fun h ↦ hd.2.2 (Fin.ext h)
            rcases (by omega : a.val = 2 ∨ b.val = 2 ∨ c.val = 2) with h | h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Or.inl (Fin.ext h))
            · exact Or.inr (Or.inr (Fin.ext h))
          rw [hm_val]
          rcases h2' with rfl | rfl | rfl
          · have hbn : b ≠ 2 := hd.1.symm; have hcn : c ≠ 2 := hd.2.1.symm
            simp [hbn, hcn, Real.log_one]
          · have han : a ≠ 2 := hd.1; have hcn : c ≠ 2 := hd.2.2.symm
            simp [han, hcn, hl89]; ring
          · have han : a ≠ 2 := hd.2.1; have hbn : b ≠ 2 := hd.2.2
            simp [han, hbn, hl89]; ring
        · simp [supportSubset_iff.mp hTs3 ![a, b, c] (by rw [hA3_val]; simp [hd])]
      have h2eq : (∑ j : Fin 2 → Fin 3, mixedProb3 (j 0) * T 2 j *
            (Real.log (mixedOptimalKernel 2 j / A 2 j) + 1)) =
          (∑ a : Fin 3, mixedProb3 a * (if a = 2 then 1 else α + 1) * broadcastRowSum (T 2) a) +
            2 * β * broadcastStep (T 2) mixedProb3 2 := by
        rw [sum_fin2]
        have hsum : (∑ a : Fin 3, ∑ b : Fin 3, mixedProb3 (![a, b] 0) * T 2 ![a, b] *
            (Real.log (mixedOptimalKernel 2 ![a, b] / A 2 ![a, b]) + 1)) =
            ∑ a : Fin 3, ∑ b : Fin 3,
              (mixedProb3 a * (if a = 2 then 1 else α + 1) * T 2 ![a, b] +
                (if b = 2 then 2 * β * (mixedProb3 a * T 2 ![a, b]) else 0)) :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ h2t a b
        rw [hsum]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← broadcastRowSum_two]
        congr 1; rw [Finset.sum_comm]
        have hfin : (∑ b : Fin 3, ∑ a : Fin 3,
            if b = 2 then 2 * β * (mixedProb3 a * T 2 ![a, b]) else 0) =
            ∑ a : Fin 3, 2 * β * (mixedProb3 a * T 2 ![a, 2]) := by
          rw [Finset.sum_eq_single 2 (fun b _ hb ↦ by simp [hb])
            (fun h ↦ absurd (Finset.mem_univ 2) h)]
          simp
        rw [hfin, broadcastStep_two, Finset.mul_sum]
      have h3eq : (∑ j : Fin 3 → Fin 3, mixedProb3 (j 0) * T 3 j *
            (Real.log (mixedOptimalKernel 3 j / A 3 j) + 1)) =
          (∑ a : Fin 3, mixedProb3 a * (if a = 2 then 1 else α + 1) * broadcastRowSum (T 3) a) +
            2 * β * broadcastStep (T 3) mixedProb3 2 := by
        rw [sum_fin3]
        have hsum : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
            mixedProb3 (![a, b, c] 0) * T 3 ![a, b, c] *
              (Real.log (mixedOptimalKernel 3 ![a, b, c] / A 3 ![a, b, c]) + 1)) =
            ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
              (mixedProb3 a * (if a = 2 then 1 else α + 1) * T 3 ![a, b, c] +
                (if b = 2 then β * (mixedProb3 a * T 3 ![a, b, c]) else 0) +
                (if c = 2 then β * (mixedProb3 a * T 3 ![a, b, c]) else 0)) :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
            Finset.sum_congr rfl fun c _ ↦ h3t a b c
        rw [hsum]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← broadcastRowSum_three]
        have hs1 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
            if b = 2 then β * (mixedProb3 a * T 3 ![a, b, c]) else 0) =
            β * broadcastStep (T 3) mixedProb3 2 := by
          have hfin (a : Fin 3) : (∑ b : Fin 3, ∑ c : Fin 3,
              if b = 2 then β * (mixedProb3 a * T 3 ![a, b, c]) else 0) =
              ∑ c : Fin 3, β * (mixedProb3 a * T 3 ![a, 2, c]) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_; simp
          simp_rw [hfin, broadcastStep_three, Finset.mul_sum]
        have hs2 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
            if c = 2 then β * (mixedProb3 a * T 3 ![a, b, c]) else 0) =
            β * broadcastStep (T 3) mixedProb3 2 := by
          have hfin (a b : Fin 3) : (∑ c : Fin 3,
              if c = 2 then β * (mixedProb3 a * T 3 ![a, b, c]) else 0) =
              β * (mixedProb3 a * T 3 ![a, b, 2]) := by simp
          have hsw2 (a b : Fin 3) : T 3 ![a, b, 2] = T 3 ![a, 2, b] := hTsw a 2 b
          simp_rw [hfin, hsw2, broadcastStep_three, Finset.mul_sum]
        rw [hs1, hs2]; ring
      have hrc (a : Fin 3) :
          (1 / 2 : ℝ) * broadcastRowSum (T 2) a + (1 / 2) * broadcastRowSum (T 3) a = 1 := by
        have ha := hTr a; rw [hIcc, Finset.sum_pair (by decide)] at ha; simpa [lam] using ha
      have hsc : (1 / 2 : ℝ) * broadcastStep (T 2) mixedProb3 2 +
          (1 / 2) * broadcastStep (T 3) mixedProb3 2 = mixedProb3 2 := by
        have hs := congr_fun hTs 2
        rw [nonuniformBroadcastStep_apply, hIcc, Finset.sum_pair (by decide)] at hs
        simpa [lam] using hs
      rw [h2eq, h3eq]
      have hmain : (1 / 2 : ℝ) * ((∑ a : Fin 3, mixedProb3 a * (if a = 2 then 1 else α + 1) *
              broadcastRowSum (T 2) a) + 2 * β * broadcastStep (T 2) mixedProb3 2) +
            (1 / 2) * ((∑ a : Fin 3, mixedProb3 a * (if a = 2 then 1 else α + 1) *
              broadcastRowSum (T 3) a) + 2 * β * broadcastStep (T 3) mixedProb3 2) =
          (∑ a : Fin 3, mixedProb3 a * (if a = 2 then 1 else α + 1) *
              ((1 / 2) * broadcastRowSum (T 2) a + (1 / 2) * broadcastRowSum (T 3) a)) +
            2 * β * ((1 / 2) * broadcastStep (T 2) mixedProb3 2 +
              (1 / 2) * broadcastStep (T 3) mixedProb3 2) := by
        rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
        have hsum_a : (∑ a : Fin 3, (1 / 2 : ℝ) * (mixedProb3 a * (if a = 2 then 1 else α + 1) *
              broadcastRowSum (T 2) a) + ∑ a : Fin 3, (1 / 2) * (mixedProb3 a *
              (if a = 2 then 1 else α + 1) * broadcastRowSum (T 3) a)) =
            ∑ a : Fin 3, mixedProb3 a * (if a = 2 then 1 else α + 1) *
              ((1 / 2) * broadcastRowSum (T 2) a + (1 / 2) * broadcastRowSum (T 3) a) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ ↦ by ring
        linarith [hsum_a]
      rw [hmain]; simp_rw [hrc, mul_one, hsc]
    have hLinB := hLin B hAdm (hSupp 2 (by decide)) (hSupp 3 (by decide)) hswB
    have hLinOpt := hLin mixedOptimalKernel (mem_nonuniformBroadcastFeasible_iff.mp hFeas).1
      (supportSubset_iff.mpr fun j hj ↦ ((hasSameSupport_iff.mp hSame2) j).mpr hj)
      (supportSubset_iff.mpr fun j hj ↦ ((hasSameSupport_iff.mp hSame3) j).mpr hj) hm3_sw
    let br2 (j : Fin 2 → Fin 3) := bregDiff (B 2 j) (mixedOptimalKernel 2 j) (A 2 j)
    let br3 (j : Fin 3 → Fin 3) := bregDiff (B 3 j) (mixedOptimalKernel 3 j) (A 3 j)
    have hbr2 (j : Fin 2 → Fin 3) : 0 ≤ br2 j ∧ (br2 j = 0 → B 2 j = mixedOptimalKernel 2 j) := by
      have hpt (a b : Fin 3) : 0 ≤ bregDiff (B 2 ![a, b]) (mixedOptimalKernel 2 ![a, b])
          (A 2 ![a, b]) ∧ (bregDiff (B 2 ![a, b]) (mixedOptimalKernel 2 ![a, b]) (A 2 ![a, b]) = 0 →
            B 2 ![a, b] = mixedOptimalKernel 2 ![a, b]) := by
        by_cases hab : a = b
        · subst hab
          have hA0 : A 2 ![a, a] = 0 := by rw [hA2_val]; simp
          have hm : mixedOptimalKernel 2 ![a, a] = 0 :=
            ((hasSameSupport_iff.mp hSame2) _).mpr hA0
          have hb : B 2 ![a, a] = 0 := supportSubset_iff.mp (hSupp 2 (by decide)) _ hA0
          exact ⟨by simp [hb, hm], fun _ ↦ hb.trans hm.symm⟩
        · have hA : 0 < A 2 ![a, b] := by rw [hA2_val]; simp [hab]
          have hy : 0 < mixedOptimalKernel 2 ![a, b] := by
            fin_cases a <;> fin_cases b <;>
              first | exact absurd rfl hab | norm_num [mixedOptimalKernel]
          exact bregDiff_nonneg (hnn2 _) hy hA
      simpa only [br2, fin2_eta] using hpt (j 0) (j 1)
    have hbr3 (j : Fin 3 → Fin 3) : 0 ≤ br3 j ∧ (br3 j = 0 → B 3 j = mixedOptimalKernel 3 j) := by
      by_cases hc : j 0 ≠ j 1 ∧ j 0 ≠ j 2 ∧ j 1 ≠ j 2
      · have hA : 0 < A 3 j := by rw [hA3_val]; simp [hc]
        have hy : 0 < mixedOptimalKernel 3 j := by
          rw [← fin3_eta j, mixedOptimalKernel_three_apply]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            hc.1, hc.2.1, hc.2.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          by_cases h0 : j 0 = 2 <;> simp [h0]
        exact bregDiff_nonneg (hnn3 j) hy hA
      · have hA0 : A 3 j = 0 := by rw [hA3_val]; simp [hc]
        have hm : mixedOptimalKernel 3 j = 0 := ((hasSameSupport_iff.mp hSame3) j).mpr hA0
        have hb : B 3 j = 0 := supportSubset_iff.mp (hSupp 3 (by decide)) j hA0
        exact ⟨by simp [br3, hb, hm], fun _ ↦ hb.trans hm.symm⟩
    have hid2 : pivotWeightedBroadcastKL mixedProb3 (B 2) (A 2) -
        pivotWeightedBroadcastKL mixedProb3 (mixedOptimalKernel 2) (A 2) =
        (∑ j : Fin 2 → Fin 3, mixedProb3 (j 0) * br2 j) +
          ((∑ j : Fin 2 → Fin 3, mixedProb3 (j 0) * B 2 j *
              (Real.log (mixedOptimalKernel 2 j / A 2 j) + 1)) -
            (∑ j : Fin 2 → Fin 3, mixedProb3 (j 0) * mixedOptimalKernel 2 j *
              (Real.log (mixedOptimalKernel 2 j / A 2 j) + 1))) := by
      rw [pivotWeightedBroadcastKL_of_pos (by omega),
        pivotWeightedBroadcastKL_of_pos (by omega)]
      change (∑ j : Fin 2 → Fin 3, mixedProb3 (j 0) *
          (B 2 j * Real.log (B 2 j / A 2 j))) -
        (∑ j : Fin 2 → Fin 3, mixedProb3 (j 0) *
          (mixedOptimalKernel 2 j * Real.log (mixedOptimalKernel 2 j / A 2 j))) = _
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change _ = mixedProb3 (j 0) * bregDiff _ _ _ + _
      rw [bregDiff_def]; ring
    have hid3 : pivotWeightedBroadcastKL mixedProb3 (B 3) (A 3) -
        pivotWeightedBroadcastKL mixedProb3 (mixedOptimalKernel 3) (A 3) =
        (∑ j : Fin 3 → Fin 3, mixedProb3 (j 0) * br3 j) +
          ((∑ j : Fin 3 → Fin 3, mixedProb3 (j 0) * B 3 j *
              (Real.log (mixedOptimalKernel 3 j / A 3 j) + 1)) -
            (∑ j : Fin 3 → Fin 3, mixedProb3 (j 0) * mixedOptimalKernel 3 j *
              (Real.log (mixedOptimalKernel 3 j / A 3 j) + 1))) := by
      rw [pivotWeightedBroadcastKL_of_pos (by omega),
        pivotWeightedBroadcastKL_of_pos (by omega)]
      change (∑ j : Fin 3 → Fin 3, mixedProb3 (j 0) *
          (B 3 j * Real.log (B 3 j / A 3 j))) -
        (∑ j : Fin 3 → Fin 3, mixedProb3 (j 0) *
          (mixedOptimalKernel 3 j * Real.log (mixedOptimalKernel 3 j / A 3 j))) = _
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change _ = mixedProb3 (j 0) * bregDiff _ _ _ + _
      rw [bregDiff_def]; ring
    have hDecomp : nonuniformPivotBroadcastKL 3 3 lam mixedProb3 B A -
        nonuniformPivotBroadcastKL 3 3 lam mixedProb3 mixedOptimalKernel A =
        (1 / 2) * (∑ j : Fin 2 → Fin 3, mixedProb3 (j 0) * br2 j) +
          (1 / 2) * (∑ j : Fin 3 → Fin 3, mixedProb3 (j 0) * br3 j) := by
      rw [nonuniformPivotBroadcastKL_apply, nonuniformPivotBroadcastKL_apply, hIcc,
        Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      have hl2 : lam 2 = 1 / 2 := by simp [lam]
      have hl3 : lam 3 = 1 / 2 := by simp [lam]
      rw [hl2, hl3]
      linarith [hid2, hid3, hLinB, hLinOpt]
    have hp_pos (a : Fin 3) : 0 < mixedProb3 a := by fin_cases a <;> norm_num [mixedProb3]
    have hs2_nn : 0 ≤ ∑ j : Fin 2 → Fin 3, mixedProb3 (j 0) * br2 j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp_pos _).le (hbr2 j).1
    have hs3_nn : 0 ≤ ∑ j : Fin 3 → Fin 3, mixedProb3 (j 0) * br3 j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp_pos _).le (hbr3 j).1
    refine ⟨by linarith, fun hle ↦ ?_⟩
    have hz2 : ∑ j : Fin 2 → Fin 3, mixedProb3 (j 0) * br2 j = 0 := by linarith
    have hz3 : ∑ j : Fin 3 → Fin 3, mixedProb3 (j 0) * br3 j = 0 := by linarith
    have h2_eq : B 2 = mixedOptimalKernel 2 := funext fun j ↦ (hbr2 j).2 <|
      (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (hp_pos _).le (hbr2 i).1).mp hz2 j (Finset.mem_univ _))).resolve_left
        (hp_pos _).ne'
    have h3_eq : B 3 = mixedOptimalKernel 3 := funext fun j ↦ (hbr3 j).2 <|
      (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (hp_pos _).le (hbr3 i).1).mp hz3 j (Finset.mem_univ _))).resolve_left
        (hp_pos _).ne'
    funext k; by_cases hk : k ∈ Finset.Icc 2 3
    · rw [hIcc] at hk; fin_cases hk <;> [exact h2_eq; exact h3_eq]
    · rw [hOut k hk]; rw [hIcc] at hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rcases k with _ | _ | _ | _ | k <;>
        first | exact absurd rfl hk.1 | exact absurd rfl hk.2 | rfl
  refine ⟨broadcast_nonuniform_p_no_outer_scaling.1,
    isOneTailUniform_iff.mpr ⟨by omega, fun e he ↦ by
      rw [completeOneTail3x3, Finset.mem_coe, completeOneTail3x3Edges, Finset.mem_map] at he
      rcases he with ⟨i, _, rfl⟩
      fin_cases i <;> decide⟩,
    fun k hk ↦ by rw [hIcc] at hk; fin_cases hk <;> norm_num [lam],
    by rw [hIcc, Finset.sum_pair (by decide)]; norm_num [lam],
    posProb3_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hFeas, hSame2, hSame3, hOpt, ?_⟩
  rintro ⟨u, v, hSc⟩
  have h02 := congr_fun (hSc 2 (by decide)) ![0, 2]
  have h20 := congr_fun (hSc 2 (by decide)) ![2, 0]
  have h012 := congr_fun (hSc 3 (by decide)) ![0, 1, 2]
  have h201 := congr_fun (hSc 3 (by decide)) ![2, 0, 1]
  rw [broadcastScale_two_apply, broadcastPrior_apply_of_pos (by omega), hA2_val] at h02 h20
  rw [broadcastScale_three_apply, broadcastPrior_apply_of_pos (by omega), hA3_val] at h012 h201
  norm_num [mixedOptimalKernel] at h02 h20 h012 h201
  have hrel : mixedProb3 0 * (1 / 2) * u 0 * (v 1 * v 2) * (mixedProb3 2 * (1 / 2) * u 2 * v 0) =
      mixedProb3 0 * (1 / 2) * u 0 * v 2 * (mixedProb3 2 * (1 / 2) * u 2 * (v 0 * v 1)) := by
    ring
  rw [← h012, ← h20, ← h02, ← h201] at hrel
  norm_num at hrel

/-! ### Broadcast Sinkhorn Counterexamples (`Formalization Notes` 3a & Gauge Witness) -/

/-- Multiplicative gauge non-uniqueness of fixed points of `sinkhornBroadcastStep`: on
`completeDigraph2` with `p = (1/2, 1/2)`, every positive `c > 0` yields a fixed point
`(fun _ ↦ 2 * c, fun _ ↦ c⁻¹)`, illustrating why `v2` Proposition 3 (`main.tex:439-441`) states
fixed-point existence rather than uniqueness of `(u^\star, v^\star)`. -/
theorem sinkhornBroadcast_gauge_nonunique :
    let lam : ℕ → ℝ := fun k ↦ if k = 2 then 1 else 0
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let A : LayeredTensor 2 := fun k ↦
      if hk : k = 2 then hk ▸ broadcastAdjTensor 2 2 completeDigraph2 else 0
    let uv : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ) := fun c ↦ (fun _ ↦ 2 * c, fun _ ↦ c⁻¹)
    p ∈ PosProbSimplex 2 ∧
      (∀ c : ℝ, 0 < c → (∀ i, 0 < (uv c).1 i) ∧ (∀ i, 0 < (uv c).2 i) ∧
        sinkhornBroadcastStep 2 2 lam p A (uv c) = uv c) ∧
      uv 1 ≠ uv 2 := by
  intro lam p A uv
  have hIcc : (Finset.Icc 2 2 : Finset ℕ) = {2} := by decide
  have hA2 (a b : Fin 2) : A 2 ![a, b] = if a = b then 0 else 1 := by
    simp only [A, ↓reduceDIte]; exact broadcastAdjTensor_K2_apply a b
  have hp_mem : p ∈ PosProbSimplex 2 := posProb2_mem (by norm_num) (by norm_num) (by norm_num)
  have hfix (c : ℝ) (hc : 0 < c) : (∀ i, 0 < (uv c).1 i) ∧ (∀ i, 0 < (uv c).2 i) ∧
      sinkhornBroadcastStep 2 2 lam p A (uv c) = uv c := by
    have hphi (a : Fin 2) : broadcastPhi 2 2 lam p A (uv c).1 (uv c).2 a = 1 := by
      rw [broadcastPhi_apply, hIcc, Finset.sum_singleton, broadcastRowSum_two, Fin.sum_univ_two]
      simp only [lam, ↓reduceIte, one_mul, broadcastScale_two_apply,
        broadcastPrior_apply_of_pos Nat.zero_lt_two, hA2]
      fin_cases a <;> simp [uv, p] <;> field_simp
    have hu' : (fun a ↦ (uv c).1 a / broadcastPhi 2 2 lam p A (uv c).1 (uv c).2 a) = (uv c).1 := by
      funext a; rw [hphi a, div_one]
    have heta (r : Fin 2) : broadcastEta 2 2 lam p A (uv c).1 (uv c).2 r = p r := by
      rw [broadcastEta_apply, hIcc, Finset.sum_singleton, broadcastStep_two, Fin.sum_univ_two]
      simp only [lam, ↓reduceIte, one_mul, broadcastScale_two_apply,
        broadcastPrior_apply_of_pos Nat.zero_lt_two, hA2]
      fin_cases r <;> (simp [uv, p]; field_simp)
    refine ⟨fun _ ↦ by positivity, fun _ ↦ by positivity, ?_⟩
    rw [sinkhornBroadcastStep_def]; dsimp only
    rw [hu']; congr 1; funext r; rw [heta r, div_self (by fin_cases r <;> norm_num [p]), mul_one]
  refine ⟨hp_mem, hfix, fun h ↦ ?_⟩
  have h0 := congr_fun (congr_arg Prod.fst h) 0; norm_num [uv] at h0

private def oneTail3x4Cond (x : Fin 4 × Fin 4 × Fin 4) : Bool :=
  decide (x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 < x.2.2)

private def mkOneTail3x4Edge (x : {y : Fin 4 × Fin 4 × Fin 4 // oneTail3x4Cond y = true}) :
    DirectedHyperedge (Fin 4) :=
  have hx : x.1.1 ≠ x.1.2.1 ∧ x.1.1 ≠ x.1.2.2 ∧ x.1.2.1 < x.1.2.2 := by
    have hf := x.2
    rw [oneTail3x4Cond] at hf
    exact of_decide_eq_true hf
  ⟨{x.1.1}, {x.1.2.1, x.1.2.2}, Finset.singleton_nonempty _,
    ⟨x.1.2.1, Finset.mem_insert_self _ _⟩,
    Finset.disjoint_singleton_left.mpr fun hmem ↦ by
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h <;> [exact hx.1 h; exact hx.2.1 h]⟩

private lemma mkOneTail3x4Edge_injective : Function.Injective mkOneTail3x4Edge := by
  rintro ⟨⟨a₁, b₁, c₁⟩, h₁⟩ ⟨⟨a₂, b₂, c₂⟩, h₂⟩ heq
  have ha : a₁ = a₂ := Finset.singleton_injective (congrArg DirectedHyperedge.tail heq)
  have hh : ({b₁, c₁} : Finset (Fin 4)) = {b₂, c₂} := congrArg DirectedHyperedge.head heq
  have hx₁ : a₁ ≠ b₁ ∧ a₁ ≠ c₁ ∧ b₁ < c₁ := by
    rw [oneTail3x4Cond] at h₁
    exact of_decide_eq_true h₁
  have hx₂ : a₂ ≠ b₂ ∧ a₂ ≠ c₂ ∧ b₂ < c₂ := by
    rw [oneTail3x4Cond] at h₂
    exact of_decide_eq_true h₂
  have hx₁lt : b₁.val < c₁.val := Fin.lt_def.mp hx₁.2.2
  have hx₂lt : b₂.val < c₂.val := Fin.lt_def.mp hx₂.2.2
  have hb₁ : b₁ = b₂ ∨ b₁ = c₂ := by
    have hmem : b₁ ∈ ({b₂, c₂} : Finset (Fin 4)) := hh ▸ Finset.mem_insert_self b₁ {c₁}
    rwa [Finset.mem_insert, Finset.mem_singleton] at hmem
  have hc₁ : c₁ = b₂ ∨ c₁ = c₂ := by
    have hmem : c₁ ∈ ({b₂, c₂} : Finset (Fin 4)) :=
      hh ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₁)
    rwa [Finset.mem_insert, Finset.mem_singleton] at hmem
  have hb : b₁ = b₂ := by
    rcases hb₁ with rfl | rfl
    · rfl
    · rcases hc₁ with rfl | hcc
      · omega
      · rw [hcc] at hx₁lt; omega
  have hc : c₁ = c₂ := by
    rcases hc₁ with rfl | rfl
    · rw [hb] at hx₁lt; omega
    · rfl
  exact Subtype.ext (Prod.ext ha (Prod.ext hb hc))

private def completeOneTail3x4Edges : Finset (DirectedHyperedge (Fin 4)) :=
  ((Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4)).filter
      (fun x ↦ oneTail3x4Cond x = true)).attach.map
    ⟨fun x ↦ mkOneTail3x4Edge ⟨x.1, by have h := (Finset.mem_filter.mp x.2).2; exact h⟩, by
      intro x₁ x₂ heq
      have h := mkOneTail3x4Edge_injective heq
      exact Subtype.ext (congrArg (fun z : {y // oneTail3x4Cond y = true} ↦ z.1) h)⟩

/-- Complete `3`-uniform one-tail directed hypergraph on `Fin 4` (`12` hyperedges). -/
def completeOneTail3x4 : DirectedHypergraph (Fin 4) where
  edges := (completeOneTail3x4Edges : Set (DirectedHyperedge (Fin 4)))

private def oneTail3x4At (v : Fin 4) (x : Fin 4 × Fin 4 × Fin 4) : Bool :=
  decide (x.1 = v ∧ x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 < x.2.2)

private def oneTail3x4SetAt (v : Fin 4) : Finset (Fin 4 × Fin 4 × Fin 4) :=
  (Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4)).filter fun x ↦ oneTail3x4At v x = true

private lemma oneTail3x4SetAt_card (v : Fin 4) : #(oneTail3x4SetAt v) = 3 := by
  fin_cases v <;> decide

private lemma mem_oneTail3x4SetAt_iff (v : Fin 4) (x : Fin 4 × Fin 4 × Fin 4) :
    x ∈ oneTail3x4SetAt v ↔ x.1 = v ∧ oneTail3x4Cond x = true := by
  rw [oneTail3x4SetAt, Finset.mem_filter, oneTail3x4At, oneTail3x4Cond]
  constructor
  · intro h
    have h1 := of_decide_eq_true h.2
    exact ⟨h1.1, decide_eq_true h1.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Finset.mem_univ x, decide_eq_true ⟨h1, of_decide_eq_true h2⟩⟩

private lemma directedOutDegree_completeOneTail3x4 (v : Fin 4) :
    directedOutDegree completeOneTail3x4 v = 3 := by
  classical
  rw [completeOneTail3x4, directedOutDegree_apply, ncard_filter_coe_finset]
  have hbij : #(oneTail3x4SetAt v) = #(completeOneTail3x4Edges.filter fun e ↦ e.tail = {v}) :=
    Finset.card_bij
      (fun x hx ↦ mkOneTail3x4Edge ⟨x, ((mem_oneTail3x4SetAt_iff v x).mp hx).2⟩)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨by
        rw [completeOneTail3x4Edges, Finset.mem_map]
        refine ⟨⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x,
          ((mem_oneTail3x4SetAt_iff v x).mp hx).2⟩⟩, Finset.mem_attach _ _, rfl⟩,
        by
          change ({x.1} : Finset (Fin 4)) = {v}
          rw [((mem_oneTail3x4SetAt_iff v x).mp hx).1]⟩)
      (fun _ _ _ _ heq ↦ congrArg Subtype.val (mkOneTail3x4Edge_injective heq))
      (fun e he ↦ by
        have he1 := (Finset.mem_filter.mp he).1
        have he2 := (Finset.mem_filter.mp he).2
        rw [completeOneTail3x4Edges, Finset.mem_map] at he1
        rcases he1 with ⟨⟨x, hx⟩, _, rfl⟩
        have hx1 : x.1 = v := Finset.singleton_injective he2
        exact ⟨x, (mem_oneTail3x4SetAt_iff v x).mpr ⟨hx1, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
  rw [← hbij]
  exact oneTail3x4SetAt_card v

/-- Explicit entrywise formula for `broadcastAdjTensor 3 4 completeOneTail3x4`. -/
theorem broadcastAdjTensor_3_4_apply (j : Fin 3 → Fin 4) :
    broadcastAdjTensor 3 4 completeOneTail3x4 j =
      if j 0 ≠ j 1 ∧ j 0 ≠ j 2 ∧ j 1 ≠ j 2 then 1 / 6 else 0 := by
  classical
  have hrec (a b c : Fin 4) : receiverFinset ![a, b, c] = {b, c} := by
    have hf : (Finset.univ.filter fun i : Fin 3 ↦ 0 < i.val) = {1, 2} := by decide
    rw [receiverFinset_apply, hf, Finset.image_insert, Finset.image_singleton]; rfl
  have hex (a b c : Fin 4) :
      (#({b, c} : Finset (Fin 4)) = 2 ∧
        ∃ e ∈ completeOneTail3x4.edges, e.tail = {a} ∧ e.head = {b, c}) ↔
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    constructor
    · rintro ⟨hcard, e, _, het, heh⟩
      have hbc : b ≠ c := fun h ↦ by subst h; simp at hcard
      have ha : a ∉ ({b, c} : Finset (Fin 4)) :=
        Finset.disjoint_singleton_left.mp (het ▸ heh ▸ e.disjoint)
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      exact ⟨ha.1, ha.2, hbc⟩
    · rintro ⟨hab, hac, hbc⟩
      refine ⟨Finset.card_pair hbc, ?_⟩
      by_cases hlt : b < c
      · have hcond : oneTail3x4Cond (a, b, c) = true := by
          rw [oneTail3x4Cond]; exact decide_eq_true ⟨hab, hac, hlt⟩
        refine ⟨mkOneTail3x4Edge ⟨(a, b, c), hcond⟩, ?_, rfl, rfl⟩
        rw [completeOneTail3x4, Finset.mem_coe, completeOneTail3x4Edges, Finset.mem_map]
        exact ⟨⟨(a, b, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩⟩,
          Finset.mem_attach _ _, rfl⟩
      · have hgt : c < b := Fin.lt_def.mpr (by
          have hne : b.val ≠ c.val := fun h ↦ hbc (Fin.ext h)
          have hnl : ¬ b.val < c.val := fun h ↦ hlt (Fin.lt_def.mpr h)
          omega)
        have hcond : oneTail3x4Cond (a, c, b) = true := by
          rw [oneTail3x4Cond]; exact decide_eq_true ⟨hac, hab, hgt⟩
        refine ⟨mkOneTail3x4Edge ⟨(a, c, b), hcond⟩, ?_, rfl, ?_⟩
        · rw [completeOneTail3x4, Finset.mem_coe, completeOneTail3x4Edges, Finset.mem_map]
          exact ⟨⟨(a, c, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩⟩,
            Finset.mem_attach _ _, rfl⟩
        · dsimp only [mkOneTail3x4Edge]
          exact Finset.pair_comm c b
  rw [← fin3_eta j, congr_fun (broadcastAdjTensor_def 3 4 completeOneTail3x4) ![j 0, j 1, j 2]]
  simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.reduceSub, Nat.factorial_two, Nat.cast_ofNat]
  have hdeg0 : directedOutDegree completeOneTail3x4 (![j 0, j 1, j 2] ⟨0, Nat.zero_lt_succ 2⟩) =
      3 := directedOutDegree_completeOneTail3x4 _
  have hval : (1 : ℝ) / ((3 : ℝ) * 2) = 1 / 6 := by norm_num
  have hm' := hex (j 0) (j 1) (j 2)
  rw [← hrec (j 0) (j 1) (j 2)] at hm'
  change (if #(receiverFinset ![j 0, j 1, j 2]) = 2 ∧ ∃ e ∈ completeOneTail3x4.edges,
      e.tail = {j 0} ∧ e.head = receiverFinset ![j 0, j 1, j 2] then
        (1 : ℝ) / ((directedOutDegree completeOneTail3x4
          (![j 0, j 1, j 2] ⟨0, Nat.zero_lt_succ 2⟩) : ℝ) * 2)
      else 0) = _
  rw [hdeg0, Nat.cast_ofNat, hval]
  exact if_congr hm' rfl rfl

/-- For `k = 3`, one step of `sinkhornBroadcastStep` from `(1, 1)` does not enforce
`η(u⁺, v⁺) = p` even on a genuinely Slater-feasible instance (`completeOneTail3x4` with
`p = (2/9, 5/18, 2/9, 5/18)`), showing that Algorithm 1's un-damped `v`-update is not an exact
dual block maximization (`v2` `main.tex:433, 456-463`) because receiver scaling enters
quadratically in `broadcastScale` yet uses exponent `1` on `p ⊘ η`. -/
theorem sinkhornBroadcast_one_step_eta_ne_p :
    let lam : ℕ → ℝ := fun k ↦ if k = 3 then 1 else 0
    let p : Fin 4 → ℝ := ![2 / 9, 5 / 18, 2 / 9, 5 / 18]
    let A : LayeredTensor 4 := fun k ↦
      if hk : k = 3 then hk ▸ broadcastAdjTensor 3 4 completeOneTail3x4 else 0
    let uv₁ := sinkhornBroadcastStep 3 4 lam p A (fun _ ↦ 1, fun _ ↦ 1)
    IsOneTailUniform 3 completeOneTail3x4 ∧
      (∀ v : Fin 4, 0 < directedOutDegree completeOneTail3x4 v) ∧
      p ∈ PosProbSimplex 4 ∧
      (IsNonnegTensor (A 3) ∧ IsFrontSymmetric (A 3)) ∧
      (∃ B₀ ∈ BroadcastFeasible 3 4 p (A 3), HasSameSupport B₀ (A 3)) ∧
      broadcastEta 3 4 lam p A uv₁.1 uv₁.2 ≠ p := by
  intro lam p A uv₁
  have hIcc : (Finset.Icc 2 3 : Finset ℕ) = {2, 3} := by decide
  have hUnif : IsOneTailUniform 3 completeOneTail3x4 := by
    refine isOneTailUniform_iff.mpr ⟨by omega, fun e he ↦ ?_⟩
    rw [completeOneTail3x4, Finset.mem_coe, completeOneTail3x4Edges, Finset.mem_map] at he
    rcases he with ⟨⟨x, hx⟩, _, rfl⟩
    have hf := (Finset.mem_filter.mp hx).2
    rw [oneTail3x4Cond] at hf
    exact ⟨Finset.card_singleton x.1, Finset.card_pair (of_decide_eq_true hf).2.2.ne⟩
  have hDegPos (v : Fin 4) : 0 < directedOutDegree completeOneTail3x4 v := by
    rw [directedOutDegree_completeOneTail3x4 v]; omega
  have hp_mem : p ∈ PosProbSimplex 4 := mem_posProbSimplex_iff.mpr
    ⟨⟨fun i ↦ by fin_cases i <;> norm_num [p],
      by rw [Fin.sum_univ_four]; norm_num [p]⟩,
      fun i ↦ by fin_cases i <;> norm_num [p]⟩
  have hA3_eq : A 3 = broadcastAdjTensor 3 4 completeOneTail3x4 := by
    simp only [A, ↓reduceDIte]
  have hA3_nn : IsNonnegTensor (A 3) := by
    rw [hA3_eq]; exact isNonnegTensor_broadcastAdjTensor 3 4 _
  have hA3_fs : IsFrontSymmetric (A 3) := by
    rw [hA3_eq]; exact isFrontSymmetric_broadcastAdjTensor 3 4 _
  have hA3 (a b c : Fin 4) : A 3 ![a, b, c] = if a ≠ b ∧ a ≠ c ∧ b ≠ c then 1 / 6 else 0 := by
    rw [hA3_eq]; exact broadcastAdjTensor_3_4_apply ![a, b, c]
  let w : Fin 4 → ℝ := ![1, 2, 1, 2]
  let d : Fin 4 → ℝ := ![1 / 16, 1 / 10, 1 / 16, 1 / 10]
  let B₀ : CubicalTensor 3 4 := fun j ↦
    if j 0 ≠ j 1 ∧ j 0 ≠ j 2 ∧ j 1 ≠ j 2 then d (j 0) * w (j 1) * w (j 2) else 0
  have hw_pos (i : Fin 4) : 0 < w i := by fin_cases i <;> norm_num [w]
  have hd_pos (i : Fin 4) : 0 < d i := by fin_cases i <;> norm_num [d]
  have hSame : HasSameSupport B₀ (A 3) := hasSameSupport_iff.mpr fun j ↦ by
    conv_rhs => rw [← fin3_eta j, hA3]
    dsimp only [B₀]
    split_ifs
    · have hne : d (j 0) * w (j 1) * w (j 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (hd_pos (j 0)).ne' (hw_pos (j 1)).ne') (hw_pos (j 2)).ne'
      have h16 : (1 : ℝ) / 6 ≠ 0 := by norm_num
      exact iff_of_false hne h16
    · rfl
  have hB₀_feas : B₀ ∈ BroadcastFeasible 3 4 p (A 3) := by
    rw [mem_broadcastFeasible_iff, mem_broadcastAdmissible_iff]
    refine ⟨⟨isNonnegTensor_iff.mpr fun j ↦ by
        dsimp only [B₀]
        split_ifs
        · exact mul_nonneg (mul_nonneg (hd_pos (j 0)).le (hw_pos (j 1)).le) (hw_pos (j 2)).le
        · exact le_rfl,
      isFrontSymmetric_three_of_swap B₀ fun a b c ↦ by
        dsimp only [B₀]
        change (if a ≠ c ∧ a ≠ b ∧ c ≠ b then d a * w c * w b else 0) =
          if a ≠ b ∧ a ≠ c ∧ b ≠ c then d a * w b * w c else 0
        refine if_congr ?_ (by ring) rfl
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.symm⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.symm⟩⟩,
      fun a ↦ by
        rw [broadcastRowSum_three]
        simp only [Fin.sum_univ_four]
        fin_cases a <;> norm_num [B₀, d, w],
      by
        ext r
        rw [broadcastStep_three]
        simp only [Fin.sum_univ_four]
        fin_cases r <;> norm_num [p, B₀, d, w]⟩,
      supportSubset_iff.mpr fun j hj ↦ ((hasSameSupport_iff.mp hSame) j).mpr hj⟩
  have hphi (a : Fin 4) : broadcastPhi 3 4 lam p A (fun _ ↦ 1) (fun _ ↦ 1) a = p a := by
    rw [broadcastPhi_apply, hIcc, Finset.sum_pair (by decide), broadcastRowSum_two,
      broadcastRowSum_three]
    have h0 (x y z : Fin 4) : ![x, y, z] ⟨0, Nat.zero_lt_succ 2⟩ = x := rfl
    simp only [lam, Nat.reduceEqDiff, ↓reduceIte, zero_mul, one_mul, zero_add,
      broadcastScale_three_apply, broadcastPrior_apply_of_pos (Nat.zero_lt_succ 2),
      h0, hA3, Fin.sum_univ_four]
    fin_cases a <;> norm_num [p]
  have heta (u v : Fin 4 → ℝ) (r : Fin 4) : broadcastEta 3 4 lam p A u v r =
      ∑ a : Fin 4, ∑ c : Fin 4, p a * (p a * A 3 ![a, r, c] * u a * (v r * v c)) := by
    rw [broadcastEta_apply, hIcc, Finset.sum_pair (by decide), broadcastStep_three]
    simp only [lam, Nat.reduceEqDiff, ↓reduceIte, zero_mul, one_mul, zero_add]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by
      rw [broadcastScale_three_apply, broadcastPrior_apply_of_pos (Nat.zero_lt_succ 2)]; rfl
  have hu' : uv₁.1 = fun a ↦ 1 / p a := funext fun a ↦ by
    dsimp only [uv₁]; rw [sinkhornBroadcastStep_def]; dsimp only; rw [hphi a]
  have heta_mid (r : Fin 4) :
      broadcastEta 3 4 lam p A uv₁.1 (fun _ ↦ 1) r = ![7 / 27, 13 / 54, 7 / 27, 13 / 54] r := by
    rw [heta, hu']; simp only [Fin.sum_univ_four, hA3]
    fin_cases r <;> norm_num [p]
  have hv' : uv₁.2 = ![6 / 7, 15 / 13, 6 / 7, 15 / 13] := funext fun r ↦ by
    have hvr : uv₁.2 r = 1 * (p r / broadcastEta 3 4 lam p A uv₁.1 (fun _ ↦ 1) r) := by
      dsimp only [uv₁]; rw [sinkhornBroadcastStep_def]
    rw [hvr, heta_mid r]; fin_cases r <;> norm_num [p]
  refine ⟨hUnif, hDegPos, hp_mem, ⟨hA3_nn, hA3_fs⟩, ⟨B₀, hB₀_feas, hSame⟩, fun heq ↦ ?_⟩
  have h0 := congr_fun heq 0
  rw [heta, hu', hv'] at h0; simp only [Fin.sum_univ_four, hA3] at h0
  norm_num [p] at h0

end Papers.arxiv_2603_12098
