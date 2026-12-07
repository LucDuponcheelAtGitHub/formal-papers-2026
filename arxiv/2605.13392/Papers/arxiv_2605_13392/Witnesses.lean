module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Lev-Ran, Pavel Arkhipov, Vladimir
   Kolmogorov, "Tighter relaxations for MAP-MRF optimization via Singleton Arc Consistency",
   arXiv:2605.13392, https://arxiv.org/abs/2605.13392. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13392.Branching
public import Papers.arxiv_2605_13392.FrustratedCycles

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Non-Vacuity Witnesses

This module provides compiling witnesses and counterexamples accompanying the formalization of
Asaf Lev-Ran, Pavel Arkhipov, and Vladimir Kolmogorov, *Tighter relaxations for MAP-MRF
optimization via Singleton Arc Consistency* (`arXiv:2605.13392`):

- `th_tightening_group_branching_counterexample`: a concrete 5-vertex binary instance (`V = Fin 5`,
  `X _ = Bool`, `ε = 1`) showing that Theorem 4 (`main.tex:413-416`) fails without the initial arc
  consistency (or unary activity) hypothesis: `maxBranchingFactor = 1`, yet weak LP duality on
  `extendedDAG` bounds `θ̄_r(s) ≤ θ_r(s) + 3/4 < θ_r(s) + 1` for every reparameterization preserving
  all factor minima.
- `th_frustrated_cycle_converse_counterexample`: a concrete 3-vertex binary instance (`V = Fin 3`,
  `X _ = Bool`, `ε = 1`) proving the remark after Theorem 6 (`main.tex:509-510`): the signed graph
  `𝒢` has no frustrated cycles (for any choice of bipartitions), yet SAC finds a triplet strictly
  increasing `θ_r(s)` for one label `s`.
- Intended-domain non-vacuity witnesses for Proposition 2 (`witness_prop2`), Theorem 3 /
  Corollary 5 / Theorem 6 (`witness_th3_cor5_th6`), and Theorem 4 with nontrivial branching factor
  `max B = 2` (`witness_th4_branching2`).
-/

public section

namespace Papers.arxiv_2605_13392

open scoped BigOperators

section Theorem4Counterexample

private abbrev CE4V := Fin 5
private abbrev CE4X : CE4V → Type := fun _ ↦ Bool

private def ce4Adj (u v : CE4V) : Prop :=
  (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
  (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
  (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
  (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)

private instance : DecidableRel ce4Adj := fun u v ↦ by unfold ce4Adj; infer_instance

private def ce4G : SimpleGraph CE4V where
  Adj := ce4Adj
  symm := ⟨fun u v h ↦ by unfold ce4Adj at h ⊢; tauto⟩
  loopless := ⟨fun u h ↦ by unfold ce4Adj at h; fin_cases u <;> simp at h⟩

private instance : DecidableRel ce4G.Adj := inferInstanceAs (DecidableRel ce4Adj)

private noncomputable def ce4Cost : CostVec CE4X := fun α x ↦
  if h1 : α.card = 1 ∧ (1 : CE4V) ∈ α then
    if x ⟨1, h1.2⟩ = false then (3 / 2 : ℝ) else 0
  else if h12 : α.card = 2 ∧ (1 : CE4V) ∈ α ∧ (2 : CE4V) ∈ α then
    if x ⟨1, h12.2.1⟩ = true ∧ x ⟨2, h12.2.2⟩ = false then (3 / 2 : ℝ) else 0
  else if h13 : α.card = 2 ∧ (1 : CE4V) ∈ α ∧ (3 : CE4V) ∈ α then
    if x ⟨1, h13.2.1⟩ = true ∧ x ⟨3, h13.2.2⟩ = false then (3 / 2 : ℝ) else 0
  else if h24 : α.card = 2 ∧ (2 : CE4V) ∈ α ∧ (4 : CE4V) ∈ α then
    if x ⟨2, h24.2.1⟩ = true ∧ x ⟨4, h24.2.2⟩ = false then (3 / 2 : ℝ) else 0
  else if h34 : α.card = 2 ∧ (3 : CE4V) ∈ α ∧ (4 : CE4V) ∈ α then
    if x ⟨3, h34.2.1⟩ = true ∧ x ⟨4, h34.2.2⟩ = true then (3 / 2 : ℝ) else 0
  else 0

private theorem ce4Cost_nonneg (α : Finset CE4V) (x : LocalLabeling CE4X α) : 0 ≤ ce4Cost α x := by
  unfold ce4Cost
  split_ifs <;> norm_num

private theorem ce4Cost_factorMin_zero (α : Finset CE4V) : factorMin ce4Cost α = 0 := by
  apply le_antisymm
  · by_cases h34 : α.card = 2 ∧ (3 : CE4V) ∈ α ∧ (4 : CE4V) ∈ α
    · calc factorMin ce4Cost α ≤ ce4Cost α (fun _ ↦ false) := factorMin_le _ _ _
        _ = 0 := by
          unfold ce4Cost
          have h1 : ¬ (α.card = 1 ∧ (1 : CE4V) ∈ α) := by omega
          simp [h1]
    · calc factorMin ce4Cost α ≤ ce4Cost α (fun _ ↦ true) := factorMin_le _ _ _
        _ = 0 := by unfold ce4Cost; simp [h34]
  · rw [le_factorMin_iff]
    exact ce4Cost_nonneg α

private theorem ce4Cost_unary (v : CE4V) (a : Bool) :
    unaryCost ce4Cost v a = if v = 1 ∧ a = false then (3 / 2 : ℝ) else 0 := by
  rw [unaryCost_eq_cost]
  fin_cases v <;> cases a <;> simp [ce4Cost, mkSingleton_apply]

private theorem ce4Cost_pair {u v : CE4V} (huv : u ≠ v) (a b : Bool) :
    pairCost ce4Cost huv a b =
      if (u = 1 ∧ v = 2 ∧ a = true ∧ b = false) ∨ (u = 2 ∧ v = 1 ∧ b = true ∧ a = false) ∨
         (u = 1 ∧ v = 3 ∧ a = true ∧ b = false) ∨ (u = 3 ∧ v = 1 ∧ b = true ∧ a = false) ∨
         (u = 2 ∧ v = 4 ∧ a = true ∧ b = false) ∨ (u = 4 ∧ v = 2 ∧ b = true ∧ a = false) ∨
         (u = 3 ∧ v = 4 ∧ a = true ∧ b = true) ∨ (u = 4 ∧ v = 3 ∧ b = true ∧ a = true) then
        (3 / 2 : ℝ)
      else 0 := by
  rw [pairCost_eq_cost]
  fin_cases u <;> fin_cases v
  all_goals first
    | exact (huv rfl).elim
    | (cases a <;> cases b <;> simp [ce4Cost, mkPair_apply_left, mkPair_apply_right])

private def ce4Seq : ACDeletionSeq ce4G ce4Cost 1 0 false where
  len := 5
  len_pos := by decide
  vert := ![2, 3, 4, 4, 0]
  cause := ![1, 1, 2, 3, 4]
  label := ![false, false, false, true, false]
  distinct := by decide
  vert_ne_root := by decide
  label_mem_init := by
    intro i hi
    fin_cases i <;> dsimp only at hi ⊢ <;> first | omega | (
      change unaryCost ce4Cost _ _ ≤ factorMin ce4Cost _ + 1
      rw [ce4Cost_unary, ce4Cost_factorMin_zero]
      norm_num)
  adj_step := by
    intro i hi
    fin_cases i <;> dsimp only at hi ⊢ <;>
      first | omega | (change ce4Adj _ _; unfold ce4Adj; decide)
  justified_step := by
    intro i hi
    fin_cases i <;> dsimp only at hi ⊢
    · refine ⟨(fun hr ↦ nomatch hr), fun _ b hbu hbp ↦ ?_⟩
      cases b
      · exfalso
        change unaryCost ce4Cost 1 false ≤ factorMin ce4Cost {1} + 1 at hbu
        rw [ce4Cost_unary, ce4Cost_factorMin_zero] at hbu
        norm_num at hbu
      · exfalso
        change pairCost ce4Cost (by decide : (1 : CE4V) ≠ 2) true false ≤
          factorMin ce4Cost {1, 2} + 1 at hbp
        rw [ce4Cost_pair, ce4Cost_factorMin_zero] at hbp
        norm_num at hbp
    · refine ⟨(fun hr ↦ nomatch hr), fun _ b hbu hbp ↦ ?_⟩
      cases b
      · exfalso
        change unaryCost ce4Cost 1 false ≤ factorMin ce4Cost {1} + 1 at hbu
        rw [ce4Cost_unary, ce4Cost_factorMin_zero] at hbu
        norm_num at hbu
      · exfalso
        change pairCost ce4Cost (by decide : (1 : CE4V) ≠ 3) true false ≤
          factorMin ce4Cost {1, 3} + 1 at hbp
        rw [ce4Cost_pair, ce4Cost_factorMin_zero] at hbp
        norm_num at hbp
    · refine ⟨(fun hr ↦ nomatch hr), fun _ b _ hbp ↦ ?_⟩
      cases b
      · exact ⟨⟨0, by decide⟩, by decide, rfl⟩
      · exfalso
        change pairCost ce4Cost (by decide : (2 : CE4V) ≠ 4) true false ≤
          factorMin ce4Cost {2, 4} + 1 at hbp
        rw [ce4Cost_pair, ce4Cost_factorMin_zero] at hbp
        norm_num at hbp
    · refine ⟨(fun hr ↦ nomatch hr), fun _ b _ hbp ↦ ?_⟩
      cases b
      · exact ⟨⟨1, by decide⟩, by decide, rfl⟩
      · exfalso
        change pairCost ce4Cost (by decide : (3 : CE4V) ≠ 4) true true ≤
          factorMin ce4Cost {3, 4} + 1 at hbp
        rw [ce4Cost_pair, ce4Cost_factorMin_zero] at hbp
        norm_num at hbp
    · omega
  last_vert := rfl
  last_label := rfl
  last_cause_ne := by decide
  justified_last := by
    right
    refine ⟨⟨⟨2, by decide⟩, by decide, rfl⟩, fun b _ ↦ ?_⟩
    cases b
    · exact ⟨⟨2, by decide⟩, by decide, rfl⟩
    · exact ⟨⟨3, by decide⟩, by decide, rfl⟩

private theorem ce4Seq_maxBranchingFactor :
    maxBranchingFactor ce4Seq (contractionGraph_init ce4Seq) = 1 := by
  classical
  let nodes := initNodes ce4Seq.len
  have hcg := contractionGraph_init ce4Seq
  let k0 : Fin ce4Seq.len := ⟨0, by decide⟩
  let k1 : Fin ce4Seq.len := ⟨1, by decide⟩
  let k2 : Fin ce4Seq.len := ⟨2, by decide⟩
  let k3 : Fin ce4Seq.len := ⟨3, by decide⟩
  let k4 : Fin ce4Seq.len := ⟨4, by decide⟩
  have hmem : ∀ i : Fin ce4Seq.len, ({i} : Finset (Fin ce4Seq.len)) ∈ nodes := fun i ↦
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hq : ∀ i j : Fin ce4Seq.len, quotAdj ce4Seq {i} {j} ↔
      (i = k0 ∧ j = k2) ∨ (i = k1 ∧ j = k3) ∨ (i = k2 ∧ j = k4) ∨ (i = k3 ∧ j = k4) := by
    intro i j
    constructor
    · rintro ⟨a, ha, b, hb, hab, hvc⟩
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab hvc
      fin_cases i <;> fin_cases j <;> simp_all [ce4Seq, k0, k1, k2, k3, k4]
    · intro h
      refine ⟨i, Finset.mem_singleton_self i, j, Finset.mem_singleton_self j, ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨by decide, rfl⟩
  have hB4 : branchingFactor ce4Seq nodes hcg.acyclic ⟨{k4}, hmem k4⟩ = 1 :=
    branchingFactor_sink ce4Seq hcg.acyclic (hmem k4)
  have hB_step : ∀ (i j : Fin ce4Seq.len), i ≠ k4 →
      (∀ k : Fin ce4Seq.len, quotAdj ce4Seq {i} {k} ↔ k = j) →
      branchingFactor ce4Seq nodes hcg.acyclic ⟨{i}, hmem i⟩ =
        branchingFactor ce4Seq nodes hcg.acyclic ⟨{j}, hmem j⟩ := by
    intro i j hi huniq
    have hneS : ({i} : Finset (Fin ce4Seq.len)) ≠ {ce4Seq.lastIdx} := by
      intro h; exact hi (Finset.singleton_injective h)
    rw [branchingFactor_ne_sink ce4Seq hcg.acyclic ⟨{i}, hmem i⟩ hneS]
    rw [Finset.sum_eq_single ⟨{j}, hmem j⟩]
    · simp only [(huniq j).mpr rfl, ↓reduceIte, nodes]
    · intro C _ hne
      rcases Finset.mem_image.mp C.2 with ⟨k, _, hCk⟩
      have hk : k ≠ j := fun h ↦ hne (Subtype.ext (hCk.symm.trans (by rw [h])))
      have hnot : ¬ quotAdj ce4Seq {i} C.1 := by
        rw [← hCk, huniq k]; exact hk
      simp [hnot]
    · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
  have hB2 : branchingFactor ce4Seq nodes hcg.acyclic ⟨{k2}, hmem k2⟩ = 1 := by
    rw [hB_step k2 k4 (by decide) (fun k ↦ by rw [hq]; fin_cases k <;> decide), hB4]
  have hB3 : branchingFactor ce4Seq nodes hcg.acyclic ⟨{k3}, hmem k3⟩ = 1 := by
    rw [hB_step k3 k4 (by decide) (fun k ↦ by rw [hq]; fin_cases k <;> decide), hB4]
  have hB0 : branchingFactor ce4Seq nodes hcg.acyclic ⟨{k0}, hmem k0⟩ = 1 := by
    rw [hB_step k0 k2 (by decide) (fun k ↦ by rw [hq]; fin_cases k <;> decide), hB2]
  have hB1 : branchingFactor ce4Seq nodes hcg.acyclic ⟨{k1}, hmem k1⟩ = 1 := by
    rw [hB_step k1 k3 (by decide) (fun k ↦ by rw [hq]; fin_cases k <;> decide), hB3]
  apply le_antisymm _ (one_le_maxBranchingFactor ce4Seq hcg)
  refine maxBranchingFactor_le ce4Seq hcg fun C ↦ ?_
  rcases Finset.mem_image.mp C.2 with ⟨i, _, hCi⟩
  have hCeq : C = ⟨{i}, hmem i⟩ := Subtype.ext hCi.symm
  rw [hCeq]
  fin_cases i <;> dsimp only
  · exact hB0.le
  · exact hB1.le
  · exact hB2.le
  · exact hB3.le
  · exact hB4.le

private def ce4Supp (α : Finset CE4V) (x : LocalLabeling CE4X α) : Bool :=
  (if h0 : (0 : CE4V) ∈ α then x ⟨0, h0⟩ == false else true) &&
  (if h1 : (1 : CE4V) ∈ α then
    if h2 : (2 : CE4V) ∈ α then x ⟨1, h1⟩ == x ⟨2, h2⟩ else true else true) &&
  (if h1 : (1 : CE4V) ∈ α then
    if h3 : (3 : CE4V) ∈ α then x ⟨1, h1⟩ == x ⟨3, h3⟩ else true else true) &&
  (if h2 : (2 : CE4V) ∈ α then
    if h4 : (4 : CE4V) ∈ α then x ⟨2, h2⟩ == x ⟨4, h4⟩ else true else true) &&
  (if h3 : (3 : CE4V) ∈ α then
    if h4 : (4 : CE4V) ∈ α then x ⟨3, h3⟩ != x ⟨4, h4⟩ else true else true)

private noncomputable def ce4Mu : CostVec CE4X := fun α x ↦
  if ce4Supp α x then (if α = {0} then 1 else (1 / 2 : ℝ)) else 0

private def ce4FactorsList : Finset (Finset CE4V) :=
  {{0}, {1}, {2}, {3}, {4},
   {0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {2, 4}, {3, 4},
   {0, 1, 2}, {0, 1, 3}, {0, 2, 4}, {0, 3, 4}}

private def ce4EdgesList : Finset (Finset CE4V × Finset CE4V) :=
  {({0, 1}, {0}), ({0, 1}, {1}), ({0, 2}, {0}), ({0, 2}, {2}),
   ({0, 3}, {0}), ({0, 3}, {3}), ({0, 4}, {0}), ({0, 4}, {4}),
   ({1, 2}, {1}), ({1, 2}, {2}), ({1, 3}, {1}), ({1, 3}, {3}),
   ({2, 4}, {2}), ({2, 4}, {4}), ({3, 4}, {3}), ({3, 4}, {4}),
   ({0, 1, 2}, {0, 1}), ({0, 1, 2}, {0, 2}), ({0, 1, 2}, {1, 2}),
   ({0, 1, 3}, {0, 1}), ({0, 1, 3}, {0, 3}), ({0, 1, 3}, {1, 3}),
   ({0, 2, 4}, {0, 2}), ({0, 2, 4}, {0, 4}), ({0, 2, 4}, {2, 4}),
   ({0, 3, 4}, {0, 3}), ({0, 3, 4}, {0, 4}), ({0, 3, 4}, {3, 4})}

private theorem ce4_extendedFactors_eq :
    extendedFactors (graphFactors ce4G) ce4Seq = ce4FactorsList := by
  decide

private theorem ce4_extendedEdges_eq :
    hasseEdges (extendedFactors (graphFactors ce4G) ce4Seq) = ce4EdgesList := by
  rw [ce4_extendedFactors_eq]
  decide

private theorem ce4_sum_singleton (v : CE4V) (f : LocalLabeling CE4X {v} → ℝ) :
    ∑ x : LocalLabeling CE4X {v}, f x =
      f (mkSingleton (X := CE4X) v false) + f (mkSingleton (X := CE4X) v true) := by
  let e : Bool ≃ LocalLabeling CE4X {v} :=
    { toFun := mkSingleton (X := CE4X) v
      invFun := evalSingleton (X := CE4X)
      left_inv := fun a ↦ evalSingleton_mkSingleton (X := CE4X) v a
      right_inv := fun x ↦ mkSingleton_evalSingleton (X := CE4X) x }
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk]
  ring

private theorem ce4_sum_pair {u v : CE4V} (huv : u ≠ v) (f : LocalLabeling CE4X {u, v} → ℝ) :
    ∑ x : LocalLabeling CE4X {u, v}, f x =
      f (mkPair (X := CE4X) huv false false) + f (mkPair (X := CE4X) huv false true) +
      f (mkPair (X := CE4X) huv true false) + f (mkPair (X := CE4X) huv true true) := by
  let e : Bool × Bool ≃ LocalLabeling CE4X {u, v} :=
    { toFun := fun p ↦ mkPair (X := CE4X) huv p.1 p.2
      invFun := fun x ↦ (evalPairLeft (X := CE4X) x, evalPairRight (X := CE4X) x)
      left_inv := fun ⟨a, b⟩ ↦ by
        ext
        · exact evalPairLeft_mkPair (X := CE4X) huv a b
        · exact evalPairRight_mkPair (X := CE4X) huv a b
      right_inv := fun x ↦ mkPair_evalPair (X := CE4X) huv x }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk]
  ring

private def mkTriple {u v w : CE4V} (_huv : u ≠ v) (_huw : u ≠ w) (_hvw : v ≠ w)
    (a b c : Bool) : LocalLabeling CE4X {u, v, w} :=
  fun z ↦
    if z.1 = u then a
    else if z.1 = v then b
    else c

private theorem ce4_sum_triple {u v w : CE4V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (f : LocalLabeling CE4X {u, v, w} → ℝ) :
    ∑ x : LocalLabeling CE4X {u, v, w}, f x =
      (f (mkTriple huv huw hvw false false false) + f (mkTriple huv huw hvw false false true) +
       f (mkTriple huv huw hvw false true false) + f (mkTriple huv huw hvw false true true)) +
      (f (mkTriple huv huw hvw true false false) + f (mkTriple huv huw hvw true false true) +
       f (mkTriple huv huw hvw true true false) + f (mkTriple huv huw hvw true true true)) := by
  let e : Bool × Bool × Bool ≃ LocalLabeling CE4X {u, v, w} :=
    { toFun := fun p ↦ mkTriple huv huw hvw p.1 p.2.1 p.2.2
      invFun := fun x ↦ (x ⟨u, by simp⟩, x ⟨v, by simp⟩, x ⟨w, by simp⟩)
      left_inv := fun ⟨a, b, c⟩ ↦ by
        simp [mkTriple, huv.symm, huw.symm, hvw.symm]
      right_inv := fun x ↦ by
        funext ⟨z, hz⟩
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · simp [mkTriple]
        · rcases Finset.mem_insert.mp hz' with rfl | hz''
          · simp [mkTriple, huv.symm]
          · rcases Finset.mem_singleton.mp hz'' with rfl
            simp [mkTriple, huw.symm, hvw.symm] }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_mk]
  ring

private theorem ce4_norm_pair {u v : CE4V} (huv : u ≠ v)
    (hcnt :
      (if ce4Supp {u, v} (mkPair (X := CE4X) huv false false) then (1 : ℕ) else 0) +
      (if ce4Supp {u, v} (mkPair (X := CE4X) huv false true) then 1 else 0) +
      (if ce4Supp {u, v} (mkPair (X := CE4X) huv true false) then 1 else 0) +
      (if ce4Supp {u, v} (mkPair (X := CE4X) huv true true) then 1 else 0) = 2) :
    ∑ x : LocalLabeling CE4X {u, v}, ce4Mu {u, v} x = 1 := by
  have hne0 : ({u, v} : Finset CE4V) ≠ {0} := by
    intro h; have hc := congrArg Finset.card h
    rw [Finset.card_pair huv, Finset.card_singleton] at hc; omega
  rw [ce4_sum_pair huv]
  simp only [ce4Mu, hne0, ↓reduceIte]
  have ht : ∀ b : Bool, (if b = true then (1 / 2 : ℝ) else 0) =
      ((if b = true then (1 : ℕ) else 0 : ℕ) : ℝ) * (1 / 2) := fun b ↦ by cases b <;> simp
  simp_rw [ht]
  have hsum :
      ((if ce4Supp {u, v} (mkPair (X := CE4X) huv false false) = true then (1 : ℕ) else 0 : ℕ) :
        ℝ) * (1 / 2) +
      ((if ce4Supp {u, v} (mkPair (X := CE4X) huv false true) = true then (1 : ℕ) else 0 : ℕ) :
        ℝ) * (1 / 2) +
      ((if ce4Supp {u, v} (mkPair (X := CE4X) huv true false) = true then (1 : ℕ) else 0 : ℕ) :
        ℝ) * (1 / 2) +
      ((if ce4Supp {u, v} (mkPair (X := CE4X) huv true true) = true then (1 : ℕ) else 0 : ℕ) :
        ℝ) * (1 / 2) = (2 : ℝ) * (1 / 2) := by
    have hc : ((_ : ℕ) : ℝ) = (2 : ℝ) := congrArg (Nat.cast (R := ℝ)) hcnt
    push_cast at hc ⊢
    linarith
  rw [hsum]
  norm_num

private theorem ce4_norm_triple {u v w : CE4V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hcnt :
      ((if ce4Supp {u, v, w} (mkTriple huv huw hvw false false false) then (1 : ℕ) else 0) +
       (if ce4Supp {u, v, w} (mkTriple huv huw hvw false false true) then 1 else 0) +
       (if ce4Supp {u, v, w} (mkTriple huv huw hvw false true false) then 1 else 0) +
       (if ce4Supp {u, v, w} (mkTriple huv huw hvw false true true) then 1 else 0)) +
      ((if ce4Supp {u, v, w} (mkTriple huv huw hvw true false false) then 1 else 0) +
       (if ce4Supp {u, v, w} (mkTriple huv huw hvw true false true) then 1 else 0) +
       (if ce4Supp {u, v, w} (mkTriple huv huw hvw true true false) then 1 else 0) +
       (if ce4Supp {u, v, w} (mkTriple huv huw hvw true true true) then 1 else 0)) = 2) :
    ∑ x : LocalLabeling CE4X {u, v, w}, ce4Mu {u, v, w} x = 1 := by
  have hne0 : ({u, v, w} : Finset CE4V) ≠ {0} := by
    intro h; have hc := congrArg Finset.card h
    rw [Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw,
      Finset.card_singleton] at hc; omega
  rw [ce4_sum_triple huv huw hvw]
  simp only [ce4Mu, hne0, ↓reduceIte]
  have ht : ∀ b : Bool, (if b = true then (1 / 2 : ℝ) else 0) =
      ((if b = true then (1 : ℕ) else 0 : ℕ) : ℝ) * (1 / 2) := fun b ↦ by cases b <;> simp
  simp_rw [ht]
  have hc : ((_ : ℕ) : ℝ) = (2 : ℝ) := congrArg (Nat.cast (R := ℝ)) hcnt
  push_cast at hc ⊢
  linarith

private theorem restrictSub_eq_mkSingleton_iff {α : Finset CE4V} {w : CE4V}
    (hsub : ({w} : Finset CE4V) ⊆ α) (x : LocalLabeling CE4X α) (b : Bool) :
    restrictSub hsub x = mkSingleton (X := CE4X) w b ↔
      x ⟨w, hsub (Finset.mem_singleton_self w)⟩ = b := by
  constructor
  · intro h
    have := congrFun h ⟨w, Finset.mem_singleton_self w⟩
    simpa only [restrictSub_apply, mkSingleton_apply] using this
  · intro h
    funext ⟨z, hz⟩
    rcases Finset.mem_singleton.mp hz with rfl
    simpa only [restrictSub_apply, mkSingleton_apply] using h

private theorem restrictSub_eq_mkPair_iff {α : Finset CE4V} {p q : CE4V} (hpq : p ≠ q)
    (hsub : ({p, q} : Finset CE4V) ⊆ α) (x : LocalLabeling CE4X α) (a b : Bool) :
    restrictSub hsub x = mkPair (X := CE4X) hpq a b ↔
      x ⟨p, hsub (Finset.mem_insert_self p {q})⟩ = a ∧
      x ⟨q, hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))⟩ = b := by
  constructor
  · intro h
    constructor
    · have := congrFun h ⟨p, Finset.mem_insert_self p {q}⟩
      simpa only [restrictSub_apply, mkPair_apply_left] using this
    · have := congrFun h ⟨q, Finset.mem_insert_of_mem (Finset.mem_singleton_self q)⟩
      simpa only [restrictSub_apply, mkPair_apply_right] using this
  · rintro ⟨ha, hb⟩
    funext ⟨z, hz⟩
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · simpa only [restrictSub_apply, mkPair_apply_left] using ha
    · rcases Finset.mem_singleton.mp hz' with rfl
      simpa only [restrictSub_apply, mkPair_apply_right] using hb

private theorem ce4_marg_pair_to_sing {u v w : CE4V} (huv : u ≠ v)
    (hsub : ({w} : Finset CE4V) ⊆ {u, v}) (xβ : LocalLabeling CE4X {w})
    (hcnt : ∀ b : Bool,
      ((if mkPair (X := CE4X) huv false false ⟨w, hsub (Finset.mem_singleton_self w)⟩ = b ∧
            ce4Supp {u, v} (mkPair (X := CE4X) huv false false) then (1 : ℕ) else 0) +
       (if mkPair (X := CE4X) huv false true ⟨w, hsub (Finset.mem_singleton_self w)⟩ = b ∧
            ce4Supp {u, v} (mkPair (X := CE4X) huv false true) then 1 else 0) +
       (if mkPair (X := CE4X) huv true false ⟨w, hsub (Finset.mem_singleton_self w)⟩ = b ∧
            ce4Supp {u, v} (mkPair (X := CE4X) huv true false) then 1 else 0) +
       (if mkPair (X := CE4X) huv true true ⟨w, hsub (Finset.mem_singleton_self w)⟩ = b ∧
            ce4Supp {u, v} (mkPair (X := CE4X) huv true true) then 1 else 0)) =
      if ce4Supp {w} (mkSingleton (X := CE4X) w b) then
        (if ({w} : Finset CE4V) = {0} then 2 else 1)
      else 0) :
    ∑ xα : LocalLabeling CE4X {u, v},
      (if h : ({w} : Finset CE4V) ⊆ {u, v} then
        if restrictSub h xα = xβ then ce4Mu {u, v} xα else 0
      else 0) = ce4Mu {w} xβ := by
  have hne0 : ({u, v} : Finset CE4V) ≠ {0} := by
    intro h; have hc := congrArg Finset.card h
    rw [Finset.card_pair huv, Finset.card_singleton] at hc; omega
  rw [← mkSingleton_evalSingleton (X := CE4X) xβ]
  generalize evalSingleton (X := CE4X) xβ = b
  simp only [hsub, ↓reduceDIte, ce4_sum_pair huv, ce4Mu, hne0, ↓reduceIte,
    restrictSub_eq_mkSingleton_iff]
  have hterm : ∀ x : LocalLabeling CE4X {u, v},
      (if x ⟨w, hsub (Finset.mem_singleton_self w)⟩ = b then
        (if ce4Supp {u, v} x = true then (1 / 2 : ℝ) else 0)
      else 0) =
      ((if x ⟨w, hsub (Finset.mem_singleton_self w)⟩ = b ∧ ce4Supp {u, v} x = true
        then (1 : ℕ) else 0 : ℕ) : ℝ) * (1 / 2 : ℝ) := by
    intro x
    by_cases h1 : x ⟨w, hsub (Finset.mem_singleton_self w)⟩ = b <;>
      by_cases h2 : ce4Supp {u, v} x = true <;> simp [h1, h2]
  simp_rw [hterm]
  have hc : ((_ : ℕ) : ℝ) = ((if ce4Supp {w} (mkSingleton (X := CE4X) w b) = true then
      (if ({w} : Finset CE4V) = {0} then (2 : ℕ) else 1) else 0 : ℕ) : ℝ) :=
    congrArg (Nat.cast (R := ℝ)) (hcnt b)
  push_cast at hc ⊢
  have hgoal :
      ((if ce4Supp {w} (mkSingleton (X := CE4X) w b) = true then
          (if ({w} : Finset CE4V) = {0} then (2 : ℝ) else 1) else 0) : ℝ) * (1 / 2) =
      if ce4Supp {w} (mkSingleton (X := CE4X) w b) = true then
        if ({w} : Finset CE4V) = {0} then 1 else 1 / 2
      else 0 := by
    by_cases hs : ce4Supp {w} (mkSingleton (X := CE4X) w b) = true <;>
      by_cases hw0 : ({w} : Finset CE4V) = {0} <;> simp [hs, hw0]
  linarith

private theorem ce4_marg_triple_to_pair {u v w p q : CE4V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hpq : p ≠ q)
    (hsub : ({p, q} : Finset CE4V) ⊆ {u, v, w}) (xβ : LocalLabeling CE4X {p, q})
    (hcnt : ∀ a b : Bool,
      let hit (x : LocalLabeling CE4X {u, v, w}) : ℕ :=
        if (x ⟨p, hsub (Finset.mem_insert_self p {q})⟩ = a ∧
            x ⟨q, hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))⟩ = b) ∧
           ce4Supp {u, v, w} x = true then 1 else 0
      ((hit (mkTriple huv huw hvw false false false) +
        hit (mkTriple huv huw hvw false false true) +
        hit (mkTriple huv huw hvw false true false) +
        hit (mkTriple huv huw hvw false true true)) +
       (hit (mkTriple huv huw hvw true false false) +
        hit (mkTriple huv huw hvw true false true) +
        hit (mkTriple huv huw hvw true true false) +
        hit (mkTriple huv huw hvw true true true))) =
      if ce4Supp {p, q} (mkPair (X := CE4X) hpq a b) then 1 else 0) :
    ∑ xα : LocalLabeling CE4X {u, v, w},
      (if h : ({p, q} : Finset CE4V) ⊆ {u, v, w} then
        if restrictSub h xα = xβ then ce4Mu {u, v, w} xα else 0
      else 0) = ce4Mu {p, q} xβ := by
  have hne0T : ({u, v, w} : Finset CE4V) ≠ {0} := by
    intro h; have hc := congrArg Finset.card h
    rw [Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw,
      Finset.card_singleton] at hc; omega
  have hne0P : ({p, q} : Finset CE4V) ≠ {0} := by
    intro h; have hc := congrArg Finset.card h
    rw [Finset.card_pair hpq, Finset.card_singleton] at hc; omega
  rw [← mkPair_evalPair (X := CE4X) hpq xβ]
  generalize evalPairLeft (X := CE4X) xβ = a
  generalize evalPairRight (X := CE4X) xβ = b
  simp only [hsub, ↓reduceDIte, ce4_sum_triple huv huw hvw, ce4Mu, hne0T, hne0P, ↓reduceIte,
    restrictSub_eq_mkPair_iff hpq]
  have hterm : ∀ x : LocalLabeling CE4X {u, v, w},
      (if x ⟨p, hsub (Finset.mem_insert_self p {q})⟩ = a ∧
          x ⟨q, hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))⟩ = b then
        (if ce4Supp {u, v, w} x = true then (1 / 2 : ℝ) else 0)
      else 0) =
      ((if (x ⟨p, hsub (Finset.mem_insert_self p {q})⟩ = a ∧
            x ⟨q, hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))⟩ = b) ∧
           ce4Supp {u, v, w} x = true
        then (1 : ℕ) else 0 : ℕ) : ℝ) * (1 / 2 : ℝ) := by
    intro x
    by_cases h1 : x ⟨p, hsub (Finset.mem_insert_self p {q})⟩ = a ∧
        x ⟨q, hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))⟩ = b <;>
      by_cases h2 : ce4Supp {u, v, w} x = true <;> simp [h1, h2]
  simp_rw [hterm]
  have hc := congrArg (Nat.cast (R := ℝ)) (hcnt a b)
  dsimp only at hc
  push_cast at hc ⊢
  have hgoal :
      ((if ce4Supp {p, q} (mkPair (X := CE4X) hpq a b) = true then (1 : ℝ) else 0)) * (1 / 2) =
      if ce4Supp {p, q} (mkPair (X := CE4X) hpq a b) = true then (1 / 2 : ℝ) else 0 := by
    by_cases hs : ce4Supp {p, q} (mkPair (X := CE4X) hpq a b) = true <;> simp [hs]
  linarith

private theorem ce4Mu_marg_pairs {e : Finset CE4V × Finset CE4V}
    (he : e ∈ ({({0, 1}, {0}), ({0, 1}, {1}), ({0, 2}, {0}), ({0, 2}, {2}),
      ({0, 3}, {0}), ({0, 3}, {3}), ({0, 4}, {0}), ({0, 4}, {4}),
      ({1, 2}, {1}), ({1, 2}, {2}), ({1, 3}, {1}), ({1, 3}, {3}),
      ({2, 4}, {2}), ({2, 4}, {4}), ({3, 4}, {3}), ({3, 4}, {4})} :
      Finset (Finset CE4V × Finset CE4V))) (xβ : LocalLabeling CE4X e.2) :
    ∑ xα : LocalLabeling CE4X e.1,
      (if h : e.2 ⊆ e.1 then if restrictSub h xα = xβ then ce4Mu e.1 xα else 0 else 0) =
      ce4Mu e.2 xβ := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;>
    exact ce4_marg_pair_to_sing (by decide) (by decide) xβ (by decide)

private theorem ce4Mu_marg_t1 {e : Finset CE4V × Finset CE4V}
    (he : e ∈ ({({0, 1, 2}, {0, 1}), ({0, 1, 2}, {0, 2}), ({0, 1, 2}, {1, 2}),
      ({0, 1, 3}, {0, 1}), ({0, 1, 3}, {0, 3}), ({0, 1, 3}, {1, 3})} :
      Finset (Finset CE4V × Finset CE4V))) (xβ : LocalLabeling CE4X e.2) :
    ∑ xα : LocalLabeling CE4X e.1,
      (if h : e.2 ⊆ e.1 then if restrictSub h xα = xβ then ce4Mu e.1 xα else 0 else 0) =
      ce4Mu e.2 xβ := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ce4_marg_triple_to_pair (by decide) (by decide) (by decide) (by decide)
      (by decide) xβ (by decide)

private theorem ce4Mu_marg_t2 {e : Finset CE4V × Finset CE4V}
    (he : e ∈ ({({0, 2, 4}, {0, 2}), ({0, 2, 4}, {0, 4}), ({0, 2, 4}, {2, 4}),
      ({0, 3, 4}, {0, 3}), ({0, 3, 4}, {0, 4}), ({0, 3, 4}, {3, 4})} :
      Finset (Finset CE4V × Finset CE4V))) (xβ : LocalLabeling CE4X e.2) :
    ∑ xα : LocalLabeling CE4X e.1,
      (if h : e.2 ⊆ e.1 then if restrictSub h xα = xβ then ce4Mu e.1 xα else 0 else 0) =
      ce4Mu e.2 xβ := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ce4_marg_triple_to_pair (by decide) (by decide) (by decide) (by decide)
      (by decide) xβ (by decide)

private theorem ce4Mu_localPolytope :
    let D' := extendedDAG (graphFactors ce4G) (fun _ h ↦ nonempty_of_mem_graphFactors h) ce4Seq
    LocalPolytope D' ce4Mu := by
  let hF : ∀ α ∈ graphFactors ce4G, α.Nonempty := fun _ h ↦ nonempty_of_mem_graphFactors h
  let D' := extendedDAG (graphFactors ce4G) hF ce4Seq
  have hD_fac : D'.factors = ce4FactorsList := ce4_extendedFactors_eq
  have hD_edges : D'.edges = ce4EdgesList := ce4_extendedEdges_eq
  refine ⟨?_, ?_, ?_⟩
  · intro α _ x
    unfold ce4Mu
    split_ifs <;> norm_num
  · intro α hα
    rw [hD_fac] at hα
    simp only [ce4FactorsList, Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · rw [ce4_sum_singleton]; simp [ce4Mu, ce4Supp, mkSingleton_apply]
    · rw [ce4_sum_singleton]; simp [ce4Mu, ce4Supp]; norm_num
    · rw [ce4_sum_singleton]; simp [ce4Mu, ce4Supp]; norm_num
    · rw [ce4_sum_singleton]; simp [ce4Mu, ce4Supp]; norm_num
    · rw [ce4_sum_singleton]; simp [ce4Mu, ce4Supp]; norm_num
    · exact ce4_norm_pair (by decide) (by decide)
    · exact ce4_norm_pair (by decide) (by decide)
    · exact ce4_norm_pair (by decide) (by decide)
    · exact ce4_norm_pair (by decide) (by decide)
    · exact ce4_norm_pair (by decide) (by decide)
    · exact ce4_norm_pair (by decide) (by decide)
    · exact ce4_norm_pair (by decide) (by decide)
    · exact ce4_norm_pair (by decide) (by decide)
    · exact ce4_norm_triple (by decide) (by decide) (by decide) (by decide)
    · exact ce4_norm_triple (by decide) (by decide) (by decide) (by decide)
    · exact ce4_norm_triple (by decide) (by decide) (by decide) (by decide)
    · exact ce4_norm_triple (by decide) (by decide) (by decide) (by decide)
  · intro e he xβ
    rw [hD_edges] at he
    have hsplit : e ∈ ({({0, 1}, {0}), ({0, 1}, {1}), ({0, 2}, {0}), ({0, 2}, {2}),
        ({0, 3}, {0}), ({0, 3}, {3}), ({0, 4}, {0}), ({0, 4}, {4}),
        ({1, 2}, {1}), ({1, 2}, {2}), ({1, 3}, {1}), ({1, 3}, {3}),
        ({2, 4}, {2}), ({2, 4}, {4}), ({3, 4}, {3}), ({3, 4}, {4})} :
        Finset (Finset CE4V × Finset CE4V)) ∨
      e ∈ ({({0, 1, 2}, {0, 1}), ({0, 1, 2}, {0, 2}), ({0, 1, 2}, {1, 2}),
        ({0, 1, 3}, {0, 1}), ({0, 1, 3}, {0, 3}), ({0, 1, 3}, {1, 3})} :
        Finset (Finset CE4V × Finset CE4V)) ∨
      e ∈ ({({0, 2, 4}, {0, 2}), ({0, 2, 4}, {0, 4}), ({0, 2, 4}, {2, 4}),
        ({0, 3, 4}, {0, 3}), ({0, 3, 4}, {0, 4}), ({0, 3, 4}, {3, 4})} :
        Finset (Finset CE4V × Finset CE4V)) := by
      simp only [ce4EdgesList, Finset.mem_insert, Finset.mem_singleton] at he ⊢
      tauto
    rcases hsplit with h1 | h2 | h3
    · exact ce4Mu_marg_pairs h1 xβ
    · exact ce4Mu_marg_t1 h2 xβ
    · exact ce4Mu_marg_t2 h3 xβ

private theorem extendCost_eq_zero_of_cost_zero {F : Finset (Finset CE4V)} {θ : CostVec CE4X}
    {α : Finset CE4V} {x : LocalLabeling CE4X α} (h : θ α x = 0) :
    extendCost F θ α x = 0 := by
  by_cases hm : α ∈ F
  · rw [extendCost_of_mem θ hm, h]
  · rw [extendCost_of_not_mem θ hm]; rfl

private theorem ce4_lpObjective_eq :
    let hF : ∀ α ∈ graphFactors ce4G, α.Nonempty := fun _ h ↦ nonempty_of_mem_graphFactors h
    let D' := extendedDAG (graphFactors ce4G) hF ce4Seq
    lpObjective D'.factors (extendCost (graphFactors ce4G) ce4Cost) ce4Mu = (3 / 4 : ℝ) := by
  dsimp only
  rw [lpObjective_eq_sum]
  have hD_fac : (extendedDAG (graphFactors ce4G) (fun _ h ↦ nonempty_of_mem_graphFactors h)
      ce4Seq).factors = ce4FactorsList := ce4_extendedFactors_eq
  rw [hD_fac]
  have hterm0 : ∀ α ∈ ce4FactorsList, α ≠ {1} →
      ∑ x : LocalLabeling CE4X α, extendCost (graphFactors ce4G) ce4Cost α x * ce4Mu α x = 0 := by
    intro α hα hne1
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hs : ce4Supp α x = true
    · suffices h0 : ce4Cost α x = 0 by rw [extendCost_eq_zero_of_cost_zero h0, zero_mul]
      simp only [ce4FactorsList, Finset.mem_insert, Finset.mem_singleton] at hα
      rcases hα with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      · simp [ce4Cost]
      · exact (hne1 rfl).elim
      · simp [ce4Cost]
      · simp [ce4Cost]
      · simp [ce4Cost]
      · simp [ce4Cost]
      · simp [ce4Cost]
      · simp [ce4Cost]
      · simp [ce4Cost]
      · simp only [ce4Supp, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
          ↓reduceDIte, true_or, or_true, Bool.true_and, Bool.and_true, beq_iff_eq] at hs
        simp [ce4Cost, hs]
      · simp only [ce4Supp, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
          ↓reduceDIte, true_or, or_true, Bool.true_and, Bool.and_true, beq_iff_eq] at hs
        simp [ce4Cost, hs]
      · simp only [ce4Supp, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
          ↓reduceDIte, true_or, or_true, Bool.true_and, Bool.and_true, beq_iff_eq] at hs
        simp [ce4Cost, hs]
      · simp only [ce4Supp, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
          ↓reduceDIte, true_or, or_true, Bool.true_and, Bool.and_true, bne_iff_ne] at hs
        simp only [ce4Cost]
        have hnot : ¬ (x ⟨3, by simp⟩ = true ∧ x ⟨4, by simp⟩ = true) := fun h ↦
          hs (h.1.trans h.2.symm)
        simp [hnot]
      · simp [ce4Cost]
      · simp [ce4Cost]
      · simp [ce4Cost]
      · simp [ce4Cost]
    · simp [ce4Mu, hs]
  rw [Finset.sum_eq_single ({1} : Finset CE4V) hterm0 (by simp [ce4FactorsList])]
  have h1mem : ({1} : Finset CE4V) ∈ graphFactors ce4G := singleton_mem_graphFactors ce4G 1
  rw [ce4_sum_singleton, extendCost_of_mem ce4Cost h1mem]
  simp only [ce4Cost, ce4Mu, ce4Supp, mkSingleton_apply]
  norm_num

/-- **Counterexample to unguarded Theorem 4 (`main.tex:413-416`)**: without assuming initial arc
consistency of `CSP_ε^{≤ 2}(θ)` (or unary activity of all labels), there exists a 5-vertex binary
MAP-MRF instance (`ε = 1`), an AC deletion sequence `seq` for `(r, s) = (0, false)`, and a valid
contraction DAG `𝒢' = initNodes 5` with `maxBranchingFactor = 1`, such that EVERY reparameterization
`θ̄` on `extendedDAG` preserving all factor minima satisfies `θ̄_r(s) ≤ θ_r(s) + 3/4 < θ_r(s) + 1`,
refuting the unguarded bound `θ̄_r(s) ≥ θ_r(s) + ε / max_A B(A)`. -/
theorem th_tightening_group_branching_counterexample :
    ∃ (V : Type) (X : V → Type) (_ : Fintype V) (_ : DecidableEq V)
      (_ : ∀ v, Fintype (X v)) (_ : ∀ v, Nonempty (X v))
      (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (θ : CostVec X) (ε : ℝ) (_ : 0 < ε) (r : V) (s : X r)
      (seq : ACDeletionSeq G θ ε r s)
      (nodes : Finset (Finset (Fin seq.len))) (hseq : ValidContractionSeq seq nodes),
      maxBranchingFactor seq (contractionGraph_of_validSeq hseq) = 1 ∧
      ∀ lam : MessageVec X,
        let D' := extendedDAG (graphFactors G) (fun _ h ↦ nonempty_of_mem_graphFactors h) seq
        let θ₀ := extendCost (graphFactors G) θ
        let θbar := reparam D' θ₀ lam
        (∀ α ∈ D'.factors, factorMin θ₀ α ≤ factorMin θbar α) →
        unaryCost θbar r s ≤ unaryCost θ r s + 3 / 4 ∧
        ¬ (unaryCost θ r s + ε / (maxBranchingFactor seq (contractionGraph_of_validSeq hseq) : ℝ) ≤
            unaryCost θbar r s) := by
  refine ⟨CE4V, CE4X, inferInstance, inferInstance, inferInstance, inferInstance,
    ce4G, inferInstance, ce4Cost, 1, by norm_num, 0, false, ce4Seq, initNodes ce4Seq.len,
    Relation.ReflTransGen.refl, ce4Seq_maxBranchingFactor, ?_⟩
  intro lam D' θ₀ θbar hmin
  have hM1 : maxBranchingFactor ce4Seq (contractionGraph_of_validSeq Relation.ReflTransGen.refl) =
      1 := ce4Seq_maxBranchingFactor
  have hμ := ce4Mu_localPolytope
  have hlp : lpObjective D'.factors θbar ce4Mu = (3 / 4 : ℝ) := by
    rw [lpObjective_reparam D' θ₀ ce4Mu lam hμ]
    exact ce4_lpObjective_eq
  have h0_mem : ({0} : Finset CE4V) ∈ D'.factors :=
    subset_tripletClosure (graphFactors ce4G) _ (singleton_mem_graphFactors ce4G 0)
  have hmin0 : ∀ α ∈ D'.factors, 0 ≤ factorMin θ₀ α := by
    intro α _
    rw [le_factorMin_iff]
    intro x
    dsimp only [θ₀]
    by_cases hm : α ∈ graphFactors ce4G
    · rw [extendCost_of_mem ce4Cost hm]
      exact ce4Cost_nonneg α x
    · rw [extendCost_of_not_mem ce4Cost hm]
      exact le_rfl
  have hterm_nn : ∀ α ∈ D'.factors, 0 ≤ ∑ x : LocalLabeling CE4X α, θbar α x * ce4Mu α x := by
    intro α hα
    refine Finset.sum_nonneg fun x _ ↦ mul_nonneg ?_ (hμ.1 α hα x)
    exact (hmin0 α hα).trans ((hmin α hα).trans (factorMin_le θbar α x))
  have h0_le : ∑ x : LocalLabeling CE4X {0}, θbar {0} x * ce4Mu {0} x ≤
      lpObjective D'.factors θbar ce4Mu := by
    rw [lpObjective_eq_sum]
    exact Finset.single_le_sum hterm_nn h0_mem
  have h0_eq : ∑ x : LocalLabeling CE4X {0}, θbar {0} x * ce4Mu {0} x = unaryCost θbar 0 false := by
    rw [ce4_sum_singleton, unaryCost_eq_cost]
    simp [ce4Mu, ce4Supp, mkSingleton_apply]
  have hθ0 : unaryCost ce4Cost 0 false = 0 := by rw [ce4Cost_unary]; simp
  rw [h0_eq, hlp] at h0_le
  rw [hM1, hθ0]
  constructor
  · linarith
  · norm_num
    linarith

end Theorem4Counterexample

section Theorem6ConverseCounterexample

private abbrev C6V := Fin 3
private abbrev C6X : C6V → Type := fun _ ↦ Bool

private def c6G : SimpleGraph C6V := ⊤

private instance : DecidableRel c6G.Adj := fun u v ↦ by
  change Decidable (u ≠ v); infer_instance

private def c6Cost : CostVec C6X := fun α x ↦
  if h01 : α.card = 2 ∧ (0 : C6V) ∈ α ∧ (1 : C6V) ∈ α then
    if x ⟨0, h01.2.1⟩ = false ∧ x ⟨1, h01.2.2⟩ = false then (2 : ℝ) else 0
  else if h12 : α.card = 2 ∧ (1 : C6V) ∈ α ∧ (2 : C6V) ∈ α then
    if x ⟨1, h12.2.1⟩ = true ∧ x ⟨2, h12.2.2⟩ = false then (2 : ℝ) else 0
  else if h20 : α.card = 2 ∧ (2 : C6V) ∈ α ∧ (0 : C6V) ∈ α then
    if x ⟨2, h20.2.1⟩ = true ∧ x ⟨0, h20.2.2⟩ = false then (2 : ℝ) else 0
  else 0

private theorem c6Cost_nonneg (α : Finset C6V) (x : LocalLabeling C6X α) : 0 ≤ c6Cost α x := by
  unfold c6Cost; split_ifs <;> norm_num

private theorem c6Cost_factorMin_zero (α : Finset C6V) : factorMin c6Cost α = 0 := by
  apply le_antisymm
  · calc factorMin c6Cost α ≤ c6Cost α (fun _ ↦ true) := factorMin_le _ _ _
      _ = 0 := by unfold c6Cost; simp
  · rw [le_factorMin_iff]; exact c6Cost_nonneg α

private theorem c6Cost_unary (v : C6V) (a : Bool) : unaryCost c6Cost v a = 0 := by
  rw [unaryCost_eq_cost]
  fin_cases v <;> cases a <;> simp [c6Cost]

private theorem c6Cost_pair {u v : C6V} (huv : u ≠ v) (a b : Bool) :
    pairCost c6Cost huv a b =
      if (u = 0 ∧ v = 1 ∧ a = false ∧ b = false) ∨ (u = 1 ∧ v = 0 ∧ b = false ∧ a = false) ∨
         (u = 1 ∧ v = 2 ∧ a = true ∧ b = false) ∨ (u = 2 ∧ v = 1 ∧ b = true ∧ a = false) ∨
         (u = 2 ∧ v = 0 ∧ a = true ∧ b = false) ∨ (u = 0 ∧ v = 2 ∧ b = true ∧ a = false) then
        (2 : ℝ)
      else 0 := by
  rw [pairCost_eq_cost]
  fin_cases u <;> fin_cases v
  all_goals first
    | exact (huv rfl).elim
    | (cases a <;> cases b <;> simp [c6Cost, mkPair_apply_left, mkPair_apply_right])

private def c6Seq : ACDeletionSeq c6G c6Cost 1 0 false where
  len := 3
  len_pos := by decide
  vert := ![1, 2, 0]
  cause := ![0, 1, 2]
  label := ![false, false, false]
  distinct := by decide
  vert_ne_root := by decide
  label_mem_init := by
    intro i hi
    fin_cases i <;> dsimp only at hi ⊢ <;> first | omega | (
      change unaryCost c6Cost _ _ ≤ factorMin c6Cost _ + 1
      rw [c6Cost_unary, c6Cost_factorMin_zero]; norm_num)
  adj_step := by intro i hi; fin_cases i <;> dsimp only at hi ⊢ <;> first | omega | decide
  justified_step := by
    intro i hi
    fin_cases i <;> dsimp only at hi ⊢
    · refine ⟨fun _ hbp ↦ ?_, fun hne ↦ (hne rfl).elim⟩
      change pairCost c6Cost (by decide : (0 : C6V) ≠ 1) false false ≤
        factorMin c6Cost {0, 1} + 1 at hbp
      rw [c6Cost_pair, c6Cost_factorMin_zero] at hbp
      norm_num at hbp
    · refine ⟨(fun hr ↦ nomatch hr), fun _ b _ hbp ↦ ?_⟩
      cases b
      · exact ⟨⟨0, by decide⟩, by decide, rfl⟩
      · exfalso
        change pairCost c6Cost (by decide : (1 : C6V) ≠ 2) true false ≤
          factorMin c6Cost {1, 2} + 1 at hbp
        rw [c6Cost_pair, c6Cost_factorMin_zero] at hbp
        norm_num at hbp
    · omega
  last_vert := rfl
  last_label := rfl
  last_cause_ne := by decide
  justified_last := by
    left
    refine ⟨by decide, fun b _ hbp ↦ ?_⟩
    cases b
    · exact ⟨⟨1, by decide⟩, by decide, rfl⟩
    · exfalso
      change pairCost c6Cost (by decide : (2 : C6V) ≠ 0) true false ≤
        factorMin c6Cost {2, 0} + 1 at hbp
      rw [c6Cost_pair, c6Cost_factorMin_zero] at hbp
      norm_num at hbp

/-- **Converse-failure witness for Theorem 6 (`main.tex:509-510`)**: on `c6G` with `c6Cost` and
`ε = 1`, the signed graph `𝒢` contains no frustrated cycles (for any bipartitions `Π`), yet SAC
finds a triplet `{0, 1, 2}` and a reparameterization preserving all factor minima that strictly
increases `θ_0(false)` (while leaving `θ_0(true)` unchanged). -/
theorem th_frustrated_cycle_converse_counterexample :
    ∃ (V : Type) (X : V → Type) (_ : Fintype V) (_ : DecidableEq V)
      (_ : ∀ v, Fintype (X v)) (_ : ∀ v, Nonempty (X v))
      (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (θ : CostVec X) (ε : ℝ) (hε : 0 < ε) (r : V) (s : X r)
      (seq : ACDeletionSeq G θ ε r s),
      IsEmpty (FrustratedCycle G θ ε hε.le) ∧
      (sacTriplets seq).Nonempty ∧
      ∃ lam : MessageVec X,
        let D' := extendedDAG (graphFactors G) (fun _ h ↦ nonempty_of_mem_graphFactors h) seq
        let θbar := reparam D' (extendCost (graphFactors G) θ) lam
        (∀ α ∈ D'.factors, factorMin (extendCost (graphFactors G) θ) α ≤ factorMin θbar α) ∧
        unaryCost θ r s < unaryCost θbar r s := by
  refine ⟨C6V, C6X, inferInstance, inferInstance, inferInstance, inferInstance,
    c6G, inferInstance, c6Cost, 1, by norm_num, 0, false, c6Seq, ?_, ?_, ?_⟩
  · refine ⟨fun C ↦ ?_⟩
    obtain ⟨i, hadj, hgt⟩ := frustratedCycle_labeling_obstruction C (fun _ ↦ true)
    rw [c6Cost_factorMin_zero, c6Cost_pair] at hgt
    have h0 : pairCost c6Cost hadj.ne true true = 0 := by rw [c6Cost_pair]; simp
    rw [c6Cost_pair] at h0
    linarith
  · exact ⟨{0, 1, 2}, Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨⟨1, by decide⟩, by decide, by decide⟩, by decide⟩⟩
  · exact th_strict_tightening (fun _ h ↦ nonempty_of_mem_graphFactors h)
      Finset.Subset.rfl (by norm_num) c6Seq

end Theorem6ConverseCounterexample

section NonVacuityWitnesses

/-- Joint intended-domain non-vacuity witness for Proposition 2(a) and 2(b) on a 2-vertex edge
(`Fin 2`, `Bool`, `θ = 0`). -/
theorem witness_prop2 :
    ∃ (G : SimpleGraph (Fin 2)) (_ : DecidableRel G.Adj) (θ : CostVec (fun _ : Fin 2 ↦ Bool)),
      IsSatisfiable (cspEps (graphFactors G) θ 0) ∧
      IsJConsistent (graphDAG G) (cspEps (graphFactors G) θ 0) ∧
      dualBound (graphFactors G) θ = objective (graphFactors G) θ (fun _ ↦ false) ∧
      ∀ θ', Relation.ReflTransGen (BlockAscentStep (graphDAG G)) θ θ' →
        dualBound (graphFactors G) θ' ≤ dualBound (graphFactors G) θ := by
  let G : SimpleGraph (Fin 2) := ⊤
  have : DecidableRel G.Adj := fun u v ↦ by change Decidable (u ≠ v); infer_instance
  let θ : CostVec (fun _ : Fin 2 ↦ Bool) := 0
  have hsol : IsSolution (cspEps (graphFactors G) θ 0) (fun _ ↦ false) := by
    intro α _
    change (0 : ℝ) ≤ factorMin (0 : CostVec (fun _ : Fin 2 ↦ Bool)) α + 0
    rw [factorMin_zero]; norm_num
  have hsat : IsSatisfiable (cspEps (graphFactors G) θ 0) := ⟨fun _ ↦ false, hsol⟩
  have hcons : IsJConsistent (graphDAG G) (cspEps (graphFactors G) θ 0) := by
    refine ⟨cspEps (graphFactors G) θ 0, ⟨rfl, fun _ _ _ h ↦ h⟩,
      fun α hα ↦ ⟨restrict (fun _ ↦ false) α, hsol α hα⟩, ⟨rfl, fun e he ↦ ?_⟩⟩
    ext xβ
    constructor
    · rintro ⟨_, _, _⟩
      change (0 : ℝ) ≤ factorMin (0 : CostVec (fun _ : Fin 2 ↦ Bool)) e.2 + 0
      rw [factorMin_zero]; norm_num
    · intro _
      refine ⟨fun w ↦ if h : w.1 ∈ e.2 then xβ ⟨w.1, h⟩ else false, ?_, ?_⟩
      · change (0 : ℝ) ≤ factorMin (0 : CostVec (fun _ : Fin 2 ↦ Bool)) e.1 + 0
        rw [factorMin_zero]; norm_num
      · intro w _ h2; simp [h2]
  have hmax := (prop_cspZero_jConsistent_iff_localMax (graphDAG G) θ).mp hcons
  have hle1 := dualBound_le_objective (graphFactors G) θ (fun _ ↦ false)
  obtain ⟨_, ⟨x₀, hx₀⟩, hiff⟩ := prop_cspZero_satisfiable hsat
  have hle2 : objective (graphFactors G) θ (fun _ ↦ false) ≤ dualBound (graphFactors G) θ := by
    rw [← hx₀]
    exact (hiff (fun _ ↦ false)).mp hsol x₀
  exact ⟨G, inferInstance, θ, hsat, hcons, le_antisymm hle1 hle2, hmax⟩

private def f3Cost : CostVec C6X := fun α x ↦
  if h01 : α.card = 2 ∧ (0 : C6V) ∈ α ∧ (1 : C6V) ∈ α then
    if x ⟨0, h01.2.1⟩ ≠ x ⟨1, h01.2.2⟩ then (2 : ℝ) else 0
  else if h12 : α.card = 2 ∧ (1 : C6V) ∈ α ∧ (2 : C6V) ∈ α then
    if x ⟨1, h12.2.1⟩ ≠ x ⟨2, h12.2.2⟩ then (2 : ℝ) else 0
  else if h20 : α.card = 2 ∧ (2 : C6V) ∈ α ∧ (0 : C6V) ∈ α then
    if x ⟨2, h20.2.1⟩ = x ⟨0, h20.2.2⟩ then (2 : ℝ) else 0
  else 0

private theorem f3Cost_nonneg (α : Finset C6V) (x : LocalLabeling C6X α) : 0 ≤ f3Cost α x := by
  unfold f3Cost; split_ifs <;> norm_num

private theorem f3Cost_factorMin_zero (α : Finset C6V) : factorMin f3Cost α = 0 := by
  apply le_antisymm
  · by_cases h20 : α.card = 2 ∧ (2 : C6V) ∈ α ∧ (0 : C6V) ∈ α
    · calc factorMin f3Cost α ≤ f3Cost α (fun z ↦ z.1 == 0) := factorMin_le _ _ _
        _ = 0 := by
          have h1not : (1 : C6V) ∉ α := by
            intro h1
            have hsub : ({0, 1, 2} : Finset C6V) ⊆ α := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact h20.2.2
              · exact h1
              · exact h20.2.1
            have hc := Finset.card_le_card hsub
            have h3 : ({0, 1, 2} : Finset C6V).card = 3 := by decide
            omega
          simp [f3Cost, h20, h1not]
    · calc factorMin f3Cost α ≤ f3Cost α (fun _ ↦ false) := factorMin_le _ _ _
        _ = 0 := by unfold f3Cost; simp [h20]
  · rw [le_factorMin_iff]; exact f3Cost_nonneg α

private theorem f3Cost_unary (v : C6V) (a : Bool) : unaryCost f3Cost v a = 0 := by
  rw [unaryCost_eq_cost]
  fin_cases v <;> cases a <;> simp [f3Cost]

private theorem f3Cost_pair {u v : C6V} (huv : u ≠ v) (a b : Bool) :
    pairCost f3Cost huv a b =
      if (u = 0 ∧ v = 1 ∧ a ≠ b) ∨ (u = 1 ∧ v = 0 ∧ a ≠ b) ∨
         (u = 1 ∧ v = 2 ∧ a ≠ b) ∨ (u = 2 ∧ v = 1 ∧ a ≠ b) ∨
         (u = 2 ∧ v = 0 ∧ a = b) ∨ (u = 0 ∧ v = 2 ∧ a = b) then
        (2 : ℝ)
      else 0 := by
  rw [pairCost_eq_cost]
  fin_cases u <;> fin_cases v
  all_goals first
    | exact (huv rfl).elim
    | (cases a <;> cases b <;> simp [f3Cost, mkPair_apply_left, mkPair_apply_right])

private def f3Seq : ACDeletionSeq c6G f3Cost 1 0 false where
  len := 3
  len_pos := by decide
  vert := ![1, 2, 0]
  cause := ![0, 1, 2]
  label := ![true, true, false]
  distinct := by decide
  vert_ne_root := by decide
  label_mem_init := by
    intro i hi
    fin_cases i <;> dsimp only at hi ⊢ <;> first | omega | (
      change unaryCost f3Cost _ _ ≤ factorMin f3Cost _ + 1
      rw [f3Cost_unary, f3Cost_factorMin_zero]; norm_num)
  adj_step := by intro i hi; fin_cases i <;> dsimp only at hi ⊢ <;> first | omega | decide
  justified_step := by
    intro i hi
    fin_cases i <;> dsimp only at hi ⊢
    · refine ⟨fun _ hbp ↦ ?_, fun hne ↦ (hne rfl).elim⟩
      change pairCost f3Cost (by decide : (0 : C6V) ≠ 1) false true ≤
        factorMin f3Cost {0, 1} + 1 at hbp
      rw [f3Cost_pair, f3Cost_factorMin_zero] at hbp
      norm_num at hbp
    · refine ⟨(fun hr ↦ nomatch hr), fun _ b _ hbp ↦ ?_⟩
      cases b
      · exfalso
        change pairCost f3Cost (by decide : (1 : C6V) ≠ 2) false true ≤
          factorMin f3Cost {1, 2} + 1 at hbp
        rw [f3Cost_pair, f3Cost_factorMin_zero] at hbp
        norm_num at hbp
      · exact ⟨⟨0, by decide⟩, by decide, rfl⟩
    · omega
  last_vert := rfl
  last_label := rfl
  last_cause_ne := by decide
  justified_last := by
    left
    refine ⟨by decide, fun b _ hbp ↦ ?_⟩
    cases b
    · exfalso
      change pairCost f3Cost (by decide : (2 : C6V) ≠ 0) false false ≤
        factorMin f3Cost {2, 0} + 1 at hbp
      rw [f3Cost_pair, f3Cost_factorMin_zero] at hbp
      norm_num at hbp
    · exact ⟨⟨1, by decide⟩, by decide, rfl⟩

private def boolBipartition (v : C6V) : LabelBipartition C6X v :=
  singletonBipartition true ⟨false, by simp⟩

private theorem boolBipartition_pos (v : C6V) : (boolBipartition v).pos = {true} :=
  singletonBipartition_pos (X := C6X) (v := v) true _

private theorem boolBipartition_neg (v : C6V) : (boolBipartition v).neg = ({true} : Set Bool)ᶜ :=
  singletonBipartition_neg (X := C6X) (v := v) true _

private theorem f3_signedWeight_01 :
    signedWeight c6G f3Cost ⟨0, boolBipartition 0⟩ ⟨1, boolBipartition 1⟩ = 2 := by
  have hadj : c6G.Adj 0 1 := by decide
  rw [signedWeight_of_adj c6G f3Cost hadj (dMin := 2) (sMin := 0)
    ⟨true, by simp [boolBipartition_pos], false, by simp [boolBipartition_neg],
      by rw [f3Cost_pair]; simp⟩
    (fun a b hne ↦ by
      rw [f3Cost_pair]; cases a <;> cases b <;> simp [boolBipartition_pos] at hne ⊢)
    ⟨true, by simp [boolBipartition_pos], true, by simp [boolBipartition_pos],
      by rw [f3Cost_pair]; simp⟩
    (fun a b _ ↦ f3Cost_nonneg _ _)]
  norm_num

private theorem f3_signedWeight_12 :
    signedWeight c6G f3Cost ⟨1, boolBipartition 1⟩ ⟨2, boolBipartition 2⟩ = 2 := by
  have hadj : c6G.Adj 1 2 := by decide
  rw [signedWeight_of_adj c6G f3Cost hadj (dMin := 2) (sMin := 0)
    ⟨true, by simp [boolBipartition_pos], false, by simp [boolBipartition_neg],
      by rw [f3Cost_pair]; simp⟩
    (fun a b hne ↦ by
      rw [f3Cost_pair]; cases a <;> cases b <;> simp [boolBipartition_pos] at hne ⊢)
    ⟨true, by simp [boolBipartition_pos], true, by simp [boolBipartition_pos],
      by rw [f3Cost_pair]; simp⟩
    (fun a b _ ↦ f3Cost_nonneg _ _)]
  norm_num

private theorem f3_signedWeight_20 :
    signedWeight c6G f3Cost ⟨2, boolBipartition 2⟩ ⟨0, boolBipartition 0⟩ = -2 := by
  have hadj : c6G.Adj 2 0 := by decide
  rw [signedWeight_of_adj c6G f3Cost hadj (dMin := 0) (sMin := 2)
    ⟨true, by simp [boolBipartition_pos], false, by simp [boolBipartition_neg],
      by rw [f3Cost_pair]; simp⟩
    (fun a b _ ↦ f3Cost_nonneg _ _)
    ⟨true, by simp [boolBipartition_pos], true, by simp [boolBipartition_pos],
      by rw [f3Cost_pair]; simp⟩
    (fun a b heq ↦ by
      rw [f3Cost_pair]; cases a <;> cases b <;> simp [boolBipartition_pos] at heq ⊢)]
  norm_num

private def f3FrustratedCycle : FrustratedCycle c6G f3Cost 1 (by norm_num) where
  len := 3
  len_pos := by decide
  node := fun i ↦ ⟨i, boolBipartition i⟩
  adj_step := by
    intro i
    fin_cases i
    · change (1 : ℝ) < |signedWeight c6G f3Cost ⟨0, boolBipartition 0⟩ ⟨1, boolBipartition 1⟩|
      rw [f3_signedWeight_01]; norm_num
    · change (1 : ℝ) < |signedWeight c6G f3Cost ⟨1, boolBipartition 1⟩ ⟨2, boolBipartition 2⟩|
      rw [f3_signedWeight_12]; norm_num
    · change (1 : ℝ) < |signedWeight c6G f3Cost ⟨2, boolBipartition 2⟩ ⟨0, boolBipartition 0⟩|
      rw [f3_signedWeight_20]; norm_num
  odd_neg := by
    classical
    have hfilt : Finset.univ.filter (fun i : Fin 3 ↦
        IsNegativeEdge c6G f3Cost 1 ⟨i, boolBipartition i⟩
          ⟨⟨(i.1 + 1) % 3, by omega⟩, boolBipartition ⟨(i.1 + 1) % 3, by omega⟩⟩) = {2} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases i
      · change signedWeight c6G f3Cost ⟨0, boolBipartition 0⟩ ⟨1, boolBipartition 1⟩ < -1 ↔
          (0 : Fin 3) = 2
        rw [f3_signedWeight_01]; norm_num
      · change signedWeight c6G f3Cost ⟨1, boolBipartition 1⟩ ⟨2, boolBipartition 2⟩ < -1 ↔
          (1 : Fin 3) = 2
        rw [f3_signedWeight_12]; norm_num
      · change signedWeight c6G f3Cost ⟨2, boolBipartition 2⟩ ⟨0, boolBipartition 0⟩ < -1 ↔
          (2 : Fin 3) = 2
        rw [f3_signedWeight_20]; norm_num
    rw [hfilt, Finset.card_singleton]
    exact odd_one

/-- Joint intended-domain non-vacuity witness for Theorem 3, Corollary 5, and Theorem 6 on a
frustrated 3-cycle (`V = Fin 3`, `X _ = Bool`, `ε = 1`). -/
theorem witness_th3_cor5_th6 :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj)
      (θ : CostVec (fun _ : Fin 3 ↦ Bool)) (seq : ACDeletionSeq G θ 1 0 false),
      (∃ lam : MessageVec (fun _ : Fin 3 ↦ Bool),
        let F := graphFactors G
        let hF : ∀ α ∈ F, α.Nonempty := fun _ h ↦ nonempty_of_mem_graphFactors h
        let θ₀ := extendCost F θ
        let D' := extendedDAG F hF seq
        let θbar := reparam D' θ₀ lam
        (∀ α ∈ D'.factors, factorMin θ₀ α ≤ factorMin θbar α) ∧
        unaryCost θ 0 false + 1 ≤ unaryCost θbar 0 false) ∧
      (∃ r : Fin 3, sacAllActive G (cspEps (graphFactors G) θ 1) r) := by
  have hcor := cor_cycle (F := graphFactors c6G) (fun _ h ↦ nonempty_of_mem_graphFactors h)
    Finset.Subset.rfl (by norm_num : (0 : ℝ) ≤ 1) (d := 3) (by decide) (fun i ↦ i)
    Function.injective_id rfl f3Seq
    (fun i ↦ by
      fin_cases i
      · exact ⟨0, rfl, rfl⟩
      · exact ⟨1, rfl, rfl⟩
      · exact ⟨2, rfl, rfl⟩)
  have hth6 := (th_frustrated_cycle_sac (F := graphFactors c6G)
    (fun _ h ↦ nonempty_of_mem_graphFactors h) Finset.Subset.rfl (by norm_num : (0 : ℝ) < 1)
    f3FrustratedCycle).1
  exact ⟨c6G, inferInstance, f3Cost, f3Seq, hcor, hth6⟩

private def d5Adj (u v : CE4V) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ ce4Adj u v

private instance : DecidableRel d5Adj := fun u v ↦ by unfold d5Adj; infer_instance

private def d5G : SimpleGraph CE4V where
  Adj := d5Adj
  symm := ⟨fun u v h ↦ by unfold d5Adj ce4Adj at h ⊢; tauto⟩
  loopless := ⟨fun u h ↦ by unfold d5Adj ce4Adj at h; fin_cases u <;> simp at h⟩

private instance : DecidableRel d5G.Adj := inferInstanceAs (DecidableRel d5Adj)

private def d5Cost : CostVec CE4X := fun α x ↦
  if h01 : α.card = 2 ∧ (0 : CE4V) ∈ α ∧ (1 : CE4V) ∈ α then
    if x ⟨0, h01.2.1⟩ = false ∧ x ⟨1, h01.2.2⟩ = false then (2 : ℝ) else 0
  else if h12 : α.card = 2 ∧ (1 : CE4V) ∈ α ∧ (2 : CE4V) ∈ α then
    if x ⟨1, h12.2.1⟩ = true ∧ x ⟨2, h12.2.2⟩ = false then (2 : ℝ) else 0
  else if h13 : α.card = 2 ∧ (1 : CE4V) ∈ α ∧ (3 : CE4V) ∈ α then
    if x ⟨1, h13.2.1⟩ = true ∧ x ⟨3, h13.2.2⟩ = false then (2 : ℝ) else 0
  else if h24 : α.card = 2 ∧ (2 : CE4V) ∈ α ∧ (4 : CE4V) ∈ α then
    if x ⟨2, h24.2.1⟩ = true ∧ x ⟨4, h24.2.2⟩ = false then (2 : ℝ) else 0
  else if h34 : α.card = 2 ∧ (3 : CE4V) ∈ α ∧ (4 : CE4V) ∈ α then
    if x ⟨3, h34.2.1⟩ = true ∧ x ⟨4, h34.2.2⟩ = true then (2 : ℝ) else 0
  else 0

private theorem d5Cost_nonneg (α : Finset CE4V) (x : LocalLabeling CE4X α) : 0 ≤ d5Cost α x := by
  unfold d5Cost; split_ifs <;> norm_num

private theorem d5Cost_factorMin_zero (α : Finset CE4V) : factorMin d5Cost α = 0 := by
  apply le_antisymm
  · by_cases h34 : α.card = 2 ∧ (3 : CE4V) ∈ α ∧ (4 : CE4V) ∈ α
    · calc factorMin d5Cost α ≤ d5Cost α (fun _ ↦ false) := factorMin_le _ _ _
        _ = 0 := by
          unfold d5Cost
          have h01 : ¬ (α.card = 2 ∧ (0 : CE4V) ∈ α ∧ (1 : CE4V) ∈ α) := by
            intro h
            have hsub : ({0, 1, 3, 4} : Finset CE4V) ⊆ α := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl | rfl
              · exact h.2.1
              · exact h.2.2
              · exact h34.2.1
              · exact h34.2.2
            have hc := Finset.card_le_card hsub
            have h4 : ({0, 1, 3, 4} : Finset CE4V).card = 4 := by decide
            omega
          simp [h01]
    · calc factorMin d5Cost α ≤ d5Cost α (fun _ ↦ true) := factorMin_le _ _ _
        _ = 0 := by unfold d5Cost; simp [h34]
  · rw [le_factorMin_iff]; exact d5Cost_nonneg α

private theorem d5Cost_unary (v : CE4V) (a : Bool) : unaryCost d5Cost v a = 0 := by
  rw [unaryCost_eq_cost]
  fin_cases v <;> cases a <;> simp [d5Cost]

private theorem d5Cost_pair {u v : CE4V} (huv : u ≠ v) (a b : Bool) :
    pairCost d5Cost huv a b =
      if (u = 0 ∧ v = 1 ∧ a = false ∧ b = false) ∨ (u = 1 ∧ v = 0 ∧ b = false ∧ a = false) ∨
         (u = 1 ∧ v = 2 ∧ a = true ∧ b = false) ∨ (u = 2 ∧ v = 1 ∧ b = true ∧ a = false) ∨
         (u = 1 ∧ v = 3 ∧ a = true ∧ b = false) ∨ (u = 3 ∧ v = 1 ∧ b = true ∧ a = false) ∨
         (u = 2 ∧ v = 4 ∧ a = true ∧ b = false) ∨ (u = 4 ∧ v = 2 ∧ b = true ∧ a = false) ∨
         (u = 3 ∧ v = 4 ∧ a = true ∧ b = true) ∨ (u = 4 ∧ v = 3 ∧ b = true ∧ a = true) then
        (2 : ℝ)
      else 0 := by
  rw [pairCost_eq_cost]
  fin_cases u <;> fin_cases v
  all_goals first
    | exact (huv rfl).elim
    | (cases a <;> cases b <;> simp [d5Cost, mkPair_apply_left, mkPair_apply_right])

private def d5Seq : ACDeletionSeq d5G d5Cost 1 0 false where
  len := 6
  len_pos := by decide
  vert := ![1, 2, 3, 4, 4, 0]
  cause := ![0, 1, 1, 2, 3, 4]
  label := ![false, false, false, false, true, false]
  distinct := by decide
  vert_ne_root := by decide
  label_mem_init := by
    intro i hi
    fin_cases i <;> dsimp only at hi ⊢ <;> first | omega | (
      change unaryCost d5Cost _ _ ≤ factorMin d5Cost _ + 1
      rw [d5Cost_unary, d5Cost_factorMin_zero]; norm_num)
  adj_step := by
    intro i hi
    fin_cases i <;> dsimp only at hi ⊢ <;>
      first | omega | (change d5Adj _ _; unfold d5Adj ce4Adj; decide)
  justified_step := by
    intro i hi
    fin_cases i <;> dsimp only at hi ⊢
    · refine ⟨fun _ hbp ↦ ?_, fun hne ↦ (hne rfl).elim⟩
      change pairCost d5Cost (by decide : (0 : CE4V) ≠ 1) false false ≤
        factorMin d5Cost {0, 1} + 1 at hbp
      rw [d5Cost_pair, d5Cost_factorMin_zero] at hbp
      norm_num at hbp
    · refine ⟨(fun hr ↦ nomatch hr), fun _ b _ hbp ↦ ?_⟩
      cases b
      · exact ⟨⟨0, by decide⟩, by decide, rfl⟩
      · exfalso
        change pairCost d5Cost (by decide : (1 : CE4V) ≠ 2) true false ≤
          factorMin d5Cost {1, 2} + 1 at hbp
        rw [d5Cost_pair, d5Cost_factorMin_zero] at hbp
        norm_num at hbp
    · refine ⟨(fun hr ↦ nomatch hr), fun _ b _ hbp ↦ ?_⟩
      cases b
      · exact ⟨⟨0, by decide⟩, by decide, rfl⟩
      · exfalso
        change pairCost d5Cost (by decide : (1 : CE4V) ≠ 3) true false ≤
          factorMin d5Cost {1, 3} + 1 at hbp
        rw [d5Cost_pair, d5Cost_factorMin_zero] at hbp
        norm_num at hbp
    · refine ⟨(fun hr ↦ nomatch hr), fun _ b _ hbp ↦ ?_⟩
      cases b
      · exact ⟨⟨1, by decide⟩, by decide, rfl⟩
      · exfalso
        change pairCost d5Cost (by decide : (2 : CE4V) ≠ 4) true false ≤
          factorMin d5Cost {2, 4} + 1 at hbp
        rw [d5Cost_pair, d5Cost_factorMin_zero] at hbp
        norm_num at hbp
    · refine ⟨(fun hr ↦ nomatch hr), fun _ b _ hbp ↦ ?_⟩
      cases b
      · exact ⟨⟨2, by decide⟩, by decide, rfl⟩
      · exfalso
        change pairCost d5Cost (by decide : (3 : CE4V) ≠ 4) true true ≤
          factorMin d5Cost {3, 4} + 1 at hbp
        rw [d5Cost_pair, d5Cost_factorMin_zero] at hbp
        norm_num at hbp
    · omega
  last_vert := rfl
  last_label := rfl
  last_cause_ne := by decide
  justified_last := by
    right
    refine ⟨⟨⟨3, by decide⟩, by decide, rfl⟩, fun b _ ↦ ?_⟩
    cases b
    · exact ⟨⟨3, by decide⟩, by decide, rfl⟩
    · exact ⟨⟨4, by decide⟩, by decide, rfl⟩

/-- Non-vacuity witness for Theorem 4 on a 5-vertex diamond with initial arc consistency,
unary activity, nontrivial branching factor `maxBranchingFactor = 2`, and competitive bound
`θ̄_0(false) ≥ θ_0(false) + 1/2`. -/
theorem witness_th4_branching2 :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj)
      (θ : CostVec (fun _ : Fin 5 ↦ Bool)) (seq : ACDeletionSeq G θ 1 0 false),
      IsArcConsistent G (cspEps (graphFactors G) θ 1) ∧
      maxBranchingFactor seq (contractionGraph_init seq) = 2 ∧
      ∃ lam : MessageVec (fun _ : Fin 5 ↦ Bool),
        let D' := extendedDAG (graphFactors G) (fun _ h ↦ nonempty_of_mem_graphFactors h) seq
        let θbar := reparam D' (extendCost (graphFactors G) θ) lam
        (∀ α ∈ D'.factors, factorMin (extendCost (graphFactors G) θ) α ≤ factorMin θbar α) ∧
        unaryCost θ 0 false + (1 : ℝ) / 2 ≤ unaryCost θbar 0 false := by
  classical
  have hac : IsArcConsistent d5G (cspEps (graphFactors d5G) d5Cost 1) := by
    have hcongr : ∀ {α β : Finset CE4V}, α = β →
        ∀ {x : LocalLabeling CE4X α} {y : LocalLabeling CE4X β},
        (∀ w hα hβ, x ⟨w, hα⟩ = y ⟨w, hβ⟩) →
        (x ∈ (cspEps (graphFactors d5G) d5Cost 1).rel α ↔
          y ∈ (cspEps (graphFactors d5G) d5Cost 1).rel β) := by
      intro α β hαβ x y hxy
      subst hαβ
      have : x = y := funext fun w ↦ hxy w.1 w.2 w.2
      subst this; rfl
    rw [isArcConsistent_iff d5G hcongr]
    refine ⟨rfl, fun u v hadj ↦ ⟨fun a _ _ ↦ ?_, fun a _ ↦ ?_⟩⟩
    · change unaryCost d5Cost u a ≤ factorMin d5Cost {u} + 1
      rw [d5Cost_unary, d5Cost_factorMin_zero]; norm_num
    · have hpair_ex : ∃ b : Bool, pairCost d5Cost hadj.ne a b = 0 := by
        rw [Bool.exists_bool]
        fin_cases u <;> fin_cases v <;> dsimp only at hadj ⊢
        all_goals first
          | (exfalso; revert hadj; change ¬ d5Adj _ _; unfold d5Adj ce4Adj; decide)
          | (cases a <;> simp [d5Cost_pair])
      obtain ⟨b, hb⟩ := hpair_ex
      refine ⟨b, ?_⟩
      change pairCost d5Cost hadj.ne a b ≤ factorMin d5Cost {u, v} + 1
      rw [hb, d5Cost_factorMin_zero]; norm_num
  have hM2 : maxBranchingFactor d5Seq (contractionGraph_init d5Seq) = 2 := by
    let nodes := initNodes d5Seq.len
    have hcg := contractionGraph_init d5Seq
    let k0 : Fin d5Seq.len := ⟨0, by decide⟩
    let k1 : Fin d5Seq.len := ⟨1, by decide⟩
    let k2 : Fin d5Seq.len := ⟨2, by decide⟩
    let k3 : Fin d5Seq.len := ⟨3, by decide⟩
    let k4 : Fin d5Seq.len := ⟨4, by decide⟩
    let k5 : Fin d5Seq.len := ⟨5, by decide⟩
    have hmem : ∀ i : Fin d5Seq.len, ({i} : Finset (Fin d5Seq.len)) ∈ nodes := fun i ↦
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hq : ∀ i j : Fin d5Seq.len, quotAdj d5Seq {i} {j} ↔
        (i = k0 ∧ j = k1) ∨ (i = k0 ∧ j = k2) ∨ (i = k1 ∧ j = k3) ∨
        (i = k2 ∧ j = k4) ∨ (i = k3 ∧ j = k5) ∨ (i = k4 ∧ j = k5) := by
      intro i j
      constructor
      · rintro ⟨a, ha, b, hb, hab, hvc⟩
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab hvc
        fin_cases i <;> fin_cases j <;> simp_all [d5Seq, k0, k1, k2, k3, k4, k5]
      · intro h
        refine ⟨i, Finset.mem_singleton_self i, j, Finset.mem_singleton_self j, ?_⟩
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by decide, rfl⟩
    have hB5 : branchingFactor d5Seq nodes hcg.acyclic ⟨{k5}, hmem k5⟩ = 1 :=
      branchingFactor_sink d5Seq hcg.acyclic (hmem k5)
    have hB_step : ∀ (i j : Fin d5Seq.len), i ≠ k5 →
        (∀ k : Fin d5Seq.len, quotAdj d5Seq {i} {k} ↔ k = j) →
        branchingFactor d5Seq nodes hcg.acyclic ⟨{i}, hmem i⟩ =
          branchingFactor d5Seq nodes hcg.acyclic ⟨{j}, hmem j⟩ := by
      intro i j hi huniq
      have hneS : ({i} : Finset (Fin d5Seq.len)) ≠ {d5Seq.lastIdx} := by
        intro h; exact hi (Finset.singleton_injective h)
      rw [branchingFactor_ne_sink d5Seq hcg.acyclic ⟨{i}, hmem i⟩ hneS]
      rw [Finset.sum_eq_single ⟨{j}, hmem j⟩]
      · simp only [(huniq j).mpr rfl, ↓reduceIte, nodes]
      · intro C _ hne
        rcases Finset.mem_image.mp C.2 with ⟨k, _, hCk⟩
        have hk : k ≠ j := fun h ↦ hne (Subtype.ext (hCk.symm.trans (by rw [h])))
        have hnot : ¬ quotAdj d5Seq {i} C.1 := by rw [← hCk, huniq k]; exact hk
        simp [hnot]
      · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
    have hB3 : branchingFactor d5Seq nodes hcg.acyclic ⟨{k3}, hmem k3⟩ = 1 := by
      rw [hB_step k3 k5 (by decide) (fun k ↦ by rw [hq]; fin_cases k <;> decide), hB5]
    have hB4 : branchingFactor d5Seq nodes hcg.acyclic ⟨{k4}, hmem k4⟩ = 1 := by
      rw [hB_step k4 k5 (by decide) (fun k ↦ by rw [hq]; fin_cases k <;> decide), hB5]
    have hB1 : branchingFactor d5Seq nodes hcg.acyclic ⟨{k1}, hmem k1⟩ = 1 := by
      rw [hB_step k1 k3 (by decide) (fun k ↦ by rw [hq]; fin_cases k <;> decide), hB3]
    have hB2 : branchingFactor d5Seq nodes hcg.acyclic ⟨{k2}, hmem k2⟩ = 1 := by
      rw [hB_step k2 k4 (by decide) (fun k ↦ by rw [hq]; fin_cases k <;> decide), hB4]
    have hB0 : branchingFactor d5Seq nodes hcg.acyclic ⟨{k0}, hmem k0⟩ = 2 := by
      have hneS : ({k0} : Finset (Fin d5Seq.len)) ≠ {d5Seq.lastIdx} := by
        intro h; exact (by decide : k0 ≠ k5) (Finset.singleton_injective h)
      rw [branchingFactor_ne_sink d5Seq hcg.acyclic ⟨{k0}, hmem k0⟩ hneS]
      have hfilt : nodes.attach.filter (fun C ↦ quotAdj d5Seq {k0} C.1) =
          {⟨{k1}, hmem k1⟩, ⟨{k2}, hmem k2⟩} := by
        ext C
        simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rcases Finset.mem_image.mp C.2 with ⟨k, _, hCk⟩
        have hCeq : C = ⟨{k}, hmem k⟩ := Subtype.ext hCk.symm
        rw [hCeq]
        simp only [Subtype.mk.injEq, Finset.singleton_inj]
        rw [hq]
        fin_cases k <;> decide
      have h12 : (⟨{k1}, hmem k1⟩ : nodes) ≠ ⟨{k2}, hmem k2⟩ := by
        intro h; exact (by decide : k1 ≠ k2) (Finset.singleton_injective (congrArg Subtype.val h))
      rw [← Finset.sum_filter, hfilt, Finset.sum_pair h12, hB1, hB2]
    apply le_antisymm
    · refine maxBranchingFactor_le d5Seq hcg fun C ↦ ?_
      rcases Finset.mem_image.mp C.2 with ⟨i, _, hCi⟩
      have hCeq : C = ⟨{i}, hmem i⟩ := Subtype.ext hCi.symm
      rw [hCeq]
      fin_cases i <;> dsimp only
      · exact hB0.le
      · rw [hB1]; omega
      · rw [hB2]; omega
      · rw [hB3]; omega
      · rw [hB4]; omega
      · rw [hB5]; omega
    · rw [← hB0]
      exact le_maxBranchingFactor d5Seq hcg ⟨{k0}, hmem k0⟩
  obtain ⟨lam, hmin, hge⟩ := th_tightening_group_branching (F := graphFactors d5G)
    (fun _ h ↦ nonempty_of_mem_graphFactors h) Finset.Subset.rfl (by norm_num : (0 : ℝ) ≤ 1)
    hac d5Seq Relation.ReflTransGen.refl
  refine ⟨d5G, inferInstance, d5Cost, d5Seq, hac, hM2, lam, hmin, ?_⟩
  have hM2' : maxBranchingFactor d5Seq (contractionGraph_of_validSeq Relation.ReflTransGen.refl) =
      2 := hM2
  rw [hM2'] at hge
  simpa using hge

end NonVacuityWitnesses

end Papers.arxiv_2605_13392

end
