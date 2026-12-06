module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Stade, "Probabilistically checkable
   proofs for the Existential Theory of the Reals", arXiv:2605.23517,
   https://arxiv.org/abs/2605.23517. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23517.GapAmplification
public import CslibFrontier.Computability.PCP.Encoded.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Tactic.PolyTime

/-!
# Inapproximability of `MAX-ETR-C(q)` (Section 4.2, Theorem 10)

This module iterates the polynomial-time single-round gap-amplification transformation of Lemma 9
(`gapAmpStep`) logarithmically many times (`main.tex`, Section 4.2, L456–475) and translates
between `ETRCqInstance` and encoded `C(q)_{[1/2, 2]}^8` constraint graphs in polynomial time,
tracking both `UNSAT` and the bounded-degree algebraic unsatisfiability value `UNSAT_d` (Section 9).

## Main results

* `gap_max_etr_cq` / `gap_max_etr_cq_explicit` (**Theorem 10 / `thm:etrq`**, `main.tex` L464–474):
  for all `0 < q ≤ gapAmpQ0`, `ETR-C(q)` polynomial-time reduces to
  `Gap-MAX-ETR-C(q)_{1 - gapAmpAlpha}^1`.
* `etrCqGapReduce_unsatValDeg` & `etrCqGapReduce_size_poly`: constant `UNSAT_d` amplification and
  uniform polynomial output-size bound for Theorem 3 (`thm:solutioncomplexity`).
-/

public section

namespace Papers.arxiv_2605_23517

open Cslib Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM ComputableInPolyTime

/-! ### Logarithmic Iteration of `gapAmpStep` -/

/-- `k`-fold iteration of `gapAmpStep hq0 hq`. -/
@[irreducible]
noncomputable def gapAmpIter {q : ℝ} (hq0 : 0 < q) (hq : q ≤ gapAmpQ0) (k : ℕ) :
    Encoded.Graph CqEdgeDesc → Encoded.Graph CqEdgeDesc :=
  (gapAmpStep hq0 hq)^[k]

/-- Combined linear vertex-plus-edge growth factor per amplification round. -/
noncomputable def gapAmpSizeFactor : ℕ := gapAmpVertFactor + gapAmpEdgeFactor

theorem gapAmpSizeFactor_pos : 0 < gapAmpSizeFactor :=
  Nat.add_pos_right _ gapAmpEdgeFactor_pos

private lemma size_gapAmpStep_le {q : ℝ} (hq0 : 0 < q) (hq : q ≤ gapAmpQ0)
    (g : Encoded.Graph CqEdgeDesc) :
    (gapAmpStep hq0 hq g).vertices + (gapAmpStep hq0 hq g).edges.length ≤
      gapAmpSizeFactor * (g.vertices + g.edges.length) := by
  rw [vertices_gapAmpStep, edges_gapAmpStep, gapAmpSizeFactor, ← Nat.add_mul]
  exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

theorem size_gapAmpIter_le {q : ℝ} (hq0 : 0 < q) (hq : q ≤ gapAmpQ0) (k : ℕ)
    (g : Encoded.Graph CqEdgeDesc) :
    (gapAmpIter hq0 hq k g).vertices + (gapAmpIter hq0 hq k g).edges.length ≤
      gapAmpSizeFactor ^ k * (g.vertices + g.edges.length) := by
  unfold gapAmpIter
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (size_gapAmpStep_le hq0 hq _).trans (Nat.mul_le_mul_left _ ih)

theorem wellFormed_gapAmpIter {q : ℝ} (hq0 : 0 < q) (hq : q ≤ gapAmpQ0) (k : ℕ)
    {g : Encoded.Graph CqEdgeDesc} (hg : g.WellFormed) :
    (gapAmpIter hq0 hq k g).WellFormed := by
  unfold gapAmpIter
  cases k with
  | zero => exact hg
  | succ k => rw [Function.iterate_succ_apply']; exact wellFormed_gapAmpStep hq0 hq _

theorem isPolyTime_gapAmpIter_clog {Input : Type} {input : Input ↪ List Bool}
    {q : ℝ} (hq0 : 0 < q) (hq : q ≤ gapAmpQ0)
    {graph : Input → Encoded.Graph CqEdgeDesc}
    (hgraph : ComputableInPolyTime graph input (Encoded.Graph.encoding encCqEdgeDesc))
    (hwf : ∀ x, (graph x).WellFormed) :
    ComputableInPolyTime
      (fun x ↦ gapAmpIter hq0 hq (Nat.clog 2 (graph x).edges.length) (graph x))
      input (Encoded.Graph.encoding encCqEdgeDesc) := by
  have hstep := isPolyTime_gapAmpStep hq0 hq
  unfold gapAmpIter
  refine ComputableInPolyTime.iterate (by fun_prop) hgraph hstep
    (Encoded.Graph.polyBounded_iterationSize_clog hgraph gapAmpSizeFactor cqDescBound)
    fun x _ hi ↦ Encoded.Graph.iterate_length_encoding_le (valid := Encoded.Graph.WellFormed)
      gapAmpSizeFactor cqDescBound
      (fun g _ ↦ wellFormed_gapAmpStep hq0 hq g)
      (fun _ h ↦ h)
      (fun _ _ edge _ ↦ length_encCqEdgeDesc_le edge.constraint)
      (fun g _ ↦ size_gapAmpStep_le hq0 hq g) (hwf x) hi

private lemma min_two_pow_le_iterate {X : Type*} (step : X → X) (val : X → ℝ)
    {α : ℝ} (hα : 0 ≤ α) (hstep : ∀ x, min α (2 * val x) ≤ val (step x)) (k : ℕ) (x : X) :
    min α (2 ^ k * val x) ≤ val (step^[k] x) := by
  induction k with
  | zero => rw [pow_zero, one_mul]; exact min_le_right _ _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine le_trans ?_ (hstep (step^[k] x))
    refine le_min (min_le_left _ _) ?_
    rcases le_total α (2 ^ k * val x) with h | h
    · have h1 : α ≤ val (step^[k] x) := min_eq_left h ▸ ih
      exact (min_le_left _ _).trans (by linarith)
    · have h1 : 2 ^ k * val x ≤ val (step^[k] x) := min_eq_right h ▸ ih
      refine (min_le_right _ _).trans ?_
      rw [pow_succ']; linarith

theorem unsatVal_gapAmpIter_eq_zero {q : ℝ} (hq0 : 0 < q) (hq : q ≤ gapAmpQ0) (k : ℕ)
    (g : Encoded.Graph CqEdgeDesc) (h0 : (g.toGraph (evalCqBool q)).unsatVal = 0) :
    ((gapAmpIter hq0 hq k g).toGraph (evalCqBool q)).unsatVal = 0 := by
  unfold gapAmpIter
  induction k with
  | zero => exact h0
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact unsatVal_gapAmpStep_eq_zero hq0 hq _ ih

private lemma alpha_le_of_inv_le {val : Encoded.Graph CqEdgeDesc → ℝ} {q : ℝ}
    (hq0 : 0 < q) (hq : q ≤ gapAmpQ0)
    (hstep : ∀ g, min gapAmpAlpha (2 * val g) ≤ val (gapAmpStep hq0 hq g))
    (g : Encoded.Graph CqEdgeDesc) (hm : 1 ≤ g.edges.length)
    (hge : 1 / (g.edges.length : ℝ) ≤ val g) :
    gapAmpAlpha ≤ val (gapAmpIter hq0 hq (Nat.clog 2 g.edges.length) g) := by
  unfold gapAmpIter
  refine le_trans ?_
    (min_two_pow_le_iterate (gapAmpStep hq0 hq) val gapAmpAlpha_pos.le
      hstep (Nat.clog 2 g.edges.length) g)
  refine le_min le_rfl (gapAmpAlpha_le_one.trans ?_)
  have hpow : (g.edges.length : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 g.edges.length := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) g.edges.length
  have hm_pos : (0 : ℝ) < g.edges.length := by exact_mod_cast hm
  calc (1 : ℝ) = (g.edges.length : ℝ) * (1 / (g.edges.length : ℝ)) := by field_simp [hm_pos.ne']
    _ ≤ (2 : ℝ) ^ Nat.clog 2 g.edges.length * val g :=
        mul_le_mul hpow hge (by positivity) (by positivity)

/-! ### Polynomial-Time Translations `ETRCqInstance ↔ Encoded.Graph CqEdgeDesc` -/

private def fallbackUnsatGraph : Encoded.Graph CqEdgeDesc :=
  ⟨1, [⟨0, 0, (.add3, fun _ ↦ 0)⟩]⟩

private def atomGadgetEdges (nVars idx : ℕ) (a : CqAtom) : List (Encoded.Edge CqEdgeDesc) :=
  let gv := nVars + idx
  [⟨gv, a.x, (.eqxy, ![0, 4, 0, 0])⟩,
   ⟨gv, a.y, (.eqxy, ![1, 4, 0, 0])⟩,
   ⟨gv, a.z, (.eqxy, ![2, 4, 0, 0])⟩,
   ⟨gv, a.w, (.eqxy, ![3, 4, 0, 0])⟩,
   ⟨gv, gv, (a.op, ![0, 1, 2, 3])⟩]

private def defaultCqAtom : CqAtom := ⟨.triv, 0, 0, 0, 0⟩

/-- Encode an `ETRCqInstance` as a well-formed `Encoded.Graph CqEdgeDesc` (mapping ill-formed
instances to a fixed 1-edge unsatisfiable graph). -/
def etrCqToGraph (φ : ETRCqInstance) : Encoded.Graph CqEdgeDesc :=
  if φ.isWellFormed then
    ⟨φ.vars + φ.constraints.length,
     (List.range φ.constraints.length).flatMap fun idx ↦
       atomGadgetEdges φ.vars idx (φ.constraints.getD idx defaultCqAtom)⟩
  else fallbackUnsatGraph

private lemma isPolyTime_list5 {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f1 f2 f3 f4 f5 : α → β}
    (h1 : ComputableInPolyTime f1 encA encB) (h2 : ComputableInPolyTime f2 encA encB)
    (h3 : ComputableInPolyTime f3 encA encB) (h4 : ComputableInPolyTime f4 encA encB)
    (h5 : ComputableInPolyTime f5 encA encB) :
    ComputableInPolyTime (fun x ↦ [f1 x, f2 x, f3 x, f4 x, f5 x]) encA (encList encB) :=
  let c := cons encB
  c.comp (h1.prod (c.comp (h2.prod (c.comp (h3.prod (c.comp (h4.prod
    (c.comp (h5.prod (const []))))))))))

theorem isPolyTime_etrCqToGraph :
    ComputableInPolyTime etrCqToGraph encETRCqInstance (Encoded.Graph.encoding encCqEdgeDesc) := by
  have hAnd : ComputableInPolyTime (fun q : Bool × Bool ↦ q.1 && q.2)
      (encPair encBool encBool) encBool := .of_finite _
  have hwf : ComputableInPolyTime ETRCqInstance.isWellFormed encETRCqInstance encBool := by
    have hall : ComputableInPolyTime
        (fun p : ETRCqInstance × CqAtom ↦ p.2.isWellFormed p.1.vars)
        (encPair encETRCqInstance encCqAtom) encBool := by
      have h1 := unary_lt' (isPolyTime_CqAtom_x (snd _ _)) (isPolyTime_ETRCqInstance_vars (fst _ _))
      have h2 := unary_lt' (isPolyTime_CqAtom_y (snd _ _)) (isPolyTime_ETRCqInstance_vars (fst _ _))
      have h3 := unary_lt' (isPolyTime_CqAtom_z (snd _ _)) (isPolyTime_ETRCqInstance_vars (fst _ _))
      have h4 := unary_lt' (isPolyTime_CqAtom_w (snd _ _)) (isPolyTime_ETRCqInstance_vars (fst _ _))
      refine (hAnd.comp (h1.prod (hAnd.comp (h2.prod (hAnd.comp (h3.prod h4)))))).of_enc_eq
        fun p ↦ by rw [CqAtom.isWellFormed_eq_decide]; rfl
    exact (allWithInput (isPolyTime_ETRCqInstance_constraints .id') hall).of_enc_eq
      fun φ ↦ by rw [ETRCqInstance.isWellFormed_eq_all]
  have hgood : ComputableInPolyTime
      (fun φ : ETRCqInstance ↦
        Encoded.Graph.mk (φ.vars + φ.constraints.length)
          ((List.range φ.constraints.length).flatMap fun idx ↦
            atomGadgetEdges φ.vars idx (φ.constraints.getD idx defaultCqAtom)))
      encETRCqInstance (Encoded.Graph.encoding encCqEdgeDesc) := by
    let encIn := encPair encETRCqInstance encUnary
    have ha : ComputableInPolyTime
        (fun p : ETRCqInstance × ℕ ↦ p.1.constraints.getD p.2 defaultCqAtom)
        encIn encCqAtom :=
      (listGetD (encA := encCqAtom) defaultCqAtom).comp
        ((isPolyTime_ETRCqInstance_constraints (fst _ _)).prod (snd _ _))
    have hgv : ComputableInPolyTime (fun p : ETRCqInstance × ℕ ↦ p.1.vars + p.2)
        encIn encUnary :=
      unary_add.comp ((isPolyTime_ETRCqInstance_vars (fst _ _)).prod (snd _ _))
    have hopDesc : ComputableInPolyTime
        (fun op : CqOp ↦ ((op, ![0, 1, 2, 3]) : CqEdgeDesc)) encCqOp encCqEdgeDesc := .of_finite _
    have he1 := Edge.isPolyTime_mk hgv (isPolyTime_CqAtom_x ha)
      (const (.eqxy, ![0, 4, 0, 0]) : ComputableInPolyTime _ encIn encCqEdgeDesc)
    have he2 := Edge.isPolyTime_mk hgv (isPolyTime_CqAtom_y ha)
      (const (.eqxy, ![1, 4, 0, 0]) : ComputableInPolyTime _ encIn encCqEdgeDesc)
    have he3 := Edge.isPolyTime_mk hgv (isPolyTime_CqAtom_z ha)
      (const (.eqxy, ![2, 4, 0, 0]) : ComputableInPolyTime _ encIn encCqEdgeDesc)
    have he4 := Edge.isPolyTime_mk hgv (isPolyTime_CqAtom_w ha)
      (const (.eqxy, ![3, 4, 0, 0]) : ComputableInPolyTime _ encIn encCqEdgeDesc)
    have he5 := Edge.isPolyTime_mk hgv hgv (hopDesc.comp (isPolyTime_CqAtom_op ha))
    have hcons5 : ComputableInPolyTime
        (fun p : ETRCqInstance × ℕ ↦
          atomGadgetEdges p.1.vars p.2 (p.1.constraints.getD p.2 defaultCqAtom))
        encIn (encList (Edge.encoding encCqEdgeDesc)) :=
      isPolyTime_list5 he1 he2 he3 he4 he5
    have hrange : ComputableInPolyTime
        (fun φ : ETRCqInstance ↦ List.range φ.constraints.length)
        encETRCqInstance (encList encUnary) := by fun_prop
    have hv : ComputableInPolyTime (fun φ : ETRCqInstance ↦ φ.vars + φ.constraints.length)
        encETRCqInstance encUnary := by fun_prop
    exact Encoded.Graph.isPolyTime_mk hv (flatMapWithInput hrange hcons5)
  exact ite hwf hgood (const fallbackUnsatGraph)

theorem wellFormed_etrCqToGraph (φ : ETRCqInstance) : (etrCqToGraph φ).WellFormed := by
  unfold etrCqToGraph
  by_cases hwf : φ.isWellFormed = true
  · rw [ite_eq_left hwf]
    have hφ : φ.WellFormed := φ.isWellFormed_eq_true.mp hwf
    intro e he
    rcases List.mem_flatMap.mp he with ⟨idx, hidx, he5⟩
    have hlt : idx < φ.constraints.length := List.mem_range.mp hidx
    have ha_mem : φ.constraints.getD idx defaultCqAtom ∈ φ.constraints := by simp [hlt]
    rcases hφ _ ha_mem with ⟨hx, hy, hz, hw⟩
    simp only [atomGadgetEdges, List.mem_cons, List.not_mem_nil, or_false] at he5
    rcases he5 with rfl | rfl | rfl | rfl | rfl <;> (dsimp; omega)
  · rw [ite_eq_right hwf]
    intro e he; simp only [fallbackUnsatGraph, List.mem_singleton] at he; subst he; decide

private lemma etrCqToGraph_sizes_of_wf {φ : ETRCqInstance} (hφ : φ.WellFormed) :
    (etrCqToGraph φ).vertices = φ.vars + φ.constraints.length ∧
    (etrCqToGraph φ).edges.length = 5 * φ.constraints.length := by
  have hb : φ.isWellFormed = true := φ.isWellFormed_eq_true.mpr hφ
  simp only [etrCqToGraph, hb, ↓reduceIte, true_and, List.length_flatMap, atomGadgetEdges]
  simp [List.map_const', Nat.mul_comm]

private lemma atom_satisfiedBy_iff_eval4 (q : ℝ) (σ : ℕ → ℝ) (a : CqAtom) (v : Fin 4 → RealBox)
    (h0 : (v 0).1 = σ a.x) (h1 : (v 1).1 = σ a.y) (h2 : (v 2).1 = σ a.z) (h3 : (v 3).1 = σ a.w) :
    a.op.eval4 q v ↔ a.SatisfiedBy q σ := by
  rw [CqAtom.satisfiedBy_iff]
  cases a.op <;> simp [CqOp.eval4_iff, h0, h1, h2, h3]

private lemma appendTwo_id4 (v : Fin 4 → RealBox) :
    (fun j : Fin 4 ↦ appendTwo v v (![0, 1, 2, 3] j)) = v := by
  funext j; fin_cases j <;> rfl

private lemma satisfiable_etrCqToGraph_iff (q : ℝ) (φ : ETRCqInstance) :
    ((etrCqToGraph φ).toGraph (evalCqBool q)).Satisfiable ↔ φ ∈ ETRCq q := by
  by_cases hφ : φ.WellFormed
  · have hb : φ.isWellFormed = true := φ.isWellFormed_eq_true.mpr hφ
    have hmem_edge (e : Encoded.Edge CqEdgeDesc) :
        e ∈ (etrCqToGraph φ).edges ↔
          ∃ (idx : ℕ) (h : idx < φ.constraints.length),
            e ∈ atomGadgetEdges φ.vars idx φ.constraints[idx] := by
      simp only [etrCqToGraph, hb, ↓reduceIte, List.mem_flatMap, List.mem_range]
      exact ⟨fun ⟨idx, h, hm⟩ ↦ ⟨idx, h, by simpa [h] using hm⟩,
        fun ⟨idx, h, hm⟩ ↦ ⟨idx, h, by simpa [h] using hm⟩⟩
    refine ⟨fun ⟨B, hB⟩ ↦ ⟨hφ, fun u ↦ (B u 0).1, fun u ↦ (B u 0).2, fun a ha ↦ ?_⟩,
      fun ⟨_, σ, hσ, hsat⟩ ↦ ?_⟩
    · obtain ⟨idx, hlt, rfl⟩ := List.getElem_of_mem ha
      have hedge (e : Encoded.Edge CqEdgeDesc)
          (hm : e ∈ atomGadgetEdges φ.vars idx φ.constraints[idx]) :
          evalCqDesc q e.constraint (B e.src) (B e.dst) := by
        obtain ⟨k, hk, hek⟩ := List.getElem_of_mem ((hmem_edge e).mpr ⟨idx, hlt, hm⟩)
        have hs := hB ⟨k, hk⟩
        simp only [ConstraintGraph.Satisfies, Encoded.Graph.toGraph, evalCqBool_eq_true,
          List.get_eq_getElem, hek] at hs
        exact hs
      have h0 : (B (φ.vars + idx) 0).1 = (B φ.constraints[idx].x 0).1 :=
        hedge ⟨φ.vars + idx, φ.constraints[idx].x, (.eqxy, ![0, 4, 0, 0])⟩
          (by simp [atomGadgetEdges])
      have h1 : (B (φ.vars + idx) 1).1 = (B φ.constraints[idx].y 0).1 :=
        hedge ⟨φ.vars + idx, φ.constraints[idx].y, (.eqxy, ![1, 4, 0, 0])⟩
          (by simp [atomGadgetEdges])
      have h2 : (B (φ.vars + idx) 2).1 = (B φ.constraints[idx].z 0).1 :=
        hedge ⟨φ.vars + idx, φ.constraints[idx].z, (.eqxy, ![2, 4, 0, 0])⟩
          (by simp [atomGadgetEdges])
      have h3 : (B (φ.vars + idx) 3).1 = (B φ.constraints[idx].w 0).1 :=
        hedge ⟨φ.vars + idx, φ.constraints[idx].w, (.eqxy, ![3, 4, 0, 0])⟩
          (by simp [atomGadgetEdges])
      have h4 : φ.constraints[idx].op.eval4 q (B (φ.vars + idx)) := by
        have h := hedge ⟨φ.vars + idx, φ.vars + idx, (φ.constraints[idx].op, ![0, 1, 2, 3])⟩
          (by simp [atomGadgetEdges])
        simp only [evalCqDesc_iff] at h
        rwa [appendTwo_id4] at h
      exact (atom_satisfiedBy_iff_eval4 q _ _ _ h0 h1 h2 h3).mp h4
    · let B : ℕ → Fin 4 → RealBox := fun v j ↦
        if v < φ.vars then ⟨σ v, hσ v⟩
        else if hlt : v - φ.vars < φ.constraints.length then
          let a := φ.constraints[v - φ.vars]
          ![⟨σ a.x, hσ a.x⟩, ⟨σ a.y, hσ a.y⟩, ⟨σ a.z, hσ a.z⟩, ⟨σ a.w, hσ a.w⟩] j
        else oneRealBox
      refine ⟨B, fun i ↦ ?_⟩
      simp only [ConstraintGraph.Satisfies, Encoded.Graph.toGraph, evalCqBool_eq_true]
      obtain ⟨idx, hlt, hm⟩ := (hmem_edge ((etrCqToGraph φ).edges.get i)).mp (List.get_mem _ _)
      set a := φ.constraints[idx]
      rcases hφ a (List.getElem_mem hlt) with ⟨hx, hy, hz, hw⟩
      have hBvar {u : ℕ} (hu : u < φ.vars) (j : Fin 4) : (B u j).1 = σ u := by
        simp [B, hu]
      have hBgv : B (φ.vars + idx) =
          ![⟨σ a.x, hσ a.x⟩, ⟨σ a.y, hσ a.y⟩, ⟨σ a.z, hσ a.z⟩, ⟨σ a.w, hσ a.w⟩] := by
        funext j; dsimp only [B]
        have hn : ¬ φ.vars + idx < φ.vars := by omega
        have hsub : φ.vars + idx - φ.vars = idx := by omega
        rw [ite_eq_right hn, dite_eq_left (hsub.symm ▸ hlt)]
        simp [hsub, a]
      simp only [atomGadgetEdges, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with heq | heq | heq | heq | heq <;> rw [heq]
      · simp [evalCqDesc_iff, CqOp.eval4_iff, hBgv, hBvar hx, appendTwo_eq_dite]
      · simp [evalCqDesc_iff, CqOp.eval4_iff, hBgv, hBvar hy, appendTwo_eq_dite]
      · simp [evalCqDesc_iff, CqOp.eval4_iff, hBgv, hBvar hz, appendTwo_eq_dite]
      · simp [evalCqDesc_iff, CqOp.eval4_iff, hBgv, hBvar hw, appendTwo_eq_dite]
      · simp only [evalCqDesc_iff]; rw [appendTwo_id4]
        refine (atom_satisfiedBy_iff_eval4 q σ a (B (φ.vars + idx)) ?_ ?_ ?_ ?_).mpr
          (hsat a (List.getElem_mem hlt)) <;> simp [hBgv]
  · have hb : φ.isWellFormed = false :=
      Bool.eq_false_iff.mpr fun h ↦ hφ (φ.isWellFormed_eq_true.mp h)
    refine ⟨fun ⟨B, hB⟩ ↦ ?_, fun h ↦ absurd h.1 hφ⟩
    have h0 := hB ⟨0, by simp [etrCqToGraph, hb, fallbackUnsatGraph]⟩
    simp only [etrCqToGraph, hb, Bool.false_eq_true, ↓reduceIte, fallbackUnsatGraph,
      ConstraintGraph.Satisfies, Encoded.Graph.toGraph, evalCqBool_eq_true, evalCqDesc_iff,
      CqOp.eval4_iff, List.get_eq_getElem, List.getElem_cons_zero] at h0
    have h0' : (B 0 0).1 + (B 0 0).1 = (B 0 0).1 := h0
    linarith [(B 0 0).pos]

private lemma inv_le_unsatValDeg_etrCqToGraph (d : ℕ) (q : ℝ) {φ : ETRCqInstance}
    (hφ : φ.WellFormed) (hpos : 0 < φ.unsatValDeg d q) :
    1 ≤ (etrCqToGraph φ).edges.length ∧
      1 / ((etrCqToGraph φ).edges.length : ℝ) ≤
        unsatValRestricted ((etrCqToGraph φ).toGraph (evalCqBool q)) (RealBoxAlg4 d) := by
  have hb : φ.isWellFormed = true := φ.isWellFormed_eq_true.mpr hφ
  have hne : φ.constraints ≠ [] := fun hemp ↦ by
    have hle := φ.unsatValDeg_le d q (σ := fun _ ↦ 1) isBoxAssignment_const_one
      (fun _ ↦ (algebraicSubfield d).one_mem)
    simp only [ETRCqInstance.satFrac_eq_ite, hemp, List.isEmpty_nil, ↓reduceIte, sub_self] at hle
    linarith
  have hm1 : 1 ≤ (etrCqToGraph φ).edges.length := by
    rw [(etrCqToGraph_sizes_of_wf hφ).2]
    have := List.length_pos_of_ne_nil hne; omega
  refine ⟨hm1, ?_⟩
  obtain ⟨B, hB, heq⟩ := exists_unsatFrac_eq_unsatValRestricted
    ((etrCqToGraph φ).toGraph (evalCqBool q)) (RealBoxAlg4_nonempty d)
  rw [← heq]
  have hnot_all : ¬ ∀ i : Fin (etrCqToGraph φ).edges.length,
      ((etrCqToGraph φ).toGraph (evalCqBool q)).Satisfies B i := fun hall ↦ by
    let σ : ℕ → ℝ := fun u ↦ (B u 0).1
    have hbox : IsBoxAssignment σ := fun u ↦ (B u 0).2
    have halg : ∀ u, σ u ∈ algebraicSubfield d := fun u ↦ hB u 0
    have hsat : ∀ a ∈ φ.constraints, a.SatisfiedBy q σ := by
      intro a ha
      obtain ⟨idx, hlt, rfl⟩ := List.getElem_of_mem ha
      have hedge (e : Encoded.Edge CqEdgeDesc)
          (hm : e ∈ atomGadgetEdges φ.vars idx φ.constraints[idx]) :
          evalCqDesc q e.constraint (B e.src) (B e.dst) := by
        have hme : e ∈ (etrCqToGraph φ).edges := by
          simp only [etrCqToGraph, hb, ↓reduceIte, List.mem_flatMap, List.mem_range]
          exact ⟨idx, hlt, by simpa [hlt] using hm⟩
        obtain ⟨k, hk, hek⟩ := List.getElem_of_mem hme
        have hs := hall ⟨k, hk⟩
        simp only [ConstraintGraph.Satisfies, Encoded.Graph.toGraph, evalCqBool_eq_true,
          List.get_eq_getElem, hek] at hs
        exact hs
      have h0 : (B (φ.vars + idx) 0).1 = σ φ.constraints[idx].x :=
        hedge ⟨φ.vars + idx, φ.constraints[idx].x, (.eqxy, ![0, 4, 0, 0])⟩
          (by simp [atomGadgetEdges])
      have h1 : (B (φ.vars + idx) 1).1 = σ φ.constraints[idx].y :=
        hedge ⟨φ.vars + idx, φ.constraints[idx].y, (.eqxy, ![1, 4, 0, 0])⟩
          (by simp [atomGadgetEdges])
      have h2 : (B (φ.vars + idx) 2).1 = σ φ.constraints[idx].z :=
        hedge ⟨φ.vars + idx, φ.constraints[idx].z, (.eqxy, ![2, 4, 0, 0])⟩
          (by simp [atomGadgetEdges])
      have h3 : (B (φ.vars + idx) 3).1 = σ φ.constraints[idx].w :=
        hedge ⟨φ.vars + idx, φ.constraints[idx].w, (.eqxy, ![3, 4, 0, 0])⟩
          (by simp [atomGadgetEdges])
      have h4 : φ.constraints[idx].op.eval4 q (B (φ.vars + idx)) := by
        have h := hedge ⟨φ.vars + idx, φ.vars + idx, (φ.constraints[idx].op, ![0, 1, 2, 3])⟩
          (by simp [atomGadgetEdges])
        simp only [evalCqDesc_iff] at h; rwa [appendTwo_id4] at h
      exact (atom_satisfiedBy_iff_eval4 q σ _ _ h0 h1 h2 h3).mp h4
    have h1 : φ.satFrac q σ = 1 := (φ.satFrac_eq_one_iff q σ).mpr hsat
    have hle := φ.unsatValDeg_le d q hbox halg
    linarith
  push Not at hnot_all
  obtain ⟨i₀, hi₀⟩ := hnot_all
  classical
  have hcard : 1 ≤ (((etrCqToGraph φ).toGraph (evalCqBool q)).unsatEdges B).card :=
    Finset.one_le_card.mpr ⟨i₀, ConstraintGraph.mem_unsatEdges.mpr hi₀⟩
  rw [ConstraintGraph.unsatFrac, Fintype.card_fin]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)

private def edgeVarOf (u v : ℕ) (k : Fin 8) : ℕ :=
  if k.1 < 4 then 4 * u + k.1 else 4 * v + (k.1 - 4)

private def cqEdgeToAtom (e : Encoded.Edge CqEdgeDesc) : CqAtom :=
  ⟨e.constraint.1,
   edgeVarOf e.src e.dst (e.constraint.2 0),
   edgeVarOf e.src e.dst (e.constraint.2 1),
   edgeVarOf e.src e.dst (e.constraint.2 2),
   edgeVarOf e.src e.dst (e.constraint.2 3)⟩

/-- Convert an `Encoded.Graph CqEdgeDesc` into an equivalent `ETRCqInstance` with `4 · |V|`
variables and `|E|` constraints. -/
def graphToETRCq (g : Encoded.Graph CqEdgeDesc) : ETRCqInstance :=
  ⟨4 * g.vertices, g.edges.map cqEdgeToAtom⟩

theorem isPolyTime_graphToETRCq :
    ComputableInPolyTime graphToETRCq (Encoded.Graph.encoding encCqEdgeDesc) encETRCqInstance := by
  have hvar (k : Fin 8) : ComputableInPolyTime
      (fun e : Encoded.Edge CqEdgeDesc ↦ edgeVarOf e.src e.dst k)
      (Edge.encoding encCqEdgeDesc) encUnary := by
    unfold edgeVarOf; split_ifs <;> fun_prop
  have hatom : ComputableInPolyTime cqEdgeToAtom
      (Edge.encoding encCqEdgeDesc) encCqAtom :=
    ((Edge.isPolyTime_constraint .id').finite_cases fun c ↦
      show ComputableInPolyTime
        (fun e : Encoded.Edge CqEdgeDesc ↦ CqAtom.mk c.1
          (edgeVarOf e.src e.dst (c.2 0)) (edgeVarOf e.src e.dst (c.2 1))
          (edgeVarOf e.src e.dst (c.2 2)) (edgeVarOf e.src e.dst (c.2 3)))
        (Edge.encoding encCqEdgeDesc) encCqAtom from
      isPolyTime_CqAtom_mk (const c.1) (hvar (c.2 0)) (hvar (c.2 1))
        (hvar (c.2 2)) (hvar (c.2 3))).of_enc_eq fun _ ↦ rfl
  exact isPolyTime_ETRCqInstance_mk (by fun_prop)
    ((ComputableInPolyTime.map hatom).comp (Encoded.Graph.isPolyTime_edges .id'))

theorem wellFormed_graphToETRCq {g : Encoded.Graph CqEdgeDesc} (hg : g.WellFormed) :
    (graphToETRCq g).WellFormed := by
  have hlt (u v V : ℕ) (hu : u < V) (hv : v < V) (k : Fin 8) : edgeVarOf u v k < 4 * V := by
    unfold edgeVarOf; have := k.2; split_ifs <;> omega
  intro a ha
  rcases List.mem_map.mp ha with ⟨e, he, rfl⟩
  rcases hg e he with ⟨hs, hd⟩
  exact ⟨hlt _ _ _ hs hd _, hlt _ _ _ hs hd _, hlt _ _ _ hs hd _, hlt _ _ _ hs hd _⟩

private lemma countP_ofFn_eq_card {α : Type*} :
    ∀ {n : ℕ} (f : Fin n → α) (P : α → Bool),
      (List.ofFn f).countP P = (Finset.univ.filter fun i : Fin n ↦ P (f i) = true).card
  | 0, _, _ => by simp
  | _ + 1, f, P => by
    rw [List.ofFn_succ, List.countP_cons, countP_ofFn_eq_card (fun j ↦ f j.succ) P,
      Fin.card_filter_univ_succ']
    by_cases h : P (f 0) = true <;> simp [h, Nat.add_comm]

private lemma satFrac_graphToETRCq (q : ℝ) (g : Encoded.Graph CqEdgeDesc)
    (σ : ℕ → ℝ) (hσ : IsBoxAssignment σ) :
    1 - (graphToETRCq g).satFrac q σ =
      (g.toGraph (evalCqBool q)).unsatFrac (fun u j ↦ ⟨σ (4 * u + j.1), hσ _⟩) := by
  classical
  let B : ℕ → Fin 4 → RealBox := fun u j ↦ ⟨σ (4 * u + j.1), hσ _⟩
  have hval (u v : ℕ) (k : Fin 8) :
      (appendTwo (B u) (B v) k).1 = σ (edgeVarOf u v k) := by
    rw [appendTwo_eq_dite]; unfold edgeVarOf; split_ifs <;> rfl
  have hedge_iff (e : Encoded.Edge CqEdgeDesc) :
      (cqEdgeToAtom e).SatisfiedBy q σ ↔ evalCqDesc q e.constraint (B e.src) (B e.dst) :=
    (atom_satisfiedBy_iff_eval4 q σ (cqEdgeToAtom e)
      (fun j ↦ appendTwo (B e.src) (B e.dst) (e.constraint.2 j))
      (hval _ _ _) (hval _ _ _) (hval _ _ _) (hval _ _ _)).symm
  by_cases hnil : g.edges = []
  · simp [graphToETRCq, ETRCqInstance.satFrac_eq_ite, ConstraintGraph.unsatFrac, hnil]
  · have hm_pos : (0 : ℝ) < g.edges.length :=
      Nat.cast_pos.mpr (List.length_pos_of_ne_nil hnil)
    have hcnt : countList (CqAtom.SatisfiedBy q σ) (g.edges.map cqEdgeToAtom) =
        (Finset.univ.filter fun i : Fin g.edges.length ↦
          (g.toGraph (evalCqBool q)).Satisfies B i).card := by
      rw [countList_eq_countP, List.countP_map]
      have h1 : g.edges.countP ((fun x ↦ decide (CqAtom.SatisfiedBy q σ x)) ∘ cqEdgeToAtom) =
          g.edges.countP (fun e ↦ decide (evalCqDesc q e.constraint (B e.src) (B e.dst))) :=
        List.countP_congr fun e _ ↦ by simp [Function.comp, hedge_iff e]
      rw [h1]
      conv_lhs => rw [← List.ofFn_get g.edges]
      rw [countP_ofFn_eq_card]
      congr 1; ext i
      simp [ConstraintGraph.Satisfies, Encoded.Graph.toGraph, evalCqBool_eq_true]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin g.edges.length)))
      (p := fun i ↦ (g.toGraph (evalCqBool q)).Satisfies B i)
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    have hunsat : (((g.toGraph (evalCqBool q)).unsatEdges B).card : ℝ) +
        (countList (CqAtom.SatisfiedBy q σ) (g.edges.map cqEdgeToAtom) : ℝ) =
        (g.edges.length : ℝ) := by
      rw [hcnt]
      have heq_s : (g.toGraph (evalCqBool q)).unsatEdges B =
          Finset.univ.filter fun i ↦ ¬ (g.toGraph (evalCqBool q)).Satisfies B i := by
        ext i; simp [ConstraintGraph.mem_unsatEdges]
      rw [heq_s, add_comm]; exact_mod_cast hpart
    have hne : (g.edges.map cqEdgeToAtom).isEmpty = false := by
      rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff]; simp [hnil]
    simp only [ETRCqInstance.satFrac_eq_ite, graphToETRCq, hne, Bool.false_eq_true, ↓reduceIte,
      ConstraintGraph.unsatFrac, Fintype.card_fin, List.length_map]
    field_simp [hm_pos.ne']
    linarith

private lemma unsatVal_graphToETRCq (q : ℝ) (g : Encoded.Graph CqEdgeDesc) :
    (graphToETRCq g).unsatVal q = (g.toGraph (evalCqBool q)).unsatVal := by
  classical
  have : Nonempty (Fin 4 → RealBox) := ⟨fun _ ↦ oneRealBox⟩
  apply le_antisymm
  · obtain ⟨B, hB⟩ := (g.toGraph (evalCqBool q)).exists_unsatFrac_eq_unsatVal
    let σ : ℕ → ℝ := fun t ↦ (B (t / 4) ⟨t % 4, Nat.mod_lt _ (by decide)⟩).1
    have hσ : IsBoxAssignment σ := fun t ↦ (B _ _).2
    have hB_eq : (fun u (j : Fin 4) ↦ (⟨σ (4 * u + j.1), hσ _⟩ : RealBox)) = B :=
      funext fun u ↦ funext fun j ↦ Subtype.ext (by
        dsimp [σ]
        have hd : (4 * u + j.1) / 4 = u := by have := j.2; omega
        have hm : (4 * u + j.1) % 4 = j.1 := by have := j.2; omega
        simp [hd, hm])
    have hs := satFrac_graphToETRCq q g σ hσ
    rw [hB_eq, hB] at hs
    have hle := (graphToETRCq g).le_optSat_of_isBoxAssignment q hσ
    rw [ETRCqInstance.unsatVal_eq_one_sub]; linarith
  · obtain ⟨σ, hσ, hopt⟩ := (graphToETRCq g).exists_satFrac_eq_optSat q
    have hs := satFrac_graphToETRCq q g σ hσ
    have hle := (g.toGraph (evalCqBool q)).unsatVal_le (fun u j ↦ ⟨σ (4 * u + j.1), hσ _⟩)
    rw [ETRCqInstance.unsatVal_eq_one_sub, ← hopt]; linarith

private lemma unsatValDeg_graphToETRCq (d : ℕ) (q : ℝ) (g : Encoded.Graph CqEdgeDesc) :
    (graphToETRCq g).unsatValDeg d q =
      unsatValRestricted (g.toGraph (evalCqBool q)) (RealBoxAlg4 d) := by
  apply le_antisymm
  · obtain ⟨B, hB, heq⟩ := exists_unsatFrac_eq_unsatValRestricted
      (g.toGraph (evalCqBool q)) (RealBoxAlg4_nonempty d)
    let σ : ℕ → ℝ := fun t ↦ (B (t / 4) ⟨t % 4, Nat.mod_lt _ (by decide)⟩).1
    have hσ : IsBoxAssignment σ := fun t ↦ (B _ _).2
    have halg : ∀ t, σ t ∈ algebraicSubfield d := fun t ↦ hB _ _
    have hB_eq : (fun u (j : Fin 4) ↦ (⟨σ (4 * u + j.1), hσ _⟩ : RealBox)) = B :=
      funext fun u ↦ funext fun j ↦ Subtype.ext (by
        dsimp [σ]
        have hd : (4 * u + j.1) / 4 = u := by have := j.2; omega
        have hm : (4 * u + j.1) % 4 = j.1 := by have := j.2; omega
        simp [hd, hm])
    have hs := satFrac_graphToETRCq q g σ hσ
    rw [hB_eq, heq] at hs
    exact ((graphToETRCq g).unsatValDeg_le d q hσ halg).trans_eq hs
  · obtain ⟨σ, ⟨hσ, halg⟩, heq⟩ := (graphToETRCq g).exists_unsatValDeg d q
    rw [← heq, satFrac_graphToETRCq q g σ hσ]
    exact unsatValRestricted_le _ fun u j ↦ halg _

/-! ### Theorem 10 (`thm:etrq`): Inapproximability of `MAX-ETR-C(q)` -/

/-- Polynomial-time gap-amplifying reduction from `ETR-C(q)` to
`Gap-MAX-ETR-C(q)_{1 - gapAmpAlpha}^1` (`main.tex`, **Theorem 10 / `thm:etrq`**). -/
noncomputable def etrCqGapReduce {q : ℝ} (hq0 : 0 < q) (hq : q ≤ gapAmpQ0)
    (φ : ETRCqInstance) : ETRCqInstance :=
  let g₀ := etrCqToGraph φ
  graphToETRCq (gapAmpIter hq0 hq (Nat.clog 2 g₀.edges.length) g₀)

theorem isPolyTime_etrCqGapReduce {q : ℝ} (hq0 : 0 < q) (hq : q ≤ gapAmpQ0) :
    ComputableInPolyTime (etrCqGapReduce hq0 hq) encETRCqInstance encETRCqInstance :=
  isPolyTime_graphToETRCq.comp
    (isPolyTime_gapAmpIter_clog hq0 hq isPolyTime_etrCqToGraph wellFormed_etrCqToGraph)

theorem wellFormed_etrCqGapReduce {q : ℝ} (hq0 : 0 < q) (hq : q ≤ gapAmpQ0)
    (φ : ETRCqInstance) : (etrCqGapReduce hq0 hq φ).WellFormed :=
  wellFormed_graphToETRCq (wellFormed_gapAmpIter hq0 hq _ (wellFormed_etrCqToGraph φ))

theorem etrCqGapReduce_yes {q : ℝ} (hq0 : 0 < q) (hq : q ≤ gapAmpQ0)
    {φ : ETRCqInstance} (hφ : φ ∈ ETRCq q) :
    etrCqGapReduce hq0 hq φ ∈ (GapMaxETRCq q (1 - gapAmpAlpha) 1).yes := by
  have : Nonempty (Fin 4 → RealBox) := ⟨fun _ ↦ oneRealBox⟩
  refine ⟨?_, wellFormed_etrCqGapReduce hq0 hq φ⟩
  have hsat : ((etrCqToGraph φ).toGraph (evalCqBool q)).Satisfiable :=
    (satisfiable_etrCqToGraph_iff q φ).mpr hφ
  have h0 := unsatVal_gapAmpIter_eq_zero hq0 hq
    (Nat.clog 2 (etrCqToGraph φ).edges.length) (etrCqToGraph φ)
    ((ConstraintGraph.unsatVal_eq_zero_iff _).mpr hsat)
  have hu : (etrCqGapReduce hq0 hq φ).unsatVal q = 0 :=
    (unsatVal_graphToETRCq q _).trans h0
  rw [ETRCqInstance.unsatVal_eq_one_sub] at hu
  change 1 ≤ (etrCqGapReduce hq0 hq φ).optSat q
  linarith

theorem etrCqGapReduce_no {q : ℝ} (hq0 : 0 < q) (hq : q ≤ gapAmpQ0)
    {φ : ETRCqInstance} (hφ : φ ∉ ETRCq q) :
    etrCqGapReduce hq0 hq φ ∈ (GapMaxETRCq q (1 - gapAmpAlpha) 1).no := by
  have : Nonempty (Fin 4 → RealBox) := ⟨fun _ ↦ oneRealBox⟩
  rw [mem_no_GapMaxETRCq_of_lt (by linarith [gapAmpAlpha_pos])]
  refine ⟨?_, wellFormed_etrCqGapReduce hq0 hq φ⟩
  set g₀ := etrCqToGraph φ
  have hunsat : ¬ (g₀.toGraph (evalCqBool q)).Satisfiable :=
    fun hs ↦ hφ ((satisfiable_etrCqToGraph_iff q φ).mp hs)
  have hm1 : 1 ≤ g₀.edges.length := Nat.pos_of_ne_zero fun h0 ↦
    hunsat ⟨fun _ _ ↦ oneRealBox, fun i ↦ Fin.elim0 (h0 ▸ i)⟩
  have hge : 1 / (g₀.edges.length : ℝ) ≤ (g₀.toGraph (evalCqBool q)).unsatVal := by
    classical
    obtain ⟨B, hB⟩ := (g₀.toGraph (evalCqBool q)).exists_unsatFrac_eq_unsatVal
    rw [← hB, ConstraintGraph.unsatFrac, Fintype.card_fin]
    have hne : ¬ ∀ i, (g₀.toGraph (evalCqBool q)).Satisfies B i := fun ha ↦ hunsat ⟨B, ha⟩
    push Not at hne; obtain ⟨i₀, hi₀⟩ := hne
    have hc : 1 ≤ ((g₀.toGraph (evalCqBool q)).unsatEdges B).card :=
      Finset.one_le_card.mpr ⟨i₀, ConstraintGraph.mem_unsatEdges.mpr hi₀⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)
  have hamp := alpha_le_of_inv_le hq0 hq (min_le_unsatVal_gapAmpStep hq0 hq) g₀ hm1 hge
  have hu : gapAmpAlpha ≤ (etrCqGapReduce hq0 hq φ).unsatVal q := by
    simpa only [etrCqGapReduce, unsatVal_graphToETRCq] using hamp
  rw [ETRCqInstance.unsatVal_eq_one_sub] at hu
  linarith

/-- Explicit constant-gap polynomial-time reduction of **Theorem 10 (`thm:etrq`)**: for every
`0 < q ≤ gapAmpQ0`, `ETR-C(q)` reduces in polynomial time to
`Gap-MAX-ETR-C(q)_{1 - gapAmpAlpha}^1`. -/
theorem gap_max_etr_cq_explicit {q : ℝ} (hq0 : 0 < q) (hq : q ≤ gapAmpQ0) :
    Cslib.Complexity.PromiseProblem.PolyTimeReducible encETRCqInstance encETRCqInstance
      (Cslib.Complexity.PromiseProblem.ofSet (ETRCq q)) (GapMaxETRCq q (1 - gapAmpAlpha) 1) :=
  ⟨etrCqGapReduce hq0 hq, isPolyTime_etrCqGapReduce hq0 hq,
    fun _ h ↦ etrCqGapReduce_yes hq0 hq h,
    fun _ h ↦ etrCqGapReduce_no hq0 hq h⟩

/-- **Theorem 10 (`thm:etrq`, `main.tex` L464–474)**: for sufficiently small `q > 0`, there is some
`0 ≤ c < 1` (`c = 1 - gapAmpAlpha`) such that `ETR-C(q)` polynomial-time reduces to
`Gap-MAX-ETR-C(q)_c^1`. -/
theorem gap_max_etr_cq :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      ∀ {q : ℝ}, 0 < q → q ≤ q₀ →
        Cslib.Complexity.PromiseProblem.PolyTimeReducible encETRCqInstance encETRCqInstance
          (Cslib.Complexity.PromiseProblem.ofSet (ETRCq q)) (GapMaxETRCq q c 1) :=
  ⟨gapAmpQ0, gapAmpQ0_pos, 1 - gapAmpAlpha,
    by linarith [gapAmpAlpha_le_one], by linarith [gapAmpAlpha_pos],
    fun hq0 hq ↦ gap_max_etr_cq_explicit hq0 hq⟩

/-- Algebraic-degree soundness amplification (for **Theorem 3 / `thm:solutioncomplexity`**,
`main.tex` L1107–1125): if `φ` is well-formed, `q ∈ A(d)`, and `UNSAT_d(φ) > 0`, then
`UNSAT_d(etrCqGapReduce φ) ≥ gapAmpAlpha`. -/
theorem etrCqGapReduce_unsatValDeg (d : ℕ) {q : ℝ} (hq0 : 0 < q) (hq : q ≤ gapAmpQ0)
    (hq_alg : q ∈ algebraicSubfield d) {φ : ETRCqInstance} (hφ : φ.WellFormed)
    (hpos : 0 < φ.unsatValDeg d q) :
    gapAmpAlpha ≤ (etrCqGapReduce hq0 hq φ).unsatValDeg d q := by
  rcases inv_le_unsatValDeg_etrCqToGraph d q hφ hpos with ⟨hm1, hge⟩
  simpa only [etrCqGapReduce, unsatValDeg_graphToETRCq] using
    alpha_le_of_inv_le hq0 hq (min_le_unsatValDeg_gapAmpStep d hq0 hq hq_alg)
      (etrCqToGraph φ) hm1 hge

/-- Explicit polynomial size bound on `(etrCqGapReduce hq0 hq φ).vars` and `.constraints.length`
uniform across all `0 < q ≤ gapAmpQ0` (used to choose the degree exponent in Theorem 3). -/
theorem etrCqGapReduce_size_poly :
    ∃ C_amp E_amp : ℕ, 1 ≤ C_amp ∧ 1 ≤ E_amp ∧
      ∀ {q : ℝ} (hq0 : 0 < q) (hq : q ≤ gapAmpQ0) (φ : ETRCqInstance), φ.WellFormed →
        (etrCqGapReduce hq0 hq φ).vars + (etrCqGapReduce hq0 hq φ).constraints.length ≤
          C_amp * (φ.vars + φ.constraints.length + 1) ^ E_amp := by
  let F := gapAmpSizeFactor
  have hF1 : 1 ≤ F := gapAmpSizeFactor_pos
  let e := Nat.clog 2 F
  have hFe : F ≤ 2 ^ e := Nat.le_pow_clog (by decide : 1 < 2) F
  have h6e : 1 ≤ 6 ^ e := Nat.one_le_pow e 6 (by decide)
  refine ⟨24 * F * 6 ^ e, e + 1, by nlinarith, by omega, fun {q} hq0 hq φ hφ ↦ ?_⟩
  set g₀ := etrCqToGraph φ
  rcases etrCqToGraph_sizes_of_wf hφ with ⟨hv₀, he₀⟩
  set m := g₀.edges.length
  set k := Nat.clog 2 m
  have hpow_le : F ^ k ≤ F * (m + 1) ^ e := by
    by_cases hm : m ≤ 1
    · have hk0 : k = 0 := Nat.clog_of_right_le_one hm 2
      rw [hk0, pow_zero]
      exact le_mul_of_le_of_one_le hF1 (Nat.one_le_pow _ _ (by omega))
    · push Not at hm
      have hk1 : 1 ≤ k := Nat.clog_pos (by decide : 1 < 2) hm
      have h2lt : 2 ^ (k - 1) < m := by
        by_contra hge; push Not at hge
        have hcle : k ≤ k - 1 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hge
        omega
      calc F ^ k = F * F ^ (k - 1) := by rw [← pow_succ', show k - 1 + 1 = k by omega]
        _ ≤ F * (2 ^ e) ^ (k - 1) := Nat.mul_le_mul_left F (Nat.pow_le_pow_left hFe _)
        _ = F * (2 ^ (k - 1)) ^ e := by rw [← pow_mul, mul_comm e, pow_mul]
        _ ≤ F * (m + 1) ^ e := Nat.mul_le_mul_left F (Nat.pow_le_pow_left (by omega) e)
  set N := φ.vars + φ.constraints.length + 1
  have hm_le : m + 1 ≤ 6 * N := by omega
  have hve₀ : g₀.vertices + g₀.edges.length ≤ 6 * N := by rw [hv₀]; omega
  set gf := gapAmpIter hq0 hq k g₀
  have hsz := size_gapAmpIter_le hq0 hq k g₀
  calc (etrCqGapReduce hq0 hq φ).vars + (etrCqGapReduce hq0 hq φ).constraints.length
      = 4 * gf.vertices + gf.edges.length := by simp [etrCqGapReduce, graphToETRCq, g₀, gf, k, m]
    _ ≤ 4 * (gf.vertices + gf.edges.length) := by omega
    _ ≤ 4 * (F ^ k * (g₀.vertices + g₀.edges.length)) := Nat.mul_le_mul_left 4 hsz
    _ ≤ 4 * ((F * (m + 1) ^ e) * (6 * N)) :=
        Nat.mul_le_mul_left 4 (Nat.mul_le_mul hpow_le hve₀)
    _ ≤ 4 * ((F * (6 * N) ^ e) * (6 * N)) :=
        Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left F (Nat.pow_le_pow_left hm_le e)))
    _ = 24 * F * 6 ^ e * N ^ (e + 1) := by rw [Nat.mul_pow, pow_succ]; ring

end Papers.arxiv_2605_23517
