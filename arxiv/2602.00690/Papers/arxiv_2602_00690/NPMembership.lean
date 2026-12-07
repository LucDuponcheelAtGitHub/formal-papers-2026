module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rosenke, Mark Scheibner,
   "Fanciful Figurines flip Free Flood-It -- Polynomial-Time Miniature Painting on Co-gem-free
   Graphs", arXiv:2602.00690 (v1), https://arxiv.org/abs/2602.00690. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import Papers.arxiv_2602_00690.PolyTimeHelpers

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime

/-!
# General `NP` Membership for `MiniaturePaintingLang` (`arXiv:2602.00690v1`)

This module proves that `MiniaturePaintingLang Pred ∈ Cslib.Complexity.NP
encPaintingDecisionInstance` for any polynomial-time decidable structural predicate `Pred`, using
a fixed-slot quadratic-length certificate encoding optimal painting plans of length `≤ |V(G)|`.

## Main results

* `miniaturePainting_mem_NP_of_npPred`: `MiniaturePaintingLang Pred ∈ Cslib.Complexity.NP
  encPaintingDecisionInstance` whenever `Pred` admits a polynomial-time certificate verifier.
* `miniaturePainting_mem_NP`: `MiniaturePaintingLang Pred ∈ Cslib.Complexity.NP
  encPaintingDecisionInstance` whenever `Pred` is decided by a polynomial-time Boolean predicate.
-/

public section

namespace Papers.arxiv_2602_00690

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

/-- Decode a raw Boolean certificate `w` into at most `n = |V(G)|` encoded brush strokes, using
`n` fixed slots of `2 * n + 1` bits (1 active bit, `n`-bit area mask, `n`-bit unary color index). -/
def decodeWitnessPlan (inst : PaintingInstance) (w : List Bool) : EncodedPlan :=
  let V := inst.graph.distinctVertices
  let n := V.length
  let slotLen := 2 * n + 1
  ((V.zipIdx).filter fun p ↦ ((w.drop (p.2 * slotLen)).take slotLen).getD 0 false).map fun p ↦
    let slot := (w.drop (p.2 * slotLen)).take slotLen
    let area := maskToVerts inst.graph ((slot.drop 1).take n)
    let colorIdx := ((slot.drop (n + 1)).take n).countP id
    let color := templateColor inst (V.getD colorIdx 0)
    (area, color)

/-- Verifier for `MiniaturePaintingLang Pred` guarded by a computable predicate `checkPred`. -/
def verifyPainting (checkPred : PaintingInstance → Bool)
    (p : PaintingDecisionInstance × List Bool) : Bool :=
  let P := decodeWitnessPlan p.1.inst p.2
  checkPred p.1.inst && isValidPlanBool p.1.inst P && decide (P.length ≤ p.1.bound)

/-- Verifier for `MiniaturePaintingLang Pred` taking a combined witness whose first `n * (2n + 1)`
bits encode the painting plan and whose remaining bits certify `Pred`. -/
def verifyPaintingWithPred (checkPred : PaintingInstance × List Bool → Bool)
    (p : PaintingDecisionInstance × List Bool) : Bool :=
  let n := p.1.inst.graph.distinctVertices.length
  let P := decodeWitnessPlan p.1.inst p.2
  let wPred := p.2.drop (n * (2 * n + 1))
  checkPred (p.1.inst, wPred) && isValidPlanBool p.1.inst P && decide (P.length ≤ p.1.bound)

/-- `decodeWitnessPlan` is uniformly polynomial-time. -/
theorem computableInPolyTime_decodeWitnessPlan :
    ComputableInPolyTime (fun p : PaintingInstance × List Bool ↦ decodeWitnessPlan p.1 p.2)
      (encPair encPaintingInstance encBits) encEncodedPlan := by
  unfold decodeWitnessPlan
  have hG0 : ComputableInPolyTime (fun p : PaintingInstance × List Bool ↦ p.1.graph)
      (encPair encPaintingInstance encBits) encGraph :=
    encPaintingInstance_graph_polyTime (ComputableInPolyTime.fst encPaintingInstance encBits)
  have hV0 : ComputableInPolyTime
      (fun p : PaintingInstance × List Bool ↦ p.1.graph.distinctVertices)
      (encPair encPaintingInstance encBits) (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG0
  have hzip : ComputableInPolyTime
      (fun p : PaintingInstance × List Bool ↦ p.1.graph.distinctVertices.zipIdx)
      (encPair encPaintingInstance encBits) (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp hV0
  have hG1 : ComputableInPolyTime
      (fun q : (PaintingInstance × List Bool) × (ℕ × ℕ) ↦ q.1.1.graph)
      (encPair (encPair encPaintingInstance encBits) (encPair encNat encUnary)) encGraph :=
    hG0.comp (ComputableInPolyTime.fst _ _)
  have hV1 : ComputableInPolyTime
      (fun q : (PaintingInstance × List Bool) × (ℕ × ℕ) ↦ q.1.1.graph.distinctVertices)
      (encPair (encPair encPaintingInstance encBits) (encPair encNat encUnary)) (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG1
  have hn : ComputableInPolyTime
      (fun q : (PaintingInstance × List Bool) × (ℕ × ℕ) ↦ q.1.1.graph.distinctVertices.length)
      (encPair (encPair encPaintingInstance encBits) (encPair encNat encUnary)) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hV1
  have hslotLen : ComputableInPolyTime
      (fun q : (PaintingInstance × List Bool) × (ℕ × ℕ) ↦
        2 * q.1.1.graph.distinctVertices.length + 1)
      (encPair (encPair encPaintingInstance encBits) (encPair encNat encUnary)) encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn)
      (ComputableInPolyTime.const 1)
  have hoff : ComputableInPolyTime
      (fun q : (PaintingInstance × List Bool) × (ℕ × ℕ) ↦
        q.2.2 * (2 * q.1.1.graph.distinctVertices.length + 1))
      (encPair (encPair encPaintingInstance encBits) (encPair encNat encUnary)) encUnary :=
    ComputableInPolyTime.unary_mul'
      ((ComputableInPolyTime.snd encNat encUnary).comp (ComputableInPolyTime.snd _ _)) hslotLen
  have hw1 : ComputableInPolyTime
      (fun q : (PaintingInstance × List Bool) × (ℕ × ℕ) ↦ q.1.2)
      (encPair (encPair encPaintingInstance encBits) (encPair encNat encUnary)) encBits :=
    (ComputableInPolyTime.snd encPaintingInstance encBits).comp (ComputableInPolyTime.fst _ _)
  have hslot : ComputableInPolyTime
      (fun q : (PaintingInstance × List Bool) × (ℕ × ℕ) ↦
        (q.1.2.drop (q.2.2 * (2 * q.1.1.graph.distinctVertices.length + 1))).take
          (2 * q.1.1.graph.distinctVertices.length + 1))
      (encPair (encPair encPaintingInstance encBits) (encPair encNat encUnary)) encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hw1 hoff) hslotLen
  have hfilt : ComputableInPolyTime
      (fun p : PaintingInstance × List Bool ↦
        (p.1.graph.distinctVertices.zipIdx).filter fun q ↦
          ((p.2.drop (q.2 * (2 * p.1.graph.distinctVertices.length + 1))).take
            (2 * p.1.graph.distinctVertices.length + 1)).getD 0 false)
      (encPair encPaintingInstance encBits) (encList (encPair encNat encUnary)) :=
    ComputableInPolyTime.filterWithInput hzip
      (ComputableInPolyTime.bitsGetDWithInput hslot (ComputableInPolyTime.const 0) false)
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  have hareaMask : ComputableInPolyTime
      (fun q : (PaintingInstance × List Bool) × (ℕ × ℕ) ↦
        (((q.1.2.drop (q.2.2 * (2 * q.1.1.graph.distinctVertices.length + 1))).take
          (2 * q.1.1.graph.distinctVertices.length + 1)).drop 1).take
          q.1.1.graph.distinctVertices.length)
      (encPair (encPair encPaintingInstance encBits) (encPair encNat encUnary)) encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hslot (ComputableInPolyTime.const 1)) hn
  have harea : ComputableInPolyTime
      (fun q : (PaintingInstance × List Bool) × (ℕ × ℕ) ↦
        maskToVerts q.1.1.graph
          ((((q.1.2.drop (q.2.2 * (2 * q.1.1.graph.distinctVertices.length + 1))).take
            (2 * q.1.1.graph.distinctVertices.length + 1)).drop 1).take
            q.1.1.graph.distinctVertices.length))
      (encPair (encPair encPaintingInstance encBits) (encPair encNat encUnary)) (encList encNat) :=
    computableInPolyTime_maskToVerts_comp hG1 hareaMask
  have hcolSlice : ComputableInPolyTime
      (fun q : (PaintingInstance × List Bool) × (ℕ × ℕ) ↦
        (((q.1.2.drop (q.2.2 * (2 * q.1.1.graph.distinctVertices.length + 1))).take
          (2 * q.1.1.graph.distinctVertices.length + 1)).drop
          (q.1.1.graph.distinctVertices.length + 1)).take
          q.1.1.graph.distinctVertices.length)
      (encPair (encPair encPaintingInstance encBits) (encPair encNat encUnary)) encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hslot
        (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1))) hn
  have hcolIdx : ComputableInPolyTime
      (fun q : (PaintingInstance × List Bool) × (ℕ × ℕ) ↦
        ((((q.1.2.drop (q.2.2 * (2 * q.1.1.graph.distinctVertices.length + 1))).take
          (2 * q.1.1.graph.distinctVertices.length + 1)).drop
          (q.1.1.graph.distinctVertices.length + 1)).take
          q.1.1.graph.distinctVertices.length).countP id)
      (encPair (encPair encPaintingInstance encBits) (encPair encNat encUnary)) encUnary :=
    ComputableInPolyTime.countPWithInput
      ((bits_encList_polyTime encBool).1.comp hcolSlice) (ComputableInPolyTime.snd _ encBool)
  have hcolV : ComputableInPolyTime
      (fun q : (PaintingInstance × List Bool) × (ℕ × ℕ) ↦
        q.1.1.graph.distinctVertices.getD
          (((((q.1.2.drop (q.2.2 * (2 * q.1.1.graph.distinctVertices.length + 1))).take
            (2 * q.1.1.graph.distinctVertices.length + 1)).drop
            (q.1.1.graph.distinctVertices.length + 1)).take
            q.1.1.graph.distinctVertices.length).countP id) 0)
      (encPair (encPair encPaintingInstance encBits) (encPair encNat encUnary)) encNat :=
    ComputableInPolyTime.listGetDWithInput hV1 hcolIdx 0
  have hinst1 : ComputableInPolyTime
      (fun q : (PaintingInstance × List Bool) × (ℕ × ℕ) ↦ q.1.1)
      (encPair (encPair encPaintingInstance encBits) (encPair encNat encUnary))
      encPaintingInstance :=
    (ComputableInPolyTime.fst encPaintingInstance encBits).comp (ComputableInPolyTime.fst _ _)
  have hcol : ComputableInPolyTime
      (fun q : (PaintingInstance × List Bool) × (ℕ × ℕ) ↦
        templateColor q.1.1
          (q.1.1.graph.distinctVertices.getD
            (((((q.1.2.drop (q.2.2 * (2 * q.1.1.graph.distinctVertices.length + 1))).take
              (2 * q.1.1.graph.distinctVertices.length + 1)).drop
              (q.1.1.graph.distinctVertices.length + 1)).take
              q.1.1.graph.distinctVertices.length).countP id) 0))
      (encPair (encPair encPaintingInstance encBits) (encPair encNat encUnary)) encNat :=
    computableInPolyTime_templateColor_comp hinst1 hcolV
  exact harea.prod hcol

/-- Appending padding bits after `n * (2 * n + 1)` bits leaves `decodeWitnessPlan` unchanged. -/
theorem decodeWitnessPlan_append (inst : PaintingInstance) (u pad : List Bool)
    (hu : u.length = inst.graph.distinctVertices.length *
      (2 * inst.graph.distinctVertices.length + 1)) :
    decodeWitnessPlan inst (u ++ pad) = decodeWitnessPlan inst u := by
  unfold decodeWitnessPlan
  dsimp only
  set V := inst.graph.distinctVertices
  set n := V.length
  set slotLen := 2 * n + 1
  have hslice : ∀ p ∈ V.zipIdx,
      ((u ++ pad).drop (p.2 * slotLen)).take slotLen = (u.drop (p.2 * slotLen)).take slotLen := by
    intro p hp
    have hp_lt : p.2 < n := by
      rw [List.mem_zipIdx_iff_getElem?] at hp
      exact (List.getElem?_eq_some_iff.mp hp).1
    have hbound : p.2 * slotLen + slotLen ≤ u.length := by
      rw [hu]
      calc p.2 * slotLen + slotLen = (p.2 + 1) * slotLen := by ring
        _ ≤ n * slotLen := Nat.mul_le_mul_right _ hp_lt
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by
      rw [List.length_drop]; omega)]
  have hfilt :
      (V.zipIdx.filter fun p ↦ (((u ++ pad).drop (p.2 * slotLen)).take slotLen).getD 0 false) =
      (V.zipIdx.filter fun p ↦ ((u.drop (p.2 * slotLen)).take slotLen).getD 0 false) := by
    refine List.filter_congr fun p hp ↦ ?_
    rw [hslice p hp]
  rw [hfilt]
  refine List.map_congr_left fun p hp ↦ ?_
  rw [hslice p (List.mem_filter.mp hp).1]

/-- Any polynomial over `ℕ` is monotone. -/
private theorem polynomial_eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add ih₁ ih₂
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

/-- **General `NP` membership with certified predicate**: if `Pred` admits a polynomial-time
certificate verifier with witness size bounded by a polynomial in `|V(G)|`, then
`MiniaturePaintingLang Pred ∈ Cslib.Complexity.NP encPaintingDecisionInstance`. -/
theorem miniaturePainting_mem_NP_of_npPred {Pred : PaintingInstance → Prop}
    (q : Polynomial ℕ) (checkPred : PaintingInstance × List Bool → Bool)
    (hcheck_poly : ComputableInPolyTime checkPred (encPair encPaintingInstance encBits) encBool)
    (hcheck_sound : ∀ inst w, checkPred (inst, w) = true → Pred inst)
    (hcheck_complete : ∀ inst, Pred inst →
      ∃ w : List Bool, w.length ≤ q.eval inst.graph.distinctVertices.length ∧
        ∀ k : ℕ, checkPred (inst, w ++ List.replicate k false) = true) :
    MiniaturePaintingLang Pred ∈ Cslib.Complexity.NP encPaintingDecisionInstance := by
  rw [Cslib.Complexity.mem_NP]
  let poly : Polynomial ℕ := (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.X) + q
  refine ⟨poly, verifyPaintingWithPred checkPred, ?_, ?_⟩
  · unfold verifyPaintingWithPred
    have hinst : ComputableInPolyTime
        (fun p : PaintingDecisionInstance × List Bool ↦ p.1.inst)
        (encPair encPaintingDecisionInstance encBits) encPaintingInstance :=
      encPaintingDecisionInstance_inst_polyTime
        (ComputableInPolyTime.fst encPaintingDecisionInstance encBits)
    have hbound : ComputableInPolyTime
        (fun p : PaintingDecisionInstance × List Bool ↦ p.1.bound)
        (encPair encPaintingDecisionInstance encBits) encNat :=
      encPaintingDecisionInstance_bound_polyTime
        (ComputableInPolyTime.fst encPaintingDecisionInstance encBits)
    have hG : ComputableInPolyTime
        (fun p : PaintingDecisionInstance × List Bool ↦ p.1.inst.graph)
        (encPair encPaintingDecisionInstance encBits) encGraph :=
      encPaintingInstance_graph_polyTime hinst
    have hn : ComputableInPolyTime
        (fun p : PaintingDecisionInstance × List Bool ↦ p.1.inst.graph.distinctVertices.length)
        (encPair encPaintingDecisionInstance encBits) encUnary :=
      (ComputableInPolyTime.length_list encNat).comp
        (Graph.computableInPolyTime_distinctVertices.comp hG)
    have hplanBits : ComputableInPolyTime
        (fun p : PaintingDecisionInstance × List Bool ↦
          p.1.inst.graph.distinctVertices.length *
            (2 * p.1.inst.graph.distinctVertices.length + 1))
        (encPair encPaintingDecisionInstance encBits) encUnary :=
      ComputableInPolyTime.unary_mul' hn
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn)
          (ComputableInPolyTime.const 1))
    have hwPred : ComputableInPolyTime
        (fun p : PaintingDecisionInstance × List Bool ↦
          p.2.drop (p.1.inst.graph.distinctVertices.length *
            (2 * p.1.inst.graph.distinctVertices.length + 1)))
        (encPair encPaintingDecisionInstance encBits) encBits :=
      ComputableInPolyTime.bitsDropWithInput
        (ComputableInPolyTime.snd encPaintingDecisionInstance encBits) hplanBits
    have hP : ComputableInPolyTime
        (fun p : PaintingDecisionInstance × List Bool ↦ decodeWitnessPlan p.1.inst p.2)
        (encPair encPaintingDecisionInstance encBits) encEncodedPlan :=
      computableInPolyTime_decodeWitnessPlan.comp
        (hinst.prod (ComputableInPolyTime.snd encPaintingDecisionInstance encBits))
    have hlen_bin : ComputableInPolyTime
        (fun p : PaintingDecisionInstance × List Bool ↦
          (decodeWitnessPlan p.1.inst p.2).length)
        (encPair encPaintingDecisionInstance encBits) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encEncodedStroke).comp hP)
    have hle : ComputableInPolyTime
        (fun p : PaintingDecisionInstance × List Bool ↦
          decide ((decodeWitnessPlan p.1.inst p.2).length ≤ p.1.bound))
        (encPair encPaintingDecisionInstance encBits) encBool :=
      ComputableInPolyTime.binary_le' hlen_bin hbound
    have hpred : ComputableInPolyTime
        (fun p : PaintingDecisionInstance × List Bool ↦
          checkPred (p.1.inst, p.2.drop (p.1.inst.graph.distinctVertices.length *
            (2 * p.1.inst.graph.distinctVertices.length + 1))))
        (encPair encPaintingDecisionInstance encBits) encBool :=
      hcheck_poly.comp (hinst.prod hwPred)
    have hvalid : ComputableInPolyTime
        (fun p : PaintingDecisionInstance × List Bool ↦
          isValidPlanBool p.1.inst (decodeWitnessPlan p.1.inst p.2))
        (encPair encPaintingDecisionInstance encBits) encBool :=
      computableInPolyTime_isValidPlanBool_comp hinst hP
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hpred hvalid) hle
  · refine Cslib.Complexity.IsVerifier.of_padding ?_ ?_
    · intro x w _ hv
      unfold verifyPaintingWithPred at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨hpred, hvalid⟩, hle⟩ := hv
      rw [mem_miniaturePaintingLang_iff, canPaintInLe_iff]
      refine ⟨hcheck_sound x.inst _ hpred, decodePlan x.inst.graph (decodeWitnessPlan x.inst w),
        (isValidPlanBool_eq_true_iff x.inst _).mp hvalid, by simpa using hle⟩
    · intro x hx
      rw [mem_miniaturePaintingLang_iff, canPaintInLe_iff] at hx
      obtain ⟨hpred, P₀, hP₀, hP₀len⟩ := hx
      have hneV : Nonempty {v // v ∈ x.inst.graph.vertices} := by
        have hpos : 0 < P₀.length := List.length_pos_iff.mpr hP₀.ne_nil
        obtain ⟨v, _⟩ := (hP₀.area_isPaintingArea (List.getElem_mem hpos)).nonempty
        exact ⟨v⟩
      obtain ⟨P, hPopt⟩ := exists_isOptimalPlan x.inst.graph.induced x.inst.template
      have hPlen_le_k : P.length ≤ x.bound := (hPopt.length_le hP₀).trans hP₀len
      set V := x.inst.graph.distinctVertices
      set n := V.length
      have hPlen_le_n : P.length ≤ n := by
        have hVne : V ≠ [] := by
          intro hnil
          obtain ⟨v₀⟩ := hneV
          have := x.inst.graph.mem_distinctVertices.mpr v₀.2
          simp [V, hnil] at this
        let Psolo : List (Stroke {v // v ∈ x.inst.graph.vertices} ℕ) :=
          V.pmap (fun u hu ↦ ⟨{⟨u, x.inst.graph.mem_distinctVertices.mp hu⟩},
            x.inst.template ⟨u, x.inst.graph.mem_distinctVertices.mp hu⟩⟩) (fun _ h ↦ h)
        have hPsolo_len : Psolo.length = n := by simp [Psolo, n]
        have hPsolo_plan : IsPaintingPlan x.inst.graph.induced x.inst.template Psolo := by
          rw [isPaintingPlan_iff]
          refine ⟨by intro h; simp [Psolo, hVne] at h, ?_, ?_⟩
          · intro σ hσ
            obtain ⟨u, hu, rfl⟩ := List.mem_pmap.mp hσ
            exact isPaintingArea_singleton _ _
          · funext v
            obtain ⟨i, hi, hiv⟩ :=
              List.mem_iff_getElem.mp (x.inst.graph.mem_distinctVertices.mpr v.2)
            rw [totalPainting_apply]
            have hiP : i < Psolo.length := by simpa [hPsolo_len] using hi
            refine (applyPlan_eq_some_of_last (i := i) hiP ?_ ?_).trans ?_
            · simp only [Psolo, List.getElem_pmap, Set.mem_singleton_iff]
              exact Subtype.ext hiv.symm
            · intro j hj hij
              have hjV : j < V.length := by omega
              simp only [Psolo, List.getElem_pmap, Set.mem_singleton_iff]
              intro hEq
              have hval : v.1 = V[j] := congrArg Subtype.val hEq
              have hinj : (⟨j, hjV⟩ : Fin V.length) = ⟨i, hi⟩ :=
                List.nodup_iff_injective_getElem.mp x.inst.graph.nodup_distinctVertices
                  (hval.symm.trans hiv.symm)
              simp at hinj
              omega
            · simp only [Psolo, List.getElem_pmap]
              congr 1; exact congrArg x.inst.template (Subtype.ext hiv)
        exact hPsolo_len ▸ hPopt.length_le hPsolo_plan
      classical
      let mkSlot (idx : ℕ) : List Bool :=
        if hidx : idx < P.length then
          let areaMask : List Bool := V.pmap
            (fun u hu ↦ decide (⟨u, x.inst.graph.mem_distinctVertices.mp hu⟩ ∈ P[idx].area))
            (fun _ h ↦ h)
          let vfin := (finalizedSet_nonempty_of_isOptimalPlan hPopt hidx).choose
          let cIdx : ℕ := V.idxOf vfin.1
          let colBits : List Bool := List.replicate cIdx true ++ List.replicate (n - cIdx) false
          true :: (areaMask ++ colBits)
        else
          List.replicate (2 * n + 1) false
      have hmkSlot_len : ∀ idx < n, (mkSlot idx).length = 2 * n + 1 := by
        intro idx hidx_n
        dsimp only [mkSlot]
        split_ifs with hidx
        · have hcIdx : V.idxOf (finalizedSet_nonempty_of_isOptimalPlan hPopt hidx).choose.1 < n :=
            List.idxOf_lt_length_iff.mpr (x.inst.graph.mem_distinctVertices.mpr
              (finalizedSet_nonempty_of_isOptimalPlan hPopt hidx).choose.2)
          simp only [List.length_cons, List.length_append, List.length_pmap, List.length_replicate]
          omega
        · simp
      let u : List Bool := ((List.range n).map mkSlot).flatten
      have hu_len : u.length = n * (2 * n + 1) := by
        have hlen_flat : ∀ (l : List (List Bool)) (m : ℕ),
            (∀ s ∈ l, s.length = m) → l.flatten.length = l.length * m := by
          intro l m hl
          induction l with
          | nil => simp
          | cons a as ih =>
            simp only [List.flatten_cons, List.length_append, List.length_cons,
              hl a List.mem_cons_self, ih (fun s hs ↦ hl s (List.mem_cons_of_mem a hs))]
            ring
        rw [hlen_flat _ (2 * n + 1) (fun s hs ↦ by
          obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hs
          exact hmkSlot_len idx (List.mem_range.mp hidx))]
        simp
      have hn_le_enc : n ≤ (encPaintingDecisionInstance x).length := by
        have h1 : n ≤ (encGraph x.inst.graph).length := x.inst.graph.length_distinctVertices_le
        have h2 : (encGraph x.inst.graph).length ≤ (encPaintingInstance x.inst).length := by
          change (encGraph x.inst.graph).length ≤
            (frame (encGraph x.inst.graph) ++ encList encNat x.inst.colors).length
          rw [List.length_append, length_frame]; omega
        have h3 : (encPaintingInstance x.inst).length ≤
            (encPaintingDecisionInstance x).length := by
          change (encPaintingInstance x.inst).length ≤
            (frame (encPaintingInstance x.inst) ++ encNat x.bound).length
          rw [List.length_append, length_frame]; omega
        omega
      have hslice_u : ∀ idx < n,
          (u.drop (idx * (2 * n + 1))).take (2 * n + 1) = mkSlot idx := by
        intro idx hidx
        have hgen : ∀ (l : List (List Bool)) (m k : ℕ),
            (∀ s ∈ l, s.length = m) → ∀ (hk : k < l.length),
            (l.flatten.drop (k * m)).take m = l[k] := by
          intro l m k hl hk
          induction l generalizing k with
          | nil => simp at hk
          | cons a as ih =>
            cases k with
            | zero =>
              simp only [Nat.zero_mul, List.drop_zero, List.flatten_cons, List.getElem_cons_zero]
              rw [List.take_left' (hl a List.mem_cons_self)]
            | succ k' =>
              have ha_len : a.length = m := hl a List.mem_cons_self
              simp only [List.flatten_cons, List.getElem_cons_succ]
              rw [show (k' + 1) * m = a.length + k' * m by rw [ha_len]; ring,
                List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _),
                List.nil_append, Nat.add_sub_cancel_left]
              exact ih k' (fun s hs ↦ hl s (List.mem_cons_of_mem a hs)) (by simpa using hk)
        have h := hgen ((List.range n).map mkSlot) (2 * n + 1) idx
          (fun s hs ↦ by
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
            exact hmkSlot_len i (List.mem_range.mp hi))
          (by simpa using hidx)
        simpa [u, List.getElem_map, List.getElem_range] using h
      have hdec_eq : decodePlan x.inst.graph (decodeWitnessPlan x.inst u) = P := by
        unfold decodeWitnessPlan
        have hfilt_eq :
            (V.zipIdx.filter fun p ↦
              ((u.drop (p.2 * (2 * n + 1))).take (2 * n + 1)).getD 0 false) =
            (V.zipIdx).take P.length := by
          have htake_eq : ∀ (l : List (ℕ × ℕ)) (start k : ℕ),
              (∀ i (hi : i < l.length), l[i].2 = start + i) →
              (l.filter fun p ↦ decide (p.2 < start + k)) = l.take k := by
            intro l start k
            induction l generalizing start k with
            | nil => intro _; simp
            | cons a as ih =>
              intro hl
              have ha2 : a.2 = start := by
                have h0 := hl 0 (by simp)
                simpa using h0
              cases k with
              | zero =>
                rw [List.take_zero, List.filter_eq_nil_iff]
                intro p hp
                obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
                rw [hl i hi]
                simp
              | succ k' =>
                simp only [List.filter_cons, List.take_succ_cons, ha2,
                  show start < start + (k' + 1) by omega, decide_true, ↓reduceIte]
                congr 1
                have hl' : ∀ i (hi : i < as.length), as[i].2 = (start + 1) + i := by
                  intro i hi
                  have := hl (i + 1) (by simp [hi])
                  simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
                simpa [Nat.add_assoc, Nat.add_comm 1 k'] using ih (start + 1) k' hl'
          have hcongr : (V.zipIdx.filter fun p ↦
              ((u.drop (p.2 * (2 * n + 1))).take (2 * n + 1)).getD 0 false) =
              V.zipIdx.filter fun p ↦ decide (p.2 < P.length) := by
            refine List.filter_congr fun p hp ↦ ?_
            have hp_lt : p.2 < n := by
              rw [List.mem_zipIdx_iff_getElem?] at hp
              exact (List.getElem?_eq_some_iff.mp hp).1
            rw [hslice_u p.2 hp_lt]
            dsimp only [mkSlot]
            split_ifs with hlt
            · simp [hlt]
            · simp [hlt, show 0 < 2 * n + 1 by omega]
          rw [hcongr]
          simpa only [zero_add] using htake_eq V.zipIdx 0 P.length (fun i hi ↦ by simp)
        dsimp only
        rw [hfilt_eq]
        refine List.ext_getElem (by simp [n, hPlen_le_n]) fun i hi₁ hi₂ ↦ ?_
        rw [decodePlan_getElem]
        simp only [List.getElem_map, List.getElem_take, List.getElem_zipIdx, zero_add]
        have hi_n : i < n := lt_of_lt_of_le hi₂ hPlen_le_n
        rw [hslice_u i hi_n]
        dsimp only [mkSlot]
        simp only [hi₂, ↓reduceDIte]
        have hlen_mask : (V.pmap (fun w hw ↦
            decide (⟨w, x.inst.graph.mem_distinctVertices.mp hw⟩ ∈ P[i].area))
            (fun _ h ↦ h)).length = n := by simp [n]
        set vfin := (finalizedSet_nonempty_of_isOptimalPlan hPopt hi₂).choose
        have hvfin_mem : vfin ∈ finalizedSet P i :=
          (finalizedSet_nonempty_of_isOptimalPlan hPopt hi₂).choose_spec
        have hcIdx_lt : V.idxOf vfin.1 < n :=
          List.idxOf_lt_length_iff.mpr (x.inst.graph.mem_distinctVertices.mpr vfin.2)
        have harea_slice :
            (((true :: (V.pmap (fun w hw ↦
                decide (⟨w, x.inst.graph.mem_distinctVertices.mp hw⟩ ∈ P[i].area))
                (fun _ h ↦ h) ++
              (List.replicate (V.idxOf vfin.1) true ++
                List.replicate (n - V.idxOf vfin.1) false))).drop 1).take n) =
            V.pmap (fun w hw ↦
              decide (⟨w, x.inst.graph.mem_distinctVertices.mp hw⟩ ∈ P[i].area))
              (fun _ h ↦ h) := by
          simp only [List.drop_succ_cons, List.drop_zero]
          exact List.take_left' hlen_mask
        have hcol_slice :
            (((true :: (V.pmap (fun w hw ↦
                decide (⟨w, x.inst.graph.mem_distinctVertices.mp hw⟩ ∈ P[i].area))
                (fun _ h ↦ h) ++
              (List.replicate (V.idxOf vfin.1) true ++
                List.replicate (n - V.idxOf vfin.1) false))).drop (n + 1)).take n) =
            List.replicate (V.idxOf vfin.1) true ++ List.replicate (n - V.idxOf vfin.1) false := by
          simp only [List.drop_succ_cons]
          rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hlen_mask]),
            List.nil_append, hlen_mask, Nat.sub_self, List.drop_zero,
            List.take_of_length_le (by simp; omega)]
        rw [harea_slice, hcol_slice]
        ext v
        · simp only [decodeStroke_area, Set.mem_ofPred_eq, mem_maskToVerts_iff hlen_mask]
          constructor
          · rintro ⟨j, hj, hvj, hdec⟩
            simp only [List.getElem_pmap, decide_eq_true_eq] at hdec
            have hsub : (⟨V[j], x.inst.graph.mem_distinctVertices.mp (List.getElem_mem hj)⟩ :
                {y // y ∈ x.inst.graph.vertices}) = v := Subtype.ext hvj
            exact hsub ▸ hdec
          · intro hvP
            obtain ⟨j, hj, hvj⟩ :=
              List.mem_iff_getElem.mp (x.inst.graph.mem_distinctVertices.mpr v.2)
            refine ⟨j, hj, hvj, ?_⟩
            simp only [List.getElem_pmap, decide_eq_true_eq]
            have hsub : (⟨V[j], x.inst.graph.mem_distinctVertices.mp (List.getElem_mem hj)⟩ :
                {y // y ∈ x.inst.graph.vertices}) = v := Subtype.ext hvj
            exact hsub.symm ▸ hvP
        · rw [decodeStroke_color]
          have hcnt : (List.replicate (V.idxOf vfin.1) true ++
              List.replicate (n - V.idxOf vfin.1) false).countP id = V.idxOf vfin.1 := by
            simp [List.countP_append, List.countP_replicate]
          rw [hcnt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcIdx_lt]
          simp only [Option.getD_some, List.getElem_idxOf hcIdx_lt]
          rw [templateColor_eq_template x.inst vfin]
          have hfin_idx : finalizingIndex P vfin = i :=
            (mem_finalizedSet_iff_finalizingIndex_eq hPopt.isPaintingPlan).mp hvfin_mem
          obtain ⟨_, hi', hcol'⟩ := mem_finalizedSet_finalizingIndex hPopt.isPaintingPlan vfin
          have hPi : P[finalizingIndex P vfin] = P[i] := by
            congr 1
          exact (congrArg Stroke.color hPi ▸ hcol').symm
      obtain ⟨wPred, hwPred_len, hwPred_ok⟩ := hcheck_complete x.inst hpred
      have huw_le_poly :
          (u ++ wPred).length ≤ poly.eval (encPaintingDecisionInstance x).length := by
        rw [List.length_append, hu_len]
        have hq_mono := polynomial_eval_mono q hn_le_enc
        simp only [poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        nlinarith
      refine ⟨u ++ wPred, huw_le_poly, fun k ↦ ?_⟩
      unfold verifyPaintingWithPred
      dsimp only
      rw [List.append_assoc, decodeWitnessPlan_append x.inst u _ hu_len]
      have hdrop : ((u ++ (wPred ++ List.replicate k false)).drop
          (x.inst.graph.distinctVertices.length *
            (2 * x.inst.graph.distinctVertices.length + 1))) =
          wPred ++ List.replicate k false := by
        rw [List.drop_append, ← hu_len, List.drop_eq_nil_of_le le_rfl, List.nil_append,
          Nat.sub_self, List.drop_zero]
      rw [hdrop]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hwPred_ok k,
        (isValidPlanBool_eq_true_iff x.inst _).mpr (hdec_eq ▸ hPopt.isPaintingPlan)⟩, ?_⟩
      have hlen_eq : (decodeWitnessPlan x.inst u).length = P.length := by
        simpa [length_decodePlan] using congrArg List.length hdec_eq
      rw [hlen_eq]
      exact hPlen_le_k

/-- **General `NP` membership**: for any polynomial-time decidable instance predicate `Pred`,
`MiniaturePaintingLang Pred ∈ Cslib.Complexity.NP encPaintingDecisionInstance`. -/
theorem miniaturePainting_mem_NP {Pred : PaintingInstance → Prop}
    (checkPred : PaintingInstance → Bool)
    (hcheck_poly : ComputableInPolyTime checkPred encPaintingInstance encBool)
    (hcheck_iff : ∀ inst, Pred inst ↔ checkPred inst = true) :
    MiniaturePaintingLang Pred ∈ Cslib.Complexity.NP encPaintingDecisionInstance :=
  miniaturePainting_mem_NP_of_npPred 0 (fun p ↦ checkPred p.1)
    (hcheck_poly.comp (ComputableInPolyTime.fst encPaintingInstance encBits))
    (fun inst _ h ↦ (hcheck_iff inst).mpr h)
    (fun inst h ↦ ⟨[], by simp, fun _ ↦ (hcheck_iff inst).mp h⟩)

end Papers.arxiv_2602_00690
