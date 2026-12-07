module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatole Dahan, "Subgroup Accessibility in
   Group Order Logic", arXiv:2609.00499, https://arxiv.org/abs/2609.00499. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00499.PSGS

/-!
# Logical Partial Sifting in `FPC` and `FP + ord` (`sec:subgroup_comp`, §4.2)

Formalizes the logical partial sifting formulas (`siftEvalFormula`, `siftLevelFormula`,
`siftResFormula`, `siftBoolFormula`) and their correctness theorems (`lem_fpc_sift`,
`evalFormula_siftBoolFormula`) from Section 4.2 (`SubgroupComputation.tex:100-128`) and Appendix A
(`appendix.tex:39-77`) of Anatole Dahan, *Subgroup Accessibility in Group Order Logic*
(`arXiv:2609.00499`).
-/

public section

namespace Papers.arxiv_2609_00499

universe u v

/-- Second-order context `[psgsTableWord k wt, wt ++ wt]` for `[R, R_σ]` in `siftEval`,
`siftLevel`, and `siftRes` (`SubgroupComputation.tex:108`). -/
abbrev siftPredCtx (k : ℕ) (wt : List VarSort) : List (List VarSort) :=
  [psgsTableWord k wt, wt ++ wt]

/-- First-order context `numb^k ++ T^2` of `siftEvalFormula` (`appendix.tex:43`). -/
abbrev siftEvalWord (k : ℕ) (wt : List VarSort) : List VarSort :=
  List.replicate k .numb ++ (wt ++ wt)

section SiftFormulas
variable {sig : TypedRelSig.{v}}

private def siftThetaSlice (k : ℕ) (wt : List VarSort) :
    let wE := siftEvalWord k wt
    let Δ' := wE :: siftPredCtx k wt
    let Γ_body := List.replicate k .numb ++ (List.replicate k .numb ++ wE)
    FPOrdFormula sig Δ' ((wt ++ wt) ++ Γ_body) :=
  let wk := List.replicate k VarSort.numb
  let wE := siftEvalWord k wt
  let Δ' := wE :: siftPredCtx k wt
  let Γ_body := wk ++ (wk ++ wE)
  let Γ_xy := (wt ++ wt) ++ Γ_body
  let p_μ : Fin wk.length → Fin Γ_xy.length := fun i ↦
    ⟨(wt ++ wt).length + i.val, by
      have hi := i.isLt; simp only [Γ_xy, Γ_body, wE, siftEvalWord, wk, List.length_append,
        List.length_replicate] at hi ⊢; omega⟩
  let hp_μ (i : Fin wk.length) : Γ_xy[p_μ i] = wk[i] := by
    have hi : i.val < k := by simpa [wk] using i.isLt
    simp only [Γ_xy, Γ_body, p_μ, Fin.getElem_fin]
    rw [List.getElem_append_right (Nat.le_add_right _ _),
      List.getElem_append_left (by simp [wk]; omega), List.getElem_replicate,
      List.getElem_replicate]
  let p_xy : Fin (wt ++ wt).length → Fin Γ_xy.length := fun i ↦
    ⟨i.val, by have hi := i.isLt; simp only [Γ_xy, List.length_append] at hi ⊢; omega⟩
  let hp_xy (i : Fin (wt ++ wt).length) : Γ_xy[p_xy i] = (wt ++ wt)[i] :=
    List.getElem_append_left i.isLt
  .predVar ⟨0, by simp⟩ fun i ↦ varAt (pairIdx p_μ p_xy i) (pairIdx_sort hp_μ hp_xy i)

private lemma eval_siftThetaSlice {A : Type u} [Fintype A] [TypedStructure sig A]
    (k : ℕ) (wt : List VarSort)
    (Θ : Tuple A (siftEvalWord k wt) → Prop)
    (R_rel : Tuple A (psgsTableWord k wt) → Prop)
    (R_σ : Tuple A (wt ++ wt) → Prop)
    (xy : Tuple A (wt ++ wt))
    (μ_prev ν μ : Tuple A (List.replicate k .numb))
    (st : Tuple A (wt ++ wt)) :
    let I' : PredAssign A (siftEvalWord k wt :: siftPredCtx k wt) :=
      PredAssign.cons Θ (PredAssign.cons R_rel (PredAssign.cons R_σ PredAssign.nil))
    evalFormula A I' (siftThetaSlice (sig := sig) k wt)
      (appendTuple xy (appendTuple μ_prev (appendTuple ν (appendTuple μ st)))) ↔
      Θ (appendTuple μ_prev xy) := by
  intro I'
  rw [siftThetaSlice, evalFormula_predVar]
  let u := appendTuple xy (appendTuple μ_prev (appendTuple ν (appendTuple μ st)))
  have h1 : ∀ i : Fin (List.replicate k VarSort.numb).length,
      HEq (u ⟨(wt ++ wt).length + i.val, by
        have hi := i.isLt; simp only [List.length_append, List.length_replicate] at hi ⊢; omega⟩)
        (μ_prev i) := fun i ↦
    heq_b1 xy μ_prev (appendTuple ν (appendTuple μ st)) rfl
  have h2 : ∀ i : Fin (wt ++ wt).length,
      HEq (u ⟨i.val, by have hi := i.isLt; simp only [List.length_append] at hi ⊢; omega⟩)
        (xy i) :=
    fun i ↦ appendTuple_get_left_heq xy _ rfl
  exact iff_of_eq (congrArg Θ (funext fun i ↦
    evalTerm_varAt_heq A I' _ _ u (pairIdx_heq _ _ u μ_prev xy h1 h2 i)))

private def siftTableSliceF (k : ℕ) (wt : List VarSort) :
    let wE := siftEvalWord k wt
    let Δ' := wE :: siftPredCtx k wt
    let Γ_body := List.replicate k .numb ++ (List.replicate k .numb ++ wE)
    FPOrdFormula sig Δ' ((wt ++ wt) ++ Γ_body) :=
  let wk := List.replicate k VarSort.numb
  let wE := siftEvalWord k wt
  let Δ' := wE :: siftPredCtx k wt
  let Γ_body := wk ++ (wk ++ wE)
  let Γ_xy := (wt ++ wt) ++ Γ_body
  let p_μ : Fin wk.length → Fin Γ_xy.length := fun i ↦
    ⟨(wt ++ wt).length + i.val, by
      have hi := i.isLt; simp only [Γ_xy, Γ_body, wE, siftEvalWord, wk, List.length_append,
        List.length_replicate] at hi ⊢; omega⟩
  let hp_μ (i : Fin wk.length) : Γ_xy[p_μ i] = wk[i] := by
    have hi : i.val < k := by simpa [wk] using i.isLt
    simp only [Γ_xy, Γ_body, p_μ, Fin.getElem_fin]
    rw [List.getElem_append_right (Nat.le_add_right _ _),
      List.getElem_append_left (by simp [wk]; omega), List.getElem_replicate,
      List.getElem_replicate]
  let p_ν : Fin wk.length → Fin Γ_xy.length := fun i ↦
    ⟨(wt ++ wt).length + k + i.val, by
      have hi := i.isLt; simp only [Γ_xy, Γ_body, wE, siftEvalWord, wk, List.length_append,
        List.length_replicate] at hi ⊢; omega⟩
  let hp_ν (i : Fin wk.length) : Γ_xy[p_ν i] = wk[i] := by
    have hi : i.val < k := by simpa [wk] using i.isLt
    simp only [Γ_xy, Γ_body, p_ν, Fin.getElem_fin]
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp [wk]; omega),
      List.getElem_append_left (by simp [wk]; omega), List.getElem_replicate,
      List.getElem_replicate]
  let p_xy : Fin (wt ++ wt).length → Fin Γ_xy.length := fun i ↦
    ⟨i.val, by have hi := i.isLt; simp only [Γ_xy, List.length_append] at hi ⊢; omega⟩
  let hp_xy (i : Fin (wt ++ wt).length) : Γ_xy[p_xy i] = (wt ++ wt)[i] :=
    List.getElem_append_left i.isLt
  .predVar ⟨1, by simp⟩ fun i ↦
    varAt (pairIdx p_μ (pairIdx p_ν p_xy) i) (pairIdx_sort hp_μ (pairIdx_sort hp_ν hp_xy) i)

private lemma eval_siftTableSliceF {A : Type u} [Fintype A] [TypedStructure sig A]
    (k : ℕ) (wt : List VarSort)
    (Θ : Tuple A (siftEvalWord k wt) → Prop)
    (R_rel : Tuple A (psgsTableWord k wt) → Prop)
    (R_σ : Tuple A (wt ++ wt) → Prop)
    (xy : Tuple A (wt ++ wt))
    (μ_prev ν μ : Tuple A (List.replicate k .numb))
    (st : Tuple A (wt ++ wt)) :
    let I' : PredAssign A (siftEvalWord k wt :: siftPredCtx k wt) :=
      PredAssign.cons Θ (PredAssign.cons R_rel (PredAssign.cons R_σ PredAssign.nil))
    evalFormula A I' (siftTableSliceF (sig := sig) k wt)
      (appendTuple xy (appendTuple μ_prev (appendTuple ν (appendTuple μ st)))) ↔
      psgsTableSlice R_rel μ_prev ν xy := by
  intro I'
  rw [siftTableSliceF, evalFormula_predVar, psgsTableSlice_apply]
  let u := appendTuple xy (appendTuple μ_prev (appendTuple ν (appendTuple μ st)))
  have h1 : ∀ i : Fin (List.replicate k VarSort.numb).length,
      HEq (u ⟨(wt ++ wt).length + i.val, by
        have hi := i.isLt; simp only [List.length_append, List.length_replicate] at hi ⊢; omega⟩)
        (μ_prev i) := fun i ↦
    heq_b1 xy μ_prev (appendTuple ν (appendTuple μ st)) rfl
  have h2 : ∀ i : Fin (List.replicate k VarSort.numb).length,
      HEq (u ⟨(wt ++ wt).length + k + i.val, by
        have hi := i.isLt; simp only [List.length_append, List.length_replicate] at hi ⊢; omega⟩)
        (ν i) := fun i ↦
    heq_b2 xy μ_prev ν (appendTuple μ st) (by simp)
  have h3 : ∀ i : Fin (wt ++ wt).length,
      HEq (u ⟨i.val, by have hi := i.isLt; simp only [List.length_append] at hi ⊢; omega⟩)
        (xy i) :=
    fun i ↦ appendTuple_get_left_heq xy _ rfl
  exact iff_of_eq (congrArg R_rel (funext fun i ↦
    evalTerm_varAt_heq A I' _ _ u
      (pairIdx_heq _ _ u μ_prev (appendTuple ν xy) h1 (pairIdx_heq _ _ u ν xy h2 h3) i)))

private def siftStepCore {k : ℕ} {wt : List VarSort}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb)) :
    FPOrdFormula sig (siftEvalWord k wt :: siftPredCtx k wt) (siftEvalWord k wt) :=
  let wk := List.replicate k VarSort.numb
  let wE := siftEvalWord k wt
  let Δ' := wE :: siftPredCtx k wt
  let Γ_rest := wk ++ wE
  let Γ_body := wk ++ Γ_rest
  let hpre3 : ∀ x ∈ wk ++ (wk ++ wk), x = .numb := by simp [wk]
  let base : FPOrdFormula sig Δ' wE :=
    .and (weakenRightFormula wk (wt ++ wt) (tupleZeroFormula k))
      (.predVar ⟨2, by simp [Δ']⟩ fun i ↦
        varAt ⟨k + i.val, by
          have hi : i.val < (wt ++ wt).length := i.isLt
          simp only [wE, siftEvalWord, List.length_append, List.length_replicate] at hi ⊢; omega⟩
          (by
            change (List.replicate k .numb ++ (wt ++ wt))[k + i.val]'_ = (wt ++ wt)[i.val]'_
            rw [List.getElem_append_right (by simp)]
            congr 1; simp))
  let χ : FPOrdFormula sig Δ' ((wt ++ wt) ++ Γ_body) :=
    permInvCompFormula (siftThetaSlice k wt) (siftTableSliceF k wt)
  let hsort_numb : ∀ (off : ℕ) (hoff : off + k ≤ 3 * k) (i : Fin k),
      Γ_body[off + i.val]'(by
        simp only [Γ_body, Γ_rest, wE, siftEvalWord, wk, List.length_append, List.length_replicate];
        omega) = .numb := fun off hoff i ↦ by
    have h1 : Γ_body = (wk ++ (wk ++ wk)) ++ (wt ++ wt) := by
      simp only [Γ_body, Γ_rest, wE, siftEvalWord, wk, List.append_assoc]
    have hlt3 : off + i.val < (wk ++ (wk ++ wk)).length := by simp [wk]; omega
    have h2 : Γ_body[off + i.val]'(by
        simp only [Γ_body, Γ_rest, wE, siftEvalWord, wk, List.length_append, List.length_replicate];
        omega) = ((wk ++ (wk ++ wk)) ++ (wt ++ wt))[off + i.val]'(by
        rw [List.length_append]; omega) := by congr 1
    rw [h2, List.getElem_append_left hlt3]
    exact hpre3 _ (List.getElem_mem hlt3)
  let ts_st : ∀ i : Fin (wt ++ wt).length, FPOrdTerm sig Δ' Γ_body ((wt ++ wt)[i]) := fun i ↦
    varAt ⟨3 * k + i.val, by
      have hi := i.isLt; simp only [Γ_body, Γ_rest, wE, siftEvalWord, wk, List.length_append,
        List.length_replicate] at hi ⊢; omega⟩
      (by
        have hi := i.isLt
        simp only [Γ_body, Γ_rest, wE, siftEvalWord, wk, Fin.getElem_fin]
        rw [List.getElem_append_right (by simp; omega),
          List.getElem_append_right (by simp; omega),
          List.getElem_append_right (by simp; omega)]
        congr 1; simp; omega)
  let recBody : FPOrdFormula sig Δ' Γ_body :=
    conjList [
      placeReplicate2 (tupleIsSuccFormula k) 0 (2 * k)
        (by simp only [Γ_body, Γ_rest, wE, siftEvalWord, wk, List.length_append,
              List.length_replicate]; omega)
        (by simp only [Γ_body, Γ_rest, wE, siftEvalWord, wk, List.length_append,
              List.length_replicate]; omega)
        (hsort_numb 0 (by omega)) (hsort_numb (2 * k) (by omega)),
      placeReplicate (tupleLtCardPowFormula k) 0
        (by simp only [Γ_body, Γ_rest, wE, siftEvalWord, wk, List.length_append,
              List.length_replicate]; omega) (hsort_numb 0 (by omega)),
      placeReplicate (tupleLtCardPowFormula k) k
        (by simp only [Γ_body, Γ_rest, wE, siftEvalWord, wk, List.length_append,
              List.length_replicate]; omega) (hsort_numb k (by omega)),
      isPermGraphOfFormula (siftTableSliceF k wt),
      substPred0 χ (liftSigRelToCtx Δ' Γ_rest φ_mem),
      applyFormulaTerms χ ts_st
    ]
  .or base (exTuple wk (exTuple wk recBody))

private lemma siftStepCore_isFPC {k : ℕ} {wt : List VarSort}
    {φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb)}
    (hφ : IsFPC φ_mem) : IsFPC (siftStepCore φ_mem) := by
  have hθ : IsFO (siftThetaSlice (sig := sig) k wt) := predVar_isFO _ fun _ ↦ varAt_isFrag _ _
  have hR : IsFO (siftTableSliceF (sig := sig) k wt) := predVar_isFO _ fun _ ↦ varAt_isFrag _ _
  have hχ : IsFO (permInvCompFormula (siftThetaSlice (sig := sig) k wt) (siftTableSliceF k wt)) :=
    permInvCompFormula_isFO hθ hR
  refine or_isFPC (and_isFPC (weakenRightFormula_isFO _ _ (tupleZeroFormula_isFO k)).toIsFPC
    (predVar_isFO _ fun _ ↦ varAt_isFrag _ _).toIsFPC)
    (exTuple_isFPC (exTuple_isFPC (conjList_isFPC fun ψ hψ ↦ ?_)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact placeReplicate2_isFrag _ _ _ _ _ _ (tupleIsSuccFormula_isFO k).toIsFPC
  · exact placeReplicate_isFrag _ _ _ (tupleLtCardPowFormula_isFPC k)
  · exact placeReplicate_isFrag _ _ _ (tupleLtCardPowFormula_isFPC k)
  · exact (isPermGraphOfFormula_isFO hR).toIsFPC
  · exact substPred0_isFPC hχ.toIsFPC (liftSigRelToCtx_isFPC _ _ hφ)
  · exact applyFormulaTerms_isFrag hχ.toIsFPC fun _ ↦ varAt_isFrag _ _

/-- Inflationary fixed-point formula `siftEval(R, R_σ, μ, s, t)` defining the partial sifting
trace (`appendix.tex:43`). -/
def siftEvalFormula {k : ℕ} {wt : List VarSort}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb)) :
    FPOrdFormula sig (siftPredCtx k wt) (siftEvalWord k wt) :=
  .ifp (siftEvalWord k wt)
    (weakenRightFormula (siftEvalWord k wt) (siftEvalWord k wt) (siftStepCore φ_mem))
    (fun i ↦ .var i)

lemma siftEvalFormula_isFPC {k : ℕ} {wt : List VarSort}
    {φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb)}
    (hφ : IsFPC φ_mem) : IsFPC (siftEvalFormula φ_mem) :=
  ifp_isFPC (weakenRightFormula_isFPC _ _ (siftStepCore_isFPC hφ)) fun _ ↦ var_isFrag _

private def siftHasAtFormula {k : ℕ} {wt : List VarSort}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb)) :
    FPOrdFormula sig (siftPredCtx k wt) (List.replicate k .numb) :=
  exTuple (wt ++ wt)
    (castCtxFormula
      (by simp : (wt ++ wt) ++ (List.replicate k .numb ++ []) =
        (wt ++ wt) ++ List.replicate k .numb)
      (swapPrefixFormula (List.replicate k .numb) (wt ++ wt) []
        (castCtxFormula
          (by simp [siftEvalWord] :
            siftEvalWord k wt = List.replicate k .numb ++ ((wt ++ wt) ++ []))
          (siftEvalFormula φ_mem))))

private lemma siftHasAtFormula_isFPC {k : ℕ} {wt : List VarSort}
    {φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb)}
    (hφ : IsFPC φ_mem) : IsFPC (siftHasAtFormula φ_mem) :=
  exTuple_isFPC (castCtxFormula_isFPC _
    (swapPrefixFormula_isFPC _ _ _ (castCtxFormula_isFPC _ (siftEvalFormula_isFPC hφ))))

/-- Formula `siftLevel(R, R_σ, μ)` identifying the stopping row index `L ∈ {0, ..., |A|^k}` of
partial sifting (`SubgroupComputation.tex:108-110`, `appendix.tex:68-71`). -/
def siftLevelFormula {k : ℕ} {wt : List VarSort}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb)) :
    FPOrdFormula sig (siftPredCtx k wt) (List.replicate k .numb) :=
  .and (siftHasAtFormula φ_mem) (.not (exTuple (List.replicate k .numb) (.and
    (tupleIsPredFormula k)
    (weakenRightFormula (List.replicate k .numb) (List.replicate k .numb)
      (siftHasAtFormula φ_mem)))))

lemma siftLevelFormula_isFPC {k : ℕ} {wt : List VarSort}
    {φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb)}
    (hφ : IsFPC φ_mem) : IsFPC (siftLevelFormula φ_mem) :=
  and_isFPC (siftHasAtFormula_isFPC hφ) (not_isFPC (exTuple_isFPC (and_isFPC
    (tupleIsPredFormula_isFO k).toIsFPC
    (weakenRightFormula_isFPC _ _ (siftHasAtFormula_isFPC hφ)))))

/-- Formula `siftRes(R, R_σ, s, t)` defining the graph of the last permutation `g_L` reached by
partial sifting (`SubgroupComputation.tex:108-114`, `appendix.tex:75`). -/
def siftResFormula {k : ℕ} {wt : List VarSort}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb)) :
    FPOrdFormula sig (siftPredCtx k wt) (wt ++ wt) :=
  let wk := List.replicate k VarSort.numb
  exTuple wk (.and (weakenRightFormula wk (wt ++ wt) (siftLevelFormula φ_mem))
    (siftEvalFormula φ_mem))

lemma siftResFormula_isFPC {k : ℕ} {wt : List VarSort}
    {φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb)}
    (hφ : IsFPC φ_mem) : IsFPC (siftResFormula φ_mem) :=
  exTuple_isFPC (and_isFPC (weakenRightFormula_isFPC _ _ (siftLevelFormula_isFPC hφ))
    (siftEvalFormula_isFPC hφ))

/-- Bounded row-permutation sets `rowSet i` (`i < |A|^k`) extracted from `R_rel` for logical partial
sifting (`appendix.tex:40-66`). -/
abbrev siftRowSet {A : Type u} [Fintype A] {k : ℕ} {wt : List VarSort}
    (R_rel : Tuple A (psgsTableWord k wt) → Prop) :
    Fin ((Fintype.card A) ^ k) → Set (Equiv.Perm (Tuple A wt)) :=
  fun i ↦
    {τ | ∃ ν : Tuple A (List.replicate k .numb), numbTupleVal ν < (Fintype.card A) ^ k ∧
      IsPermGraph (psgsTableSlice R_rel (natToNumbTuple A k i.val) ν) τ}

/-- Next-subgroup membership predicate `inNext i ρ` (`i < |A|^k`) induced by `φ_mem` during logical
partial sifting (`appendix.tex:40-66`). -/
noncomputable abbrev siftInNext {A : Type u} [Fintype A] [TypedStructure sig A]
    {k : ℕ} {wt : List VarSort}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb)) :
    Fin ((Fintype.card A) ^ k) → Equiv.Perm (Tuple A wt) → Prop :=
  fun i ρ ↦
    @evalFormula (sigExtendRel sig (wt ++ wt)) A _
      (structExtendRel (permGraphTuple ρ)) [] _ PredAssign.nil φ_mem
      (natToNumbTuple A k i.val)

/-- Distinct-coset uniqueness condition on row entries of `R_rel` along reached partial-sifting
states of `σ` (`appendix.tex:40-66`). -/
abbrev SiftRowUnique {A : Type u} [Fintype A] [TypedStructure sig A] {k : ℕ} {wt : List VarSort}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb))
    (R_rel : Tuple A (psgsTableWord k wt) → Prop) (σ : Equiv.Perm (Tuple A wt)) : Prop :=
  let d := (Fintype.card A) ^ k
  let rowSet := siftRowSet R_rel
  let inNext := siftInNext (A := A) φ_mem
  ∀ (i : Fin d) (g : Equiv.Perm (Tuple A wt)),
    partialSiftAt d rowSet inNext σ i.val = some g →
    ∀ (ν₁ ν₂ : Tuple A (List.replicate k .numb)) (τ₁ τ₂ : Equiv.Perm (Tuple A wt)),
      numbTupleVal ν₁ < d → numbTupleVal ν₂ < d →
      IsPermGraph (psgsTableSlice R_rel (natToNumbTuple A k i.val) ν₁) τ₁ →
      IsPermGraph (psgsTableSlice R_rel (natToNumbTuple A k i.val) ν₂) τ₂ →
      inNext i (τ₁⁻¹ * g) → inNext i (τ₂⁻¹ * g) → τ₁ = τ₂

/-- Second-order predicate assignment `[R_rel, graph(σ)]` for logical partial sifting. -/
abbrev siftPredAssign {A : Type u} [Fintype A] {k : ℕ} {wt : List VarSort}
    (R_rel : Tuple A (psgsTableWord k wt) → Prop) (σ : Equiv.Perm (Tuple A wt)) :
    PredAssign A (siftPredCtx k wt) :=
  PredAssign.cons R_rel (PredAssign.cons (permGraphTuple σ) PredAssign.nil)

/-- Semantics of `siftEvalFormula`: under distinct cosets in each row `i < |A|^k` of `R_rel` along
reached sifting states `g`, `siftEvalFormula` evaluates at `(μ, s, t)` to `g_m s = t` when
`partialSiftAt` reaches `m = numbTupleVal μ` with `some g_m`, and `False` otherwise
(`appendix.tex:40-66`). -/
theorem evalFormula_siftEvalFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    {k : ℕ} (hk : 1 ≤ k) {wt : List VarSort}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb))
    (R_rel : Tuple A (psgsTableWord k wt) → Prop)
    (σ : Equiv.Perm (Tuple A wt))
    (hRowUnique : SiftRowUnique φ_mem R_rel σ)
    (μ : Tuple A (List.replicate k .numb)) (s t : Tuple A wt) :
    evalFormula A (siftPredAssign R_rel σ) (siftEvalFormula φ_mem)
      (appendTuple μ (appendTuple s t)) ↔
      ∃ g : Equiv.Perm (Tuple A wt),
        partialSiftAt ((Fintype.card A) ^ k) (siftRowSet R_rel) (siftInNext (A := A) φ_mem) σ
          (numbTupleVal μ) = some g ∧ g s = t := by
  let d := (Fintype.card A) ^ k
  let wk := List.replicate k VarSort.numb
  let wE := siftEvalWord k wt
  let rowSet := siftRowSet R_rel
  let inNext := siftInNext (A := A) φ_mem
  let I := siftPredAssign R_rel σ
  let F : (Tuple A wE → Prop) → Tuple A wE → Prop :=
    fun Θ a ↦ evalFormula A (PredAssign.cons Θ I) (siftStepCore φ_mem) a
  have hF_step : ∀ (Θ : Tuple A wE → Prop) (μ' : Tuple A wk) (s' t' : Tuple A wt),
      F Θ (appendTuple μ' (appendTuple s' t')) ↔
        (numbTupleVal μ' = 0 ∧ σ s' = t') ∨
        ∃ (μ_prev ν : Tuple A wk),
          numbTupleVal μ_prev + 1 = numbTupleVal μ' ∧
          numbTupleVal μ_prev < d ∧
          numbTupleVal ν < d ∧
          (∃ τ, IsPermGraph (psgsTableSlice R_rel μ_prev ν) τ) ∧
          @evalFormula (sigExtendRel sig (wt ++ wt)) A _
            (structExtendRel (fun xy ↦ ∃ z : Tuple A wt,
              Θ (appendTuple μ_prev (appendTuple (splitTupleLeft xy) z)) ∧
              psgsTableSlice R_rel μ_prev ν (appendTuple (splitTupleRight xy) z)))
            [] wk PredAssign.nil φ_mem μ_prev ∧
          (∃ z : Tuple A wt,
            Θ (appendTuple μ_prev (appendTuple s' z)) ∧
            psgsTableSlice R_rel μ_prev ν (appendTuple t' z)) := by
    intro Θ μ' s' t'
    let I' := PredAssign.cons Θ I
    dsimp only [F, siftStepCore]
    rw [evalFormula_or, evalFormula_and, evalFormula_weakenRightFormula,
      evalFormula_tupleZeroFormula]
    refine or_congr (and_congr Iff.rfl ?_) ?_
    · rw [evalFormula_predVar]
      refine Iff.trans (iff_of_eq (congrArg (permGraphTuple σ) ?_)) (permGraphTuple_append σ s' t')
      funext i
      exact evalTerm_varAt_heq (sig := sig) A I' _ _ _
        (appendTuple_get_right_heq μ' (appendTuple s' t') (j := i) (by simp [wk]))
    simp only [evalFormula_exTuple]
    refine ⟨?_, ?_⟩
    · rintro ⟨ν, μ_prev, hconj⟩
      simp only [evalFormula_conjList, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hconj
      rcases hconj with ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩
      let u := appendTuple μ_prev (appendTuple ν (appendTuple μ' (appendTuple s' t')))
      have hμp : ∀ i : Fin k, HEq (u ⟨0 + i.val, by simp [wk]; omega⟩)
          (μ_prev ⟨i.val, by simp⟩) := fun i ↦
        appendTuple_get_left_heq μ_prev _ (Nat.zero_add i.val)
      have hν : ∀ i : Fin k, HEq (u ⟨k + i.val, by simp [wk]; omega⟩)
          (ν ⟨i.val, by simp⟩) := fun i ↦ heq_b1 μ_prev ν _ (by simp)
      have hμ' : ∀ i : Fin k, HEq (u ⟨2 * k + i.val, by simp [wk]; omega⟩)
          (μ' ⟨i.val, by simp [wk]⟩) := fun i ↦
        heq_b2 μ_prev ν μ' (appendTuple s' t') (j := ⟨i.val, by simp [wk]⟩) (by simp; omega)
      rw [evalFormula_placeReplicate2 I' (tupleIsSuccFormula (sig := sig) k) 0 (2 * k) _ _ _ _ u
          μ_prev μ' hμp hμ',
        evalFormula_tupleIsSuccFormula] at hc1
      rw [evalFormula_placeReplicate I' (tupleLtCardPowFormula (sig := sig) k) 0 _ _ u μ_prev hμp,
        evalFormula_tupleLtCardPowFormula] at hc2
      rw [evalFormula_placeReplicate I' (tupleLtCardPowFormula (sig := sig) k) k _ _ u ν hν,
        evalFormula_tupleLtCardPowFormula] at hc3
      rw [evalFormula_isPermGraphOfFormula A I' (siftTableSliceF k wt) u] at hc4
      rcases hc4 with ⟨τ, hτ⟩
      have hτ' : IsPermGraph (psgsTableSlice R_rel μ_prev ν) τ := fun a b ↦
        (eval_siftTableSliceF k wt Θ R_rel (permGraphTuple σ) (appendTuple a b) μ_prev ν μ'
          (appendTuple s' t')).symm.trans (hτ a b)
      rw [evalFormula_substPred0_liftSigRel] at hc5
      have hχeq : (fun xy : Tuple A (wt ++ wt) ↦ evalFormula A I'
          (permInvCompFormula (siftThetaSlice (sig := sig) k wt) (siftTableSliceF k wt))
          (appendTuple xy u)) =
          (fun xy : Tuple A (wt ++ wt) ↦ ∃ z : Tuple A wt,
            Θ (appendTuple μ_prev (appendTuple (splitTupleLeft xy) z)) ∧
            psgsTableSlice R_rel μ_prev ν (appendTuple (splitTupleRight xy) z)) := by
        funext xy; apply propext
        conv_lhs => rw [← appendTuple_splitTuple xy]
        rw [evalFormula_permInvCompFormula]
        refine exists_congr fun z ↦ and_congr ?_ ?_
        · exact eval_siftThetaSlice k wt Θ R_rel (permGraphTuple σ) _ μ_prev ν μ' _
        · exact eval_siftTableSliceF k wt Θ R_rel (permGraphTuple σ) _ μ_prev ν μ' _
      rw [hχeq] at hc5
      rw [evalFormula_applyFormulaTerms] at hc6
      have hts_eq : ∀ (hb : ∀ i, _) (hs : ∀ i, _),
          (fun i : Fin (wt ++ wt).length ↦
            evalTerm A I' (varAt (sig := sig) ⟨3 * k + i.val, hb i⟩ (hs i)) u) =
            appendTuple s' t' := fun hb hs ↦ funext fun i ↦
        evalTerm_varAt_heq (sig := sig) A I' ⟨3 * k + i.val, hb i⟩ (hs i) u (by
          have h2 : HEq (u ⟨3 * k + i.val, hb i⟩)
              (appendTuple μ' (appendTuple s' t') ⟨k + i.val, by
                have hi := i.isLt; simp [wk] at hi ⊢; omega⟩) :=
            (appendTuple_get_right_heq μ_prev _ (i := ⟨3 * k + i.val, hb i⟩)
                (j := ⟨2 * k + i.val, by
                  have hi := i.isLt; simp [wk] at hi ⊢; omega⟩) (by simp; omega)).trans
              (appendTuple_get_right_heq ν _ (j := ⟨k + i.val, by
                have hi := i.isLt; simp [wk] at hi ⊢; omega⟩) (by simp; omega))
          exact h2.trans (appendTuple_get_right_heq μ' (appendTuple s' t') (j := i) (by simp [wk])))
      rw [hts_eq, evalFormula_permInvCompFormula] at hc6
      rcases hc6 with ⟨z, hz1, hz2⟩
      exact ⟨μ_prev, ν, hc1, hc2, hc3, ⟨τ, hτ'⟩, hc5,
        ⟨z, (eval_siftThetaSlice k wt Θ R_rel (permGraphTuple σ) _ μ_prev ν μ' _).mp hz1,
          (eval_siftTableSliceF k wt Θ R_rel (permGraphTuple σ) _ μ_prev ν μ' _).mp hz2⟩⟩
    · rintro ⟨μ_prev, ν, hc1, hc2, hc3, ⟨τ, hτ⟩, hc5, ⟨z, hz1, hz2⟩⟩
      refine ⟨ν, μ_prev, ?_⟩
      rw [evalFormula_conjList]
      let u := appendTuple μ_prev (appendTuple ν (appendTuple μ' (appendTuple s' t')))
      have hμp : ∀ i : Fin k, HEq (u ⟨0 + i.val, by simp [wk]; omega⟩)
          (μ_prev ⟨i.val, by simp [wk]⟩) := fun i ↦
        appendTuple_get_left_heq μ_prev _ (Nat.zero_add i.val)
      have hν : ∀ i : Fin k, HEq (u ⟨k + i.val, by simp [wk]; omega⟩)
          (ν ⟨i.val, by simp [wk]⟩) := fun i ↦ heq_b1 μ_prev ν _ (by simp [wk])
      have hμ' : ∀ i : Fin k, HEq (u ⟨2 * k + i.val, by simp [wk]; omega⟩)
          (μ' ⟨i.val, by simp [wk]⟩) := fun i ↦
        heq_b2 μ_prev ν μ' (appendTuple s' t') (j := ⟨i.val, by simp [wk]⟩) (by simp [wk]; omega)
      intro ψ hψ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (evalFormula_placeReplicate2 I' (tupleIsSuccFormula k) 0 (2 * k) _ _ _ _ u
          μ_prev μ' hμp hμ').mpr ((evalFormula_tupleIsSuccFormula A I' k μ_prev μ').mpr hc1)
      · exact (evalFormula_placeReplicate I' (tupleLtCardPowFormula k) 0 _ _ u μ_prev hμp).mpr
          ((evalFormula_tupleLtCardPowFormula A I' k μ_prev).mpr hc2)
      · exact (evalFormula_placeReplicate I' (tupleLtCardPowFormula k) k _ _ u ν hν).mpr
          ((evalFormula_tupleLtCardPowFormula A I' k ν).mpr hc3)
      · refine (evalFormula_isPermGraphOfFormula A I' (siftTableSliceF k wt) u).mpr ⟨τ,
        fun a b ↦ ?_⟩
        exact (eval_siftTableSliceF k wt Θ R_rel (permGraphTuple σ) (appendTuple a b) μ_prev ν μ'
          (appendTuple s' t')).trans (hτ a b)
      · rw [evalFormula_substPred0_liftSigRel]
        have hχeq : (fun xy : Tuple A (wt ++ wt) ↦ evalFormula A I'
            (permInvCompFormula (siftThetaSlice (sig := sig) k wt) (siftTableSliceF k wt))
            (appendTuple xy u)) =
            (fun xy : Tuple A (wt ++ wt) ↦ ∃ z' : Tuple A wt,
              Θ (appendTuple μ_prev (appendTuple (splitTupleLeft xy) z')) ∧
              psgsTableSlice R_rel μ_prev ν (appendTuple (splitTupleRight xy) z')) := by
          funext xy; apply propext
          conv_lhs => rw [← appendTuple_splitTuple xy]
          rw [evalFormula_permInvCompFormula]
          refine exists_congr fun z' ↦ and_congr ?_ ?_
          · exact eval_siftThetaSlice k wt Θ R_rel (permGraphTuple σ) _ μ_prev ν μ' _
          · exact eval_siftTableSliceF k wt Θ R_rel (permGraphTuple σ) _ μ_prev ν μ' _
        rwa [hχeq]
      · rw [evalFormula_applyFormulaTerms]
        have hts_eq : ∀ (hb : ∀ i, _) (hs : ∀ i, _),
            (fun i : Fin (wt ++ wt).length ↦
              evalTerm A I' (varAt (sig := sig) ⟨3 * k + i.val, hb i⟩ (hs i)) u) =
              appendTuple s' t' := fun hb hs ↦ funext fun i ↦
          evalTerm_varAt_heq (sig := sig) A I' ⟨3 * k + i.val, hb i⟩ (hs i) u (by
            have h2 : HEq (u ⟨3 * k + i.val, hb i⟩)
                (appendTuple μ' (appendTuple s' t') ⟨k + i.val, by
                  have hi := i.isLt; simp [wk] at hi ⊢; omega⟩) :=
              (appendTuple_get_right_heq μ_prev _ (i := ⟨3 * k + i.val, hb i⟩)
                  (j := ⟨2 * k + i.val, by
                    have hi := i.isLt; simp [wk] at hi ⊢; omega⟩) (by simp [wk]; omega)).trans
                (appendTuple_get_right_heq ν _ (j := ⟨k + i.val, by
                  have hi := i.isLt; simp [wk] at hi ⊢; omega⟩) (by simp [wk]; omega))
            exact h2.trans (appendTuple_get_right_heq μ' (appendTuple s' t') (j :=
              i) (by simp [wk])))
        rw [hts_eq, evalFormula_permInvCompFormula]
        exact ⟨z, (eval_siftThetaSlice k wt Θ R_rel (permGraphTuple σ) _ μ_prev ν μ' _).mpr hz1,
          (eval_siftTableSliceF k wt Θ R_rel (permGraphTuple σ) _ μ_prev ν μ' _).mpr hz2⟩
  have hiter : ∀ (t_step : ℕ) (μ' : Tuple A wk) (s' t' : Tuple A wt),
      ifpIter F t_step (appendTuple μ' (appendTuple s' t')) ↔
        numbTupleVal μ' < t_step ∧
          ∃ g : Equiv.Perm (Tuple A wt),
            partialSiftAt d rowSet inNext σ (numbTupleVal μ') = some g ∧ g s' = t' := by
    intro t_step
    induction t_step with
    | zero => intro _ _ _; simp
    | succ t_step ih =>
      intro μ' s' t'
      rw [ifpIter_succ]
      rw [hF_step (ifpIter F t_step) μ' s' t', ih μ' s' t']
      constructor
      · rintro (⟨hlt, g, hg, hgst⟩ | ⟨h0, hσst⟩ |
          ⟨μ_prev, ν, hsucc, hμ_lt, hν_lt, ⟨τ, hτ⟩, hφm, ⟨z, hz1, hz2⟩⟩)
        · exact ⟨by omega, g, hg, hgst⟩
        · exact ⟨by omega, σ, by simp [h0], hσst⟩
        · obtain ⟨hlt_p, g_prev, hg_prev, hgz⟩ := (ih μ_prev s' z).mp hz1
          have hrel_eq : (fun xy : Tuple A (wt ++ wt) ↦ ∃ z' : Tuple A wt,
              ifpIter F t_step (appendTuple μ_prev (appendTuple (splitTupleLeft xy) z')) ∧
              psgsTableSlice R_rel μ_prev ν (appendTuple (splitTupleRight xy) z')) =
              permGraphTuple (τ⁻¹ * g_prev) := by
            funext xy; apply propext
            conv_lhs => rw [← appendTuple_splitTuple xy]
            conv_rhs => rw [← appendTuple_splitTuple xy]
            simp only [splitTupleLeft_appendTuple, splitTupleRight_appendTuple,
              permGraphTuple_append]
            constructor
            · rintro ⟨z', h1, h2⟩
              obtain ⟨_, g', hg', hg'z⟩ := (ih μ_prev _ z').mp h1
              have hgg : g' = g_prev := Option.some.inj (hg'.symm.trans hg_prev)
              subst hgg
              have hτt : τ (splitTupleRight xy) = z' := (hτ _ z').mp h2
              change τ⁻¹ (g' (splitTupleLeft xy)) = splitTupleRight xy
              rw [hg'z, ← hτt]; simp
            · intro heq
              refine ⟨g_prev (splitTupleLeft xy), (ih μ_prev _ _).mpr ⟨hlt_p, g_prev, hg_prev, rfl⟩,
                (hτ _ _).mpr ?_⟩
              rw [← heq]; simp
          rw [hrel_eq] at hφm
          have hμ_eq : natToNumbTuple A k (numbTupleVal μ_prev) = μ_prev :=
            natToNumbTuple_numbTupleVal μ_prev
          let idx : Fin d := ⟨numbTupleVal μ_prev, hμ_lt⟩
          have hτ_row : τ ∈ rowSet idx := ⟨ν, hν_lt, by simpa [idx, hμ_eq] using hτ⟩
          have hin_τ : inNext idx (τ⁻¹ * g_prev) := by
            dsimp only [inNext, siftInNext, idx]; rwa [hμ_eq]
          have hstep_some : partialSiftStep (rowSet idx) (inNext idx) g_prev =
              some (τ⁻¹ * g_prev) :=
            (partialSiftStep_eq_some_iff _ _ _ _).mpr ⟨τ, hτ_row, hin_τ,
              fun τ' ⟨ν', hν'_lt, hτ'⟩ hin' ↦
                hRowUnique idx g_prev hg_prev ν' ν τ' τ hν'_lt hν_lt hτ'
                  (by simpa [idx, hμ_eq] using hτ) hin' hin_τ,
              rfl⟩
          refine ⟨by omega, τ⁻¹ * g_prev, ?_, ?_⟩
          · rw [← hsucc, partialSiftAt_succ_of_lt rowSet inNext σ hμ_lt, hg_prev]
            exact hstep_some
          · have hτt : τ t' = z := (hτ t' z).mp hz2
            change τ⁻¹ (g_prev s') = t'
            rw [hgz, ← hτt]; simp
      · rintro ⟨hlt, g, hg, hgst⟩
        rcases Nat.eq_zero_or_pos (numbTupleVal μ') with h0 | hpos
        · rw [h0] at hg
          have hgσ : g = σ := Option.some.inj hg.symm
          exact Or.inr (Or.inl ⟨h0, hgσ ▸ hgst⟩)
        · by_cases hlt_prev : numbTupleVal μ' < t_step
          · exact Or.inl ⟨hlt_prev, g, hg, hgst⟩
          · have heq_t : numbTupleVal μ' = t_step := by omega
            obtain ⟨m_p, hm_p⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
            rw [hm_p] at hg
            by_cases hm_lt : m_p < d
            · rw [partialSiftAt_succ_of_lt rowSet inNext σ hm_lt] at hg
              cases hgp : partialSiftAt d rowSet inNext σ m_p with
              | none => rw [hgp] at hg; simp at hg
              | some g_prev =>
                rw [hgp] at hg
                dsimp only [Option.bind] at hg
                rw [partialSiftStep_eq_some_iff] at hg
                rcases hg with ⟨τ, ⟨ν, hν_lt, hτ⟩, hin_τ, _, hgeq⟩
                have hm_pow : m_p < (Fintype.card A + 1) ^ k :=
                  lt_trans hm_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega))
                let μ_prev := natToNumbTuple A k m_p
                have hμ_val : numbTupleVal μ_prev = m_p := numbTupleVal_natToNumbTuple hm_pow
                have hrel_eq : (fun xy : Tuple A (wt ++ wt) ↦ ∃ z' : Tuple A wt,
                    ifpIter F t_step (appendTuple μ_prev (appendTuple (splitTupleLeft xy) z')) ∧
                    psgsTableSlice R_rel μ_prev ν (appendTuple (splitTupleRight xy) z')) =
                    permGraphTuple (τ⁻¹ * g_prev) := by
                  funext xy; apply propext
                  conv_lhs => rw [← appendTuple_splitTuple xy]
                  conv_rhs => rw [← appendTuple_splitTuple xy]
                  simp only [splitTupleLeft_appendTuple, splitTupleRight_appendTuple,
                    permGraphTuple_append]
                  constructor
                  · rintro ⟨z', h1, h2⟩
                    obtain ⟨_, g', hg', hg'z⟩ := (ih μ_prev _ z').mp h1
                    rw [hμ_val] at hg'
                    have hgg : g' = g_prev := Option.some.inj (hg'.symm.trans hgp)
                    subst hgg
                    have hτt : τ (splitTupleRight xy) = z' := (hτ _ z').mp h2
                    change τ⁻¹ (g' (splitTupleLeft xy)) = splitTupleRight xy
                    rw [hg'z, ← hτt]; simp
                  · intro heq'
                    refine ⟨g_prev (splitTupleLeft xy),
                      (ih μ_prev _ _).mpr ⟨by omega, g_prev, by rwa [hμ_val], rfl⟩,
                      (hτ _ _).mpr ?_⟩
                    rw [← heq']; simp
                refine Or.inr (Or.inr ⟨μ_prev, ν, by omega, by rwa [hμ_val], hν_lt, ⟨τ, hτ⟩,
                  by rw [hrel_eq]; dsimp only [inNext, siftInNext, μ_prev]; exact hin_τ,
                  ⟨g_prev s', (ih μ_prev s' (g_prev s')).mpr
                    ⟨by omega, g_prev, by rwa [hμ_val], rfl⟩,
                    (hτ t' (g_prev s')).mpr (by rw [← hgst, ← hgeq]; simp)⟩⟩)
            · rw [partialSiftAt_succ_of_not_lt rowSet inNext σ hm_lt] at hg; cases hg
  simp only [siftEvalFormula, evalFormula_ifp, evalTerm_var]
  have hweaken : ifpIter (fun Θ a ↦ evalFormula A (PredAssign.cons Θ I)
        (weakenRightFormula wE wE (siftStepCore φ_mem))
        (appendTuple a (appendTuple μ (appendTuple s t))))
        (Fintype.card (Tuple A wE)) (appendTuple μ (appendTuple s t)) ↔
      ifpIter F (Fintype.card (Tuple A wE)) (appendTuple μ (appendTuple s t)) := by
    refine ifpIter_equiv (Equiv.refl _) _ _ (fun X Y hXY a ↦ ?_) _ _
    rw [show Y = X from funext fun x ↦ propext (hXY x)]
    exact evalFormula_weakenRightFormula A (PredAssign.cons X I) wE wE (siftStepCore φ_mem) a _
  rw [hweaken, ifpIter_card_eq_exists]
  constructor
  · rintro ⟨t_step, ht⟩
    exact ((hiter t_step μ s t).mp ht).2
  · intro ⟨g, hg, hgst⟩
    exact ⟨numbTupleVal μ + 1, (hiter (numbTupleVal μ + 1) μ s t).mpr
      ⟨Nat.lt_succ_self _, g, hg, hgst⟩⟩

/-- Casting `appendTuple x nilTuple` along `w ++ [] = w` recovers `x`. -/
lemma cast_appendTuple_nil {A : Type u} [Fintype A] {w : List VarSort}
    (h : w ++ [] = w) (x : Tuple A w) :
    cast (congrArg (Tuple A) h) (appendTuple x nilTuple) = x := by
  ext i
  let i' : Fin (w ++ []).length :=
    ⟨i.val, by rw [List.length_append]; exact Nat.lt_add_right 0 i.isLt⟩
  exact eq_of_heq ((cast_tuple_heq h (appendTuple x nilTuple) i).trans
    (appendTuple_get_left_heq x nilTuple (i := i') (j := i) rfl))

/-- Semantics of `siftLevelFormula`: on any nonempty domain `A` with `1 ≤ k`, `siftLevelFormula`
holds at `μ` iff `numbTupleVal μ` equals `partialSiftLevel` (`SubgroupComputation.tex:110`,
`appendix.tex:68-71`). -/
theorem evalFormula_siftLevelFormula (A : Type u) [Fintype A] [TypedStructure sig A] [Nonempty A]
    {k : ℕ} (hk : 1 ≤ k) {wt : List VarSort}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb))
    (R_rel : Tuple A (psgsTableWord k wt) → Prop)
    (σ : Equiv.Perm (Tuple A wt))
    (hRowUnique : SiftRowUnique φ_mem R_rel σ)
    (μ : Tuple A (List.replicate k .numb)) :
    evalFormula A (siftPredAssign R_rel σ) (siftLevelFormula φ_mem) μ ↔
      numbTupleVal μ = partialSiftLevel ((Fintype.card A) ^ k) (siftRowSet R_rel)
        (siftInNext (A := A) φ_mem) σ := by
  let wk := List.replicate k VarSort.numb
  let I := siftPredAssign R_rel σ
  obtain ⟨s₀⟩ := tuple_nonempty_of_nonempty (A := A) wt
  have hEq1 : (wt ++ wt) ++ (List.replicate k .numb ++ []) = (wt ++ wt) ++ List.replicate k .numb :=
    by simp
  have hEq2 : siftEvalWord k wt = List.replicate k .numb ++ ((wt ++ wt) ++ []) :=
    by simp [siftEvalWord]
  have hhas : ∀ ν : Tuple A wk,
      evalFormula A (siftPredAssign R_rel σ) (siftHasAtFormula φ_mem) ν ↔
      (partialSiftAt ((Fintype.card A) ^ k) (siftRowSet R_rel) (siftInNext (A := A) φ_mem) σ
        (numbTupleVal ν)).isSome := by
    intro ν
    rw [siftHasAtFormula, evalFormula_exTuple]
    have h1 : (∃ st : Tuple A (wt ++ wt), evalFormula A I
        (castCtxFormula hEq1 (swapPrefixFormula (List.replicate k .numb) (wt ++ wt) []
          (castCtxFormula hEq2 (siftEvalFormula φ_mem)))) (appendTuple st ν)) ↔
        ∃ st : Tuple A (wt ++ wt), evalFormula A I (siftEvalFormula φ_mem) (appendTuple ν st) := by
      refine exists_congr fun st ↦ ?_
      rw [evalFormula_castCtxFormula]
      have hnil : cast (congrArg (Tuple A) hEq1.symm) (appendTuple st ν) =
          appendTuple st (appendTuple ν nilTuple) := by
        ext i
        let i0 : Fin ((wt ++ wt) ++ wk).length :=
          ⟨i.val, by have := i.isLt; simp only [wk, List.length_append] at this ⊢; omega⟩
        refine eq_of_heq ((cast_tuple_heq hEq1.symm (appendTuple st ν) i).trans ?_)
        by_cases hlt : i.val < (wt ++ wt).length
        · exact (appendTuple_get_left_heq st ν (i := i0) (j := ⟨i.val, hlt⟩) rfl).trans
            (appendTuple_get_left_heq st (appendTuple ν nilTuple) (i := i)
              (j := ⟨i.val, hlt⟩) rfl).symm
        · have hi := i.isLt
          simp only [List.length_append, List.length_replicate, List.length_nil] at hi hlt
          let jr : Fin (List.replicate k VarSort.numb ++ []).length :=
            ⟨i.val - (wt.length + wt.length),
              by simp only [List.length_append, List.length_replicate, List.length_nil]; omega⟩
          let j : Fin wk.length :=
            ⟨i.val - (wt.length + wt.length), by simp only [wk, List.length_replicate]; omega⟩
          exact (appendTuple_get_right_heq st ν (i := i0) (j := j)
              (by dsimp only [i0, j]; simp only [List.length_append]; omega)).trans
            ((appendTuple_get_right_heq st (appendTuple ν nilTuple) (i := i) (j := jr)
                (by dsimp only [jr]; simp only [List.length_append]; omega)).trans
              (appendTuple_get_left_heq ν nilTuple (i := jr) (j := j) rfl)).symm
      rw [hnil, evalFormula_swapPrefixFormula, evalFormula_castCtxFormula]
      have hcast : cast (congrArg (Tuple A) hEq2.symm)
          (appendTuple ν (appendTuple st nilTuple)) = appendTuple ν st := by
        ext i
        let i0 : Fin (List.replicate k VarSort.numb ++ ((wt ++ wt) ++ [])).length :=
          ⟨i.val, by
            have := i.isLt
            simp only [siftEvalWord, List.length_append, List.length_replicate] at this ⊢
            omega⟩
        refine eq_of_heq
          ((cast_tuple_heq hEq2.symm (appendTuple ν (appendTuple st nilTuple)) i).trans ?_)
        by_cases hlt : i.val < wk.length
        · exact (appendTuple_get_left_heq ν (appendTuple st nilTuple)
              (i := i0) (j := ⟨i.val, hlt⟩) rfl).trans
            (appendTuple_get_left_heq ν st (i := i) (j := ⟨i.val, hlt⟩) rfl).symm
        · have hi := i.isLt
          simp only [siftEvalWord, wk, List.length_append, List.length_replicate] at hi hlt
          let jr : Fin ((wt ++ wt) ++ []).length :=
            ⟨i.val - k, by simp only [List.length_append]; omega⟩
          let j : Fin (wt ++ wt).length := ⟨i.val - k, by simp only [List.length_append]; omega⟩
          exact ((appendTuple_get_right_heq ν (appendTuple st nilTuple) (i := i0) (j := jr)
              (by dsimp only [i0, jr]; simp only [wk, List.length_replicate]; omega)).trans
            (appendTuple_get_left_heq st nilTuple (i := jr) (j := j) rfl)).trans
            (appendTuple_get_right_heq ν st (i := i) (j := j)
              (by dsimp only [j]; simp only [wk, List.length_replicate]; omega)).symm
      rw [hcast]
    rw [h1]
    constructor
    · rintro ⟨st, hst⟩
      conv at hst => arg 4; rw [← appendTuple_splitTuple st]
      obtain ⟨g, hg, _⟩ := (evalFormula_siftEvalFormula A hk φ_mem R_rel σ hRowUnique ν _ _).mp hst
      rw [hg]; rfl
    · intro hsome
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hsome
      exact ⟨appendTuple s₀ (g s₀),
        (evalFormula_siftEvalFormula A hk φ_mem R_rel σ hRowUnique ν s₀ (g s₀)).mpr ⟨g, hg, rfl⟩⟩
  simp only [siftLevelFormula, evalFormula_and, evalFormula_not, evalFormula_exTuple,
    evalFormula_tupleIsPredFormula, evalFormula_weakenRightFormula, hhas]
  have hsp := partialSiftLevel_spec ((Fintype.card A) ^ k) (siftRowSet R_rel)
    (siftInNext (A := A) φ_mem) σ
  constructor
  · rintro ⟨hsome, hno⟩
    have hle : numbTupleVal μ ≤ partialSiftLevel ((Fintype.card A) ^ k) (siftRowSet R_rel)
        (siftInNext (A := A) φ_mem) σ := by
      by_contra hgt
      have hnone := hsp.2 (numbTupleVal μ) (Nat.lt_of_not_le hgt)
      rw [hnone] at hsome; simp at hsome
    by_contra hne
    have hlt := lt_of_le_of_ne hle hne
    have hL_le := partialSiftLevel_le ((Fintype.card A) ^ k) (siftRowSet R_rel)
      (siftInNext (A := A) φ_mem) σ
    have hnext_lt : numbTupleVal μ + 1 < (Fintype.card A + 1) ^ k :=
      lt_of_le_of_lt (show numbTupleVal μ + 1 ≤ (Fintype.card A) ^ k by omega)
        (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega))
    let μ_next := natToNumbTuple A k (numbTupleVal μ + 1)
    apply hno
    refine ⟨μ_next, (numbTupleVal_natToNumbTuple hnext_lt).symm, ?_⟩
    rw [numbTupleVal_natToNumbTuple hnext_lt]
    exact hsp.1 (numbTupleVal μ + 1) hlt
  · intro heq
    refine ⟨heq ▸ hsp.1 _ le_rfl, ?_⟩
    rintro ⟨μ_next, hs, hsome_next⟩
    have hnone := hsp.2 (numbTupleVal μ_next) (by omega)
    rw [hnone] at hsome_next; simp at hsome_next

/-- Semantics of `siftResFormula`: on any nonempty domain `A` with `1 ≤ k`, `siftResFormula`
defines `graph(partialSiftRes ...)` (`SubgroupComputation.tex:111-114`, `appendix.tex:75`). -/
theorem evalFormula_siftResFormula (A : Type u) [Fintype A] [TypedStructure sig A] [Nonempty A]
    {k : ℕ} (hk : 1 ≤ k) {wt : List VarSort}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb))
    (R_rel : Tuple A (psgsTableWord k wt) → Prop)
    (σ : Equiv.Perm (Tuple A wt))
    (hRowUnique : SiftRowUnique φ_mem R_rel σ) :
    IsPermGraph (fun st ↦ evalFormula A (siftPredAssign R_rel σ) (siftResFormula φ_mem) st)
      (partialSiftRes ((Fintype.card A) ^ k) (siftRowSet R_rel) (siftInNext (A := A) φ_mem) σ) := by
  intro s t
  simp only [siftResFormula, evalFormula_exTuple, evalFormula_and, evalFormula_weakenRightFormula]
  have hL_lt : partialSiftLevel ((Fintype.card A) ^ k) (siftRowSet R_rel)
      (siftInNext (A := A) φ_mem) σ < (Fintype.card A + 1) ^ k :=
    lt_of_le_of_lt (partialSiftLevel_le _ _ _ _)
      (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega))
  constructor
  · rintro ⟨μ, hL, heval⟩
    rw [evalFormula_siftLevelFormula A hk φ_mem R_rel σ hRowUnique μ] at hL
    obtain ⟨g, hg, hgst⟩ :=
      (evalFormula_siftEvalFormula A hk φ_mem R_rel σ hRowUnique μ s t).mp heval
    rw [hL, partialSiftAt_level_eq_some] at hg
    exact (Option.some.inj hg) ▸ hgst
  · intro hres
    refine ⟨natToNumbTuple A k (partialSiftLevel _ (siftRowSet R_rel) (siftInNext (A :=
      A) φ_mem) σ),
      ?_, ?_⟩
    · rw [evalFormula_siftLevelFormula A hk φ_mem R_rel σ hRowUnique]
      exact numbTupleVal_natToNumbTuple hL_lt
    · refine (evalFormula_siftEvalFormula A hk φ_mem R_rel σ hRowUnique _ s t).mpr
        ⟨partialSiftRes _ (siftRowSet R_rel) (siftInNext (A := A) φ_mem) σ, ?_, hres⟩
      rw [numbTupleVal_natToNumbTuple hL_lt]
      exact partialSiftAt_level_eq_some _ _ _ σ

/-- **Lemma (`lem:fpc_sift`, `SubgroupComputation.tex:106-115`)**: for any membership formula
`φ_mem` (with `siftLevelFormula` and `siftResFormula` in `FPC` whenever `φ_mem` is in `FPC`, and
in `FP + ord` in general), `siftLevelFormula` defines the exact stopping level `partialSiftLevel`
and `siftResFormula` defines the graph of `partialSiftRes`. -/
theorem lem_fpc_sift {k : ℕ} (hk : 1 ≤ k) {wt : List VarSort}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb)) :
    (IsFPC φ_mem → IsFPC (siftLevelFormula φ_mem) ∧ IsFPC (siftResFormula φ_mem)) ∧
    ∀ (A : Type u) [Fintype A] [TypedStructure sig A] [Nonempty A]
      (R_rel : Tuple A (psgsTableWord k wt) → Prop)
      (σ : Equiv.Perm (Tuple A wt)),
      SiftRowUnique φ_mem R_rel σ →
      (∀ μ : Tuple A (List.replicate k .numb),
        evalFormula A (siftPredAssign R_rel σ) (siftLevelFormula φ_mem) μ ↔
          numbTupleVal μ = partialSiftLevel ((Fintype.card A) ^ k) (siftRowSet R_rel)
            (siftInNext (A := A) φ_mem) σ) ∧
      IsPermGraph (fun st ↦ evalFormula A (siftPredAssign R_rel σ) (siftResFormula φ_mem) st)
        (partialSiftRes ((Fintype.card A) ^ k) (siftRowSet R_rel)
          (siftInNext (A := A) φ_mem) σ) :=
  ⟨fun hφ ↦ ⟨siftLevelFormula_isFPC hφ, siftResFormula_isFPC hφ⟩,
    fun A _ _ _ R_rel σ hU ↦
      ⟨evalFormula_siftLevelFormula A hk φ_mem R_rel σ hU,
       evalFormula_siftResFormula A hk φ_mem R_rel σ hU⟩⟩

/-- Second-order context `[psgsTableWord k wt, psgsListWord r wt, wt ++ wt]` for `[R, S, R_σ]` in
`siftBoolFormula` and `insListFormula`. -/
abbrev psgsFullPredCtx (k r : ℕ) (wt : List VarSort) : List (List VarSort) :=
  [psgsTableWord k wt, psgsListWord r wt, wt ++ wt]

/-- Lift a formula in `siftPredCtx k wt` (`[R, R_σ]`) to `psgsFullPredCtx k r wt`
(`[R, S, R_σ]`). -/
def liftSiftToFullCtx (k r : ℕ) (wt : List VarSort) {Γ : List VarSort}
    (φ : FPOrdFormula sig (siftPredCtx k wt) Γ) :
    FPOrdFormula sig (psgsFullPredCtx k r wt) Γ :=
  mapPredFormula
    (fun j ↦ match j with | ⟨0, _⟩ => ⟨0, by simp⟩ | ⟨1, _⟩ => ⟨2, by simp⟩)
    (fun ⟨jv, hj⟩ ↦ by
      rcases jv with _ | _ | n
      · rfl
      · rfl
      · simp at hj) φ

lemma evalFormula_liftSiftToFullCtx (A : Type u) [Fintype A] [TypedStructure sig A]
    (k r : ℕ) (wt : List VarSort) {Γ : List VarSort}
    (R_rel : Tuple A (psgsTableWord k wt) → Prop)
    (S_rel : Tuple A (psgsListWord r wt) → Prop)
    (R_σ : Tuple A (wt ++ wt) → Prop)
    (φ : FPOrdFormula sig (siftPredCtx k wt) Γ) (v : Tuple A Γ) :
    evalFormula A
        (PredAssign.cons R_rel (PredAssign.cons S_rel (PredAssign.cons R_σ PredAssign.nil)))
        (liftSiftToFullCtx k r wt φ) v ↔
      evalFormula A (PredAssign.cons R_rel (PredAssign.cons R_σ PredAssign.nil)) φ v :=
  evalFormula_mapPredFormula A _ _ _ _
    (fun ⟨jv, hj⟩ _ ↦ by
      rcases jv with _ | _ | n
      · exact Iff.rfl
      · exact Iff.rfl
      · simp at hj) φ v

lemma liftSiftToFullCtx_isFPC {k r : ℕ} {wt : List VarSort} {Γ : List VarSort}
    {φ : FPOrdFormula sig (siftPredCtx k wt) Γ} (hφ : IsFPC φ) :
    IsFPC (liftSiftToFullCtx k r wt φ) := by
  unfold liftSiftToFullCtx
  exact mapPredFormula_isFrag _ _ hφ

/-- Boolean membership sentence `siftBool(R, S, R_σ)` in `FP + ord` testing `σ ∈ K_0` on a PSGS
representation `(R, S)` (`SubgroupComputation.tex:126`). -/
def siftBoolFormula {k r : ℕ} {wt : List VarSort}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb)) :
    FPOrdFormula sig (psgsFullPredCtx k r wt) [] :=
  let wk := List.replicate k VarSort.numb
  let wS := psgsListWord r wt
  let reachedEnd : FPOrdFormula sig (psgsFullPredCtx k r wt) [] :=
    exTuple wk (castCtxFormula (List.append_nil _).symm (.and
      (tupleEqCardPowFormula k)
      (liftSiftToFullCtx k r wt (siftLevelFormula φ_mem))))
  let S_pred : FPOrdFormula sig (psgsFullPredCtx k r wt) (wS ++ []) :=
    castCtxFormula (List.append_nil _).symm (.predVar ⟨1, by simp⟩ fun i ↦ .var i)
  let res_pred : FPOrdFormula sig (psgsFullPredCtx k r wt) ((wt ++ wt) ++ []) :=
    castCtxFormula (List.append_nil _).symm (liftSiftToFullCtx k r wt (siftResFormula φ_mem))
  .and reachedEnd (memClosureOrdF (wp := List.replicate r .numb) (wt := wt) S_pred res_pred)

/-- Trace invariant for partial sifting of `σ ∈ G_0` against a PSGS prototype `(R_rel, S_rel)` for
`K_j = K_0 ⊓ G_j`: every reached state `g_m` lies in `G_m`, satisfies `σ ∈ ⟨K_0, g_m⟩` and
`g_m ∈ ⟨K_0, σ⟩`, and `hRowUnique` holds automatically. -/
theorem partialSift_prototype_trace (A : Type u) [Fintype A] [TypedStructure sig A] [Nonempty A]
    {k r m_cnt : ℕ} {wt : List VarSort}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb))
    {G_chain K_chain : Fin ((Fintype.card A) ^ k + 1) → Subgroup (Equiv.Perm (Tuple A wt))}
    (hWit : ∀ (i : Fin ((Fintype.card A) ^ k)) (ρ : Equiv.Perm (Tuple A wt)),
      ρ ∈ G_chain i.castSucc →
        (ρ ∈ G_chain i.succ ↔
          @evalFormula (sigExtendRel sig (wt ++ wt)) A _
            (structExtendRel (permGraphTuple ρ)) [] _ PredAssign.nil φ_mem
            (natToNumbTuple A k i.val)))
    (hKG : ∀ j : Fin ((Fintype.card A) ^ k + 1), K_chain j = K_chain 0 ⊓ G_chain j)
    {R_rel : Tuple A (psgsTableWord k wt) → Prop}
    {S_rel : Tuple A (psgsListWord r wt) → Prop}
    (hP : RepresentsPSGSPrototypeCount k r m_cnt K_chain R_rel S_rel)
    {σ : Equiv.Perm (Tuple A wt)} (hσG : σ ∈ G_chain 0) :
    let d := (Fintype.card A) ^ k
    let rowSet := siftRowSet R_rel
    let inNext := siftInNext (A := A) φ_mem
    (∀ (i : Fin d) (g : Equiv.Perm (Tuple A wt)),
      partialSiftAt d rowSet inNext σ i.val = some g →
      ∀ (ν₁ ν₂ : Tuple A (List.replicate k .numb)) (τ₁ τ₂ : Equiv.Perm (Tuple A wt)),
        numbTupleVal ν₁ < d → numbTupleVal ν₂ < d →
        IsPermGraph (psgsTableSlice R_rel (natToNumbTuple A k i.val) ν₁) τ₁ →
        IsPermGraph (psgsTableSlice R_rel (natToNumbTuple A k i.val) ν₂) τ₂ →
        inNext i (τ₁⁻¹ * g) → inNext i (τ₂⁻¹ * g) → τ₁ = τ₂) ∧
    (∀ (m : ℕ) (hm : m ≤ d) (g : Equiv.Perm (Tuple A wt)),
      partialSiftAt d rowSet inNext σ m = some g →
        g ∈ G_chain ⟨m, Nat.lt_succ_of_le hm⟩ ∧
        ∃ k_elem ∈ K_chain 0, σ = k_elem * g) := by
  let d := (Fintype.card A) ^ k
  let rowSet := siftRowSet R_rel
  let inNext := siftInNext (A := A) φ_mem
  have hK_le_G : ∀ j : Fin (d + 1), K_chain j ≤ G_chain j := fun j ↦ by
    rw [hKG j]; exact inf_le_right
  have hrow_in_K : ∀ (i : Fin d) (ν : Tuple A (List.replicate k .numb))
      (τ : Equiv.Perm (Tuple A wt)),
      IsPermGraph (psgsTableSlice R_rel (natToNumbTuple A k i.val) ν) τ →
        τ ∈ K_chain i.castSucc := by
    intro i ν τ hτ
    obtain ⟨c, _, _, hocc, hemp, _, _⟩ := hP.row_seg i
    by_cases hlt : numbTupleVal ν < c
    · obtain ⟨τ', hτ'K, hτ'⟩ := hocc ν hlt
      exact (isPermGraph_unique hτ hτ') ▸ hτ'K
    · obtain ⟨s₀⟩ := tuple_nonempty_of_nonempty (A := A) wt
      exact False.elim (hemp ν (Nat.le_of_not_lt hlt) (appendTuple s₀ (τ s₀))
        ((hτ s₀ (τ s₀)).mpr rfl))
  have htrace : ∀ (m : ℕ) (hm : m ≤ d) (g : Equiv.Perm (Tuple A wt)),
      partialSiftAt d rowSet inNext σ m = some g →
        g ∈ G_chain ⟨m, Nat.lt_succ_of_le hm⟩ ∧
        ∃ k_elem ∈ K_chain 0, σ = k_elem * g := by
    intro m
    induction m with
    | zero =>
      intro _ g hg
      have hgσ : g = σ := Option.some.inj hg.symm
      subst hgσ
      exact ⟨hσG, 1, (K_chain 0).one_mem, (one_mul _).symm⟩
    | succ m ih =>
      intro hm g hg
      have hm_lt : m < d := hm
      rw [partialSiftAt_succ_of_lt rowSet inNext σ hm_lt] at hg
      cases hgp : partialSiftAt d rowSet inNext σ m with
      | none => rw [hgp] at hg; simp at hg
      | some g_prev =>
        rw [hgp] at hg
        dsimp only [Option.bind] at hg
        rw [partialSiftStep_eq_some_iff] at hg
        obtain ⟨hgpG, k₀, hk₀, hσk⟩ := ih (Nat.le_of_lt hm_lt) g_prev hgp
        rcases hg with ⟨τ, ⟨ν, _, hτ⟩, hin_τ, _, rfl⟩
        have hτK : τ ∈ K_chain ⟨m, Nat.lt_succ_of_lt hm_lt⟩ := hrow_in_K ⟨m, hm_lt⟩ ν τ hτ
        have hτG : τ ∈ G_chain ⟨m, Nat.lt_succ_of_lt hm_lt⟩ := hK_le_G _ hτK
        have hprodG : τ⁻¹ * g_prev ∈ G_chain ⟨m, Nat.lt_succ_of_lt hm_lt⟩ :=
          (G_chain _).mul_mem ((G_chain _).inv_mem hτG) hgpG
        have hnextG : τ⁻¹ * g_prev ∈ G_chain ⟨m + 1, Nat.succ_lt_succ hm_lt⟩ :=
          (hWit ⟨m, hm_lt⟩ _ hprodG).mpr hin_τ
        have hτK0 : τ ∈ K_chain 0 := hP.antitone (Fin.zero_le _) hτK
        exact ⟨hnextG, k₀ * τ, (K_chain 0).mul_mem hk₀ hτK0,
          by rw [mul_assoc, mul_inv_cancel_left, hσk]⟩
  refine ⟨fun i g hg ν₁ ν₂ τ₁ τ₂ _ _ hτ₁ hτ₂ hin₁ hin₂ ↦ ?_, htrace⟩
  obtain ⟨hgG, _⟩ := htrace i.val (Nat.le_of_lt i.isLt) g hg
  have h1K : τ₁ ∈ K_chain i.castSucc := hrow_in_K i ν₁ τ₁ hτ₁
  have h2K : τ₂ ∈ K_chain i.castSucc := hrow_in_K i ν₂ τ₂ hτ₂
  have h1G : τ₁⁻¹ * g ∈ G_chain i.castSucc :=
    (G_chain _).mul_mem ((G_chain _).inv_mem (hK_le_G _ h1K)) hgG
  have h2G : τ₂⁻¹ * g ∈ G_chain i.castSucc :=
    (G_chain _).mul_mem ((G_chain _).inv_mem (hK_le_G _ h2K)) hgG
  have hm1 : τ₁⁻¹ * g ∈ G_chain i.succ := (hWit i _ h1G).mpr hin₁
  have hm2 : τ₂⁻¹ * g ∈ G_chain i.succ := (hWit i _ h2G).mpr hin₂
  have hquoG : τ₁⁻¹ * τ₂ ∈ G_chain i.succ := by
    rw [show τ₁⁻¹ * τ₂ = (τ₁⁻¹ * g) * (τ₂⁻¹ * g)⁻¹ by group]
    exact (G_chain i.succ).mul_mem hm1 ((G_chain i.succ).inv_mem hm2)
  have hquoK0 : τ₁⁻¹ * τ₂ ∈ K_chain 0 :=
    (K_chain 0).mul_mem ((K_chain 0).inv_mem (hP.antitone (Fin.zero_le _) h1K))
      (hP.antitone (Fin.zero_le _) h2K)
  have hquoK : τ₁⁻¹ * τ₂ ∈ K_chain i.succ := by rw [hKG i.succ]; exact ⟨hquoK0, hquoG⟩
  obtain ⟨_, _, _, _, _, _, hdist⟩ := hP.row_seg i
  have hνeq := hdist ν₁ ν₂ τ₁ τ₂ hτ₁ hτ₂ hquoK
  subst hνeq
  exact isPermGraph_unique hτ₁ hτ₂

/-- **Correctness of `siftBoolFormula` (`SubgroupComputation.tex:120-127`)**: if `(R_rel, S_rel)`
represents a PSGS for `K_j = K_0 ⊓ G_j`, then for every `σ ∈ G_0`, `siftBoolFormula` holds on
`graph(σ)` iff `σ ∈ K_0`. -/
theorem evalFormula_siftBoolFormula (A : Type u) [Fintype A] [TypedStructure sig A] [Nonempty A]
    {k r : ℕ} (hk : 1 ≤ k) {wt : List VarSort}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb))
    {G_chain K_chain : Fin ((Fintype.card A) ^ k + 1) → Subgroup (Equiv.Perm (Tuple A wt))}
    (hWit : ∀ (i : Fin ((Fintype.card A) ^ k)) (ρ : Equiv.Perm (Tuple A wt)),
      ρ ∈ G_chain i.castSucc →
        (ρ ∈ G_chain i.succ ↔
          @evalFormula (sigExtendRel sig (wt ++ wt)) A _
            (structExtendRel (permGraphTuple ρ)) [] _ PredAssign.nil φ_mem
            (natToNumbTuple A k i.val)))
    (hKG : ∀ j : Fin ((Fintype.card A) ^ k + 1), K_chain j = K_chain 0 ⊓ G_chain j)
    {R_rel : Tuple A (psgsTableWord k wt) → Prop}
    {S_rel : Tuple A (psgsListWord r wt) → Prop}
    (hPSGS : RepresentsPSGS k r K_chain R_rel S_rel)
    {σ : Equiv.Perm (Tuple A wt)} (hσG : σ ∈ G_chain 0) :
    evalFormula A
      (PredAssign.cons R_rel
        (PredAssign.cons S_rel (PredAssign.cons (permGraphTuple σ) PredAssign.nil)))
      (siftBoolFormula φ_mem) nilTuple ↔ σ ∈ K_chain 0 := by
  rcases hPSGS.proto with ⟨m_cnt, hP⟩
  let d := (Fintype.card A) ^ k
  let rowSet := siftRowSet R_rel
  let inNext := siftInNext (A := A) φ_mem
  have hrow_eq : ∀ i : Fin d, rowSet i = psgsRowPermSet R_rel i := by
    intro i; ext τ; constructor
    · rintro ⟨ν, _, hν⟩; exact ⟨ν, hν⟩
    · rintro ⟨ν, hν⟩
      by_cases hlt : numbTupleVal ν < d
      · exact ⟨ν, hlt, hν⟩
      · obtain ⟨s₀⟩ := tuple_nonempty_of_nonempty (A := A) wt
        exact False.elim (hP.table_out_empty _ ν (Or.inr (Nat.le_of_not_lt hlt))
          (appendTuple s₀ (τ s₀)) ((hν s₀ (τ s₀)).mpr rfl))
  obtain ⟨hU, htrace⟩ := partialSift_prototype_trace A φ_mem hWit hKG hP hσG
  let I_f : PredAssign A (psgsFullPredCtx k r wt) :=
    PredAssign.cons R_rel
      (PredAssign.cons S_rel (PredAssign.cons (permGraphTuple σ) PredAssign.nil))
  have hres_graph : IsPermGraph
      (fun st ↦ evalFormula A I_f
        (castCtxFormula (List.append_nil _).symm (liftSiftToFullCtx k r wt (siftResFormula φ_mem)))
        (appendTuple st nilTuple))
      (partialSiftRes d rowSet inNext σ) := by
    have h0 := evalFormula_siftResFormula A hk φ_mem R_rel σ hU
    intro s t
    dsimp only
    rw [evalFormula_castCtxFormula, cast_appendTuple_nil (List.append_nil _),
      evalFormula_liftSiftToFullCtx]
    exact h0 s t
  simp only [siftBoolFormula, evalFormula_and]
  rw [evalFormula_memClosureOrdF A I_f _ _ nilTuple hres_graph]
  have hS_eq : (fun pst : Tuple A (psgsListWord r wt) ↦ evalFormula A I_f
      (castCtxFormula (List.append_nil _).symm (.predVar (sig := sig) ⟨1, by simp⟩ fun i ↦ .var i))
      (appendTuple pst nilTuple)) = S_rel := by
    funext pst; apply propext
    rw [evalFormula_castCtxFormula, cast_appendTuple_nil (List.append_nil _), evalFormula_predVar]
    rfl
  rw [hS_eq, hPSGS.residual_span]
  have hreach_iff : evalFormula A I_f (exTuple (List.replicate k .numb)
      (castCtxFormula (List.append_nil _).symm (.and (tupleEqCardPowFormula k)
        (liftSiftToFullCtx k r wt (siftLevelFormula φ_mem))))) nilTuple ↔
      partialSiftLevel d rowSet inNext σ = d := by
    rw [evalFormula_exTuple]
    have hd_lt : d < (Fintype.card A + 1) ^ k :=
      Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)
    constructor
    · rintro ⟨μ, hμ⟩
      rw [evalFormula_castCtxFormula, cast_appendTuple_nil (List.append_nil _),
        evalFormula_and, evalFormula_tupleEqCardPowFormula,
        evalFormula_liftSiftToFullCtx,
        evalFormula_siftLevelFormula A hk φ_mem R_rel σ hU μ] at hμ
      exact hμ.2.symm.trans hμ.1
    · intro hLd
      let μ := natToNumbTuple A k d
      refine ⟨μ, ?_⟩
      rw [evalFormula_castCtxFormula, cast_appendTuple_nil (List.append_nil _),
        evalFormula_and, evalFormula_tupleEqCardPowFormula,
        evalFormula_liftSiftToFullCtx,
        evalFormula_siftLevelFormula A hk φ_mem R_rel σ hU μ,
        numbTupleVal_natToNumbTuple hd_lt]
      exact ⟨rfl, hLd.symm⟩
  rw [hreach_iff]
  constructor
  · rintro ⟨hLd, hresK⟩
    have hsome := partialSiftAt_level_eq_some d rowSet inNext σ
    rw [hLd] at hsome
    obtain ⟨_, k₀, hk₀, hσk⟩ := htrace d le_rfl _ hsome
    rw [hσk]
    exact (K_chain 0).mul_mem hk₀ (hP.antitone (Fin.zero_le _) hresK)
  · intro hσK0
    -- Since σ ∈ K_chain 0 and every row is a full transversal of K_{i + 1} in K_i, sifting reaches
    -- d!
    have hall_some : ∀ m (hm : m ≤ d),
        ∃ g ∈ K_chain ⟨m, Nat.lt_succ_of_le hm⟩, partialSiftAt d rowSet inNext σ m = some g := by
      intro m
      induction m with
      | zero => intro _; exact ⟨σ, hσK0, rfl⟩
      | succ m ih =>
        intro hm
        have hm_lt : m < d := hm
        obtain ⟨g, hgK, hgm⟩ := ih (Nat.le_of_lt hm_lt)
        obtain ⟨τ, ⟨hτT, hτK⟩, hτuniq⟩ := (hPSGS.row_transversal ⟨m, hm_lt⟩).2 g hgK
        have hτG : τ⁻¹ * g ∈ G_chain ⟨m, Nat.lt_succ_of_lt hm_lt⟩ := by
          have : τ⁻¹ * g ∈ K_chain ⟨m, Nat.lt_succ_of_lt hm_lt⟩ :=
            (K_chain _).mul_mem ((K_chain _).inv_mem ((hPSGS.row_transversal _).1 hτT)) hgK
          rw [hKG] at this; exact this.2
        have hτG_next : τ⁻¹ * g ∈ G_chain ⟨m + 1, Nat.succ_lt_succ hm_lt⟩ := by
          rw [hKG] at hτK; exact hτK.2
        have hin : inNext ⟨m, hm_lt⟩ (τ⁻¹ * g) := (hWit ⟨m, hm_lt⟩ _ hτG).mp hτG_next
        have hτ_row : τ ∈ rowSet ⟨m, hm_lt⟩ := by rwa [hrow_eq]
        have hstep_some : partialSiftStep (rowSet ⟨m, hm_lt⟩) (inNext ⟨m, hm_lt⟩) g =
            some (τ⁻¹ * g) :=
          (partialSiftStep_eq_some_iff _ _ _ _).mpr ⟨τ, hτ_row, hin, fun τ' hτ'_row hin' ↦ by
            rcases hτ_row with ⟨ν, hν_lt, hν⟩
            rcases hτ'_row with ⟨ν', hν'_lt, hν'⟩
            exact hU ⟨m, hm_lt⟩ g hgm ν' ν τ' τ hν'_lt hν_lt hν' hν hin' hin, rfl⟩
        exact ⟨τ⁻¹ * g, hτK, by
          rw [partialSiftAt_succ_of_lt rowSet inNext σ hm_lt, hgm]; exact hstep_some⟩
    obtain ⟨g_d, hgdK, hgd_some⟩ := hall_some d le_rfl
    have hLd : partialSiftLevel d rowSet inNext σ = d := by
      have hle := partialSiftLevel_le d rowSet inNext σ
      have hsp := partialSiftLevel_spec d rowSet inNext σ
      by_contra hne
      have hnone := hsp.2 d (lt_of_le_of_ne hle hne)
      rw [hgd_some] at hnone; cases hnone
    have hres := partialSiftAt_level_eq_some d rowSet inNext σ
    rw [hLd, hgd_some] at hres
    exact ⟨hLd, (Option.some.inj hres) ▸ hgdK⟩

end SiftFormulas

end Papers.arxiv_2609_00499
