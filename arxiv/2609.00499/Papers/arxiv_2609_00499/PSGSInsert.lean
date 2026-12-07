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

public import Papers.arxiv_2609_00499.PSGSSift

/-!
# PSGS Insertion and Prototype Construction (`sec:subgroup_comp`, §4.3.1)

Formalizes the single-permutation PSGS insertion formulas (`insTableFormula`, `insListGenFormula`,
`insListFormula`) and the simultaneous fixed-point (`sifp3`) iterative insertion engine yielding
PSGS prototypes (`protoTableFormula`, `protoListFormula`, `corol_proto_psgs`) from Section 4.3.1
(`SubgroupComputation.tex:129-196`) and Appendix A (`appendix.tex:79-165`) of Anatole Dahan,
*Subgroup Accessibility in Group Order Logic* (`arXiv:2609.00499`).

Both the `FP + ord` variant (using `memClosureOrdF` to keep `S` irredundant within width `2 * |T|`)
and the `ord`-free `FPC` variant (`checkOrd = false`, used in `corol:use_of_ord_op`) are handled
uniformly.
-/

public section

namespace Papers.arxiv_2609_00499

universe u v

/-! ### Single-Permutation PSGS Insertion (`lem:ins_psgs`, `appendix.tex:79-120`) -/

section Insertion
variable {sig : TypedRelSig.{v}}

private def tableHasEntryAt (k : ℕ) (wt : List VarSort) {Δ : List (List VarSort)}
    (jR : Fin Δ.length) (hjR : Δ[jR] = psgsTableWord k wt)
    {Γ_base : List VarSort}
    (o_μ o_ν : ℕ) (hμ : o_μ + k ≤ Γ_base.length) (hν : o_ν + k ≤ Γ_base.length)
    (hsμ : ∀ i : Fin k, Γ_base[o_μ + i.val]'(by omega) = .numb)
    (hsν : ∀ i : Fin k, Γ_base[o_ν + i.val]'(by omega) = .numb) :
    FPOrdFormula sig Δ Γ_base :=
  let wk := List.replicate k VarSort.numb
  let Γ_st := (wt ++ wt) ++ Γ_base
  let p_μ : Fin wk.length → Fin Γ_st.length := fun i ↦
    ⟨(wt ++ wt).length + o_μ + i.val, by
      have hi := i.isLt; simp only [Γ_st, wk, List.length_append, List.length_replicate] at hi ⊢
      omega⟩
  let hp_μ (i : Fin wk.length) : Γ_st[p_μ i] = wk[i] := by
    have hi : i.val < k := by simpa [wk] using i.isLt
    have hidx : (wt ++ wt).length + o_μ + i.val - (wt ++ wt).length = o_μ + i.val := by omega
    dsimp only [Γ_st, p_μ, Fin.getElem_fin]
    rw [List.getElem_append_right (by omega), List.getElem_replicate]
    simp only [hidx]
    exact hsμ ⟨i.val, hi⟩
  let p_ν : Fin wk.length → Fin Γ_st.length := fun i ↦
    ⟨(wt ++ wt).length + o_ν + i.val, by
      have hi := i.isLt; simp only [Γ_st, wk, List.length_append, List.length_replicate] at hi ⊢
      omega⟩
  let hp_ν (i : Fin wk.length) : Γ_st[p_ν i] = wk[i] := by
    have hi : i.val < k := by simpa [wk] using i.isLt
    have hidx : (wt ++ wt).length + o_ν + i.val - (wt ++ wt).length = o_ν + i.val := by omega
    dsimp only [Γ_st, p_ν, Fin.getElem_fin]
    rw [List.getElem_append_right (by omega), List.getElem_replicate]
    simp only [hidx]
    exact hsν ⟨i.val, hi⟩
  let p_st : Fin (wt ++ wt).length → Fin Γ_st.length := fun i ↦
    ⟨i.val, Nat.lt_of_lt_of_le i.isLt
      (show (wt ++ wt).length ≤ ((wt ++ wt) ++ _).length by simp only [List.length_append]; omega)⟩
  let hp_st (i : Fin (wt ++ wt).length) : Γ_st[p_st i] = (wt ++ wt)[i] :=
    List.getElem_append_left i.isLt
  exTuple (wt ++ wt) (.predVar jR (castTermTuple hjR.symm fun i ↦
    varAt (pairIdx p_μ (pairIdx p_ν p_st) i) (pairIdx_sort hp_μ (pairIdx_sort hp_ν hp_st) i)))

private lemma tableHasEntryAt_isFO (k : ℕ) (wt : List VarSort) {Δ : List (List VarSort)}
    (jR : Fin Δ.length) (hjR : Δ[jR] = psgsTableWord k wt) {Γ_base : List VarSort}
    (o_μ o_ν : ℕ) (hμ : o_μ + k ≤ Γ_base.length) (hν : o_ν + k ≤ Γ_base.length)
    (hsμ : ∀ i : Fin k, Γ_base[o_μ + i.val]'(by omega) = .numb)
    (hsν : ∀ i : Fin k, Γ_base[o_ν + i.val]'(by omega) = .numb) :
    IsFO (tableHasEntryAt (sig := sig) k wt jR hjR o_μ o_ν hμ hν hsμ hsν) :=
  exTuple_isFO (predVar_isFO _ (pred_castTermTuple _ _ fun _ ↦ varAt_isFrag _ _))

private lemma eval_tableHasEntryAt {A : Type u} [Fintype A] [TypedStructure sig A]
    (k : ℕ) (wt : List VarSort) {Δ : List (List VarSort)} (I : PredAssign A Δ)
    (jR : Fin Δ.length) (hjR : Δ[jR] = psgsTableWord k wt) {Γ_base : List VarSort}
    (o_μ o_ν : ℕ) (hμ : o_μ + k ≤ Γ_base.length) (hν : o_ν + k ≤ Γ_base.length)
    (hsμ : ∀ i : Fin k, Γ_base[o_μ + i.val]'(by omega) = .numb)
    (hsν : ∀ i : Fin k, Γ_base[o_ν + i.val]'(by omega) = .numb)
    (v : Tuple A Γ_base) (μ ν : Tuple A (List.replicate k .numb))
    (hμv : ∀ i : Fin k, HEq (v ⟨o_μ + i.val, by omega⟩) (μ ⟨i.val, by simp⟩))
    (hνv : ∀ i : Fin k, HEq (v ⟨o_ν + i.val, by omega⟩) (ν ⟨i.val, by simp⟩)) :
    evalFormula A I (tableHasEntryAt (sig := sig) k wt jR hjR o_μ o_ν hμ hν hsμ hsν) v ↔
      ∃ st : Tuple A (wt ++ wt),
        I jR (cast (congrArg (Tuple A) hjR.symm) (appendTuple μ (appendTuple ν st))) := by
  rw [tableHasEntryAt, evalFormula_exTuple]
  refine exists_congr fun st ↦ ?_
  rw [evalFormula_predVar, evalTerm_castTermTuple]
  let u := appendTuple st v
  have h1 : ∀ i : Fin (List.replicate k VarSort.numb).length,
      HEq (u ⟨(wt ++ wt).length + o_μ + i.val, by
        have hi := i.isLt; simp only [List.length_append, List.length_replicate] at hi ⊢; omega⟩)
        (μ i) := fun ⟨i, hi⟩ ↦ by
    have hi' : i < k := by simpa using hi
    exact (appendTuple_get_right_heq st v (j := ⟨o_μ + i, by omega⟩) (by dsimp; omega)).trans
      (hμv ⟨i, hi'⟩)
  have h2 : ∀ i : Fin (List.replicate k VarSort.numb).length,
      HEq (u ⟨(wt ++ wt).length + o_ν + i.val, by
        have hi := i.isLt; simp only [List.length_append, List.length_replicate] at hi ⊢; omega⟩)
        (ν i) := fun ⟨i, hi⟩ ↦ by
    have hi' : i < k := by simpa using hi
    exact (appendTuple_get_right_heq st v (j := ⟨o_ν + i, by omega⟩) (by dsimp; omega)).trans
      (hνv ⟨i, hi'⟩)
  have h3 : ∀ i : Fin (wt ++ wt).length,
      HEq (u ⟨i.val, Nat.lt_of_lt_of_le i.isLt
        (show (wt ++ wt).length ≤ ((wt ++ wt) ++ _).length by
          simp only [List.length_append]; omega)⟩)
        (st i) :=
    fun i ↦ appendTuple_get_left_heq st v rfl
  exact iff_of_eq (congrArg (I jR) (congrArg (cast (congrArg (Tuple A) hjR.symm))
    (funext fun i ↦ evalTerm_varAt_heq (sig := sig) A I _ _ u
      (pairIdx_heq _ _ u μ (appendTuple ν st) h1 (pairIdx_heq _ _ u ν st h2 h3) i))))

private def listHasEntryAt (r : ℕ) (wt : List VarSort) {Δ : List (List VarSort)}
    (jS : Fin Δ.length) (hjS : Δ[jS] = psgsListWord r wt)
    {Γ_base : List VarSort}
    (o_l : ℕ) (hl : o_l + r ≤ Γ_base.length)
    (hsl : ∀ i : Fin r, Γ_base[o_l + i.val]'(by omega) = .numb) :
    FPOrdFormula sig Δ Γ_base :=
  let wr := List.replicate r VarSort.numb
  let Γ_st := (wt ++ wt) ++ Γ_base
  let p_l : Fin wr.length → Fin Γ_st.length := fun i ↦
    ⟨(wt ++ wt).length + o_l + i.val, by
      have hi := i.isLt; simp only [Γ_st, wr, List.length_append, List.length_replicate] at hi ⊢
      omega⟩
  let hp_l (i : Fin wr.length) : Γ_st[p_l i] = wr[i] := by
    have hi : i.val < r := by simpa [wr] using i.isLt
    have hidx : (wt ++ wt).length + o_l + i.val - (wt ++ wt).length = o_l + i.val := by omega
    dsimp only [Γ_st, p_l, Fin.getElem_fin]
    rw [List.getElem_append_right (by omega), List.getElem_replicate]
    simp only [hidx]
    exact hsl ⟨i.val, hi⟩
  let p_st : Fin (wt ++ wt).length → Fin Γ_st.length := fun i ↦
    ⟨i.val, Nat.lt_of_lt_of_le i.isLt
      (show (wt ++ wt).length ≤ ((wt ++ wt) ++ _).length by simp only [List.length_append]; omega)⟩
  let hp_st (i : Fin (wt ++ wt).length) : Γ_st[p_st i] = (wt ++ wt)[i] :=
    List.getElem_append_left i.isLt
  exTuple (wt ++ wt) (.predVar jS (castTermTuple hjS.symm fun i ↦
    varAt (pairIdx p_l p_st i) (pairIdx_sort hp_l hp_st i)))

private lemma listHasEntryAt_isFO (r : ℕ) (wt : List VarSort) {Δ : List (List VarSort)}
    (jS : Fin Δ.length) (hjS : Δ[jS] = psgsListWord r wt) {Γ_base : List VarSort}
    (o_l : ℕ) (hl : o_l + r ≤ Γ_base.length)
    (hsl : ∀ i : Fin r, Γ_base[o_l + i.val]'(by omega) = .numb) :
    IsFO (listHasEntryAt (sig := sig) r wt jS hjS o_l hl hsl) :=
  exTuple_isFO (predVar_isFO _ (pred_castTermTuple _ _ fun _ ↦ varAt_isFrag _ _))

private lemma eval_listHasEntryAt {A : Type u} [Fintype A] [TypedStructure sig A]
    (r : ℕ) (wt : List VarSort) {Δ : List (List VarSort)} (I : PredAssign A Δ)
    (jS : Fin Δ.length) (hjS : Δ[jS] = psgsListWord r wt) {Γ_base : List VarSort}
    (o_l : ℕ) (hl : o_l + r ≤ Γ_base.length)
    (hsl : ∀ i : Fin r, Γ_base[o_l + i.val]'(by omega) = .numb)
    (v : Tuple A Γ_base) (lam : Tuple A (List.replicate r .numb))
    (hlv : ∀ i : Fin r, HEq (v ⟨o_l + i.val, by omega⟩) (lam ⟨i.val, by simp⟩)) :
    evalFormula A I (listHasEntryAt (sig := sig) r wt jS hjS o_l hl hsl) v ↔
      ∃ st : Tuple A (wt ++ wt),
        I jS (cast (congrArg (Tuple A) hjS.symm) (appendTuple lam st)) := by
  rw [listHasEntryAt, evalFormula_exTuple]
  refine exists_congr fun st ↦ ?_
  rw [evalFormula_predVar, evalTerm_castTermTuple]
  let u := appendTuple st v
  have h1 : ∀ i : Fin (List.replicate r VarSort.numb).length,
      HEq (u ⟨(wt ++ wt).length + o_l + i.val, by
        have hi := i.isLt; simp only [List.length_append, List.length_replicate] at hi ⊢; omega⟩)
        (lam i) := fun ⟨i, hi⟩ ↦ by
    have hi' : i < r := by simpa using hi
    exact (appendTuple_get_right_heq st v (j := ⟨o_l + i, by omega⟩) (by dsimp; omega)).trans
      (hlv ⟨i, hi'⟩)
  have h2 : ∀ i : Fin (wt ++ wt).length,
      HEq (u ⟨i.val, Nat.lt_of_lt_of_le i.isLt
        (show (wt ++ wt).length ≤ ((wt ++ wt) ++ _).length by
          simp only [List.length_append]; omega)⟩)
        (st i) :=
    fun i ↦ appendTuple_get_left_heq st v rfl
  exact iff_of_eq (congrArg (I jS) (congrArg (cast (congrArg (Tuple A) hjS.symm))
    (funext fun i ↦ evalTerm_varAt_heq (sig := sig) A I _ _ u
      (pairIdx_heq _ _ u lam st h1 h2 i))))

/-- Formula `insTable(R, R_σ, μ, ν, s, t)` in `FPC` (when `φ_mem` is `FPC`, else `FP + ord`)
inserting `siftRes(R, R_σ)` into row `μ` of `R` at the first empty column `ν < |A|^k` when
`siftLevel(R, R_σ) = μ < |A|^k` (`SubgroupComputation.tex:166`, `appendix.tex:88-98`). -/
def insTableFormula {k : ℕ} {wt : List VarSort}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb)) :
    FPOrdFormula sig (siftPredCtx k wt) (psgsTableWord k wt) :=
  let wk := List.replicate k VarSort.numb
  let wR := psgsTableWord k wt
  let hsort2 : ∀ (off : ℕ) (_ : off + k ≤ 2 * k) (i : Fin k),
      wR[off + i.val]'(by simp [wR]; omega) = .numb := fun off _ i ↦
    psgsTableWord_getElem_numb k wt (by omega)
  let hsort3 : ∀ (off : ℕ) (_ : off + k ≤ 3 * k) (i : Fin k),
      (wk ++ wR)[off + i.val]'(by simp [wR, wk]; omega) = .numb := fun off _ i ↦ by
    by_cases h1 : off + i.val < k
    · rw [List.getElem_append_left (by simpa [wk] using h1)]; simp [wk]
    · rw [List.getElem_append_right (by simp [wk]; omega)]
      simpa [wk] using psgsTableWord_getElem_numb k wt (idx := off + i.val - k) (by omega)
  .or (.predVar ⟨0, by simp⟩ fun i ↦ .var i)
    (conjList [
      placeReplicate (tupleLtCardPowFormula k) 0 (by simp)
        (hsort2 0 (by omega)),
      placeReplicate (tupleLtCardPowFormula k) k (by simp)
        (hsort2 k (by omega)),
      placeReplicate (siftLevelFormula φ_mem) 0 (by simp)
        (hsort2 0 (by omega)),
      .not (tableHasEntryAt k wt ⟨0, by simp⟩ rfl 0 k
        (by simp) (by simp)
        (hsort2 0 (by omega)) (hsort2 k (by omega))),
      allTuple wk (.imp
        (placeReplicate2 (tupleLexLtFormula k) 0 (2 * k)
          (by simp [wk]) (by simp [wk]; omega)
          (hsort3 0 (by omega)) (hsort3 (2 * k) (by omega)))
        (tableHasEntryAt k wt ⟨0, by simp⟩ rfl k 0
          (by simp [wk]) (by simp [wk])
          (hsort3 k (by omega)) (hsort3 0 (by omega)))),
      castCtxFormula (List.append_assoc wk wk (wt ++ wt))
        (shiftFormula (wk ++ wk) (siftResFormula φ_mem))
    ])

lemma evalFormula_insTableFormula_of_mem {A : Type u} [Fintype A] [TypedStructure sig A]
    {k : ℕ} {wt : List VarSort}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb))
    (R_rel : Tuple A (psgsTableWord k wt) → Prop) (R_σ : Tuple A (wt ++ wt) → Prop)
    {x : Tuple A (psgsTableWord k wt)} (hx : R_rel x) :
    evalFormula A (PredAssign.cons R_rel (PredAssign.cons R_σ PredAssign.nil))
      (insTableFormula φ_mem) x := by
  dsimp only [insTableFormula]; rw [evalFormula_or]; exact Or.inl hx

lemma insTableFormula_isFPC {k : ℕ} {wt : List VarSort}
    {φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb)}
    (hφ : IsFPC φ_mem) : IsFPC (insTableFormula φ_mem) := by
  refine or_isFPC (predVar_isFO _ fun _ ↦ var_isFrag _).toIsFPC (conjList_isFPC fun ψ hψ ↦ ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact placeReplicate_isFrag _ _ _ (tupleLtCardPowFormula_isFPC k)
  · exact placeReplicate_isFrag _ _ _ (tupleLtCardPowFormula_isFPC k)
  · exact placeReplicate_isFrag _ _ _ (siftLevelFormula_isFPC hφ)
  · exact (not_isFO (tableHasEntryAt_isFO k wt _ rfl _ _ _ _ _ _)).toIsFPC
  · exact (allTuple_isFO (imp_isFO (placeReplicate2_isFrag _ _ _ _ _ _ (tupleLexLtFormula_isFO k))
      (tableHasEntryAt_isFO k wt _ rfl _ _ _ _ _ _))).toIsFPC
  · exact castCtxFormula_isFPC _ (shiftFormula_isFPC _ (siftResFormula_isFPC hφ))

/-- Formula `insListGen(checkOrd, R, S, R_σ, λ, s, t)` inserting `siftRes(R, R_σ)` into `S` at the
first empty slot `λ` when `siftLevel(R, R_σ) = |A|^k` (checking `τ ∉ ⟨S⟩` via `memClosureOrdF` when
`checkOrd = true`, and omitting `ord` so the formula lies in `FPC` when `checkOrd = false`;
`SubgroupComputation.tex:166`, `appendix.tex:99-111, 269`). -/
def insListGenFormula (checkOrd : Bool) {k r : ℕ} {wt : List VarSort}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb)) :
    FPOrdFormula sig (psgsFullPredCtx k r wt) (psgsListWord r wt) :=
  let wk := List.replicate k VarSort.numb
  let wr := List.replicate r VarSort.numb
  let wS := psgsListWord r wt
  let hsort1 : ∀ i : Fin r, wS[0 + i.val]'(by simp [wS]; omega) = .numb :=
    fun i ↦ psgsListWord_getElem_numb r wt (by omega)
  let hsort2 : ∀ (off : ℕ) (_ : off + r ≤ 2 * r) (i : Fin r),
      (wr ++ wS)[off + i.val]'(by simp [wS, wr]; omega) = .numb := fun off _ i ↦ by
    by_cases h1 : off + i.val < r
    · rw [List.getElem_append_left (by simpa [wr] using h1)]; simp [wr]
    · rw [List.getElem_append_right (by simp [wr]; omega)]
      simpa [wr] using psgsListWord_getElem_numb r wt (idx := off + i.val - r) (by omega)
  let reachedEnd : FPOrdFormula sig (psgsFullPredCtx k r wt) wS :=
    weakenRightFormula [] wS (exTuple wk (castCtxFormula (List.append_nil _).symm (.and
      (tupleEqCardPowFormula k)
      (liftSiftToFullCtx k r wt (siftLevelFormula φ_mem)))))
  let S_pred : FPOrdFormula sig (psgsFullPredCtx k r wt) (wS ++ wS) :=
    weakenRightFormula wS wS (.predVar ⟨1, by simp⟩ fun i ↦ .var i)
  let res_pred : FPOrdFormula sig (psgsFullPredCtx k r wt) ((wt ++ wt) ++ wS) :=
    weakenRightFormula (wt ++ wt) wS (liftSiftToFullCtx k r wt (siftResFormula φ_mem))
  let ordGuard : FPOrdFormula sig (psgsFullPredCtx k r wt) wS :=
    if checkOrd then .not (memClosureOrdF (wp := wr) (wt := wt) S_pred res_pred) else topFormula
  .or (.predVar ⟨1, by simp⟩ fun i ↦ .var i)
    (conjList [
      reachedEnd,
      .not (listHasEntryAt r wt ⟨1, by simp⟩ rfl 0 (by simp)
        hsort1),
      allTuple wr (.imp
        (placeReplicate2 (tupleLexLtFormula r) 0 r
          (by simp [wr]) (by simp [wr])
          (hsort2 0 (by omega)) (hsort2 r (by omega)))
        (listHasEntryAt r wt ⟨1, by simp⟩ rfl 0
          (by simp [wr]) (hsort2 0 (by omega)))),
      ordGuard,
      shiftFormula wr (liftSiftToFullCtx k r wt (siftResFormula φ_mem))
    ])

lemma evalFormula_insListGenFormula_of_mem {A : Type u} [Fintype A] [TypedStructure sig A]
    (checkOrd : Bool) {k r : ℕ} {wt : List VarSort}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb))
    (R_rel : Tuple A (psgsTableWord k wt) → Prop)
    (S_rel : Tuple A (psgsListWord r wt) → Prop)
    (R_σ : Tuple A (wt ++ wt) → Prop)
    {x : Tuple A (psgsListWord r wt)} (hx : S_rel x) :
    evalFormula A
      (PredAssign.cons R_rel (PredAssign.cons S_rel (PredAssign.cons R_σ PredAssign.nil)))
      (insListGenFormula checkOrd φ_mem) x := by
  dsimp only [insListGenFormula]; rw [evalFormula_or]; exact Or.inl hx

/-- `FP + ord` residual insertion formula `insList` (`r = 2 * |T|`, `checkOrd = true`,
`SubgroupComputation.tex:166`, `appendix.tex:99-111`). -/
def insListFormula {k : ℕ} {wt : List VarSort}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb)) :
    FPOrdFormula sig (psgsFullPredCtx k (2 * wt.length) wt) (psgsListWord (2 * wt.length) wt) :=
  insListGenFormula true φ_mem

lemma insListGenFormula_false_isFPC {k r : ℕ} {wt : List VarSort}
    {φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb)}
    (hφ : IsFPC φ_mem) : IsFPC (insListGenFormula false (r := r) φ_mem) := by
  refine or_isFPC (predVar_isFO _ fun _ ↦ var_isFrag _).toIsFPC (conjList_isFPC fun ψ hψ ↦ ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | rfl | rfl | rfl | rfl
  · exact weakenRightFormula_isFPC _ _ (exTuple_isFPC (castCtxFormula_isFPC _
      (and_isFPC (tupleEqCardPowFormula_isFPC k)
        (liftSiftToFullCtx_isFPC (siftLevelFormula_isFPC hφ)))))
  · exact (not_isFO (listHasEntryAt_isFO r wt _ rfl _ _ _)).toIsFPC
  · exact (allTuple_isFO (imp_isFO (placeReplicate2_isFrag _ _ _ _ _ _ (tupleLexLtFormula_isFO r))
      (listHasEntryAt_isFO r wt _ rfl _ _ _))).toIsFPC
  · exact topFormula_isFPC
  · exact shiftFormula_isFPC _ (liftSiftToFullCtx_isFPC (siftResFormula_isFPC hφ))

private lemma partialSift_mem_psgsProdSet {G : Type u} [Group G] {d : ℕ}
    {T T' : Fin d → Finset G} {S_sub : Subgroup G} {inNext : Fin d → G → Prop}
    (h1' : ∀ i, (1 : G) ∈ T' i) (hsub : ∀ i, T i ⊆ T' i) {σ : G} :
    ∀ (m : ℕ) (_ : m ≤ d) {g : G},
      partialSiftAt d (fun i ↦ (T i : Set G)) inNext σ m = some g →
      g ∈ psgsProdSet T' S_sub m → σ ∈ psgsProdSet T' S_sub 0
  | 0, _, g, hg, hgP => by
    have hgσ : g = σ := Option.some.inj hg.symm
    exact hgσ ▸ hgP
  | m + 1, hm, g, hg, hgP => by
    have hm_lt : m < d := hm
    rw [partialSiftAt_succ_of_lt _ _ _ hm_lt] at hg
    cases hgp : partialSiftAt d (fun i ↦ (T i : Set G)) inNext σ m with
    | none => rw [hgp] at hg; simp at hg
    | some g_prev =>
      rw [hgp] at hg
      dsimp only [Option.bind] at hg
      rw [partialSiftStep_eq_some_iff] at hg
      rcases hg with ⟨τ₀, hτ₀, _, _, hgeq⟩
      rcases hgP with ⟨u, hu, s, hs, hgu⟩
      refine partialSift_mem_psgsProdSet h1' hsub m (Nat.le_of_lt hm_lt) hgp
        ⟨τ₀ * u, ?_, s, hs, ?_⟩
      · rw [mem_suffixProdSet_of_lt hm_lt]
        exact ⟨τ₀, hsub ⟨m, hm_lt⟩ hτ₀, u, hu, rfl⟩
      · calc g_prev = τ₀ * (τ₀⁻¹ * g_prev) := (mul_inv_cancel_left _ _).symm
          _ = τ₀ * (u * s) := by rw [hgeq, hgu]
          _ = τ₀ * u * s := by group

private lemma doubling_card_bound {A : Type u} [Fintype A] {wt : List VarSort} {m : ℕ}
    {S_rel : Tuple A (psgsListWord (2 * wt.length) wt) → Prop}
    (hirr : 2 ^ (m - 1) ≤ Nat.card (groupSpan S_rel)) (hm1 : 1 ≤ m)
    {τ : Equiv.Perm (Tuple A wt)} (hτ : τ ∉ groupSpan S_rel) :
    m < (Fintype.card A + 1) ^ (2 * wt.length) ∧
      2 ^ m ≤ Nat.card (Subgroup.closure (definedPermSet S_rel ∪ {τ})) := by
  let H₀ := groupSpan S_rel
  let H₁ := Subgroup.closure (definedPermSet S_rel ∪ {τ})
  have hle : H₀ ≤ H₁ := Subgroup.closure_mono Set.subset_union_left
  have hidx_ge2 : 2 ≤ H₀.relIndex H₁ := by
    by_contra hlt2
    have hle1 : H₀.relIndex H₁ ≤ 1 := by omega
    have hmul := Subgroup.relIndex_mul_card H₀ H₁
    have hinf : H₀ ⊓ H₁ = H₀ := inf_eq_left.mpr hle
    rw [hinf] at hmul
    have hceq : Nat.card H₁ ≤ Nat.card H₀ := by
      calc Nat.card H₁ = H₀.relIndex H₁ * Nat.card H₀ := hmul.symm
        _ ≤ 1 * Nat.card H₀ := Nat.mul_le_mul_right _ hle1
        _ = Nat.card H₀ := one_mul _
    have heq : H₀ = H₁ := Subgroup.eq_of_le_of_card_ge hle hceq
    apply hτ
    change τ ∈ H₀
    rw [heq]
    exact Subgroup.subset_closure (Or.inr rfl)
  have hmul := Subgroup.relIndex_mul_card H₀ H₁
  rw [inf_eq_left.mpr hle] at hmul
  have hcard1 : 2 ^ m ≤ Nat.card H₁ := by
    calc 2 ^ m = 2 * 2 ^ (m - 1) := by
          obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm1)
          simp [pow_succ']
      _ ≤ H₀.relIndex H₁ * Nat.card H₀ := Nat.mul_le_mul hidx_ge2 hirr
      _ = Nat.card H₁ := hmul
  have hlt_max := natCard_subgroup_perm_lt_two_pow wt H₁
  have h2lt : 2 ^ m < 2 ^ ((Fintype.card A + 1) ^ (2 * wt.length)) :=
    lt_of_le_of_lt hcard1 hlt_max
  have hmlt : m < (Fintype.card A + 1) ^ (2 * wt.length) := by
    by_contra hge
    exact Nat.not_le_of_lt h2lt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge))
  exact ⟨hmlt, hcard1⟩

/-- Unified correctness theorem for `(insTableFormula, insListGenFormula checkOrd)`:
given a PSGS prototype `(R_rel, S_rel)` for `K_j = K_0 ⊓ G_j` and `σ ∈ G_0`, inserting `σ` produces
a PSGS prototype `(R', S')` for `⟨K_0, σ⟩ ⊓ G_j`, preserves all existing non-empty slices, and
ensures `σ ∈ psgsProdSet (psgsRowFinset R') (groupSpan S') 0`. -/
theorem insPSGS_step_spec (A : Type u) [Fintype A] [TypedStructure sig A] [Nonempty A]
    (checkOrd : Bool) {k r m_cnt : ℕ} (hk : 1 ≤ k) {wt : List VarSort}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb))
    {G_chain K_chain : Fin ((Fintype.card A) ^ k + 1) → Subgroup (Equiv.Perm (Tuple A wt))}
    (hG_anti : Antitone G_chain)
    (hG_idx : ∀ i : Fin ((Fintype.card A) ^ k),
      (G_chain i.succ).relIndex (G_chain i.castSucc) ≤ (Fintype.card A) ^ k)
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
    (hCap : (checkOrd = true ∧ ∃ _ : r = 2 * wt.length,
        2 ^ (m_cnt - 1) ≤ Nat.card (groupSpan S_rel)) ∨
      (checkOrd = false ∧ m_cnt < (Fintype.card A + 1) ^ r))
    {σ : Equiv.Perm (Tuple A wt)} (hσG : σ ∈ G_chain 0) :
    let I_s : PredAssign A (siftPredCtx k wt) :=
      PredAssign.cons R_rel (PredAssign.cons (permGraphTuple σ) PredAssign.nil)
    let I_f : PredAssign A (psgsFullPredCtx k r wt) :=
      PredAssign.cons R_rel
        (PredAssign.cons S_rel (PredAssign.cons (permGraphTuple σ) PredAssign.nil))
    let R' : Tuple A (psgsTableWord k wt) → Prop :=
      fun x ↦ evalFormula A I_s (insTableFormula φ_mem) x
    let S' : Tuple A (psgsListWord r wt) → Prop :=
      fun x ↦ evalFormula A I_f (insListGenFormula checkOrd φ_mem) x
    let K'_0 : Subgroup (Equiv.Perm (Tuple A wt)) :=
      Subgroup.closure ((K_chain 0 : Set _) ∪ {σ})
    let K'_chain : Fin ((Fintype.card A) ^ k + 1) → Subgroup (Equiv.Perm (Tuple A wt)) :=
      fun j ↦ K'_0 ⊓ G_chain j
    ∃ m' : ℕ, m_cnt ≤ m' ∧ m' ≤ m_cnt + 1 ∧
      RepresentsPSGSPrototypeCount k r m' K'_chain R' S' ∧
      (checkOrd = true → 2 ^ (m' - 1) ≤ Nat.card (groupSpan S')) ∧
      (∀ μ ν, (∃ st, psgsTableSlice R_rel μ ν st) →
        psgsTableSlice R' μ ν = psgsTableSlice R_rel μ ν) ∧
      (∀ lam, (∃ st, psgsListSlice S_rel lam st) → psgsListSlice S' lam = psgsListSlice S_rel lam) ∧
      σ ∈ psgsProdSet (psgsRowFinset R') (groupSpan S') 0 := by
  intro I_s I_f R' S' K'_0 K'_chain
  let d := (Fintype.card A) ^ k
  let wk := List.replicate k VarSort.numb
  let wr := List.replicate r VarSort.numb
  have hK0_le_G0 : K_chain 0 ≤ G_chain 0 := by rw [hKG 0]; exact inf_le_right
  have hK'0_le_G0 : K'_0 ≤ G_chain 0 :=
    (Subgroup.closure_le _).mpr (Set.union_subset hK0_le_G0 (Set.singleton_subset_iff.mpr hσG))
  have hK'_zero : K'_chain 0 = K'_0 := inf_eq_left.mpr hK'0_le_G0
  have hK_le_K' : ∀ j : Fin (d + 1), K_chain j ≤ K'_chain j := fun j ↦ by
    rw [hKG j]; exact inf_le_inf_right _ (fun _ hx ↦ Subgroup.subset_closure (Or.inl hx))
  have hK'_anti : Antitone K'_chain := fun a b hab ↦ inf_le_inf_left _ (hG_anti hab)
  have hK'_idx : ∀ i : Fin d, (K'_chain i.succ).relIndex (K'_chain i.castSucc) ≤ d := fun i ↦ by
    have hcomm : ∀ j : Fin (d + 1), K'_chain j = G_chain j ⊓ K'_0 := fun j ↦ inf_comm _ _
    rw [hcomm i.succ, hcomm i.castSucc]
    exact (relIndex_inf_le_relIndex (G_chain i.castSucc) (G_chain i.succ) K'_0).trans (hG_idx i)
  let rowSet : Fin d → Set (Equiv.Perm (Tuple A wt)) := fun i ↦
    {τ | ∃ ν : Tuple A wk, numbTupleVal ν < d ∧
      IsPermGraph (psgsTableSlice R_rel (natToNumbTuple A k i.val) ν) τ}
  have hrow_eq : ∀ i : Fin d, rowSet i = psgsRowPermSet R_rel i := by
    intro i; ext τ; constructor
    · rintro ⟨ν, _, hν⟩; exact ⟨ν, hν⟩
    · rintro ⟨ν, hν⟩
      by_cases hlt : numbTupleVal ν < d
      · exact ⟨ν, hlt, hν⟩
      · obtain ⟨s₀⟩ := tuple_nonempty_of_nonempty (A := A) wt
        exact False.elim (hP.table_out_empty _ ν (Or.inr (Nat.le_of_not_lt hlt))
          (appendTuple s₀ (τ s₀)) ((hν s₀ (τ s₀)).mpr rfl))
  let inNext : Fin d → Equiv.Perm (Tuple A wt) → Prop := fun i ρ ↦
    @evalFormula (sigExtendRel sig (wt ++ wt)) A _
      (structExtendRel (permGraphTuple ρ)) [] _ PredAssign.nil φ_mem
      (natToNumbTuple A k i.val)
  obtain ⟨hU, htrace⟩ := partialSift_prototype_trace A φ_mem hWit hKG hP hσG
  let L := partialSiftLevel d rowSet inNext σ
  let τ := partialSiftRes d rowSet inNext σ
  have hL_le : L ≤ d := partialSiftLevel_le d rowSet inNext σ
  have hL_some : partialSiftAt d rowSet inNext σ L = some τ :=
    partialSiftAt_level_eq_some d rowSet inNext σ
  obtain ⟨hτG, k₀, hk₀, hσ_eq⟩ := htrace L hL_le τ hL_some
  have hK'0_eq_τ : K'_0 = Subgroup.closure ((K_chain 0 : Set _) ∪ {τ}) := by
    apply le_antisymm <;> rw [Subgroup.closure_le] <;> rintro x (hxK | hx)
    · exact Subgroup.subset_closure (Or.inl hxK)
    · rw [Set.mem_singleton_iff.mp hx, hσ_eq]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl hk₀))
        (Subgroup.subset_closure (Or.inr rfl))
    · exact Subgroup.subset_closure (Or.inl hxK)
    · rw [Set.mem_singleton_iff.mp hx, show τ = k₀⁻¹ * σ by rw [hσ_eq, inv_mul_cancel_left]]
      exact Subgroup.mul_mem _
        (Subgroup.inv_mem _ (Subgroup.subset_closure (Or.inl hk₀)))
        (Subgroup.subset_closure (Or.inr rfl))
  have hτK' : τ ∈ K'_chain ⟨L, Nat.lt_succ_of_le hL_le⟩ :=
    ⟨by rw [hK'0_eq_τ]; exact Subgroup.subset_closure (Or.inr rfl), hτG⟩
  -- Semantic characterization of R' and S':
  have hR'_iff : ∀ (μ ν : Tuple A wk) (s t : Tuple A wt),
      psgsTableSlice R' μ ν (appendTuple s t) ↔
        psgsTableSlice R_rel μ ν (appendTuple s t) ∨
        (numbTupleVal μ < d ∧ numbTupleVal ν < d ∧ numbTupleVal μ = L ∧
          (∀ st, ¬ psgsTableSlice R_rel μ ν st) ∧
          (∀ ν' : Tuple A wk, numbTupleVal ν' < numbTupleVal ν →
            ∃ st, psgsTableSlice R_rel μ ν' st) ∧
          τ s = t) := by
    intro μ ν s t
    let u := appendTuple μ (appendTuple ν (appendTuple s t))
    change evalFormula A I_s (insTableFormula φ_mem) u ↔ _
    dsimp only [insTableFormula]
    rw [evalFormula_or, evalFormula_predVar]
    refine or_congr Iff.rfl ?_
    rw [evalFormula_conjList]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    have hμ : ∀ i : Fin k, HEq (u ⟨0 + i.val, by simp [wk]; omega⟩)
        (μ ⟨i.val, by simp [wk]⟩) := fun i ↦
      appendTuple_get_left_heq μ _ (Nat.zero_add i.val)
    have hν : ∀ i : Fin k, HEq (u ⟨k + i.val, by simp [wk]; omega⟩)
        (ν ⟨i.val, by simp [wk]⟩) := fun i ↦ heq_b1 μ ν _ (by simp [wk])
    refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))
    · exact (evalFormula_placeReplicate I_s (tupleLtCardPowFormula (sig := sig) k)
          0 _ _ u μ hμ).trans
        (evalFormula_tupleLtCardPowFormula A I_s k μ)
    · exact (evalFormula_placeReplicate I_s (tupleLtCardPowFormula (sig := sig) k)
          k _ _ u ν hν).trans
        (evalFormula_tupleLtCardPowFormula A I_s k ν)
    · exact (evalFormula_placeReplicate I_s (siftLevelFormula φ_mem) 0 _ _ u μ hμ).trans
        (evalFormula_siftLevelFormula A hk φ_mem R_rel σ hU μ)
    · rw [evalFormula_not,
        eval_tableHasEntryAt (sig := sig) k wt I_s ⟨0, by simp⟩ rfl 0 k _ _ _ _ u μ ν hμ hν,
        not_exists]
      rfl
    · rw [evalFormula_allTuple]
      refine forall_congr' fun ν' ↦ ?_
      rw [evalFormula_imp]
      let u' := appendTuple ν' u
      have hν' : ∀ i : Fin k, HEq (u' ⟨0 + i.val, by simp [wk]; omega⟩)
          (ν' ⟨i.val, by simp⟩) := fun i ↦
        appendTuple_get_left_heq ν' u (Nat.zero_add i.val)
      have hμ' : ∀ i : Fin k, HEq (u' ⟨k + i.val, by simp [wk]; omega⟩)
          (μ ⟨i.val, by simp [wk]⟩) := fun i ↦ heq_b1 ν' μ _ (by simp)
      have hν2 : ∀ i : Fin k, HEq (u' ⟨2 * k + i.val, by simp [wk]; omega⟩)
          (ν ⟨i.val, by simp [wk]⟩) := fun i ↦ heq_b2 ν' μ ν _ (by simp [wk]; omega)
      rw [(evalFormula_placeReplicate2 I_s (tupleLexLtFormula (sig := sig) k) 0 (2 * k) _ _ _ _
            u' ν' ν hν' hν2).trans
          (evalFormula_tupleLexLtFormula A I_s k ν' ν),
        eval_tableHasEntryAt (sig := sig) k wt I_s ⟨0, by simp⟩ rfl k 0 _ _ _ _ u' μ ν' hμ' hν']
      rfl
    · rw [evalFormula_castCtxFormula, cast_appendTuple_symm, evalFormula_shiftFormula]
      exact evalFormula_siftResFormula A hk φ_mem R_rel σ hU s t
  have hS'_iff : ∀ (lam : Tuple A wr) (s t : Tuple A wt),
      psgsListSlice S' lam (appendTuple s t) ↔
        psgsListSlice S_rel lam (appendTuple s t) ∨
        (L = d ∧ (∀ st, ¬ psgsListSlice S_rel lam st) ∧
          (∀ lam' : Tuple A wr, numbTupleVal lam' < numbTupleVal lam →
            ∃ st, psgsListSlice S_rel lam' st) ∧
          (if checkOrd then τ ∉ groupSpan S_rel else True) ∧
          τ s = t) := by
    intro lam s t
    let u := appendTuple lam (appendTuple s t)
    change evalFormula A I_f (insListGenFormula checkOrd φ_mem) u ↔ _
    dsimp only [insListGenFormula]
    rw [evalFormula_or, evalFormula_predVar]
    refine or_congr Iff.rfl ?_
    rw [evalFormula_conjList]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    have hl : ∀ i : Fin r, HEq (u ⟨0 + i.val, by simp [wr]; omega⟩)
        (lam ⟨i.val, by simp [wr]⟩) := fun i ↦
      appendTuple_get_left_heq lam _ (Nat.zero_add i.val)
    refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
    · have hu0 : u = appendTuple nilTuple u := (appendTuple_nil_left nilTuple u).symm
      conv_lhs => rw [hu0]
      rw [evalFormula_weakenRightFormula, evalFormula_exTuple]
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
    · rw [evalFormula_not, eval_listHasEntryAt (sig :=
      sig) r wt I_f ⟨1, by simp⟩ rfl 0 _ _ u lam hl,
        not_exists]
      rfl
    · rw [evalFormula_allTuple]
      refine forall_congr' fun lam' ↦ ?_
      rw [evalFormula_imp]
      let u' := appendTuple lam' u
      have hl' : ∀ i : Fin r, HEq (u' ⟨0 + i.val, by simp [wr]; omega⟩)
          (lam' ⟨i.val, by simp⟩) := fun i ↦
        appendTuple_get_left_heq lam' u (Nat.zero_add i.val)
      have hl2 : ∀ i : Fin r, HEq (u' ⟨r + i.val, by simp [wr]; omega⟩)
          (lam ⟨i.val, by simp [wr]⟩) := fun i ↦ heq_b1 lam' lam _ (by simp)
      rw [(evalFormula_placeReplicate2 I_f (tupleLexLtFormula (sig := sig) r) 0 r _ _ _ _
            u' lam' lam hl' hl2).trans
          (evalFormula_tupleLexLtFormula A I_f r lam' lam),
        eval_listHasEntryAt (sig := sig) r wt I_f ⟨1, by simp⟩ rfl 0 _ _ u' lam' hl']
      rfl
    · cases checkOrd with
      | false => simp
      | true =>
        simp only [↓reduceIte, evalFormula_not]
        have hres_u : IsPermGraph
            (fun st ↦ evalFormula A I_f (weakenRightFormula (wt ++ wt) (psgsListWord r wt)
              (liftSiftToFullCtx k r wt (siftResFormula φ_mem))) (appendTuple st u)) τ := by
          intro a b; dsimp only
          rw [evalFormula_weakenRightFormula, evalFormula_liftSiftToFullCtx]
          exact evalFormula_siftResFormula A hk φ_mem R_rel σ hU a b
        rw [evalFormula_memClosureOrdF A I_f _ _ u hres_u]
        have hS_u : (fun pst : Tuple A (psgsListWord r wt) ↦ evalFormula A I_f
            (weakenRightFormula (psgsListWord r wt) (psgsListWord r wt)
              (.predVar (sig := sig) ⟨1, by simp⟩ fun i ↦ .var i))
            (appendTuple pst u)) = S_rel := by
          funext pst; apply propext
          rw [evalFormula_weakenRightFormula, evalFormula_predVar]; rfl
        rw [hS_u]
    · rw [evalFormula_shiftFormula, evalFormula_liftSiftToFullCtx]
      exact evalFormula_siftResFormula A hk φ_mem R_rel σ hU s t
  -- Immediate preservation of existing non-empty slices:
  have hR'_pres : ∀ μ ν, (∃ st, psgsTableSlice R_rel μ ν st) →
      psgsTableSlice R' μ ν = psgsTableSlice R_rel μ ν := by
    intro μ ν hne; funext st; apply propext
    conv_lhs => rw [← appendTuple_splitTuple st]
    conv_rhs => rw [← appendTuple_splitTuple st]
    rw [hR'_iff]
    exact ⟨fun h ↦ h.elim id fun h2 ↦ False.elim (let ⟨st₀, h0⟩ := hne; h2.2.2.2.1 st₀ h0), Or.inl⟩
  have hS'_pres : ∀ lam, (∃ st, psgsListSlice S_rel lam st) →
      psgsListSlice S' lam = psgsListSlice S_rel lam := by
    intro lam hne; funext st; apply propext
    conv_lhs => rw [← appendTuple_splitTuple st]
    conv_rhs => rw [← appendTuple_splitTuple st]
    rw [hS'_iff]
    exact ⟨fun h ↦ h.elim id fun h2 ↦ False.elim (let ⟨st₀, h0⟩ := hne; h2.2.1 st₀ h0), Or.inl⟩
  obtain ⟨s₀⟩ := tuple_nonempty_of_nonempty (A := A) wt
  have hpart_old := representsPSGSPrototypeCount_isPartialSGS hP
  have hT_eq_rowSet : (fun i : Fin d ↦ (psgsRowFinset R_rel i : Set _)) = rowSet := by
    funext i; rw [coe_psgsRowFinset, hrow_eq]
  -- Split on L < d vs L = d:
  by_cases hL_lt : L < d
  · -- Case 1: L < d. S' = S_rel, and τ is inserted into row L of R!
    have hS'_eq : S' = S_rel := by
      funext x; apply propext
      have hx : x = appendTuple (splitTupleLeft x)
          (appendTuple (splitTupleLeft (splitTupleRight x)) (splitTupleRight (splitTupleRight x)))
            := by
        rw [appendTuple_splitTuple (splitTupleRight x), appendTuple_splitTuple x]
      rw [hx]; change psgsListSlice S' _ _ ↔ psgsListSlice S_rel _ _
      rw [hS'_iff]; simp [Nat.ne_of_lt hL_lt]
    obtain ⟨cL, hcL1, hcLd, hoccL, hempL, h1L, hdistL⟩ := hP.row_seg ⟨L, hL_lt⟩
    -- Show τ is not in the same K'_{L + 1}-coset as any existing entry of row L:
    have hτ_new : ∀ ν : Tuple A wk, numbTupleVal ν < cL →
        ∀ ρ, IsPermGraph (psgsTableSlice R_rel (natToNumbTuple A k L) ν) ρ →
          ρ⁻¹ * τ ∉ K'_chain ⟨L + 1, Nat.succ_lt_succ hL_lt⟩ := by
      intro ν hν ρ hρ hmem
      have hnone := (partialSiftLevel_spec d rowSet inNext σ).2 (L + 1) (Nat.lt_succ_self L)
      rw [partialSiftAt_succ_of_lt rowSet inNext σ hL_lt, hL_some] at hnone
      dsimp only [Option.bind] at hnone
      rw [partialSiftStep_eq_none_iff] at hnone
      have hρ_row : ρ ∈ rowSet ⟨L, hL_lt⟩ := ⟨ν, lt_of_lt_of_le hν hcLd, hρ⟩
      have hρG : ρ ∈ G_chain ⟨L, Nat.lt_succ_of_lt hL_lt⟩ := by
        obtain ⟨ρ', hρ'K, hρ'⟩ := hoccL ν hν
        have heq := isPermGraph_unique hρ hρ'; subst heq
        rw [hKG] at hρ'K; exact hρ'K.2
      have hin : inNext ⟨L, hL_lt⟩ (ρ⁻¹ * τ) :=
        (hWit ⟨L, hL_lt⟩ _ ((G_chain _).mul_mem ((G_chain _).inv_mem hρG) hτG)).mp hmem.2
      exact hnone ⟨ρ, hρ_row, hin, fun τ' ⟨ν', hν'_lt, hτ'⟩ hin' ↦
        hU ⟨L, hL_lt⟩ τ hL_some ν' ν τ' ρ hν'_lt (lt_of_lt_of_le hν hcLd) hτ' hρ hin' hin⟩
    -- Deduce cL < d from index bound [K'_L : K'_{L + 1}] ≤ d:
    have hcL_lt_d : cL < d := by
      by_contra hge
      have hcd : cL = d := le_antisymm hcLd (Nat.le_of_not_lt hge)
      classical
      let pick : Fin (d + 1) → ↥(K'_chain ⟨L, Nat.lt_succ_of_lt hL_lt⟩) := fun j ↦
        if hj : j.val < d then
          let ν := natToNumbTuple A k j.val
          have hνc : numbTupleVal ν < cL := by
            rw [numbTupleVal_natToNumbTuple
              (lt_trans hj (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega))), hcd]; exact hj
          ⟨(hoccL ν hνc).choose, hK_le_K' _ (hoccL ν hνc).choose_spec.1⟩
        else ⟨τ, hτK'⟩
      let qMap : Fin (d + 1) →
          ↥(K'_chain ⟨L, Nat.lt_succ_of_lt hL_lt⟩) ⧸
            (K'_chain ⟨L + 1, Nat.succ_lt_succ hL_lt⟩).subgroupOf _ :=
        fun j ↦ Quotient.mk'' (pick j)
      have hinj : Function.Injective qMap := by
        intro j₁ j₂ hq
        have hrel := Quotient.exact' hq
        rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at hrel
        by_cases h1 : j₁.val < d <;> by_cases h2 : j₂.val < d
        · dsimp only [pick] at hrel; simp only [h1, h2, ↓reduceDIte] at hrel
          let ν₁ := natToNumbTuple A k j₁.val; let ν₂ := natToNumbTuple A k j₂.val
          have hp1 : numbTupleVal ν₁ = j₁.val := numbTupleVal_natToNumbTuple
            (lt_trans h1 (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)))
          have hp2 : numbTupleVal ν₂ = j₂.val := numbTupleVal_natToNumbTuple
            (lt_trans h2 (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)))
          let σ₁ := (hoccL ν₁ (by omega)).choose
          let σ₂ := (hoccL ν₂ (by omega)).choose
          have hσ₁ := (hoccL ν₁ (by omega)).choose_spec
          have hσ₂ := (hoccL ν₂ (by omega)).choose_spec
          have hquoK : σ₁⁻¹ * σ₂ ∈ K_chain ⟨L + 1, Nat.succ_lt_succ hL_lt⟩ := by
            rw [hKG]; refine ⟨?_, hrel.2⟩
            have hk1 : σ₁ ∈ K_chain 0 := hP.antitone (Fin.zero_le _) hσ₁.1
            have hk2 : σ₂ ∈ K_chain 0 := hP.antitone (Fin.zero_le _) hσ₂.1
            exact (K_chain 0).mul_mem ((K_chain 0).inv_mem hk1) hk2
          have hνeq := hdistL ν₁ ν₂ σ₁ σ₂ hσ₁.2 hσ₂.2 hquoK
          exact Fin.ext (by rw [← hp1, ← hp2, hνeq])
        · dsimp only [pick] at hrel; simp only [h1, h2, ↓reduceDIte] at hrel
          let ν₁ := natToNumbTuple A k j₁.val
          have hp1 : numbTupleVal ν₁ < cL := by
            rw [numbTupleVal_natToNumbTuple
              (lt_trans h1 (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega))), hcd]; exact h1
          exact False.elim (hτ_new ν₁ hp1 _ (hoccL ν₁ hp1).choose_spec.2 hrel)
        · dsimp only [pick] at hrel; simp only [h1, h2, ↓reduceDIte] at hrel
          let ν₂ := natToNumbTuple A k j₂.val
          have hp2 : numbTupleVal ν₂ < cL := by
            rw [numbTupleVal_natToNumbTuple
              (lt_trans h2 (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega))), hcd]; exact h2
          simp only [Subgroup.coe_mul, Subgroup.coe_inv] at hrel
          have hinv := (K'_chain ⟨L + 1, Nat.succ_lt_succ hL_lt⟩).inv_mem hrel
          rw [mul_inv_rev, inv_inv] at hinv
          exact False.elim (hτ_new ν₂ hp2 _ (hoccL ν₂ hp2).choose_spec.2 hinv)
        · exact Fin.ext (by omega)
      have hcard := Nat.card_le_card_of_injective qMap hinj
      rw [Nat.card_fin] at hcard
      let iL : Fin d := ⟨L, hL_lt⟩
      have hidx := hK'_idx iL
      change d + 1 ≤ (K'_chain iL.succ).relIndex (K'_chain iL.castSucc) at hcard
      omega
    -- Exact Characterization of R' slices:
    have hR'_slice : ∀ (μ ν : Tuple A wk),
        if numbTupleVal μ = L ∧ numbTupleVal ν = cL then
          IsPermGraph (psgsTableSlice R' μ ν) τ
        else psgsTableSlice R' μ ν = psgsTableSlice R_rel μ ν := by
      intro μ ν
      have hμ_eq_iff : numbTupleVal μ = L ↔ μ = natToNumbTuple A k L := by
        have hLp : L < (Fintype.card A + 1) ^ k :=
          lt_trans hL_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega))
        exact ⟨fun h ↦ numbTupleVal_injective (h.trans (numbTupleVal_natToNumbTuple hLp).symm),
          fun h ↦ h ▸ numbTupleVal_natToNumbTuple hLp⟩
      by_cases hhit : numbTupleVal μ = L ∧ numbTupleVal ν = cL
      · simp only [hhit, and_self, ↓reduceIte]
        have hμL : μ = natToNumbTuple A k L := hμ_eq_iff.mp hhit.1
        intro s t
        rw [hR'_iff]
        have hemp_cur : ∀ st, ¬ psgsTableSlice R_rel μ ν st := by
          rw [hμL]; exact hempL ν (by omega)
        have hprev_ne : ∀ ν' : Tuple A wk, numbTupleVal ν' < numbTupleVal ν →
            ∃ st, psgsTableSlice R_rel μ ν' st := by
          intro ν' hν'
          rw [hμL]
          obtain ⟨ρ, _, hρ⟩ := hoccL ν' (by omega)
          exact ⟨appendTuple s₀ (ρ s₀), (hρ s₀ (ρ s₀)).mpr rfl⟩
        exact ⟨fun h ↦ h.elim (fun h0 ↦ False.elim (hemp_cur _ h0)) (fun h1 ↦ h1.2.2.2.2.2),
          fun hτs ↦ Or.inr ⟨by rw [hhit.1]; exact hL_lt, by rw [hhit.2]; exact hcL_lt_d, hhit.1,
            hemp_cur, hprev_ne, hτs⟩⟩
      · simp only [hhit, ↓reduceIte]
        funext st; apply propext
        conv_lhs => rw [← appendTuple_splitTuple st]
        conv_rhs => rw [← appendTuple_splitTuple st]
        rw [hR'_iff]
        refine ⟨fun h ↦ h.elim id fun ⟨hμd, hνd, hμL_val, hemp_ν, hprev_ν, _⟩ ↦ ?_, Or.inl⟩
        exfalso; apply hhit; refine ⟨hμL_val, ?_⟩
        have hμL : μ = natToNumbTuple A k L := hμ_eq_iff.mp hμL_val
        rw [hμL] at hemp_ν hprev_ν
        have hge : cL ≤ numbTupleVal ν := by
          by_contra hlt
          obtain ⟨ρ, _, hρ⟩ := hoccL ν (by omega)
          exact hemp_ν (appendTuple s₀ (ρ s₀)) ((hρ s₀ (ρ s₀)).mpr rfl)
        have hle : numbTupleVal ν ≤ cL := by
          by_contra hgt
          have hcLp : cL < (Fintype.card A + 1) ^ k :=
            lt_trans hcL_lt_d (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega))
          obtain ⟨st', hst'⟩ := hprev_ν (natToNumbTuple A k cL)
            (by rw [numbTupleVal_natToNumbTuple hcLp]; omega)
          exact hempL (natToNumbTuple A k cL) (by rw [numbTupleVal_natToNumbTuple hcLp]) st' hst'
        omega
    -- Verify RepresentsPSGSPrototypeCount for (R', S'):
    have hrow_sub : ∀ i : Fin d, psgsRowFinset R_rel i ⊆ psgsRowFinset R' i := by
      intro i ρ hρ
      rw [mem_psgsRowFinset_iff] at hρ ⊢
      rcases hρ with ⟨ν, hν⟩
      refine ⟨ν, ?_⟩
      rw [hR'_pres _ ν ⟨appendTuple s₀ (ρ s₀), (hν s₀ (ρ s₀)).mpr rfl⟩]
      exact hν
    have hτ_in_R' : τ ∈ psgsRowFinset R' ⟨L, hL_lt⟩ := by
      rw [mem_psgsRowFinset_iff]
      have hLp : L < (Fintype.card A + 1) ^ k :=
        lt_trans hL_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega))
      have hcLp : cL < (Fintype.card A + 1) ^ k :=
        lt_trans hcL_lt_d (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega))
      refine ⟨natToNumbTuple A k cL, ?_⟩
      have hs := hR'_slice (natToNumbTuple A k L) (natToNumbTuple A k cL)
      simp only [numbTupleVal_natToNumbTuple hLp, numbTupleVal_natToNumbTuple hcLp, and_self,
        ↓reduceIte] at hs
      exact hs
    have h1_R' : ∀ i : Fin d, (1 : Equiv.Perm (Tuple A wt)) ∈ psgsRowFinset R' i :=
      fun i ↦ hrow_sub i (hpart_old.2.2.1 i)
    have hσ_prod : σ ∈ psgsProdSet (psgsRowFinset R') (groupSpan S') 0 := by
      have hL_some' : partialSiftAt d (fun i ↦ (psgsRowFinset R_rel i : Set _)) inNext σ L =
          some τ := by rwa [hT_eq_rowSet]
      refine partialSift_mem_psgsProdSet h1_R' hrow_sub L hL_le hL_some' ?_
      refine ⟨τ, ?_, 1, (groupSpan S').one_mem, (mul_one τ).symm⟩
      rw [mem_suffixProdSet_of_lt hL_lt]
      exact ⟨τ, hτ_in_R', 1, one_mem_suffixProdSet h1_R' (L + 1), (mul_one τ).symm⟩
    refine ⟨m_cnt, le_rfl, Nat.le_succ _, ?_, ?_, hR'_pres, hS'_pres, hσ_prod⟩
    · refine
        { antitone := hK'_anti
          relIndex_le := hK'_idx
          table_out_empty := fun μ ν hout st ↦ by
            have hne : ¬ (numbTupleVal μ = L ∧ numbTupleVal ν = cL) := by
              rintro ⟨h1, h2⟩; rcases hout with h | h <;> omega
            have hs := hR'_slice μ ν; simp only [hne, ↓reduceIte] at hs
            rw [hs]; exact hP.table_out_empty μ ν hout st
          row_seg := fun i ↦ by
            by_cases hiL : i.val = L
            · have hi_eq : i = ⟨L, hL_lt⟩ := Fin.ext hiL
              subst hi_eq
              have hLp : L < (Fintype.card A + 1) ^ k :=
                lt_trans hL_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega))
              refine ⟨cL + 1, by omega, by omega, ?_, ?_, ?_, ?_⟩
              · intro ν hν
                by_cases hνc : numbTupleVal ν < cL
                · obtain ⟨ρ, hρK, hρ⟩ := hoccL ν hνc
                  have hs := hR'_slice (natToNumbTuple A k L) ν
                  have hne : ¬ (numbTupleVal (natToNumbTuple A k L) = L ∧ numbTupleVal ν = cL) :=
                    fun h ↦ by omega
                  simp only [hne, ↓reduceIte] at hs
                  exact ⟨ρ, hK_le_K' _ hρK, hs.symm ▸ hρ⟩
                · have hνeq : numbTupleVal ν = cL := by omega
                  have hs := hR'_slice (natToNumbTuple A k L) ν
                  simp only [numbTupleVal_natToNumbTuple hLp, hνeq, and_self, ↓reduceIte] at hs
                  exact ⟨τ, hτK', hs⟩
              · intro ν hν st
                have hs := hR'_slice (natToNumbTuple A k L) ν
                have hne : ¬ (numbTupleVal (natToNumbTuple A k L) = L ∧ numbTupleVal ν = cL) :=
                  fun h ↦ by omega
                simp only [hne, ↓reduceIte] at hs
                rw [hs]; exact hempL ν (by omega) st
              · have hs := hR'_slice (natToNumbTuple A k L) (natToNumbTuple A k 0)
                have h0p : 0 < (Fintype.card A + 1) ^ k := pow_pos (Nat.succ_pos _) k
                have hne : ¬ (numbTupleVal (natToNumbTuple A k L) = L ∧
                    numbTupleVal (natToNumbTuple A k 0) = cL) := by
                  rw [numbTupleVal_natToNumbTuple h0p]; omega
                simp only [hne, ↓reduceIte] at hs
                exact hs.symm ▸ h1L
              · intro ν₁ ν₂ σ₁ σ₂ h₁ h₂ hmul
                have check_lt : ∀ ν₀ σ₀,
                    IsPermGraph (psgsTableSlice R' (natToNumbTuple A k L) ν₀) σ₀ →
                      numbTupleVal ν₀ < cL ∨ (numbTupleVal ν₀ = cL ∧ σ₀ = τ) := by
                  intro ν₀ σ₀ h₀
                  by_cases hlt0 : numbTupleVal ν₀ < cL
                  · exact Or.inl hlt0
                  · by_cases heq0 : numbTupleVal ν₀ = cL
                    · have hs := hR'_slice (natToNumbTuple A k L) ν₀
                      simp only [numbTupleVal_natToNumbTuple hLp, heq0, and_self, ↓reduceIte] at hs
                      exact Or.inr ⟨heq0, isPermGraph_unique h₀ hs⟩
                    · have hs := hR'_slice (natToNumbTuple A k L) ν₀
                      have hne : ¬ (numbTupleVal (natToNumbTuple A k L) = L ∧
                          numbTupleVal ν₀ = cL) := fun h ↦ heq0 h.2
                      simp only [hne, ↓reduceIte] at hs
                      rw [hs] at h₀
                      exact False.elim (hempL ν₀ (by omega) (appendTuple s₀ (σ₀ s₀))
                        ((h₀ s₀ (σ₀ s₀)).mpr rfl))
                rcases check_lt ν₁ σ₁ h₁ with hlt1 | ⟨heq1, rfl⟩ <;>
                  rcases check_lt ν₂ σ₂ h₂ with hlt2 | ⟨heq2, rfl⟩
                · have hs1 := hR'_slice (natToNumbTuple A k L) ν₁
                  have hs2 := hR'_slice (natToNumbTuple A k L) ν₂
                  have hne1 : ¬ (numbTupleVal (natToNumbTuple A k L) = L ∧
                      numbTupleVal ν₁ = cL) := fun h ↦ by omega
                  have hne2 : ¬ (numbTupleVal (natToNumbTuple A k L) = L ∧
                      numbTupleVal ν₂ = cL) := fun h ↦ by omega
                  simp only [hne1, hne2, ↓reduceIte] at hs1 hs2
                  rw [hs1] at h₁; rw [hs2] at h₂
                  obtain ⟨ρ₁, hρ₁K, hρ₁⟩ := hoccL ν₁ hlt1
                  obtain ⟨ρ₂, hρ₂K, hρ₂⟩ := hoccL ν₂ hlt2
                  have he1 := isPermGraph_unique h₁ hρ₁; subst he1
                  have he2 := isPermGraph_unique h₂ hρ₂; subst he2
                  have hquoK : σ₁⁻¹ * σ₂ ∈ K_chain ⟨L + 1, Nat.succ_lt_succ hL_lt⟩ := by
                    rw [hKG]; refine ⟨?_, hmul.2⟩
                    exact (K_chain 0).mul_mem
                      ((K_chain 0).inv_mem (hP.antitone (Fin.zero_le _) hρ₁K))
                      (hP.antitone (Fin.zero_le _) hρ₂K)
                  exact hdistL ν₁ ν₂ σ₁ σ₂ h₁ h₂ hquoK
                · have hs1 := hR'_slice (natToNumbTuple A k L) ν₁
                  have hne1 : ¬ (numbTupleVal (natToNumbTuple A k L) = L ∧
                      numbTupleVal ν₁ = cL) := fun h ↦ by omega
                  simp only [hne1, ↓reduceIte] at hs1
                  rw [hs1] at h₁
                  exact False.elim (hτ_new ν₁ hlt1 σ₁ h₁ hmul)
                · have hs2 := hR'_slice (natToNumbTuple A k L) ν₂
                  have hne2 : ¬ (numbTupleVal (natToNumbTuple A k L) = L ∧
                      numbTupleVal ν₂ = cL) := fun h ↦ by omega
                  simp only [hne2, ↓reduceIte] at hs2
                  rw [hs2] at h₂
                  have hinv := (K'_chain ⟨L + 1, Nat.succ_lt_succ hL_lt⟩).inv_mem hmul
                  rw [mul_inv_rev, inv_inv] at hinv
                  exact False.elim (hτ_new ν₂ hlt2 σ₂ h₂ hinv)
                · exact numbTupleVal_injective (heq1.trans heq2.symm)
            · obtain ⟨ci, hci1, hcid, hocci, hempi, h1i, hdisti⟩ := hP.row_seg i
              have hip : i.val < (Fintype.card A + 1) ^ k :=
                lt_trans i.isLt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega))
              have hslice_i : ∀ ν, psgsTableSlice R' (natToNumbTuple A k i.val) ν =
                  psgsTableSlice R_rel (natToNumbTuple A k i.val) ν := fun ν ↦ by
                have hs := hR'_slice (natToNumbTuple A k i.val) ν
                have hne : ¬ (numbTupleVal (natToNumbTuple A k i.val) = L ∧
                  numbTupleVal ν = cL) := by
                  rw [numbTupleVal_natToNumbTuple hip]; exact fun h ↦ hiL h.1
                simpa [hne] using hs
              refine ⟨ci, hci1, hcid, fun ν hν ↦ ?_, fun ν hν ↦ by rw [hslice_i]; exact hempi ν hν,
                by rw [hslice_i]; exact h1i, fun ν₁ ν₂ σ₁ σ₂ h₁ h₂ hmul ↦ ?_⟩
              · rw [hslice_i]
                obtain ⟨ρ, hρK, hρ⟩ := hocci ν hν
                exact ⟨ρ, hK_le_K' _ hρK, hρ⟩
              · rw [hslice_i] at h₁ h₂
                have h1K : σ₁ ∈ K_chain i.castSucc := by
                  by_cases hlt : numbTupleVal ν₁ < ci
                  · obtain ⟨ρ, hρK, hρ⟩ := hocci ν₁ hlt
                    exact (isPermGraph_unique h₁ hρ) ▸ hρK
                  · exact False.elim (hempi ν₁ (Nat.le_of_not_lt hlt)
                      (appendTuple s₀ (σ₁ s₀)) ((h₁ s₀ (σ₁ s₀)).mpr rfl))
                have h2K : σ₂ ∈ K_chain i.castSucc := by
                  by_cases hlt : numbTupleVal ν₂ < ci
                  · obtain ⟨ρ, hρK, hρ⟩ := hocci ν₂ hlt
                    exact (isPermGraph_unique h₂ hρ) ▸ hρK
                  · exact False.elim (hempi ν₂ (Nat.le_of_not_lt hlt)
                      (appendTuple s₀ (σ₂ s₀)) ((h₂ s₀ (σ₂ s₀)).mpr rfl))
                have hquoK : σ₁⁻¹ * σ₂ ∈ K_chain i.succ := by
                  rw [hKG]; refine ⟨?_, hmul.2⟩
                  exact (K_chain 0).mul_mem
                    ((K_chain 0).inv_mem (hP.antitone (Fin.zero_le _) h1K))
                    (hP.antitone (Fin.zero_le _) h2K)
                exact hdisti ν₁ ν₂ σ₁ σ₂ h₁ h₂ hquoK
          list_count_bounds := hP.list_count_bounds
          list_occupied := fun lam hlam ↦ by
            rw [hS'_eq]
            obtain ⟨ρ, hρK, hρ⟩ := hP.list_occupied lam hlam
            exact ⟨ρ, hK_le_K' _ hρK, hρ⟩
          list_empty := fun lam hlam ↦ by rw [hS'_eq]; exact hP.list_empty lam hlam
          list_zero_one := by rw [hS'_eq]; exact hP.list_zero_one
          generates := by
            rw [hK'_zero, hK'0_eq_τ, hS'_eq]
            have hunion : (⋃ i : Fin d, psgsRowPermSet R' i) ∪ definedPermSet S_rel =
                ((⋃ i : Fin d, psgsRowPermSet R_rel i) ∪ definedPermSet S_rel) ∪ {τ} := by
              ext ρ; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff]
              constructor
              · rintro (⟨i, ν, hν⟩ | hS)
                · by_cases hhit : numbTupleVal (natToNumbTuple A k i.val) = L ∧ numbTupleVal ν = cL
                  · have hs := hR'_slice (natToNumbTuple A k i.val) ν
                    simp only [hhit, and_self, ↓reduceIte] at hs
                    exact Or.inr (isPermGraph_unique hν hs)
                  · have hs := hR'_slice (natToNumbTuple A k i.val) ν
                    simp only [hhit, ↓reduceIte] at hs
                    exact Or.inl (Or.inl ⟨i, ν, hs ▸ hν⟩)
                · exact Or.inl (Or.inr hS)
              · rintro ((⟨i, ν, hν⟩ | hS) | rfl)
                · exact Or.inl ⟨i, ν, by
                    rw [hR'_pres _ ν ⟨appendTuple s₀ (ρ s₀), (hν s₀ (ρ s₀)).mpr rfl⟩]; exact hν⟩
                · exact Or.inr hS
                · have hτm := (mem_psgsRowFinset_iff R' ⟨L, hL_lt⟩ τ).mp hτ_in_R'
                  exact Or.inl ⟨⟨L, hL_lt⟩, hτm⟩
            rw [hunion, Subgroup.closure_union, hP.generates]
            conv_lhs => arg 1; rw [← Subgroup.closure_eq (K_chain 0)]
            exact (Subgroup.closure_union _ _).symm }
    · intro hco
      rw [hS'_eq]
      rcases hCap with ⟨_, _, hirr⟩ | ⟨hco', _⟩
      · exact hirr
      · rw [hco] at hco'; cases hco'
  · -- Case 2: L = d. R' = R_rel, and τ ∈ K'_d is handled by insListGenFormula!
    have hLd : L = d := le_antisymm hL_le (Nat.le_of_not_lt hL_lt)
    have hR'_eq : R' = R_rel := by
      funext x; apply propext
      have hx : x = appendTuple (splitTupleLeft x) (appendTuple
          (splitTupleLeft (splitTupleRight x))
          (appendTuple (splitTupleLeft (splitTupleRight (splitTupleRight x)))
            (splitTupleRight (splitTupleRight (splitTupleRight x))))) := by
        rw [appendTuple_splitTuple (splitTupleRight (splitTupleRight x)),
          appendTuple_splitTuple (splitTupleRight x), appendTuple_splitTuple x]
      rw [hx]; change psgsTableSlice R' _ _ _ ↔ psgsTableSlice R_rel _ _ _
      rw [hR'_iff]
      refine ⟨fun h ↦ h.elim id fun ⟨h1, _, h3, _⟩ ↦ by omega, Or.inl⟩
    have hrow'_eq : psgsRowFinset R' = psgsRowFinset R_rel := by rw [hR'_eq]
    have h1_R : ∀ i : Fin d, (1 : Equiv.Perm (Tuple A wt)) ∈ psgsRowFinset R_rel i :=
      hpart_old.2.2.1
    have hrow_seg_K' : ∀ i : Fin d, ∃ c : ℕ, 1 ≤ c ∧ c ≤ d ∧
        (∀ ν : Tuple A wk, numbTupleVal ν < c →
          ∃ ρ ∈ K'_chain i.castSucc,
            IsPermGraph (psgsTableSlice R_rel (natToNumbTuple A k i.val) ν) ρ) ∧
        (∀ ν : Tuple A wk, c ≤ numbTupleVal ν →
          ∀ st, ¬ psgsTableSlice R_rel (natToNumbTuple A k i.val) ν st) ∧
        IsPermGraph (psgsTableSlice R_rel (natToNumbTuple A k i.val) (natToNumbTuple A k 0)) 1 ∧
        ∀ ν₁ ν₂ : Tuple A wk, ∀ σ₁ σ₂,
          IsPermGraph (psgsTableSlice R_rel (natToNumbTuple A k i.val) ν₁) σ₁ →
          IsPermGraph (psgsTableSlice R_rel (natToNumbTuple A k i.val) ν₂) σ₂ →
          σ₁⁻¹ * σ₂ ∈ K'_chain i.succ → ν₁ = ν₂ := by
      intro i
      obtain ⟨ci, hci1, hcid, hocci, hempi, h1i, hdisti⟩ := hP.row_seg i
      refine ⟨ci, hci1, hcid, fun ν hν ↦ ?_, hempi, h1i, fun ν₁ ν₂ σ₁ σ₂ h₁ h₂ hmul ↦ ?_⟩
      · obtain ⟨ρ, hρK, hρ⟩ := hocci ν hν
        exact ⟨ρ, hK_le_K' _ hρK, hρ⟩
      · have h1K : σ₁ ∈ K_chain i.castSucc := by
          by_cases hlt : numbTupleVal ν₁ < ci
          · obtain ⟨ρ, hρK, hρ⟩ := hocci ν₁ hlt
            exact (isPermGraph_unique h₁ hρ) ▸ hρK
          · exact False.elim (hempi ν₁ (Nat.le_of_not_lt hlt)
              (appendTuple s₀ (σ₁ s₀)) ((h₁ s₀ (σ₁ s₀)).mpr rfl))
        have h2K : σ₂ ∈ K_chain i.castSucc := by
          by_cases hlt : numbTupleVal ν₂ < ci
          · obtain ⟨ρ, hρK, hρ⟩ := hocci ν₂ hlt
            exact (isPermGraph_unique h₂ hρ) ▸ hρK
          · exact False.elim (hempi ν₂ (Nat.le_of_not_lt hlt)
              (appendTuple s₀ (σ₂ s₀)) ((h₂ s₀ (σ₂ s₀)).mpr rfl))
        have hquoK : σ₁⁻¹ * σ₂ ∈ K_chain i.succ := by
          rw [hKG]; refine ⟨?_, hmul.2⟩
          exact (K_chain 0).mul_mem
            ((K_chain 0).inv_mem (hP.antitone (Fin.zero_le _) h1K))
            (hP.antitone (Fin.zero_le _) h2K)
        exact hdisti ν₁ ν₂ σ₁ σ₂ h₁ h₂ hquoK
    -- Does insListGenFormula actually insert τ?
    by_cases hguard : (if checkOrd then τ ∉ groupSpan S_rel else True)
    · -- Yes, τ is inserted at slot m_cnt!
      have hm_lt_pow : m_cnt < (Fintype.card A + 1) ^ r ∧
          (checkOrd = true →
            2 ^ m_cnt ≤ Nat.card (Subgroup.closure (definedPermSet S_rel ∪ {τ}))) := by
        rcases hCap with ⟨hco, hr_eq, hirr⟩ | ⟨hco, hmlt⟩
        · subst hco; subst hr_eq
          simp only [↓reduceIte] at hguard
          have hdb := doubling_card_bound hirr hP.list_count_bounds.1 hguard
          exact ⟨hdb.1, fun _ ↦ hdb.2⟩
        · exact ⟨hmlt, fun h ↦ by rw [hco] at h; cases h⟩
      have hS'_slice : ∀ lam : Tuple A wr,
          if numbTupleVal lam = m_cnt then IsPermGraph (psgsListSlice S' lam) τ
          else psgsListSlice S' lam = psgsListSlice S_rel lam := by
        intro lam
        by_cases hlm : numbTupleVal lam = m_cnt
        · simp only [hlm, ↓reduceIte]
          intro s t; rw [hS'_iff]
          have hemp_cur := hP.list_empty lam (by omega)
          have hprev_ne : ∀ lam' : Tuple A wr, numbTupleVal lam' < numbTupleVal lam →
              ∃ st, psgsListSlice S_rel lam' st := fun lam' hlt ↦ by
            obtain ⟨ρ, _, hρ⟩ := hP.list_occupied lam' (by omega)
            exact ⟨appendTuple s₀ (ρ s₀), (hρ s₀ (ρ s₀)).mpr rfl⟩
          exact ⟨fun h ↦ h.elim (fun h0 ↦ False.elim (hemp_cur _ h0)) (fun h1 ↦ h1.2.2.2.2),
            fun hτs ↦ Or.inr ⟨hLd, hemp_cur, hprev_ne, hguard, hτs⟩⟩
        · simp only [hlm, ↓reduceIte]
          funext st; apply propext
          conv_lhs => rw [← appendTuple_splitTuple st]
          conv_rhs => rw [← appendTuple_splitTuple st]
          rw [hS'_iff]
          refine ⟨fun h ↦ h.elim id fun ⟨_, hemp_l, hprev_l, _, _⟩ ↦ ?_, Or.inl⟩
          exfalso; apply hlm
          have hge : m_cnt ≤ numbTupleVal lam := by
            by_contra hlt
            obtain ⟨ρ, _, hρ⟩ := hP.list_occupied lam (by omega)
            exact hemp_l (appendTuple s₀ (ρ s₀)) ((hρ s₀ (ρ s₀)).mpr rfl)
          have hle : numbTupleVal lam ≤ m_cnt := by
            by_contra hgt
            obtain ⟨st', hst'⟩ := hprev_l (natToNumbTuple A r m_cnt)
              (by rw [numbTupleVal_natToNumbTuple hm_lt_pow.1]; omega)
            exact hP.list_empty (natToNumbTuple A r m_cnt)
              (by rw [numbTupleVal_natToNumbTuple hm_lt_pow.1]) st' hst'
          omega
      have hdef_S' : definedPermSet S' = definedPermSet S_rel ∪ {τ} := by
        ext ρ; simp only [mem_definedPermSet_iff, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨lam, hlam⟩
          by_cases hlm : numbTupleVal lam = m_cnt
          · have hs := hS'_slice lam; simp only [hlm, ↓reduceIte] at hs
            exact Or.inr (isPermGraph_unique hlam hs)
          · have hs := hS'_slice lam; simp only [hlm, ↓reduceIte] at hs
            refine Or.inl ⟨lam, ?_⟩
            change IsPermGraph (psgsListSlice S_rel lam) ρ
            rw [← hs]; exact hlam
        · rintro (⟨lam, hlam⟩ | rfl)
          · exact ⟨lam, by
              change IsPermGraph (psgsListSlice S' lam) ρ
              rw [hS'_pres lam ⟨appendTuple s₀ (ρ s₀), (hlam s₀ (ρ s₀)).mpr rfl⟩]; exact hlam⟩
          · refine ⟨natToNumbTuple A r m_cnt, ?_⟩
            change IsPermGraph (psgsListSlice S' (natToNumbTuple A r m_cnt)) τ
            have hs := hS'_slice (natToNumbTuple A r m_cnt)
            simpa [numbTupleVal_natToNumbTuple hm_lt_pow.1] using hs
      have hspan_S' : groupSpan S' = Subgroup.closure (definedPermSet S_rel ∪ {τ}) := by
        rw [groupSpan_def, hdef_S']
      have hτ_in_S' : τ ∈ groupSpan S' := by
        rw [hspan_S']; exact Subgroup.subset_closure (Or.inr rfl)
      have hσ_prod : σ ∈ psgsProdSet (psgsRowFinset R') (groupSpan S') 0 := by
        rw [hrow'_eq]
        have hL_some' : partialSiftAt d (fun i ↦ (psgsRowFinset R_rel i : Set _)) inNext σ d =
            some τ := by
          rw [hT_eq_rowSet]
          exact (congrArg (partialSiftAt d rowSet inNext σ) hLd.symm).trans hL_some
        refine partialSift_mem_psgsProdSet h1_R (fun _ ↦ Finset.Subset.rfl) d le_rfl hL_some' ?_
        exact ⟨1, by rw [mem_suffixProdSet_of_ge le_rfl], τ, hτ_in_S', (one_mul τ).symm⟩
      refine ⟨m_cnt + 1, Nat.le_succ _, le_rfl, ?_, ?_, hR'_pres, hS'_pres, hσ_prod⟩
      · rw [hR'_eq]
        refine
          { antitone := hK'_anti
            relIndex_le := hK'_idx
            table_out_empty := hP.table_out_empty
            row_seg := hrow_seg_K'
            list_count_bounds := ⟨by omega, hm_lt_pow.1⟩
            list_occupied := fun lam hlam ↦ by
              by_cases hlt : numbTupleVal lam < m_cnt
              · obtain ⟨ρ, hρK, hρ⟩ := hP.list_occupied lam hlt
                have hs := hS'_slice lam
                simp only [Nat.ne_of_lt hlt, ↓reduceIte] at hs
                exact ⟨ρ, hK_le_K' _ hρK, hs.symm ▸ hρ⟩
              · have heq : numbTupleVal lam = m_cnt := by omega
                have hs := hS'_slice lam; simp only [heq, ↓reduceIte] at hs
                have hτKd : τ ∈ K'_chain ⟨d, Nat.lt_succ_self d⟩ := by simpa [hLd] using hτK'
                exact ⟨τ, hτKd, hs⟩
            list_empty := fun lam hlam st ↦ by
              have hs := hS'_slice lam
              simp only [show numbTupleVal lam ≠ m_cnt by omega, ↓reduceIte] at hs
              rw [hs]; exact hP.list_empty lam (by omega) st
            list_zero_one := by
              have hs := hS'_slice (natToNumbTuple A r 0)
              have h0p : 0 < (Fintype.card A + 1) ^ r := pow_pos (Nat.succ_pos _) r
              have h1m := hP.list_count_bounds.1
              simp only [numbTupleVal_natToNumbTuple h0p, show 0 ≠ m_cnt by omega, ↓reduceIte] at hs
              exact hs.symm ▸ hP.list_zero_one
            generates := by
              rw [hK'_zero, hK'0_eq_τ, hdef_S', ← Set.union_assoc, Subgroup.closure_union,
                hP.generates]
              conv_lhs => arg 1; rw [← Subgroup.closure_eq (K_chain 0)]
              exact (Subgroup.closure_union _ _).symm }
      · intro hco
        rw [Nat.add_sub_cancel, hspan_S']
        exact hm_lt_pow.2 hco
    · -- Subcase: checkOrd = true and τ ∈ groupSpan S_rel! S' = S_rel and K'_0 = K_0!
      have hco_true : checkOrd = true := by
        cases checkOrd with
        | false => simp at hguard
        | true => rfl
      subst hco_true
      simp only [↓reduceIte, not_not] at hguard
      have hS'_eq : S' = S_rel := by
        funext x; apply propext
        have hx : x = appendTuple (splitTupleLeft x)
            (appendTuple (splitTupleLeft (splitTupleRight x))
              (splitTupleRight (splitTupleRight x))) := by
          rw [appendTuple_splitTuple (splitTupleRight x), appendTuple_splitTuple x]
        rw [hx]; change psgsListSlice S' _ _ ↔ psgsListSlice S_rel _ _
        rw [hS'_iff]; simp [hguard]
      have hτK0 : τ ∈ K_chain 0 := by
        have hSle : groupSpan S_rel ≤ K_chain ⟨d, Nat.lt_succ_self d⟩ := by
          rw [groupSpan_def, Subgroup.closure_le]
          rintro ρ ⟨lam, hlam⟩
          by_cases hlt : numbTupleVal lam < m_cnt
          · obtain ⟨ρ', hρ'K, hρ'⟩ := hP.list_occupied lam hlt
            exact (isPermGraph_unique hlam hρ') ▸ hρ'K
          · exact False.elim (hP.list_empty lam (Nat.le_of_not_lt hlt)
              (appendTuple s₀ (ρ s₀)) ((hlam s₀ (ρ s₀)).mpr rfl))
        exact hP.antitone (Fin.zero_le _) (hSle hguard)
      have hK'0_eq_K0 : K'_0 = K_chain 0 := by
        rw [hK'0_eq_τ]
        exact le_antisymm
          ((Subgroup.closure_le _).mpr
            (Set.union_subset le_rfl (Set.singleton_subset_iff.mpr hτK0)))
          (fun _ hx ↦ Subgroup.subset_closure (Or.inl hx))
      have hK'_eq_K : K'_chain = K_chain := by
        funext j; dsimp only [K'_chain]; rw [hK'0_eq_K0, ← hKG j]
      have hσ_prod : σ ∈ psgsProdSet (psgsRowFinset R') (groupSpan S') 0 := by
        rw [hrow'_eq, hS'_eq]
        have hL_some' : partialSiftAt d (fun i ↦ (psgsRowFinset R_rel i : Set _)) inNext σ d =
            some τ := by
          rw [hT_eq_rowSet]
          exact (congrArg (partialSiftAt d rowSet inNext σ) hLd.symm).trans hL_some
        refine partialSift_mem_psgsProdSet h1_R (fun _ ↦ Finset.Subset.rfl) d le_rfl hL_some' ?_
        exact ⟨1, by rw [mem_suffixProdSet_of_ge le_rfl], τ, hguard, (one_mul τ).symm⟩
      refine ⟨m_cnt, le_rfl, Nat.le_succ _, ?_, ?_, hR'_pres, hS'_pres, hσ_prod⟩
      · rw [hR'_eq, hS'_eq, hK'_eq_K]; exact hP
      · intro _
        rw [hS'_eq]
        rcases hCap with ⟨_, _, hirr⟩ | ⟨hco', _⟩
        · exact hirr
        · cases hco'

/-- **Lemma (`lem:ins_psgs`, `SubgroupComputation.tex:163-177`)**: `insTableFormula` (in `FPC`
whenever `φ_mem` is in `FPC`) and `insListFormula` (in `FP + ord`) insert a single permutation
`σ ∈ G_0` into an irredundant PSGS prototype `(R_rel, S_rel)` for `K_j = K_0 ⊓ G_j`, yielding an
irredundant PSGS prototype for `⟨K_0, σ⟩ ⊓ G_j`. -/
theorem lem_ins_psgs {k : ℕ} (hk : 1 ≤ k) {wt : List VarSort}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb)) :
    (IsFPC φ_mem → IsFPC (insTableFormula φ_mem)) ∧
    ∀ (A : Type u) [Fintype A] [TypedStructure sig A] [Nonempty A]
      {G_chain K_chain : Fin ((Fintype.card A) ^ k + 1) → Subgroup (Equiv.Perm (Tuple A wt))},
      Antitone G_chain →
      (∀ i : Fin ((Fintype.card A) ^ k),
        (G_chain i.succ).relIndex (G_chain i.castSucc) ≤ (Fintype.card A) ^ k) →
      (∀ (i : Fin ((Fintype.card A) ^ k)) (ρ : Equiv.Perm (Tuple A wt)),
        ρ ∈ G_chain i.castSucc →
          (ρ ∈ G_chain i.succ ↔
            @evalFormula (sigExtendRel sig (wt ++ wt)) A _
              (structExtendRel (permGraphTuple ρ)) [] _ PredAssign.nil φ_mem
              (natToNumbTuple A k i.val))) →
      (∀ j : Fin ((Fintype.card A) ^ k + 1), K_chain j = K_chain 0 ⊓ G_chain j) →
      ∀ {R_rel : Tuple A (psgsTableWord k wt) → Prop}
        {S_rel : Tuple A (psgsListWord (2 * wt.length) wt) → Prop},
      RepresentsOrdPSGSPrototype k K_chain R_rel S_rel →
      ∀ {σ : Equiv.Perm (Tuple A wt)}, σ ∈ G_chain 0 →
        let I_s : PredAssign A (siftPredCtx k wt) :=
          PredAssign.cons R_rel (PredAssign.cons (permGraphTuple σ) PredAssign.nil)
        let I_f : PredAssign A (psgsFullPredCtx k (2 * wt.length) wt) :=
          PredAssign.cons R_rel
            (PredAssign.cons S_rel (PredAssign.cons (permGraphTuple σ) PredAssign.nil))
        let R' : Tuple A (psgsTableWord k wt) → Prop :=
          fun x ↦ evalFormula A I_s (insTableFormula φ_mem) x
        let S' : Tuple A (psgsListWord (2 * wt.length) wt) → Prop :=
          fun x ↦ evalFormula A I_f (insListFormula φ_mem) x
        let K'_0 : Subgroup (Equiv.Perm (Tuple A wt)) :=
          Subgroup.closure ((K_chain 0 : Set _) ∪ {σ})
        RepresentsOrdPSGSPrototype k (fun j ↦ K'_0 ⊓ G_chain j) R' S' := by
  refine ⟨insTableFormula_isFPC, ?_⟩
  intro A _ _ _ G_chain K_chain hG_anti hG_idx hWit hKG R_rel S_rel ⟨m_cnt, hP, hirr⟩ σ hσG
    I_s I_f R' S' K'_0
  obtain ⟨m', _, _, hP', hirr', _, _, _⟩ :=
    insPSGS_step_spec A true hk φ_mem hG_anti hG_idx hWit hKG hP
      (Or.inl ⟨rfl, rfl, hirr⟩) hσG
  exact ⟨m', hP', hirr' rfl⟩

end Insertion

end Papers.arxiv_2609_00499
