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

public import Papers.arxiv_2609_00499.PSGSInsert

/-!
# Iterative PSGS Engine and Prototype Construction (`sec:subgroup_comp`, §4.3.1)

Formalizes the simultaneous fixed-point (`sifp3`) iterative PSGS insertion engine, PSGS prototype
construction (`protoTableFormula`, `protoListFormula`, `corol_proto_psgs`), PSGS saturation
(`satTableFormula`, `satListFormula`, `lem_sat_sgs`), the main ordered Schreier–Sims theorem in
`FP + ord` (`thm_ordered_schreier_sims`), and the `ord`-free `FPC` theorem for abelian ambient
groups (`corol_use_of_ord_op`) from Section 4.3–4.4 (`SubgroupComputation.tex:21-26, 181-250`) and
Appendix A (`appendix.tex:122-270`) of Anatole Dahan, *Subgroup Accessibility in Group Order Logic*
(`arXiv:2609.00499`).
-/

public section

namespace Papers.arxiv_2609_00499

universe u v

/-! ### Trivial Initial PSGS Prototype (`SubgroupComputation.tex:87`) -/

section TrivialPSGS
variable {sig : TypedRelSig.{v}}

/-- Formula `trivialTableFormula k wt` defining the initial transversal table `R_0` where column `0`
of each row `μ < |A|^k` holds `graph(1)` and all other entries are empty
(`SubgroupComputation.tex:87`). -/
def trivialTableFormula {Δ : List (List VarSort)} (k : ℕ) (wt : List VarSort) :
    FPOrdFormula sig Δ (psgsTableWord k wt) :=
  let wR := psgsTableWord k wt
  let hnumb : ∀ (off : ℕ) (_ : off + k ≤ 2 * k) (i : Fin k),
      wR[off + i.val]'(by dsimp only [wR]; rw [psgsTableWord_length]; omega) = .numb :=
    fun off _ i ↦ psgsTableWord_getElem_numb k wt (by omega)
  let hwt1 : ∀ i : Fin wt.length,
      wR[2 * k + i.val]'(by
        have := i.isLt; dsimp only [wR]; rw [psgsTableWord_length]; omega) = wt[i] :=
    psgsTableWord_getElem_wt_left k wt
  let hwt2 : ∀ i : Fin wt.length,
      wR[(2 * k + wt.length) + i.val]'(by
        have := i.isLt; dsimp only [wR]; rw [psgsTableWord_length]; omega) = wt[i] :=
    psgsTableWord_getElem_wt_right k wt
  conjList [
    placeReplicate (tupleLtCardPowFormula k) 0
      (by rw [psgsTableWord_length]; omega) (hnumb 0 (by omega)),
    placeReplicate (tupleZeroFormula k) k
      (by rw [psgsTableWord_length]; omega) (hnumb k (by omega)),
    eqSlice (w_t := wt) (2 * k) (2 * k + wt.length)
      (by rw [psgsTableWord_length]; omega)
      (by rw [psgsTableWord_length]; omega) hwt1 hwt2
  ]

lemma trivialTableFormula_isFPC {Δ : List (List VarSort)} (k : ℕ) (wt : List VarSort) :
    IsFPC (trivialTableFormula (sig := sig) (Δ := Δ) k wt) := by
  refine conjList_isFPC fun ψ hψ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | rfl | rfl
  · exact placeReplicate_isFrag _ _ _ (tupleLtCardPowFormula_isFPC k)
  · exact IsFormulaFrag.ofFO (placeReplicate_isFrag _ _ _ (tupleZeroFormula_isFO k))
  · exact eqSlice_isFrag

lemma evalFormula_trivialTableFormula {A : Type u} [Fintype A] [TypedStructure sig A]
    {Δ : List (List VarSort)} (I : PredAssign A Δ) (k : ℕ) (wt : List VarSort)
    (μ ν : Tuple A (List.replicate k .numb)) (s t : Tuple A wt) :
    evalFormula A I (trivialTableFormula (sig := sig) k wt)
      (appendTuple μ (appendTuple ν (appendTuple s t))) ↔
      numbTupleVal μ < (Fintype.card A) ^ k ∧ numbTupleVal ν = 0 ∧ s = t := by
  let u := appendTuple μ (appendTuple ν (appendTuple s t))
  have hμ : ∀ i : Fin k, HEq (u ⟨0 + i.val, by simp; omega⟩)
      (μ ⟨i.val, by simp⟩) := fun i ↦
    appendTuple_get_left_heq μ _ (Nat.zero_add i.val)
  have hν : ∀ i : Fin k, HEq (u ⟨k + i.val, by simp; omega⟩)
      (ν ⟨i.val, by simp⟩) := fun i ↦ heq_b1 μ ν _ (by simp)
  have hs : ∀ i : Fin wt.length,
      HEq (u ⟨2 * k + i.val, by have := i.isLt; simp; omega⟩) (s i) :=
    fun i ↦ heq_b2 μ ν s t (by simp; omega)
  have ht : ∀ i : Fin wt.length,
      HEq (u ⟨(2 * k + wt.length) + i.val, by have := i.isLt; simp; omega⟩)
        (t i) := fun i ↦
    (heq_tail2 μ ν (appendTuple s t) (j := ⟨wt.length + i.val, by simp⟩)
      (by simp; omega)).trans
      (appendTuple_get_right_heq s t rfl)
  simp only [trivialTableFormula, evalFormula_conjList, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  rw [(evalFormula_placeReplicate I (tupleLtCardPowFormula (sig := sig) k) 0 _ _ u μ hμ).trans
      (evalFormula_tupleLtCardPowFormula A I k μ),
    (evalFormula_placeReplicate I (tupleZeroFormula (sig := sig) k) k _ _ u ν hν).trans
      (evalFormula_tupleZeroFormula A I k ν),
    evalFormula_eqSlice I (2 * k) (2 * k + wt.length) _ _ _ _ u s t hs ht]

/-- Formula `trivialListFormula r wt` defining the initial residual list `S_0` where slot `0` holds
`graph(1)` and all other slots are empty (`SubgroupComputation.tex:87`). -/
def trivialListFormula {Δ : List (List VarSort)} (r : ℕ) (wt : List VarSort) :
    FPOrdFormula sig Δ (psgsListWord r wt) :=
  let wS := psgsListWord r wt
  let hnumb : ∀ i : Fin r,
      wS[0 + i.val]'(by dsimp only [wS]; rw [psgsListWord_length]; omega) = .numb :=
    fun i ↦ psgsListWord_getElem_numb r wt (by omega)
  let hwt1 : ∀ i : Fin wt.length,
      wS[r + i.val]'(by
        have := i.isLt; dsimp only [wS]; rw [psgsListWord_length]; omega) = wt[i] :=
    psgsListWord_getElem_wt_left r wt
  let hwt2 : ∀ i : Fin wt.length,
      wS[(r + wt.length) + i.val]'(by
        have := i.isLt; dsimp only [wS]; rw [psgsListWord_length]; omega) = wt[i] :=
    psgsListWord_getElem_wt_right r wt
  .and (placeReplicate (tupleZeroFormula r) 0
      (by rw [psgsListWord_length]; omega) hnumb)
    (eqSlice (w_t := wt) r (r + wt.length)
      (by rw [psgsListWord_length]; omega)
      (by rw [psgsListWord_length]; omega) hwt1 hwt2)

lemma trivialListFormula_isFO {Δ : List (List VarSort)} (r : ℕ) (wt : List VarSort) :
    IsFO (trivialListFormula (sig := sig) (Δ := Δ) r wt) :=
  and_isFO (placeReplicate_isFrag _ _ _ (tupleZeroFormula_isFO r)) eqSlice_isFrag

lemma evalFormula_trivialListFormula {A : Type u} [Fintype A] [TypedStructure sig A]
    {Δ : List (List VarSort)} (I : PredAssign A Δ) (r : ℕ) (wt : List VarSort)
    (lam : Tuple A (List.replicate r .numb)) (s t : Tuple A wt) :
    evalFormula A I (trivialListFormula (sig := sig) r wt)
      (appendTuple lam (appendTuple s t)) ↔
      numbTupleVal lam = 0 ∧ s = t := by
  let u := appendTuple lam (appendTuple s t)
  have hl : ∀ i : Fin r, HEq (u ⟨0 + i.val, by simp; omega⟩)
      (lam ⟨i.val, by simp⟩) := fun i ↦
    appendTuple_get_left_heq lam _ (Nat.zero_add i.val)
  have hs : ∀ i : Fin wt.length,
      HEq (u ⟨r + i.val, by have := i.isLt; simp; omega⟩) (s i) :=
    fun i ↦ heq_b1 lam s t (by simp)
  have ht : ∀ i : Fin wt.length,
      HEq (u ⟨(r + wt.length) + i.val, by have := i.isLt; simp; omega⟩)
        (t i) := fun i ↦ heq_tail2 lam s t (by simp)
  rw [trivialListFormula, evalFormula_and,
    (evalFormula_placeReplicate I (tupleZeroFormula (sig := sig) r) 0 _ _ u lam hl).trans
      (evalFormula_tupleZeroFormula A I r lam),
    evalFormula_eqSlice I r (r + wt.length) _ _ _ _ u s t hs ht]

lemma representsPSGSPrototypeCount_trivial (A : Type u) [Fintype A] [TypedStructure sig A]
    [Nonempty A] {Δ : List (List VarSort)} (I : PredAssign A Δ) (k r : ℕ) (wt : List VarSort)
    (G_chain : Fin ((Fintype.card A) ^ k + 1) → Subgroup (Equiv.Perm (Tuple A wt))) :
    RepresentsPSGSPrototypeCount k r 1 (fun j ↦ (⊥ : Subgroup _) ⊓ G_chain j)
      (evalFormula A I (trivialTableFormula (sig := sig) k wt))
      (evalFormula A I (trivialListFormula (sig := sig) r wt)) ∧
    2 ^ (1 - 1) ≤ Nat.card (groupSpan (evalFormula A I (trivialListFormula (sig :=
      sig) r wt))) := by
  let d := (Fintype.card A) ^ k
  have hd_pos : 1 ≤ d := pow_pos Fintype.card_pos k
  obtain ⟨s₀⟩ := tuple_nonempty_of_nonempty (A := A) wt
  have hbot : ∀ j : Fin (d + 1), (⊥ : Subgroup (Equiv.Perm (Tuple A wt))) ⊓ G_chain j = ⊥ :=
    fun _ ↦ bot_inf_eq _
  refine ⟨?_, by simp [Nat.one_le_iff_ne_zero, Nat.ne_of_gt Nat.card_pos]⟩
  refine
    { antitone := fun a b _ ↦ by simp
      relIndex_le := fun i ↦ by
        simp only [hbot]
        have hmul := Subgroup.relIndex_mul_card (⊥ : Subgroup (Equiv.Perm (Tuple A wt))) ⊥
        have hcard1 : Nat.card (⊥ : Subgroup (Equiv.Perm (Tuple A wt))) = 1 := by simp
        rw [inf_idem, hcard1, mul_one] at hmul
        omega
      table_out_empty := fun μ ν hout st ↦ by
        rw [psgsTableSlice_apply, ← appendTuple_splitTuple st, evalFormula_trivialTableFormula]
        rintro ⟨h1, h2, _⟩; rcases hout with h | h <;> omega
      row_seg := fun i ↦ by
        have hip : i.val < (Fintype.card A + 1) ^ k :=
          lt_of_lt_of_le i.isLt (Nat.pow_le_pow_left (Nat.le_succ _) k)
        have h0p : 0 < (Fintype.card A + 1) ^ k := pow_pos (Nat.succ_pos _) k
        refine ⟨1, le_rfl, hd_pos, ?_, ?_, ?_, ?_⟩
        · intro ν hν
          have hν0 : numbTupleVal ν = 0 := by omega
          refine ⟨1, one_mem _, fun s t ↦ ?_⟩
          rw [psgsTableSlice_apply, evalFormula_trivialTableFormula,
            numbTupleVal_natToNumbTuple hip]
          simp [i.isLt, hν0]
        · intro ν hν st
          rw [psgsTableSlice_apply, ← appendTuple_splitTuple st, evalFormula_trivialTableFormula]
          rintro ⟨_, h0, _⟩; omega
        · intro s t
          rw [psgsTableSlice_apply, evalFormula_trivialTableFormula,
            numbTupleVal_natToNumbTuple hip, numbTupleVal_natToNumbTuple h0p]
          simp [i.isLt]
        · intro ν₁ ν₂ σ₁ σ₂ h₁ h₂ _
          have h1z : numbTupleVal ν₁ = 0 := by
            have := (h₁ s₀ (σ₁ s₀)).mpr rfl
            rw [psgsTableSlice_apply, evalFormula_trivialTableFormula] at this; exact this.2.1
          have h2z : numbTupleVal ν₂ = 0 := by
            have := (h₂ s₀ (σ₂ s₀)).mpr rfl
            rw [psgsTableSlice_apply, evalFormula_trivialTableFormula] at this; exact this.2.1
          exact numbTupleVal_injective (h1z.trans h2z.symm)
      list_count_bounds := ⟨le_rfl, pow_pos (Nat.succ_pos _) r⟩
      list_occupied := fun lam hlam ↦ by
        have hl0 : numbTupleVal lam = 0 := by omega
        refine ⟨1, one_mem _, fun s t ↦ ?_⟩
        rw [psgsListSlice_apply, evalFormula_trivialListFormula]; simp [hl0]
      list_empty := fun lam hlam st ↦ by
        rw [psgsListSlice_apply, ← appendTuple_splitTuple st, evalFormula_trivialListFormula]
        rintro ⟨hl0, _⟩; omega
      list_zero_one := fun s t ↦ by
        have h0p : 0 < (Fintype.card A + 1) ^ r := pow_pos (Nat.succ_pos _) r
        rw [psgsListSlice_apply, evalFormula_trivialListFormula, numbTupleVal_natToNumbTuple h0p]
        simp
      generates := by
        rw [hbot, Subgroup.closure_eq_bot_iff]
        rintro ρ (hR | hS)
        · rcases Set.mem_iUnion.mp hR with ⟨i, ν, hν⟩
          apply Equiv.ext; intro s
          have hs := (hν s (ρ s)).mpr rfl
          rw [psgsTableSlice_apply, evalFormula_trivialTableFormula] at hs
          exact hs.2.2.symm
        · rcases hS with ⟨lam, hlam⟩
          apply Equiv.ext; intro s
          have hs := (hlam s (ρ s)).mpr rfl
          dsimp only at hs
          rw [evalFormula_trivialListFormula] at hs
          exact hs.2.symm }

end TrivialPSGS

/-! ### Reusable `sifp3` Sequential PSGS Insertion Engine (`appendix.tex:123-164, 188-234`) -/

section IterInsert
variable {sig : TypedRelSig.{v}}

private abbrev iterPredCtx (k r m_idx : ℕ) (wt : List VarSort) (Δ : List (List VarSort)) :
    List (List VarSort) :=
  [psgsTableWord k wt, psgsListWord r wt, .numb :: List.replicate m_idx .numb] ++ Δ

private def liftSkipI {k r m_idx : ℕ} {wt : List VarSort} {Δ : List (List VarSort)}
    {Γ : List VarSort}
    (φ : FPOrdFormula sig ([psgsTableWord k wt, psgsListWord r wt] ++ Δ) Γ) :
    FPOrdFormula sig (iterPredCtx k r m_idx wt Δ) Γ :=
  mapPredFormula
    (fun j ↦
      if j.val = 0 then ⟨0, by simp [iterPredCtx]⟩
      else if j.val = 1 then ⟨1, by simp [iterPredCtx]⟩
      else ⟨j.val + 1, by have := j.isLt; simp [iterPredCtx] at this ⊢; omega⟩)
    (fun ⟨j, hj⟩ ↦ by
      cases j with
      | zero => rfl
      | succ j' =>
        cases j' with
        | zero => rfl
        | succ j'' => simp [iterPredCtx])
    φ

private lemma liftSkipI_isFrag {a b : Bool} {k r m_idx : ℕ} {wt : List VarSort}
    {Δ : List (List VarSort)} {Γ : List VarSort}
    {φ : FPOrdFormula sig ([psgsTableWord k wt, psgsListWord r wt] ++ Δ) Γ}
    (hφ : IsFormulaFrag a b φ) : IsFormulaFrag a b (liftSkipI (m_idx := m_idx) φ) :=
  mapPredFormula_isFrag _ _ hφ

private lemma eval_liftSkipI {A : Type u} [Fintype A] [TypedStructure sig A]
    {k r m_idx : ℕ} {wt : List VarSort} {Δ : List (List VarSort)} {Γ : List VarSort}
    (R' : Tuple A (psgsTableWord k wt) → Prop)
    (S' : Tuple A (psgsListWord r wt) → Prop)
    (I_rel : Tuple A (.numb :: List.replicate m_idx .numb) → Prop)
    (I : PredAssign A Δ)
    (φ : FPOrdFormula sig ([psgsTableWord k wt, psgsListWord r wt] ++ Δ) Γ)
    (v : Tuple A Γ) :
    evalFormula A (PredAssign.cons R' (PredAssign.cons S' (PredAssign.cons I_rel I)))
      (liftSkipI (m_idx := m_idx) φ) v ↔
      evalFormula A (PredAssign.cons R' (PredAssign.cons S' I)) φ v := by
  rw [liftSkipI]
  refine evalFormula_mapPredFormula A
    (PredAssign.cons R' (PredAssign.cons S' I))
    (PredAssign.cons R' (PredAssign.cons S' (PredAssign.cons I_rel I))) _ _
    (fun ⟨j, hj⟩ x ↦ ?_) φ v
  cases j with
  | zero => exact Iff.rfl
  | succ j' =>
    cases j' with
    | zero => exact Iff.rfl
    | succ j'' => exact Iff.rfl

private def insTableCandFormula {k r m_idx : ℕ} {wt : List VarSort} {Δ : List (List VarSort)}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb))
    (cand : FPOrdFormula sig ([psgsTableWord k wt, psgsListWord r wt] ++ Δ)
      ((wt ++ wt) ++ List.replicate m_idx .numb)) :
    FPOrdFormula sig ([psgsTableWord k wt, psgsListWord r wt] ++ Δ)
      (List.replicate m_idx .numb ++ psgsTableWord k wt) :=
  let wR := psgsTableWord k wt
  let wS := psgsListWord r wt
  let wm := List.replicate m_idx VarSort.numb
  let cand_wR : FPOrdFormula sig ([wR, wS] ++ Δ) ((wt ++ wt) ++ (wm ++ wR)) :=
    castCtxFormula (List.append_assoc (wt ++ wt) wm wR)
      (weakenRightFormula ((wt ++ wt) ++ wm) wR cand)
  let body : FPOrdFormula sig (insertPredCtx 2 (wt ++ wt) ([wR, wS] ++ Δ)) (wm ++ wR) :=
    shiftFormula wm (mapPredFormula
      (fun j : Fin (siftPredCtx k wt).length ↦
        if j.val = 0 then ⟨0, by simp⟩ else ⟨2, by simp⟩)
      (fun ⟨j, hj⟩ ↦ by
        cases j with
        | zero => rfl
        | succ j' =>
          cases j' with
          | zero => rfl
          | succ _ => simp only [List.length_cons, List.length_nil] at hj; omega)
      (insTableFormula φ_mem))
  substPredAt (wt ++ wt) 2 cand_wR body

private lemma insTableCandFormula_isFPC {k r m_idx : ℕ} {wt : List VarSort}
    {Δ : List (List VarSort)}
    {φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb)}
    {cand : FPOrdFormula sig ([psgsTableWord k wt, psgsListWord r wt] ++ Δ)
      ((wt ++ wt) ++ List.replicate m_idx .numb)}
    (hφ : IsFPC φ_mem) (hc : IsFPC cand) :
    IsFPC (insTableCandFormula φ_mem cand) :=
  substPredAt_isFrag _ 2 (castCtxFormula_isFPC _ (weakenRightFormula_isFPC _ _ hc))
    (shiftFormula_isFPC _ (mapPredFormula_isFrag _ _ (insTableFormula_isFPC hφ)))

private lemma eval_insTableCandFormula {A : Type u} [Fintype A] [TypedStructure sig A]
    {k r m_idx : ℕ} {wt : List VarSort} {Δ : List (List VarSort)}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb))
    (cand : FPOrdFormula sig ([psgsTableWord k wt, psgsListWord r wt] ++ Δ)
      ((wt ++ wt) ++ List.replicate m_idx .numb))
    (R' : Tuple A (psgsTableWord k wt) → Prop)
    (S' : Tuple A (psgsListWord r wt) → Prop)
    (I : PredAssign A Δ)
    (p : Tuple A (List.replicate m_idx .numb))
    (x : Tuple A (psgsTableWord k wt)) :
    evalFormula A (PredAssign.cons R' (PredAssign.cons S' I))
      (insTableCandFormula φ_mem cand) (appendTuple p x) ↔
      evalFormula A
        (PredAssign.cons R' (PredAssign.cons
          (fun st ↦ evalFormula A (PredAssign.cons R' (PredAssign.cons S' I))
            cand (appendTuple st p))
          PredAssign.nil))
        (insTableFormula φ_mem) x := by
  let R_σ : Tuple A (wt ++ wt) → Prop :=
    fun st ↦ evalFormula A (PredAssign.cons R' (PredAssign.cons S' I)) cand (appendTuple st p)
  rw [insTableCandFormula, evalFormula_substPredAt]
  have hcand : (fun st : Tuple A (wt ++ wt) ↦
      evalFormula A (PredAssign.cons R' (PredAssign.cons S' I))
        (castCtxFormula (List.append_assoc (wt ++ wt) _ _) (weakenRightFormula _ _ cand))
        (appendTuple st (appendTuple p x))) = R_σ := funext fun st ↦ propext (by
    rw [evalFormula_castCtxFormula, cast_appendTuple_symm, evalFormula_weakenRightFormula])
  rw [hcand, evalFormula_shiftFormula]
  exact evalFormula_mapPredFormula A
    (PredAssign.cons R' (PredAssign.cons R_σ PredAssign.nil))
    (insertPredAssignCtx 2 R_σ (PredAssign.cons R' (PredAssign.cons S' I))) _ _
    (fun ⟨j, hj⟩ y ↦ by
      cases j with
      | zero => exact Iff.rfl
      | succ j' =>
        cases j' with
        | zero => exact Iff.rfl
        | succ _ => simp only [List.length_cons, List.length_nil] at hj; omega)
    (insTableFormula φ_mem) x

private def insListCandFormula (checkOrd : Bool) {k r m_idx : ℕ} {wt : List VarSort}
    {Δ : List (List VarSort)}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb))
    (cand : FPOrdFormula sig ([psgsTableWord k wt, psgsListWord r wt] ++ Δ)
      ((wt ++ wt) ++ List.replicate m_idx .numb)) :
    FPOrdFormula sig ([psgsTableWord k wt, psgsListWord r wt] ++ Δ)
      (List.replicate m_idx .numb ++ psgsListWord r wt) :=
  let wR := psgsTableWord k wt
  let wS := psgsListWord r wt
  let wm := List.replicate m_idx VarSort.numb
  let cand_wS : FPOrdFormula sig ([wR, wS] ++ Δ) ((wt ++ wt) ++ (wm ++ wS)) :=
    castCtxFormula (List.append_assoc (wt ++ wt) wm wS)
      (weakenRightFormula ((wt ++ wt) ++ wm) wS cand)
  let body : FPOrdFormula sig (insertPredCtx 2 (wt ++ wt) ([wR, wS] ++ Δ)) (wm ++ wS) :=
    shiftFormula wm (mapPredFormula
      (fun j : Fin (psgsFullPredCtx k r wt).length ↦
        if j.val = 0 then ⟨0, by simp⟩
        else if j.val = 1 then ⟨1, by simp⟩
        else ⟨2, by simp⟩)
      (fun ⟨j, hj⟩ ↦ by
        cases j with
        | zero => rfl
        | succ j' =>
          cases j' with
          | zero => rfl
          | succ j'' =>
            cases j'' with
            | zero => rfl
            | succ _ => simp only [List.length_cons, List.length_nil] at hj; omega)
      (insListGenFormula checkOrd φ_mem))
  substPredAt (wt ++ wt) 2 cand_wS body

private lemma insListCandFormula_false_isFPC {k r m_idx : ℕ} {wt : List VarSort}
    {Δ : List (List VarSort)}
    {φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb)}
    {cand : FPOrdFormula sig ([psgsTableWord k wt, psgsListWord r wt] ++ Δ)
      ((wt ++ wt) ++ List.replicate m_idx .numb)}
    (hφ : IsFPC φ_mem) (hc : IsFPC cand) :
    IsFPC (insListCandFormula false φ_mem cand) :=
  substPredAt_isFrag _ 2 (castCtxFormula_isFPC _ (weakenRightFormula_isFPC _ _ hc))
    (shiftFormula_isFPC _ (mapPredFormula_isFrag _ _ (insListGenFormula_false_isFPC hφ)))

private lemma eval_insListCandFormula {A : Type u} [Fintype A] [TypedStructure sig A]
    (checkOrd : Bool) {k r m_idx : ℕ} {wt : List VarSort} {Δ : List (List VarSort)}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb))
    (cand : FPOrdFormula sig ([psgsTableWord k wt, psgsListWord r wt] ++ Δ)
      ((wt ++ wt) ++ List.replicate m_idx .numb))
    (R' : Tuple A (psgsTableWord k wt) → Prop)
    (S' : Tuple A (psgsListWord r wt) → Prop)
    (I : PredAssign A Δ)
    (p : Tuple A (List.replicate m_idx .numb))
    (x : Tuple A (psgsListWord r wt)) :
    evalFormula A (PredAssign.cons R' (PredAssign.cons S' I))
      (insListCandFormula checkOrd φ_mem cand) (appendTuple p x) ↔
      evalFormula A
        (PredAssign.cons R' (PredAssign.cons S' (PredAssign.cons
          (fun st ↦ evalFormula A (PredAssign.cons R' (PredAssign.cons S' I))
            cand (appendTuple st p))
          PredAssign.nil)))
        (insListGenFormula checkOrd φ_mem) x := by
  let R_σ : Tuple A (wt ++ wt) → Prop :=
    fun st ↦ evalFormula A (PredAssign.cons R' (PredAssign.cons S' I)) cand (appendTuple st p)
  rw [insListCandFormula, evalFormula_substPredAt]
  have hcand : (fun st : Tuple A (wt ++ wt) ↦
      evalFormula A (PredAssign.cons R' (PredAssign.cons S' I))
        (castCtxFormula (List.append_assoc (wt ++ wt) _ _) (weakenRightFormula _ _ cand))
        (appendTuple st (appendTuple p x))) = R_σ := funext fun st ↦ propext (by
    rw [evalFormula_castCtxFormula, cast_appendTuple_symm, evalFormula_weakenRightFormula])
  rw [hcand, evalFormula_shiftFormula]
  exact evalFormula_mapPredFormula A
    (PredAssign.cons R' (PredAssign.cons S' (PredAssign.cons R_σ PredAssign.nil)))
    (insertPredAssignCtx 2 R_σ (PredAssign.cons R' (PredAssign.cons S' I))) _ _
    (fun ⟨j, hj⟩ y ↦ by
      cases j with
      | zero => exact Iff.rfl
      | succ j' =>
        cases j' with
        | zero => exact Iff.rfl
        | succ j'' =>
          cases j'' with
          | zero => exact Iff.rfl
          | succ _ => simp only [List.length_cons, List.length_nil] at hj; omega)
    (insListGenFormula checkOrd φ_mem) x

private def isInitFormula (k r m_idx : ℕ) (wt : List VarSort) (Δ : List (List VarSort))
    (Γ : List VarSort) : FPOrdFormula sig (iterPredCtx k r m_idx wt Δ) Γ :=
  let wI := VarSort.numb :: List.replicate m_idx VarSort.numb
  exTuple wI (.and (atNumbIdx zeroNumb ⟨0, by simp [wI]⟩ rfl)
    (.predVar ⟨2, by simp [iterPredCtx]⟩ fun i ↦
      varAt ⟨i.val, by have := i.isLt; simp [wI] at this ⊢; omega⟩
        (List.getElem_append_left i.isLt)))

private lemma isInitFormula_isFO (k r m_idx : ℕ) (wt : List VarSort) (Δ : List (List VarSort))
    (Γ : List VarSort) : IsFO (isInitFormula (sig := sig) k r m_idx wt Δ Γ) :=
  exTuple_isFO (and_isFO (mapVarFormula_isFO _ _ zeroNumb_isFO)
    (predVar_isFO _ fun _ ↦ varAt_isFrag _ _))

private lemma eval_isInitFormula {A : Type u} [Fintype A] [TypedStructure sig A]
    (k r m_idx : ℕ) (wt : List VarSort) {Δ : List (List VarSort)} {Γ : List VarSort}
    (R' : Tuple A (psgsTableWord k wt) → Prop)
    (S' : Tuple A (psgsListWord r wt) → Prop)
    (I_rel : Tuple A (.numb :: List.replicate m_idx .numb) → Prop)
    (I : PredAssign A Δ) (v : Tuple A Γ) :
    evalFormula A (PredAssign.cons R' (PredAssign.cons S' (PredAssign.cons I_rel I)))
      (isInitFormula (sig := sig) k r m_idx wt Δ Γ) v ↔
      ∃ x : Tuple A (.numb :: List.replicate m_idx .numb),
        (numbFin (x ⟨0, by simp⟩)).val = 0 ∧ I_rel x := by
  let I₃ := PredAssign.cons R' (PredAssign.cons S' (PredAssign.cons I_rel I))
  rw [isInitFormula, evalFormula_exTuple]
  refine exists_congr fun x ↦ ?_
  rw [evalFormula_and, evalFormula_atNumbIdx, evalFormula_zeroNumb, evalFormula_predVar]
  have hx0 : ∀ {idx : Fin ((VarSort.numb :: List.replicate m_idx VarSort.numb ++ Γ).length)}
      (hidx : idx.val = 0)
      (h1 : SortVal A ((VarSort.numb :: List.replicate m_idx VarSort.numb ++ Γ)[idx]) =
        SortVal A .numb),
      cast h1 (appendTuple x v idx) = x ⟨0, by simp⟩ := fun hidx h1 ↦
    eq_of_heq ((cast_heq h1 _).trans (appendTuple_get_left_heq x v hidx))
  exact and_congr (by rw [hx0 rfl]; rfl) (iff_of_eq (congrArg I_rel (funext fun i ↦
    evalTerm_varAt_heq (sig := sig) A I₃ _ _ (appendTuple x v)
      (appendTuple_get_left_heq x v rfl))))

private def isDoneBase (k r m_idx : ℕ) (wt : List VarSort) (Δ : List (List VarSort)) :
    FPOrdFormula sig (iterPredCtx k r m_idx wt Δ) (List.replicate m_idx .numb) :=
  .ex .numb (.and (.not (atNumbIdx zeroNumb ⟨0, by simp⟩ rfl))
    (.predVar ⟨2, by simp [iterPredCtx]⟩ fun i ↦ .var i))

private lemma isDoneBase_isFO (k r m_idx : ℕ) (wt : List VarSort) (Δ : List (List VarSort)) :
    IsFO (isDoneBase (sig := sig) k r m_idx wt Δ) :=
  ex_isFO (and_isFO (not_isFO (mapVarFormula_isFO _ _ zeroNumb_isFO))
    (predVar_isFO _ fun _ ↦ var_isFrag _))

private lemma eval_isDoneBase {A : Type u} [Fintype A] [TypedStructure sig A]
    (k r m_idx : ℕ) (wt : List VarSort) {Δ : List (List VarSort)}
    (R' : Tuple A (psgsTableWord k wt) → Prop)
    (S' : Tuple A (psgsListWord r wt) → Prop)
    (I_rel : Tuple A (.numb :: List.replicate m_idx .numb) → Prop)
    (I : PredAssign A Δ) (p : Tuple A (List.replicate m_idx .numb)) :
    evalFormula A (PredAssign.cons R' (PredAssign.cons S' (PredAssign.cons I_rel I)))
      (isDoneBase (sig := sig) k r m_idx wt Δ) p ↔
      ∃ b : SortVal A .numb, (numbFin b).val ≠ 0 ∧ I_rel (consTuple b p) := by
  rw [isDoneBase, evalFormula_ex]
  refine exists_congr fun b ↦ ?_
  rw [evalFormula_and, evalFormula_not, evalFormula_atNumbIdx, evalFormula_zeroNumb,
    evalFormula_predVar]
  rfl

private def eligibleIdxFormula {k r m_idx : ℕ} {wt : List VarSort} {Δ : List (List VarSort)}
    (cand : FPOrdFormula sig ([psgsTableWord k wt, psgsListWord r wt] ++ Δ)
      ((wt ++ wt) ++ List.replicate m_idx .numb)) :
    FPOrdFormula sig (iterPredCtx k r m_idx wt Δ) (List.replicate m_idx .numb) :=
  .and (.not (isDoneBase k r m_idx wt Δ)) (isPermGraphOfFormula (liftSkipI cand))

private lemma eligibleIdxFormula_isFPC {k r m_idx : ℕ} {wt : List VarSort}
    {Δ : List (List VarSort)}
    {cand : FPOrdFormula sig ([psgsTableWord k wt, psgsListWord r wt] ++ Δ)
      ((wt ++ wt) ++ List.replicate m_idx .numb)} (hc : IsFPC cand) :
    IsFPC (eligibleIdxFormula cand) :=
  and_isFPC (not_isFO (isDoneBase_isFO k r m_idx wt Δ)).toIsFPC
    (isPermGraphOfFormula_isFPC (liftSkipI_isFrag hc))

private def nextIdxFormula {k r m_idx : ℕ} {wt : List VarSort} {Δ : List (List VarSort)}
    (cand : FPOrdFormula sig ([psgsTableWord k wt, psgsListWord r wt] ++ Δ)
      ((wt ++ wt) ++ List.replicate m_idx .numb)) :
    FPOrdFormula sig (iterPredCtx k r m_idx wt Δ) (List.replicate m_idx .numb) :=
  let wm := List.replicate m_idx VarSort.numb
  let elig := eligibleIdxFormula cand
  .and elig (allTuple wm (.imp (tupleLexLtFormula m_idx) (.not (weakenRightFormula wm wm elig))))

private lemma nextIdxFormula_isFPC {k r m_idx : ℕ} {wt : List VarSort} {Δ : List (List VarSort)}
    {cand : FPOrdFormula sig ([psgsTableWord k wt, psgsListWord r wt] ++ Δ)
      ((wt ++ wt) ++ List.replicate m_idx .numb)} (hc : IsFPC cand) :
    IsFPC (nextIdxFormula cand) :=
  and_isFPC (eligibleIdxFormula_isFPC hc) (allTuple_isFPC (imp_isFPC
    (tupleLexLtFormula_isFO m_idx).toIsFPC
    (not_isFPC (weakenRightFormula_isFPC _ _ (eligibleIdxFormula_isFPC hc)))))

private lemma eval_nextIdxFormula {A : Type u} [Fintype A] [TypedStructure sig A]
    {k r m_idx : ℕ} {wt : List VarSort} {Δ : List (List VarSort)}
    (cand : FPOrdFormula sig ([psgsTableWord k wt, psgsListWord r wt] ++ Δ)
      ((wt ++ wt) ++ List.replicate m_idx .numb))
    (R' : Tuple A (psgsTableWord k wt) → Prop)
    (S' : Tuple A (psgsListWord r wt) → Prop)
    (I_rel : Tuple A (.numb :: List.replicate m_idx .numb) → Prop)
    (I : PredAssign A Δ) (p : Tuple A (List.replicate m_idx .numb)) :
    let elig : Tuple A (List.replicate m_idx .numb) → Prop := fun q ↦
      (¬ ∃ b : SortVal A .numb, (numbFin b).val ≠ 0 ∧ I_rel (consTuple b q)) ∧
      ∃ σ : Equiv.Perm (Tuple A wt),
        IsPermGraph (fun st ↦ evalFormula A (PredAssign.cons R' (PredAssign.cons S' I))
          cand (appendTuple st q)) σ
    evalFormula A (PredAssign.cons R' (PredAssign.cons S' (PredAssign.cons I_rel I)))
      (nextIdxFormula cand) p ↔
      elig p ∧ ∀ q : Tuple A (List.replicate m_idx .numb),
        numbTupleVal q < numbTupleVal p → ¬ elig q := by
  intro elig
  let I₃ := PredAssign.cons R' (PredAssign.cons S' (PredAssign.cons I_rel I))
  have helig : ∀ q, evalFormula A I₃ (eligibleIdxFormula cand) q ↔ elig q := fun q ↦ by
    rw [eligibleIdxFormula, evalFormula_and, evalFormula_not, eval_isDoneBase,
      evalFormula_isPermGraphOfFormula]
    refine and_congr Iff.rfl (exists_congr fun σ ↦ ?_)
    have hq : (fun st ↦ evalFormula A I₃ (liftSkipI cand) (appendTuple st q)) =
        (fun st ↦ evalFormula A (PredAssign.cons R' (PredAssign.cons S' I)) cand
          (appendTuple st q)) :=
      funext fun st ↦ propext (eval_liftSkipI R' S' I_rel I cand (appendTuple st q))
    rw [hq]
  rw [nextIdxFormula, evalFormula_and, helig p, evalFormula_allTuple]
  refine and_congr Iff.rfl (forall_congr' fun q ↦ ?_)
  rw [evalFormula_imp, evalFormula_tupleLexLtFormula, evalFormula_not,
    evalFormula_weakenRightFormula, helig q]

private def iterStepTable (checkOrd : Bool) {k r m_idx : ℕ} {wt : List VarSort}
    {Δ : List (List VarSort)}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb))
    (R_init : FPOrdFormula sig Δ (psgsTableWord k wt))
    (_S_init : FPOrdFormula sig Δ (psgsListWord r wt))
    (cand : FPOrdFormula sig ([psgsTableWord k wt, psgsListWord r wt] ++ Δ)
      ((wt ++ wt) ++ List.replicate m_idx .numb)) :
    FPOrdFormula sig (iterPredCtx k r m_idx wt Δ) (psgsTableWord k wt) :=
  let wR := psgsTableWord k wt
  let wS := psgsListWord r wt
  let wm := List.replicate m_idx VarSort.numb
  let wI := VarSort.numb :: wm
  let _ := checkOrd
  let init := isInitFormula k r m_idx wt Δ wR
  .or (.and (.not init) (shiftPredFormula [wR, wS, wI] R_init))
    (.and init (exTuple wm (.and
      (weakenRightFormula wm wR (nextIdxFormula cand))
      (liftSkipI (insTableCandFormula φ_mem cand)))))

private def iterStepList (checkOrd : Bool) {k r m_idx : ℕ} {wt : List VarSort}
    {Δ : List (List VarSort)}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb))
    (_R_init : FPOrdFormula sig Δ (psgsTableWord k wt))
    (S_init : FPOrdFormula sig Δ (psgsListWord r wt))
    (cand : FPOrdFormula sig ([psgsTableWord k wt, psgsListWord r wt] ++ Δ)
      ((wt ++ wt) ++ List.replicate m_idx .numb)) :
    FPOrdFormula sig (iterPredCtx k r m_idx wt Δ) (psgsListWord r wt) :=
  let wR := psgsTableWord k wt
  let wS := psgsListWord r wt
  let wm := List.replicate m_idx VarSort.numb
  let wI := VarSort.numb :: wm
  let init := isInitFormula k r m_idx wt Δ wS
  .or (.and (.not init) (shiftPredFormula [wR, wS, wI] S_init))
    (.and init (exTuple wm (.and
      (weakenRightFormula wm wS (nextIdxFormula cand))
      (liftSkipI (insListCandFormula checkOrd φ_mem cand)))))

private def iterStepInd {k r m_idx : ℕ} {wt : List VarSort} {Δ : List (List VarSort)}
    (cand : FPOrdFormula sig ([psgsTableWord k wt, psgsListWord r wt] ++ Δ)
      ((wt ++ wt) ++ List.replicate m_idx .numb)) :
    FPOrdFormula sig (iterPredCtx k r m_idx wt Δ) (.numb :: List.replicate m_idx .numb) :=
  let wI := VarSort.numb :: List.replicate m_idx VarSort.numb
  let init := isInitFormula k r m_idx wt Δ wI
  .or (.and (.not init) (atNumbIdx zeroNumb ⟨0, by simp⟩ rfl))
    (.and init (.and (atNumbIdx oneNumbFormula ⟨0, by simp⟩ rfl)
      (shiftFormula [.numb] (nextIdxFormula cand))))

/-- Transversal-table component of the `sifp3` sequential PSGS insertion engine. -/
def iterInsertTableFormula (checkOrd : Bool) {k r m_idx : ℕ} {wt : List VarSort}
    {Δ : List (List VarSort)}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb))
    (R_init : FPOrdFormula sig Δ (psgsTableWord k wt))
    (S_init : FPOrdFormula sig Δ (psgsListWord r wt))
    (cand : FPOrdFormula sig ([psgsTableWord k wt, psgsListWord r wt] ++ Δ)
      ((wt ++ wt) ++ List.replicate m_idx .numb)) :
    FPOrdFormula sig Δ (psgsTableWord k wt) :=
  let wR := psgsTableWord k wt
  let wS := psgsListWord r wt
  let wI := VarSort.numb :: List.replicate m_idx VarSort.numb
  sifp3_1
    (weakenRightFormula wR wR (iterStepTable checkOrd φ_mem R_init S_init cand))
    (weakenRightFormula wS wR (iterStepList checkOrd φ_mem R_init S_init cand))
    (weakenRightFormula wI wR (iterStepInd cand))
    (fun i ↦ .var i)

/-- Residual-list component of the `sifp3` sequential PSGS insertion engine. -/
def iterInsertListFormula (checkOrd : Bool) {k r m_idx : ℕ} {wt : List VarSort}
    {Δ : List (List VarSort)}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb))
    (R_init : FPOrdFormula sig Δ (psgsTableWord k wt))
    (S_init : FPOrdFormula sig Δ (psgsListWord r wt))
    (cand : FPOrdFormula sig ([psgsTableWord k wt, psgsListWord r wt] ++ Δ)
      ((wt ++ wt) ++ List.replicate m_idx .numb)) :
    FPOrdFormula sig Δ (psgsListWord r wt) :=
  let wR := psgsTableWord k wt
  let wS := psgsListWord r wt
  let wI := VarSort.numb :: List.replicate m_idx VarSort.numb
  sifp3_2
    (weakenRightFormula wR wS (iterStepTable checkOrd φ_mem R_init S_init cand))
    (weakenRightFormula wS wS (iterStepList checkOrd φ_mem R_init S_init cand))
    (weakenRightFormula wI wS (iterStepInd cand))
    (fun i ↦ .var i)

lemma iterInsertTable_false_isFPC {k r m_idx : ℕ} {wt : List VarSort} {Δ : List (List VarSort)}
    {φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb)}
    {R_init : FPOrdFormula sig Δ (psgsTableWord k wt)}
    {S_init : FPOrdFormula sig Δ (psgsListWord r wt)}
    {cand : FPOrdFormula sig ([psgsTableWord k wt, psgsListWord r wt] ++ Δ)
      ((wt ++ wt) ++ List.replicate m_idx .numb)}
    (hφ : IsFPC φ_mem) (hR : IsFPC R_init) (hS : IsFPC S_init) (hc : IsFPC cand) :
    IsFPC (iterInsertTableFormula false φ_mem R_init S_init cand) := by
  have hs1 : IsFPC (iterStepTable false φ_mem R_init S_init cand) :=
    or_isFPC (and_isFPC (not_isFO (isInitFormula_isFO k r m_idx wt Δ _)).toIsFPC
        (shiftPredFormula_isFPC _ hR))
      (and_isFPC (isInitFormula_isFO k r m_idx wt Δ _).toIsFPC (exTuple_isFPC (and_isFPC
        (weakenRightFormula_isFPC _ _ (nextIdxFormula_isFPC hc))
        (liftSkipI_isFrag (insTableCandFormula_isFPC hφ hc)))))
  have hs2 : IsFPC (iterStepList false φ_mem R_init S_init cand) :=
    or_isFPC (and_isFPC (not_isFO (isInitFormula_isFO k r m_idx wt Δ _)).toIsFPC
        (shiftPredFormula_isFPC _ hS))
      (and_isFPC (isInitFormula_isFO k r m_idx wt Δ _).toIsFPC (exTuple_isFPC (and_isFPC
        (weakenRightFormula_isFPC _ _ (nextIdxFormula_isFPC hc))
        (liftSkipI_isFrag (insListCandFormula_false_isFPC hφ hc)))))
  have hs3 : IsFPC (iterStepInd cand) :=
    or_isFPC (and_isFPC (not_isFO (isInitFormula_isFO k r m_idx wt Δ _)).toIsFPC
        (mapVarFormula_isFO _ _ zeroNumb_isFO).toIsFPC)
      (and_isFPC (isInitFormula_isFO k r m_idx wt Δ _).toIsFPC (and_isFPC
        (mapVarFormula_isFO _ _ oneNumbFormula_isFO).toIsFPC
        (shiftFormula_isFPC _ (nextIdxFormula_isFPC hc))))
  exact sifp3_1_isFPC (weakenRightFormula_isFPC _ _ hs1) (weakenRightFormula_isFPC _ _ hs2)
    (weakenRightFormula_isFPC _ _ hs3) (fun _ ↦ var_isFrag _)

lemma iterInsertList_false_isFPC {k r m_idx : ℕ} {wt : List VarSort} {Δ : List (List VarSort)}
    {φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb)}
    {R_init : FPOrdFormula sig Δ (psgsTableWord k wt)}
    {S_init : FPOrdFormula sig Δ (psgsListWord r wt)}
    {cand : FPOrdFormula sig ([psgsTableWord k wt, psgsListWord r wt] ++ Δ)
      ((wt ++ wt) ++ List.replicate m_idx .numb)}
    (hφ : IsFPC φ_mem) (hR : IsFPC R_init) (hS : IsFPC S_init) (hc : IsFPC cand) :
    IsFPC (iterInsertListFormula false φ_mem R_init S_init cand) := by
  have hs1 : IsFPC (iterStepTable false φ_mem R_init S_init cand) :=
    or_isFPC (and_isFPC (not_isFO (isInitFormula_isFO k r m_idx wt Δ _)).toIsFPC
        (shiftPredFormula_isFPC _ hR))
      (and_isFPC (isInitFormula_isFO k r m_idx wt Δ _).toIsFPC (exTuple_isFPC (and_isFPC
        (weakenRightFormula_isFPC _ _ (nextIdxFormula_isFPC hc))
        (liftSkipI_isFrag (insTableCandFormula_isFPC hφ hc)))))
  have hs2 : IsFPC (iterStepList false φ_mem R_init S_init cand) :=
    or_isFPC (and_isFPC (not_isFO (isInitFormula_isFO k r m_idx wt Δ _)).toIsFPC
        (shiftPredFormula_isFPC _ hS))
      (and_isFPC (isInitFormula_isFO k r m_idx wt Δ _).toIsFPC (exTuple_isFPC (and_isFPC
        (weakenRightFormula_isFPC _ _ (nextIdxFormula_isFPC hc))
        (liftSkipI_isFrag (insListCandFormula_false_isFPC hφ hc)))))
  have hs3 : IsFPC (iterStepInd cand) :=
    or_isFPC (and_isFPC (not_isFO (isInitFormula_isFO k r m_idx wt Δ _)).toIsFPC
        (mapVarFormula_isFO _ _ zeroNumb_isFO).toIsFPC)
      (and_isFPC (isInitFormula_isFO k r m_idx wt Δ _).toIsFPC (and_isFPC
        (mapVarFormula_isFO _ _ oneNumbFormula_isFO).toIsFPC
        (shiftFormula_isFPC _ (nextIdxFormula_isFPC hc))))
  exact sifp3_2_isFPC (weakenRightFormula_isFPC _ _ hs1) (weakenRightFormula_isFPC _ _ hs2)
    (weakenRightFormula_isFPC _ _ hs3) (fun _ ↦ var_isFrag _)

private lemma psgsProdSet_mono {G : Type u} [Group G] {d : ℕ}
    {T₁ T₂ : Fin d → Finset G} {S₁ S₂ : Subgroup G}
    (hT : ∀ i, T₁ i ⊆ T₂ i) (hS : S₁ ≤ S₂) :
    ∀ j, psgsProdSet T₁ S₁ j ⊆ psgsProdSet T₂ S₂ j := by
  have hsuf : ∀ k_rem j, d - j = k_rem → SuffixProdSet T₁ j ⊆ SuffixProdSet T₂ j := by
    intro k_rem
    induction k_rem with
    | zero =>
      intro j hrem u hu
      have hge : d ≤ j := by omega
      rw [mem_suffixProdSet_of_ge hge] at hu ⊢
      exact hu
    | succ k' ih =>
      intro j hrem u hu
      have hlt : j < d := by omega
      rw [mem_suffixProdSet_of_lt hlt] at hu ⊢
      rcases hu with ⟨t, ht, w, hw, rfl⟩
      exact ⟨t, hT ⟨j, hlt⟩ ht, w, ih (j + 1) (by omega) hw, rfl⟩
  rintro j _ ⟨u, hu, s, hs, rfl⟩
  exact ⟨u, hsuf (d - j) j rfl hu, s, hS hs, rfl⟩

/-- Master soundness theorem for the `sifp3` sequential PSGS insertion engine: starting from a
valid PSGS prototype `(R_init, S_init)` for `K_init ⊓ G_j`, iterating `insPSGS` over all
monotone-slice-stable candidates `cand(R', S', p)` terminates in a PSGS prototype `(R_fin, S_fin)`
for some `K_fin` (`K_init ≤ K_fin ≤ K_target`) in which every permutation defined by
`cand(R_fin, S_fin, p)` factors in `psgsProdSet (psgsRowFinset R_fin) (groupSpan S_fin) 0`. -/
theorem iterInsert_spec (A : Type u) [Fintype A] [TypedStructure sig A] [Nonempty A]
    (checkOrd : Bool) {k r m_idx m_init : ℕ} (hk : 1 ≤ k) {wt : List VarSort}
    {Δ : List (List VarSort)} (I : PredAssign A Δ)
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb))
    (R_init : FPOrdFormula sig Δ (psgsTableWord k wt))
    (S_init : FPOrdFormula sig Δ (psgsListWord r wt))
    (cand : FPOrdFormula sig ([psgsTableWord k wt, psgsListWord r wt] ++ Δ)
      ((wt ++ wt) ++ List.replicate m_idx .numb))
    {G_chain : Fin ((Fintype.card A) ^ k + 1) → Subgroup (Equiv.Perm (Tuple A wt))}
    {K_init K_target : Subgroup (Equiv.Perm (Tuple A wt))}
    (hG_anti : Antitone G_chain)
    (hG_idx : ∀ i : Fin ((Fintype.card A) ^ k),
      (G_chain i.succ).relIndex (G_chain i.castSucc) ≤ (Fintype.card A) ^ k)
    (hWit : ∀ (i : Fin ((Fintype.card A) ^ k)) (ρ : Equiv.Perm (Tuple A wt)),
      ρ ∈ G_chain i.castSucc →
        (ρ ∈ G_chain i.succ ↔
          @evalFormula (sigExtendRel sig (wt ++ wt)) A _
            (structExtendRel (permGraphTuple ρ)) [] _ PredAssign.nil φ_mem
            (natToNumbTuple A k i.val)))
    (hK_init_le : K_init ≤ K_target)
    (hK_tgt_le : K_target ≤ G_chain 0)
    (hP_init : RepresentsPSGSPrototypeCount k r m_init (fun j ↦ K_init ⊓ G_chain j)
      (evalFormula A I R_init) (evalFormula A I S_init))
    (hCap : (checkOrd = true ∧ r = 2 * wt.length ∧
        2 ^ (m_init - 1) ≤ Nat.card (groupSpan (evalFormula A I S_init))) ∨
      (checkOrd = false ∧
        m_init + Fintype.card (Tuple A (List.replicate m_idx .numb)) ≤
          (Fintype.card A + 1) ^ r))
    (hCand : ∀ {m_c : ℕ} {K₀ : Subgroup (Equiv.Perm (Tuple A wt))}
      {R' : Tuple A (psgsTableWord k wt) → Prop} {S' : Tuple A (psgsListWord r wt) → Prop},
      K₀ ≤ K_target →
      RepresentsPSGSPrototypeCount k r m_c (fun j ↦ K₀ ⊓ G_chain j) R' S' →
      ∀ (p : Tuple A (List.replicate m_idx .numb)) (σ : Equiv.Perm (Tuple A wt)),
        IsPermGraph (fun st ↦ evalFormula A (PredAssign.cons R' (PredAssign.cons S' I))
          cand (appendTuple st p)) σ →
        σ ∈ K_target ∧
        ∀ {R'' : Tuple A (psgsTableWord k wt) → Prop} {S'' : Tuple A (psgsListWord r wt) → Prop},
          (∀ μ ν, (∃ st, psgsTableSlice R' μ ν st) →
            psgsTableSlice R'' μ ν = psgsTableSlice R' μ ν) →
          (∀ lam, (∃ st, psgsListSlice S' lam st) → psgsListSlice S'' lam = psgsListSlice S' lam) →
          IsPermGraph (fun st ↦ evalFormula A (PredAssign.cons R'' (PredAssign.cons S'' I))
            cand (appendTuple st p)) σ) :
    let R_fin := evalFormula A I (iterInsertTableFormula checkOrd φ_mem R_init S_init cand)
    let S_fin := evalFormula A I (iterInsertListFormula checkOrd φ_mem R_init S_init cand)
    ∃ (K_fin : Subgroup (Equiv.Perm (Tuple A wt))) (m_fin : ℕ),
      K_init ≤ K_fin ∧ K_fin ≤ K_target ∧
      m_fin ≤ m_init + Fintype.card (Tuple A (List.replicate m_idx .numb)) ∧
      RepresentsPSGSPrototypeCount k r m_fin (fun j ↦ K_fin ⊓ G_chain j) R_fin S_fin ∧
      (checkOrd = true → 2 ^ (m_fin - 1) ≤ Nat.card (groupSpan S_fin)) ∧
      (∀ p : Tuple A (List.replicate m_idx .numb), ∀ σ : Equiv.Perm (Tuple A wt),
        IsPermGraph (fun st ↦ evalFormula A (PredAssign.cons R_fin (PredAssign.cons S_fin I))
          cand (appendTuple st p)) σ →
        σ ∈ psgsProdSet (psgsRowFinset R_fin) (groupSpan S_fin) 0) := by
  intro R_fin S_fin
  classical
  let wR := psgsTableWord k wt
  let wS := psgsListWord r wt
  let wm := List.replicate m_idx VarSort.numb
  let wI := VarSort.numb :: wm
  obtain ⟨s₀⟩ := tuple_nonempty_of_nonempty (A := A) wt
  obtain ⟨p₀_inh⟩ := tuple_nonempty_of_nonempty (A := A) wm
  let F₁ := fun (X₁ : Tuple A wR → Prop) (X₂ : Tuple A wS → Prop) (X₃ : Tuple A wI → Prop) x ↦
    evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂ (PredAssign.cons X₃ I)))
      (iterStepTable checkOrd φ_mem R_init S_init cand) x
  let F₂ := fun (X₁ : Tuple A wR → Prop) (X₂ : Tuple A wS → Prop) (X₃ : Tuple A wI → Prop) x ↦
    evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂ (PredAssign.cons X₃ I)))
      (iterStepList checkOrd φ_mem R_init S_init cand) x
  let F₃ := fun (X₁ : Tuple A wR → Prop) (X₂ : Tuple A wS → Prop) (X₃ : Tuple A wI → Prop) x ↦
    evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂ (PredAssign.cons X₃ I)))
      (iterStepInd cand) x
  let T_max := Fintype.card (Tuple A wR) + Fintype.card (Tuple A wS) + Fintype.card (Tuple A wI)
  -- Connect iterInsertTableFormula / iterInsertListFormula to ifpIter3 F₁ F₂ F₃ T_max:
  have hR_fin_eq : R_fin = (ifpIter3 F₁ F₂ F₃ T_max).1 := by
    funext v; apply propext
    dsimp only [R_fin]
    rw [iterInsertTableFormula, evalFormula_sifp3_1]
    have hts : (fun i ↦ evalTerm (sig := sig) A I (.var i) v) = v := by
      funext i; simp only [evalTerm_var]
    rw [hts]
    have hiter : ∀ t, ifpIter3
        (fun X₁ X₂ X₃ x ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
          (PredAssign.cons X₃ I))) (weakenRightFormula wR wR _) (appendTuple x v))
        (fun X₁ X₂ X₃ x ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
          (PredAssign.cons X₃ I))) (weakenRightFormula wS wR _) (appendTuple x v))
        (fun X₁ X₂ X₃ x ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
          (PredAssign.cons X₃ I))) (weakenRightFormula wI wR _) (appendTuple x v)) t =
        ifpIter3 F₁ F₂ F₃ t := fun t ↦ by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [ifpIter3_succ, ifpIter3_succ, ih]
        congr 1 <;> [skip; congr 1] <;> funext x <;> apply propext <;>
          exact or_congr Iff.rfl (evalFormula_weakenRightFormula A _ _ wR _ x v)
    rw [hiter]
  have hS_fin_eq : S_fin = (ifpIter3 F₁ F₂ F₃ T_max).2.1 := by
    funext v; apply propext
    dsimp only [S_fin]
    rw [iterInsertListFormula, evalFormula_sifp3_2]
    have hts : (fun i ↦ evalTerm (sig := sig) A I (.var i) v) = v := by
      funext i; simp only [evalTerm_var]
    rw [hts]
    have hiter : ∀ t, ifpIter3
        (fun X₁ X₂ X₃ x ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
          (PredAssign.cons X₃ I))) (weakenRightFormula wR wS _) (appendTuple x v))
        (fun X₁ X₂ X₃ x ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
          (PredAssign.cons X₃ I))) (weakenRightFormula wS wS _) (appendTuple x v))
        (fun X₁ X₂ X₃ x ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
          (PredAssign.cons X₃ I))) (weakenRightFormula wI wS _) (appendTuple x v)) t =
        ifpIter3 F₁ F₂ F₃ t := fun t ↦ by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [ifpIter3_succ, ifpIter3_succ, ih]
        congr 1 <;> [skip; congr 1] <;> funext x <;> apply propext <;>
          exact or_congr Iff.rfl (evalFormula_weakenRightFormula A _ _ wS _ x v)
    rw [hiter]
  -- Step 1 initialization (t = 1):
  have hstep1 : ifpIter3 F₁ F₂ F₃ 1 =
      (evalFormula A I R_init, evalFormula A I S_init,
        fun x : Tuple A wI ↦ (numbFin (x ⟨0, by simp [wI]⟩)).val = 0) := by
    rw [ifpIter3_succ, ifpIter3_zero]; dsimp only [F₁, F₂, F₃]
    let I₀_pre : PredAssign A [wR, wS, wI] :=
      PredAssign.cons (fun _ ↦ False)
        (PredAssign.cons (fun _ ↦ False) (PredAssign.cons (fun _ ↦ False) PredAssign.nil))
    let I₀ : PredAssign A (iterPredCtx k r m_idx wt Δ) :=
      PredAssign.cons (fun _ ↦ False)
        (PredAssign.cons (fun _ ↦ False) (PredAssign.cons (fun _ ↦ False) I))
    have hI₀_eq : I₀ = appendPredAssign I₀_pre I := by
      funext ⟨j, hj⟩; rcases j with _ | _ | _ | j <;> rfl
    have hno_init : ∀ {Γ'} (u : Tuple A Γ'),
        ¬ evalFormula A I₀ (isInitFormula (sig := sig) k r m_idx wt Δ Γ') u := by
      intro Γ' u h
      rcases (eval_isInitFormula k r m_idx wt (fun _ ↦ False) (fun _ ↦ False) (fun _ ↦ False)
        I u).mp h with ⟨_, _, hf⟩
      exact hf
    have h1 : (fun a ↦ False ∨
        evalFormula A I₀ (iterStepTable checkOrd φ_mem R_init S_init cand) a) =
        evalFormula A I R_init := funext fun a ↦ propext (by
      rw [false_or, iterStepTable, evalFormula_or, evalFormula_and, evalFormula_and,
        evalFormula_not, iff_false_intro (hno_init a)]
      simp only [not_false_eq_true, true_and, false_and, or_false]
      rw [hI₀_eq]
      exact evalFormula_shiftPredFormula A I₀_pre I R_init a)
    have h2 : (fun a ↦ False ∨
        evalFormula A I₀ (iterStepList checkOrd φ_mem R_init S_init cand) a) =
        evalFormula A I S_init := funext fun a ↦ propext (by
      rw [false_or, iterStepList, evalFormula_or, evalFormula_and, evalFormula_and,
        evalFormula_not, iff_false_intro (hno_init a)]
      simp only [not_false_eq_true, true_and, false_and, or_false]
      rw [hI₀_eq]
      exact evalFormula_shiftPredFormula A I₀_pre I S_init a)
    have h3 : (fun a : Tuple A wI ↦ False ∨ evalFormula A I₀ (iterStepInd cand) a) =
        (fun a : Tuple A wI ↦ (numbFin (a ⟨0, by simp [wI]⟩)).val = 0) := funext fun a ↦ propext (by
      rw [false_or, iterStepInd, evalFormula_or, evalFormula_and, evalFormula_and,
        evalFormula_not, iff_false_intro (hno_init a)]
      simp only [not_false_eq_true, true_and, false_and, or_false, evalFormula_atNumbIdx,
        evalFormula_zeroNumb]
      rfl)
    rw [h1, h2, h3]
  -- Inductive invariant for t ≥ 1:
  let Inv (n : ℕ) : Prop :=
    let S := ifpIter3 F₁ F₂ F₃ (n + 1)
    ∃ (K_t : Subgroup (Equiv.Perm (Tuple A wt))) (m_t : ℕ) (Done : Finset (Tuple A wm)),
      K_init ≤ K_t ∧ K_t ≤ K_target ∧
      Done.card ≤ n ∧ m_t ≤ m_init + Done.card ∧
      RepresentsPSGSPrototypeCount k r m_t (fun j ↦ K_t ⊓ G_chain j) S.1 S.2.1 ∧
      (checkOrd = true → 2 ^ (m_t - 1) ≤ Nat.card (groupSpan S.2.1)) ∧
      S.2.2 (consTuple (mkNumb ⟨0, Nat.succ_pos _⟩) p₀_inh) ∧
      (∀ p : Tuple A wm, (∃ b : SortVal A .numb, (numbFin b).val ≠ 0 ∧ S.2.2 (consTuple b p)) ↔
        p ∈ Done) ∧
      (∀ p ∈ Done, ∃ σ : Equiv.Perm (Tuple A wt),
        IsPermGraph (fun st ↦ evalFormula A (PredAssign.cons S.1 (PredAssign.cons S.2.1 I))
          cand (appendTuple st p)) σ ∧
        σ ∈ psgsProdSet (psgsRowFinset S.1) (groupSpan S.2.1) 0)
  have hInv : ∀ n : ℕ, Inv n := by
    intro n
    induction n with
    | zero =>
      dsimp only [Inv]; rw [hstep1]
      refine ⟨K_init, m_init, ∅, le_rfl, hK_init_le, le_rfl, by simp, hP_init, ?_, ?_, ?_, ?_⟩
      · intro hco; rcases hCap with ⟨_, _, hirr⟩ | ⟨hco', _⟩
        · exact hirr
        · rw [hco] at hco'; cases hco'
      · rfl
      · intro p; simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
        intro b hb h0; exact hb h0
      · intro p hp; exact False.elim (Finset.notMem_empty p hp)
    | succ n ih =>
      rcases ih with ⟨K_t, m_t, Done, hKi, hKt, hDcard, hmt, hPt, hirrt, hinit_t, hDone_iff,
        hDone_spec⟩
      let St := ifpIter3 F₁ F₂ F₃ (n + 1)
      change Inv (n + 1)
      have hisInit : ∀ {Γ'} (u : Tuple A Γ'),
          evalFormula A (PredAssign.cons St.1 (PredAssign.cons St.2.1 (PredAssign.cons St.2.2 I)))
            (isInitFormula (sig := sig) k r m_idx wt Δ Γ') u := fun u ↦ by
        rw [eval_isInitFormula]
        exact ⟨consTuple (mkNumb ⟨0, Nat.succ_pos _⟩) p₀_inh, rfl, hinit_t⟩
      let elig : Tuple A wm → Prop := fun q ↦
        q ∉ Done ∧ ∃ σ : Equiv.Perm (Tuple A wt),
          IsPermGraph (fun st ↦ evalFormula A (PredAssign.cons St.1 (PredAssign.cons St.2.1 I))
            cand (appendTuple st q)) σ
      have hnext_iff : ∀ p : Tuple A wm,
          evalFormula A (PredAssign.cons St.1 (PredAssign.cons St.2.1 (PredAssign.cons St.2.2 I)))
            (nextIdxFormula cand) p ↔
            elig p ∧ ∀ q : Tuple A wm, numbTupleVal q < numbTupleVal p → ¬ elig q := fun p ↦ by
        refine (eval_nextIdxFormula cand St.1 St.2.1 St.2.2 I p).trans ?_
        have heq_e : ∀ q, ((¬ ∃ b : SortVal A .numb, (numbFin b).val ≠ 0 ∧
              St.2.2 (consTuple b q)) ∧
            ∃ σ, IsPermGraph (fun st ↦ evalFormula A (PredAssign.cons St.1
              (PredAssign.cons St.2.1 I)) cand (appendTuple st q)) σ) ↔ elig q := fun q ↦
          and_congr (not_congr (hDone_iff q)) Iff.rfl
        exact and_congr (heq_e p) (forall_congr' fun q ↦ imp_congr Iff.rfl (not_congr (heq_e q)))
      by_cases hex_e : ∃ q : Tuple A wm, elig q
      · -- Active step: pick the unique lexicographically minimal eligible index p_min!
        let hex_nat : ∃ val : ℕ, ∃ q : Tuple A wm, numbTupleVal q = val ∧ elig q :=
          let ⟨q, hq⟩ := hex_e; ⟨numbTupleVal q, q, rfl, hq⟩
        let p_min : Tuple A wm := (Nat.find_spec hex_nat).choose
        have hp_min_val : numbTupleVal p_min = Nat.find hex_nat :=
          (Nat.find_spec hex_nat).choose_spec.1
        have hp_min_elig : elig p_min := (Nat.find_spec hex_nat).choose_spec.2
        have hp_min_uniq : ∀ p : Tuple A wm,
            (elig p ∧ ∀ q : Tuple A wm, numbTupleVal q < numbTupleVal p → ¬ elig q) ↔
              p = p_min := fun p ↦ by
          constructor
          · rintro ⟨hp, hmin⟩
            have hge : numbTupleVal p_min ≤ numbTupleVal p := by
              rw [hp_min_val]; exact Nat.find_min' hex_nat ⟨p, rfl, hp⟩
            have hle : numbTupleVal p ≤ numbTupleVal p_min := by
              by_contra hgt; exact hmin p_min (Nat.lt_of_not_le hgt) hp_min_elig
            exact numbTupleVal_injective (le_antisymm hle hge)
          · rintro rfl
            refine ⟨hp_min_elig, fun q hlt hq ↦ ?_⟩
            rw [hp_min_val] at hlt
            exact Nat.find_min hex_nat hlt ⟨q, rfl, hq⟩
        obtain ⟨σ₀, hσ₀_graph⟩ := hp_min_elig.2
        obtain ⟨hσ₀_tgt, hσ₀_stab⟩ := hCand hKt hPt p_min σ₀ hσ₀_graph
        have hσ₀_G0 : σ₀ ∈ G_chain 0 := hK_tgt_le hσ₀_tgt
        have hRσ_eq : (fun st ↦ evalFormula A (PredAssign.cons St.1 (PredAssign.cons St.2.1 I))
            cand (appendTuple st p_min)) = permGraphTuple σ₀ := funext fun st ↦ propext (by
          conv_lhs => rw [← appendTuple_splitTuple st]
          exact hσ₀_graph (splitTupleLeft st) (splitTupleRight st))
        have hKG_t : ∀ j : Fin ((Fintype.card A) ^ k + 1),
            (K_t ⊓ G_chain j) = (K_t ⊓ G_chain 0) ⊓ G_chain j := fun j ↦ by
          rw [inf_eq_left.mpr ((hKt.trans hK_tgt_le))]
        have hD_lt_card : Done.card < Fintype.card (Tuple A (List.replicate m_idx .numb)) :=
          Finset.card_lt_univ_of_notMem hp_min_elig.1
        have hCap_step : (checkOrd = true ∧ ∃ _ : r = 2 * wt.length,
            2 ^ (m_t - 1) ≤ Nat.card (groupSpan St.2.1)) ∨
          (checkOrd = false ∧ m_t < (Fintype.card A + 1) ^ r) := by
          rcases hCap with ⟨hco, hr, _⟩ | ⟨hco, hmb⟩
          · exact Or.inl ⟨hco, ⟨hr, hirrt hco⟩⟩
          · exact Or.inr ⟨hco, by omega⟩
        obtain ⟨m', hm_le, hm_ub, hP', hirr', hR_pres, hS_pres, hσ₀_prod⟩ :=
          insPSGS_step_spec A checkOrd hk φ_mem hG_anti hG_idx hWit hKG_t hPt hCap_step hσ₀_G0
        -- Identify S_{n + 2}.1, S_{n + 2}.2.1, S_{n + 2}.2.2:
        let S_next := ifpIter3 F₁ F₂ F₃ (n + 2)
        have hSn_succ : S_next =
            (fun a ↦ St.1 a ∨ F₁ St.1 St.2.1 St.2.2 a,
             fun a ↦ St.2.1 a ∨ F₂ St.1 St.2.1 St.2.2 a,
             fun a ↦ St.2.2 a ∨ F₃ St.1 St.2.1 St.2.2 a) :=
          ifpIter3_succ F₁ F₂ F₃ (n + 1)
        have hSn1 : S_next.1 = fun x ↦
            evalFormula A
              (PredAssign.cons St.1 (PredAssign.cons (permGraphTuple σ₀) PredAssign.nil))
              (insTableFormula φ_mem) x := funext fun x ↦ propext (by
          rw [hSn_succ]
          dsimp only [F₁, iterStepTable]
          rw [evalFormula_or, evalFormula_and, evalFormula_and, evalFormula_not,
            iff_true_intro (hisInit x)]
          simp only [not_true_eq_false, false_and, true_and, false_or, evalFormula_exTuple,
            evalFormula_and]
          have hex_p : (∃ p : Tuple A wm,
              evalFormula A
                (PredAssign.cons St.1 (PredAssign.cons St.2.1 (PredAssign.cons St.2.2 I)))
                (weakenRightFormula wm wR (nextIdxFormula cand)) (appendTuple p x) ∧
              evalFormula A
                (PredAssign.cons St.1 (PredAssign.cons St.2.1 (PredAssign.cons St.2.2 I)))
                (liftSkipI (insTableCandFormula φ_mem cand)) (appendTuple p x)) ↔
              evalFormula A (PredAssign.cons St.1 (PredAssign.cons (permGraphTuple σ₀)
                PredAssign.nil)) (insTableFormula φ_mem) x := by
            constructor
            · rintro ⟨p, hp1, hp2⟩
              rw [evalFormula_weakenRightFormula, hnext_iff, hp_min_uniq] at hp1
              subst hp1
              rw [eval_liftSkipI, eval_insTableCandFormula, hRσ_eq] at hp2
              exact hp2
            · intro hins
              refine ⟨p_min, ?_, ?_⟩
              · rw [evalFormula_weakenRightFormula, hnext_iff, hp_min_uniq]
              · rw [eval_liftSkipI, eval_insTableCandFormula, hRσ_eq]; exact hins
          rw [hex_p]
          exact ⟨fun h ↦ h.elim
            (evalFormula_insTableFormula_of_mem φ_mem St.1 (permGraphTuple σ₀)) id, Or.inr⟩)
        have hSn2 : S_next.2.1 = fun x ↦
            evalFormula A (PredAssign.cons St.1 (PredAssign.cons St.2.1
              (PredAssign.cons (permGraphTuple σ₀) PredAssign.nil)))
              (insListGenFormula checkOrd φ_mem) x := funext fun x ↦ propext (by
          rw [hSn_succ]
          dsimp only [F₂, iterStepList]
          rw [evalFormula_or, evalFormula_and, evalFormula_and, evalFormula_not,
            iff_true_intro (hisInit x)]
          simp only [not_true_eq_false, false_and, true_and, false_or, evalFormula_exTuple,
            evalFormula_and]
          have hex_p : (∃ p : Tuple A wm,
              evalFormula A
                (PredAssign.cons St.1 (PredAssign.cons St.2.1 (PredAssign.cons St.2.2 I)))
                (weakenRightFormula wm wS (nextIdxFormula cand)) (appendTuple p x) ∧
              evalFormula A
                (PredAssign.cons St.1 (PredAssign.cons St.2.1 (PredAssign.cons St.2.2 I)))
                (liftSkipI (insListCandFormula checkOrd φ_mem cand)) (appendTuple p x)) ↔
              evalFormula A (PredAssign.cons St.1 (PredAssign.cons St.2.1
                (PredAssign.cons (permGraphTuple σ₀) PredAssign.nil)))
                (insListGenFormula checkOrd φ_mem) x := by
            constructor
            · rintro ⟨p, hp1, hp2⟩
              rw [evalFormula_weakenRightFormula, hnext_iff, hp_min_uniq] at hp1
              subst hp1
              rw [eval_liftSkipI, eval_insListCandFormula, hRσ_eq] at hp2
              exact hp2
            · intro hins
              refine ⟨p_min, ?_, ?_⟩
              · rw [evalFormula_weakenRightFormula, hnext_iff, hp_min_uniq]
              · rw [eval_liftSkipI, eval_insListCandFormula, hRσ_eq]; exact hins
          rw [hex_p]
          exact ⟨fun h ↦ h.elim
            (evalFormula_insListGenFormula_of_mem checkOrd φ_mem St.1 St.2.1 (permGraphTuple σ₀))
            id, Or.inr⟩)
        have hSn3 : ∀ (b : SortVal A .numb) (p : Tuple A wm),
            S_next.2.2 (consTuple b p) ↔
              St.2.2 (consTuple b p) ∨ ((numbFin b).val = 1 ∧ p = p_min) := fun b p ↦ by
          rw [hSn_succ]
          dsimp only [F₃, iterStepInd]
          refine or_congr Iff.rfl ?_
          rw [evalFormula_or, evalFormula_and, evalFormula_and, evalFormula_and, evalFormula_not,
            iff_true_intro (hisInit (consTuple b p))]
          simp only [not_true_eq_false, false_and, true_and, false_or]
          have hb1 : evalFormula A
              (PredAssign.cons St.1 (PredAssign.cons St.2.1 (PredAssign.cons St.2.2 I)))
              (atNumbIdx (oneNumbFormula (sig := sig)) ⟨0, by simp⟩ rfl)
              (consTuple b p) ↔ (numbFin b).val = 1 := by
            rw [evalFormula_atNumbIdx, evalFormula_oneNumbFormula]; rfl
          have hsh : evalFormula A
              (PredAssign.cons St.1 (PredAssign.cons St.2.1 (PredAssign.cons St.2.2 I)))
              (shiftFormula [.numb] (nextIdxFormula cand))
              (consTuple b p) ↔ p = p_min := by
            have hc : consTuple b p = appendTuple (consTuple b nilTuple) p := by
              ext ⟨i, hi⟩; cases i <;> rfl
            rw [hc, evalFormula_shiftFormula, hnext_iff, hp_min_uniq]
          rw [hb1, hsh]
        -- Monotonicity of row sets and residual span:
        have hrow_mono : ∀ i, psgsRowFinset St.1 i ⊆ psgsRowFinset S_next.1 i := fun i ρ hρ ↦ by
          rw [mem_psgsRowFinset_iff] at hρ ⊢
          rcases hρ with ⟨ν, hν⟩
          refine ⟨ν, ?_⟩
          rw [hSn1, hR_pres _ ν ⟨appendTuple s₀ (ρ s₀), (hν s₀ (ρ s₀)).mpr rfl⟩]
          exact hν
        have hS_mono : groupSpan St.2.1 ≤ groupSpan S_next.2.1 := by
          rw [groupSpan_def, groupSpan_def]
          refine Subgroup.closure_mono ?_
          rintro ρ ⟨lam, hlam⟩
          refine ⟨lam, ?_⟩
          change IsPermGraph (psgsListSlice S_next.2.1 lam) ρ
          rw [hSn2, hS_pres lam ⟨appendTuple s₀ (ρ s₀), (hlam s₀ (ρ s₀)).mpr rfl⟩]
          exact hlam
        let K_next := Subgroup.closure ((K_t : Set _) ∪ {σ₀})
        have hK'_eq : (Subgroup.closure (((K_t ⊓ G_chain 0 : Subgroup _) : Set _) ∪ {σ₀})) =
            K_next := by
          rw [inf_eq_left.mpr (hKt.trans hK_tgt_le)]
        refine ⟨K_next, m', insert p_min Done,
          hKi.trans (fun _ hx ↦ Subgroup.subset_closure (Or.inl hx)),
          (Subgroup.closure_le _).mpr
            (Set.union_subset hKt (Set.singleton_subset_iff.mpr hσ₀_tgt)),
          by rw [Finset.card_insert_of_notMem hp_min_elig.1]; omega,
          by rw [Finset.card_insert_of_notMem hp_min_elig.1]; omega,
          by rw [hSn1, hSn2, ← hK'_eq]; exact hP',
          fun hco ↦ by rw [hSn2]; exact hirr' hco,
          (hSn3 _ _).mpr (Or.inl hinit_t),
          fun p ↦ ?_,
          fun p hp ↦ ?_⟩
        · rw [Finset.mem_insert]
          constructor
          · rintro ⟨b, hb, hmem⟩
            rcases (hSn3 b p).mp hmem with h_old | ⟨_, rfl⟩
            · exact Or.inr ((hDone_iff p).mp ⟨b, hb, h_old⟩)
            · exact Or.inl rfl
          · rintro (rfl | hp_old)
            · let b₁ : SortVal A .numb := mkNumb ⟨1, Nat.succ_lt_succ Fintype.card_pos⟩
              exact ⟨b₁, by simp [b₁], (hSn3 b₁ p_min).mpr (Or.inr ⟨rfl, rfl⟩)⟩
            · obtain ⟨b, hb, h_old⟩ := (hDone_iff p).mpr hp_old
              exact ⟨b, hb, (hSn3 b p).mpr (Or.inl h_old)⟩
        · rw [Finset.mem_insert] at hp
          have hR_pres' : ∀ μ ν, (∃ st, psgsTableSlice St.1 μ ν st) →
              psgsTableSlice S_next.1 μ ν = psgsTableSlice St.1 μ ν := by
            rw [hSn1]; exact hR_pres
          have hS_pres' : ∀ lam, (∃ st, psgsListSlice St.2.1 lam st) →
              psgsListSlice S_next.2.1 lam = psgsListSlice St.2.1 lam := by
            rw [hSn2]; exact hS_pres
          rcases hp with rfl | hp_old
          · refine ⟨σ₀, hσ₀_stab hR_pres' hS_pres', ?_⟩
            rw [hSn1, hSn2]; exact hσ₀_prod
          · obtain ⟨σ_p, hσ_p_graph, hσ_p_prod⟩ := hDone_spec p hp_old
            obtain ⟨_, hσ_p_stab⟩ := hCand hKt hPt p σ_p hσ_p_graph
            exact ⟨σ_p, hσ_p_stab hR_pres' hS_pres',
              psgsProdSet_mono hrow_mono hS_mono 0 hσ_p_prod⟩
      · -- Inactive step: no eligible index remains, so S_{n + 2} = S_{n + 1}!
        have hno_next : ∀ p : Tuple A wm,
            ¬ evalFormula A (PredAssign.cons St.1 (PredAssign.cons St.2.1
              (PredAssign.cons St.2.2 I))) (nextIdxFormula cand) p := fun p hp ↦
          hex_e ⟨p, ((hnext_iff p).mp hp).1⟩
        have hSn_eq : ifpIter3 F₁ F₂ F₃ (n + 2) = St := by
          have hSn_succ : ifpIter3 F₁ F₂ F₃ (n + 2) =
              (fun a ↦ St.1 a ∨ F₁ St.1 St.2.1 St.2.2 a,
               fun a ↦ St.2.1 a ∨ F₂ St.1 St.2.1 St.2.2 a,
               fun a ↦ St.2.2 a ∨ F₃ St.1 St.2.1 St.2.2 a) :=
            ifpIter3_succ F₁ F₂ F₃ (n + 1)
          rw [hSn_succ]
          have h1 : (fun x ↦ St.1 x ∨ F₁ St.1 St.2.1 St.2.2 x) = St.1 := funext fun x ↦ propext (by
            dsimp only [F₁, iterStepTable]
            rw [evalFormula_or, evalFormula_and, evalFormula_and, evalFormula_not,
              iff_true_intro (hisInit x)]
            simp only [not_true_eq_false, false_and, true_and, false_or, evalFormula_exTuple,
              evalFormula_and, evalFormula_weakenRightFormula]
            exact ⟨fun h ↦ h.elim id fun ⟨p, hp, _⟩ ↦ False.elim (hno_next p hp), Or.inl⟩)
          have h2 : (fun x ↦ St.2.1 x ∨ F₂ St.1 St.2.1 St.2.2 x) = St.2.1 :=
              funext fun x ↦ propext (by
            dsimp only [F₂, iterStepList]
            rw [evalFormula_or, evalFormula_and, evalFormula_and, evalFormula_not,
              iff_true_intro (hisInit x)]
            simp only [not_true_eq_false, false_and, true_and, false_or, evalFormula_exTuple,
              evalFormula_and, evalFormula_weakenRightFormula]
            exact ⟨fun h ↦ h.elim id fun ⟨p, hp, _⟩ ↦ False.elim (hno_next p hp), Or.inl⟩)
          have h3 : (fun x ↦ St.2.2 x ∨ F₃ St.1 St.2.1 St.2.2 x) = St.2.2 :=
              funext fun x ↦ propext (by
            dsimp only [F₃, iterStepInd]
            have hx : x = appendTuple (consTuple (x ⟨0, by simp [wI]⟩) nilTuple)
                (fun i : Fin wm.length ↦ x i.succ) := by
              ext ⟨i, hi⟩; cases i <;> rfl
            refine ⟨fun h ↦ h.elim id fun hF ↦ ?_, Or.inl⟩
            rw [evalFormula_or, evalFormula_and, evalFormula_and, evalFormula_and, evalFormula_not,
              iff_true_intro (hisInit x)] at hF
            simp only [not_true_eq_false, false_and, true_and, false_or] at hF
            have hsh : evalFormula A
                (PredAssign.cons St.1 (PredAssign.cons St.2.1 (PredAssign.cons St.2.2 I)))
                (shiftFormula [.numb] (nextIdxFormula cand))
                (appendTuple (consTuple (x ⟨0, by simp [wI]⟩) nilTuple)
                  (fun i : Fin wm.length ↦ x i.succ)) := hx ▸ hF.2
            exact False.elim (hno_next _
              ((evalFormula_shiftFormula A _ [.numb] (nextIdxFormula cand) _ _).mp hsh)))
          exact Prod.ext h1 (Prod.ext h2 h3)
        dsimp only [Inv]; rw [hSn_eq]
        exact ⟨K_t, m_t, Done, hKi, hKt, by omega, hmt, hPt, hirrt, hinit_t, hDone_iff,
          hDone_spec⟩
  -- Evaluate at step N_stop = Fintype.card (Tuple A wm), which already stabilizes at T_max!
  let N_stop := Fintype.card (Tuple A wm)
  have hN_le_T : N_stop + 1 ≤ T_max := by
    have hcI : Fintype.card (Tuple A wI) = (Fintype.card A + 1) * N_stop := by
      have h1 := Fintype.card_congr (tupleAppendEquiv A [.numb] wm)
      have h2 : Fintype.card (Tuple A [.numb]) = Fintype.card A + 1 := by
        simpa using card_tuple_replicate_numb A 1
      simpa [Fintype.card_prod, h2, N_stop] using h1
    have hN_pos : 1 ≤ N_stop := @Fintype.card_pos _ _ ⟨p₀_inh⟩
    have hA_pos : 1 ≤ Fintype.card A := Fintype.card_pos
    have h2N : N_stop + 1 ≤ (Fintype.card A + 1) * N_stop := by
      calc N_stop + 1 ≤ N_stop + N_stop := Nat.add_le_add_left hN_pos _
        _ = 2 * N_stop := (two_mul _).symm
        _ ≤ (Fintype.card A + 1) * N_stop := Nat.mul_le_mul_right _ (by omega)
    dsimp [T_max]; omega
  -- Moreover, at T_max - 1 (since T_max ≥ N_stop + 1 ≥ 2), T_max = (T_max - 1) + 1 AND is a fixed
  -- point!
  let n_fin := T_max - 1
  have hn_fin_eq : n_fin + 1 = T_max := Nat.sub_add_cancel (by omega)
  rcases hInv n_fin with ⟨K_fin, m_fin, Done_fin, hKi_f, hKt_f, _, hm_f, hP_f, hirr_f, hinit_f,
    hDone_f, hSpec_f⟩
  have hD_le_N : Done_fin.card ≤ N_stop := Finset.card_le_univ Done_fin
  rw [hR_fin_eq, hS_fin_eq, ← hn_fin_eq]
  refine ⟨K_fin, m_fin, hKi_f, hKt_f, hm_f.trans (Nat.add_le_add_left hD_le_N _), hP_f, hirr_f,
    fun p σ hσ ↦ ?_⟩
  -- Since n_fin + 1 = T_max, ifpIter3 stabilizes from T_max to T_max + 1!
  have hstab := ifpIter3_stabilizes F₁ F₂ F₃ (m := T_max + 1) (Nat.le_succ T_max)
  have hI_eq : (ifpIter3 F₁ F₂ F₃ (n_fin + 2)).2.2 = (ifpIter3 F₁ F₂ F₃ (n_fin + 1)).2.2 := by
    have h1 : n_fin + 2 = T_max + 1 := by omega
    rw [h1, hn_fin_eq]; funext x; exact propext (hstab.2.2 x)
  -- If p ∉ Done_fin, p would be eligible at n_fin + 1, so nextIdx would fire and add some q ∉
  -- Done_fin
  -- to S_{n_fin + 2}.2.2, contradicting hI_eq!
  have hp_done : p ∈ Done_fin := by
    by_contra hp_not
    let St := ifpIter3 F₁ F₂ F₃ (n_fin + 1)
    let elig : Tuple A wm → Prop := fun q ↦
      q ∉ Done_fin ∧ ∃ σ' : Equiv.Perm (Tuple A wt),
        IsPermGraph (fun st ↦ evalFormula A (PredAssign.cons St.1 (PredAssign.cons St.2.1 I))
          cand (appendTuple st q)) σ'
    have hex_nat : ∃ val : ℕ, ∃ q : Tuple A wm, numbTupleVal q = val ∧ elig q :=
      ⟨numbTupleVal p, p, rfl, hp_not, σ, hσ⟩
    let q_min := (Nat.find_spec hex_nat).choose
    have hq_val : numbTupleVal q_min = Nat.find hex_nat :=
      (Nat.find_spec hex_nat).choose_spec.1
    have hq_elig : elig q_min := (Nat.find_spec hex_nat).choose_spec.2
    have hisInit_q : ∀ {Γ'} (u : Tuple A Γ'),
        evalFormula A (PredAssign.cons St.1 (PredAssign.cons St.2.1 (PredAssign.cons St.2.2 I)))
          (isInitFormula (sig := sig) k r m_idx wt Δ Γ') u := fun u ↦ by
      rw [eval_isInitFormula]
      exact ⟨consTuple (mkNumb ⟨0, Nat.succ_pos _⟩) p₀_inh, rfl, hinit_f⟩
    have hnext_q : evalFormula A (PredAssign.cons St.1 (PredAssign.cons St.2.1
        (PredAssign.cons St.2.2 I))) (nextIdxFormula cand) q_min := by
      refine (eval_nextIdxFormula cand St.1 St.2.1 St.2.2 I q_min).mpr ?_
      refine ⟨⟨fun h ↦ hq_elig.1 ((hDone_f q_min).mp h), hq_elig.2⟩, fun q' hlt hq' ↦ ?_⟩
      rw [hq_val] at hlt
      exact Nat.find_min hex_nat hlt ⟨q', rfl, fun h ↦ hq'.1 ((hDone_f q').mpr h), hq'.2⟩
    let b₁ : SortVal A .numb := mkNumb ⟨1, Nat.succ_lt_succ Fintype.card_pos⟩
    have hin_next : (ifpIter3 F₁ F₂ F₃ (n_fin + 2)).2.2 (consTuple b₁ q_min) := by
      have hSn_succ : (ifpIter3 F₁ F₂ F₃ (n_fin + 2)).2.2 =
          fun a ↦ St.2.2 a ∨ F₃ St.1 St.2.1 St.2.2 a :=
        congrArg (fun P ↦ P.2.2) (ifpIter3_succ F₁ F₂ F₃ (n_fin + 1))
      rw [hSn_succ]; right
      dsimp only [F₃, iterStepInd]
      rw [evalFormula_or]; right
      rw [evalFormula_and]; refine ⟨hisInit_q _, ?_⟩
      rw [evalFormula_and]; refine ⟨?_, ?_⟩
      · rw [evalFormula_atNumbIdx, evalFormula_oneNumbFormula]; rfl
      · have hc : consTuple b₁ q_min = appendTuple (consTuple b₁ nilTuple) q_min := by
          ext ⟨i, hi⟩; cases i <;> rfl
        rw [hc, evalFormula_shiftFormula]; exact hnext_q
    rw [hI_eq] at hin_next
    exact hq_elig.1 ((hDone_f q_min).mp ⟨b₁, by simp [b₁], hin_next⟩)
  obtain ⟨σ', hσ'_graph, hσ'_prod⟩ := hSpec_f p hp_done
  exact (isPermGraph_unique hσ hσ'_graph) ▸ hσ'_prod

end IterInsert

/-! ### Prototype Construction (`corol:proto_psgs`, `SubgroupComputation.tex:192-195`) -/

section Prototype
variable {sig : TypedRelSig.{v}}

/-- Candidate-generator formula placing the parameter tuple `p` after `(s, t)` for `iterInsert`. -/
@[expose]
def protoCandFormula {k r pLen : ℕ} {wt : List VarSort} {Δ : List (List VarSort)}
    (φ_G : FPOrdFormula sig [] (List.replicate pLen .numb ++ (wt ++ wt))) :
    FPOrdFormula sig ([psgsTableWord k wt, psgsListWord r wt] ++ Δ)
      ((wt ++ wt) ++ List.replicate pLen .numb) :=
  let wp := List.replicate pLen VarSort.numb
  let Γ' := (wt ++ wt) ++ wp
  let p_wp : Fin wp.length → Fin Γ'.length := fun i ↦
    ⟨(wt ++ wt).length + i.val, by have := i.isLt; simp [Γ', wp] at this ⊢; omega⟩
  let hp_wp (i : Fin wp.length) : Γ'[p_wp i] = wp[i] := by
    simp only [Γ', p_wp, Fin.getElem_fin]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    congr 1; omega
  let p_st : Fin (wt ++ wt).length → Fin Γ'.length := fun i ↦
    ⟨i.val, Nat.lt_of_lt_of_le i.isLt
      (show (wt ++ wt).length ≤ ((wt ++ wt) ++ _).length by simp only [List.length_append]; omega)⟩
  let hp_st (i : Fin (wt ++ wt).length) : Γ'[p_st i] = (wt ++ wt)[i] :=
    List.getElem_append_left i.isLt
  weakenEmptyPredFormula ([psgsTableWord k wt, psgsListWord r wt] ++ Δ)
    (placeBinary φ_G p_wp p_st hp_wp hp_st)

lemma protoCandFormula_isFPC {k r pLen : ℕ} {wt : List VarSort} {Δ : List (List VarSort)}
    {φ_G : FPOrdFormula sig [] (List.replicate pLen .numb ++ (wt ++ wt))} (hG : IsFPC φ_G) :
    IsFPC (protoCandFormula (k := k) (r := r) (Δ := Δ) φ_G) :=
  weakenEmptyPredFormula_isFPC _ (placeBinary_isFrag _ _ _ _ hG)

lemma eval_protoCandFormula {A : Type u} [Fintype A] [TypedStructure sig A]
    {k r pLen : ℕ} {wt : List VarSort} {Δ : List (List VarSort)}
    (φ_G : FPOrdFormula sig [] (List.replicate pLen .numb ++ (wt ++ wt)))
    (R' : Tuple A (psgsTableWord k wt) → Prop)
    (S' : Tuple A (psgsListWord r wt) → Prop)
    (I : PredAssign A Δ)
    (st : Tuple A (wt ++ wt)) (p : Tuple A (List.replicate pLen .numb)) :
    evalFormula A (PredAssign.cons R' (PredAssign.cons S' I))
      (protoCandFormula φ_G) (appendTuple st p) ↔
      evalFormula A PredAssign.nil φ_G (appendTuple p st) := by
  rw [protoCandFormula]
  refine (evalFormula_weakenEmptyPredFormula A (PredAssign.cons R' (PredAssign.cons S' I)) _
    (appendTuple st p)).trans ?_
  exact evalFormula_placeBinary PredAssign.nil φ_G _ _ _ _ (appendTuple st p) p st
    (fun i ↦ appendTuple_get_right_heq st p rfl)
    (fun i ↦ appendTuple_get_left_heq st p rfl)

/-- General `protoTable` formula starting from `trivialTableFormula` (`SubgroupComputation.tex:194`,
`appendix.tex:151`). -/
@[expose]
def protoTableGenFormula (checkOrd : Bool) (r : ℕ) {k pLen : ℕ} {wt : List VarSort}
    (φ_G : FPOrdFormula sig [] (List.replicate pLen .numb ++ (wt ++ wt)))
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb)) :
    FPOrdFormula sig [] (psgsTableWord k wt) :=
  iterInsertTableFormula checkOrd φ_mem (trivialTableFormula k wt) (trivialListFormula r wt)
    (protoCandFormula φ_G)

/-- General `protoList` formula starting from `trivialListFormula` (`SubgroupComputation.tex:194`,
`appendix.tex:152`). -/
@[expose]
def protoListGenFormula (checkOrd : Bool) (r : ℕ) {k pLen : ℕ} {wt : List VarSort}
    (φ_G : FPOrdFormula sig [] (List.replicate pLen .numb ++ (wt ++ wt)))
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb)) :
    FPOrdFormula sig [] (psgsListWord r wt) :=
  iterInsertListFormula checkOrd φ_mem (trivialTableFormula k wt) (trivialListFormula r wt)
    (protoCandFormula φ_G)

/-- `FP + ord` transversal-table prototype formula `protoTable` (`SubgroupComputation.tex:194`). -/
@[expose]
def protoTableFormula {k pLen : ℕ} {wt : List VarSort}
    (φ_G : FPOrdFormula sig [] (List.replicate pLen .numb ++ (wt ++ wt)))
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb)) :
    FPOrdFormula sig [] (psgsTableWord k wt) :=
  protoTableGenFormula true (2 * wt.length) φ_G φ_mem

/-- `FP + ord` residual-list prototype formula `protoList` (`SubgroupComputation.tex:194`). -/
@[expose]
def protoListFormula {k pLen : ℕ} {wt : List VarSort}
    (φ_G : FPOrdFormula sig [] (List.replicate pLen .numb ++ (wt ++ wt)))
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb)) :
    FPOrdFormula sig [] (psgsListWord (2 * wt.length) wt) :=
  protoListGenFormula true (2 * wt.length) φ_G φ_mem

/-- **Corollary (`corol:proto_psgs`, `SubgroupComputation.tex:192-195`)**: iterating single-element
insertions over all generators defined by `φ_G` yields `FP + ord` formulas `protoTableFormula` and
`protoListFormula` defining an irredundant PSGS prototype for `G(A)` through `(G_i(A))_{i =
  0}^{n^k}`. -/
theorem corol_proto_psgs {k pLen : ℕ} (hk : 1 ≤ k) {wt : List VarSort}
    (φ_G : FPOrdFormula sig [] (List.replicate pLen .numb ++ (wt ++ wt)))
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb))
    (A : Type u) [Fintype A] [TypedStructure sig A] [Nonempty A]
    {G_chain : Fin ((Fintype.card A) ^ k + 1) → Subgroup (Equiv.Perm (Tuple A wt))}
    (hG0 : groupSpan (evalFormula A PredAssign.nil φ_G) = G_chain 0)
    (hG_anti : Antitone G_chain)
    (hG_idx : ∀ i : Fin ((Fintype.card A) ^ k),
      (G_chain i.succ).relIndex (G_chain i.castSucc) ≤ (Fintype.card A) ^ k)
    (hWit : ∀ (i : Fin ((Fintype.card A) ^ k)) (ρ : Equiv.Perm (Tuple A wt)),
      ρ ∈ G_chain i.castSucc →
        (ρ ∈ G_chain i.succ ↔
          @evalFormula (sigExtendRel sig (wt ++ wt)) A _
            (structExtendRel (permGraphTuple ρ)) [] _ PredAssign.nil φ_mem
            (natToNumbTuple A k i.val))) :
    RepresentsOrdPSGSPrototype k G_chain
      (evalFormula A PredAssign.nil (protoTableFormula φ_G φ_mem))
      (evalFormula A PredAssign.nil (protoListFormula φ_G φ_mem)) := by
  obtain ⟨hP0, hirr0⟩ :=
    representsPSGSPrototypeCount_trivial (sig := sig) A PredAssign.nil k (2 * wt.length) wt G_chain
  obtain ⟨K_fin, m_fin, _, hKt, _, hPf, hirrf, hAll⟩ :=
    iterInsert_spec A true hk PredAssign.nil φ_mem
      (trivialTableFormula k wt) (trivialListFormula (2 * wt.length) wt) (protoCandFormula φ_G)
      hG_anti hG_idx hWit (bot_le : ⊥ ≤ G_chain 0) le_rfl hP0
      (Or.inl ⟨rfl, rfl, hirr0⟩)
      (fun {_} {_} {R'} {S'} _ _ p σ hσ ↦ by
        have hσ_G : IsPermGraph (fun st ↦ evalFormula A PredAssign.nil φ_G (appendTuple p st)) σ :=
          fun s t ↦ (eval_protoCandFormula φ_G R' S' PredAssign.nil (appendTuple s t) p).symm.trans
            (hσ s t)
        refine ⟨hG0 ▸ Subgroup.subset_closure ⟨p, hσ_G⟩, fun _ _ ↦ fun s t ↦ ?_⟩
        exact (eval_protoCandFormula φ_G _ _ PredAssign.nil (appendTuple s t) p).trans (hσ_G s t))
  -- Show K_fin = G_chain 0 because every generator of G_chain 0 factors in psgsProdSet ⊆ K_fin:
  have hG_le_Kf : G_chain 0 ≤ K_fin := by
    rw [← hG0, groupSpan_def, Subgroup.closure_le]
    rintro σ ⟨p, hp⟩
    have hp_cand : IsPermGraph (fun st ↦ evalFormula A
        (PredAssign.cons (evalFormula A PredAssign.nil (protoTableFormula φ_G φ_mem))
          (PredAssign.cons (evalFormula A PredAssign.nil (protoListFormula φ_G φ_mem))
            PredAssign.nil))
        (protoCandFormula φ_G) (appendTuple st p)) σ := fun s t ↦
      (eval_protoCandFormula φ_G _ _ PredAssign.nil (appendTuple s t) p).trans (hp s t)
    have hprod := hAll p σ hp_cand
    have hpart := representsPSGSPrototypeCount_isPartialSGS hPf
    have hSle : groupSpan (evalFormula A PredAssign.nil (protoListFormula φ_G φ_mem)) ≤
        K_fin ⊓ G_chain ⟨(Fintype.card A) ^ k, Nat.lt_succ_self _⟩ := by
      rw [groupSpan_def, Subgroup.closure_le]
      rintro ρ ⟨lam, hlam⟩
      by_cases hlt : numbTupleVal lam < m_fin
      · obtain ⟨ρ', hρ'K, hρ'⟩ := hPf.list_occupied lam hlt
        exact (isPermGraph_unique hlam hρ') ▸ hρ'K
      · obtain ⟨s₀⟩ := tuple_nonempty_of_nonempty (A := A) wt
        exact False.elim (hPf.list_empty lam (Nat.le_of_not_lt hlt)
          (appendTuple s₀ (ρ s₀)) ((hlam s₀ (ρ s₀)).mpr rfl))
    have hmem := psgsProdSet_subset_H hpart.1 hpart.2.1 hSle (Nat.zero_le _) hprod
    exact hmem.1
  have hKf_eq : K_fin = G_chain 0 := le_antisymm hKt hG_le_Kf
  have hchain_eq : (fun j ↦ K_fin ⊓ G_chain j) = G_chain := funext fun j ↦ by
    rw [hKf_eq]; exact inf_eq_right.mpr (hG_anti (Fin.zero_le j))
  rw [hchain_eq] at hPf
  exact ⟨m_fin, hPf, hirrf rfl⟩

end Prototype

end Papers.arxiv_2609_00499
