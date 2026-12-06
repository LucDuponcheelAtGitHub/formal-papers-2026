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

public import Papers.arxiv_2605_23517.FormulaManipulation
public import Papers.arxiv_2605_23517.HuaGadgets
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gap-Preserving Reduction from `MAX-ETR-C(q)` to `MAX-ETR-INV` (Lemmas 14 & 27)

This module formalizes `reduceCqToInv`, proves its multi-tape Turing machine polynomial-time
computability (`isPolyTime_reduceCqToInv`), and establishes **Lemma 14 (`lem:gapetrinv`,
`main.tex` L651–730)** (`gap_etr_inv`) and **Lemma 27 (`main.tex` L1161–1167)** (`gap_etr_inv_deg`).
-/

public section

namespace Papers.arxiv_2605_23517

open Cslib.Complexity Turing.MultiTapeTM

/-- Map shrunk variable index `i < 44` to `SymVar`: `0..3 ↦ inp i`, `4 + j ↦ aux j`. -/
private def shrunkIdxToSym (i : ℕ) : SymVar :=
  if h : i < 4 then .inp ⟨i, h⟩ else .aux (i - 4)

/-- Translate a list of `ShrunkConstraint`s starting at fresh auxiliary index `b`, returning
`(symConstraints, nextAux)`. -/
private def compileShrunkList (k : ℕ) : List ShrunkConstraint → ℕ → List SymInv × ℕ
  | [], b => ([], b)
  | c :: cs, b =>
      let (cOut, b1) := match c with
        | .eqQ x =>
            let (pCs, pAux) := symPow2Shift k (shrunkIdxToSym x) b
            (pCs, b + pAux)
        | .addEq x y z =>
            (symShiftAdd (shrunkIdxToSym x) (shrunkIdxToSym y) (shrunkIdxToSym z) b, b + 7)
        | .oneAddMul x y z =>
            (symShiftMul (shrunkIdxToSym x) (shrunkIdxToSym y) (shrunkIdxToSym z) b, b + 36)
      let (restOut, b2) := compileShrunkList k cs b1
      (cOut ++ restOut, b2)

private noncomputable def compileShrunkVals (k : ℕ) (σ : ℕ → ℝ) : List ShrunkConstraint → List ℝ
  | [] => []
  | c :: cs =>
      let v := match c with
        | .eqQ _ => symPow2ShiftVals k
        | .addEq x y z => symShiftAddVals (1 + σ x) (1 + σ y) (1 + σ z)
        | .oneAddMul x y z => symShiftMulVals (1 + σ x) (1 + σ y) (1 + σ z)
      v ++ compileShrunkVals k σ cs

private lemma compileShrunkList_len (k : ℕ) (hk : 2 ≤ k) (cs : List ShrunkConstraint) (b : ℕ) :
    (compileShrunkList k cs b).1.length ≤
      (k + 120) * cs.countP ShrunkConstraint.isEqQ +
        8 * cs.countP ShrunkConstraint.isAddEq +
        37 * cs.countP ShrunkConstraint.isOneAddMul := by
  induction cs generalizing b with
  | nil => simp [compileShrunkList]
  | cons c cs ih =>
    cases c with
    | eqQ x =>
      simp only [compileShrunkList, List.length_append, List.countP_cons,
        ShrunkConstraint.isEqQ_eqQ, ShrunkConstraint.isAddEq_eqQ,
        ShrunkConstraint.isOneAddMul_eqQ, ↓reduceIte, Bool.false_eq_true]
      have h1 := (symPow2Shift_spec k hk (shrunkIdxToSym x) b).1
      have h2 := ih (b + (symPow2Shift k (shrunkIdxToSym x) b).2)
      linarith
    | addEq x y z =>
      simp only [compileShrunkList, List.length_append, List.countP_cons,
        ShrunkConstraint.isEqQ_addEq, ShrunkConstraint.isAddEq_addEq,
        ShrunkConstraint.isOneAddMul_addEq, ↓reduceIte, Bool.false_eq_true, symShiftAdd_length]
      have h2 := ih (b + 7); linarith
    | oneAddMul x y z =>
      simp only [compileShrunkList, List.length_append, List.countP_cons,
        ShrunkConstraint.isEqQ_oneAddMul, ShrunkConstraint.isAddEq_oneAddMul,
        ShrunkConstraint.isOneAddMul_oneAddMul, ↓reduceIte, Bool.false_eq_true, symShiftMul_length]
      have h2 := ih (b + 36); linarith

private lemma compileShrunkList_spec {k : ℕ} (hk : 6 ≤ k) (cs : List ShrunkConstraint)
    (hwf : ∀ c ∈ cs, c.WellFormed 44) (b : ℕ) (hb46 : 46 ≤ b) :
    let q : ℝ := (2 : ℝ) ^ (-(k : ℤ))
    let res := compileShrunkList k cs b
    b ≤ res.2 ∧
    (∀ M, res.2 ≤ M → ∀ c ∈ res.1, c.Bound M) ∧
    (∀ τ, ConstsOk τ → (∀ s ∈ res.1, s.Sat τ) →
      ∀ c ∈ cs, c.SatisfiedBy q (fun i ↦ τ (shrunkIdxToSym i) - 1)) ∧
    (∀ (σ : ℕ → ℝ) (τ : SymVar → ℝ),
      ConstsOk τ →
      (∀ i < 44, τ (shrunkIdxToSym i) = 1 + σ i) →
      (∀ i < 44, |σ i| ≤ 6 * q) →
      (∀ c ∈ cs, c.SatisfiedBy q σ) →
      (compileShrunkVals k σ cs).length = res.2 - b ∧
      ((∀ j (hj : j < (compileShrunkVals k σ cs).length),
          τ (.aux (b + j)) = (compileShrunkVals k σ cs)[j]'hj) →
        (∀ s ∈ res.1, s.Sat τ) ∧
          ∀ j < (compileShrunkVals k σ cs).length, inRealBox (τ (.aux (b + j))))) := by
  have hk2 : 2 ≤ k := by omega
  set q : ℝ := (2 : ℝ) ^ (-(k : ℤ))
  have h6q : 6 * q ≤ 1 / 8 := by
    have : q ≤ (2 : ℝ) ^ (-6 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this; linarith
  have hsym_bd {i M : ℕ} (hi : i < 44) (hM : 46 ≤ M) : (shrunkIdxToSym i).Bound M := by
    simp only [shrunkIdxToSym]; split_ifs
    · trivial
    · change i - 4 < M; omega
  induction cs generalizing b with
  | nil =>
    refine ⟨le_rfl, fun _ _ _ h ↦ by simp [compileShrunkList] at h,
      fun _ _ _ _ h ↦ by simp at h,
      fun _ _ _ _ _ _ ↦ ⟨by simp [compileShrunkList, compileShrunkVals],
        fun _ ↦ ⟨by simp [compileShrunkList], by simp [compileShrunkVals]⟩⟩⟩
  | cons c cs ih =>
    have hc_wf := hwf c List.mem_cons_self
    have hcs_wf : ∀ c' ∈ cs, c'.WellFormed 44 :=
      fun c' hc' ↦ hwf c' (List.mem_cons_of_mem _ hc')
    cases c with
    | eqQ x =>
      simp only [ShrunkConstraint.wellFormed_iff] at hc_wf
      obtain ⟨_, pvl, pbd, psd, pcp⟩ := symPow2Shift_spec k hk2 (shrunkIdxToSym x) b
      obtain ⟨rle, rbd, rsd, rcp⟩ :=
        ih hcs_wf (b + (symPow2Shift k (shrunkIdxToSym x) b).2) (by omega)
      dsimp only [compileShrunkList]
      set pAux := (symPow2Shift k (shrunkIdxToSym x) b).2
      refine ⟨by omega, fun M hM s hs ↦ ?_, fun τ hco hsat c' hc' ↦ ?_,
        fun σ τ hco hτ hbox hsat ↦ ?_⟩
      · rcases List.mem_append.mp hs with hp | hr
        · exact pbd M (by omega) (hsym_bd hc_wf (by omega)) (by omega) s hp
        · exact rbd M hM s hr
      · simp only [List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · have := psd τ hco (fun s hs ↦ hsat s (List.mem_append_left _ hs))
          simp only [ShrunkConstraint.satisfiedBy_iff]; linarith
        · exact rsd τ hco (fun s hs ↦ hsat s (List.mem_append_right _ hs)) c' hc'
      · obtain ⟨rvl, rcomp⟩ :=
          rcp σ τ hco hτ hbox (fun c' hc' ↦ hsat c' (List.mem_cons_of_mem _ hc'))
        refine ⟨by simp only [compileShrunkVals, List.length_append, pvl, rvl]; omega, fun hg ↦ ?_⟩
        have hxq : σ x = q := hsat (.eqQ x) List.mem_cons_self
        have ⟨ps, pb⟩ := pcp τ hco (by rw [hτ x hc_wf, hxq]) (fun j hj ↦ by
          rw [hg j (by simp [compileShrunkVals]; omega)]
          exact List.getElem_append_left hj)
        have ⟨rs, rb⟩ := rcomp (fun j hj ↦ by
          rw [show b + pAux + j = b + (pAux + j) by omega,
            hg (pAux + j) (by simp only [compileShrunkVals, List.length_append, pvl]; omega)]
          simp only [compileShrunkVals]
          rw [List.getElem_append_right (by rw [pvl]; omega)]; congr 1; rw [pvl]; omega)
        refine ⟨fun s hs ↦ (List.mem_append.mp hs).elim (ps s) (rs s), fun j hj ↦ ?_⟩
        by_cases hjp : j < pAux
        · exact pb j (by rwa [pvl])
        · have := rb (j - pAux)
            (by simp only [compileShrunkVals, List.length_append, pvl] at hj; omega)
          rwa [show b + pAux + (j - pAux) = b + j by omega] at this
    | addEq x y z =>
      rcases hc_wf with ⟨hx, hy, hz⟩
      obtain ⟨rle, rbd, rsd, rcp⟩ := ih hcs_wf (b + 7) (by omega)
      dsimp only [compileShrunkList]
      refine ⟨by omega, fun M hM s hs ↦ ?_, fun τ hco hsat c' hc' ↦ ?_,
        fun σ τ hco hτ hbox hsat ↦ ?_⟩
      · exact (List.mem_append.mp hs).elim
          (symShiftAdd_bound (hsym_bd hx (by omega)) (hsym_bd hy (by omega))
            (hsym_bd hz (by omega)) (by omega) (by omega) s)
          (rbd M hM s)
      · simp only [List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · exact symShiftAdd_sound hco (fun s hs ↦ hsat s (List.mem_append_left _ hs))
        · exact rsd τ hco (fun s hs ↦ hsat s (List.mem_append_right _ hs)) c' hc'
      · obtain ⟨rvl, rcomp⟩ :=
        rcp σ τ hco hτ hbox (fun c' hc' ↦ hsat c' (List.mem_cons_of_mem _ hc'))
        refine ⟨by simp [compileShrunkVals, rvl]; omega,
          fun hg ↦ ?_⟩
        have hxyz : σ x + σ y = σ z := hsat _ List.mem_cons_self
        have ⟨as, ab⟩ := symShiftAdd_complete hco (x' := shrunkIdxToSym x)
          (y' := shrunkIdxToSym y) (z' := shrunkIdxToSym z) (b := b)
          (by rw [hτ x hx, hτ y hy, hτ z hz]; linarith)
          (by rw [hτ x hx, add_sub_cancel_left]; linarith [hbox x hx])
          (by rw [hτ y hy, add_sub_cancel_left]; linarith [hbox y hy])
          (by rw [hτ z hz, add_sub_cancel_left]; linarith [hbox z hz])
          (fun j hj ↦ by
            rw [hg j (by simp [compileShrunkVals]; omega)]
            simp only [hτ x hx, hτ y hy, hτ z hz, compileShrunkVals]
            exact List.getElem_append_left (by simp [hj]))
        have ⟨rs, rb⟩ := rcomp (fun j hj ↦ by
          rw [show b + 7 + j = b + (7 + j) by omega,
            hg (7 + j) (by simp [compileShrunkVals]; omega)]
          simp only [compileShrunkVals]
          rw [List.getElem_append_right (by simp)]; simp)
        refine ⟨fun s hs ↦ (List.mem_append.mp hs).elim (as s) (rs s), fun j hj ↦ ?_⟩
        by_cases hj7 : j < 7
        · exact ab j hj7
        · have := rb (j - 7) (by simp [compileShrunkVals] at hj; omega)
          rwa [show b + 7 + (j - 7) = b + j by omega] at this
    | oneAddMul x y z =>
      rcases hc_wf with ⟨hx, hy, hz⟩
      obtain ⟨rle, rbd, rsd, rcp⟩ := ih hcs_wf (b + 36) (by omega)
      dsimp only [compileShrunkList]
      refine ⟨by omega, fun M hM s hs ↦ ?_, fun τ hco hsat c' hc' ↦ ?_,
        fun σ τ hco hτ hbox hsat ↦ ?_⟩
      · exact (List.mem_append.mp hs).elim
          (symShiftMul_bound (hsym_bd hx (by omega)) (hsym_bd hy (by omega))
            (hsym_bd hz (by omega)) (by omega) (by omega) s)
          (rbd M hM s)
      · simp only [List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · have hm := symShiftMul_sound hco (fun s hs ↦ hsat s (List.mem_append_left _ hs))
          simp only [ShrunkConstraint.satisfiedBy_iff]; linarith
        · exact rsd τ hco (fun s hs ↦ hsat s (List.mem_append_right _ hs)) c' hc'
      · obtain ⟨rvl, rcomp⟩ :=
        rcp σ τ hco hτ hbox (fun c' hc' ↦ hsat c' (List.mem_cons_of_mem _ hc'))
        refine ⟨by simp [compileShrunkVals, rvl]; omega, fun hg ↦ ?_⟩
        have hxyz : (1 + σ x) * (1 + σ y) = 1 + σ z := hsat _ List.mem_cons_self
        have ⟨ms, mb⟩ := symShiftMul_complete hco (x' := shrunkIdxToSym x)
          (y' := shrunkIdxToSym y) (z' := shrunkIdxToSym z) (b := b)
          (by rw [hτ x hx, hτ y hy, hτ z hz]; exact hxyz)
          (by rw [hτ x hx, add_sub_cancel_left]; linarith [hbox x hx])
          (by rw [hτ y hy, add_sub_cancel_left]; linarith [hbox y hy])
          (fun j hj ↦ by
            rw [hg j (by simp [compileShrunkVals]; omega)]
            simp only [hτ x hx, hτ y hy, hτ z hz, compileShrunkVals]
            exact List.getElem_append_left (by simp [hj]))
        have ⟨rs, rb⟩ := rcomp (fun j hj ↦ by
          rw [show b + 36 + j = b + (36 + j) by omega,
            hg (36 + j) (by simp [compileShrunkVals]; omega)]
          simp only [compileShrunkVals]
          rw [List.getElem_append_right (by simp)]; simp)
        refine ⟨fun s hs ↦ (List.mem_append.mp hs).elim (ms s) (rs s), fun j hj ↦ ?_⟩
        · by_cases hj36 : j < 36
          · exact mb j hj36
          · have := rb (j - 36) (by simp [compileShrunkVals] at hj; omega)
            rwa [show b + 36 + (j - 36) = b + j by omega] at this

/-- Compiled symbolic `ETR-INV` block of exact length `1266 + k` for `op : CqOp` at `q = 2^(-k)`. -/
private def symOpBlock (k : ℕ) (op : CqOp) : List SymInv :=
  let raw := symConstGadget ++ (compileShrunkList k (shrinkOpSmall op) 46).1
  raw ++ List.replicate (1266 + k - raw.length) (.eqOne symV1)

/-- Uniform per-constraint auxiliary variable budget across all 7 `CqOp` opcodes. -/
def reduceCqBlockAux (k : ℕ) : ℕ :=
  [CqOp.eqxy, .scaleOneAdd, .add3, .add4, .mul3, .mul4, .triv].foldl
    (fun acc op ↦ max acc (compileShrunkList k (shrinkOpSmall op) 46).2) 46

private lemma op_aux_le_blockAux (k : ℕ) (op : CqOp) :
    (compileShrunkList k (shrinkOpSmall op) 46).2 ≤ reduceCqBlockAux k := by
  unfold reduceCqBlockAux
  cases op <;> simp only [List.foldl] <;> omega

private lemma blockAux_ge_46 (k : ℕ) : 46 ≤ reduceCqBlockAux k := by
  unfold reduceCqBlockAux; simp only [List.foldl]; omega

private lemma symOpBlock_length {k : ℕ} (hk : 6 ≤ k) (op : CqOp) :
    (symOpBlock k op).length = 1266 + k := by
  dsimp only [symOpBlock]
  have hlen := compileShrunkList_len k (by omega) (shrinkOpSmall op) 46
  obtain ⟨c1, c2, c3⟩ := shrinkOpSmall_counts op
  have hraw : (symConstGadget ++ (compileShrunkList k (shrinkOpSmall op) 46).1).length ≤
      1266 + k := by
    simp only [List.length_append, symConstGadget_length]
    nlinarith
  rw [List.length_append, List.length_replicate]; omega

private lemma symOpBlock_bound {k : ℕ} (hk : 6 ≤ k) (op : CqOp) :
    ∀ s ∈ symOpBlock k op, s.Bound (reduceCqBlockAux k) := by
  have h46 := blockAux_ge_46 k
  obtain ⟨_, hbd, _, _⟩ := compileShrunkList_spec hk (shrinkOpSmall op) (shrinkOpSmall_wf op)
    46 le_rfl
  intro s hs
  simp only [symOpBlock, List.mem_append, List.mem_replicate] at hs
  rcases hs with (hc | hr) | ⟨_, rfl⟩
  · exact symConstGadget_bound h46 s hc
  · exact hbd _ (op_aux_le_blockAux k op) s hr
  · simp only [SymInv.bound_eqOne, symV1_eq, SymVar.bound_aux]; omega

/-- Instantiate the `ETR-INV` blocks for a list of `CqAtom`s starting at auxiliary base `base`. -/
private def reduceCqList (k : ℕ) : List CqAtom → ℕ → List ETRInvConstraint
  | [], _ => []
  | a :: as, base =>
      (symOpBlock k a.op).map (SymInv.resolve a base) ++
      reduceCqList k as (base + reduceCqBlockAux k)

/-- Gap-preserving reduction `MAX-ETR-C(2^(-k)) → MAX-ETR-INV` of Lemma 14 (`lem:gapetrinv`,
`main.tex` L651–730) and Lemma 27 (`main.tex` L1161–1167). -/
def reduceCqToInv (k : ℕ) (φ : ETRCqInstance) : ETRInvInstance where
  vars := φ.vars + reduceCqBlockAux k * φ.constraints.length
  constraints := reduceCqList k φ.constraints φ.vars

theorem reduceCqToInv_vars (k : ℕ) (φ : ETRCqInstance) :
    (reduceCqToInv k φ).vars = φ.vars + reduceCqBlockAux k * φ.constraints.length := by
  simp [reduceCqToInv]

theorem reduceCqToInv_constraints_length {k : ℕ} (hk : 6 ≤ k) (φ : ETRCqInstance) :
    (reduceCqToInv k φ).constraints.length = (1266 + k) * φ.constraints.length := by
  have haux : ∀ (as : List CqAtom) (base : ℕ),
      (reduceCqList k as base).length = (1266 + k) * as.length := by
    intro as; induction as with
    | nil => simp [reduceCqList]
    | cons a as ih =>
      intro base
      simp only [reduceCqList, List.length_append, List.length_map, symOpBlock_length hk a.op,
        ih, List.length_cons]
      ring
  exact haux φ.constraints φ.vars

theorem reduceCqToInv_wellFormed {k : ℕ} (hk : 6 ≤ k) {φ : ETRCqInstance}
    (hwf : φ.WellFormed) : (reduceCqToInv k φ).WellFormed := by
  have haux : ∀ (as : List CqAtom) (base : ℕ),
      φ.vars ≤ base → (∀ a ∈ as, a.WellFormed φ.vars) →
      ∀ c ∈ reduceCqList k as base, c.WellFormed (base + reduceCqBlockAux k * as.length) := by
    intro as; induction as with
    | nil => simp [reduceCqList]
    | cons a as ih =>
      intro base hbase has c hc
      simp only [reduceCqList, List.mem_append, List.mem_map, List.length_cons] at hc ⊢
      rcases hc with ⟨s, hs, rfl⟩ | hrest
      · exact SymInv.wf_resolve (has a List.mem_cons_self) hbase (by nlinarith)
          (symOpBlock_bound hk a.op s hs)
      · have hw := ih (base + reduceCqBlockAux k) (by omega)
          (fun a' ha' ↦ has a' (List.mem_cons_of_mem _ ha')) c hrest
        rwa [show base + reduceCqBlockAux k + reduceCqBlockAux k * as.length =
          base + reduceCqBlockAux k * (as.length + 1) by ring] at hw
  exact haux φ.constraints φ.vars le_rfl hwf

private theorem isPolyTime_resolveSymVar (v : SymVar) :
    ComputableInPolyTime (fun p : CqAtom × ℕ ↦ v.resolve p.1 p.2)
      (encPair encCqAtom encUnary) encUnary := by
  rcases v with i | j
  · fin_cases i
    · change ComputableInPolyTime (fun p : CqAtom × ℕ ↦ p.1.x) _ _; fun_prop
    · change ComputableInPolyTime (fun p : CqAtom × ℕ ↦ p.1.y) _ _; fun_prop
    · change ComputableInPolyTime (fun p : CqAtom × ℕ ↦ p.1.z) _ _; fun_prop
    · change ComputableInPolyTime (fun p : CqAtom × ℕ ↦ p.1.w) _ _; fun_prop
  · simp only [SymVar.resolve_aux]; fun_prop

private theorem isPolyTime_resolveSymInv (s : SymInv) :
    ComputableInPolyTime (fun p : CqAtom × ℕ ↦ s.resolve p.1 p.2)
      (encPair encCqAtom encUnary) encETRInvConstraint := by
  cases s with
  | eqOne x =>
    have := isPolyTime_resolveSymVar x
    simp only [SymInv.resolve_eqOne]; fun_prop
  | addEq x y z =>
    have := isPolyTime_resolveSymVar x
    have := isPolyTime_resolveSymVar y
    have := isPolyTime_resolveSymVar z
    simp only [SymInv.resolve_addEq]; fun_prop
  | mulOne x y =>
    have := isPolyTime_resolveSymVar x
    have := isPolyTime_resolveSymVar y
    simp only [SymInv.resolve_mulOne]; fun_prop

private theorem isPolyTime_resolveList (L : List SymInv) :
    ComputableInPolyTime (fun p : CqAtom × ℕ ↦ L.map (SymInv.resolve p.1 p.2))
      (encPair encCqAtom encUnary) (encList encETRInvConstraint) := by
  induction L with
  | nil => simp only [List.map_nil]; fun_prop
  | cons s L ih =>
    have hs := isPolyTime_resolveSymInv s
    simp only [List.map_cons]; fun_prop

private theorem isPolyTime_emitBlock (k : ℕ) :
    ComputableInPolyTime (fun p : CqAtom × ℕ ↦ (symOpBlock k p.1.op).map (SymInv.resolve p.1 p.2))
      (encPair encCqAtom encUnary) (encList encETRInvConstraint) := by
  have heq : (fun p : CqAtom × ℕ ↦ (symOpBlock k p.1.op).map (SymInv.resolve p.1 p.2)) =
      fun p : CqAtom × ℕ ↦
        if p.1.op.toNat == 0 then (symOpBlock k .eqxy).map (SymInv.resolve p.1 p.2)
        else if p.1.op.toNat == 1 then (symOpBlock k .scaleOneAdd).map (SymInv.resolve p.1 p.2)
        else if p.1.op.toNat == 2 then (symOpBlock k .add3).map (SymInv.resolve p.1 p.2)
        else if p.1.op.toNat == 3 then (symOpBlock k .add4).map (SymInv.resolve p.1 p.2)
        else if p.1.op.toNat == 4 then (symOpBlock k .mul3).map (SymInv.resolve p.1 p.2)
        else if p.1.op.toNat == 5 then (symOpBlock k .mul4).map (SymInv.resolve p.1 p.2)
        else (symOpBlock k .triv).map (SymInv.resolve p.1 p.2) := by
    funext ⟨a, b⟩; cases a.op <;> rfl
  rw [heq]
  have htag : ComputableInPolyTime (fun p : CqAtom × ℕ ↦ p.1.op.toNat)
      (encPair encCqAtom encUnary) encUnary :=
    isPolyTime_CqOp_toNat.comp (by fun_prop)
  have b0 := isPolyTime_resolveList (symOpBlock k .eqxy)
  have b1 := isPolyTime_resolveList (symOpBlock k .scaleOneAdd)
  have b2 := isPolyTime_resolveList (symOpBlock k .add3)
  have b3 := isPolyTime_resolveList (symOpBlock k .add4)
  have b4 := isPolyTime_resolveList (symOpBlock k .mul3)
  have b5 := isPolyTime_resolveList (symOpBlock k .mul4)
  have b6 := isPolyTime_resolveList (symOpBlock k .triv)
  fun_prop

/-- For every fixed `k : ℕ`, `reduceCqToInv k` is computable in polynomial time on a multi-tape
Turing machine. -/
@[fun_prop]
theorem isPolyTime_reduceCqToInv (k : ℕ) :
    ComputableInPolyTime (reduceCqToInv k) encETRCqInstance encETRInvInstance := by
  have heq : reduceCqToInv k = fun φ : ETRCqInstance ↦
      ETRInvInstance.mk (φ.vars + reduceCqBlockAux k * φ.constraints.length)
        ((List.range φ.constraints.length).flatMap fun idx ↦
          φ.constraints[idx]?.elim [] fun a ↦
            (symOpBlock k a.op).map (SymInv.resolve a (φ.vars + idx * reduceCqBlockAux k))) := by
    have haux : ∀ (C : ℕ) (B : CqOp → List SymInv) (as : List CqAtom) (base : ℕ),
        (List.recOn as (fun _ ↦ [])
          (fun a _ ih b ↦ (B a.op).map (SymInv.resolve a b) ++ ih (b + C)) base) =
        (List.range as.length).flatMap fun idx ↦
          as[idx]?.elim [] fun a ↦ (B a.op).map (SymInv.resolve a (base + idx * C)) := by
      intro C B as; induction as with
      | nil => intro _; simp
      | cons a as ih =>
        intro base
        simp only [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
          List.getElem?_cons_zero, Option.elim_some, Nat.zero_mul, Nat.add_zero,
          List.getElem?_cons_succ, ih (base + C)]
        congr 1; refine List.flatMap_congr fun idx _ ↦ ?_
        rw [show base + (idx + 1) * C = base + C + idx * C by ring]
    have hrec : ∀ (as : List CqAtom) (base : ℕ), reduceCqList k as base =
        List.recOn as (fun _ ↦ []) (fun a _ ih b ↦
          (symOpBlock k a.op).map (SymInv.resolve a b) ++ ih (b + reduceCqBlockAux k)) base := by
      intro as; induction as with
      | nil => intro _; rfl
      | cons a as ih => intro base; simp only [reduceCqList, ih]
    funext φ; simp only [reduceCqToInv, hrec, haux]
  rw [heq]
  have hblk := isPolyTime_emitBlock k
  generalize reduceCqBlockAux k = C
  generalize symOpBlock k = B at hblk ⊢
  have hbase : ComputableInPolyTime
      (fun q : (ETRCqInstance × ℕ) × CqAtom ↦ q.1.1.vars + q.1.2 * C)
      (encPair (encPair encETRCqInstance encUnary) encCqAtom) encUnary := by fun_prop
  have hsome : ComputableInPolyTime
      (fun q : (ETRCqInstance × ℕ) × CqAtom ↦
        (B q.2.op).map (SymInv.resolve q.2 (q.1.1.vars + q.1.2 * C)))
      (encPair (encPair encETRCqInstance encUnary) encCqAtom)
      (encList encETRInvConstraint) :=
    hblk.comp (ComputableInPolyTime.prod (by fun_prop) hbase)
  have hopt : ComputableInPolyTime (fun p : ETRCqInstance × ℕ ↦ p.1.constraints[p.2]?)
      (encPair encETRCqInstance encUnary) (encOption encCqAtom) := by fun_prop
  have hstep : ComputableInPolyTime
      (fun p : ETRCqInstance × ℕ ↦
        p.1.constraints[p.2]?.elim ([] : List ETRInvConstraint) fun a ↦
          (B a.op).map (SymInv.resolve a (p.1.vars + p.2 * C)))
      (encPair encETRCqInstance encUnary) (encList encETRInvConstraint) :=
    ComputableInPolyTime.optionElimWithInput hopt (ComputableInPolyTime.const []) hsome
  fun_prop

/-- Decode a box assignment `σ''` of `reduceCqToInv k φ` back to a box assignment of `φ`. -/
private noncomputable def decodeInvAssign (q : ℝ) (σ'' : ℕ → ℝ) (v : ℕ) : ℝ := by
  classical
  exact if inRealBox (q⁻¹ * (σ'' v - 1)) then q⁻¹ * (σ'' v - 1) else 1

/-- Block soundness: if all `1266 + k` constraints in `a`'s block hold under `σ''`, then
`decodeInvAssign q σ''` satisfies `a` at `q`. -/
private lemma block_sound {k : ℕ} (hk : 6 ≤ k) {a : CqAtom} {base : ℕ} {σ'' : ℕ → ℝ}
    (hsat : ∀ c ∈ (symOpBlock k a.op).map (SymInv.resolve a base), c.SatisfiedBy σ'') :
    a.SatisfiedBy ((2 : ℝ) ^ (-(k : ℤ))) (decodeInvAssign ((2 : ℝ) ^ (-(k : ℤ))) σ'') := by
  classical
  set q : ℝ := (2 : ℝ) ^ (-(k : ℤ))
  have hq0 : 0 < q := by positivity
  let τ : SymVar → ℝ := fun v ↦ σ'' (v.resolve a base)
  have hτ_sat : ∀ s ∈ symOpBlock k a.op, s.Sat τ :=
    fun s hs ↦ SymInv.sat_resolve.mp (hsat _ (List.mem_map_of_mem hs))
  have hco : ConstsOk τ :=
    symConstGadget_sound (fun s hs ↦ hτ_sat s (by simp [symOpBlock, hs]))
  obtain ⟨_, _, hsd, _⟩ :=
    compileShrunkList_spec hk (shrinkOpSmall a.op) (shrinkOpSmall_wf a.op) 46 le_rfl
  have hshr := hsd τ hco (fun s hs ↦ hτ_sat s (by simp [symOpBlock, hs]))
  obtain ⟨hbox, hop⟩ := shrinkOpSmall_sound hq0 a.op hshr
  set dec := decodeInvAssign q σ''
  have h0 : dec a.x = q⁻¹ * (τ (shrunkIdxToSym 0) - 1) := by
    simp only [dec, decodeInvAssign]; exact ite_eq_left (hbox 0)
  have h1 : dec a.y = q⁻¹ * (τ (shrunkIdxToSym 1) - 1) := by
    simp only [dec, decodeInvAssign]; exact ite_eq_left (hbox 1)
  have h2 : dec a.z = q⁻¹ * (τ (shrunkIdxToSym 2) - 1) := by
    simp only [dec, decodeInvAssign]; exact ite_eq_left (hbox 2)
  have h3 : dec a.w = q⁻¹ * (τ (shrunkIdxToSym 3) - 1) := by
    simp only [dec, decodeInvAssign]; exact ite_eq_left (hbox 3)
  rcases h : a.op with _ | _ | _ | _ | _ | _ | _ <;>
    simp only [CqAtom.satisfiedBy_iff, h] at hop ⊢ <;>
    simpa only [h0, h1, h2, h3] using hop

/-- Block completeness: if `σ` is a box assignment satisfying `a` at `q = 2^(-k)` (`k ≥ 6`), there
exist local auxiliary values `auxVals : Fin (reduceCqBlockAux k) → ℝ` all in `[1/2, 2]` satisfying
every constraint of `a`'s block together with `v ↦ 1 + q * σ v` on variables `< vars`. -/
private lemma block_complete {k : ℕ} (hk : 6 ≤ k) {a : CqAtom} {vars base : ℕ}
    (ha : a.WellFormed vars) (hbase : vars ≤ base) {σ : ℕ → ℝ} (hbox : IsBoxAssignment σ)
    (hsat : a.SatisfiedBy ((2 : ℝ) ^ (-(k : ℤ))) σ) :
    let q : ℝ := (2 : ℝ) ^ (-(k : ℤ))
    ∃ aux : Fin (reduceCqBlockAux k) → ℝ, (∀ j, inRealBox (aux j)) ∧
      ∀ σ'' : ℕ → ℝ, (∀ v < vars, σ'' v = 1 + q * σ v) →
        (∀ j : Fin (reduceCqBlockAux k), σ'' (base + j.1) = aux j) →
        ∀ c ∈ (symOpBlock k a.op).map (SymInv.resolve a base), c.SatisfiedBy σ'' := by
  dsimp only
  set q : ℝ := (2 : ℝ) ^ (-(k : ℤ))
  have hq0 : 0 < q := by positivity
  have hq_small : q ≤ 1 / 64 := by
    calc q ≤ (2 : ℝ) ^ (-6 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 64 := by norm_num
  let xBox : Fin 4 → RealBox := fun i ↦ match i with
    | ⟨0, _⟩ => ⟨σ a.x, hbox a.x⟩
    | ⟨1, _⟩ => ⟨σ a.y, hbox a.y⟩
    | ⟨2, _⟩ => ⟨σ a.z, hbox a.z⟩
    | ⟨3, _⟩ => ⟨σ a.w, hbox a.w⟩
  have hop_x : (CqAtom.mk a.op 0 1 2 3).SatisfiedBy q
      (fun i ↦ if h : i < 4 then (xBox ⟨i, h⟩).1 else 1) := by
    rcases h : a.op with _ | _ | _ | _ | _ | _ | _ <;>
      simp only [CqAtom.satisfiedBy_iff, h] at hsat ⊢ <;> exact hsat
  obtain ⟨y, hy_abs, hy_sat⟩ := shrinkOpSmall_complete hq0 (by linarith) a.op xBox hop_x
  set σs := extendFinZero (appendFin (fun i : Fin 4 ↦ q * (xBox i).1) y)
  have hσs_abs (i : ℕ) (hi : i < 44) : |σs i| ≤ 6 * q := by
    rw [show σs i = appendFin (fun i : Fin 4 ↦ q * (xBox i).1) y ⟨i, by omega⟩ from
      extendFinZero_lt _ (by omega)]
    by_cases hi4 : i < 4
    · simp only [appendFin_eq_dite, dite_eq_left hi4]
      rw [abs_of_pos (mul_pos hq0 (xBox ⟨i, hi4⟩).pos)]
      nlinarith [(xBox ⟨i, hi4⟩).2.2]
    · simp only [appendFin_eq_dite, dite_eq_right hi4]; exact hy_abs _
  let cVals := compileShrunkVals k σs (shrinkOpSmall a.op)
  let rawAux : List ℝ :=
    (List.ofFn fun j : Fin 40 ↦ 1 + y ⟨j.1, by omega⟩) ++ symConstVals ++ cVals
  obtain ⟨hle46, _, _, hcp⟩ :=
    compileShrunkList_spec hk (shrinkOpSmall a.op) (shrinkOpSmall_wf a.op) 46 le_rfl
  have hmax := op_aux_le_blockAux k a.op
  let M := reduceCqBlockAux k
  let fullAux : List ℝ := rawAux ++ List.replicate (M - rawAux.length) 1
  -- Extract `cVals.length` from `hcp` on a dummy `τ₀` to verify `rawAux.length ≤ M`.
  have hcvals_len : cVals.length = (compileShrunkList k (shrinkOpSmall a.op) 46).2 - 46 := by
    let τ₀ : SymVar → ℝ := fun v ↦ match v with
      | .inp i => 1 + q * (xBox i).1
      | .aux j => if h : j < 40 then 1 + y ⟨j, by omega⟩
      else if h2 : j < 46 then symConstVals[j - 40]'(by rw [symConstVals_length]; omega) else 1
    have hco₀ : ConstsOk τ₀ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hτ₀ (i : ℕ) (hi : i < 44) : τ₀ (shrunkIdxToSym i) = 1 + σs i := by
      simp only [shrunkIdxToSym, σs, extendFinZero_lt _ (by omega : i < 74), appendFin_eq_dite]
      split_ifs with h4
      · simp [τ₀]
      · have hlt : i - 4 < 40 := by omega
        simp [τ₀, hlt]
    exact (hcp σs τ₀ hco₀ hτ₀ hσs_abs hy_sat).1
  have hraw_len : rawAux.length = (compileShrunkList k (shrinkOpSmall a.op) 46).2 := by
    simp only [rawAux, List.length_append, List.length_ofFn, symConstVals_length, hcvals_len]
    omega
  have hfull_len : fullAux.length = M := by
    simp only [fullAux, List.length_append, List.length_replicate, hraw_len]; omega
  let aux : Fin M → ℝ := fun j ↦ fullAux[j.1]'(by omega)
  have hτ_all (σ'' : ℕ → ℝ) (hv : ∀ v < vars, σ'' v = 1 + q * σ v)
      (ha_eq : ∀ j : Fin M, σ'' (base + j.1) = aux j) :
      let τ : SymVar → ℝ := fun v ↦ σ'' (v.resolve a base)
      (∀ s ∈ symOpBlock k a.op, s.Sat τ) ∧ ∀ j : Fin M, inRealBox (aux j) := by
    intro τ
    have haux_get (j : ℕ) (hj : j < rawAux.length) : τ (.aux j) = rawAux[j] := by
      change σ'' (base + j) = _
      rw [ha_eq ⟨j, by omega⟩]
      exact List.getElem_append_left hj
    have hconst_get (m : ℕ) (hm : m < 6) :
        τ (.aux (40 + m)) = symConstVals[m]'(by rw [symConstVals_length]; exact hm) := by
      rw [haux_get (40 + m) (by omega)]
      simp only [rawAux, List.append_assoc]
      rw [List.getElem_append_right (by simp),
        List.getElem_append_left (by rw [symConstVals_length]; simp; omega)]
      congr 1; simp
    have hco : ConstsOk τ :=
      (symConstGadget_sat_of_vals hconst_get (.eqOne symV1) List.mem_cons_self).2
    have hτ_s (i : ℕ) (hi : i < 44) : τ (shrunkIdxToSym i) = 1 + σs i := by
      simp only [shrunkIdxToSym, σs, extendFinZero_lt _ (by omega : i < 74), appendFin_eq_dite]
      by_cases h4 : i < 4
      · simp only [dite_eq_left h4]
        interval_cases i
        · simp [τ, xBox, hv a.x ha.1]
        · simp [τ, xBox, hv a.y ha.2.1]
        · simp [τ, xBox, hv a.z ha.2.2.1]
        · simp [τ, xBox, hv a.w ha.2.2.2]
      · simp only [dite_eq_right h4]
        rw [haux_get (i - 4) (by omega)]
        simp only [rawAux, List.append_assoc]
        rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn]
    have ⟨cs_sat, cs_box⟩ := (hcp σs τ hco hτ_s hσs_abs hy_sat).2 (fun j hj ↦ by
      have hj_raw : 46 + j < rawAux.length := by
        rw [hraw_len]; change j < cVals.length at hj; omega
      rw [haux_get (46 + j) hj_raw]
      simp only [rawAux, List.append_assoc]
      rw [List.getElem_append_right (by rw [List.length_ofFn]; omega),
        List.getElem_append_right (by rw [List.length_ofFn, symConstVals_length]; omega)]
      congr 1; rw [List.length_ofFn, symConstVals_length]; omega)
    refine ⟨fun s hs ↦ ?_, fun j ↦ ?_⟩
    · simp only [symOpBlock, List.mem_append, List.mem_replicate] at hs
      rcases hs with (hc | hr) | ⟨_, rfl⟩
      · exact (symConstGadget_sat_of_vals hconst_get s hc).1
      · exact cs_sat s hr
      · exact hco.1
    · by_cases hj40 : j.1 < 40
      · have hval : aux j = 1 + y ⟨j.1, by omega⟩ := by
          simp only [aux, fullAux, rawAux, List.append_assoc]
          rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn]
        have hyb := abs_le.mp (hy_abs ⟨j.1, by omega⟩)
        rw [hval]; exact ⟨by linarith, by linarith⟩
      by_cases hj46 : j.1 < 46
      · have hval : aux j = symConstVals[j.1 - 40]'(by rw [symConstVals_length]; omega) := by
          rw [← ha_eq j, show base + j.1 = base + (40 + (j.1 - 40)) by omega]
          exact hconst_get (j.1 - 40) (by omega)
        exact symConstVals_inRealBox _ (hval ▸ List.getElem_mem _)
      by_cases hjraw : j.1 < rawAux.length
      · have := cs_box (j.1 - 46) (by rw [hcvals_len, ← hraw_len]; omega)
        rwa [show τ (.aux (46 + (j.1 - 46))) = aux j by
          change σ'' (base + (46 + (j.1 - 46))) = aux j
          rw [show 46 + (j.1 - 46) = j.1 by omega, ha_eq j]] at this
      · have hval : aux j = 1 := by
          simp only [aux, fullAux]
          rw [List.getElem_append_right (by omega), List.getElem_replicate]
        rw [hval]; exact ⟨by norm_num, by norm_num⟩
  let σ_wit : ℕ → ℝ := fun u ↦
    if u < vars then 1 + q * σ u
    else if h : base ≤ u ∧ u < base + M then aux ⟨u - base, by omega⟩ else 1
  have hbox_aux := (hτ_all σ_wit (fun v hv ↦ ite_eq_left hv) (fun j ↦ by
    have hjM : j.1 < M := j.2
    have hn : ¬ base + j.1 < vars := by omega
    have hb : base ≤ base + j.1 ∧ base + j.1 < base + M := by omega
    simp only [σ_wit, ite_eq_right hn, dite_eq_left hb]
    congr 1; exact Fin.ext (by simp))).2
  refine ⟨aux, hbox_aux, fun σ'' hv ha_eq c hc ↦ ?_⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc
  exact SymInv.sat_resolve.mpr ((hτ_all σ'' hv ha_eq).1 s hs)

/-- Unified gap-preservation bounds for `reduceCqToInv k` (`k ≥ 6`, `q = 2^(-k)`): exact factor
`(1266 + k)⁻¹` for both `unsatVal` and `unsatValDeg d`. -/
theorem reduceCqToInv_unsatVal_bounds {k : ℕ} (hk : 6 ≤ k) (φ : ETRCqInstance)
    (hwf : φ.WellFormed) :
    let q : ℝ := (2 : ℝ) ^ (-(k : ℤ))
    let ψ := reduceCqToInv k φ
    (1266 + (k : ℝ))⁻¹ * φ.unsatVal q ≤ ψ.unsatVal ∧
      ψ.unsatVal ≤ φ.unsatVal q ∧
      ∀ d : ℕ, (1266 + (k : ℝ))⁻¹ * φ.unsatValDeg d q ≤ ψ.unsatValDeg d := by
  dsimp only
  set q : ℝ := (2 : ℝ) ^ (-(k : ℤ))
  set ψ := reduceCqToInv k φ
  have hq0 : 0 < q := by positivity
  have hq_small : q ≤ 1 / 64 := by
    calc q ≤ (2 : ℝ) ^ (-6 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 64 := by norm_num
  let B := 1266 + k
  let M := reduceCqBlockAux k
  have hlen_ψ : ψ.constraints.length = B * φ.constraints.length :=
    reduceCqToInv_constraints_length hk φ
  -- Decode inequality: for any `σ''`, `decodeInvAssign q σ''` has `unsat_φ ≤ B * unsat_ψ`.
  have hdecode (σ'' : ℕ → ℝ) :
      IsBoxAssignment (decodeInvAssign q σ'') ∧
      (1 - φ.satFrac q (decodeInvAssign q σ'')) ≤ (B : ℝ) * (1 - ψ.satFrac σ'') := by
    classical
    set dec := decodeInvAssign q σ''
    have hdec_box : IsBoxAssignment dec := fun v ↦ by
      simp only [dec, decodeInvAssign]; split_ifs with h
      · exact h
      · exact ⟨by norm_num, by norm_num⟩
    refine ⟨hdec_box, ?_⟩
    by_cases hemp : φ.constraints.isEmpty
    · have hemp_eq : φ.constraints = [] := List.isEmpty_iff.mp hemp
      have hemp_ψ : ψ.constraints.isEmpty = true := by
        simp [ψ, reduceCqToInv, hemp_eq, reduceCqList]
      simp [ETRCqInstance.satFrac_eq_ite, ETRInvInstance.satFrac_eq_ite, hemp, hemp_ψ]
    · have hne : φ.constraints ≠ [] := fun h ↦ by simp [h] at hemp
      have hm_pos : 0 < φ.constraints.length := List.length_pos_of_ne_nil hne
      have hB_nat : 0 < B := by dsimp only [B]; omega
      have hemp_ψ : ψ.constraints.isEmpty = false := by
        rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff]
        intro h0; have := congrArg List.length h0
        rw [hlen_ψ, List.length_nil] at this
        exact (Nat.mul_pos hB_nat hm_pos).ne' this
      have hcnt : ∀ (as : List CqAtom) (base : ℕ),
          as.length - countList (CqAtom.SatisfiedBy q dec) as ≤
            (reduceCqList k as base).length -
              countList (ETRInvConstraint.SatisfiedBy σ'') (reduceCqList k as base) := by
        intro as; induction as with
        | nil => simp [reduceCqList]
        | cons a as ih =>
          intro base
          set blk := (symOpBlock k a.op).map (SymInv.resolve a base)
          set tl := reduceCqList k as (base + reduceCqBlockAux k)
          have hblk_le := countList_le_length (ETRInvConstraint.SatisfiedBy σ'') blk
          have hrest_le := countList_le_length (ETRInvConstraint.SatisfiedBy σ'') tl
          have has_le := countList_le_length (CqAtom.SatisfiedBy q dec) as
          have hih : as.length - countList (CqAtom.SatisfiedBy q dec) as ≤
              tl.length - countList (ETRInvConstraint.SatisfiedBy σ'') tl :=
            ih (base + reduceCqBlockAux k)
          have hbl : 0 < blk.length := by simp [blk, symOpBlock_length hk a.op]
          simp only [reduceCqList, List.length_append, countList_append, List.length_cons]
          change (as.length + 1) - countList (CqAtom.SatisfiedBy q dec) (a :: as) ≤
            (blk.length + tl.length) -
              (countList (ETRInvConstraint.SatisfiedBy σ'') blk +
                countList (ETRInvConstraint.SatisfiedBy σ'') tl)
          by_cases hfull : countList (ETRInvConstraint.SatisfiedBy σ'') blk = blk.length
          · have ha_sat : a.SatisfiedBy q dec :=
              block_sound hk (countList_eq_length_iff.mp hfull)
            rw [countList_cons_of_pos ha_sat]; omega
          · by_cases ha_sat : a.SatisfiedBy q dec
            · rw [countList_cons_of_pos ha_sat]; omega
            · rw [countList_cons_of_neg ha_sat]; omega
      have hnat := hcnt φ.constraints φ.vars
      simp only [ETRCqInstance.satFrac_eq_ite, hemp, ETRInvInstance.satFrac_eq_ite, hemp_ψ,
        Bool.false_eq_true, ↓reduceIte]
      have hBm : (ψ.constraints.length : ℝ) = (B : ℝ) * (φ.constraints.length : ℝ) := by
        exact_mod_cast hlen_ψ
      have hm_r : (0 : ℝ) < φ.constraints.length := Nat.cast_pos.mpr hm_pos
      have hB_r : (0 : ℝ) < B := by positivity
      have hcast : ((φ.constraints.length : ℝ) - countList (CqAtom.SatisfiedBy q dec)
          φ.constraints) ≤
          (ψ.constraints.length : ℝ) - countList (ETRInvConstraint.SatisfiedBy σ'')
            ψ.constraints := by
        have h1 := countList_le_length (CqAtom.SatisfiedBy q dec) φ.constraints
        have h2 := countList_le_length (ETRInvConstraint.SatisfiedBy σ'') ψ.constraints
        exact_mod_cast hnat
      rw [hBm, show 1 - (countList (CqAtom.SatisfiedBy q dec) φ.constraints : ℝ) /
            φ.constraints.length =
          ((φ.constraints.length : ℝ) - countList (CqAtom.SatisfiedBy q dec) φ.constraints) /
            φ.constraints.length by field_simp,
        show (B : ℝ) * (1 - (countList (ETRInvConstraint.SatisfiedBy σ'') ψ.constraints : ℝ) /
            ((B : ℝ) * φ.constraints.length)) =
          (((B : ℝ) * φ.constraints.length) -
            countList (ETRInvConstraint.SatisfiedBy σ'') ψ.constraints) /
            φ.constraints.length by field_simp]
      rw [← hBm]; exact div_le_div_of_nonneg_right hcast hm_r.le
  have hB_pos : (0 : ℝ) < (1266 + (k : ℝ)) := by positivity
  refine ⟨?_, ?_, fun d ↦ ?_⟩
  · -- `(1266 + k)⁻¹ * UNSAT(φ) ≤ UNSAT(ψ)`
    obtain ⟨σ'', hσ'', hmax⟩ := ψ.exists_satFrac_eq_optSat
    obtain ⟨hdec_box, hineq⟩ := hdecode σ''
    have h1 : φ.unsatVal q ≤ 1 - φ.satFrac q (decodeInvAssign q σ'') := by
      simp only [ETRCqInstance.unsatVal_eq_one_sub]
      linarith [φ.le_optSat_of_isBoxAssignment q hdec_box]
    have h2 : ψ.unsatVal = 1 - ψ.satFrac σ'' := by simp [ETRInvInstance.unsatVal_eq_one_sub, hmax]
    rw [h2, inv_mul_le_iff₀ hB_pos]
    exact h1.trans (by simpa [B, Nat.cast_add] using hineq)
  · -- `UNSAT(ψ) ≤ UNSAT(φ)` (completeness)
    obtain ⟨σ, hσ, hmax⟩ := φ.exists_satFrac_eq_optSat q
    have hblk_ex (idx : Fin φ.constraints.length) :
        ∃ aux : Fin M → ℝ, (∀ j, inRealBox (aux j)) ∧
          (φ.constraints[idx].SatisfiedBy q σ →
            ∀ σ'' : ℕ → ℝ, (∀ v < φ.vars, σ'' v = 1 + q * σ v) →
              (∀ j : Fin M, σ'' (φ.vars + idx.1 * M + j.1) = aux j) →
              ∀ c ∈ (symOpBlock k φ.constraints[idx].op).map
                  (SymInv.resolve φ.constraints[idx] (φ.vars + idx.1 * M)),
                c.SatisfiedBy σ'') := by
      by_cases hs : φ.constraints[idx].SatisfiedBy q σ
      · obtain ⟨aux, hba, hca⟩ := block_complete hk (hwf _ (List.getElem_mem _))
          (Nat.le_add_right _ _) hσ hs
        exact ⟨aux, hba, fun _ ↦ hca⟩
      · exact ⟨fun _ ↦ 1, fun _ ↦ ⟨by norm_num, by norm_num⟩, fun h ↦ absurd h hs⟩
    choose auxFn haux_box haux_sat using hblk_ex
    let mLen := φ.constraints.length
    have hM_pos : 0 < M := by have := blockAux_ge_46 k; dsimp only [M]; omega
    let σ'' : ℕ → ℝ := fun u ↦
      if h1 : u < φ.vars then 1 + q * σ u
      else if h : u < φ.vars + mLen * M then
        let idx : Fin mLen :=
          ⟨(u - φ.vars) / M, (Nat.div_lt_iff_lt_mul hM_pos).mpr (by omega)⟩
        let j : Fin M := ⟨(u - φ.vars) % M, Nat.mod_lt _ hM_pos⟩
        auxFn idx j
      else 1
    have hσ''_box : IsBoxAssignment σ'' := fun u ↦ by
      dsimp only [σ'']; split_ifs with h1 h2
      · have ⟨lo, hi⟩ := hσ u; exact ⟨by nlinarith, by nlinarith⟩
      · exact haux_box _ _
      · exact ⟨by norm_num, by norm_num⟩
    have hsat_ge : φ.satFrac q σ ≤ ψ.satFrac σ'' := by
      by_cases hemp : φ.constraints.isEmpty
      · have h0 : φ.constraints = [] := List.isEmpty_iff.mp hemp
        simp [ETRCqInstance.satFrac_eq_ite, ETRInvInstance.satFrac_eq_ite, ψ, reduceCqToInv, h0,
          reduceCqList]
      · have hne : φ.constraints ≠ [] := fun h ↦ by simp [h] at hemp
        have hm_pos : 0 < mLen := List.length_pos_of_ne_nil hne
        have hB_nat : 0 < B := by dsimp only [B]; omega
        have hemp_ψ : ψ.constraints.isEmpty = false := by
          rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff]
          intro h0; have := congrArg List.length h0
          rw [hlen_ψ, List.length_nil] at this
          exact (Nat.mul_pos hB_nat hm_pos).ne' this
        have hdrop : ∀ r ≤ mLen,
            B * countList (CqAtom.SatisfiedBy q σ) (φ.constraints.drop r) ≤
              countList (ETRInvConstraint.SatisfiedBy σ'')
                (reduceCqList k (φ.constraints.drop r) (φ.vars + r * M)) := by
          intro r hr
          induction hrem : mLen - r generalizing r with
          | zero =>
            have hrm : r = mLen := by omega
            subst hrm; simp [mLen, reduceCqList]
          | succ rem ih =>
            have hr_lt : r < mLen := by omega
            rw [List.drop_eq_getElem_cons hr_lt]
            simp only [reduceCqList, countList_append]
            rw [show φ.vars + r * M + reduceCqBlockAux k = φ.vars + (r + 1) * M by
              dsimp only [M]; ring]
            have hih := ih (r + 1) (by omega) (by omega)
            set a := φ.constraints[r]
            by_cases has : a.SatisfiedBy q σ
            · rw [countList_cons_of_pos has, Nat.mul_add, Nat.mul_one]
              have hfull : countList (ETRInvConstraint.SatisfiedBy σ'')
                  ((symOpBlock k a.op).map (SymInv.resolve a (φ.vars + r * M))) = B := by
                have hlen : ((symOpBlock k a.op).map (SymInv.resolve a (φ.vars + r * M))).length =
                    B := by simp [symOpBlock_length hk a.op, B]
                rw [← hlen, countList_eq_length_iff]
                refine haux_sat ⟨r, hr_lt⟩ has σ'' (fun v hv ↦ dite_eq_left hv) (fun j ↦ ?_)
                have hn : ¬ φ.vars + r * M + j.1 < φ.vars := by omega
                have hlt : φ.vars + r * M + j.1 < φ.vars + mLen * M := by
                  have : (r + 1) * M ≤ mLen * M := Nat.mul_le_mul_right M (by omega)
                  have := j.2; nlinarith
                simp only [σ'', dite_eq_right hn, dite_eq_left hlt]
                have hsub : φ.vars + r * M + j.1 - φ.vars = j.1 + r * M := by omega
                have hdiv : (j.1 + r * M) / M = r := by
                  rw [Nat.add_mul_div_right _ _ hM_pos, Nat.div_eq_of_lt j.2, zero_add]
                have hmod : (j.1 + r * M) % M = j.1 := by
                  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
                congr 1 <;> (ext; simp [hsub, hdiv, hmod])
              rw [hfull]; omega
            · rw [countList_cons_of_neg has]; omega
        have h0 := hdrop 0 (Nat.zero_le _)
        simp only [List.drop_zero, Nat.zero_mul, Nat.add_zero] at h0
        simp only [ETRCqInstance.satFrac_eq_ite, hemp, ETRInvInstance.satFrac_eq_ite, hemp_ψ,
          Bool.false_eq_true, ↓reduceIte, hlen_ψ]
        have hcast : (B : ℝ) * countList (CqAtom.SatisfiedBy q σ) φ.constraints ≤
            countList (ETRInvConstraint.SatisfiedBy σ'') ψ.constraints := by exact_mod_cast h0
        have hB_r : (0 : ℝ) < B := by positivity
        have hm_r : (0 : ℝ) < φ.constraints.length := Nat.cast_pos.mpr hm_pos
        rw [Nat.cast_mul, div_le_div_iff₀ hm_r (mul_pos hB_r hm_r)]
        nlinarith
    simp only [ETRInvInstance.unsatVal_eq_one_sub, ETRCqInstance.unsatVal_eq_one_sub, ← hmax]
    linarith [ψ.le_optSat_of_isBoxAssignment hσ''_box]
  · -- `(1266 + k)⁻¹ * UNSAT_d(φ) ≤ UNSAT_d(ψ)` (Lemma 27)
    classical
    obtain ⟨σ'', ⟨hσ''_box, hσ''_alg⟩, hmin⟩ := ψ.exists_unsatValDeg d
    obtain ⟨hdec_box, hineq⟩ := hdecode σ''
    have hdec_alg : ∀ v : ℕ, decodeInvAssign q σ'' v ∈ algebraicSubfield d := by
      intro v; simp only [decodeInvAssign]; split_ifs
      · have hqinv : q⁻¹ ∈ algebraicSubfield d := by
          rw [show q⁻¹ = ((2 : ℝ) ^ k) by simp [q]]
          exact pow_mem (by exact_mod_cast (algebraicSubfield d).algebraMap_mem (2 : ℚ)) k
        exact (algebraicSubfield d).mul_mem hqinv
          ((algebraicSubfield d).sub_mem (hσ''_alg v) (algebraicSubfield d).one_mem)
      · exact (algebraicSubfield d).one_mem
    have h1 := φ.unsatValDeg_le d q hdec_box hdec_alg
    rw [← hmin, inv_mul_le_iff₀ hB_pos]
    exact h1.trans (by simpa [B, Nat.cast_add] using hineq)

/-- **Lemma 14 (`lem:gapetrinv`, `main.tex` L651–730)**: for every integer `k ≥ 6` and
`q = 2^(-k)`, the polynomial-time algorithm `reduceCqToInv k` maps every well-formed instance `φ`
of `MAX-ETR-C(q)` to a well-formed instance `ψ` of `MAX-ETR-INV` such that
`(1266 + 2k)⁻¹ · UNSAT(φ) ≤ UNSAT(ψ) ≤ UNSAT(φ)`. -/
theorem gap_etr_inv {k : ℕ} (hk : 6 ≤ k) :
    let q : ℝ := (2 : ℝ) ^ (-(k : ℤ))
    ComputableInPolyTime (reduceCqToInv k) encETRCqInstance encETRInvInstance ∧
      ∀ φ : ETRCqInstance, φ.WellFormed →
        (reduceCqToInv k φ).WellFormed ∧
        (1266 + 2 * (k : ℝ))⁻¹ * φ.unsatVal q ≤ (reduceCqToInv k φ).unsatVal ∧
        (reduceCqToInv k φ).unsatVal ≤ φ.unsatVal q := by
  dsimp only
  refine ⟨isPolyTime_reduceCqToInv k, fun φ hwf ↦ ⟨reduceCqToInv_wellFormed hk hwf, ?_⟩⟩
  obtain ⟨hlo, hhi, -⟩ := reduceCqToInv_unsatVal_bounds hk φ hwf
  have hunsat0 : 0 ≤ φ.unsatVal ((2 : ℝ) ^ (-(k : ℤ))) := by
    simp only [ETRCqInstance.unsatVal_eq_one_sub]; linarith [φ.optSat_le_one ((2 : ℝ) ^ (-(k : ℤ)))]
  refine ⟨le_trans ?_ hlo, hhi⟩
  refine mul_le_mul_of_nonneg_right ?_ hunsat0
  exact inv_anti₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])

/-- **Lemma 27 (`main.tex` L1161–1167)**: for `q = 2^(-k)` (`k ≥ 6`), any well-formed instance `φ`
of `MAX-ETR-C(q)`, and `ψ = reduceCqToInv k φ`, both
`(1266 - log₂ q)⁻¹ · UNSAT_d(φ) ≤ UNSAT_d(ψ)` (for every algebraic degree bound `d : ℕ`) and
`(1266 - log₂ q)⁻¹ · UNSAT(φ) ≤ UNSAT(ψ)` hold. -/
theorem gap_etr_inv_deg {k : ℕ} (hk : 6 ≤ k) (φ : ETRCqInstance) (hwf : φ.WellFormed) (d : ℕ) :
    let q : ℝ := (2 : ℝ) ^ (-(k : ℤ))
    let ψ := reduceCqToInv k φ
    (1266 - Real.logb 2 q)⁻¹ * φ.unsatValDeg d q ≤ ψ.unsatValDeg d ∧
      (1266 - Real.logb 2 q)⁻¹ * φ.unsatVal q ≤ ψ.unsatVal := by
  dsimp only
  have hlog : Real.logb 2 ((2 : ℝ) ^ (-(k : ℤ))) = -(k : ℝ) := by
    rw [Real.logb, Real.log_zpow, div_eq_iff (Real.log_pos (by norm_num)).ne']
    push_cast; ring
  obtain ⟨hlo, -, hdeg⟩ := reduceCqToInv_unsatVal_bounds hk φ hwf
  rw [hlog, sub_neg_eq_add]
  exact ⟨hdeg d, hlo⟩


end Papers.arxiv_2605_23517
