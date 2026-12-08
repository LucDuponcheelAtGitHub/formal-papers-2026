module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander W. Kocurek, James Walsh, Yale
   Weiss, "Stalnaker's logical problem of conditionals is unsolvable", arXiv:2608.07387,
   https://arxiv.org/abs/2608.07387v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07387.StandardTranslation
public import Papers.arxiv_2608_07387.ArithmeticModels
public import Papers.arxiv_2608_07387.Prerequisites.Logic.Modal.Conditional.HilbertCQ
public import PaperLib.ModelTheory.Arithmetic.GodelIncompleteness
import PaperLib.ModelTheory.Arithmetic.SyntaxCoding

/-!
# Nonaxiomatizability, Non-Arithmeticality, and Frame Incompleteness

This module formalizes the main theorems and corollaries in Section 3 (`\label{sec:proof}`, lines
797–874) of Kocurek, Walsh, and Weiss, *Stalnaker's logical problem of conditionals is unsolvable*
(`arXiv:2608.07387v1`), under standard Lean axioms:

- **Theorem 1 (`\label{main}`, lines 797–818)**: faithful reduction of true arithmetic to weakly
  Stalnakerian and Stalnakerian validity (`models_nat_iff_mem_logicOf_weaklyStalnakerFrames` and
  `models_nat_iff_mem_logicOf_stalnakerFrames`), plus the guarded open-formula correspondence
  `realize_forall_iff_mem_logicOf_weaklyStalnakerFrames` and explicit refutation of the unguarded
  open-formula translation on `extWrapAroundArithModel` (`openEqSelfFormula`, $x_0 = x_0$).
- **Corollaries 4 and 5 (`\label{cor:wsnonax}`, lines 832–841)**:
  non-recursive-enumerability (`¬ REPred`) of `logicOf weaklyStalnakerFrames` and
  `logicOf stalnakerFrames`.
- **Remark 6 (lines 843–848)**: `logicOf weaklyStalnakerFrames` and `logicOf stalnakerFrames` are
  not arithmetically definable, and non-axiomatizability persists under constant domains,
  universal accessibility, and restriction to the 3-predicate signature
  $\{(1, 0), (3, 0), (3, 1)\}$.
- **Corollary 6 (`\label{cor:frameincomplete}`, lines 853–874)**: frame incompleteness of
  `cqLogic` and of any recursively enumerable strengthening `L` valid on weakly Stalnakerian (or
  universal-accessibility Stalnakerian) frames.
-/

public section

namespace Papers.arxiv_2608_07387

open ConditionalLogic FirstOrder FirstOrder.Language

universe u v

/-! ### 1. Faithful Arithmetic Reduction (Theorem 1) and Open-Formula Boundary -/

private theorem worldSatisfies_of_closed_satisfies {M : SelectionStructure.{u, v}}
    {w : M.frame.World} {φ : CondFormula} (hclosed : ∀ x, φ.occursFree x = false)
    {g : ℕ → M.frame.Domain} (hsat : φ.Satisfies M w g) : φ.WorldSatisfies M w := by
  rw [CondFormula.worldSatisfies_iff]
  intro g'
  exact (CondFormula.satisfies_congr_freeVars (fun x hx ↦ by rw [hclosed x] at hx; cases hx) w).mp
    hsat

private theorem models_nat_iff_mem_logicOf_witness {C : Set SelectionFrame.{u, v}}
    (hWS_sub : C ⊆ weaklyStalnakerFrames.{u, v}) {M₀ : SelectionStructure.{0, 0}}
    (hF₀_ws : M₀.frame.IsWeaklyStalnakerian) (hF₀_C : M₀.frame.ulift.{u, v} ∈ C)
    {w₀ : M₀.frame.World} (hAx₀ : axConj.WorldSatisfies M₀ w₀)
    (α : Language.arithmetic.Sentence) :
    (ℕ ⊨ α) ↔ (.imp axConj (arithSentenceTrans α)) ∈ logicOf C := by
  rw [mem_logicOf_iff]
  constructor
  · intro hN F hFC
    have hF : F.IsWeaklyStalnakerian := (mem_weaklyStalnakerFrames_iff F).mp (hWS_sub hFC)
    rw [F.valid_iff]
    intro I w g
    rw [CondFormula.satisfies_imp]
    intro hAx
    exact (models_nat_iff_satisfies_arithSentenceTrans (M := ⟨F, I⟩) hF
      (worldSatisfies_of_closed_satisfies occursFree_axConj hAx) α g).mp hN
  · intro hval
    have hFval : M₀.frame.Valid (.imp axConj (arithSentenceTrans α)) :=
      (frameValid_ulift_iff.{u, v, 0, 0} M₀.frame _).mp (hval (M₀.frame.ulift.{u, v}) hF₀_C)
    have hsat := (M₀.frame.valid_iff _).mp hFval M₀.interp w₀
      (fun _ ↦ M₀.frame.nonemptyDomain.some)
    rw [CondFormula.satisfies_imp] at hsat
    have hAx₀' : axConj.Satisfies M₀ w₀ (fun _ ↦ M₀.frame.nonemptyDomain.some) :=
      (CondFormula.worldSatisfies_iff M₀ w₀ axConj).mp hAx₀ _
    exact (models_nat_iff_satisfies_arithSentenceTrans hF₀_ws hAx₀ α _).mpr (hsat hAx₀')

/-- **Theorem 1**: For every closed arithmetic sentence
`α : Language.arithmetic.Sentence`, $\mathbb{N} \vDash \alpha$ if and only if
$(\mathrm{AX} \to \alpha^*) \in \mathsf{L}(\mathcal{WS})$. -/
theorem models_nat_iff_mem_logicOf_weaklyStalnakerFrames (α : Language.arithmetic.Sentence) :
    (ℕ ⊨ α) ↔ (.imp axConj (arithSentenceTrans α)) ∈ logicOf weaklyStalnakerFrames.{u, v} :=
  models_nat_iff_mem_logicOf_witness (Set.Subset.rfl)
    isWeaklyStalnakerian_stdArithFrame
    ((mem_weaklyStalnakerFrames_iff _).mpr
      ((isWeaklyStalnakerian_ulift_iff.{u, v, 0, 0} stdArithFrame).mpr
        isWeaklyStalnakerian_stdArithFrame))
    worldSatisfies_stdArithModel_zero_axConj α

/-- **Theorem 1 (Stalnakerian version)**: For every closed arithmetic sentence
`α : Language.arithmetic.Sentence`, $\mathbb{N} \vDash \alpha$ if and only if
$(\mathrm{AX} \to \alpha^*) \in \mathsf{L}(\mathcal{S})$. -/
theorem models_nat_iff_mem_logicOf_stalnakerFrames (α : Language.arithmetic.Sentence) :
    (ℕ ⊨ α) ↔ (.imp axConj (arithSentenceTrans α)) ∈ logicOf stalnakerFrames.{u, v} := by
  rw [← logicOf_weaklyStalnakerFrames_eq_stalnakerFrames]
  exact models_nat_iff_mem_logicOf_weaklyStalnakerFrames α

/-- **Theorem 1 (Guarded Open-Formula Version)**: Relativizing all free variables of an open
arithmetic formula `α` to `NForm` yields an exact equivalence between universal arithmetic truth
$\forall g,\, \mathbb{N}, g \vDash \alpha$ and validity of
$\mathrm{AX} \to \forall_{N} \alpha^*$ in `logicOf weaklyStalnakerFrames.{u, v}`. -/
theorem realize_forall_iff_mem_logicOf_weaklyStalnakerFrames
    (α : Language.arithmetic.Formula ℕ) :
    (∀ g : ℕ → ℕ, α.Realize g) ↔
      (.imp axConj (relativizeFreeVars α (arithFormulaTrans α))) ∈
        logicOf weaklyStalnakerFrames.{u, v} := by
  rw [mem_logicOf_iff]
  constructor
  · intro hall F hF
    have hWS : F.IsWeaklyStalnakerian := (mem_weaklyStalnakerFrames_iff F).mp hF
    rw [F.valid_iff]
    intro I w g
    rw [CondFormula.satisfies_imp]
    intro hAx
    have hW := (forall_realize_iff_worldSatisfies_relativizeFreeVars (M := ⟨F, I⟩) hWS
      (worldSatisfies_of_closed_satisfies occursFree_axConj hAx) α).mp hall
    exact (CondFormula.worldSatisfies_iff ⟨F, I⟩ w _).mp hW g
  · intro hval g
    have hulift : stdArithFrame.ulift.{u, v} ∈ weaklyStalnakerFrames.{u, v} :=
      (mem_weaklyStalnakerFrames_iff _).mpr
        ((isWeaklyStalnakerian_ulift_iff.{u, v, 0, 0} stdArithFrame).mpr
          isWeaklyStalnakerian_stdArithFrame)
    have hFval : stdArithFrame.Valid (.imp axConj (relativizeFreeVars α (arithFormulaTrans α))) :=
      (frameValid_ulift_iff.{u, v, 0, 0} stdArithFrame _).mp
        (hval (stdArithFrame.ulift.{u, v}) hulift)
    have hsat := (stdArithFrame.valid_iff _).mp hFval stdArithModel.interp 0
      (fun _ ↦ stdArithFrame.nonemptyDomain.some)
    rw [CondFormula.satisfies_imp] at hsat
    have hAx₀ : axConj.Satisfies stdArithModel 0 (fun _ ↦ stdArithFrame.nonemptyDomain.some) :=
      (CondFormula.worldSatisfies_iff stdArithModel 0 axConj).mp
        worldSatisfies_stdArithModel_zero_axConj _
    have hW := worldSatisfies_of_closed_satisfies
      (occursFree_relativizeFreeVars_arithFormulaTrans α) (hsat hAx₀)
    exact (forall_realize_iff_worldSatisfies_relativizeFreeVars isWeaklyStalnakerian_stdArithFrame
      worldSatisfies_stdArithModel_zero_axConj α).mpr hW g

/-- **Theorem 1 (Guarded Open-Formula Version, Stalnakerian)**: Stalnakerian counterpart of
`realize_forall_iff_mem_logicOf_weaklyStalnakerFrames`. -/
theorem realize_forall_iff_mem_logicOf_stalnakerFrames
    (α : Language.arithmetic.Formula ℕ) :
    (∀ g : ℕ → ℕ, α.Realize g) ↔
      (.imp axConj (relativizeFreeVars α (arithFormulaTrans α))) ∈
        logicOf stalnakerFrames.{u, v} := by
  rw [← logicOf_weaklyStalnakerFrames_eq_stalnakerFrames]
  exact realize_forall_iff_mem_logicOf_weaklyStalnakerFrames α

/-- The open arithmetic formula `openEqSelfFormula` ($x_0 = x_0$) is true in `ℕ` under every
variable assignment `g : ℕ → ℕ`. -/
theorem forall_realize_openEqSelfFormula : ∀ g : ℕ → ℕ, openEqSelfFormula.Realize g :=
  realize_openEqSelfFormula

/-- Without `NForm`-relativization of free variables, Theorem 1 fails for open formulas even on
constant-domain universal-accessibility Stalnakerian frames: `extWrapAroundArithModel` refutes
`axConj → arithFormulaTrans openEqSelfFormula` at world `0` under the non-standard assignment
`fun _ ↦ none`. -/
theorem not_mem_logicOf_stalnakerFrames_openEqSelfFormula :
    (.imp axConj (arithFormulaTrans openEqSelfFormula)) ∉ logicOf stalnakerFrames.{u, v} := by
  intro hmem
  have hulift : extWrapAroundArithFrame.ulift.{u, v} ∈ stalnakerFrames.{u, v} :=
    (mem_stalnakerFrames_iff _).mpr
      ((isStalnakerian_ulift_iff.{u, v, 0, 0} extWrapAroundArithFrame).mpr
        isStalnakerian_extWrapAroundArithFrame)
  have hFval :
      extWrapAroundArithFrame.Valid (.imp axConj (arithFormulaTrans openEqSelfFormula)) :=
    (frameValid_ulift_iff.{u, v, 0, 0} extWrapAroundArithFrame _).mp
      ((mem_logicOf_iff stalnakerFrames.{u, v} _).mp hmem _ hulift)
  have hsat := (extWrapAroundArithFrame.valid_iff _).mp hFval extWrapAroundArithModel.interp 0
    (fun _ ↦ (none : Option ℕ))
  rw [CondFormula.satisfies_imp] at hsat
  have hAx₀ : axConj.Satisfies extWrapAroundArithModel 0 (fun _ ↦ (none : Option ℕ)) :=
    (CondFormula.worldSatisfies_iff extWrapAroundArithModel 0 axConj).mp
      worldSatisfies_extWrapAroundArithModel_zero_axConj _
  exact not_satisfies_arithFormulaTrans_openEqSelfFormula not_satisfies_NForm_none (hsat hAx₀)

/-- Weakly Stalnakerian counterpart of `not_mem_logicOf_stalnakerFrames_openEqSelfFormula`. -/
theorem not_mem_logicOf_weaklyStalnakerFrames_openEqSelfFormula :
    (.imp axConj (arithFormulaTrans openEqSelfFormula)) ∉
      logicOf weaklyStalnakerFrames.{u, v} := by
  rw [logicOf_weaklyStalnakerFrames_eq_stalnakerFrames]
  exact not_mem_logicOf_stalnakerFrames_openEqSelfFormula

/-! ### 2. Nonaxiomatizability of `L(WS)` and `L(S)` (Corollaries 4 and 5) -/

private theorem not_rePred_of_arith_reduction {L : Set CondFormula}
    (hred : ∀ α : Language.arithmetic.Sentence,
      (ℕ ⊨ α) ↔ (.imp axConj (arithSentenceTrans α)) ∈ L) :
    ¬ REPred (· ∈ L) := by
  intro hRE
  have hCodes : REPred (logicCodes L) := (rePred_mem_iff_rePred_logicCodes L).mp hRE
  have hTrue :
      REPred (fun n ↦ ∃ σ : Language.arithmetic.Sentence,
        FirstOrder.Arithmetic.encodeSentence σ = n ∧ ℕ ⊨ σ) := by
    have hPre : REPred (fun n ↦ logicCodes L (arithCodeToCondCode n)) :=
      hCodes.comp primrec_arithCodeToCondCode.to_comp
    have hSentRE : REPred (fun n ↦ FirstOrder.Arithmetic.IsFormulaCode 0 n) := by
      classical
      have hComp : PrimrecPred (fun n : ℕ ↦ FirstOrder.Arithmetic.IsFormulaCode 0 n) :=
        FirstOrder.Arithmetic.primrecRel_isFormulaCode.comp (Primrec.const 0) Primrec.id
      exact hComp.computablePred.to_re
    have hbind : Partrec fun n : ℕ ↦
        (Part.assert (FirstOrder.Arithmetic.IsFormulaCode 0 n) fun _ ↦ Part.some ()).bind
          fun _ ↦ Part.assert (logicCodes L (arithCodeToCondCode n)) fun _ ↦ Part.some () :=
      Partrec.bind hSentRE (hPre.comp Computable.fst).to₂
    refine hbind.of_eq fun n ↦ Part.ext fun u ↦ ?_
    simp only [Part.mem_bind_iff, Part.mem_assert_iff, Part.mem_some_iff,
      FirstOrder.Arithmetic.isFormulaCode_def]
    constructor
    · rintro ⟨_, ⟨⟨σ, hσ⟩, _⟩, hL, _⟩
      refine ⟨⟨σ, ?_, ?_⟩, trivial⟩
      · exact hσ
      · have henc : FirstOrder.Arithmetic.encodeSentence σ = n := hσ
        rw [← henc, arithCodeToCondCode_encodeSentence, logicCodes_encodeCondFormula_iff] at hL
        exact (hred σ).mpr hL
    · rintro ⟨⟨σ, hσ, hN⟩, _⟩
      refine ⟨(), ⟨⟨σ, hσ⟩, trivial⟩, ?_, trivial⟩
      rw [← hσ, arithCodeToCondCode_encodeSentence, logicCodes_encodeCondFormula_iff]
      exact (hred σ).mp hN
  exact FirstOrder.Arithmetic.not_rePred_trueArithmetic_codes hTrue

/-- **Corollary 4**: The logic $\mathsf{L}(\mathcal{WS})$ of weakly
Stalnakerian selection frames is not recursively enumerable (hence not recursively
axiomatizable). -/
theorem not_rePred_logicOf_weaklyStalnakerFrames :
    ¬ REPred (· ∈ logicOf weaklyStalnakerFrames.{u, v}) :=
  not_rePred_of_arith_reduction models_nat_iff_mem_logicOf_weaklyStalnakerFrames

/-- Code-level form of Corollary 4: `logicCodes (logicOf weaklyStalnakerFrames.{u, v})` is not
recursively enumerable. -/
theorem not_rePred_logicCodes_weaklyStalnakerFrames :
    ¬ REPred (logicCodes (logicOf weaklyStalnakerFrames.{u, v})) :=
  fun h ↦ not_rePred_logicOf_weaklyStalnakerFrames
    ((rePred_mem_iff_rePred_logicCodes _).mpr h)

/-- **Corollary 5**: The logic $\mathsf{L}(\mathcal{S})$ of Stalnakerian
selection frames is not recursively enumerable (hence not recursively axiomatizable). -/
theorem not_rePred_logicOf_stalnakerFrames :
    ¬ REPred (· ∈ logicOf stalnakerFrames.{u, v}) := by
  rw [← logicOf_weaklyStalnakerFrames_eq_stalnakerFrames]
  exact not_rePred_logicOf_weaklyStalnakerFrames

/-- Code-level form of Corollary 5: `logicCodes (logicOf stalnakerFrames.{u, v})` is not
recursively enumerable. -/
theorem not_rePred_logicCodes_stalnakerFrames :
    ¬ REPred (logicCodes (logicOf stalnakerFrames.{u, v})) :=
  fun h ↦ not_rePred_logicOf_stalnakerFrames
    ((rePred_mem_iff_rePred_logicCodes _).mpr h)

/-! ### 3. Non-Arithmeticality, Constant Domains, and 3-Predicate Fragment (Remark 6) -/

private theorem not_exists_arithFormula_logicCodes_of_reduction {L : Set CondFormula}
    (hred : ∀ α : Language.arithmetic.Sentence,
      (ℕ ⊨ α) ↔ (.imp axConj (arithSentenceTrans α)) ∈ L) :
    ¬ ∃ τ : Language.arithmetic.BoundedFormula Empty 1,
      ∀ m : ℕ, τ.Realize Empty.elim ![m] ↔ logicCodes L m := by
  rintro ⟨τ, hτ⟩
  obtain ⟨φGraph, _, hGraph⟩ :=
    FirstOrder.Arithmetic.exists_isOrderSigma1_graph_of_primrec primrec_arithCodeToCondCode
  let τTruth : Language.arithmetic.BoundedFormula Empty 1 :=
    ∃' (φGraph.substBound ![&0, &1] ⊓ τ.substBound ![&1])
  refine FirstOrder.Arithmetic.not_exists_truth_formula ⟨τTruth, fun σ ↦ ?_⟩
  have h1 : ∀ m : ℕ,
      (fun i : Fin 2 ↦
        (![(&0 : Language.arithmetic.Term (Empty ⊕ Fin 2)), &1] i).realize
          (Sum.elim Empty.elim (Fin.snoc ![FirstOrder.Arithmetic.encodeSentence σ] m))) =
        ![FirstOrder.Arithmetic.encodeSentence σ, m] := fun m ↦ by
    ext i; fin_cases i <;> rfl
  have h2 : ∀ m : ℕ,
      (fun i : Fin 1 ↦
        (![(&1 : Language.arithmetic.Term (Empty ⊕ Fin 2))] i).realize
          (Sum.elim Empty.elim (Fin.snoc ![FirstOrder.Arithmetic.encodeSentence σ] m))) =
        ![m] := fun m ↦ by
    ext i; fin_cases i; rfl
  simp only [τTruth, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_substBound]
  constructor
  · rintro ⟨m, hm, hL⟩
    rw [h1 m, hGraph] at hm
    rw [h2 m, hτ] at hL
    rw [← hm, arithCodeToCondCode_encodeSentence, logicCodes_encodeCondFormula_iff] at hL
    exact (hred σ).mpr hL
  · intro hN
    refine ⟨arithCodeToCondCode (FirstOrder.Arithmetic.encodeSentence σ), ?_, ?_⟩
    · rw [h1, hGraph]
    · rw [h2, hτ, arithCodeToCondCode_encodeSentence, logicCodes_encodeCondFormula_iff]
      exact (hred σ).mp hN

/-- **Remark 6 (Non-arithmeticality)**: No unary first-order arithmetic formula defines the Gödel
codes of `logicOf weaklyStalnakerFrames.{u, v}`. -/
theorem not_exists_arithFormula_logicCodes_weaklyStalnakerFrames :
    ¬ ∃ τ : Language.arithmetic.BoundedFormula Empty 1,
      ∀ m : ℕ, τ.Realize Empty.elim ![m] ↔
        logicCodes (logicOf weaklyStalnakerFrames.{u, v}) m :=
  not_exists_arithFormula_logicCodes_of_reduction
    models_nat_iff_mem_logicOf_weaklyStalnakerFrames

/-- **Remark 6 (Non-arithmeticality, Stalnakerian)**: No unary first-order arithmetic formula
defines the Gödel codes of `logicOf stalnakerFrames.{u, v}`. -/
theorem not_exists_arithFormula_logicCodes_stalnakerFrames :
    ¬ ∃ τ : Language.arithmetic.BoundedFormula Empty 1,
      ∀ m : ℕ, τ.Realize Empty.elim ![m] ↔ logicCodes (logicOf stalnakerFrames.{u, v}) m := by
  rw [← logicOf_weaklyStalnakerFrames_eq_stalnakerFrames]
  exact not_exists_arithFormula_logicCodes_weaklyStalnakerFrames

/-- Class of constant-domain weakly Stalnakerian selection frames at universe levels `u, v`. -/
def constDomainWeaklyStalnakerFrames : Set SelectionFrame.{u, v} :=
  {F | F.IsWeaklyStalnakerian ∧ F.IsConstantDomain}

theorem constDomainWeaklyStalnakerFrames_def :
    constDomainWeaklyStalnakerFrames.{u, v} =
      {F | F.IsWeaklyStalnakerian ∧ F.IsConstantDomain} := by rfl

@[simp] theorem mem_constDomainWeaklyStalnakerFrames_iff (F : SelectionFrame.{u, v}) :
    F ∈ constDomainWeaklyStalnakerFrames.{u, v} ↔
      F.IsWeaklyStalnakerian ∧ F.IsConstantDomain := by rfl

/-- Class of constant-domain Stalnakerian selection frames at universe levels `u, v`. -/
def constDomainStalnakerFrames : Set SelectionFrame.{u, v} :=
  {F | F.IsStalnakerian ∧ F.IsConstantDomain}

theorem constDomainStalnakerFrames_def :
    constDomainStalnakerFrames.{u, v} = {F | F.IsStalnakerian ∧ F.IsConstantDomain} := by rfl

@[simp] theorem mem_constDomainStalnakerFrames_iff (F : SelectionFrame.{u, v}) :
    F ∈ constDomainStalnakerFrames.{u, v} ↔ F.IsStalnakerian ∧ F.IsConstantDomain := by rfl

/-- Class of universal-accessibility weakly Stalnakerian frames at universe levels `u, v`. -/
def univAccWeaklyStalnakerFrames : Set SelectionFrame.{u, v} :=
  {F | F.IsWeaklyStalnakerian ∧ F.IsUniversalAcc}

theorem univAccWeaklyStalnakerFrames_def :
    univAccWeaklyStalnakerFrames.{u, v} = {F | F.IsWeaklyStalnakerian ∧ F.IsUniversalAcc} := by
  rfl

@[simp] theorem mem_univAccWeaklyStalnakerFrames_iff (F : SelectionFrame.{u, v}) :
    F ∈ univAccWeaklyStalnakerFrames.{u, v} ↔ F.IsWeaklyStalnakerian ∧ F.IsUniversalAcc := by rfl

/-- Class of universal-accessibility Stalnakerian frames at universe levels `u, v`. -/
def univAccStalnakerFrames : Set SelectionFrame.{u, v} :=
  {F | F.IsStalnakerian ∧ F.IsUniversalAcc}

theorem univAccStalnakerFrames_def :
    univAccStalnakerFrames.{u, v} = {F | F.IsStalnakerian ∧ F.IsUniversalAcc} := by rfl

@[simp] theorem mem_univAccStalnakerFrames_iff (F : SelectionFrame.{u, v}) :
    F ∈ univAccStalnakerFrames.{u, v} ↔ F.IsStalnakerian ∧ F.IsUniversalAcc := by rfl

/-- Class of universal-accessibility, constant-domain Stalnakerian frames at universe levels
`u, v`. -/
def univAccConstDomainStalnakerFrames : Set SelectionFrame.{u, v} :=
  {F | F.IsStalnakerian ∧ F.IsUniversalAcc ∧ F.IsConstantDomain}

theorem univAccConstDomainStalnakerFrames_def :
    univAccConstDomainStalnakerFrames.{u, v} =
      {F | F.IsStalnakerian ∧ F.IsUniversalAcc ∧ F.IsConstantDomain} := by rfl

@[simp] theorem mem_univAccConstDomainStalnakerFrames_iff (F : SelectionFrame.{u, v}) :
    F ∈ univAccConstDomainStalnakerFrames.{u, v} ↔
      F.IsStalnakerian ∧ F.IsUniversalAcc ∧ F.IsConstantDomain := by rfl

private lemma isConstantDomain_ulift_iff.{a', b', a, b} (F : SelectionFrame.{a, b}) :
    (F.ulift.{a', b'}).IsConstantDomain ↔ F.IsConstantDomain := by
  simp only [SelectionFrame.isConstantDomain_iff]
  constructor
  · intro h w; ext d
    exact ⟨fun _ ↦ Set.mem_univ d,
      fun _ ↦ Set.mem_preimage.mp ((h (ULift.up.{a'} w)).symm ▸ Set.mem_univ (ULift.up.{b'} d))⟩
  · intro h w; ext d
    exact ⟨fun _ ↦ Set.mem_univ d,
      fun _ ↦ Set.mem_preimage.mpr ((h w.down).symm ▸ Set.mem_univ d.down)⟩

private lemma isUniversalAcc_ulift_iff.{a', b', a, b} (F : SelectionFrame.{a, b}) :
    (F.ulift.{a', b'}).IsUniversalAcc ↔ F.IsUniversalAcc := by
  simp only [SelectionFrame.isUniversalAcc_iff]
  exact ⟨fun h w v ↦ h (ULift.up w) (ULift.up v), fun h ⟨w⟩ ⟨v⟩ ↦ h w v⟩

/-- Constant-domain weakly Stalnakerian reduction of true arithmetic. -/
theorem models_nat_iff_mem_logicOf_constDomainWeaklyStalnakerFrames
    (α : Language.arithmetic.Sentence) :
    (ℕ ⊨ α) ↔
      (.imp axConj (arithSentenceTrans α)) ∈ logicOf constDomainWeaklyStalnakerFrames.{u, v} :=
  models_nat_iff_mem_logicOf_witness
    (fun F h ↦ (mem_weaklyStalnakerFrames_iff F).mpr
      ((mem_constDomainWeaklyStalnakerFrames_iff F).mp h).1)
    isWeaklyStalnakerian_stdArithFrame
    ((mem_constDomainWeaklyStalnakerFrames_iff _).mpr
      ⟨(isWeaklyStalnakerian_ulift_iff.{u, v, 0, 0} stdArithFrame).mpr
          isWeaklyStalnakerian_stdArithFrame,
        (isConstantDomain_ulift_iff.{u, v, 0, 0} stdArithFrame).mpr
          isConstantDomain_stdArithFrame⟩)
    worldSatisfies_stdArithModel_zero_axConj α

/-- Constant-domain Stalnakerian reduction of true arithmetic (witnessed by
`wrapAroundArithModel`). -/
theorem models_nat_iff_mem_logicOf_constDomainStalnakerFrames
    (α : Language.arithmetic.Sentence) :
    (ℕ ⊨ α) ↔
      (.imp axConj (arithSentenceTrans α)) ∈ logicOf constDomainStalnakerFrames.{u, v} :=
  models_nat_iff_mem_logicOf_witness
    (fun F h ↦ (mem_weaklyStalnakerFrames_iff F).mpr
      (isWeaklyStalnakerian_of_isStalnakerian ((mem_constDomainStalnakerFrames_iff F).mp h).1))
    isWeaklyStalnakerian_wrapAroundArithFrame
    ((mem_constDomainStalnakerFrames_iff _).mpr
      ⟨(isStalnakerian_ulift_iff.{u, v, 0, 0} wrapAroundArithFrame).mpr
          isStalnakerian_wrapAroundArithFrame,
        (isConstantDomain_ulift_iff.{u, v, 0, 0} wrapAroundArithFrame).mpr
          isConstantDomain_wrapAroundArithFrame⟩)
    worldSatisfies_wrapAroundArithModel_zero_axConj α

/-- Universal-accessibility constant-domain Stalnakerian reduction of true arithmetic (witnessed
by `wrapAroundArithModel`). -/
theorem models_nat_iff_mem_logicOf_univAccConstDomainStalnakerFrames
    (α : Language.arithmetic.Sentence) :
    (ℕ ⊨ α) ↔
      (.imp axConj (arithSentenceTrans α)) ∈
        logicOf univAccConstDomainStalnakerFrames.{u, v} :=
  models_nat_iff_mem_logicOf_witness
    (fun F h ↦ (mem_weaklyStalnakerFrames_iff F).mpr
      (isWeaklyStalnakerian_of_isStalnakerian
        ((mem_univAccConstDomainStalnakerFrames_iff F).mp h).1))
    isWeaklyStalnakerian_wrapAroundArithFrame
    ((mem_univAccConstDomainStalnakerFrames_iff _).mpr
      ⟨(isStalnakerian_ulift_iff.{u, v, 0, 0} wrapAroundArithFrame).mpr
          isStalnakerian_wrapAroundArithFrame,
        (isUniversalAcc_ulift_iff.{u, v, 0, 0} wrapAroundArithFrame).mpr
          isUniversalAcc_wrapAroundArithFrame,
        (isConstantDomain_ulift_iff.{u, v, 0, 0} wrapAroundArithFrame).mpr
          isConstantDomain_wrapAroundArithFrame⟩)
    worldSatisfies_wrapAroundArithModel_zero_axConj α

/-- Universal-accessibility weakly Stalnakerian reduction of true arithmetic (witnessed by
`stdArithModel`). -/
theorem models_nat_iff_mem_logicOf_univAccWeaklyStalnakerFrames
    (α : Language.arithmetic.Sentence) :
    (ℕ ⊨ α) ↔
      (.imp axConj (arithSentenceTrans α)) ∈ logicOf univAccWeaklyStalnakerFrames.{u, v} :=
  models_nat_iff_mem_logicOf_witness
    (fun F h ↦ (mem_weaklyStalnakerFrames_iff F).mpr
      ((mem_univAccWeaklyStalnakerFrames_iff F).mp h).1)
    isWeaklyStalnakerian_stdArithFrame
    ((mem_univAccWeaklyStalnakerFrames_iff _).mpr
      ⟨(isWeaklyStalnakerian_ulift_iff.{u, v, 0, 0} stdArithFrame).mpr
          isWeaklyStalnakerian_stdArithFrame,
        (isUniversalAcc_ulift_iff.{u, v, 0, 0} stdArithFrame).mpr isUniversalAcc_stdArithFrame⟩)
    worldSatisfies_stdArithModel_zero_axConj α

/-- Universal-accessibility Stalnakerian reduction of true arithmetic (witnessed by
`wrapAroundArithModel`). -/
theorem models_nat_iff_mem_logicOf_univAccStalnakerFrames
    (α : Language.arithmetic.Sentence) :
    (ℕ ⊨ α) ↔
      (.imp axConj (arithSentenceTrans α)) ∈ logicOf univAccStalnakerFrames.{u, v} :=
  models_nat_iff_mem_logicOf_witness
    (fun F h ↦ (mem_weaklyStalnakerFrames_iff F).mpr
      (isWeaklyStalnakerian_of_isStalnakerian ((mem_univAccStalnakerFrames_iff F).mp h).1))
    isWeaklyStalnakerian_wrapAroundArithFrame
    ((mem_univAccStalnakerFrames_iff _).mpr
      ⟨(isStalnakerian_ulift_iff.{u, v, 0, 0} wrapAroundArithFrame).mpr
          isStalnakerian_wrapAroundArithFrame,
        (isUniversalAcc_ulift_iff.{u, v, 0, 0} wrapAroundArithFrame).mpr
          isUniversalAcc_wrapAroundArithFrame⟩)
    worldSatisfies_wrapAroundArithModel_zero_axConj α

/-- Constant-domain weakly Stalnakerian logic is not recursively enumerable. -/
theorem not_rePred_logicOf_constDomainWeaklyStalnakerFrames :
    ¬ REPred (· ∈ logicOf constDomainWeaklyStalnakerFrames.{u, v}) :=
  not_rePred_of_arith_reduction models_nat_iff_mem_logicOf_constDomainWeaklyStalnakerFrames

/-- Constant-domain Stalnakerian logic is not recursively enumerable. -/
theorem not_rePred_logicOf_constDomainStalnakerFrames :
    ¬ REPred (· ∈ logicOf constDomainStalnakerFrames.{u, v}) :=
  not_rePred_of_arith_reduction models_nat_iff_mem_logicOf_constDomainStalnakerFrames

/-- Universal-accessibility weakly Stalnakerian logic is not recursively enumerable. -/
theorem not_rePred_logicOf_univAccWeaklyStalnakerFrames :
    ¬ REPred (· ∈ logicOf univAccWeaklyStalnakerFrames.{u, v}) :=
  not_rePred_of_arith_reduction models_nat_iff_mem_logicOf_univAccWeaklyStalnakerFrames

/-- Universal-accessibility Stalnakerian logic is not recursively enumerable. -/
theorem not_rePred_logicOf_univAccStalnakerFrames :
    ¬ REPred (· ∈ logicOf univAccStalnakerFrames.{u, v}) :=
  not_rePred_of_arith_reduction models_nat_iff_mem_logicOf_univAccStalnakerFrames

/-- Universal-accessibility, constant-domain Stalnakerian logic is not recursively enumerable. -/
theorem not_rePred_logicOf_univAccConstDomainStalnakerFrames :
    ¬ REPred (· ∈ logicOf univAccConstDomainStalnakerFrames.{u, v}) :=
  not_rePred_of_arith_reduction models_nat_iff_mem_logicOf_univAccConstDomainStalnakerFrames

/-- The 3-predicate signature `{(1, 0), (3, 0), (3, 1)}` used in the arithmetic encoding (`F^1`,
`A^3`, `M^3`). -/
def arithPredSignature : Set (ℕ × ℕ) := {(1, 0), (3, 0), (3, 1)}

theorem arithPredSignature_def :
    arithPredSignature = {(1, 0), (3, 0), (3, 1)} := by rfl

/-- The 3-predicate fragment of a conditional logic `L`, consisting of formulas in `L` that use
only predicates in `arithPredSignature`. -/
def threePredFragment (L : Set CondFormula) : Set CondFormula :=
  {φ ∈ L | φ.UsesOnlyPreds arithPredSignature}

theorem threePredFragment_def (L : Set CondFormula) :
    threePredFragment L = {φ ∈ L | φ.UsesOnlyPreds arithPredSignature} := by rfl

@[simp] theorem mem_threePredFragment_iff {L : Set CondFormula} {φ : CondFormula} :
    φ ∈ threePredFragment L ↔ φ ∈ L ∧ φ.UsesOnlyPreds arithPredSignature := by rfl

/-- Every translated implication `axConj → arithSentenceTrans α` belongs to the 3-predicate
signature `arithPredSignature`. -/
theorem usesOnlyPreds_imp_axConj_arithSentenceTrans (α : Language.arithmetic.Sentence) :
    (CondFormula.imp axConj (arithSentenceTrans α)).UsesOnlyPreds arithPredSignature := by
  rw [arithPredSignature_def]
  exact (CondFormula.usesOnlyPreds_imp _ _ _).mpr
    ⟨axConj_usesOnlyPreds_arith, usesOnlyPreds_arithSentenceTrans α⟩

/-- The 3-predicate fragment of `logicOf weaklyStalnakerFrames.{u, v}` is already non-RE. -/
theorem not_rePred_threePred_logicOf_weaklyStalnakerFrames :
    ¬ REPred (· ∈ threePredFragment (logicOf weaklyStalnakerFrames.{u, v})) :=
  not_rePred_of_arith_reduction fun α ↦
    ⟨fun hN ↦ (mem_threePredFragment_iff).mpr
        ⟨(models_nat_iff_mem_logicOf_weaklyStalnakerFrames α).mp hN,
          usesOnlyPreds_imp_axConj_arithSentenceTrans α⟩,
      fun hmem ↦ (models_nat_iff_mem_logicOf_weaklyStalnakerFrames α).mpr
        ((mem_threePredFragment_iff.mp hmem).1)⟩

/-- The 3-predicate fragment of `logicOf stalnakerFrames.{u, v}` is already non-RE. -/
theorem not_rePred_threePred_logicOf_stalnakerFrames :
    ¬ REPred (· ∈ threePredFragment (logicOf stalnakerFrames.{u, v})) := by
  rw [← logicOf_weaklyStalnakerFrames_eq_stalnakerFrames]
  exact not_rePred_threePred_logicOf_weaklyStalnakerFrames

/-! ### 4. Frame Incompleteness of `CQ` and Its Extensions (Corollary 6) -/

/-- **Corollary 6**: The Hilbert calculus `cqLogic` is frame
incomplete (at every universe pair `u, v`). -/
theorem isFrameIncomplete_cqLogic : IsFrameIncomplete.{u, v} cqLogic :=
  isFrameIncomplete_cqLogic_of_not_rePred not_rePred_logicOf_weaklyStalnakerFrames

/-- **Strengthenings Valid on Weakly Stalnakerian Frames (lines 866–873)**: No recursively
enumerable logic `L` can equal `logicOf weaklyStalnakerFrames.{u, v}`. -/
theorem ne_logicOf_weaklyStalnakerFrames_of_rePred {L : Set CondFormula} (hRE : REPred (· ∈ L)) :
    L ≠ logicOf weaklyStalnakerFrames.{u, v} :=
  fun heq ↦ not_rePred_logicOf_weaklyStalnakerFrames (heq ▸ hRE)

/-- Any logic sandwiched between `logicOf weaklyStalnakerFrames.{u, v}` and
`logicOf univAccConstDomainStalnakerFrames.{u, v}` faithfully interprets true arithmetic and is
therefore not recursively enumerable. -/
theorem not_rePred_of_subset_between_weaklyStalnaker_and_univAcc {L : Set CondFormula}
    (hLower : logicOf weaklyStalnakerFrames.{u, v} ⊆ L)
    (hUpper : L ⊆ logicOf univAccConstDomainStalnakerFrames.{u, v}) :
    ¬ REPred (· ∈ L) :=
  not_rePred_of_arith_reduction fun α ↦
    ⟨fun hN ↦ hLower ((models_nat_iff_mem_logicOf_weaklyStalnakerFrames α).mp hN),
      fun hL ↦ (models_nat_iff_mem_logicOf_univAccConstDomainStalnakerFrames α).mpr (hUpper hL)⟩

/-- Any recursively enumerable extension `L` of `cqLogic` contained in
`logicOf weaklyStalnakerFrames.{u, v}` (for instance `CQ + ¬DS`) is frame incomplete. -/
theorem isFrameIncomplete_of_cqLogic_subset_of_subset_weaklyStalnaker {L : Set CondFormula}
    (hRE : REPred (· ∈ L)) (hCQ : cqLogic ⊆ L)
    (hWS : L ⊆ logicOf weaklyStalnakerFrames.{u, v}) :
    IsFrameIncomplete.{u, v} L := by
  refine isFrameIncomplete_of_rePred_of_validSet_iff_isWeaklyStalnakerian hRE (fun F ↦ ?_)
    not_rePred_logicOf_weaklyStalnakerFrames
  refine ⟨fun hVF ↦ (validSet_cqLogic_iff_isWeaklyStalnakerian F).mp
      ((F.validSet_iff _).2 fun φ hφ ↦ (F.validSet_iff _).1 hVF φ (hCQ hφ)),
    fun hFWS ↦ (F.validSet_iff _).2 fun φ hφL ↦ (mem_logicOf_iff _ φ).mp (hWS hφL) F
      ((mem_weaklyStalnakerFrames_iff F).mpr hFWS)⟩

/-- **Outer-Modality Strengthening Remark (lines 871–873)**: Any recursively enumerable logic `L`
contained in `logicOf univAccConstDomainStalnakerFrames.{u, v}` whose valid frames are all weakly
Stalnakerian is frame incomplete; in particular, strengthening the outer modality of `CQ` cannot
restore axiomatizability or frame completeness. -/
theorem isFrameIncomplete_of_rePred_of_univAcc_sound {L : Set CondFormula}
    (hRE : REPred (· ∈ L)) (hSub : L ⊆ logicOf univAccConstDomainStalnakerFrames.{u, v})
    (hSound : ∀ F : SelectionFrame.{u, v}, F.ValidSet L → F.IsWeaklyStalnakerian) :
    IsFrameIncomplete.{u, v} L := by
  rw [isFrameIncomplete_iff, isFrameComplete_iff]
  rintro ⟨C, hLC⟩
  have hC_sub : C ⊆ weaklyStalnakerFrames.{u, v} := fun F hFC ↦
    (mem_weaklyStalnakerFrames_iff F).mpr
      (hSound F ((F.validSet_iff L).2 fun φ hφ ↦ (mem_logicOf_iff C φ).1 (hLC ▸ hφ) F hFC))
  have hLower : logicOf weaklyStalnakerFrames.{u, v} ⊆ L := by
    intro φ hφ
    rw [hLC, mem_logicOf_iff]
    exact fun F hFC ↦ (mem_logicOf_iff _ φ).1 hφ F (hC_sub hFC)
  exact not_rePred_of_subset_between_weaklyStalnaker_and_univAcc hLower hSub hRE

/-- Universal-accessibility specialization of `isFrameIncomplete_of_rePred_of_univAcc_sound`: any
recursively enumerable extension `L` of `cqLogic` contained in
`logicOf univAccWeaklyStalnakerFrames.{u, v}` (for example strengthening the outer modality on
weakly Stalnakerian frames) is frame incomplete. -/
theorem isFrameIncomplete_of_cqLogic_subset_of_subset_univAccWeaklyStalnaker {L : Set CondFormula}
    (hRE : REPred (· ∈ L)) (hCQ : cqLogic ⊆ L)
    (hSub : L ⊆ logicOf univAccWeaklyStalnakerFrames.{u, v}) :
    IsFrameIncomplete.{u, v} L :=
  isFrameIncomplete_of_rePred_of_univAcc_sound hRE
    (fun φ hφ ↦ (mem_logicOf_iff _ φ).2 fun F hF ↦
      (mem_logicOf_iff _ φ).1 (hSub hφ) F
        ((mem_univAccWeaklyStalnakerFrames_iff F).2
          ⟨isWeaklyStalnakerian_of_isStalnakerian
              ((mem_univAccConstDomainStalnakerFrames_iff F).1 hF).1,
            ((mem_univAccConstDomainStalnakerFrames_iff F).1 hF).2.1⟩))
    fun F hVF ↦ (validSet_cqLogic_iff_isWeaklyStalnakerian F).mp
      ((F.validSet_iff _).2 fun φ hφ ↦ (F.validSet_iff _).1 hVF φ (hCQ hφ))

/-- Stalnakerian/universal-accessibility specialization of
`isFrameIncomplete_of_rePred_of_univAcc_sound`: any recursively enumerable logic `L` between
`cqLogic` and `logicOf univAccStalnakerFrames.{u, v}` is frame incomplete. -/
theorem isFrameIncomplete_of_cqLogic_subset_of_subset_univAccStalnaker {L : Set CondFormula}
    (hRE : REPred (· ∈ L)) (hCQ : cqLogic ⊆ L)
    (hSub : L ⊆ logicOf univAccStalnakerFrames.{u, v}) :
    IsFrameIncomplete.{u, v} L :=
  isFrameIncomplete_of_rePred_of_univAcc_sound hRE
    (fun φ hφ ↦ (mem_logicOf_iff _ φ).2 fun F hF ↦
      (mem_logicOf_iff _ φ).1 (hSub hφ) F
        ((mem_univAccStalnakerFrames_iff F).2
          ⟨((mem_univAccConstDomainStalnakerFrames_iff F).1 hF).1,
            ((mem_univAccConstDomainStalnakerFrames_iff F).1 hF).2.1⟩))
    fun F hVF ↦ (validSet_cqLogic_iff_isWeaklyStalnakerian F).mp
      ((F.validSet_iff _).2 fun φ hφ ↦ (F.validSet_iff _).1 hVF φ (hCQ hφ))

end Papers.arxiv_2608_07387
