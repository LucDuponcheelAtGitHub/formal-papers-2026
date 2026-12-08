module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander W. Kocurek, James Walsh, Yale
   Weiss, "Incompleteness in Quantified Conditional Logic", arXiv:2602.04073 (v1),
   https://arxiv.org/abs/2602.04073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04073.Syntax
public import Papers.arxiv_2602_04073.Prerequisites.Logic.Modal.Conditional.Defs
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Equiv.Defs

/-!
# Selection Function Semantics

Formalizes Section 2.1 of Kocurek, Walsh, and Weiss (`arXiv:2602.04073v1`), covering full set
selection function frames and models (reusing `ConditionalLogic.SelectionFrame` and
`ConditionalLogic.SelectionStructure`), domain constraints, Stalnakerian and weakly Stalnakerian
selection conditions, variable assignments, satisfaction, coincidence, capture-avoiding
substitution, frame validity, and the canonical equivalence with `ConditionalLogic.CondFormula`
and `ConditionalLogic.IsFrameIncomplete` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_04073.SelectionFrame.selReach`,
  `Papers.arxiv_2602_04073.SelectionFrame.IsLocallyNonDecreasing`,
  `Papers.arxiv_2602_04073.SelectionFrame.IsLocallyNonIncreasing`,
  `Papers.arxiv_2602_04073.SelectionFrame.IsLocallyConstant`,
  `Papers.arxiv_2602_04073.SelectionFrame.IsSelNonDecreasing`,
  `Papers.arxiv_2602_04073.SelectionFrame.IsSelNonIncreasing`,
  `Papers.arxiv_2602_04073.SelectionFrame.IsSelLocallyConstant`: selection-reachability and
  domain constraints on `ConditionalLogic.SelectionFrame`.
* `Papers.arxiv_2602_04073.SelectionFrame.RationalMonotonicity`,
  `Papers.arxiv_2602_04073.remark2SelectionFrame`,
  `Papers.arxiv_2602_04073.remark2SelectionFrame_weaklyStalnakerian_not_stalnakerian`,
  `Papers.arxiv_2602_04073.exists_isLocallyConstant_not_isConstantDomain`: selection frame
  conditions, Rational Monotonicity, and Remark counterexamples.
* `Papers.arxiv_2602_04073.SelectionModel.truthSet`,
  `Papers.arxiv_2602_04073.SelectionModel.Satisfies`,
  `Papers.arxiv_2602_04073.SelectionModel.SatisfiesAtWorld`,
  `Papers.arxiv_2602_04073.SelectionModel.ValidInModel`,
  `Papers.arxiv_2602_04073.SelectionModel.ValidSetInModel`,
  `Papers.arxiv_2602_04073.SelectionFrame.ValidOnFrame`,
  `Papers.arxiv_2602_04073.SelectionFrame.ValidSetOnFrame`,
  `Papers.arxiv_2602_04073.ValidInClass`,
  `Papers.arxiv_2602_04073.logicOfClass`,
  `Papers.arxiv_2602_04073.IsSelectionFrameIncomplete`: semantic truth, validity, coincidence,
  capture-avoiding substitution, and frame incompleteness.
* `Papers.arxiv_2602_04073.formulaBaseToCondFormula`,
  `Papers.arxiv_2602_04073.condFormulaToFormulaBase`,
  `Papers.arxiv_2602_04073.formulaBaseEquivCondFormula`,
  `Papers.arxiv_2602_04073.satisfies_formulaBaseToCondFormula_iff`,
  `Papers.arxiv_2602_04073.validOnFrame_iff_valid_formulaBaseToCondFormula`,
  `Papers.arxiv_2602_04073.isSelectionFrameIncomplete_iff_condFormula`: canonical bridge to
  `ConditionalLogic.CondFormula` and `ConditionalLogic.IsFrameIncomplete`.

## Source correspondence

* `arXiv:2602.04073v1`, `main.tex` lines 319–330.
* `arXiv:2602.04073v1`, `main.tex` lines 337–353.
* `arXiv:2602.04073v1`, `main.tex` lines 358–410 (`\label{Definition:Stalnakerian Function}`, WLA).
* `arXiv:2602.04073v1`, `main.tex` lines 419–475 (`\label{Definition:SelectionModel}`, Footnote 11).
-/

public section

namespace Papers.arxiv_2602_04073

universe u v

/-! ### Full Set Selection Frames and Domain / Selection Conditions -/

/-- Worlds of a selection frame are inhabited (`Nonempty`). -/
scoped instance instNonemptySelectionFrameWorld
    (F : ConditionalLogic.SelectionFrame.{u, v}) : Nonempty F.World :=
  F.nonemptyWorld

/-- Global domain of a selection frame is inhabited (`Nonempty`). -/
scoped instance instNonemptySelectionFrameDomain
    (F : ConditionalLogic.SelectionFrame.{u, v}) : Nonempty F.Domain :=
  F.nonemptyDomain

/-- Selection-reachability relation $v \in \bigcup_{P \subseteq W} f(P, w)$. -/
def SelectionFrame.selReach (F : ConditionalLogic.SelectionFrame.{u, v})
    (w v : F.World) : Prop :=
  ∃ P : Set F.World, v ∈ F.sel P w

@[simp]
theorem SelectionFrame.selReach_iff (F : ConditionalLogic.SelectionFrame.{u, v})
    {w v : F.World} :
    SelectionFrame.selReach F w v ↔ ∃ P : Set F.World, v ∈ F.sel P w := by rfl

/-- Every selection-reachable world is accessible under $R$. -/
theorem SelectionFrame.selReach_imp_acc (F : ConditionalLogic.SelectionFrame.{u, v})
    {w v : F.World} (h : SelectionFrame.selReach F w v) : F.acc w v := by
  rcases h with ⟨P, hv⟩
  exact F.sel_subset_acc P w hv

/-- Locally non-decreasing domain constraint: $w R v \implies d(w) \subseteq d(v)$. -/
def SelectionFrame.IsLocallyNonDecreasing
    (F : ConditionalLogic.SelectionFrame.{u, v}) : Prop :=
  ∀ w v : F.World, F.acc w v → F.localDomain w ⊆ F.localDomain v

theorem SelectionFrame.isLocallyNonDecreasing_def
    (F : ConditionalLogic.SelectionFrame.{u, v}) :
    SelectionFrame.IsLocallyNonDecreasing F =
      ∀ w v : F.World, F.acc w v → F.localDomain w ⊆ F.localDomain v := by rfl

/-- Locally non-increasing domain constraint: $w R v \implies d(v) \subseteq d(w)$. -/
def SelectionFrame.IsLocallyNonIncreasing
    (F : ConditionalLogic.SelectionFrame.{u, v}) : Prop :=
  ∀ w v : F.World, F.acc w v → F.localDomain v ⊆ F.localDomain w

theorem SelectionFrame.isLocallyNonIncreasing_def
    (F : ConditionalLogic.SelectionFrame.{u, v}) :
    SelectionFrame.IsLocallyNonIncreasing F =
      ∀ w v : F.World, F.acc w v → F.localDomain v ⊆ F.localDomain w := by rfl

/-- Locally constant domain constraint: locally non-decreasing and locally non-increasing. -/
def SelectionFrame.IsLocallyConstant
    (F : ConditionalLogic.SelectionFrame.{u, v}) : Prop :=
  SelectionFrame.IsLocallyNonDecreasing F ∧ SelectionFrame.IsLocallyNonIncreasing F

theorem SelectionFrame.isLocallyConstant_def
    (F : ConditionalLogic.SelectionFrame.{u, v}) :
    SelectionFrame.IsLocallyConstant F =
      (SelectionFrame.IsLocallyNonDecreasing F ∧
        SelectionFrame.IsLocallyNonIncreasing F) := by rfl

theorem SelectionFrame.isLocallyConstant_iff_eq
    {F : ConditionalLogic.SelectionFrame.{u, v}} :
    SelectionFrame.IsLocallyConstant F ↔
      ∀ w v : F.World, F.acc w v → F.localDomain w = F.localDomain v := by
  rw [SelectionFrame.isLocallyConstant_def, SelectionFrame.isLocallyNonDecreasing_def,
    SelectionFrame.isLocallyNonIncreasing_def]
  constructor
  · rintro ⟨h₁, h₂⟩ w v hacc
    exact Set.Subset.antisymm (h₁ w v hacc) (h₂ w v hacc)
  · intro h
    exact ⟨fun w v hr ↦ (h w v hr).le, fun w v hr ↦ (h w v hr).ge⟩

/-- Selection-reachable non-decreasing domain condition:
$v \in f(P, w) \implies d(w) \subseteq d(v)$. -/
def SelectionFrame.IsSelNonDecreasing
    (F : ConditionalLogic.SelectionFrame.{u, v}) : Prop :=
  ∀ w v : F.World, SelectionFrame.selReach F w v → F.localDomain w ⊆ F.localDomain v

theorem SelectionFrame.isSelNonDecreasing_def
    (F : ConditionalLogic.SelectionFrame.{u, v}) :
    SelectionFrame.IsSelNonDecreasing F =
      ∀ w v : F.World, SelectionFrame.selReach F w v →
        F.localDomain w ⊆ F.localDomain v := by rfl

/-- Selection-reachable non-increasing domain condition:
$v \in f(P, w) \implies d(v) \subseteq d(w)$. -/
def SelectionFrame.IsSelNonIncreasing
    (F : ConditionalLogic.SelectionFrame.{u, v}) : Prop :=
  ∀ w v : F.World, SelectionFrame.selReach F w v → F.localDomain v ⊆ F.localDomain w

theorem SelectionFrame.isSelNonIncreasing_def
    (F : ConditionalLogic.SelectionFrame.{u, v}) :
    SelectionFrame.IsSelNonIncreasing F =
      ∀ w v : F.World, SelectionFrame.selReach F w v →
        F.localDomain v ⊆ F.localDomain w := by rfl

/-- Selection-reachable locally constant domain condition:
$v \in f(P, w) \implies d(w) = d(v)$. -/
def SelectionFrame.IsSelLocallyConstant
    (F : ConditionalLogic.SelectionFrame.{u, v}) : Prop :=
  SelectionFrame.IsSelNonDecreasing F ∧ SelectionFrame.IsSelNonIncreasing F

theorem SelectionFrame.isSelLocallyConstant_def
    (F : ConditionalLogic.SelectionFrame.{u, v}) :
    SelectionFrame.IsSelLocallyConstant F =
      (SelectionFrame.IsSelNonDecreasing F ∧
        SelectionFrame.IsSelNonIncreasing F) := by rfl

theorem SelectionFrame.isSelLocallyConstant_iff_eq
    {F : ConditionalLogic.SelectionFrame.{u, v}} :
    SelectionFrame.IsSelLocallyConstant F ↔
      ∀ w v : F.World, SelectionFrame.selReach F w v →
        F.localDomain w = F.localDomain v := by
  rw [SelectionFrame.isSelLocallyConstant_def, SelectionFrame.isSelNonDecreasing_def,
    SelectionFrame.isSelNonIncreasing_def]
  constructor
  · rintro ⟨h₁, h₂⟩ w v hr
    exact Set.Subset.antisymm (h₁ w v hr) (h₂ w v hr)
  · intro h
    exact ⟨fun w v hr ↦ (h w v hr).le, fun w v hr ↦ (h w v hr).ge⟩

/-- Every constant-domain selection frame is locally constant. -/
theorem SelectionFrame.isLocallyConstant_of_isConstantDomain
    {F : ConditionalLogic.SelectionFrame.{u, v}} (h : F.IsConstantDomain) :
    SelectionFrame.IsLocallyConstant F := by
  exact SelectionFrame.isLocallyConstant_iff_eq.mpr fun w v _ ↦ by
    rw [F.isConstantDomain_iff.mp h w, F.isConstantDomain_iff.mp h v]

/-- Every locally constant selection frame is selection-locally constant. -/
theorem SelectionFrame.isSelLocallyConstant_of_isLocallyConstant
    {F : ConditionalLogic.SelectionFrame.{u, v}}
    (h : SelectionFrame.IsLocallyConstant F) :
    SelectionFrame.IsSelLocallyConstant F := by
  rw [SelectionFrame.isLocallyConstant_def, SelectionFrame.isLocallyNonDecreasing_def,
    SelectionFrame.isLocallyNonIncreasing_def] at h
  rw [SelectionFrame.isSelLocallyConstant_def, SelectionFrame.isSelNonDecreasing_def,
    SelectionFrame.isSelNonIncreasing_def]
  exact ⟨fun w v hr ↦ h.1 w v (SelectionFrame.selReach_imp_acc F hr),
    fun w v hr ↦ h.2 w v (SelectionFrame.selReach_imp_acc F hr)⟩

/-- Rational Monotonicity: if $P \subseteq Q$ and $f(Q, w) \cap P \neq \varnothing$, then
$f(P, w) = f(Q, w) \cap P$. -/
def SelectionFrame.RationalMonotonicity
    (F : ConditionalLogic.SelectionFrame.{u, v}) : Prop :=
  ∀ (P Q : Set F.World) (w : F.World),
    P ⊆ Q → (F.sel Q w ∩ P).Nonempty → F.sel P w = F.sel Q w ∩ P

theorem SelectionFrame.rationalMonotonicity_def
    (F : ConditionalLogic.SelectionFrame.{u, v}) :
    SelectionFrame.RationalMonotonicity F = ∀ (P Q : Set F.World) (w : F.World),
      P ⊆ Q → (F.sel Q w ∩ P).Nonempty → F.sel P w = F.sel Q w ∩ P := by rfl

/-- Weak Centering implies reflexivity of the accessibility relation $R$. -/
theorem SelectionFrame.acc_refl_of_hasWeakCentering
    {F : ConditionalLogic.SelectionFrame.{u, v}} (hwc : F.HasWeakCentering)
    (w : F.World) : F.acc w w := by
  rw [F.hasWeakCentering_iff] at hwc
  exact F.sel_subset_acc Set.univ w (hwc Set.univ w trivial)

/-- In the presence of Uniqueness, Weak Centering is equivalent to Strong Centering. -/
theorem SelectionFrame.hasWeakCentering_iff_hasStrongCentering_of_hasUniqueness
    {F : ConditionalLogic.SelectionFrame.{u, v}} (huniq : F.HasUniqueness) :
    F.HasWeakCentering ↔ F.HasStrongCentering := by
  rw [F.hasUniqueness_iff] at huniq
  rw [F.hasWeakCentering_iff, F.hasStrongCentering_iff]
  constructor
  · intro hwc P w hw
    ext u
    simp only [Set.mem_singleton_iff]
    exact ⟨fun hu ↦ huniq P w hu (hwc P w hw), fun h ↦ h ▸ hwc P w hw⟩
  · intro hsc P w hw
    rw [hsc P w hw]
    exact Set.mem_singleton w

/-- Uniformity and Uniqueness jointly imply the Weak Limit Assumption (WLA). -/
theorem SelectionFrame.hasWeakLimitAssumption_of_hasUniformity_hasUniqueness
    {F : ConditionalLogic.SelectionFrame.{u, v}} (hunif : F.HasUniformity)
    (huniq : F.HasUniqueness) : F.HasWeakLimitAssumption := by
  rw [F.hasUniformity_iff] at hunif
  rw [F.hasUniqueness_iff] at huniq
  rw [F.hasWeakLimitAssumption_iff]
  intro P Q w hP
  by_cases hQP : F.sel Q w ⊆ P
  · have hPQ : F.sel P w ⊆ Q := by rw [hP]; exact Set.empty_subset Q
    rw [← hunif P Q w hPQ hQP, hP, Set.inter_empty]
  · rw [Set.not_subset] at hQP
    rcases hQP with ⟨w', hw'Q, hw'P⟩
    ext u
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro huP huQ
    exact hw'P (huniq Q w huQ hw'Q ▸ huP)

/-- The Limit Assumption (LA) implies the Weak Limit Assumption (WLA). -/
theorem SelectionFrame.hasWeakLimitAssumption_of_hasLimitAssumption
    {F : ConditionalLogic.SelectionFrame.{u, v}} (hla : F.HasLimitAssumption) :
    F.HasWeakLimitAssumption := by
  rw [F.hasLimitAssumption_iff] at hla
  rw [F.hasWeakLimitAssumption_iff]
  intro P Q w hP
  apply Set.subset_empty_iff.mp
  calc
    P ∩ F.sel Q w ⊆ P ∩ F.accSet w := Set.inter_subset_inter_right P (F.sel_subset_accSet Q w)
    _ = ∅ := hla P w hP

/-- Success, Uniformity, and Uniqueness jointly imply Rational Monotonicity. -/
theorem SelectionFrame.rationalMonotonicity_of_hasSuccess_hasUniformity_hasUniqueness
    {F : ConditionalLogic.SelectionFrame.{u, v}} (hsuc : F.HasSuccess)
    (hunif : F.HasUniformity) (huniq : F.HasUniqueness) :
    SelectionFrame.RationalMonotonicity F := by
  rw [F.hasSuccess_iff] at hsuc
  rw [F.hasUniformity_iff] at hunif
  rw [F.hasUniqueness_iff] at huniq
  intro P Q w hPQ ⟨v, hvQ, hvP⟩
  have hselQ : F.sel Q w = {v} := by
    ext u
    exact ⟨fun hu ↦ huniq Q w hu hvQ, fun hu ↦ hu.symm ▸ hvQ⟩
  have hQP : F.sel Q w ⊆ P := by rw [hselQ]; exact Set.singleton_subset_iff.mpr hvP
  have hPQ' : F.sel P w ⊆ Q := (hsuc P w).trans hPQ
  rw [hunif P Q w hPQ' hQP, hselQ]
  ext u
  simp [hvP]

/-- Every Stalnakerian selection frame is weakly Stalnakerian. -/
theorem SelectionFrame.isWeaklyStalnakerian_of_isStalnakerian
    {F : ConditionalLogic.SelectionFrame.{u, v}} (h : F.IsStalnakerian) :
    F.IsWeaklyStalnakerian := by
  rw [F.isStalnakerian_iff] at h
  rw [F.isWeaklyStalnakerian_iff]
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Every weakly Stalnakerian selection frame satisfies WLA. -/
theorem SelectionFrame.hasWeakLimitAssumption_of_isWeaklyStalnakerian
    {F : ConditionalLogic.SelectionFrame.{u, v}} (h : F.IsWeaklyStalnakerian) :
    F.HasWeakLimitAssumption := by
  rw [F.isWeaklyStalnakerian_iff] at h
  exact SelectionFrame.hasWeakLimitAssumption_of_hasUniformity_hasUniqueness h.2.2.1 h.2.2.2

/-- Every weakly Stalnakerian selection frame satisfies Rational Monotonicity. -/
theorem SelectionFrame.rationalMonotonicity_of_isWeaklyStalnakerian
    {F : ConditionalLogic.SelectionFrame.{u, v}} (h : F.IsWeaklyStalnakerian) :
    SelectionFrame.RationalMonotonicity F := by
  rw [F.isWeaklyStalnakerian_iff] at h
  exact SelectionFrame.rationalMonotonicity_of_hasSuccess_hasUniformity_hasUniqueness
    h.1 h.2.2.1 h.2.2.2

/-- On a Stalnakerian selection frame, selection-reachability coincides with accessibility $R$. -/
theorem SelectionFrame.selReach_iff_acc_of_isStalnakerian
    {F : ConditionalLogic.SelectionFrame.{u, v}} (h : F.IsStalnakerian)
    {w v : F.World} :
    SelectionFrame.selReach F w v ↔ F.acc w v := by
  rw [F.isStalnakerian_iff, F.hasSuccess_iff, F.hasLimitAssumption_iff] at h
  refine ⟨SelectionFrame.selReach_imp_acc F, fun hacc ↦ ⟨{v}, ?_⟩⟩
  by_contra hv
  have hempty : F.sel {v} w = ∅ := by
    ext u
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hu
    have huv : u = v := h.1 {v} w hu
    exact hv (huv ▸ hu)
  have hcap := h.2.2.1 {v} w hempty
  have hmem : v ∈ ({v} : Set F.World) ∩ F.accSet w :=
    ⟨rfl, (F.mem_accSet_iff w v).mpr hacc⟩
  rw [hcap] at hmem
  exact hmem

/-- On a Stalnakerian selection frame, `IsSelLocallyConstant` is equivalent to
`IsLocallyConstant`. -/
theorem SelectionFrame.isSelLocallyConstant_iff_isLocallyConstant_of_isStalnakerian
    {F : ConditionalLogic.SelectionFrame.{u, v}} (h : F.IsStalnakerian) :
    SelectionFrame.IsSelLocallyConstant F ↔ SelectionFrame.IsLocallyConstant F := by
  rw [SelectionFrame.isSelLocallyConstant_iff_eq, SelectionFrame.isLocallyConstant_iff_eq]
  simp only [SelectionFrame.selReach_iff_acc_of_isStalnakerian h]

/-- Two-world constant-domain selection frame $\mathcal{F} = \langle \{1,2\}, R, f, \{a\} \rangle$
with universal $R$ and $f(P, w) = \{w\}$ if $w \in P$ else $\varnothing$, witnessing that not
every weakly Stalnakerian frame is Stalnakerian. -/
def remark2SelectionFrame : ConditionalLogic.SelectionFrame.{0, 0} where
  World := Bool
  Domain := Unit
  nonemptyWorld := ⟨false⟩
  nonemptyDomain := ⟨()⟩
  acc _ _ := True
  sel P w := {u | u = w ∧ w ∈ P}
  localDomain _ := Set.univ
  sel_subset_acc _ _ _ _ := trivial

/-- `remark2SelectionFrame` has constant domain and is weakly Stalnakerian, but not
Stalnakerian. -/
theorem remark2SelectionFrame_weaklyStalnakerian_not_stalnakerian :
    remark2SelectionFrame.IsConstantDomain ∧
      remark2SelectionFrame.IsWeaklyStalnakerian ∧
      ¬ remark2SelectionFrame.IsStalnakerian := by
  rw [remark2SelectionFrame.isConstantDomain_iff, remark2SelectionFrame.isWeaklyStalnakerian_iff,
    remark2SelectionFrame.isStalnakerian_iff, remark2SelectionFrame.hasSuccess_iff,
    remark2SelectionFrame.hasWeakCentering_iff, remark2SelectionFrame.hasLimitAssumption_iff,
    remark2SelectionFrame.hasUniformity_iff, remark2SelectionFrame.hasUniqueness_iff]
  refine ⟨fun _ ↦ rfl, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro P w u ⟨rfl, hw⟩; exact hw
  · intro P w hw; exact ⟨rfl, hw⟩
  · intro P Q w hPQ hQP
    ext u
    dsimp [remark2SelectionFrame]
    constructor
    · rintro ⟨rfl, huP⟩
      exact ⟨rfl, hPQ ⟨rfl, huP⟩⟩
    · rintro ⟨rfl, huQ⟩
      exact ⟨rfl, hQP ⟨rfl, huQ⟩⟩
  · intro P w u₁ u₂ hu₁ hu₂
    exact hu₁.1.trans hu₂.1.symm
  · intro hS
    let w0 : remark2SelectionFrame.World := false
    let w1 : remark2SelectionFrame.World := true
    have hne : (true : Bool) ≠ false := by decide
    have hempty : remark2SelectionFrame.sel {w1} w0 = ∅ := by
      ext u
      change (u = false ∧ false = true) ↔ False
      exact ⟨fun h ↦ hne h.2.symm, False.elim⟩
    have hcap := hS.2.2.1 {w1} w0 hempty
    have hmem : w1 ∈ ({w1} : Set remark2SelectionFrame.World) ∩
        remark2SelectionFrame.accSet w0 :=
      ⟨rfl, (remark2SelectionFrame.mem_accSet_iff w0 w1).mpr trivial⟩
    rw [hcap] at hmem
    exact hmem

/-- There exists a Stalnakerian locally constant selection frame that does not have constant
domain (containing an element of the global domain outside all local domains). -/
theorem exists_isLocallyConstant_not_isConstantDomain :
    ∃ F : ConditionalLogic.SelectionFrame.{0, 0},
      F.IsStalnakerian ∧ SelectionFrame.IsLocallyConstant F ∧ ¬ F.IsConstantDomain := by
  let F : ConditionalLogic.SelectionFrame.{0, 0} :=
    { World := Bool
      Domain := Bool
      nonemptyWorld := ⟨false⟩
      nonemptyDomain := ⟨true⟩
      acc _ _ := True
      sel P w := {u | u ∈ P ∧ (w ∈ P → u = w) ∧ (w ∉ P → u = false ∨ ∀ v ∈ P, v = true)}
      localDomain _ := {true}
      sel_subset_acc _ _ _ _ := trivial }
  have hwc : ∀ (P : Set Bool) (w : Bool), w ∈ P → w ∈ F.sel P w :=
    fun _ _ hw ↦ ⟨hw, fun _ ↦ rfl, fun hnw ↦ absurd hw hnw⟩
  have hsel_not : ∀ (P : Set Bool) (w u : Bool), w ∉ P → u ∈ P → u ∈ F.sel P w := by
    intro P w u hw hu
    refine ⟨hu, fun hw' ↦ absurd hw' hw, fun _ ↦ ?_⟩
    cases u with
    | false => exact Or.inl rfl
    | true =>
      exact Or.inr fun v hv ↦ by
        cases v <;> cases w <;> first | rfl | exact absurd hv hw | exact absurd hu hw
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [F.isStalnakerian_iff, F.hasSuccess_iff, F.hasWeakCentering_iff,
      F.hasLimitAssumption_iff, F.hasUniformity_iff, F.hasUniqueness_iff]
    refine ⟨fun _ _ _ h ↦ h.1, hwc, ?_, ?_, ?_⟩
    · intro P w hempty
      ext u
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hu _
      by_cases hw : w ∈ P
      · have hmem := hwc P w hw
        rw [hempty] at hmem
        exact hmem
      · have hmem := hsel_not P w u hw hu
        rw [hempty] at hmem
        exact hmem
    · intro P Q w hPQ hQP
      by_cases hwP : w ∈ P
      · have hwQ : w ∈ Q := hPQ (hwc P w hwP)
        ext u
        exact ⟨fun hu ↦ (hu.2.1 hwP) ▸ hwc Q w hwQ, fun hu ↦ (hu.2.1 hwQ) ▸ hwc P w hwP⟩
      · have hwQ : w ∉ Q := fun hq ↦ hwP (hQP (hwc Q w hq))
        ext u
        exact ⟨fun hu ↦ hsel_not Q w u hwQ (hPQ hu), fun hu ↦ hsel_not P w u hwP (hQP hu)⟩
    · have huniq : ∀ (P : Set Bool) (w u₁ u₂ : Bool),
          u₁ ∈ F.sel P w → u₂ ∈ F.sel P w → u₁ = u₂ := by
        intro P w u₁ u₂ hu₁ hu₂
        by_cases hw : w ∈ P
        · exact (hu₁.2.1 hw).trans (hu₂.2.1 hw).symm
        · cases w <;> cases u₁ <;> cases u₂ <;>
            first | rfl | exact absurd hu₁.1 hw | exact absurd hu₂.1 hw
      exact fun P w {_ _} hu₁ hu₂ ↦ huniq P w _ _ hu₁ hu₂
  · rw [SelectionFrame.isLocallyConstant_def]
    exact ⟨fun _ _ _ ↦ Set.Subset.rfl, fun _ _ _ ↦ Set.Subset.rfl⟩
  · intro hgc
    have hmem : (false : F.Domain) ∈ F.localDomain false := by
      rw [F.isConstantDomain_iff.mp hgc false]; trivial
    change false ∈ ({true} : Set Bool) at hmem
    simp at hmem

/-! ### Selection Models, Variable Assignments, Satisfaction, and Validity -/

/-- Predicate interpretation $I(P^n_i, w) \subseteq D^n$ across worlds `W` and global domain
`D`. -/
abbrev PredicateInterp (W : Type u) (D : Type v) : Type (max u v) :=
  (n : ℕ) → ℕ → W → Set (Fin n → D)

/-- Variable assignment $g : \mathcal{V} \to D$. -/
abbrev VarAssignment (D : Type v) : Type v := ℕ → D

/-- $x$-variant relation $g' \sim_x g$: `g` and `g'` agree on every variable except possibly
`x`. -/
def IsXVariant {D : Type v} (x : ℕ) (g' g : VarAssignment D) : Prop :=
  ∀ y : ℕ, y ≠ x → g y = g' y

@[simp]
theorem isXVariant_update {D : Type v} (g : VarAssignment D) (x : ℕ) (a : D) :
    IsXVariant x (Function.update g x a) g := by
  intro y hy
  simp [Function.update_of_ne hy]

/-- Truth set of a signature-specific distinguished atomic formula (`E(x)` or `x = y`). -/
def ExtraAtom.evalTruthSet {W : Type u} {D : Type v} (localDomain : W → Set D) :
    {s : LangSig} → ExtraAtom s → VarAssignment D → Set W
  | .withE, .exAtom x, g => {w | g x ∈ localDomain w}
  | .withEq, .eqAtom x y, g => {_w | g x = g y}

@[simp]
theorem ExtraAtom.mem_evalTruthSet_exAtom {W : Type u} {D : Type v}
    (localDomain : W → Set D) (x : ℕ) (g : VarAssignment D) (w : W) :
    w ∈ ExtraAtom.evalTruthSet localDomain (.exAtom x) g ↔ g x ∈ localDomain w := by rfl

@[simp]
theorem ExtraAtom.mem_evalTruthSet_eqAtom {W : Type u} {D : Type v}
    (localDomain : W → Set D) (x y : ℕ) (g : VarAssignment D) (w : W) :
    w ∈ ExtraAtom.evalTruthSet localDomain (.eqAtom x y) g ↔ g x = g y := by rfl

/-- Truth set $[\phi]^g_{\mathcal{M}} = \{w \in W \mid \mathcal{M}, w, g \Vdash \phi\}$ in a
selection structure `M`. -/
def SelectionModel.truthSet {s : LangSig} (M : ConditionalLogic.SelectionStructure.{u, v}) :
    Formula s → VarAssignment M.frame.Domain → Set M.frame.World
  | .pred n i xs, g => {w | (fun k ↦ g (xs k)) ∈ M.interp n i w}
  | .extra a, g => a.evalTruthSet M.frame.localDomain g
  | .neg φ, g => (SelectionModel.truthSet M φ g)ᶜ
  | .imp φ ψ, g =>
      {w | w ∉ SelectionModel.truthSet M φ g ∨ w ∈ SelectionModel.truthSet M ψ g}
  | .would φ ψ, g =>
      {w | M.frame.sel (SelectionModel.truthSet M φ g) w ⊆ SelectionModel.truthSet M ψ g}
  | .all x φ, g =>
      {w | ∀ a ∈ M.frame.localDomain w,
        w ∈ SelectionModel.truthSet M φ (Function.update g x a)}

/-- Pointwise satisfaction relation $\mathcal{M}, w, g \Vdash \phi$ in a selection structure. -/
def SelectionModel.Satisfies {s : LangSig} (M : ConditionalLogic.SelectionStructure.{u, v})
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (φ : Formula s) : Prop :=
  w ∈ SelectionModel.truthSet M φ g

theorem SelectionModel.satisfies_def {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (φ : Formula s) :
    SelectionModel.Satisfies M w g φ = (w ∈ SelectionModel.truthSet M φ g) := by rfl

@[simp]
theorem SelectionModel.satisfies_pred {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (n i : ℕ) (xs : Fin n → ℕ) :
    SelectionModel.Satisfies M w g (.pred n i xs : Formula s) ↔
      (fun k ↦ g (xs k)) ∈ M.interp n i w := by
  rfl

@[simp]
theorem SelectionModel.satisfies_extra_exAtom
    (M : ConditionalLogic.SelectionStructure.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (x : ℕ) :
    SelectionModel.Satisfies M w g (.extra (.exAtom x)) ↔
      g x ∈ M.frame.localDomain w := by
  rfl

@[simp]
theorem SelectionModel.satisfies_extra_eqAtom
    (M : ConditionalLogic.SelectionStructure.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (x y : ℕ) :
    SelectionModel.Satisfies M w g (.extra (.eqAtom x y)) ↔ g x = g y := by
  rfl

@[simp]
theorem SelectionModel.satisfies_exPred
    (M : ConditionalLogic.SelectionStructure.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (x : ℕ) :
    SelectionModel.Satisfies M w g (.exPred x) ↔ g x ∈ M.frame.localDomain w := by
  rw [Formula.exPred_def]
  rfl

@[simp]
theorem SelectionModel.satisfies_eqPred
    (M : ConditionalLogic.SelectionStructure.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (x y : ℕ) :
    SelectionModel.Satisfies M w g (.eqPred x y) ↔ g x = g y := by
  rw [Formula.eqPred_def]
  rfl

@[simp]
theorem SelectionModel.satisfies_neg {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (φ : Formula s) :
    SelectionModel.Satisfies M w g (.neg φ) ↔ ¬ SelectionModel.Satisfies M w g φ := by
  rfl

@[simp]
theorem SelectionModel.satisfies_imp {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (φ ψ : Formula s) :
    SelectionModel.Satisfies M w g (.imp φ ψ) ↔
      (SelectionModel.Satisfies M w g φ → SelectionModel.Satisfies M w g ψ) := by
  change (¬ SelectionModel.Satisfies M w g φ ∨ SelectionModel.Satisfies M w g ψ) ↔ _
  tauto

@[simp]
theorem SelectionModel.satisfies_would {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (φ ψ : Formula s) :
    SelectionModel.Satisfies M w g (.would φ ψ) ↔
      M.frame.sel (SelectionModel.truthSet M φ g) w ⊆ SelectionModel.truthSet M ψ g := by
  rfl

@[simp]
theorem SelectionModel.satisfies_all {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (x : ℕ) (φ : Formula s) :
    SelectionModel.Satisfies M w g (.all x φ) ↔
      ∀ a ∈ M.frame.localDomain w,
        SelectionModel.Satisfies M w (Function.update g x a) φ := by
  rfl

@[simp]
theorem SelectionModel.mem_truthSet_iff {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) {w : M.frame.World}
    {g : VarAssignment M.frame.Domain} {φ : Formula s} :
    w ∈ SelectionModel.truthSet M φ g ↔ SelectionModel.Satisfies M w g φ := by rfl

@[simp]
theorem SelectionModel.satisfies_top {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) :
    SelectionModel.Satisfies M w g (.top : Formula s) := by
  rw [Formula.top_def, SelectionModel.satisfies_imp]
  exact id

@[simp]
theorem SelectionModel.not_satisfies_bot {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) :
    ¬ SelectionModel.Satisfies M w g (.bot : Formula s) := by
  rw [Formula.bot_def, SelectionModel.satisfies_neg]
  exact not_not.mpr (SelectionModel.satisfies_top M w g)

@[simp]
theorem SelectionModel.truthSet_top {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (g : VarAssignment M.frame.Domain) :
    SelectionModel.truthSet M (.top : Formula s) g = Set.univ := by
  ext w; simp

@[simp]
theorem SelectionModel.truthSet_bot {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (g : VarAssignment M.frame.Domain) :
    SelectionModel.truthSet M (.bot : Formula s) g = ∅ := by
  ext w; simp

@[simp]
theorem SelectionModel.satisfies_and {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (φ ψ : Formula s) :
    SelectionModel.Satisfies M w g (φ.and ψ) ↔
      SelectionModel.Satisfies M w g φ ∧ SelectionModel.Satisfies M w g ψ := by
  rw [Formula.and_def, SelectionModel.satisfies_neg, SelectionModel.satisfies_imp,
    SelectionModel.satisfies_neg]
  tauto

@[simp]
theorem SelectionModel.satisfies_or {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (φ ψ : Formula s) :
    SelectionModel.Satisfies M w g (φ.or ψ) ↔
      SelectionModel.Satisfies M w g φ ∨ SelectionModel.Satisfies M w g ψ := by
  rw [Formula.or_def, SelectionModel.satisfies_imp, SelectionModel.satisfies_neg]
  tauto

@[simp]
theorem SelectionModel.satisfies_iff {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (φ ψ : Formula s) :
    SelectionModel.Satisfies M w g (φ.iff ψ) ↔
      (SelectionModel.Satisfies M w g φ ↔ SelectionModel.Satisfies M w g ψ) := by
  rw [Formula.iff_def, SelectionModel.satisfies_and, SelectionModel.satisfies_imp,
    SelectionModel.satisfies_imp]
  tauto

@[simp]
theorem SelectionModel.satisfies_ex {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (x : ℕ) (φ : Formula s) :
    SelectionModel.Satisfies M w g (.ex x φ) ↔
      ∃ a ∈ M.frame.localDomain w,
        SelectionModel.Satisfies M w (Function.update g x a) φ := by
  rw [Formula.ex_def, SelectionModel.satisfies_neg, SelectionModel.satisfies_all]
  push Not
  simp

@[simp]
theorem SelectionModel.satisfies_exEqAbbrev
    (M : ConditionalLogic.SelectionStructure.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (x : ℕ) :
    SelectionModel.Satisfies M w g (.exEqAbbrev x) ↔ g x ∈ M.frame.localDomain w := by
  rw [Formula.exEqAbbrev_def, SelectionModel.satisfies_ex]
  constructor
  · rintro ⟨a, ha, heq⟩
    rw [SelectionModel.satisfies_eqPred] at heq
    have hx : Function.update g (x + 1) a x = g x := by simp
    have hx1 : Function.update g (x + 1) a (x + 1) = a := by simp
    rw [hx, hx1] at heq
    exact heq ▸ ha
  · intro hgx
    refine ⟨g x, hgx, ?_⟩
    rw [SelectionModel.satisfies_eqPred]
    simp

@[simp]
theorem SelectionModel.satisfies_exForm
    (M : ConditionalLogic.SelectionStructure.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (vs : VarDomSig) (x : ℕ) :
    SelectionModel.Satisfies M w g (vs.exForm x) ↔ g x ∈ M.frame.localDomain w := by
  cases vs
  · rw [VarDomSig.exForm_withE]; exact SelectionModel.satisfies_exPred M w g x
  · rw [VarDomSig.exForm_withEq]; exact SelectionModel.satisfies_exEqAbbrev M w g x

/-- Every substitution instance of a classical propositional tautology is satisfied at every
world and variable assignment in any selection structure. -/
theorem SelectionModel.satisfies_of_isTautologyInstance {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) {φ : Formula s}
    (hφ : φ.IsTautologyInstance) : SelectionModel.Satisfies M w g φ := by
  classical
  rw [Formula.isTautologyInstance_iff] at hφ
  rcases hφ with ⟨p, σ, hp, rfl⟩
  rw [PForm.isTautology_iff] at hp
  let val : ℕ → Bool := fun k ↦ decide (SelectionModel.Satisfies M w g (σ k))
  have heval :
      ∀ q : PForm, q.eval val = true ↔ SelectionModel.Satisfies M w g (q.substFormula σ) := by
    intro q
    induction q with
    | var k => simp [val]
    | neg q ih =>
        simp only [PForm.eval_neg, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ih,
          PForm.substFormula_neg, SelectionModel.satisfies_neg]
    | imp q₁ q₂ ih₁ ih₂ =>
        simp only [PForm.eval_imp, Bool.or_eq_true, Bool.not_eq_true',
          Bool.eq_false_iff, ne_eq, ih₁, ih₂, PForm.substFormula_imp,
          SelectionModel.satisfies_imp]
        tauto
  exact (heval p).mp (hp val)

/-- Coincidence lemma for `SelectionModel.truthSet`: truth sets depend only on the values of
`g` on `φ.freeVars`. -/
theorem SelectionModel.truthSet_congr {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) {φ : Formula s}
    {g₁ g₂ : VarAssignment M.frame.Domain} (h : ∀ x ∈ φ.freeVars, g₁ x = g₂ x) :
    SelectionModel.truthSet M φ g₁ = SelectionModel.truthSet M φ g₂ := by
  induction φ generalizing g₁ g₂ with
  | pred n i xs =>
      rw [Formula.freeVars_pred] at h
      ext w
      have hxs : (fun k ↦ g₁ (xs k)) = (fun k ↦ g₂ (xs k)) := by
        funext k
        exact h (xs k) (Finset.mem_image_of_mem xs (Finset.mem_univ k))
      simp [hxs]
  | extra a =>
      cases a with
      | exAtom x =>
          rw [Formula.freeVars_extra, ExtraAtom.freeVars_exAtom] at h
          ext w
          simp [h x (Finset.mem_singleton_self x)]
      | eqAtom x y =>
          rw [Formula.freeVars_extra, ExtraAtom.freeVars_eqAtom] at h
          ext w
          simp [h x (by simp), h y (by simp)]
  | neg φ ih =>
      rw [Formula.freeVars_neg] at h
      ext w
      rw [SelectionModel.mem_truthSet_iff, SelectionModel.satisfies_neg,
        ← SelectionModel.mem_truthSet_iff, ih h, SelectionModel.mem_truthSet_iff,
        ← SelectionModel.satisfies_neg, ← SelectionModel.mem_truthSet_iff]
  | imp φ ψ ih₁ ih₂ =>
      rw [Formula.freeVars_imp] at h
      ext w
      have h₁ := ih₁ (g₁ := g₁) (g₂ := g₂) fun x hx ↦ h x (Finset.mem_union_left _ hx)
      have h₂ := ih₂ (g₁ := g₁) (g₂ := g₂) fun x hx ↦ h x (Finset.mem_union_right _ hx)
      rw [SelectionModel.mem_truthSet_iff, SelectionModel.satisfies_imp,
        ← SelectionModel.mem_truthSet_iff, ← SelectionModel.mem_truthSet_iff, h₁, h₂,
        SelectionModel.mem_truthSet_iff, SelectionModel.mem_truthSet_iff,
        ← SelectionModel.satisfies_imp, ← SelectionModel.mem_truthSet_iff]
  | would φ ψ ih₁ ih₂ =>
      rw [Formula.freeVars_would] at h
      ext w
      have h₁ := ih₁ (g₁ := g₁) (g₂ := g₂) fun x hx ↦ h x (Finset.mem_union_left _ hx)
      have h₂ := ih₂ (g₁ := g₁) (g₂ := g₂) fun x hx ↦ h x (Finset.mem_union_right _ hx)
      simp [h₁, h₂]
  | all x φ ih =>
      rw [Formula.freeVars_all] at h
      ext w
      simp only [SelectionModel.mem_truthSet_iff, SelectionModel.satisfies_all]
      refine forall₂_congr fun a _ ↦ ?_
      rw [← SelectionModel.mem_truthSet_iff, ← SelectionModel.mem_truthSet_iff, ih]
      intro u hu
      by_cases hux : u = x
      · subst hux; simp
      · simp [Function.update_of_ne hux, h u (Finset.mem_erase.mpr ⟨hux, hu⟩)]

/-- Coincidence lemma for `SelectionModel.Satisfies`: satisfaction depends only on the values
of the variable assignment on free variables. -/
theorem SelectionModel.satisfies_congr {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) {w : M.frame.World}
    {φ : Formula s} {g₁ g₂ : VarAssignment M.frame.Domain}
    (h : ∀ x ∈ φ.freeVars, g₁ x = g₂ x) :
    SelectionModel.Satisfies M w g₁ φ ↔ SelectionModel.Satisfies M w g₂ φ := by
  rw [SelectionModel.satisfies_def, SelectionModel.truthSet_congr M h,
    ← SelectionModel.satisfies_def]

/-- Substitution lemma for `SelectionModel.truthSet`: capture-avoiding substitution `φ.subst σ`
evaluates identically to `φ` under `g ∘ σ`. -/
theorem SelectionModel.truthSet_subst {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (σ : ℕ → ℕ) (φ : Formula s)
    (g : VarAssignment M.frame.Domain) :
    SelectionModel.truthSet M (φ.subst σ) g = SelectionModel.truthSet M φ (g ∘ σ) := by
  induction φ generalizing σ g with
  | pred _ _ _ => ext w; simp
  | extra a => cases a <;> { ext w; simp }
  | neg _ ih =>
      ext w
      rw [Formula.subst_neg, SelectionModel.mem_truthSet_iff, SelectionModel.satisfies_neg,
        ← SelectionModel.mem_truthSet_iff, ih, SelectionModel.mem_truthSet_iff,
        ← SelectionModel.satisfies_neg, ← SelectionModel.mem_truthSet_iff]
  | imp _ _ ih₁ ih₂ =>
      ext w
      rw [Formula.subst_imp, SelectionModel.mem_truthSet_iff, SelectionModel.satisfies_imp,
        ← SelectionModel.mem_truthSet_iff, ← SelectionModel.mem_truthSet_iff, ih₁, ih₂,
        SelectionModel.mem_truthSet_iff, SelectionModel.mem_truthSet_iff,
        ← SelectionModel.satisfies_imp, ← SelectionModel.mem_truthSet_iff]
  | would _ _ ih₁ ih₂ => ext w; simp [ih₁, ih₂]
  | all x φ ih =>
      rw [Formula.subst_all]
      set x' := Formula.freshBoundVar σ x φ
      have hx' : x' ∉ (φ.freeVars.erase x).image σ := Formula.freshBoundVar_notMem_image σ x φ
      ext w
      simp only [SelectionModel.mem_truthSet_iff, SelectionModel.satisfies_all]
      refine forall₂_congr fun a _ ↦ ?_
      rw [← SelectionModel.mem_truthSet_iff, ih]
      have hcongr :
          SelectionModel.truthSet M φ (Function.update g x' a ∘ Function.update σ x x') =
            SelectionModel.truthSet M φ (Function.update (g ∘ σ) x a) := by
        apply SelectionModel.truthSet_congr
        intro u hu
        by_cases hux : u = x
        · subst hux; simp
        · have hne : σ u ≠ x' := fun heq ↦
            hx' (heq ▸ Finset.mem_image_of_mem σ (Finset.mem_erase.mpr ⟨hux, hu⟩))
          simp [Function.comp_apply, Function.update_of_ne hux, Function.update_of_ne hne]
      rw [hcongr, SelectionModel.mem_truthSet_iff]

@[simp]
theorem SelectionModel.satisfies_subst {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (σ : ℕ → ℕ) (φ : Formula s) :
    SelectionModel.Satisfies M w g (φ.subst σ) ↔ SelectionModel.Satisfies M w (g ∘ σ) φ := by
  rw [SelectionModel.satisfies_def, SelectionModel.truthSet_subst,
    ← SelectionModel.satisfies_def]

@[simp]
theorem SelectionModel.satisfies_substSingle {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (φ : Formula s) (x y : ℕ) :
    SelectionModel.Satisfies M w g (φ.substSingle x y) ↔
      SelectionModel.Satisfies M w (Function.update g x (g y)) φ := by
  rw [Formula.substSingle_def, SelectionModel.satisfies_subst]
  apply SelectionModel.satisfies_congr
  intro u _
  by_cases hux : u = x
  · subst hux; simp
  · simp [Function.update_of_ne hux]

@[simp]
theorem SelectionModel.satisfies_embedBase {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (φ : Formula .base) :
    SelectionModel.Satisfies M w g (φ.embedBase (s := s)) ↔
      SelectionModel.Satisfies M w g φ := by
  have hts :
      SelectionModel.truthSet M (φ.embedBase (s := s)) g = SelectionModel.truthSet M φ g := by
    induction φ generalizing g with
    | pred _ _ _ => ext u; simp
    | extra a => nomatch a
    | neg _ ih =>
        ext u
        rw [Formula.embedBase_neg, SelectionModel.mem_truthSet_iff,
          SelectionModel.satisfies_neg, ← SelectionModel.mem_truthSet_iff, ih,
          SelectionModel.mem_truthSet_iff, ← SelectionModel.satisfies_neg,
          ← SelectionModel.mem_truthSet_iff]
    | imp _ _ ih₁ ih₂ =>
        ext u
        rw [Formula.embedBase_imp, SelectionModel.mem_truthSet_iff,
          SelectionModel.satisfies_imp, ← SelectionModel.mem_truthSet_iff,
          ← SelectionModel.mem_truthSet_iff, ih₁, ih₂, SelectionModel.mem_truthSet_iff,
          SelectionModel.mem_truthSet_iff, ← SelectionModel.satisfies_imp,
          ← SelectionModel.mem_truthSet_iff]
    | would _ _ ih₁ ih₂ => ext u; simp [ih₁, ih₂]
    | all _ _ ih =>
        ext u
        simp only [Formula.embedBase_all, SelectionModel.mem_truthSet_iff,
          SelectionModel.satisfies_all]
        refine forall₂_congr fun a _ ↦ ?_
        rw [← SelectionModel.mem_truthSet_iff, ih, SelectionModel.mem_truthSet_iff]
  rw [SelectionModel.satisfies_def, hts, ← SelectionModel.satisfies_def]

@[simp]
theorem SelectionModel.satisfies_translateEToEq
    (M : ConditionalLogic.SelectionStructure.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (φ : Formula .withE) :
    SelectionModel.Satisfies M w g φ.translateEToEq ↔ SelectionModel.Satisfies M w g φ := by
  have hts :
      SelectionModel.truthSet M φ.translateEToEq g = SelectionModel.truthSet M φ g := by
    induction φ generalizing g with
    | pred _ _ _ => ext u; simp
    | extra a =>
        cases a with
        | exAtom x =>
            ext u
            rw [← Formula.exPred_def, Formula.translateEToEq_exPred]
            simp
    | neg _ ih =>
        ext u
        rw [Formula.translateEToEq_neg, SelectionModel.mem_truthSet_iff,
          SelectionModel.satisfies_neg, ← SelectionModel.mem_truthSet_iff, ih,
          SelectionModel.mem_truthSet_iff, ← SelectionModel.satisfies_neg,
          ← SelectionModel.mem_truthSet_iff]
    | imp _ _ ih₁ ih₂ =>
        ext u
        rw [Formula.translateEToEq_imp, SelectionModel.mem_truthSet_iff,
          SelectionModel.satisfies_imp, ← SelectionModel.mem_truthSet_iff,
          ← SelectionModel.mem_truthSet_iff, ih₁, ih₂, SelectionModel.mem_truthSet_iff,
          SelectionModel.mem_truthSet_iff, ← SelectionModel.satisfies_imp,
          ← SelectionModel.mem_truthSet_iff]
    | would _ _ ih₁ ih₂ => ext u; simp [ih₁, ih₂]
    | all _ _ ih =>
        ext u
        simp only [Formula.translateEToEq_all, SelectionModel.mem_truthSet_iff,
          SelectionModel.satisfies_all]
        refine forall₂_congr fun a _ ↦ ?_
        rw [← SelectionModel.mem_truthSet_iff, ih, SelectionModel.mem_truthSet_iff]
  rw [SelectionModel.satisfies_def, hts, ← SelectionModel.satisfies_def]

/-- On any structure over a Stalnakerian selection frame, $\Box\phi$ has its standard Kripke truth
condition $R(w) \subseteq [\phi]^g$. -/
theorem SelectionModel.satisfies_nec_iff_accSet_subset_of_isStalnakerian {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (hS : M.frame.IsStalnakerian)
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (φ : Formula s) :
    SelectionModel.Satisfies M w g φ.nec ↔
      M.frame.accSet w ⊆ SelectionModel.truthSet M φ g := by
  rw [M.frame.isStalnakerian_iff, M.frame.hasSuccess_iff,
    M.frame.hasLimitAssumption_iff] at hS
  rw [Formula.nec_def, SelectionModel.satisfies_would, SelectionModel.truthSet_bot,
    Set.subset_empty_iff]
  constructor
  · intro hempty u hu
    have hcap := hS.2.2.1 (SelectionModel.truthSet M (.neg φ) g) w hempty
    by_contra hnot
    have hneg : u ∈ SelectionModel.truthSet M (.neg φ) g := by
      rw [SelectionModel.mem_truthSet_iff, SelectionModel.satisfies_neg,
        ← SelectionModel.mem_truthSet_iff]
      exact hnot
    have hmem : u ∈ SelectionModel.truthSet M (.neg φ) g ∩ M.frame.accSet w := ⟨hneg, hu⟩
    rw [hcap] at hmem
    exact hmem
  · intro hsub
    apply Set.subset_empty_iff.mp
    intro u hu
    have h1 : ¬ SelectionModel.Satisfies M u g φ := by simpa using hS.1 _ w hu
    have h2 : SelectionModel.Satisfies M u g φ := by
      simpa using hsub (M.frame.sel_subset_accSet _ w hu)
    exact h1 h2

/-- On any structure over a Stalnakerian selection frame, $\Diamond\phi$ has its standard Kripke
truth condition $(R(w) \cap [\phi]^g) \neq \varnothing$. -/
theorem SelectionModel.satisfies_pos_iff_accSet_inter_nonempty_of_isStalnakerian
    {s : LangSig} (M : ConditionalLogic.SelectionStructure.{u, v})
    (hS : M.frame.IsStalnakerian) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (φ : Formula s) :
    SelectionModel.Satisfies M w g φ.pos ↔
      (M.frame.accSet w ∩ SelectionModel.truthSet M φ g).Nonempty := by
  rw [M.frame.isStalnakerian_iff, M.frame.hasSuccess_iff,
    M.frame.hasLimitAssumption_iff] at hS
  rw [Formula.pos_def, SelectionModel.satisfies_neg, SelectionModel.satisfies_would,
    SelectionModel.truthSet_bot, Set.subset_empty_iff]
  constructor
  · intro hne
    rcases Set.nonempty_iff_ne_empty.mpr hne with ⟨u, hu⟩
    exact ⟨u, M.frame.sel_subset_accSet _ w hu, hS.1 _ w hu⟩
  · rintro ⟨u, huR, huφ⟩ hempty
    have hcap := hS.2.2.1 (SelectionModel.truthSet M φ g) w hempty
    have hmem : u ∈ SelectionModel.truthSet M φ g ∩ M.frame.accSet w := ⟨huφ, huR⟩
    rw [hcap] at hmem
    exact hmem

/-- Over a weakly Stalnakerian frame (`remark2SelectionFrame`), $\Box P(x)$ can hold at a world
even when $R(w) \not\subseteq [P(x)]^g$. -/
theorem exists_weaklyStalnakerian_nec_not_accSet_subset :
    ∃ (M : ConditionalLogic.SelectionStructure.{0, 0}) (w : M.frame.World)
      (g : VarAssignment M.frame.Domain),
      M.frame.IsWeaklyStalnakerian ∧
        SelectionModel.Satisfies M w g (.nec (.predF 0) : Formula .base) ∧
        ¬ M.frame.accSet w ⊆ SelectionModel.truthSet M (.predF 0 : Formula .base) g := by
  classical
  let w0 : remark2SelectionFrame.World := false
  let w1 : remark2SelectionFrame.World := true
  let g0 : VarAssignment remark2SelectionFrame.Domain := fun _ ↦ ()
  let interp : PredicateInterp remark2SelectionFrame.World remark2SelectionFrame.Domain :=
    fun n i u ↦
      if n = 1 ∧ i = 0 ∧ u = w0 then Set.univ else ∅
  let M0 : ConditionalLogic.SelectionStructure.{0, 0} := ⟨remark2SelectionFrame, interp⟩
  refine ⟨M0, w0, g0,
    remark2SelectionFrame_weaklyStalnakerian_not_stalnakerian.2.1, ?_, ?_⟩
  · rw [Formula.nec_def, SelectionModel.satisfies_would, SelectionModel.truthSet_bot]
    intro _ hu
    have hneg : w0 ∈ SelectionModel.truthSet M0 (.neg (.predF 0)) g0 := hu.2
    rw [SelectionModel.mem_truthSet_iff, SelectionModel.satisfies_neg] at hneg
    refine False.elim (hneg ?_)
    rw [Formula.predF_def, Formula.unaryPred_def, SelectionModel.satisfies_pred]
    simp [M0, interp]
  · intro hsub
    have htrue : w1 ∈ SelectionModel.truthSet M0 (.predF 0 : Formula .base) g0 :=
      hsub ((remark2SelectionFrame.mem_accSet_iff w0 w1).mpr trivial)
    rw [SelectionModel.mem_truthSet_iff, Formula.predF_def, Formula.unaryPred_def,
      SelectionModel.satisfies_pred] at htrue
    have hne : w1 ≠ w0 := by
      change (true : Bool) ≠ false
      decide
    simp [M0, interp, hne] at htrue

/-- Satisfaction at a world $\mathcal{M}, w \Vdash \phi$: holds for every variable assignment
`g`. -/
def SelectionModel.SatisfiesAtWorld {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (w : M.frame.World)
    (φ : Formula s) : Prop :=
  ∀ g : VarAssignment M.frame.Domain, SelectionModel.Satisfies M w g φ

theorem SelectionModel.satisfiesAtWorld_def {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (w : M.frame.World)
    (φ : Formula s) :
    SelectionModel.SatisfiesAtWorld M w φ =
      ∀ g : VarAssignment M.frame.Domain, SelectionModel.Satisfies M w g φ := by rfl

/-- Validity of a formula in a selection structure ($\mathcal{M} \Vdash \phi$). -/
def SelectionModel.ValidInModel {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (φ : Formula s) : Prop :=
  ∀ (w : M.frame.World) (g : VarAssignment M.frame.Domain),
    SelectionModel.Satisfies M w g φ

theorem SelectionModel.validInModel_def {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (φ : Formula s) :
    SelectionModel.ValidInModel M φ =
      ∀ (w : M.frame.World) (g : VarAssignment M.frame.Domain),
        SelectionModel.Satisfies M w g φ := by rfl

/-- Validity of a set of formulas in a selection structure ($\mathcal{M} \Vdash \Gamma$). -/
def SelectionModel.ValidSetInModel {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (Γ : Set (Formula s)) : Prop :=
  ∀ φ ∈ Γ, SelectionModel.ValidInModel M φ

theorem SelectionModel.validSetInModel_def {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (Γ : Set (Formula s)) :
    SelectionModel.ValidSetInModel M Γ = ∀ φ ∈ Γ, SelectionModel.ValidInModel M φ := by rfl

/-- Validity of a formula on a selection frame ($\mathcal{F} \Vdash \phi$). -/
def SelectionFrame.ValidOnFrame {s : LangSig}
    (F : ConditionalLogic.SelectionFrame.{u, v}) (φ : Formula s) : Prop :=
  ∀ interp : PredicateInterp F.World F.Domain,
    SelectionModel.ValidInModel ⟨F, interp⟩ φ

theorem SelectionFrame.validOnFrame_def {s : LangSig}
    (F : ConditionalLogic.SelectionFrame.{u, v}) (φ : Formula s) :
    SelectionFrame.ValidOnFrame F φ =
      ∀ interp : PredicateInterp F.World F.Domain,
        SelectionModel.ValidInModel ⟨F, interp⟩ φ := by rfl

/-- Validity of a set of formulas on a selection frame ($\mathcal{F} \Vdash \Gamma$). -/
def SelectionFrame.ValidSetOnFrame {s : LangSig}
    (F : ConditionalLogic.SelectionFrame.{u, v}) (Γ : Set (Formula s)) : Prop :=
  ∀ φ ∈ Γ, SelectionFrame.ValidOnFrame F φ

theorem SelectionFrame.validSetOnFrame_def {s : LangSig}
    (F : ConditionalLogic.SelectionFrame.{u, v}) (Γ : Set (Formula s)) :
    SelectionFrame.ValidSetOnFrame F Γ = ∀ φ ∈ Γ, SelectionFrame.ValidOnFrame F φ := by rfl

/-- Validity of a set of formulas in a class of selection frames ($\mathcal{C} \Vdash \Gamma$). -/
def ValidInClass {s : LangSig} (C : Set (ConditionalLogic.SelectionFrame.{u, v}))
    (Γ : Set (Formula s)) : Prop :=
  ∀ F ∈ C, SelectionFrame.ValidSetOnFrame F Γ

theorem validInClass_def {s : LangSig} (C : Set (ConditionalLogic.SelectionFrame.{u, v}))
    (Γ : Set (Formula s)) :
    ValidInClass C Γ = ∀ F ∈ C, SelectionFrame.ValidSetOnFrame F Γ := by rfl

/-- The logic $\mathsf{L}(\mathcal{C})$ of a class of selection frames $\mathcal{C}$: the set
of all formulas valid on every frame in $\mathcal{C}$. -/
def logicOfClass {s : LangSig} (C : Set (ConditionalLogic.SelectionFrame.{u, v})) :
    Set (Formula s) :=
  {φ | ∀ F ∈ C, SelectionFrame.ValidOnFrame F φ}

@[simp]
theorem mem_logicOfClass_iff {s : LangSig}
    {C : Set (ConditionalLogic.SelectionFrame.{u, v})} {φ : Formula s} :
    φ ∈ logicOfClass C ↔ ∀ F ∈ C, SelectionFrame.ValidOnFrame F φ := by rfl

/-- Selection-frame incompleteness of a logic `L : Set (Formula s)` at universes `(u, v)`:
`L ≠ logicOfClass C` for every class `C : Set (ConditionalLogic.SelectionFrame.{u, v})`. -/
def IsSelectionFrameIncomplete {s : LangSig} (L : Set (Formula s)) : Prop :=
  ∀ C : Set (ConditionalLogic.SelectionFrame.{u, v}), L ≠ logicOfClass C

theorem isSelectionFrameIncomplete_def {s : LangSig} (L : Set (Formula s)) :
    IsSelectionFrameIncomplete.{u, v} L =
      ∀ C : Set (ConditionalLogic.SelectionFrame.{u, v}), L ≠ logicOfClass C := by rfl

/-! ### Canonical Bridge to `ConditionalLogic.CondFormula` -/

/-- Canonical translation from base-language formulas `Formula .base` to
`ConditionalLogic.CondFormula`. -/
def formulaBaseToCondFormula : Formula .base → ConditionalLogic.CondFormula
  | .pred n i xs => .atom n i xs
  | .extra a => nomatch a
  | .neg φ => .neg (formulaBaseToCondFormula φ)
  | .imp φ ψ => .imp (formulaBaseToCondFormula φ) (formulaBaseToCondFormula ψ)
  | .would φ ψ => .cond (formulaBaseToCondFormula φ) (formulaBaseToCondFormula ψ)
  | .all x φ => .all x (formulaBaseToCondFormula φ)

@[simp]
theorem formulaBaseToCondFormula_pred (n i : ℕ) (xs : Fin n → ℕ) :
    formulaBaseToCondFormula (.pred n i xs) = .atom n i xs := by rfl

@[simp]
theorem formulaBaseToCondFormula_neg (φ : Formula .base) :
    formulaBaseToCondFormula (.neg φ) = .neg (formulaBaseToCondFormula φ) := by rfl

@[simp]
theorem formulaBaseToCondFormula_imp (φ ψ : Formula .base) :
    formulaBaseToCondFormula (.imp φ ψ) =
      .imp (formulaBaseToCondFormula φ) (formulaBaseToCondFormula ψ) := by rfl

@[simp]
theorem formulaBaseToCondFormula_would (φ ψ : Formula .base) :
    formulaBaseToCondFormula (.would φ ψ) =
      .cond (formulaBaseToCondFormula φ) (formulaBaseToCondFormula ψ) := by rfl

@[simp]
theorem formulaBaseToCondFormula_all (x : ℕ) (φ : Formula .base) :
    formulaBaseToCondFormula (.all x φ) = .all x (formulaBaseToCondFormula φ) := by rfl

/-- Inverse translation from `ConditionalLogic.CondFormula` to `Formula .base`. -/
def condFormulaToFormulaBase : ConditionalLogic.CondFormula → Formula .base
  | .atom n i xs => .pred n i xs
  | .neg φ => .neg (condFormulaToFormulaBase φ)
  | .imp φ ψ => .imp (condFormulaToFormulaBase φ) (condFormulaToFormulaBase ψ)
  | .cond φ ψ => .would (condFormulaToFormulaBase φ) (condFormulaToFormulaBase ψ)
  | .all x φ => .all x (condFormulaToFormulaBase φ)

@[simp]
theorem condFormulaToFormulaBase_atom (n i : ℕ) (xs : Fin n → ℕ) :
    condFormulaToFormulaBase (.atom n i xs) = .pred n i xs := by rfl

@[simp]
theorem condFormulaToFormulaBase_neg (φ : ConditionalLogic.CondFormula) :
    condFormulaToFormulaBase (.neg φ) = .neg (condFormulaToFormulaBase φ) := by rfl

@[simp]
theorem condFormulaToFormulaBase_imp (φ ψ : ConditionalLogic.CondFormula) :
    condFormulaToFormulaBase (.imp φ ψ) =
      .imp (condFormulaToFormulaBase φ) (condFormulaToFormulaBase ψ) := by rfl

@[simp]
theorem condFormulaToFormulaBase_cond (φ ψ : ConditionalLogic.CondFormula) :
    condFormulaToFormulaBase (.cond φ ψ) =
      .would (condFormulaToFormulaBase φ) (condFormulaToFormulaBase ψ) := by rfl

@[simp]
theorem condFormulaToFormulaBase_all (x : ℕ) (φ : ConditionalLogic.CondFormula) :
    condFormulaToFormulaBase (.all x φ) = .all x (condFormulaToFormulaBase φ) := by rfl

@[simp]
theorem condFormulaToFormulaBase_formulaBaseToCondFormula (φ : Formula .base) :
    condFormulaToFormulaBase (formulaBaseToCondFormula φ) = φ := by
  induction φ with
  | pred _ _ _ => rfl
  | extra a => nomatch a
  | neg _ ih => simp [ih]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | would _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ _ ih => simp [ih]

@[simp]
theorem formulaBaseToCondFormula_condFormulaToFormulaBase (φ : ConditionalLogic.CondFormula) :
    formulaBaseToCondFormula (condFormulaToFormulaBase φ) = φ := by
  induction φ with
  | atom _ _ _ => rfl
  | neg _ ih => simp [ih]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | cond _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ _ ih => simp [ih]

/-- Canonical equivalence between `Formula .base` and `ConditionalLogic.CondFormula`. -/
def formulaBaseEquivCondFormula : Formula .base ≃ ConditionalLogic.CondFormula where
  toFun := formulaBaseToCondFormula
  invFun := condFormulaToFormulaBase
  left_inv := condFormulaToFormulaBase_formulaBaseToCondFormula
  right_inv := formulaBaseToCondFormula_condFormulaToFormulaBase

@[simp]
theorem formulaBaseEquivCondFormula_apply (φ : Formula .base) :
    formulaBaseEquivCondFormula φ = formulaBaseToCondFormula φ := by rfl

@[simp]
theorem formulaBaseEquivCondFormula_symm_apply (φ : ConditionalLogic.CondFormula) :
    formulaBaseEquivCondFormula.symm φ = condFormulaToFormulaBase φ := by rfl

/-- Pointwise satisfaction agrees across the translation `formulaBaseToCondFormula`. -/
theorem satisfies_formulaBaseToCondFormula_iff
    (M : ConditionalLogic.SelectionStructure.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (φ : Formula .base) :
    (formulaBaseToCondFormula φ).Satisfies M w g ↔ SelectionModel.Satisfies M w g φ := by
  induction φ generalizing w g with
  | pred n i xs =>
      simp only [formulaBaseToCondFormula_pred, ConditionalLogic.CondFormula.satisfies_atom,
        SelectionModel.satisfies_pred]
  | extra a => nomatch a
  | neg _ ih =>
      simp only [formulaBaseToCondFormula_neg, ConditionalLogic.CondFormula.satisfies_neg,
        SelectionModel.satisfies_neg, ih]
  | imp _ _ ih₁ ih₂ =>
      simp only [formulaBaseToCondFormula_imp, ConditionalLogic.CondFormula.satisfies_imp,
        SelectionModel.satisfies_imp, ih₁, ih₂]
  | would φ ψ ih₁ ih₂ =>
      have h₁ :
          (formulaBaseToCondFormula φ).truthSet M g = SelectionModel.truthSet M φ g := by
        ext u
        simp only [ConditionalLogic.CondFormula.mem_truthSet_iff,
          SelectionModel.mem_truthSet_iff, ih₁]
      have h₂ :
          (formulaBaseToCondFormula ψ).truthSet M g = SelectionModel.truthSet M ψ g := by
        ext u
        simp only [ConditionalLogic.CondFormula.mem_truthSet_iff,
          SelectionModel.mem_truthSet_iff, ih₂]
      simp only [formulaBaseToCondFormula_would, ConditionalLogic.CondFormula.satisfies_cond,
        SelectionModel.satisfies_would, h₁, h₂]
  | all x _ ih =>
      simp only [formulaBaseToCondFormula_all, ConditionalLogic.CondFormula.satisfies_all,
        SelectionModel.satisfies_all]
      exact forall₂_congr fun a _ ↦ ih w (Function.update g x a)

/-- Frame validity agrees across the translation `formulaBaseToCondFormula`. -/
theorem validOnFrame_iff_valid_formulaBaseToCondFormula
    (F : ConditionalLogic.SelectionFrame.{u, v}) (φ : Formula .base) :
    SelectionFrame.ValidOnFrame F φ ↔ F.Valid (formulaBaseToCondFormula φ) := by
  rw [SelectionFrame.validOnFrame_def, ConditionalLogic.SelectionFrame.valid_iff]
  refine forall_congr' fun interp ↦ ?_
  rw [SelectionModel.validInModel_def]
  exact forall₂_congr fun w g ↦
    (satisfies_formulaBaseToCondFormula_iff ⟨F, interp⟩ w g φ).symm

/-- Selection-frame incompleteness of a base-language logic `L` is equivalent to
`ConditionalLogic.IsFrameIncomplete` of its image under `formulaBaseToCondFormula`. -/
theorem isSelectionFrameIncomplete_iff_condFormula {L : Set (Formula .base)} :
    IsSelectionFrameIncomplete.{u, v} L ↔
      ConditionalLogic.IsFrameIncomplete.{u, v} (formulaBaseToCondFormula '' L) := by
  have himg : ∀ C : Set ConditionalLogic.SelectionFrame.{u, v},
      formulaBaseToCondFormula '' logicOfClass C = ConditionalLogic.logicOf.{u, v} C := by
    intro C
    ext ψ
    simp only [Set.mem_image, mem_logicOfClass_iff, ConditionalLogic.mem_logicOf_iff]
    constructor
    · rintro ⟨φ, hφ, rfl⟩ F hFC
      exact (validOnFrame_iff_valid_formulaBaseToCondFormula F φ).mp (hφ F hFC)
    · intro hψ
      refine ⟨condFormulaToFormulaBase ψ, fun F hFC ↦ ?_,
        formulaBaseToCondFormula_condFormulaToFormulaBase ψ⟩
      rw [validOnFrame_iff_valid_formulaBaseToCondFormula,
        formulaBaseToCondFormula_condFormulaToFormulaBase]
      exact hψ F hFC
  rw [isSelectionFrameIncomplete_def, ConditionalLogic.isFrameIncomplete_iff.{u, v},
    ConditionalLogic.isFrameComplete_iff.{u, v}, not_exists]
  simp only [ne_eq]
  refine forall_congr' fun C ↦ not_congr ?_
  rw [← himg C]
  exact (Set.image_injective.mpr formulaBaseEquivCondFormula.injective).eq_iff.symm

end Papers.arxiv_2602_04073
