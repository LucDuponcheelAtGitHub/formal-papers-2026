module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borja Sierra Miranda, Yunsong Wang, and
   Lukas Zenger, "Proof Theory for Non-Contingency Logic", arXiv:2609.38975,
   https://arxiv.org/abs/2609.38975. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38975.Prerequisites.Logic.Modal.PathConditions
public import Papers.arxiv_2609_38975.NonContingency
import Mathlib.Data.Finset.Prod

/-!
# Labelled Sequent Calculi for Non-Contingency Logic over Generalized Path Conditions

Formalization of Generalized Path Condition (GPC) frame classes, non-normality of
$\mathbf{NCL}_{\mathbf{G}}$, labelled sequents and their relational Kripke semantics, induced
frames and grammar-theoretic frame closures, control saturation, and the labelled sequent
calculi $\mathrm{NCL}_{\mathbf{G}}$ with local soundness and soundness:
- GPC frame classes `gpcFrameClass`, logics `nclLogic`, standard modal frame class
  identifications (`gpcFrameClass_empty`, `gpcFrameClass_singleton_nil`,
  `gpcFrameClass_singleton_fwd_fwd`, `gpcFrameClass_singleton_bwd`, `gpcFrameClass_s4`,
  `gpcFrameClass_s5`), and non-normality `nonNormality_nclLogic`.
- Labelled sequent syntax (`RelAtom`, `LabelledFormula`, `Control`, `Sequent`), label variable
  sets (`Control.vars`, `Sequent.vars`), and forcing semantics (`ForcesAtom`, `ForcesLabelled`,
  `Sequent.TrueIn`, `Sequent.ValidOver`, `Sequent.FalsifiableOver`).
- Induced relational frames (`Sequent.inducedRel`, `Sequent.inducedFrame`), grammar-theoretic
  closures (`Sequent.closeRel`, `Sequent.closeFrame`), GPC-frame soundness and idempotence
  (`Sequent.isGpcFrame_closeRel`, `Sequent.closeFrame_mem_gpcFrameClass`,
  `Sequent.closeRel_closeSequent`, `Sequent.closeControl_idempotent`), control saturation
  (`Sequent.closeControl`, `Sequent.closeSequent`), and benchmark instantiations
  (`Sequent.closeControl_empty`, `Sequent.mem_closeControl_singleton_nil_iff`).
- Labelled sequent calculus $\mathrm{NCL}_{\mathbf{G}}$ (`succFormulae`, `ProofTree`, `Provable`),
  local soundness of structural and logical rules (`localSoundness_gpcRule`, `localSoundness_bot`,
  `localSoundness_id`, `localSoundness_impL`, `localSoundness_impR`, `localSoundness_nonContL`,
  `localSoundness_nonContR`), and global soundness (`soundness`).

## Main declarations

- `gpcFrameClass`, `nclLogic`, `gpcFrameClass_empty`, `gpcFrameClass_singleton_nil`,
  `gpcFrameClass_singleton_fwd_fwd`, `gpcFrameClass_singleton_bwd`, `gpcFrameClass_s4`,
  `gpcFrameClass_s5`, `nonNormality_nclLogic`
- `RelAtom`, `LabelledFormula`, `Control`, `Sequent`, `Control.vars`, `Sequent.vars`
- `ForcesAtom`, `ForcesLabelled`, `Sequent.TrueIn`, `Sequent.ValidOver`,
  `Sequent.FalsifiableOver`
- `Sequent.inducedRel`, `Sequent.inducedFrame`, `Sequent.closeRel`, `Sequent.closeFrame`,
  `Sequent.isGpcFrame_closeRel`, `Sequent.closeFrame_mem_gpcFrameClass`,
  `Sequent.closeRel_closeSequent`, `Sequent.closeControl_idempotent`, `Sequent.closeControl`,
  `Sequent.closeSequent`, `Sequent.closeControl_empty`,
  `Sequent.mem_closeControl_singleton_nil_iff`
- `succFormulae`, `ProofTree`, `Provable`, `localSoundness_gpcRule`, `localSoundness_bot`,
  `localSoundness_id`, `localSoundness_impL`, `localSoundness_impR`, `localSoundness_nonContL`,
  `localSoundness_nonContR`, `soundness`

## Source correspondence

- `Conference_Final_Version.tex` (Section 2, Definitions 4–5, Example 1, Lemma 3): GPC frame classes
  $\mathscr{F}_{\mathbf{G}}$, logics $\mathbf{NCL}_{\mathbf{G}}$, standard frame
  correspondences, and non-normality of $\mathbf{NCL}_{\mathbf{G}}$.
- `Conference_Final_Version.tex` (Section 3, Definitions 6–11, Lemmas 4–7, Example 2, Theorem 1):
  relational atoms, controls, labelled formulas, sequents, sequent semantics, induced frames,
  grammar closures, control saturation, calculus $\mathrm{NCL}_{\mathbf{G}}$, local soundness, and
  soundness.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_38975

universe u v w

/-! ### GPC Frame Classes and Non-Normality of $\mathbf{NCL}_{\mathbf{G}}$ -/

section GpcFrameClasses

/-- Class $\mathscr{F}_{\mathbf{G}}$ of Kripke frames satisfying every generalized path condition
in a finite set `G : Finset SetRel.PathWord`. -/
def gpcFrameClass (G : Finset SetRel.PathWord) : Set KripkeFrame.{w} :=
  {F | F.rel.IsGpcFrame (G : Set SetRel.PathWord)}

/-- Definitional expansion of `gpcFrameClass`. -/
lemma gpcFrameClass_def (G : Finset SetRel.PathWord) :
    (gpcFrameClass.{w} G : Set KripkeFrame.{w}) =
      {F | F.rel.IsGpcFrame (G : Set SetRel.PathWord)} := by rfl

/-- Membership characterization for `gpcFrameClass`. -/
@[simp, grind =] theorem mem_gpcFrameClass_iff {G : Finset SetRel.PathWord}
    {F : KripkeFrame.{w}} :
    F ∈ (gpcFrameClass.{w} G : Set KripkeFrame.{w}) ↔
      F.rel.IsGpcFrame (G : Set SetRel.PathWord) := Iff.rfl

/-- Non-contingency logic $\mathbf{NCL}_{\mathbf{G}}$ of a finite set `G` of generalized path
conditions: the set of $\mathcal{L}_{\mathsf{NCL}}$-formulas valid over `gpcFrameClass G`. -/
def nclLogic {K : Type u} (G : Finset SetRel.PathWord) : Set (NclFormula K) :=
  {φ | φ.ValidOver (gpcFrameClass.{w} G)}

/-- Definitional expansion of `nclLogic`. -/
lemma nclLogic_def {K : Type u} (G : Finset SetRel.PathWord) :
    (nclLogic.{u, w} G : Set (NclFormula K)) =
      {φ | φ.ValidOver (gpcFrameClass.{w} G)} := by rfl

/-- Membership characterization for `nclLogic`. -/
@[simp, grind =] theorem mem_nclLogic_iff {K : Type u} {G : Finset SetRel.PathWord}
    {φ : NclFormula K} :
    φ ∈ (nclLogic.{u, w} G : Set (NclFormula K)) ↔
      φ.ValidOver (gpcFrameClass.{w} G) := Iff.rfl

/-- The empty set of generalized path conditions characterizes all Kripke frames. -/
@[simp, grind =] theorem gpcFrameClass_empty :
    (gpcFrameClass.{w} ∅ : Set KripkeFrame.{w}) = Set.univ := by
  ext F
  simp only [mem_gpcFrameClass_iff, Finset.coe_empty, SetRel.isGpcFrame_iff,
    Set.mem_empty_iff_false, false_implies, implies_true, Set.mem_univ]

/-- The singleton empty-word condition `{[]}` characterizes reflexive Kripke frames. -/
@[simp, grind =] theorem gpcFrameClass_singleton_nil :
    (gpcFrameClass.{w} {[]} : Set KripkeFrame.{w}) = KripkeFrame.reflexiveFrames := by
  ext F
  simp only [mem_gpcFrameClass_iff, Finset.coe_singleton, SetRel.isGpcFrame_iff,
    Set.mem_singleton_iff, forall_eq, SetRel.gpcSatisfied_nil_iff,
    KripkeFrame.mem_reflexiveFrames_iff]

/-- The singleton two-step forward condition `{[.fwd, .fwd]}` characterizes transitive Kripke
frames. -/
@[simp, grind =] theorem gpcFrameClass_singleton_fwd_fwd :
    (gpcFrameClass.{w} {[.fwd, .fwd]} : Set KripkeFrame.{w}) = KripkeFrame.transitiveFrames := by
  ext F
  simp only [mem_gpcFrameClass_iff, Finset.coe_singleton, SetRel.isGpcFrame_iff,
    Set.mem_singleton_iff, forall_eq, SetRel.gpcSatisfied_fwd_fwd_iff,
    KripkeFrame.mem_transitiveFrames_iff]

/-- The singleton backward-step condition `{[.bwd]}` characterizes symmetric Kripke frames. -/
@[simp, grind =] theorem gpcFrameClass_singleton_bwd :
    (gpcFrameClass.{w} {[.bwd]} : Set KripkeFrame.{w}) = KripkeFrame.symmetricFrames := by
  ext F
  simp only [mem_gpcFrameClass_iff, Finset.coe_singleton, SetRel.isGpcFrame_iff,
    Set.mem_singleton_iff, forall_eq, SetRel.gpcSatisfied_bwd_iff,
    KripkeFrame.mem_symmetricFrames_iff]

/-- The generalized path conditions `{[], [.fwd, .fwd]}` characterize $\mathbf{S4}$-frames. -/
@[simp, grind =] theorem gpcFrameClass_s4 :
    (gpcFrameClass.{w} {[], [.fwd, .fwd]} : Set KripkeFrame.{w}) = KripkeFrame.s4Frames := by
  ext F
  simp only [mem_gpcFrameClass_iff, Finset.coe_insert, Finset.coe_singleton,
    SetRel.isGpcFrame_iff, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, SetRel.gpcSatisfied_nil_iff, SetRel.gpcSatisfied_fwd_fwd_iff,
    KripkeFrame.mem_s4Frames_iff]

/-- The generalized path conditions `{[], [.fwd, .fwd], [.bwd]}` characterize
$\mathbf{S5}$-frames. -/
@[simp, grind =] theorem gpcFrameClass_s5 :
    (gpcFrameClass.{w} {[], [.fwd, .fwd], [.bwd]} : Set KripkeFrame.{w}) =
      KripkeFrame.s5Frames := by
  ext F
  simp only [mem_gpcFrameClass_iff, Finset.coe_insert, Finset.coe_singleton,
    SetRel.isGpcFrame_iff, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, SetRel.gpcSatisfied_nil_iff, SetRel.gpcSatisfied_fwd_fwd_iff,
    SetRel.gpcSatisfied_bwd_iff, KripkeFrame.mem_s5Frames_iff]

/-- For every finite set `G` of generalized path conditions and distinct propositional variables
`p ≠ q`, the K-distribution axiom $\K(p \to q) \to (\K p \to \K q)$ does not belong to
`nclLogic G`, as witnessed by the universal three-world Kripke model. -/
theorem nonNormality_nclLogic {K : Type u} (G : Finset SetRel.PathWord) {p q : K}
    (hpq : p ≠ q) :
    (((NclFormula.var p).imp (.var q)).nonCont.imp
      ((NclFormula.var p).nonCont.imp (NclFormula.var q).nonCont)) ∉
      (nclLogic.{u, w} G) := by
  classical
  let W := ULift.{w} (Fin 3)
  let F : KripkeFrame.{w} := { carrier := W, nonempty := ⟨ULift.up 0⟩, rel := Set.univ }
  let M : KripkeModel.{u, w} K := ⟨F, fun k ↦ if k = q then {ULift.up 2} else ∅⟩
  have hF : F ∈ (gpcFrameClass.{w} G : Set KripkeFrame.{w}) :=
    mem_gpcFrameClass_iff.mpr (SetRel.isGpcFrame_iff_forall_wordRel_subset.mpr fun α _ ↦
      SetRel.wordRel_univ_subset α)
  intro hmem
  have himp := NclFormula.validOver_iff.mp (mem_nclLogic_iff.mp hmem) M hF (ULift.up 0)
  simp only [NclFormula.forces_imp] at himp
  have hpq_nc : M.Forces (ULift.up 0) ((NclFormula.var p).imp (.var q)).nonCont := by
    rw [NclFormula.forces_nonCont]
    refine Or.inl fun v _ ↦ NclFormula.forces_imp.mpr fun hpv ↦ ?_
    simp [M, hpq] at hpv
  have hp_nc : M.Forces (ULift.up 0) (NclFormula.var p).nonCont := by
    rw [NclFormula.forces_nonCont]
    refine Or.inr fun v _ hpv ↦ ?_
    simp [M, hpq] at hpv
  have hq_not : ¬ M.Forces (ULift.up 0) (NclFormula.var q).nonCont := by
    rw [NclFormula.forces_nonCont_iff_forall_iff]
    intro hiff
    have hmem1 : M.Forces (ULift.up 1) (NclFormula.var q) :=
      (hiff (ULift.up 1) (ULift.up 2) trivial trivial).mpr (by simp [M])
    simp only [NclFormula.forces_var, ↓reduceIte, Set.mem_singleton_iff, M] at hmem1
    exact absurd (ULift.up.inj hmem1) (by decide)
  exact hq_not (himp hpq_nc hp_nc)

end GpcFrameClasses

/-! ### Labelled Sequents and Relational Kripke Semantics -/

section LabelledSequents

variable {V : Type v} {K : Type u}

/-- Relational atom $\mathsf{x} \mathrel{\mathsf{R}} \mathsf{y}$ between two label variables. -/
@[ext] structure RelAtom (V : Type v) where
  /-- Source label variable. -/
  lhs : V
  /-- Target label variable. -/
  rhs : V
  deriving DecidableEq, Repr

/-- Labelled formula $\mathsf{x} : \varphi$ pairing a label variable with an
$\mathcal{L}_{\mathsf{NCL}}$-formula. -/
@[ext] structure LabelledFormula (V : Type v) (K : Type u) where
  /-- World label variable. -/
  label : V
  /-- Formula evaluated at the world assigned to `label`. -/
  formula : NclFormula K
  deriving DecidableEq, Repr

/-- Relational control $\Omega$: a finite set of relational atoms. -/
abbrev Control (V : Type v) := Finset (RelAtom V)

/-- Labelled sequent $\Omega \dashv \Gamma \Rightarrow \Delta$ consisting of a relational control
`control`, an antecedent `ant`, and a consequent `succ`. -/
@[ext] structure Sequent (V : Type v) (K : Type u) where
  /-- Relational control $\Omega$. -/
  control : Control V
  /-- Antecedent $\Gamma$ of labelled formulas. -/
  ant : Finset (LabelledFormula V K)
  /-- Consequent $\Delta$ of labelled formulas. -/
  succ : Finset (LabelledFormula V K)
  deriving DecidableEq

/-- Set of label variables occurring in a relational control `Ω`. -/
def Control.vars [DecidableEq V] (Ω : Control V) : Finset V :=
  Ω.biUnion fun a ↦ {a.lhs, a.rhs}

/-- Definitional expansion of `Control.vars`. -/
lemma Control.vars_def [DecidableEq V] (Ω : Control V) :
    Ω.vars = Ω.biUnion fun a ↦ {a.lhs, a.rhs} := by rfl

/-- Membership characterization for `Control.vars`. -/
@[simp, grind =] theorem mem_control_vars_iff [DecidableEq V] {Ω : Control V} {x : V} :
    x ∈ Ω.vars ↔ ∃ a ∈ Ω, x = a.lhs ∨ x = a.rhs := by
  simp [Control.vars_def]

/-- The left-hand variable of a relational atom in `Ω` belongs to `Ω.vars`. -/
theorem lhs_mem_vars [DecidableEq V] {Ω : Control V} {a : RelAtom V} (ha : a ∈ Ω) :
    a.lhs ∈ Ω.vars :=
  mem_control_vars_iff.mpr ⟨a, ha, Or.inl rfl⟩

/-- The right-hand variable of a relational atom in `Ω` belongs to `Ω.vars`. -/
theorem rhs_mem_vars [DecidableEq V] {Ω : Control V} {a : RelAtom V} (ha : a ∈ Ω) :
    a.rhs ∈ Ω.vars :=
  mem_control_vars_iff.mpr ⟨a, ha, Or.inr rfl⟩

/-- Set $\mathrm{Var}(\sigma)$ of all label variables occurring in the control, antecedent, or
consequent of a sequent `σ`. -/
def Sequent.vars [DecidableEq V] (σ : Sequent V K) : Finset V :=
  σ.control.vars ∪ σ.ant.image LabelledFormula.label ∪ σ.succ.image LabelledFormula.label

/-- Definitional expansion of `Sequent.vars`. -/
lemma Sequent.vars_def [DecidableEq V] (σ : Sequent V K) :
    σ.vars =
      σ.control.vars ∪ σ.ant.image LabelledFormula.label ∪
        σ.succ.image LabelledFormula.label := by rfl

/-- Membership characterization for `Sequent.vars`. -/
@[simp, grind =] theorem mem_sequent_vars_iff [DecidableEq V] {σ : Sequent V K} {x : V} :
    x ∈ σ.vars ↔
      (∃ a ∈ σ.control, x = a.lhs ∨ x = a.rhs) ∨
        (∃ f ∈ σ.ant, f.label = x) ∨ (∃ f ∈ σ.succ, f.label = x) := by
  rw [Sequent.vars_def]
  simp only [Finset.mem_union, mem_control_vars_iff, Finset.mem_image]
  exact or_assoc

/-- The label of an antecedent formula belongs to `σ.vars`. -/
theorem ant_label_mem_vars [DecidableEq V] {σ : Sequent V K}
    {f : LabelledFormula V K} (hf : f ∈ σ.ant) :
    f.label ∈ σ.vars :=
  mem_sequent_vars_iff.mpr (Or.inr (Or.inl ⟨f, hf, rfl⟩))

/-- The label of a consequent formula belongs to `σ.vars`. -/
theorem succ_label_mem_vars [DecidableEq V] {σ : Sequent V K}
    {f : LabelledFormula V K} (hf : f ∈ σ.succ) :
    f.label ∈ σ.vars :=
  mem_sequent_vars_iff.mpr (Or.inr (Or.inr ⟨f, hf, rfl⟩))

/-- Left-hand variable of a control atom in `σ` belongs to `σ.vars`. -/
theorem control_lhs_mem_vars [DecidableEq V] {σ : Sequent V K}
    {a : RelAtom V} (ha : a ∈ σ.control) :
    a.lhs ∈ σ.vars :=
  mem_sequent_vars_iff.mpr (Or.inl ⟨a, ha, Or.inl rfl⟩)

/-- Right-hand variable of a control atom in `σ` belongs to `σ.vars`. -/
theorem control_rhs_mem_vars [DecidableEq V] {σ : Sequent V K}
    {a : RelAtom V} (ha : a ∈ σ.control) :
    a.rhs ∈ σ.vars :=
  mem_sequent_vars_iff.mpr (Or.inl ⟨a, ha, Or.inr rfl⟩)

/-- Satisfaction $\mathcal{M}, \lambda \Vdash \mathsf{x} \mathrel{\mathsf{R}} \mathsf{y}$ of a
relational atom in a Kripke model `M` under a variable assignment `assignment`. -/
def ForcesAtom (M : KripkeModel.{u, w} K) (assignment : V → M.carrier) (a : RelAtom V) : Prop :=
  (assignment a.lhs, assignment a.rhs) ∈ M.rel

/-- Definitional expansion of `ForcesAtom`. -/
lemma forcesAtom_def (M : KripkeModel.{u, w} K) (assignment : V → M.carrier) (a : RelAtom V) :
    ForcesAtom M assignment a = ((assignment a.lhs, assignment a.rhs) ∈ M.rel) := by rfl

/-- Unfolding characterization of `ForcesAtom`. -/
@[simp, grind =] theorem forcesAtom_iff {M : KripkeModel.{u, w} K}
    {assignment : V → M.carrier} {a : RelAtom V} :
    ForcesAtom M assignment a ↔ (assignment a.lhs, assignment a.rhs) ∈ M.rel := Iff.rfl

/-- Satisfaction $\mathcal{M}, \lambda \Vdash \mathsf{x} : \varphi$ of a labelled formula in a
Kripke model `M` under a variable assignment `assignment`. -/
def ForcesLabelled (M : KripkeModel.{u, w} K) (assignment : V → M.carrier)
    (f : LabelledFormula V K) : Prop :=
  M.Forces (assignment f.label) f.formula

/-- Definitional expansion of `ForcesLabelled`. -/
lemma forcesLabelled_def (M : KripkeModel.{u, w} K) (assignment : V → M.carrier)
    (f : LabelledFormula V K) :
    ForcesLabelled M assignment f = M.Forces (assignment f.label) f.formula := by rfl

/-- Unfolding characterization of `ForcesLabelled`. -/
@[simp, grind =] theorem forcesLabelled_iff {M : KripkeModel.{u, w} K}
    {assignment : V → M.carrier} {f : LabelledFormula V K} :
    ForcesLabelled M assignment f ↔ M.Forces (assignment f.label) f.formula := Iff.rfl

/-- Sequent truth $\mathcal{M}, \lambda \Vdash \sigma$: whenever every relational atom in
`σ.control` and every labelled formula in `σ.ant` hold under `assignment` in `M`, some labelled
formula in `σ.succ` holds under `assignment` in `M`. -/
def Sequent.TrueIn (σ : Sequent V K) (M : KripkeModel.{u, w} K)
    (assignment : V → M.carrier) : Prop :=
  (∀ a ∈ σ.control, ForcesAtom M assignment a) →
    (∀ f ∈ σ.ant, ForcesLabelled M assignment f) →
      ∃ g ∈ σ.succ, ForcesLabelled M assignment g

/-- Definitional expansion of `Sequent.TrueIn`. -/
lemma Sequent.trueIn_def (σ : Sequent V K) (M : KripkeModel.{u, w} K)
    (assignment : V → M.carrier) :
    σ.TrueIn M assignment =
      ((∀ a ∈ σ.control, ForcesAtom M assignment a) →
        (∀ f ∈ σ.ant, ForcesLabelled M assignment f) →
          ∃ g ∈ σ.succ, ForcesLabelled M assignment g) := by rfl

/-- Unfolding characterization of `Sequent.TrueIn`. -/
@[simp, grind =] theorem Sequent.trueIn_iff {σ : Sequent V K} {M : KripkeModel.{u, w} K}
    {assignment : V → M.carrier} :
    σ.TrueIn M assignment ↔
      ((∀ a ∈ σ.control, (assignment a.lhs, assignment a.rhs) ∈ M.rel) →
        (∀ f ∈ σ.ant, M.Forces (assignment f.label) f.formula) →
          ∃ g ∈ σ.succ, M.Forces (assignment g.label) g.formula) := Iff.rfl

/-- Validity of a sequent `σ` over a frame class `Fr`: `σ` is true in every model based on a
frame in `Fr` under every variable assignment. -/
def Sequent.ValidOver (σ : Sequent V K) (Fr : Set KripkeFrame.{w}) : Prop :=
  ∀ (M : KripkeModel.{u, w} K), M.toKripkeFrame ∈ Fr →
    ∀ assignment : V → M.carrier, σ.TrueIn M assignment

/-- Definitional expansion of `Sequent.ValidOver`. -/
lemma Sequent.validOver_def (σ : Sequent V K) (Fr : Set KripkeFrame.{w}) :
    σ.ValidOver Fr =
      ∀ (M : KripkeModel.{u, w} K), M.toKripkeFrame ∈ Fr →
        ∀ assignment : V → M.carrier, σ.TrueIn M assignment := by rfl

/-- Unfolding characterization of `Sequent.ValidOver`. -/
@[simp, grind =] theorem Sequent.validOver_iff {σ : Sequent V K} {Fr : Set KripkeFrame.{w}} :
    σ.ValidOver Fr ↔
      ∀ (M : KripkeModel.{u, w} K), M.toKripkeFrame ∈ Fr →
        ∀ assignment : V → M.carrier,
          (∀ a ∈ σ.control, (assignment a.lhs, assignment a.rhs) ∈ M.rel) →
            (∀ f ∈ σ.ant, M.Forces (assignment f.label) f.formula) →
              ∃ g ∈ σ.succ, M.Forces (assignment g.label) g.formula := Iff.rfl

/-- Falsifiability of a sequent `σ` over a frame class `Fr`: `σ` is not valid over `Fr`. -/
def Sequent.FalsifiableOver (σ : Sequent V K) (Fr : Set KripkeFrame.{w}) : Prop :=
  ¬ σ.ValidOver Fr

/-- Definitional expansion of `Sequent.FalsifiableOver`. -/
lemma Sequent.falsifiableOver_def (σ : Sequent V K) (Fr : Set KripkeFrame.{w}) :
    σ.FalsifiableOver Fr = ¬ σ.ValidOver Fr := by rfl

/-- Unfolding characterization of `Sequent.FalsifiableOver`. -/
@[simp, grind =] theorem Sequent.falsifiableOver_iff {σ : Sequent V K}
    {Fr : Set KripkeFrame.{w}} :
    σ.FalsifiableOver Fr ↔
      ∃ (M : KripkeModel.{u, w} K), M.toKripkeFrame ∈ Fr ∧
        ∃ assignment : V → M.carrier,
          (∀ a ∈ σ.control, (assignment a.lhs, assignment a.rhs) ∈ M.rel) ∧
            (∀ f ∈ σ.ant, M.Forces (assignment f.label) f.formula) ∧
              (∀ g ∈ σ.succ, ¬ M.Forces (assignment g.label) g.formula) := by
  rw [Sequent.falsifiableOver_def, Sequent.validOver_iff]
  push Not
  rfl

/-- Negated-validity characterization of `Sequent.FalsifiableOver`. -/
theorem Sequent.falsifiableOver_iff_not_validOver {σ : Sequent V K}
    {Fr : Set KripkeFrame.{w}} :
    σ.FalsifiableOver Fr ↔ ¬ σ.ValidOver Fr := Iff.rfl

end LabelledSequents

/-! ### Induced Frames, Grammar-Theoretic Closures, and Control Saturation -/

section InducedFramesAndClosures

variable {V : Type v} {K : Type u}

/-- Induced binary accessibility relation $\mathcal{R}$ on $\mathrm{Var}(\sigma)$ defined by
$\mathsf{x} \mathrel{\mathcal{R}} \mathsf{y} \iff (\mathsf{x} \mathrel{\mathsf{R}} \mathsf{y})
\in \sigma_c$. -/
def Sequent.inducedRel [DecidableEq V] (σ : Sequent V K) :
    SetRel {x : V // x ∈ σ.vars} {x : V // x ∈ σ.vars} :=
  {p | RelAtom.mk p.1.1 p.2.1 ∈ σ.control}

/-- Definitional expansion of `Sequent.inducedRel`. -/
lemma Sequent.inducedRel_def [DecidableEq V] (σ : Sequent V K) :
    σ.inducedRel =
      {p : {x : V // x ∈ σ.vars} × {x : V // x ∈ σ.vars} |
        RelAtom.mk p.1.1 p.2.1 ∈ σ.control} := by rfl

/-- Membership characterization for `Sequent.inducedRel`. -/
@[simp, grind =] theorem Sequent.mem_inducedRel_iff [DecidableEq V] {σ : Sequent V K}
    {x y : {x : V // x ∈ σ.vars}} :
    (x, y) ∈ σ.inducedRel ↔ RelAtom.mk x.1 y.1 ∈ σ.control := Iff.rfl

/-- Induced Kripke frame $\mathcal{F}_{\sigma} = (\mathrm{Var}(\sigma), \mathcal{R})$ of a
sequent `σ` with nonempty label variable set. -/
@[expose] def Sequent.inducedFrame [DecidableEq V] (σ : Sequent V K) (hne : σ.vars.Nonempty) :
    KripkeFrame.{v} where
  carrier := {x : V // x ∈ σ.vars}
  nonempty := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  rel := σ.inducedRel

/-- The accessibility relation of `σ.inducedFrame hne` is `σ.inducedRel`. -/
@[simp, grind =] theorem Sequent.inducedFrame_rel [DecidableEq V] (σ : Sequent V K)
    (hne : σ.vars.Nonempty) :
    (σ.inducedFrame hne).rel = σ.inducedRel := by rfl

/-- Grammar-theoretic closure $C_{\mathcal{S}(\mathbf{G})}(\mathcal{R})$ of `σ.inducedRel`
under the path grammar `SetRel.PathGrammar.ofGpcSet G`. -/
def Sequent.closeRel [DecidableEq V] (G : Finset SetRel.PathWord) (σ : Sequent V K) :
    SetRel {x : V // x ∈ σ.vars} {x : V // x ∈ σ.vars} :=
  SetRel.gpcClosure (SetRel.PathGrammar.ofGpcSet (G : Set SetRel.PathWord)) σ.inducedRel

/-- Definitional expansion of `Sequent.closeRel`. -/
lemma Sequent.closeRel_def [DecidableEq V] (G : Finset SetRel.PathWord) (σ : Sequent V K) :
    σ.closeRel G =
      SetRel.gpcClosure (SetRel.PathGrammar.ofGpcSet (G : Set SetRel.PathWord))
        σ.inducedRel := by rfl

/-- Membership characterization for `Sequent.closeRel`. -/
theorem Sequent.mem_closeRel_iff [DecidableEq V] {G : Finset SetRel.PathWord}
    {σ : Sequent V K} {x y : {x : V // x ∈ σ.vars}} :
    (x, y) ∈ σ.closeRel G ↔
      ∃ β ∈ (SetRel.PathGrammar.ofGpcSet (G : Set SetRel.PathWord)).lang [.fwd],
        (x, y) ∈ σ.inducedRel.wordRel β :=
  SetRel.mem_gpcClosure_iff

/-- Closed Kripke frame $C_{\mathcal{S}(\mathbf{G})}(\mathcal{F}_{\sigma})$ of a sequent `σ`
with nonempty label variable set. -/
@[expose] def Sequent.closeFrame [DecidableEq V] (G : Finset SetRel.PathWord) (σ : Sequent V K)
    (hne : σ.vars.Nonempty) : KripkeFrame.{v} where
  carrier := {x : V // x ∈ σ.vars}
  nonempty := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  rel := σ.closeRel G

/-- The accessibility relation of `σ.closeFrame G hne` is `σ.closeRel G`. -/
@[simp, grind =] theorem Sequent.closeFrame_rel [DecidableEq V]
    (G : Finset SetRel.PathWord) (σ : Sequent V K) (hne : σ.vars.Nonempty) :
    (σ.closeFrame G hne).rel = σ.closeRel G := by rfl

/-- The closed relation `σ.closeRel G` satisfies every generalized path condition in `G`. -/
theorem Sequent.isGpcFrame_closeRel [DecidableEq V] (G : Finset SetRel.PathWord)
    (σ : Sequent V K) :
    (σ.closeRel G).IsGpcFrame (G : Set SetRel.PathWord) :=
  SetRel.isGpcFrame_gpcClosure (G : Set SetRel.PathWord) σ.inducedRel

/-- The closed frame `σ.closeFrame G hne` belongs to `gpcFrameClass G`. -/
theorem Sequent.closeFrame_mem_gpcFrameClass [DecidableEq V] (G : Finset SetRel.PathWord)
    (σ : Sequent V K) (hne : σ.vars.Nonempty) :
    σ.closeFrame G hne ∈ (gpcFrameClass.{v} G : Set KripkeFrame.{v}) :=
  mem_gpcFrameClass_iff.mpr (σ.isGpcFrame_closeRel G)

/-- Saturated control $\mathcal{S}(\mathbf{G})(\Omega)$ of a sequent `σ`, containing all
relational atoms $\mathsf{x} \mathrel{\mathsf{R}} \mathsf{y}$ whose endpoints belong to
$\mathrm{Var}(\sigma)$ and are related in `σ.closeRel G`. -/
noncomputable def Sequent.closeControl [DecidableEq V] (G : Finset SetRel.PathWord)
    (σ : Sequent V K) : Control V := by
  classical
  exact ((σ.vars.attach ×ˢ σ.vars.attach).filter (fun p ↦ p ∈ σ.closeRel G)).image
    (fun p ↦ ⟨p.1.1, p.2.1⟩)

/-- Definitional expansion of `Sequent.closeControl`. -/
lemma Sequent.closeControl_def [DecidableEq V] (G : Finset SetRel.PathWord)
    (σ : Sequent V K) :
    σ.closeControl G = by
      classical
      exact ((σ.vars.attach ×ˢ σ.vars.attach).filter (fun p ↦ p ∈ σ.closeRel G)).image
        (fun p ↦ ⟨p.1.1, p.2.1⟩) := by rfl

/-- Membership characterization for `Sequent.closeControl`. -/
theorem Sequent.mem_closeControl_iff [DecidableEq V] {G : Finset SetRel.PathWord}
    {σ : Sequent V K} {a : RelAtom V} :
    a ∈ σ.closeControl G ↔
      ∃ (hx : a.lhs ∈ σ.vars) (hy : a.rhs ∈ σ.vars),
        (⟨a.lhs, hx⟩, ⟨a.rhs, hy⟩) ∈ σ.closeRel G := by
  classical
  rw [Sequent.closeControl_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hp, rfl⟩
    rw [Finset.mem_filter] at hp
    exact ⟨hx, hy, hp.2⟩
  · rintro ⟨hx, hy, hrel⟩
    refine ⟨(⟨a.lhs, hx⟩, ⟨a.rhs, hy⟩), ?_, by ext <;> rfl⟩
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, hrel⟩

/-- The original control `σ.control` is contained in its saturation `σ.closeControl G`. -/
theorem Sequent.control_subset_closeControl [DecidableEq V] (G : Finset SetRel.PathWord)
    (σ : Sequent V K) :
    σ.control ⊆ σ.closeControl G := by
  intro a ha
  refine Sequent.mem_closeControl_iff.mpr
    ⟨control_lhs_mem_vars ha, control_rhs_mem_vars ha, ?_⟩
  exact SetRel.subset_gpcClosure
    (SetRel.PathGrammar.ofGpcSet (G : Set SetRel.PathWord)) σ.inducedRel
    (Sequent.mem_inducedRel_iff.mpr ha)

/-- Monotonicity of `Sequent.closeControl` with respect to inclusion of GPC sets. -/
@[gcongr] theorem Sequent.closeControl_mono [DecidableEq V]
    {G₁ G₂ : Finset SetRel.PathWord} (h : G₁ ⊆ G₂) (σ : Sequent V K) :
    σ.closeControl G₁ ⊆ σ.closeControl G₂ := by
  intro a ha
  obtain ⟨hx, hy, hrel⟩ := Sequent.mem_closeControl_iff.mp ha
  refine Sequent.mem_closeControl_iff.mpr ⟨hx, hy, ?_⟩
  exact SetRel.gpcClosure_mono
    (SetRel.PathGrammar.ofGpcSet_mono (Finset.coe_subset.mpr h)) Set.Subset.rfl hrel

/-- Sequent obtained by saturating the control of `σ` under `G` while keeping the antecedent and
consequent fixed. -/
noncomputable def Sequent.closeSequent [DecidableEq V] (G : Finset SetRel.PathWord)
    (σ : Sequent V K) : Sequent V K :=
  ⟨σ.closeControl G, σ.ant, σ.succ⟩

/-- Definitional expansion of `Sequent.closeSequent`. -/
lemma Sequent.closeSequent_def [DecidableEq V] (G : Finset SetRel.PathWord)
    (σ : Sequent V K) :
    σ.closeSequent G = ⟨σ.closeControl G, σ.ant, σ.succ⟩ := by rfl

/-- Control projection of `σ.closeSequent G`. -/
@[simp, grind =] theorem Sequent.closeSequent_control [DecidableEq V]
    (G : Finset SetRel.PathWord) (σ : Sequent V K) :
    (σ.closeSequent G).control = σ.closeControl G := by rfl

/-- Antecedent projection of `σ.closeSequent G`. -/
@[simp, grind =] theorem Sequent.closeSequent_ant [DecidableEq V]
    (G : Finset SetRel.PathWord) (σ : Sequent V K) :
    (σ.closeSequent G).ant = σ.ant := by rfl

/-- Consequent projection of `σ.closeSequent G`. -/
@[simp, grind =] theorem Sequent.closeSequent_succ [DecidableEq V]
    (G : Finset SetRel.PathWord) (σ : Sequent V K) :
    (σ.closeSequent G).succ = σ.succ := by rfl

/-- Control saturation preserves the set of label variables of a sequent. -/
@[simp, grind =] theorem Sequent.vars_closeSequent [DecidableEq V]
    (G : Finset SetRel.PathWord) (σ : Sequent V K) :
    (σ.closeSequent G).vars = σ.vars := by
  ext x
  constructor
  · intro hx
    rw [mem_sequent_vars_iff] at hx
    rcases hx with ⟨a, ha, rfl | rfl⟩ | ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
    · exact (Sequent.mem_closeControl_iff.mp ha).1
    · exact (Sequent.mem_closeControl_iff.mp ha).2.1
    · exact ant_label_mem_vars hf
    · exact succ_label_mem_vars hf
  · intro hx
    rw [mem_sequent_vars_iff] at hx ⊢
    rcases hx with ⟨a, ha, h⟩ | h | h
    · exact Or.inl ⟨a, σ.control_subset_closeControl G ha, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

export Sequent (mem_closeControl_iff control_subset_closeControl vars_closeSequent
  closeControl_mono)

private theorem wordRel_preimage_equiv {X : Type v} {Y : Type w} (e : X ≃ Y)
    (R : SetRel Y Y) (β : SetRel.PathWord) :
    SetRel.wordRel (Prod.map e e ⁻¹' R : SetRel X X) β = Prod.map e e ⁻¹' (R.wordRel β) := by
  induction β with
  | nil =>
    ext ⟨x₁, x₂⟩
    simp [SetRel.wordRel_nil, e.injective.eq_iff]
  | cons z γ ih =>
    ext ⟨x₁, x₂⟩
    rw [SetRel.wordRel_cons, SetRel.wordRel_cons, ih, Set.mem_preimage, Prod.map_apply,
      SetRel.mem_comp, SetRel.mem_comp]
    cases z with
    | fwd =>
      simp only [SetRel.letterRel_fwd, Set.mem_preimage, Prod.map_apply]
      exact ⟨fun ⟨u, h₁, h₂⟩ ↦ ⟨e u, h₁, h₂⟩, fun ⟨y, h₁, h₂⟩ ↦
        ⟨e.symm y, by simpa using h₁, by simpa using h₂⟩⟩
    | bwd =>
      simp only [SetRel.letterRel_bwd, SetRel.mem_inv, Set.mem_preimage, Prod.map_apply]
      exact ⟨fun ⟨u, h₁, h₂⟩ ↦ ⟨e u, h₁, h₂⟩, fun ⟨y, h₁, h₂⟩ ↦
        ⟨e.symm y, by simpa using h₁, by simpa using h₂⟩⟩

private theorem gpcClosure_preimage_equiv {X : Type v} {Y : Type w} (e : X ≃ Y)
    (S : SetRel.PathGrammar) (R : SetRel Y Y) :
    SetRel.gpcClosure S (Prod.map e e ⁻¹' R : SetRel X X) =
      Prod.map e e ⁻¹' (SetRel.gpcClosure S R) := by
  ext ⟨x₁, x₂⟩
  simp only [SetRel.mem_gpcClosure_iff, Set.mem_preimage, Prod.map_apply,
    wordRel_preimage_equiv]

/-- Idempotence of the closed relation on a saturated sequent: closing `(σ.closeSequent G)`
agrees with `σ.closeRel G` under the canonical variable-set identification. -/
theorem Sequent.closeRel_closeSequent [DecidableEq V] (G : Finset SetRel.PathWord)
    (σ : Sequent V K) {x y : V} (hx : x ∈ (σ.closeSequent G).vars)
    (hy : y ∈ (σ.closeSequent G).vars) :
    (⟨x, hx⟩, ⟨y, hy⟩) ∈ (σ.closeSequent G).closeRel G ↔
      (⟨x, (Sequent.vars_closeSequent G σ) ▸ hx⟩,
        ⟨y, (Sequent.vars_closeSequent G σ) ▸ hy⟩) ∈ σ.closeRel G := by
  let e : {z : V // z ∈ (σ.closeSequent G).vars} ≃ {z : V // z ∈ σ.vars} :=
    { toFun := fun z ↦ ⟨z.1, (Sequent.vars_closeSequent G σ) ▸ z.2⟩
      invFun := fun z ↦ ⟨z.1, (Sequent.vars_closeSequent G σ).symm ▸ z.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hind : (σ.closeSequent G).inducedRel = Prod.map e e ⁻¹' (σ.closeRel G) := by
    ext ⟨u, v⟩
    rw [Sequent.mem_inducedRel_iff, Sequent.closeSequent_control,
      Sequent.mem_closeControl_iff, Set.mem_preimage, Prod.map_apply]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨_, _, h⟩⟩
  rw [Sequent.closeRel_def, hind, gpcClosure_preimage_equiv, Sequent.closeRel_def,
    SetRel.gpcClosure_ofGpcSet_gpcClosure]
  rfl

/-- Idempotence of control saturation: `(σ.closeSequent G).closeControl G = σ.closeControl G`. -/
@[simp, grind =] theorem Sequent.closeControl_idempotent [DecidableEq V]
    (G : Finset SetRel.PathWord) (σ : Sequent V K) :
    (σ.closeSequent G).closeControl G = σ.closeControl G := by
  ext a
  rw [Sequent.mem_closeControl_iff, Sequent.mem_closeControl_iff]
  constructor
  · rintro ⟨hx, hy, hrel⟩
    exact ⟨(Sequent.vars_closeSequent G σ) ▸ hx, (Sequent.vars_closeSequent G σ) ▸ hy,
      (Sequent.closeRel_closeSequent G σ hx hy).mp hrel⟩
  · rintro ⟨hx, hy, hrel⟩
    have hx' : a.lhs ∈ (σ.closeSequent G).vars := (Sequent.vars_closeSequent G σ).symm ▸ hx
    have hy' : a.rhs ∈ (σ.closeSequent G).vars := (Sequent.vars_closeSequent G σ).symm ▸ hy
    exact ⟨hx', hy', (Sequent.closeRel_closeSequent G σ hx' hy').mpr hrel⟩

/-- Idempotence of sequent control saturation:
`(σ.closeSequent G).closeSequent G = σ.closeSequent G`. -/
@[simp, grind =] theorem Sequent.closeSequent_idempotent [DecidableEq V]
    (G : Finset SetRel.PathWord) (σ : Sequent V K) :
    (σ.closeSequent G).closeSequent G = σ.closeSequent G := by
  ext <;> simp

/-- Idempotence of `Sequent.closeRel` under grammar-theoretic closure: closing `σ.closeRel G`
again under $\mathcal{S}(\mathbf{G})$ yields `σ.closeRel G`. -/
@[simp, grind =] theorem Sequent.gpcClosure_closeRel [DecidableEq V]
    (G : Finset SetRel.PathWord) (σ : Sequent V K) :
    SetRel.gpcClosure (SetRel.PathGrammar.ofGpcSet (G : Set SetRel.PathWord))
      (σ.closeRel G) = σ.closeRel G :=
  SetRel.gpcClosure_ofGpcSet_gpcClosure (G : Set SetRel.PathWord) σ.inducedRel

private theorem lang_ofGpcSet_empty :
    (SetRel.PathGrammar.ofGpcSet (∅ : Set SetRel.PathWord)).lang [.fwd] = {[.fwd]} := by
  ext β
  rw [SetRel.PathGrammar.mem_lang_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_head h with rfl | ⟨γ, hstep, _⟩
    · rfl
    · rw [SetRel.PathGrammar.step_iff] at hstep
      obtain ⟨_, _, r, hr, _⟩ := hstep
      rw [SetRel.PathGrammar.mem_ofGpcSet_iff] at hr
      obtain ⟨_, hmem, _⟩ := hr
      exact False.elim hmem
  · rintro rfl
    exact Relation.ReflTransGen.refl

/-- For the empty set of generalized path conditions, control saturation leaves `σ.control`
unchanged: `σ.closeControl ∅ = σ.control`. -/
@[simp, grind =] theorem Sequent.closeControl_empty [DecidableEq V] (σ : Sequent V K) :
    σ.closeControl ∅ = σ.control := by
  ext a
  rw [Sequent.mem_closeControl_iff]
  simp only [Sequent.mem_closeRel_iff, Finset.coe_empty, lang_ofGpcSet_empty,
    Set.mem_singleton_iff, exists_eq_left, SetRel.wordRel_singleton, SetRel.letterRel_fwd,
    Sequent.mem_inducedRel_iff]
  exact ⟨fun ⟨_, _, ha⟩ ↦ ha, fun ha ↦ ⟨control_lhs_mem_vars ha, control_rhs_mem_vars ha, ha⟩⟩

private theorem lang_ofGpcSet_singleton_nil :
    (SetRel.PathGrammar.ofGpcSet ({[]} : Set SetRel.PathWord)).lang [.fwd] = {[.fwd], []} := by
  ext β
  rw [SetRel.PathGrammar.mem_lang_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_head h with rfl | ⟨γ, hstep, hrest⟩
    · exact Or.inl rfl
    · rw [SetRel.PathGrammar.step_iff] at hstep
      obtain ⟨ρ, τ, r, hr, h1, rfl⟩ := hstep
      rw [SetRel.PathGrammar.mem_ofGpcSet_iff] at hr
      obtain ⟨α, rfl, hrg⟩ := hr
      rw [SetRel.PathGrammar.mem_gpc_iff, SetRel.PathWord.converse_nil] at hrg
      have hlen := congrArg List.length h1
      simp only [List.length_append, List.length_singleton] at hlen
      have hρ : ρ = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hτ : τ = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hρ hτ
      rcases hrg with rfl | rfl
      · simp only [List.append_nil] at hrest
        rcases Relation.ReflTransGen.cases_head hrest with rfl | ⟨δ, hstep2, _⟩
        · exact Or.inr rfl
        · rw [SetRel.PathGrammar.step_iff] at hstep2
          obtain ⟨ρ₂, τ₂, r₂, _, h2, _⟩ := hstep2
          have hlen2 := congrArg List.length h2
          simp only [List.length_nil, List.length_append, List.length_singleton] at hlen2
          omega
      · simp at h1
  · rintro (rfl | rfl)
    · exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.single (SetRel.PathGrammar.step_of_mem (r := ⟨.fwd, []⟩) ?_)
      exact SetRel.PathGrammar.mem_ofGpcSet_iff.mpr ⟨[], Set.mem_singleton [], Or.inl rfl⟩

/-- For the singleton reflexivity condition `{[]}`, `σ.closeControl {[]}` consists of `σ.control`
together with all reflexive atoms $\mathsf{x} \mathrel{\mathsf{R}} \mathsf{x}$ for
$\mathsf{x} \in \mathrm{Var}(\sigma)$. -/
theorem Sequent.mem_closeControl_singleton_nil_iff [DecidableEq V]
    {σ : Sequent V K} {a : RelAtom V} :
    a ∈ σ.closeControl {[]} ↔ a ∈ σ.control ∨ (a.lhs ∈ σ.vars ∧ a.lhs = a.rhs) := by
  rw [Sequent.mem_closeControl_iff]
  simp only [Sequent.mem_closeRel_iff, Finset.coe_singleton, lang_ofGpcSet_singleton_nil,
    Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    SetRel.wordRel_singleton, SetRel.letterRel_fwd, Sequent.mem_inducedRel_iff,
    SetRel.wordRel_nil, SetRel.mem_id, Subtype.mk.injEq]
  constructor
  · rintro ⟨hx, _, ha | heq⟩
    · exact Or.inl ha
    · exact Or.inr ⟨hx, heq⟩
  · rintro (ha | ⟨hx, heq⟩)
    · exact ⟨control_lhs_mem_vars ha, control_rhs_mem_vars ha, Or.inl ha⟩
    · exact ⟨hx, heq ▸ hx, Or.inr heq⟩

end InducedFramesAndClosures

/-! ### Labelled Sequent Calculus $\mathrm{NCL}_{\mathbf{G}}$ and Soundness -/

section SequentCalculus

variable {V : Type v} {K : Type u}

/-- Finite set $\{\mathsf{y} : \varphi \mid (\mathsf{x} \mathrel{\mathsf{R}} \mathsf{y}) \in
\Omega\}$ of successor-labelled instances of `φ` from `x` in control `Ω`. -/
def succFormulae [DecidableEq V] [DecidableEq K] (Ω : Control V) (x : V)
    (φ : NclFormula K) : Finset (LabelledFormula V K) :=
  (Ω.filter (fun a ↦ a.lhs = x)).image (fun a ↦ ⟨a.rhs, φ⟩)

/-- Definitional expansion of `succFormulae`. -/
lemma succFormulae_def [DecidableEq V] [DecidableEq K] (Ω : Control V) (x : V)
    (φ : NclFormula K) :
    succFormulae Ω x φ = (Ω.filter (fun a ↦ a.lhs = x)).image (fun a ↦ ⟨a.rhs, φ⟩) := by rfl

/-- Membership characterization for `succFormulae`. -/
@[simp, grind =] theorem mem_succFormulae_iff [DecidableEq V] [DecidableEq K]
    {Ω : Control V} {x : V} {φ : NclFormula K} {f : LabelledFormula V K} :
    f ∈ succFormulae Ω x φ ↔ RelAtom.mk x f.label ∈ Ω ∧ f.formula = φ := by
  rw [succFormulae_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨l, r⟩, ha, rfl⟩
    rcases Finset.mem_filter.mp ha with ⟨haΩ, rfl⟩
    exact ⟨haΩ, rfl⟩
  · rintro ⟨ha, hform⟩
    refine ⟨RelAtom.mk x f.label, Finset.mem_filter.mpr ⟨ha, rfl⟩, by ext <;> simp [hform]⟩

/-- Finite derivation trees in the labelled sequent calculus $\mathrm{NCL}_{\mathbf{G}}$
parameterized by a finite set `G : Finset SetRel.PathWord` of generalized path conditions. -/
inductive ProofTree {V : Type v} {K : Type u} [DecidableEq V] [DecidableEq K]
    (G : Finset SetRel.PathWord) : Sequent V K → Type (max u v)
  /-- Initial falsum sequent $\Omega \dashv \Gamma, \mathsf{x}:\bot \Rightarrow \Delta$. -/
  | bot (Ω : Control V) (Γ Δ : Finset (LabelledFormula V K)) (x : V) :
      ProofTree G ⟨Ω, insert ⟨x, .bot⟩ Γ, Δ⟩
  /-- Initial identity sequent
  $\Omega \dashv \Gamma, \mathsf{x}:\varphi \Rightarrow \mathsf{x}:\varphi, \Delta$. -/
  | id (Ω : Control V) (Γ Δ : Finset (LabelledFormula V K)) (x : V) (φ : NclFormula K) :
      ProofTree G ⟨Ω, insert ⟨x, φ⟩ Γ, insert ⟨x, φ⟩ Δ⟩
  /-- Left implication rule $(\to\mathsf{L})$. -/
  | impL (Ω : Control V) (Γ Δ : Finset (LabelledFormula V K)) (x : V) (φ ψ : NclFormula K) :
      ProofTree G ⟨Ω, Γ, insert ⟨x, φ⟩ Δ⟩ →
      ProofTree G ⟨Ω, insert ⟨x, ψ⟩ Γ, Δ⟩ →
      ProofTree G ⟨Ω, insert ⟨x, φ.imp ψ⟩ Γ, Δ⟩
  /-- Right implication rule $(\to\mathsf{R})$. -/
  | impR (Ω : Control V) (Γ Δ : Finset (LabelledFormula V K)) (x : V) (φ ψ : NclFormula K) :
      ProofTree G ⟨Ω, insert ⟨x, φ⟩ Γ, insert ⟨x, ψ⟩ Δ⟩ →
      ProofTree G ⟨Ω, Γ, insert ⟨x, φ.imp ψ⟩ Δ⟩
  /-- Left non-contingency rule $(\K\mathsf{L})$, preserving the principal formula
  $\mathsf{x}:\K\varphi$ in both premises. -/
  | nonContL (Ω : Control V) (Γ Δ : Finset (LabelledFormula V K)) (x : V) (φ : NclFormula K) :
      ProofTree G ⟨Ω, insert ⟨x, φ.nonCont⟩ (Γ ∪ succFormulae Ω x φ), Δ⟩ →
      ProofTree G ⟨Ω, insert ⟨x, φ.nonCont⟩ Γ, Δ ∪ succFormulae Ω x φ⟩ →
      ProofTree G ⟨Ω, insert ⟨x, φ.nonCont⟩ Γ, Δ⟩
  /-- Right non-contingency rule $(\K\mathsf{R})$ introducing two distinct fresh labels `y ≠ z`. -/
  | nonContR (Ω : Control V) (Γ Δ : Finset (LabelledFormula V K)) (x y z : V)
      (φ : NclFormula K) (hyz : y ≠ z)
      (hy : y ∉ (Sequent.mk Ω Γ (insert ⟨x, φ.nonCont⟩ Δ)).vars)
      (hz : z ∉ (Sequent.mk Ω Γ (insert ⟨x, φ.nonCont⟩ Δ)).vars) :
      ProofTree G ⟨insert ⟨x, y⟩ (insert ⟨x, z⟩ Ω), insert ⟨y, φ⟩ Γ,
        insert ⟨z, φ⟩ (insert ⟨x, φ.nonCont⟩ Δ)⟩ →
      ProofTree G ⟨Ω, Γ, insert ⟨x, φ.nonCont⟩ Δ⟩
  /-- Structural GPC saturation rule $(\mathsf{r}_{\mathbf{G}})$. -/
  | gpcRule (σ : Sequent V K) : ProofTree G (σ.closeSequent G) → ProofTree G σ

/-- Provability $\mathrm{NCL}_{\mathbf{G}} \vdash \sigma$ of a sequent `σ` in the calculus
$\mathrm{NCL}_{\mathbf{G}}$. -/
def Provable [DecidableEq V] [DecidableEq K] (G : Finset SetRel.PathWord)
    (σ : Sequent V K) : Prop :=
  Nonempty (ProofTree G σ)

/-- Definitional expansion of `Provable`. -/
lemma provable_def [DecidableEq V] [DecidableEq K] (G : Finset SetRel.PathWord)
    (σ : Sequent V K) :
    Provable G σ = Nonempty (ProofTree G σ) := by rfl

/-- Unfolding characterization of `Provable`. -/
@[simp, grind =] theorem provable_iff [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} :
    Provable G σ ↔ Nonempty (ProofTree G σ) := Iff.rfl

private theorem mem_wordRel_map_of_mem_wordRel_pullback {V : Type v} {W : Type w}
    (R : SetRel W W) (f : V → W) (β : SetRel.PathWord) {x y : V}
    (h : (x, y) ∈ SetRel.wordRel {p : V × V | (f p.1, f p.2) ∈ R} β) :
    (f x, f y) ∈ R.wordRel β := by
  induction β generalizing x with
  | nil =>
    rw [SetRel.wordRel_nil, SetRel.mem_id] at h ⊢
    exact congrArg f h
  | cons z γ ih =>
    rw [SetRel.wordRel_cons, SetRel.mem_comp] at h
    rw [SetRel.wordRel_cons, SetRel.mem_comp]
    obtain ⟨u, hxu, huy⟩ := h
    refine ⟨f u, ?_, ih huy⟩
    cases z with
    | fwd => simpa [SetRel.letterRel_fwd] using hxu
    | bwd => simpa [SetRel.letterRel_bwd] using hxu

/-- Local soundness of the structural GPC saturation rule: if `σ.closeSequent G` is valid over
`gpcFrameClass G`, then `σ` is valid over `gpcFrameClass G`. -/
theorem localSoundness_gpcRule [DecidableEq V] (G : Finset SetRel.PathWord)
    (σ : Sequent V K) :
    (σ.closeSequent G).ValidOver (gpcFrameClass.{w} G) →
      σ.ValidOver (gpcFrameClass.{w} G) := by
  intro hprem M hM assignment hctrl hant
  have hG : M.rel.IsGpcFrame (G : Set SetRel.PathWord) := mem_gpcFrameClass_iff.mp hM
  refine hprem M hM assignment (fun a ha ↦ ?_) hant
  obtain ⟨hx, hy, hrel⟩ := Sequent.mem_closeControl_iff.mp ha
  obtain ⟨β, hβ, hword⟩ := Sequent.mem_closeRel_iff.mp hrel
  have hsub : σ.inducedRel ⊆
      {p : {z : V // z ∈ σ.vars} × {z : V // z ∈ σ.vars} |
        (assignment p.1.1, assignment p.2.1) ∈ M.rel} :=
    fun p hp ↦ hctrl ⟨p.1.1, p.2.1⟩ (Sequent.mem_inducedRel_iff.mp hp)
  have hpull : (⟨a.lhs, hx⟩, ⟨a.rhs, hy⟩) ∈
      SetRel.wordRel {p : {z : V // z ∈ σ.vars} × {z : V // z ∈ σ.vars} |
        (assignment p.1.1, assignment p.2.1) ∈ M.rel} β :=
    SetRel.wordRel_mono hsub β hword
  have hmword : (assignment a.lhs, assignment a.rhs) ∈ M.rel.wordRel β :=
    mem_wordRel_map_of_mem_wordRel_pullback M.rel (fun z : {z : V // z ∈ σ.vars} ↦ assignment z.1)
      β hpull
  have hder : (SetRel.PathGrammar.ofGpcSet (G : Set SetRel.PathWord)).Derives [.fwd] β :=
    (SetRel.PathGrammar.mem_lang_iff).mp hβ
  have hmem : (assignment a.lhs, assignment a.rhs) ∈ M.rel.wordRel [.fwd] :=
    hG.wordRel_subset_of_derives hder hmword
  simpa [SetRel.wordRel_singleton, SetRel.letterRel_fwd] using hmem

/-- Local soundness of the initial falsum sequent over every frame class `Fr`. -/
theorem localSoundness_bot [DecidableEq V] [DecidableEq K] (Fr : Set KripkeFrame.{w})
    (Ω : Control V) (Γ Δ : Finset (LabelledFormula V K)) (x : V) :
    (Sequent.mk Ω (insert ⟨x, .bot⟩ Γ) Δ).ValidOver Fr := by
  intro M _ assignment _ hant
  have hbot : M.Forces (assignment x) .bot :=
    hant ⟨x, .bot⟩ (Finset.mem_insert_self _ _)
  exact False.elim (NclFormula.forces_bot.mp hbot)

/-- Local soundness of the initial identity sequent over every frame class `Fr`. -/
theorem localSoundness_id [DecidableEq V] [DecidableEq K] (Fr : Set KripkeFrame.{w})
    (Ω : Control V) (Γ Δ : Finset (LabelledFormula V K)) (x : V) (φ : NclFormula K) :
    (Sequent.mk Ω (insert ⟨x, φ⟩ Γ) (insert ⟨x, φ⟩ Δ)).ValidOver Fr := by
  intro M _ assignment _ hant
  exact ⟨⟨x, φ⟩, Finset.mem_insert_self _ _, hant ⟨x, φ⟩ (Finset.mem_insert_self _ _)⟩

/-- Local soundness of the left implication rule over every frame class `Fr`. -/
theorem localSoundness_impL [DecidableEq V] [DecidableEq K] (Fr : Set KripkeFrame.{w})
    (Ω : Control V) (Γ Δ : Finset (LabelledFormula V K)) (x : V) (φ ψ : NclFormula K) :
    (Sequent.mk Ω Γ (insert ⟨x, φ⟩ Δ)).ValidOver Fr →
    (Sequent.mk Ω (insert ⟨x, ψ⟩ Γ) Δ).ValidOver Fr →
    (Sequent.mk Ω (insert ⟨x, φ.imp ψ⟩ Γ) Δ).ValidOver Fr := by
  intro h1 h2 M hM assignment hctrl hant
  have himp : M.Forces (assignment x) (φ.imp ψ) :=
    hant ⟨x, φ.imp ψ⟩ (Finset.mem_insert_self _ _)
  have hΓ : ∀ f ∈ Γ, ForcesLabelled M assignment f :=
    fun f hf ↦ hant f (Finset.mem_insert_of_mem hf)
  rcases h1 M hM assignment hctrl hΓ with ⟨g, hg, hfg⟩
  rcases Finset.mem_insert.mp hg with rfl | hgΔ
  · have hψ : M.Forces (assignment x) ψ := (NclFormula.forces_imp.mp himp) hfg
    refine h2 M hM assignment hctrl (fun f hf ↦ ?_)
    rcases Finset.mem_insert.mp hf with rfl | hfΓ
    · exact hψ
    · exact hΓ f hfΓ
  · exact ⟨g, hgΔ, hfg⟩

/-- Local soundness of the right implication rule over every frame class `Fr`. -/
theorem localSoundness_impR [DecidableEq V] [DecidableEq K] (Fr : Set KripkeFrame.{w})
    (Ω : Control V) (Γ Δ : Finset (LabelledFormula V K)) (x : V) (φ ψ : NclFormula K) :
    (Sequent.mk Ω (insert ⟨x, φ⟩ Γ) (insert ⟨x, ψ⟩ Δ)).ValidOver Fr →
    (Sequent.mk Ω Γ (insert ⟨x, φ.imp ψ⟩ Δ)).ValidOver Fr := by
  intro hprem M hM assignment hctrl hant
  by_cases hφ : M.Forces (assignment x) φ
  · have hant' : ∀ f ∈ insert ⟨x, φ⟩ Γ, ForcesLabelled M assignment f := by
      intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hfΓ
      · exact hφ
      · exact hant f hfΓ
    rcases hprem M hM assignment hctrl hant' with ⟨g, hg, hfg⟩
    rcases Finset.mem_insert.mp hg with rfl | hgΔ
    · exact ⟨⟨x, φ.imp ψ⟩, Finset.mem_insert_self _ _,
        NclFormula.forces_imp.mpr fun _ ↦ hfg⟩
    · exact ⟨g, Finset.mem_insert_of_mem hgΔ, hfg⟩
  · exact ⟨⟨x, φ.imp ψ⟩, Finset.mem_insert_self _ _,
      NclFormula.forces_imp.mpr fun h ↦ False.elim (hφ h)⟩

/-- Local soundness of the left non-contingency rule over every frame class `Fr`. -/
theorem localSoundness_nonContL [DecidableEq V] [DecidableEq K] (Fr : Set KripkeFrame.{w})
    (Ω : Control V) (Γ Δ : Finset (LabelledFormula V K)) (x : V) (φ : NclFormula K) :
    (Sequent.mk Ω (insert ⟨x, φ.nonCont⟩ (Γ ∪ succFormulae Ω x φ)) Δ).ValidOver Fr →
    (Sequent.mk Ω (insert ⟨x, φ.nonCont⟩ Γ) (Δ ∪ succFormulae Ω x φ)).ValidOver Fr →
    (Sequent.mk Ω (insert ⟨x, φ.nonCont⟩ Γ) Δ).ValidOver Fr := by
  intro h1 h2 M hM assignment hctrl hant
  have hx : M.Forces (assignment x) φ.nonCont :=
    hant ⟨x, φ.nonCont⟩ (Finset.mem_insert_self _ _)
  rcases NclFormula.forces_nonCont.mp hx with hall | hnone
  · refine h1 M hM assignment hctrl (fun f hf ↦ ?_)
    rcases Finset.mem_insert.mp hf with rfl | hfU
    · exact hx
    · rcases Finset.mem_union.mp hfU with hfΓ | hfS
      · exact hant f (Finset.mem_insert_of_mem hfΓ)
      · obtain ⟨hrel, hform⟩ := mem_succFormulae_iff.mp hfS
        rw [forcesLabelled_iff, hform]
        exact hall (assignment f.label) (hctrl ⟨x, f.label⟩ hrel)
  · rcases h2 M hM assignment hctrl hant with ⟨g, hg, hfg⟩
    rcases Finset.mem_union.mp hg with hgΔ | hgS
    · exact ⟨g, hgΔ, hfg⟩
    · obtain ⟨hrel, hform⟩ := mem_succFormulae_iff.mp hgS
      rw [forcesLabelled_iff, hform] at hfg
      exact False.elim (hnone (assignment g.label) (hctrl ⟨x, g.label⟩ hrel) hfg)

/-- Local soundness of the right non-contingency rule over every frame class `Fr`. -/
theorem localSoundness_nonContR [DecidableEq V] [DecidableEq K] (Fr : Set KripkeFrame.{w})
    (Ω : Control V) (Γ Δ : Finset (LabelledFormula V K)) (x y z : V) (φ : NclFormula K)
    (hyz : y ≠ z)
    (hy : y ∉ (Sequent.mk Ω Γ (insert ⟨x, φ.nonCont⟩ Δ)).vars)
    (hz : z ∉ (Sequent.mk Ω Γ (insert ⟨x, φ.nonCont⟩ Δ)).vars) :
    (Sequent.mk (insert ⟨x, y⟩ (insert ⟨x, z⟩ Ω)) (insert ⟨y, φ⟩ Γ)
      (insert ⟨z, φ⟩ (insert ⟨x, φ.nonCont⟩ Δ))).ValidOver Fr →
    (Sequent.mk Ω Γ (insert ⟨x, φ.nonCont⟩ Δ)).ValidOver Fr := by
  intro hprem M hM assignment hctrl hant
  by_cases hx : M.Forces (assignment x) φ.nonCont
  · exact ⟨⟨x, φ.nonCont⟩, Finset.mem_insert_self _ _, hx⟩
  · rw [NclFormula.forces_nonCont, not_or] at hx
    obtain ⟨hnall, hnnone⟩ := hx
    push Not at hnall hnnone
    obtain ⟨u, hxu, hu⟩ := hnall
    obtain ⟨v, hxv, hv⟩ := hnnone
    let assignment' : V → M.carrier := fun w ↦
      if w = y then v else if w = z then u else assignment w
    have hxy : x ≠ y := fun h ↦
      hy (mem_sequent_vars_iff.mpr
        (Or.inr (Or.inr ⟨⟨x, φ.nonCont⟩, Finset.mem_insert_self _ _, h⟩)))
    have hxz : x ≠ z := fun h ↦
      hz (mem_sequent_vars_iff.mpr
        (Or.inr (Or.inr ⟨⟨x, φ.nonCont⟩, Finset.mem_insert_self _ _, h⟩)))
    have hassign : ∀ w, w ≠ y → w ≠ z → assignment' w = assignment w :=
      fun w hwy hwz ↦ by simp only [assignment', hwy, ↓reduceIte, hwz]
    have hay : assignment' y = v := by simp only [assignment', ↓reduceIte]
    have haz : assignment' z = u := by simp only [assignment', hyz.symm, ↓reduceIte]
    have hax : assignment' x = assignment x := hassign x hxy hxz
    have hctrl' : ∀ a ∈ insert ⟨x, y⟩ (insert ⟨x, z⟩ Ω), ForcesAtom M assignment' a := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha1
      · rw [forcesAtom_iff, hax, hay]
        exact hxv
      · rcases Finset.mem_insert.mp ha1 with rfl | haΩ
        · rw [forcesAtom_iff, hax, haz]
          exact hxu
        · have hlmem : a.lhs ∈ (Sequent.mk Ω Γ (insert ⟨x, φ.nonCont⟩ Δ)).vars :=
            control_lhs_mem_vars haΩ
          have hrmem : a.rhs ∈ (Sequent.mk Ω Γ (insert ⟨x, φ.nonCont⟩ Δ)).vars :=
            control_rhs_mem_vars haΩ
          have hly : a.lhs ≠ y := fun h ↦ hy (h ▸ hlmem)
          have hlz : a.lhs ≠ z := fun h ↦ hz (h ▸ hlmem)
          have hry : a.rhs ≠ y := fun h ↦ hy (h ▸ hrmem)
          have hrz : a.rhs ≠ z := fun h ↦ hz (h ▸ hrmem)
          rw [forcesAtom_iff, hassign a.lhs hly hlz, hassign a.rhs hry hrz]
          exact hctrl a haΩ
    have hant' : ∀ f ∈ insert ⟨y, φ⟩ Γ, ForcesLabelled M assignment' f := by
      intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hfΓ
      · rw [forcesLabelled_iff, hay]
        exact hv
      · have hfmem : f.label ∈ (Sequent.mk Ω Γ (insert ⟨x, φ.nonCont⟩ Δ)).vars :=
          ant_label_mem_vars hfΓ
        have hfy : f.label ≠ y := fun h ↦ hy (h ▸ hfmem)
        have hfz : f.label ≠ z := fun h ↦ hz (h ▸ hfmem)
        rw [forcesLabelled_iff, hassign f.label hfy hfz]
        exact hant f hfΓ
    rcases hprem M hM assignment' hctrl' hant' with ⟨g, hg, hfg⟩
    rcases Finset.mem_insert.mp hg with rfl | hg1
    · rw [forcesLabelled_iff, haz] at hfg
      exact False.elim (hu hfg)
    · rcases Finset.mem_insert.mp hg1 with rfl | hgΔ
      · rw [forcesLabelled_iff, hax] at hfg
        exact ⟨⟨x, φ.nonCont⟩, Finset.mem_insert_self _ _, hfg⟩
      · have hgmem : g.label ∈ (Sequent.mk Ω Γ (insert ⟨x, φ.nonCont⟩ Δ)).vars :=
          succ_label_mem_vars (Finset.mem_insert_of_mem hgΔ)
        have hgy : g.label ≠ y := fun h ↦ hy (h ▸ hgmem)
        have hgz : g.label ≠ z := fun h ↦ hz (h ▸ hgmem)
        rw [forcesLabelled_iff, hassign g.label hgy hgz] at hfg
        exact ⟨g, Finset.mem_insert_of_mem hgΔ, hfg⟩

/-- Soundness of the labelled sequent calculus $\mathrm{NCL}_{\mathbf{G}}$: every provable
sequent is valid over the class `gpcFrameClass G` of $\mathbf{G}$-frames. -/
theorem soundness [DecidableEq V] [DecidableEq K] (G : Finset SetRel.PathWord)
    (σ : Sequent V K) :
    Provable G σ → σ.ValidOver (gpcFrameClass.{w} G) := by
  rintro ⟨π⟩
  induction π with
  | bot Ω Γ Δ x => exact localSoundness_bot _ Ω Γ Δ x
  | id Ω Γ Δ x φ => exact localSoundness_id _ Ω Γ Δ x φ
  | impL Ω Γ Δ x φ ψ _ _ ih1 ih2 => exact localSoundness_impL _ Ω Γ Δ x φ ψ ih1 ih2
  | impR Ω Γ Δ x φ ψ _ ih => exact localSoundness_impR _ Ω Γ Δ x φ ψ ih
  | nonContL Ω Γ Δ x φ _ _ ih1 ih2 => exact localSoundness_nonContL _ Ω Γ Δ x φ ih1 ih2
  | nonContR Ω Γ Δ x y z φ hyz hy hz _ ih =>
    exact localSoundness_nonContR _ Ω Γ Δ x y z φ hyz hy hz ih
  | gpcRule σ _ ih => exact localSoundness_gpcRule G σ ih

end SequentCalculus

end Papers.arxiv_2609_38975
