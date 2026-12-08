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

public import Papers.arxiv_2608_07387.Prerequisites.Logic.Modal.Conditional.Defs
public import Mathlib.Data.Set.Lattice.Indexed

/-!
# Selection Function Semantics and Equivalence of Weakly Stalnakerian and Stalnakerian Logics

This module formalizes Section 2 (`\label{sec:sem}`, lines 143–365) of Kocurek, Walsh, and Weiss,
*Stalnaker's logical problem of conditionals is unsolvable* (`arXiv:2608.07387v1`), on top of the
shared quantified conditional logic carriers in `PaperLib.Logic.Modal.Conditional.Defs` under
standard Lean axioms:

- **Remark 1**: reflexivity of accessibility
  from Weak Centering (`acc_refl_of_hasWeakCentering`) and equivalence of Weak Centering and
  Strong Centering under Uniqueness (`hasWeakCentering_iff_hasStrongCentering`).
- **Lemma 1 & Weak Limit Assumption**: rational-monotonicity equality
  `f(Q, w) = f(P, w)` whenever `Q ⊆ P` and `f(P, w) ∩ Q ≠ ∅`
  (`sel_eq_of_subset_of_inter_nonempty`), and derivation of the Weak Limit Assumption (`WLA`)
  purely from Uniformity and Uniqueness
  (`hasWeakLimitAssumption_of_hasUniformity_of_hasUniqueness`).
- **Remark 2**: inclusion
  `stalnakerFrames ⊆ weaklyStalnakerFrames` together with the concrete 2-world witness
  `properWeaklyStalnakerFrame` separating weakly Stalnakerian from Stalnakerian frames.
- **Definition 7, Remark 3, & Remark 4**: the selection-accessibility set and relation
  `selAccSet` / `selAcc` ($R_f(w) = \bigcup_{P \subseteq W} f(P, w)$), agreement $R_f = R$ on
  Stalnakerian frames (`selAccSet_eq_accSet_of_isStalnakerian`), and normal Kripke truth
  conditions for `□` and `◇` relative to reflexive $R_f$ on weakly Stalnakerian models.
- **Lemma 2 & Corollary 1**: conversion of any
  weakly Stalnakerian frame $\mathcal{F}$ into a satisfaction-equivalent Stalnakerian frame
  $\mathcal{F}^* = \langle W, R_f, f, D, d \rangle$ (`toStalnakerFrame`, `toStalnakerStructure`),
  yielding $\mathsf{L}(\mathcal{WS}) = \mathsf{L}(\mathcal{S})$
  (`logicOf_weaklyStalnakerFrames_eq_stalnakerFrames`), plus universe-lifting validity transfer to
  `SelectionFrame.{0, 0}`.
-/

public section

namespace Papers.arxiv_2608_07387

open ConditionalLogic

universe u v

/-! ### 1. Elementary Stalnakerian Properties, Rational Monotonicity, and WLA -/

/-- Weak Centering forces the accessibility relation of a selection frame to be reflexive. -/
theorem acc_refl_of_hasWeakCentering {F : SelectionFrame.{u, v}} (hwc : F.HasWeakCentering)
    (w : F.World) : F.acc w w :=
  F.sel_subset_acc Set.univ w (F.hasWeakCentering_iff.mp hwc Set.univ w trivial)

/-- Every world belongs to its own accessible set under Weak Centering. -/
theorem mem_accSet_self_of_hasWeakCentering {F : SelectionFrame.{u, v}}
    (hwc : F.HasWeakCentering) (w : F.World) : w ∈ F.accSet w :=
  (F.mem_accSet_iff w w).mpr (acc_refl_of_hasWeakCentering hwc w)

/-- Accessibility is reflexive in every weakly Stalnakerian selection frame. -/
theorem acc_refl_of_isWeaklyStalnakerian {F : SelectionFrame.{u, v}}
    (hF : F.IsWeaklyStalnakerian) (w : F.World) : F.acc w w :=
  acc_refl_of_hasWeakCentering (F.isWeaklyStalnakerian_iff.mp hF).2.1 w

/-- Accessibility is reflexive in every Stalnakerian selection frame. -/
theorem acc_refl_of_isStalnakerian {F : SelectionFrame.{u, v}} (hF : F.IsStalnakerian)
    (w : F.World) : F.acc w w :=
  acc_refl_of_hasWeakCentering (F.isStalnakerian_iff.mp hF).2.1 w

/-- Under Uniqueness, any member of `F.sel P w` forces `F.sel P w` to be its singleton. -/
theorem sel_eq_singleton_of_mem_sel {F : SelectionFrame.{u, v}} (huniq : F.HasUniqueness)
    {P : Set F.World} {w v : F.World} (hv : v ∈ F.sel P w) : F.sel P w = {v} := by
  ext u
  exact ⟨fun hu ↦ F.hasUniqueness_iff.mp huniq P w hu hv, fun hu ↦ hu ▸ hv⟩

/-- Under Uniqueness, every nonempty selected set `F.sel P w` is a singleton. -/
theorem exists_eq_singleton_of_sel_nonempty {F : SelectionFrame.{u, v}} (huniq : F.HasUniqueness)
    {P : Set F.World} {w : F.World} (hne : (F.sel P w).Nonempty) :
    ∃ v : F.World, F.sel P w = {v} :=
  let ⟨v, hv⟩ := hne
  ⟨v, sel_eq_singleton_of_mem_sel huniq hv⟩

/-- Strong Centering implies Weak Centering on any selection frame. -/
theorem hasWeakCentering_of_hasStrongCentering {F : SelectionFrame.{u, v}}
    (hsc : F.HasStrongCentering) : F.HasWeakCentering :=
  F.hasWeakCentering_iff.mpr fun P w hw ↦ by
    rw [F.hasStrongCentering_iff.mp hsc P w hw]
    exact rfl

/-- In the presence of Uniqueness, Weak Centering is equivalent to Strong Centering. -/
theorem hasWeakCentering_iff_hasStrongCentering {F : SelectionFrame.{u, v}}
    (huniq : F.HasUniqueness) : F.HasWeakCentering ↔ F.HasStrongCentering := by
  refine ⟨fun hwc ↦ F.hasStrongCentering_iff.mpr fun P w hw ↦ ?_,
    hasWeakCentering_of_hasStrongCentering⟩
  exact sel_eq_singleton_of_mem_sel huniq (F.hasWeakCentering_iff.mp hwc P w hw)

/-- Every weakly Stalnakerian selection frame satisfies Strong Centering. -/
theorem hasStrongCentering_of_isWeaklyStalnakerian {F : SelectionFrame.{u, v}}
    (hF : F.IsWeaklyStalnakerian) : F.HasStrongCentering := by
  rcases F.isWeaklyStalnakerian_iff.mp hF with ⟨_, hwc, _, huniq⟩
  exact (hasWeakCentering_iff_hasStrongCentering huniq).mp hwc

/-- Strong Centering specialized to a world `w ∈ P` in a weakly Stalnakerian frame. -/
theorem sel_eq_singleton_of_mem {F : SelectionFrame.{u, v}} (hF : F.IsWeaklyStalnakerian)
    {P : Set F.World} {w : F.World} (hw : w ∈ P) : F.sel P w = {w} :=
  F.hasStrongCentering_iff.mp (hasStrongCentering_of_isWeaklyStalnakerian hF) P w hw

/-- Rational monotonicity of selection in weakly Stalnakerian frames: if `Q ⊆ P` and
`F.sel P w ∩ Q` is nonempty, then `F.sel Q w = F.sel P w`. -/
theorem sel_eq_of_subset_of_inter_nonempty {F : SelectionFrame.{u, v}}
    (hF : F.IsWeaklyStalnakerian) {P Q : Set F.World} {w : F.World} (hQP : Q ⊆ P)
    (hne : (F.sel P w ∩ Q).Nonempty) : F.sel Q w = F.sel P w := by
  rcases F.isWeaklyStalnakerian_iff.mp hF with ⟨hsuc, _, hunif, huniq⟩
  rcases hne with ⟨v, hvP, hvQ⟩
  have hP_eq : F.sel P w = {v} := sel_eq_singleton_of_mem_sel huniq hvP
  have hPQ : F.sel P w ⊆ Q := by
    rw [hP_eq, Set.singleton_subset_iff]
    exact hvQ
  have hQP_sel : F.sel Q w ⊆ P := (F.hasSuccess_iff.mp hsuc Q w).trans hQP
  exact (F.hasUniformity_iff.mp hunif P Q w hPQ hQP_sel).symm

/-- Uniformity and Uniqueness alone entail the Weak Limit Assumption: if `F.sel P w = ∅`, then
`P ∩ F.sel Q w = ∅` for every proposition `Q`. -/
theorem hasWeakLimitAssumption_of_hasUniformity_of_hasUniqueness {F : SelectionFrame.{u, v}}
    (hunif : F.HasUniformity) (huniq : F.HasUniqueness) : F.HasWeakLimitAssumption := by
  rw [F.hasWeakLimitAssumption_iff]
  intro P Q w hP
  refine Set.eq_empty_iff_forall_notMem.mpr fun v ⟨hvP, hvQ⟩ ↦ ?_
  have hQ_eq : F.sel Q w = {v} := sel_eq_singleton_of_mem_sel huniq hvQ
  have hPQ : F.sel P w ⊆ Q := hP.symm ▸ Set.empty_subset Q
  have hQP : F.sel Q w ⊆ P := hQ_eq.symm ▸ Set.singleton_subset_iff.mpr hvP
  have heq : F.sel P w = F.sel Q w := F.hasUniformity_iff.mp hunif P Q w hPQ hQP
  rw [hP, hQ_eq] at heq
  exact Set.singleton_ne_empty v heq.symm

/-- Every weakly Stalnakerian selection frame satisfies the Weak Limit Assumption. -/
theorem hasWeakLimitAssumption_of_isWeaklyStalnakerian {F : SelectionFrame.{u, v}}
    (hF : F.IsWeaklyStalnakerian) : F.HasWeakLimitAssumption := by
  rcases F.isWeaklyStalnakerian_iff.mp hF with ⟨_, _, hunif, huniq⟩
  exact hasWeakLimitAssumption_of_hasUniformity_of_hasUniqueness hunif huniq

/-- The Limit Assumption implies the Weak Limit Assumption on any selection frame. -/
theorem hasWeakLimitAssumption_of_hasLimitAssumption {F : SelectionFrame.{u, v}}
    (hla : F.HasLimitAssumption) : F.HasWeakLimitAssumption := by
  rw [F.hasWeakLimitAssumption_iff]
  intro P Q w hP
  refine Set.eq_empty_of_subset ?_ (F.hasLimitAssumption_iff.mp hla P w hP)
  exact Set.inter_subset_inter_right P (F.sel_subset_accSet Q w)

/-! ### 2. Stalnakerian vs. Weakly Stalnakerian Frames -/

/-- Every Stalnakerian selection frame is weakly Stalnakerian. -/
theorem isWeaklyStalnakerian_of_isStalnakerian {F : SelectionFrame.{u, v}}
    (hF : F.IsStalnakerian) : F.IsWeaklyStalnakerian := by
  rcases F.isStalnakerian_iff.mp hF with ⟨hsuc, hwc, _, hunif, huniq⟩
  exact F.isWeaklyStalnakerian_iff.mpr ⟨hsuc, hwc, hunif, huniq⟩

/-- The class of Stalnakerian frames is contained in the class of weakly Stalnakerian frames. -/
theorem stalnakerFrames_subset_weaklyStalnakerFrames :
    stalnakerFrames.{u, v} ⊆ weaklyStalnakerFrames.{u, v} :=
  fun F hF ↦ (mem_weaklyStalnakerFrames_iff F).mpr
    (isWeaklyStalnakerian_of_isStalnakerian ((mem_stalnakerFrames_iff F).mp hF))

/-- Concrete 2-world selection frame with `Bool` worlds, universal accessibility, and selection
`sel P w = {w} ∩ P` (selecting `{w}` if `w ∈ P` and `∅` otherwise), witnessing that a weakly
Stalnakerian frame need not satisfy the Limit Assumption. -/
@[expose] def properWeaklyStalnakerFrame : SelectionFrame.{0, 0} where
  World := Bool
  Domain := PUnit
  nonemptyWorld := ⟨false⟩
  nonemptyDomain := ⟨PUnit.unit⟩
  acc _ _ := True
  sel P w := {w} ∩ P
  localDomain _ := Set.univ
  sel_subset_acc _ _ _ _ := trivial

/-- `properWeaklyStalnakerFrame` is weakly Stalnakerian. -/
theorem isWeaklyStalnakerian_properWeaklyStalnakerFrame :
    properWeaklyStalnakerFrame.IsWeaklyStalnakerian := by
  rw [properWeaklyStalnakerFrame.isWeaklyStalnakerian_iff,
    properWeaklyStalnakerFrame.hasSuccess_iff,
    properWeaklyStalnakerFrame.hasWeakCentering_iff,
    properWeaklyStalnakerFrame.hasUniformity_iff,
    properWeaklyStalnakerFrame.hasUniqueness_iff]
  refine ⟨fun _ _ ↦ Set.inter_subset_right, fun _ _ hw ↦ ⟨rfl, hw⟩, ?_, ?_⟩
  · intro P Q w hPQ hQP
    ext u
    exact ⟨fun ⟨hu, huP⟩ ↦ ⟨hu, hPQ ⟨hu, huP⟩⟩, fun ⟨hu, huQ⟩ ↦ ⟨hu, hQP ⟨hu, huQ⟩⟩⟩
  · intro _ _ _ _ hu hv
    exact hu.1.trans hv.1.symm

/-- `properWeaklyStalnakerFrame` fails the Limit Assumption and hence is not Stalnakerian. -/
theorem not_isStalnakerian_properWeaklyStalnakerFrame :
    ¬ properWeaklyStalnakerFrame.IsStalnakerian := by
  intro hS
  have hla := (properWeaklyStalnakerFrame.isStalnakerian_iff.mp hS).2.2.1
  have hemp : properWeaklyStalnakerFrame.sel ({true} : Set Bool) false = ∅ := by
    ext u
    change (u = false ∧ u = true) ↔ False
    exact ⟨fun ⟨hf, ht⟩ ↦ Bool.false_ne_true (hf.symm.trans ht), False.elim⟩
  have hinter := properWeaklyStalnakerFrame.hasLimitAssumption_iff.mp hla ({true} : Set Bool)
    false hemp
  exact Set.eq_empty_iff_forall_notMem.mp hinter true
    ⟨rfl, (properWeaklyStalnakerFrame.mem_accSet_iff false true).mpr trivial⟩

/-- Not every weakly Stalnakerian frame is Stalnakerian (at any universe pair `u, v`). -/
theorem exists_isWeaklyStalnakerian_and_not_isStalnakerian :
    ∃ F : SelectionFrame.{u, v}, F.IsWeaklyStalnakerian ∧ ¬ F.IsStalnakerian :=
  ⟨properWeaklyStalnakerFrame.ulift.{u, v},
    (isWeaklyStalnakerian_ulift_iff.{u, v, 0, 0} properWeaklyStalnakerFrame).mpr
      isWeaklyStalnakerian_properWeaklyStalnakerFrame,
    fun hS ↦ not_isStalnakerian_properWeaklyStalnakerFrame
      ((isStalnakerian_ulift_iff.{u, v, 0, 0} properWeaklyStalnakerFrame).mp hS)⟩

/-- The inclusion of Stalnakerian frames in weakly Stalnakerian frames is strict. -/
theorem stalnakerFrames_ssubset_weaklyStalnakerFrames :
    stalnakerFrames.{u, v} ⊂ weaklyStalnakerFrames.{u, v} := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨stalnakerFrames_subset_weaklyStalnakerFrames, fun heq ↦ ?_⟩
  rcases exists_isWeaklyStalnakerian_and_not_isStalnakerian.{u, v} with ⟨F, hWS, hnotS⟩
  have hmem : F ∈ weaklyStalnakerFrames.{u, v} := (mem_weaklyStalnakerFrames_iff F).mpr hWS
  rw [← heq, mem_stalnakerFrames_iff] at hmem
  exact hnotS hmem

/-! ### 3. Selection-Accessibility, Derived Modal Operators, and Frame Conversion -/

/-- The selection-accessible world set $R_f(w) = \bigcup_{P \subseteq W} f(P, w)$ of a world `w`
in a selection frame `F`. -/
def selAccSet (F : SelectionFrame.{u, v}) (w : F.World) : Set F.World :=
  ⋃ P : Set F.World, F.sel P w

theorem selAccSet_def (F : SelectionFrame.{u, v}) (w : F.World) :
    selAccSet F w = ⋃ P : Set F.World, F.sel P w := by rfl

@[simp] theorem mem_selAccSet_iff {F : SelectionFrame.{u, v}} {w v : F.World} :
    v ∈ selAccSet F w ↔ ∃ P : Set F.World, v ∈ F.sel P w :=
  Set.mem_iUnion

/-- The selection-accessibility relation $w R_f v$, defined by $v \in R_f(w)$. -/
def selAcc (F : SelectionFrame.{u, v}) (w v : F.World) : Prop :=
  v ∈ selAccSet F w

theorem selAcc_def (F : SelectionFrame.{u, v}) (w v : F.World) :
    selAcc F w v = (v ∈ selAccSet F w) := by rfl

@[simp] theorem selAcc_iff {F : SelectionFrame.{u, v}} {w v : F.World} :
    selAcc F w v ↔ ∃ P : Set F.World, v ∈ F.sel P w :=
  mem_selAccSet_iff

/-- Every selected proposition value `F.sel P w` is contained in `selAccSet F w`. -/
theorem sel_subset_selAccSet (F : SelectionFrame.{u, v}) (P : Set F.World) (w : F.World) :
    F.sel P w ⊆ selAccSet F w :=
  fun _ hv ↦ mem_selAccSet_iff.mpr ⟨P, hv⟩

/-- Selection-accessible worlds are always accessible (`selAccSet F w ⊆ F.accSet w`). -/
theorem selAccSet_subset_accSet (F : SelectionFrame.{u, v}) (w : F.World) :
    selAccSet F w ⊆ F.accSet w :=
  Set.iUnion_subset fun P ↦ F.sel_subset_accSet P w

/-- Under the Weak Limit Assumption, `F.sel P w = ∅` implies `P ∩ selAccSet F w = ∅`. -/
theorem inter_selAccSet_eq_empty_of_sel_eq_empty {F : SelectionFrame.{u, v}}
    (hwla : F.HasWeakLimitAssumption) {P : Set F.World} {w : F.World} (hP : F.sel P w = ∅) :
    P ∩ selAccSet F w = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun v ⟨hvP, hvAcc⟩ ↦ ?_
  rcases mem_selAccSet_iff.mp hvAcc with ⟨Q, hvQ⟩
  have hemp := F.hasWeakLimitAssumption_iff.mp hwla P Q w hP
  have hmem : v ∈ P ∩ F.sel Q w := ⟨hvP, hvQ⟩
  rw [hemp] at hmem
  exact hmem

/-- On a Stalnakerian frame, selection-accessibility coincides with frame accessibility
($R_f(w) = R(w)$). -/
theorem selAccSet_eq_accSet_of_isStalnakerian {F : SelectionFrame.{u, v}}
    (hF : F.IsStalnakerian) (w : F.World) : selAccSet F w = F.accSet w := by
  rcases F.isStalnakerian_iff.mp hF with ⟨hsuc, _, hla, _, _⟩
  refine Set.Subset.antisymm (selAccSet_subset_accSet F w) fun v hv ↦ ?_
  have hne : (F.sel {v} w).Nonempty := by
    refine Set.nonempty_iff_ne_empty.mpr fun hemp ↦ ?_
    have hinter := F.hasLimitAssumption_iff.mp hla {v} w hemp
    have hmem : v ∈ ({v} : Set F.World) ∩ F.accSet w := ⟨rfl, hv⟩
    rw [hinter] at hmem
    exact hmem
  rcases hne with ⟨u, hu⟩
  have huv : u = v := F.hasSuccess_iff.mp hsuc {v} w hu
  exact mem_selAccSet_iff.mpr ⟨{v}, huv ▸ hu⟩

/-- Relational form of $R_f = R$ for Stalnakerian frames. -/
theorem selAcc_iff_acc_of_isStalnakerian {F : SelectionFrame.{u, v}} (hF : F.IsStalnakerian)
    (w v : F.World) : selAcc F w v ↔ F.acc w v := by
  rw [selAcc_def, selAccSet_eq_accSet_of_isStalnakerian hF w, F.mem_accSet_iff]

/-- In a weakly Stalnakerian frame, `selAccSet F w` contains `w` (reflexivity of $R_f$). -/
theorem mem_selAccSet_self_of_isWeaklyStalnakerian {F : SelectionFrame.{u, v}}
    (hF : F.IsWeaklyStalnakerian) (w : F.World) : w ∈ selAccSet F w :=
  mem_selAccSet_iff.mpr
    ⟨Set.univ, F.hasWeakCentering_iff.mp (F.isWeaklyStalnakerian_iff.mp hF).2.1 Set.univ w trivial⟩

/-- Reflexivity of `selAcc` in any weakly Stalnakerian selection frame. -/
theorem selAcc_refl_of_isWeaklyStalnakerian {F : SelectionFrame.{u, v}}
    (hF : F.IsWeaklyStalnakerian) (w : F.World) : selAcc F w w :=
  mem_selAccSet_self_of_isWeaklyStalnakerian hF w

/-- Derived Kripke truth condition for `□φ` in weakly Stalnakerian models:
`M, w, g ⊩ □φ` iff `selAccSet M.frame w ⊆ φ.truthSet M g`. -/
theorem satisfies_box_iff_selAccSet_subset {M : SelectionStructure.{u, v}}
    (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World) (g : ℕ → M.frame.Domain)
    (φ : CondFormula) :
    φ.box.Satisfies M w g ↔ selAccSet M.frame w ⊆ φ.truthSet M g := by
  rw [CondFormula.satisfies_box]
  have hwla := hasWeakLimitAssumption_of_isWeaklyStalnakerian hF
  have hsuc := (M.frame.isWeaklyStalnakerian_iff.mp hF).1
  constructor
  · intro hemp v hv
    have hinter := inter_selAccSet_eq_empty_of_sel_eq_empty hwla hemp
    by_contra hvnot
    have hmem : v ∈ (φ.truthSet M g)ᶜ ∩ selAccSet M.frame w := ⟨hvnot, hv⟩
    rw [hinter] at hmem
    exact hmem
  · intro hsub
    refine Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_
    have hvnot : v ∈ (φ.truthSet M g)ᶜ :=
      M.frame.hasSuccess_iff.mp hsuc (φ.truthSet M g)ᶜ w hv
    exact hvnot (hsub (sel_subset_selAccSet M.frame (φ.truthSet M g)ᶜ w hv))

/-- Derived Kripke truth condition for `◇φ` in weakly Stalnakerian models:
`M, w, g ⊩ ◇φ` iff `(selAccSet M.frame w ∩ φ.truthSet M g).Nonempty`. -/
theorem satisfies_dia_iff_selAccSet_inter_nonempty {M : SelectionStructure.{u, v}}
    (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World) (g : ℕ → M.frame.Domain)
    (φ : CondFormula) :
    φ.dia.Satisfies M w g ↔ (selAccSet M.frame w ∩ φ.truthSet M g).Nonempty := by
  rw [CondFormula.satisfies_dia]
  have hwla := hasWeakLimitAssumption_of_isWeaklyStalnakerian hF
  have hsuc := (M.frame.isWeaklyStalnakerian_iff.mp hF).1
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, sel_subset_selAccSet M.frame (φ.truthSet M g) w hv,
      M.frame.hasSuccess_iff.mp hsuc (φ.truthSet M g) w hv⟩
  · rintro ⟨v, hvAcc, hvφ⟩
    refine Set.nonempty_iff_ne_empty.mpr fun hemp ↦ ?_
    have hinter := inter_selAccSet_eq_empty_of_sel_eq_empty hwla hemp
    have hmem : v ∈ φ.truthSet M g ∩ selAccSet M.frame w := ⟨hvφ, hvAcc⟩
    rw [hinter] at hmem
    exact hmem

/-- Associated frame $\mathcal{F}^* = \langle W, R_f, f, D, d \rangle$ obtained from a selection
frame `F` by replacing `F.acc` with the selection-accessibility relation `selAcc F`. -/
@[expose] def toStalnakerFrame (F : SelectionFrame.{u, v}) : SelectionFrame.{u, v} where
  World := F.World
  Domain := F.Domain
  nonemptyWorld := F.nonemptyWorld
  nonemptyDomain := F.nonemptyDomain
  acc := selAcc F
  sel := F.sel
  localDomain := F.localDomain
  sel_subset_acc P _ _ hv := selAcc_iff.mpr ⟨P, hv⟩

@[simp] theorem toStalnakerFrame_accSet (F : SelectionFrame.{u, v}) (w : F.World) :
    (toStalnakerFrame F).accSet w = selAccSet F w :=
  Set.ext fun v ↦ ((toStalnakerFrame F).mem_accSet_iff w v).trans Iff.rfl

/-- Associated selection structure $\mathcal{M}^* = \langle \mathcal{F}^*, I \rangle$ sharing the
same worlds, domains, selection function, and predicate interpretation as `M`. -/
@[expose] def toStalnakerStructure (M : SelectionStructure.{u, v}) :
    SelectionStructure.{u, v} where
  frame := toStalnakerFrame M.frame
  interp := M.interp

/-- If `F` is weakly Stalnakerian, then `toStalnakerFrame F` is Stalnakerian. -/
theorem isStalnakerian_toStalnakerFrame {F : SelectionFrame.{u, v}}
    (hF : F.IsWeaklyStalnakerian) : (toStalnakerFrame F).IsStalnakerian := by
  have hwla := hasWeakLimitAssumption_of_isWeaklyStalnakerian hF
  rcases F.isWeaklyStalnakerian_iff.mp hF with ⟨hsuc, hwc, hunif, huniq⟩
  refine (toStalnakerFrame F).isStalnakerian_iff.mpr
    ⟨(toStalnakerFrame F).hasSuccess_iff.mpr (F.hasSuccess_iff.mp hsuc),
      (toStalnakerFrame F).hasWeakCentering_iff.mpr (F.hasWeakCentering_iff.mp hwc), ?_,
      (toStalnakerFrame F).hasUniformity_iff.mpr (F.hasUniformity_iff.mp hunif),
      (toStalnakerFrame F).hasUniqueness_iff.mpr (F.hasUniqueness_iff.mp huniq)⟩
  rw [(toStalnakerFrame F).hasLimitAssumption_iff]
  intro P w hemp
  exact toStalnakerFrame_accSet F w ▸ inter_selAccSet_eq_empty_of_sel_eq_empty hwla hemp

/-- Replacing `M.frame.acc` with `selAcc M.frame` preserves satisfaction of every formula. -/
theorem satisfies_toStalnakerStructure_iff (M : SelectionStructure.{u, v}) (w : M.frame.World)
    (g : ℕ → M.frame.Domain) (φ : CondFormula) :
    φ.Satisfies M w g ↔ φ.Satisfies (toStalnakerStructure M) w g := by
  induction φ generalizing w g with
  | atom n idx args =>
    exact (CondFormula.satisfies_atom M w g n idx args).trans
      (CondFormula.satisfies_atom (toStalnakerStructure M) w g n idx args).symm
  | neg φ ih =>
    rw [CondFormula.satisfies_neg M w g,
      CondFormula.satisfies_neg (toStalnakerStructure M) w g]
    exact not_congr (ih w g)
  | imp φ ψ ih₁ ih₂ =>
    rw [CondFormula.satisfies_imp M w g,
      CondFormula.satisfies_imp (toStalnakerStructure M) w g]
    exact imp_congr (ih₁ w g) (ih₂ w g)
  | cond φ ψ ih₁ ih₂ =>
    have hφ : φ.truthSet M g = φ.truthSet (toStalnakerStructure M) g :=
      Set.ext fun v ↦ (φ.mem_truthSet_iff M v g).trans
        ((ih₁ v g).trans (φ.mem_truthSet_iff (toStalnakerStructure M) v g).symm)
    have hψ : ψ.truthSet M g = ψ.truthSet (toStalnakerStructure M) g :=
      Set.ext fun v ↦ (ψ.mem_truthSet_iff M v g).trans
        ((ih₂ v g).trans (ψ.mem_truthSet_iff (toStalnakerStructure M) v g).symm)
    refine (CondFormula.satisfies_cond M w g φ ψ).trans (Iff.trans ?_
      (CondFormula.satisfies_cond (toStalnakerStructure M) w g φ ψ).symm)
    change M.frame.sel (φ.truthSet M g) w ⊆ ψ.truthSet M g ↔
      M.frame.sel (φ.truthSet (toStalnakerStructure M) g) w ⊆
        ψ.truthSet (toStalnakerStructure M) g
    rw [hφ, hψ]
  | all x φ ih =>
    rw [CondFormula.satisfies_all M w g,
      CondFormula.satisfies_all (toStalnakerStructure M) w g]
    exact ⟨fun h a ha ↦ (ih w (Function.update g x a)).mp (h a ha),
      fun h a ha ↦ (ih w (Function.update g x a)).mpr (h a ha)⟩

/-- Frame validity is preserved and reflected by `toStalnakerFrame`. -/
theorem valid_toStalnakerFrame_iff (F : SelectionFrame.{u, v}) (φ : CondFormula) :
    F.Valid φ ↔ (toStalnakerFrame F).Valid φ := by
  simp only [SelectionFrame.valid_iff]
  exact ⟨fun h I w g ↦ (satisfies_toStalnakerStructure_iff ⟨F, I⟩ w g φ).mp (h I w g),
    fun h I w g ↦ (satisfies_toStalnakerStructure_iff ⟨F, I⟩ w g φ).mpr (h I w g)⟩

/-! ### 4. Equivalence of Logics and Universe-Lifting Transfer -/

/-- The logic of weakly Stalnakerian frames coincides with the logic of Stalnakerian frames:
$\mathsf{L}(\mathcal{WS}) = \mathsf{L}(\mathcal{S})$. -/
theorem logicOf_weaklyStalnakerFrames_eq_stalnakerFrames :
    logicOf weaklyStalnakerFrames.{u, v} = logicOf stalnakerFrames.{u, v} := by
  ext φ
  simp only [mem_logicOf_iff, mem_weaklyStalnakerFrames_iff, mem_stalnakerFrames_iff]
  exact ⟨fun h F hS ↦ h F (isWeaklyStalnakerian_of_isStalnakerian hS),
    fun h F hWS ↦ (valid_toStalnakerFrame_iff F φ).mpr
      (h (toStalnakerFrame F) (isStalnakerian_toStalnakerFrame hWS))⟩

/-- Any formula valid across `weaklyStalnakerFrames.{u, v}` is valid on every small weakly
Stalnakerian frame `F : SelectionFrame.{0, 0}` via `SelectionFrame.ulift`. -/
theorem valid_of_mem_logicOf_weaklyStalnakerFrames {φ : CondFormula}
    (hφ : φ ∈ logicOf weaklyStalnakerFrames.{u, v}) {F : SelectionFrame.{0, 0}}
    (hF : F.IsWeaklyStalnakerian) : F.Valid φ := by
  have hulift : F.ulift.{u, v} ∈ weaklyStalnakerFrames.{u, v} :=
    (mem_weaklyStalnakerFrames_iff (F.ulift.{u, v})).mpr
      ((isWeaklyStalnakerian_ulift_iff.{u, v, 0, 0} F).mpr hF)
  exact (frameValid_ulift_iff.{u, v, 0, 0} F φ).mp
    ((mem_logicOf_iff weaklyStalnakerFrames.{u, v} φ).mp hφ (F.ulift.{u, v}) hulift)

/-- Any formula valid across `stalnakerFrames.{u, v}` is valid on every small Stalnakerian frame
`F : SelectionFrame.{0, 0}` via `SelectionFrame.ulift`. -/
theorem valid_of_mem_logicOf_stalnakerFrames {φ : CondFormula}
    (hφ : φ ∈ logicOf stalnakerFrames.{u, v}) {F : SelectionFrame.{0, 0}}
    (hF : F.IsStalnakerian) : F.Valid φ := by
  have hulift : F.ulift.{u, v} ∈ stalnakerFrames.{u, v} :=
    (mem_stalnakerFrames_iff (F.ulift.{u, v})).mpr
      ((isStalnakerian_ulift_iff.{u, v, 0, 0} F).mpr hF)
  exact (frameValid_ulift_iff.{u, v, 0, 0} F φ).mp
    ((mem_logicOf_iff stalnakerFrames.{u, v} φ).mp hφ (F.ulift.{u, v}) hulift)

end Papers.arxiv_2608_07387
