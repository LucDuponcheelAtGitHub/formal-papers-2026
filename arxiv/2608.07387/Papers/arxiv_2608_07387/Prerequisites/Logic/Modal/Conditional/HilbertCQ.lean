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
public import Papers.arxiv_2608_07387.Prerequisites.Logic.Modal.Conditional.GodelCoding
public import Papers.arxiv_2608_07387.Prerequisites.Logic.Modal.Conditional.SyntacticOps
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.RE

/-!
# The Quantified Conditional Calculus `CQ`: Correspondence and Enumerability

This module develops the Hilbert-style quantified conditional calculus `CQ` for first-order
conditional logic with inclusive variable-domain free-logic quantifiers under standard Lean
axioms:
- Syntax of `CQ`: fourteen axiom schemas (`CQAxiom`), five inference rules (`CQProves`), and
  theorem set `cqLogic : Set CondFormula`.
- Exact frame correspondence (`ID` ↔ `HasSuccess`, `MP>` ↔ `HasWeakCentering`, `CSO` ↔
  `HasUniformity`, `CEM` ↔ `HasUniqueness`), soundness, and
  `validSet_cqLogic_iff_isWeaklyStalnakerian`.
- Primitive-recursive axiom and derivation checking (`isCQAxiomCode`, `isCQProofCode`),
  theorem-code enumeration (`enumCQLogicCodes`), recursive enumerability (`rePred_cqLogic`),
  and the general frame-incompleteness reduction.

## Main declarations

- `ConditionalLogic.CQAxiom`, `ConditionalLogic.CQProves`, `ConditionalLogic.cqLogic`.
- `ConditionalLogic.validSet_cqLogic_iff_isWeaklyStalnakerian`,
  `ConditionalLogic.primrec_isCQAxiomCode`, `ConditionalLogic.primrec_isCQProofCode`,
  `ConditionalLogic.rePred_logicCodes_cqLogic`, `ConditionalLogic.rePred_cqLogic`,
  `ConditionalLogic.isFrameIncomplete_of_rePred_of_validSet_iff_isWeaklyStalnakerian`.
-/

public section

namespace ConditionalLogic

universe u v

/-! ### 1. The Hilbert Calculus `CQ` -/

/-- Canonical unary atomic test formula $A_k \coloneqq P^1_k(x_0)$. -/
def unaryAtom (k : ℕ) : CondFormula := .atom 1 k (fun _ ↦ 0)

theorem unaryAtom_def (k : ℕ) : unaryAtom k = .atom 1 k (fun _ ↦ 0) := by rfl

/-- Axiom instances of the Hilbert-style quantified conditional calculus `CQ`, comprising
classical propositional schemas `(P1)`–`(P3)`, inclusive variable-domain free-logic quantifier
schemas `(Q1)`–`(Q4)` allowing empty local domains, and Stalnakerian conditional schemas `(CK)`,
`(ID)`, `(MP>)`, `(CS)`, `(CEM)`, `(CSO)`, and `(MOD)`. -/
inductive CQAxiom : CondFormula → Prop
  | p1 (φ ψ : CondFormula) : CQAxiom (φ.imp (ψ.imp φ))
  | p2 (φ ψ χ : CondFormula) : CQAxiom ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  | p3 (φ ψ : CondFormula) : CQAxiom ((φ.neg.imp ψ.neg).imp (ψ.imp φ))
  | q1 (x : ℕ) (φ ψ : CondFormula) :
      CQAxiom ((CondFormula.all x (φ.imp ψ)).imp ((CondFormula.all x φ).imp (CondFormula.all x ψ)))
  | q2 (x : ℕ) (φ : CondFormula) (h : φ.occursFree x = false) : CQAxiom (φ.imp (.all x φ))
  | q3 (x y : ℕ) (φ : CondFormula) (h : φ.isFreeFor y x = true) :
      CQAxiom (.all y ((CondFormula.all x φ).imp (φ.substVar x y)))
  | q4 (x y : ℕ) (φ : CondFormula) :
      CQAxiom ((CondFormula.all x (.all y φ)).imp (.all y (.all x φ)))
  | ck (φ ψ χ : CondFormula) : CQAxiom ((φ.cond (ψ.imp χ)).imp ((φ.cond ψ).imp (φ.cond χ)))
  | id (φ : CondFormula) : CQAxiom (φ.cond φ)
  | mpCond (φ ψ : CondFormula) : CQAxiom ((φ.cond ψ).imp (φ.imp ψ))
  | cs (φ ψ : CondFormula) : CQAxiom ((φ.and ψ).imp (φ.cond ψ))
  | cem (φ ψ : CondFormula) : CQAxiom ((φ.cond ψ).or (φ.cond ψ.neg))
  | cso (φ ψ χ : CondFormula) :
      CQAxiom (((φ.cond ψ).and (ψ.cond φ)).imp ((φ.cond χ).imp (ψ.cond χ)))
  | mod (φ ψ : CondFormula) : CQAxiom ((φ.neg.cond φ).imp (ψ.cond φ))

/-- Hilbert-style derivability $\vdash_{\mathsf{CQ}} \varphi$ generated from `CQAxiom` by
Modus Ponens (`mp`), Universal Generalization (`ug`), Necessitation (`nec`), Right Conditional
Monotonicity (`rcm`), and Antecedent Equivalence (`rcea`). -/
inductive CQProves : CondFormula → Prop
  | ax {φ : CondFormula} (h : CQAxiom φ) : CQProves φ
  | mp {φ ψ : CondFormula} (hφ : CQProves φ) (himp : CQProves (φ.imp ψ)) : CQProves ψ
  | ug (x : ℕ) {φ : CondFormula} (h : CQProves φ) : CQProves (.all x φ)
  | nec {φ : CondFormula} (h : CQProves φ) : CQProves φ.box
  | rcm (φ : CondFormula) {ψ χ : CondFormula} (h : CQProves (ψ.imp χ)) :
      CQProves ((φ.cond ψ).imp (φ.cond χ))
  | rcea {φ ψ : CondFormula} (χ : CondFormula) (h : CQProves (φ.iff ψ)) :
      CQProves ((φ.cond χ).iff (ψ.cond χ))

/-- The set $\mathrm{Thm}(\mathsf{CQ}) \subseteq \mathcal{L}$ of formulas provable in `CQ`. -/
def cqLogic : Set CondFormula := {φ | CQProves φ}

theorem cqLogic_def : cqLogic = {φ | CQProves φ} := by rfl

@[simp, grind =] theorem mem_cqLogic_iff (φ : CondFormula) : φ ∈ cqLogic ↔ CQProves φ := by rfl

/-! ### 2. Exact Frame Correspondence and Soundness -/

private def threeSetInterp (F : SelectionFrame.{u, v}) (S₀ S₁ S₂ : Set F.World) :
    (n : ℕ) → ℕ → F.World → Set (Fin n → F.Domain)
  | 1, 0, v => Set.ofPred fun _ ↦ v ∈ S₀
  | 1, 1, v => Set.ofPred fun _ ↦ v ∈ S₁
  | 1, 2, v => Set.ofPred fun _ ↦ v ∈ S₂
  | _, _, _ => ∅

private lemma truthSet_unaryAtom_zero (F : SelectionFrame.{u, v}) (S₀ S₁ S₂ : Set F.World)
    (g : ℕ → F.Domain) : (unaryAtom 0).truthSet ⟨F, threeSetInterp F S₀ S₁ S₂⟩ g = S₀ := by
  ext v; rw [CondFormula.mem_truthSet_iff, unaryAtom_def, CondFormula.satisfies_atom]; rfl

private lemma truthSet_unaryAtom_one (F : SelectionFrame.{u, v}) (S₀ S₁ S₂ : Set F.World)
    (g : ℕ → F.Domain) : (unaryAtom 1).truthSet ⟨F, threeSetInterp F S₀ S₁ S₂⟩ g = S₁ := by
  ext v; rw [CondFormula.mem_truthSet_iff, unaryAtom_def, CondFormula.satisfies_atom]; rfl

private lemma truthSet_unaryAtom_two (F : SelectionFrame.{u, v}) (S₀ S₁ S₂ : Set F.World)
    (g : ℕ → F.Domain) : (unaryAtom 2).truthSet ⟨F, threeSetInterp F S₀ S₁ S₂⟩ g = S₂ := by
  ext v; rw [CondFormula.mem_truthSet_iff, unaryAtom_def, CondFormula.satisfies_atom]; rfl

private lemma valid_id_of_hasSuccess {F : SelectionFrame.{u, v}} (hsuc : F.HasSuccess)
    (φ : CondFormula) : F.Valid (φ.cond φ) :=
  (F.valid_iff _).2 fun I w g ↦ by
    rw [CondFormula.satisfies_cond]; exact (F.hasSuccess_iff.1 hsuc) (φ.truthSet ⟨F, I⟩ g) w

theorem hasSuccess_iff_valid_id_atom (F : SelectionFrame.{u, v}) :
    F.HasSuccess ↔ F.Valid ((unaryAtom 0).cond (unaryAtom 0)) := by
  refine ⟨fun h ↦ valid_id_of_hasSuccess h _, fun hval ↦ F.hasSuccess_iff.2 fun P w ↦ ?_⟩
  have hv := (F.valid_iff _).1 hval (threeSetInterp F P ∅ ∅) w (fun _ ↦ F.nonemptyDomain.some)
  simpa only [CondFormula.satisfies_cond, truthSet_unaryAtom_zero] using hv

theorem hasSuccess_iff_forall_valid_id (F : SelectionFrame.{u, v}) :
    F.HasSuccess ↔ ∀ φ : CondFormula, F.Valid (φ.cond φ) :=
  ⟨valid_id_of_hasSuccess, fun h ↦ (hasSuccess_iff_valid_id_atom F).2 (h (unaryAtom 0))⟩

private lemma valid_mpCond_of_hasWeakCentering {F : SelectionFrame.{u, v}}
    (hwc : F.HasWeakCentering) (φ ψ : CondFormula) : F.Valid ((φ.cond ψ).imp (φ.imp ψ)) :=
  (F.valid_iff _).2 fun _ w _ ↦ by
    rw [CondFormula.satisfies_imp, CondFormula.satisfies_cond, CondFormula.satisfies_imp,
      ← CondFormula.mem_truthSet_iff, ← CondFormula.mem_truthSet_iff]
    exact fun hsub hw ↦ hsub ((F.hasWeakCentering_iff.1 hwc) _ w hw)

theorem hasWeakCentering_iff_valid_mpCond_atom (F : SelectionFrame.{u, v}) :
    F.HasWeakCentering ↔ F.Valid (((unaryAtom 0).cond (unaryAtom 1)).imp
      ((unaryAtom 0).imp (unaryAtom 1))) := by
  refine ⟨fun h ↦ valid_mpCond_of_hasWeakCentering h _ _,
    fun hval ↦ F.hasWeakCentering_iff.2 fun P w hw ↦ ?_⟩
  have hv := (F.valid_iff _).1 hval (threeSetInterp F P (F.sel P w) ∅) w
    (fun _ ↦ F.nonemptyDomain.some)
  rw [CondFormula.satisfies_imp, CondFormula.satisfies_cond, CondFormula.satisfies_imp,
    ← CondFormula.mem_truthSet_iff, ← CondFormula.mem_truthSet_iff,
    truthSet_unaryAtom_zero, truthSet_unaryAtom_one] at hv
  exact hv Set.Subset.rfl hw

theorem hasWeakCentering_iff_forall_valid_mpCond (F : SelectionFrame.{u, v}) :
    F.HasWeakCentering ↔ ∀ φ ψ : CondFormula, F.Valid ((φ.cond ψ).imp (φ.imp ψ)) :=
  ⟨valid_mpCond_of_hasWeakCentering,
   fun h ↦ (hasWeakCentering_iff_valid_mpCond_atom F).2 (h (unaryAtom 0) (unaryAtom 1))⟩

private lemma valid_cso_of_hasUniformity {F : SelectionFrame.{u, v}} (hunif : F.HasUniformity)
    (φ ψ χ : CondFormula) : F.Valid (((φ.cond ψ).and (ψ.cond φ)).imp ((φ.cond χ).imp (ψ.cond χ))) :=
  (F.valid_iff _).2 fun _ w _ ↦ by
    simp only [CondFormula.satisfies_imp, CondFormula.satisfies_and, CondFormula.satisfies_cond]
    rintro ⟨hPQ, hQP⟩ hPR; rwa [← (F.hasUniformity_iff.1 hunif) _ _ w hPQ hQP]

theorem hasUniformity_iff_valid_cso_atom (F : SelectionFrame.{u, v}) :
    F.HasUniformity ↔ F.Valid ((((unaryAtom 0).cond (unaryAtom 1)).and
      ((unaryAtom 1).cond (unaryAtom 0))).imp
        (((unaryAtom 0).cond (unaryAtom 2)).imp ((unaryAtom 1).cond (unaryAtom 2)))) := by
  refine ⟨fun h ↦ valid_cso_of_hasUniformity h _ _ _,
    fun hval ↦ F.hasUniformity_iff.2 fun P Q w hPQ hQP ↦ ?_⟩
  have half : ∀ A B : Set F.World, F.sel A w ⊆ B → F.sel B w ⊆ A → F.sel B w ⊆ F.sel A w := by
    intro A B hAB hBA
    have h := (F.valid_iff _).1 hval (threeSetInterp F A B (F.sel A w)) w
      (fun _ ↦ F.nonemptyDomain.some)
    simp only [CondFormula.satisfies_imp, CondFormula.satisfies_and, CondFormula.satisfies_cond,
      truthSet_unaryAtom_zero, truthSet_unaryAtom_one, truthSet_unaryAtom_two] at h
    exact h ⟨hAB, hBA⟩ Set.Subset.rfl
  exact Set.Subset.antisymm (half Q P hQP hPQ) (half P Q hPQ hQP)

theorem hasUniformity_iff_forall_valid_cso (F : SelectionFrame.{u, v}) :
    F.HasUniformity ↔ ∀ φ ψ χ : CondFormula,
      F.Valid (((φ.cond ψ).and (ψ.cond φ)).imp ((φ.cond χ).imp (ψ.cond χ))) :=
  ⟨valid_cso_of_hasUniformity,
   fun h ↦ (hasUniformity_iff_valid_cso_atom F).2 (h (unaryAtom 0) (unaryAtom 1) (unaryAtom 2))⟩

private lemma valid_cem_of_hasUniqueness {F : SelectionFrame.{u, v}} (huniq : F.HasUniqueness)
    (φ ψ : CondFormula) : F.Valid ((φ.cond ψ).or (φ.cond ψ.neg)) :=
  (F.valid_iff _).2 fun I w g ↦ by
    simp only [CondFormula.satisfies_or, CondFormula.satisfies_cond, CondFormula.truthSet_neg]
    by_cases hne : (F.sel (φ.truthSet ⟨F, I⟩ g) w).Nonempty
    · obtain ⟨u, hu⟩ := hne
      by_cases huψ : u ∈ ψ.truthSet ⟨F, I⟩ g
      · exact Or.inl fun v hv ↦ (F.hasUniqueness_iff.1 huniq) _ w hv hu ▸ huψ
      · exact Or.inr fun v hv ↦ (F.hasUniqueness_iff.1 huniq) _ w hv hu ▸ huψ
    · rw [Set.not_nonempty_iff_eq_empty] at hne; exact Or.inl (hne ▸ Set.empty_subset _)

theorem hasUniqueness_iff_valid_cem_atom (F : SelectionFrame.{u, v}) :
    F.HasUniqueness ↔ F.Valid (((unaryAtom 0).cond (unaryAtom 1)).or
      ((unaryAtom 0).cond (unaryAtom 1).neg)) := by
  refine ⟨fun h ↦ valid_cem_of_hasUniqueness h _ _,
    fun hval ↦ F.hasUniqueness_iff.2 fun P w u v hu hv ↦ ?_⟩
  have h := (F.valid_iff _).1 hval (threeSetInterp F P {v} ∅) w (fun _ ↦ F.nonemptyDomain.some)
  simp only [CondFormula.satisfies_or, CondFormula.satisfies_cond, CondFormula.truthSet_neg,
    truthSet_unaryAtom_zero, truthSet_unaryAtom_one] at h
  exact h.elim (fun hp ↦ hp hu) fun hn ↦ False.elim (hn hv rfl)

theorem hasUniqueness_iff_forall_valid_cem (F : SelectionFrame.{u, v}) :
    F.HasUniqueness ↔ ∀ φ ψ : CondFormula, F.Valid ((φ.cond ψ).or (φ.cond ψ.neg)) :=
  ⟨valid_cem_of_hasUniqueness,
   fun h ↦ (hasUniqueness_iff_valid_cem_atom F).2 (h (unaryAtom 0) (unaryAtom 1))⟩

theorem satisfies_of_cqAxiom {M : SelectionStructure.{u, v}}
    (hWS : M.frame.IsWeaklyStalnakerian) {φ : CondFormula} (hax : CQAxiom φ)
    (w : M.frame.World) (g : ℕ → M.frame.Domain) : φ.Satisfies M w g := by
  obtain ⟨hsuc, hwc, hunif, huniq⟩ := M.frame.isWeaklyStalnakerian_iff.1 hWS
  cases hax with
  | p1 _ _ => simp only [CondFormula.satisfies_imp]; exact fun h _ ↦ h
  | p2 _ _ _ => simp only [CondFormula.satisfies_imp]; exact fun h₁ h₂ h₃ ↦ h₁ h₃ (h₂ h₃)
  | p3 _ _ =>
    simp only [CondFormula.satisfies_imp, CondFormula.satisfies_neg]
    exact fun h hψ ↦ by_contra fun hφ ↦ h hφ hψ
  | q1 _ _ _ =>
    simp only [CondFormula.satisfies_imp, CondFormula.satisfies_all]
    exact fun h₁ h₂ a ha ↦ h₁ a ha (h₂ a ha)
  | q2 x _ hfree =>
    simp only [CondFormula.satisfies_imp, CondFormula.satisfies_all]; intro hψ a _
    refine (CondFormula.satisfies_congr_freeVars (fun z hz ↦ ?_) w).1 hψ
    have hzx : z ≠ x := fun heq ↦ by rw [heq, hfree] at hz; cases hz
    simp [hzx]
  | q3 x y _ hff =>
    simp only [CondFormula.satisfies_all, CondFormula.satisfies_imp]; intro b hb hall
    rw [CondFormula.satisfies_substVar_iff_of_isFreeFor hff]
    simpa only [Function.update_self] using hall b hb
  | q4 x y _ =>
    simp only [CondFormula.satisfies_imp, CondFormula.satisfies_all]; intro h b hb a ha
    by_cases hxy : x = y
    · subst hxy; simpa only [Function.update_idem] using h a ha a ha
    · rw [Function.update_comm (Ne.symm hxy)]; exact h a ha b hb
  | ck _ _ _ =>
    simp only [CondFormula.satisfies_imp, CondFormula.satisfies_cond, CondFormula.truthSet_imp]
    exact fun h₁ h₂ v hv ↦ (h₁ hv).elim (fun hnψ ↦ absurd (h₂ hv) hnψ) id
  | id ψ => exact (M.frame.valid_iff _).1 (valid_id_of_hasSuccess hsuc ψ) M.interp w g
  | mpCond ψ χ => exact (M.frame.valid_iff _).1 (valid_mpCond_of_hasWeakCentering hwc ψ χ) _ w g
  | cs ψ χ =>
    rw [CondFormula.satisfies_imp, CondFormula.satisfies_and, CondFormula.satisfies_cond,
      ← CondFormula.mem_truthSet_iff, ← CondFormula.mem_truthSet_iff]
    exact fun ⟨hψ, hχ⟩ v hv ↦ ((M.frame.hasUniqueness_iff.1 huniq) _ w hv
      ((M.frame.hasWeakCentering_iff.1 hwc) _ w hψ)) ▸ hχ
  | cem ψ χ => exact (M.frame.valid_iff _).1 (valid_cem_of_hasUniqueness huniq ψ χ) _ w g
  | cso ψ χ θ => exact (M.frame.valid_iff _).1 (valid_cso_of_hasUniformity hunif ψ χ θ) _ w g
  | mod ψ χ =>
    simp only [CondFormula.satisfies_imp, CondFormula.satisfies_cond, CondFormula.truthSet_neg]
    intro hneg v hv
    have hemp : M.frame.sel (ψ.truthSet M g)ᶜ w = ∅ := Set.eq_empty_iff_forall_notMem.2
      fun u hu ↦ (M.frame.hasSuccess_iff.1 hsuc _ w hu) (hneg hu)
    by_contra hvψ
    have heq := (M.frame.hasUniformity_iff.1 hunif) _ _ w (hemp ▸ Set.empty_subset _)
      (fun u hu ↦ (M.frame.hasUniqueness_iff.1 huniq _ w hu hv) ▸ hvψ)
    rw [← heq, hemp] at hv; exact hv

theorem satisfies_of_cqProves {M : SelectionStructure.{u, v}}
    (hWS : M.frame.IsWeaklyStalnakerian) {φ : CondFormula} (h : CQProves φ)
    (w : M.frame.World) (g : ℕ → M.frame.Domain) : φ.Satisfies M w g := by
  induction h generalizing w g with
  | ax hax => exact satisfies_of_cqAxiom hWS hax w g
  | mp _ _ ihφ ihimp => exact (CondFormula.satisfies_imp M w g _ _).1 (ihimp w g) (ihφ w g)
  | ug x _ ih => simp only [CondFormula.satisfies_all]; exact fun a _ ↦ ih w (Function.update g x a)
  | @nec ψ _ ih =>
    simp only [CondFormula.satisfies_box]
    have hts : (ψ.truthSet M g)ᶜ = ∅ := by ext v; simp [ih v g]
    rw [hts, ← Set.subset_empty_iff]
    exact (M.frame.hasSuccess_iff.1 (M.frame.isWeaklyStalnakerian_iff.1 hWS).1) ∅ w
  | @rcm θ ψ χ _ ih =>
    simp only [CondFormula.satisfies_imp, CondFormula.satisfies_cond]; intro hsub v hv
    exact (CondFormula.mem_truthSet_iff M v g χ).2 <| (CondFormula.satisfies_imp M v g ψ χ).1
      (ih v g) ((CondFormula.mem_truthSet_iff M v g ψ).1 (hsub hv))
  | @rcea ψ₁ ψ₂ χ _ ih =>
    simp only [CondFormula.satisfies_iff, CondFormula.satisfies_cond]
    have heq : ψ₁.truthSet M g = ψ₂.truthSet M g := Set.ext fun v ↦
      (CondFormula.mem_truthSet_iff M v g ψ₁).trans <|
        ((CondFormula.satisfies_iff M v g _ _).1 (ih v g)).trans
          (CondFormula.mem_truthSet_iff M v g ψ₂).symm
    rw [heq]

theorem validSet_cqLogic_of_isWeaklyStalnakerian {F : SelectionFrame.{u, v}}
    (hWS : F.IsWeaklyStalnakerian) : F.ValidSet cqLogic :=
  (F.validSet_iff cqLogic).2 fun φ hφ ↦ (F.valid_iff φ).2 fun I w g ↦
    satisfies_of_cqProves (M := ⟨F, I⟩) hWS ((mem_cqLogic_iff φ).1 hφ) w g

theorem cqLogic_subset_logicOf_weaklyStalnakerFrames :
    cqLogic ⊆ logicOf weaklyStalnakerFrames.{u, v} := fun φ hφ ↦
  (mem_logicOf_iff _ φ).2 fun F hF ↦ (F.validSet_iff cqLogic).1
    (validSet_cqLogic_of_isWeaklyStalnakerian ((mem_weaklyStalnakerFrames_iff F).1 hF)) φ hφ

theorem cqLogic_subset_logicOf_stalnakerFrames :
    cqLogic ⊆ logicOf stalnakerFrames.{u, v} := fun φ hφ ↦
  (mem_logicOf_iff _ φ).2 fun F hF ↦ by
    obtain ⟨h1, h2, _, h4, h5⟩ := F.isStalnakerian_iff.1 ((mem_stalnakerFrames_iff F).1 hF)
    exact (mem_logicOf_iff _ φ).1 (cqLogic_subset_logicOf_weaklyStalnakerFrames hφ) F
      ((mem_weaklyStalnakerFrames_iff F).2 (F.isWeaklyStalnakerian_iff.2 ⟨h1, h2, h4, h5⟩))

/-- Exact characterization of `CQ`-frames: a selection frame validates `cqLogic` if and only if
it is weakly Stalnakerian. -/
theorem validSet_cqLogic_iff_isWeaklyStalnakerian (F : SelectionFrame.{u, v}) :
    F.ValidSet cqLogic ↔ F.IsWeaklyStalnakerian := by
  refine ⟨fun hV ↦ ?_, validSet_cqLogic_of_isWeaklyStalnakerian⟩
  rw [F.validSet_iff] at hV; rw [F.isWeaklyStalnakerian_iff]
  exact ⟨(hasSuccess_iff_valid_id_atom F).2 (hV _ (CQProves.ax (.id _))),
    (hasWeakCentering_iff_valid_mpCond_atom F).2 (hV _ (CQProves.ax (.mpCond _ _))),
    (hasUniformity_iff_valid_cso_atom F).2 (hV _ (CQProves.ax (.cso _ _ _))),
    (hasUniqueness_iff_valid_cem_atom F).2 (hV _ (CQProves.ax (.cem _ _)))⟩

/-! ### 3. Primitive-Recursive Proof Checking and Recursive Enumerability -/

private def negSub (c : ℕ) : ℕ := c.unpair.2

private def binLeft (c : ℕ) : ℕ := c.unpair.2.unpair.1

private def binRight (c : ℕ) : ℕ := c.unpair.2.unpair.2

private lemma primrec_negSub : Primrec negSub := Primrec.snd.comp Primrec.unpair

private lemma primrec_binLeft : Primrec binLeft :=
  Primrec.fst.comp (Primrec.unpair.comp primrec_negSub)

private lemma primrec_binRight : Primrec binRight :=
  Primrec.snd.comp (Primrec.unpair.comp primrec_negSub)

private lemma isCondCode_encode (φ : CondFormula) : isCondCode (encodeCondFormula φ) = true :=
  (isCondCode_iff _).2 ⟨φ, rfl⟩

private def bExists (bound : ℕ) (p : ℕ → Bool) : Bool := (List.range bound).any p

private def bForall (bound : ℕ) (p : ℕ → Bool) : Bool := (List.range bound).all p

private lemma bExists_iff {b : ℕ} {p : ℕ → Bool} : bExists b p = true ↔ ∃ k < b, p k = true := by
  simp [bExists, List.any_eq_true, List.mem_range]

private lemma bForall_iff {b : ℕ} {p : ℕ → Bool} : bForall b p = true ↔ ∀ k < b, p k = true := by
  simp [bForall, List.all_eq_true, List.mem_range]

private lemma primrec_bExists {α : Type*} [Primcodable α] {bound : α → ℕ} {p : α → ℕ → Bool}
    (hb : Primrec bound) (hp : Primrec₂ p) : Primrec fun a ↦ bExists (bound a) (p a) := by
  refine (Primrec.list_foldr (Primrec.list_range.comp hb) (.const false) (Primrec.or.comp
    (hp.comp .fst (Primrec.fst.comp .snd)) (Primrec.snd.comp .snd)).to₂).of_eq fun a ↦ ?_
  dsimp only [bExists]; induction List.range (bound a) with | nil => rfl | cons _ _ ih => simp [ih]

private lemma primrec_bForall {α : Type*} [Primcodable α] {bound : α → ℕ} {p : α → ℕ → Bool}
    (hb : Primrec bound) (hp : Primrec₂ p) : Primrec fun a ↦ bForall (bound a) (p a) := by
  refine (Primrec.list_foldr (Primrec.list_range.comp hb) (.const true) (Primrec.and.comp
    (hp.comp .fst (Primrec.fst.comp .snd)) (Primrec.snd.comp .snd)).to₂).of_eq fun a ↦ ?_
  dsimp only [bForall]; induction List.range (bound a) with | nil => rfl | cons _ _ ih => simp [ih]

/-- Primitive-recursive recognizer deciding whether `m : ℕ` is the Gödel code of an axiom
instance in `CQAxiom`. -/
def isCQAxiomCode (m : ℕ) : Bool :=
  let l := binLeft m; let r := binRight m
  let ll := binLeft l; let lr := binRight l; let rl := binLeft r; let rr := binRight r
  (isCondCode l && isCondCode rl && decide (m = condImpCode l (condImpCode rl l))) ||
  (isCondCode ll && isCondCode (binLeft lr) && isCondCode (binRight lr) &&
    decide (m = condImpCode (condImpCode ll (condImpCode (binLeft lr) (binRight lr)))
      (condImpCode (condImpCode ll (binLeft lr)) (condImpCode ll (binRight lr))))) ||
  (isCondCode rr && isCondCode rl && decide (m = condImpCode
    (condImpCode (condNegCode rr) (condNegCode rl)) (condImpCode rl rr))) ||
  (isCondCode (binLeft lr) && isCondCode (binRight lr) && decide (m = condImpCode
    (condAllCode ll (condImpCode (binLeft lr) (binRight lr)))
    (condImpCode (condAllCode ll (binLeft lr)) (condAllCode ll (binRight lr))))) ||
  (isCondCode l && !(occursFreeCode rl l) && decide (m = condImpCode l (condAllCode rl l))) ||
  (isCondCode (binRight rl) && isFreeForCode (l, binLeft rl) (binRight rl) &&
    decide (m = condAllCode l (condImpCode (condAllCode (binLeft rl) (binRight rl))
      (substVarCode (binLeft rl, l) (binRight rl))))) ||
  (isCondCode (binRight lr) && decide (m = condImpCode
    (condAllCode ll (condAllCode (binLeft lr) (binRight lr)))
    (condAllCode (binLeft lr) (condAllCode ll (binRight lr))))) ||
  (isCondCode ll && isCondCode (binLeft lr) && isCondCode (binRight lr) &&
    decide (m = condImpCode (condCondCode ll (condImpCode (binLeft lr) (binRight lr)))
      (condImpCode (condCondCode ll (binLeft lr)) (condCondCode ll (binRight lr))))) ||
  (isCondCode l && decide (m = condCondCode l l)) ||
  (isCondCode ll && isCondCode lr &&
    decide (m = condImpCode (condCondCode ll lr) (condImpCode ll lr))) ||
  (isCondCode rl && isCondCode rr &&
    decide (m = condImpCode (condAndCode rl rr) (condCondCode rl rr))) ||
  (isCondCode (binLeft (negSub l)) && isCondCode (binRight (negSub l)) &&
    decide (m = condOrCode (condCondCode (binLeft (negSub l)) (binRight (negSub l)))
      (condCondCode (binLeft (negSub l)) (condNegCode (binRight (negSub l)))))) ||
  (isCondCode (binLeft rl) && isCondCode (binLeft rr) && isCondCode (binRight rl) &&
    decide (m = condImpCode (condAndCode (condCondCode (binLeft rl) (binLeft rr))
      (condCondCode (binLeft rr) (binLeft rl))) (condImpCode
      (condCondCode (binLeft rl) (binRight rl)) (condCondCode (binLeft rr) (binRight rl))))) ||
  (isCondCode rr && isCondCode rl &&
    decide (m = condImpCode (condCondCode (condNegCode rr) rr) (condCondCode rl rr)))

theorem primrec_isCQAxiomCode : Primrec isCQAxiomCode := by
  have pl := primrec_binLeft; have pr := primrec_binRight
  have pll := pl.comp pl; have plr := pr.comp pl; have prl := pl.comp pr; have prr := pr.comp pr
  have pllr := pl.comp plr; have prlr := pr.comp plr; have plrl := pl.comp prl
  have prrl := pr.comp prl; have plrr := pl.comp prr; have pnl := primrec_negSub.comp pl
  have plnl := pl.comp pnl; have prnl := pr.comp pnl
  have eqm {f : ℕ → ℕ} (hf : Primrec f) := Primrec.eq.decide.comp .id hf
  have ic {f : ℕ → ℕ} (hf : Primrec f) := primrec_isCondCode.comp hf
  have a2 {f g : ℕ → Bool} (hf : Primrec f) (hg : Primrec g) := Primrec.and.comp hf hg
  have a3 {f g h : ℕ → Bool} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) := a2 (a2 hf hg) hh
  have a4 {f g h k : ℕ → Bool} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h)
      (hk : Primrec k) := a2 (a3 hf hg hh) hk
  have impp {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) := primrec₂_condImpCode.comp hf hg
  have cndp {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) := primrec₂_condCondCode.comp hf hg
  have allp {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) := primrec₂_condAllCode.comp hf hg
  have negp {f : ℕ → ℕ} (hf : Primrec f) := primrec_condNegCode.comp hf
  have hp1 := a3 (ic pl) (ic prl) (eqm (impp pl (impp prl pl)))
  have hp2 := a4 (ic pll) (ic pllr) (ic prlr)
    (eqm (impp (impp pll (impp pllr prlr)) (impp (impp pll pllr) (impp pll prlr))))
  have hp3 := a3 (ic prr) (ic prl) (eqm (impp (impp (negp prr) (negp prl)) (impp prl prr)))
  have hq1 := a3 (ic pllr) (ic prlr)
    (eqm (impp (allp pll (impp pllr prlr)) (impp (allp pll pllr) (allp pll prlr))))
  have hq2 := a3 (ic pl) (Primrec.not.comp (primrec₂_occursFreeCode.comp prl pl))
    (eqm (impp pl (allp prl pl)))
  have hq3 := a3 (ic prrl) (primrec₂_isFreeForCode.comp (pl.pair plrl) prrl)
    (eqm (allp pl (impp (allp plrl prrl) (primrec₂_substVarCode.comp (plrl.pair pl) prrl))))
  have hq4 := a2 (ic prlr) (eqm (impp (allp pll (allp pllr prlr)) (allp pllr (allp pll prlr))))
  have hck := a4 (ic pll) (ic pllr) (ic prlr)
    (eqm (impp (cndp pll (impp pllr prlr)) (impp (cndp pll pllr) (cndp pll prlr))))
  have hid := a2 (ic pl) (eqm (cndp pl pl))
  have hmp := a3 (ic pll) (ic plr) (eqm (impp (cndp pll plr) (impp pll plr)))
  have hcs := a3 (ic prl) (ic prr) (eqm (impp (primrec₂_condAndCode.comp prl prr) (cndp prl prr)))
  have hcem := a3 (ic plnl) (ic prnl)
    (eqm (primrec₂_condOrCode.comp (cndp plnl prnl) (cndp plnl (negp prnl))))
  have hcso := a4 (ic plrl) (ic plrr) (ic prrl) (eqm (impp
    (primrec₂_condAndCode.comp (cndp plrl plrr) (cndp plrr plrl))
    (impp (cndp plrl prrl) (cndp plrr prrl))))
  have hmod := a3 (ic prr) (ic prl) (eqm (impp (cndp (negp prr) prr) (cndp prl prr)))
  exact Primrec.or.comp (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp
    (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp
      (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp hp1 hp2) hp3) hq1) hq2) hq3) hq4)
      hck) hid) hmp) hcs) hcem) hcso) hmod

@[simp, grind =] theorem isCQAxiomCode_iff (m : ℕ) :
    isCQAxiomCode m = true ↔ ∃ φ : CondFormula, encodeCondFormula φ = m ∧ CQAxiom φ := by
  refine ⟨fun hm ↦ ?_, fun ⟨_, h, hax⟩ ↦ ?_⟩
  · simp only [isCQAxiomCode, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      isCondCode_iff, decide_eq_true_eq] at hm
    rcases hm with (((((((((((((⟨⟨⟨φ, hφ⟩, ⟨ψ, hψ⟩⟩, hm⟩ | ⟨⟨⟨⟨φ, hφ⟩, ⟨ψ, hψ⟩⟩, ⟨χ, hχ⟩⟩, hm⟩) |
        ⟨⟨⟨φ, hφ⟩, ⟨ψ, hψ⟩⟩, hm⟩) | ⟨⟨⟨φ, hφ⟩, ⟨ψ, hψ⟩⟩, hm⟩) | ⟨⟨⟨φ, hφ⟩, hf⟩, hm⟩) |
        ⟨⟨⟨φ, hφ⟩, hff⟩, hm⟩) | ⟨⟨φ, hφ⟩, hm⟩) | ⟨⟨⟨⟨φ, hφ⟩, ⟨ψ, hψ⟩⟩, ⟨χ, hχ⟩⟩, hm⟩) |
        ⟨⟨φ, hφ⟩, hm⟩) | ⟨⟨⟨φ, hφ⟩, ⟨ψ, hψ⟩⟩, hm⟩) | ⟨⟨⟨φ, hφ⟩, ⟨ψ, hψ⟩⟩, hm⟩) |
        ⟨⟨⟨φ, hφ⟩, ⟨ψ, hψ⟩⟩, hm⟩) | ⟨⟨⟨⟨φ, hφ⟩, ⟨ψ, hψ⟩⟩, ⟨χ, hχ⟩⟩, hm⟩) |
        ⟨⟨⟨φ, hφ⟩, ⟨ψ, hψ⟩⟩, hm⟩)
    · simp only [← hφ, ← hψ, condImpCode_encodeCondFormula] at hm; exact ⟨_, hm.symm, .p1 φ ψ⟩
    · simp only [← hφ, ← hψ, ← hχ, condImpCode_encodeCondFormula] at hm
      exact ⟨_, hm.symm, .p2 φ ψ χ⟩
    · simp only [← hφ, ← hψ, condNegCode_encodeCondFormula, condImpCode_encodeCondFormula] at hm
      exact ⟨_, hm.symm, .p3 φ ψ⟩
    · simp only [← hφ, ← hψ, condImpCode_encodeCondFormula, condAllCode_encodeCondFormula] at hm
      exact ⟨_, hm.symm, .q1 _ φ ψ⟩
    · rw [← hφ, occursFreeCode_encodeCondFormula] at hf
      simp only [← hφ, condAllCode_encodeCondFormula, condImpCode_encodeCondFormula] at hm
      exact ⟨_, hm.symm, .q2 _ φ hf⟩
    · rw [← hφ, isFreeForCode_encodeCondFormula] at hff
      simp only [← hφ, substVarCode_encodeCondFormula, condAllCode_encodeCondFormula,
        condImpCode_encodeCondFormula] at hm; exact ⟨_, hm.symm, .q3 _ _ φ hff⟩
    · simp only [← hφ, condAllCode_encodeCondFormula, condImpCode_encodeCondFormula] at hm
      exact ⟨_, hm.symm, .q4 _ _ φ⟩
    · simp only [← hφ, ← hψ, ← hχ, condImpCode_encodeCondFormula,
        condCondCode_encodeCondFormula] at hm; exact ⟨_, hm.symm, .ck φ ψ χ⟩
    · rw [← hφ, condCondCode_encodeCondFormula] at hm; exact ⟨_, hm.symm, .id φ⟩
    · simp only [← hφ, ← hψ, condCondCode_encodeCondFormula, condImpCode_encodeCondFormula] at hm
      exact ⟨_, hm.symm, .mpCond φ ψ⟩
    · simp only [← hφ, ← hψ, condAndCode_encodeCondFormula, condCondCode_encodeCondFormula,
        condImpCode_encodeCondFormula] at hm; exact ⟨_, hm.symm, .cs φ ψ⟩
    · simp only [← hφ, ← hψ, condNegCode_encodeCondFormula, condCondCode_encodeCondFormula,
        condOrCode_encodeCondFormula] at hm; exact ⟨_, hm.symm, .cem φ ψ⟩
    · simp only [← hφ, ← hψ, ← hχ, condCondCode_encodeCondFormula, condAndCode_encodeCondFormula,
        condImpCode_encodeCondFormula] at hm; exact ⟨_, hm.symm, .cso φ ψ χ⟩
    · simp only [← hφ, ← hψ, condNegCode_encodeCondFormula, condCondCode_encodeCondFormula,
        condImpCode_encodeCondFormula] at hm; exact ⟨_, hm.symm, .mod φ ψ⟩
  · subst h; cases hax <;> simp [isCQAxiomCode, negSub, binLeft, binRight, CondFormula.or_def,
      CondFormula.and_def, condNegCode_def, condImpCode_def, condCondCode_def, condAllCode_def,
      condOrCode_def, condAndCode_def, isCondCode_encode, *]

private def mpStepCode (c₁ c₂ c : ℕ) : Bool :=
  isCondCode c₁ && isCondCode c && decide (c₂ = condImpCode c₁ c)

private def unaryStepCode (c₁ c : ℕ) : Bool :=
  let a1 := binLeft (binLeft c); let b1 := binRight (binLeft c); let d1 := binRight (binRight c)
  let u2 := binLeft (binLeft (negSub c)); let v2 := binRight (binLeft (negSub c))
  let a2 := binLeft u2; let d2 := binRight u2; let b2 := binLeft v2
  (isCondCode c₁ && decide (c = condAllCode (binLeft c) c₁)) ||
  (isCondCode c₁ && decide (c = condBoxCode c₁)) ||
  (isCondCode a1 && isCondCode b1 && isCondCode d1 && decide (c₁ = condImpCode b1 d1) &&
    decide (c = condImpCode (condCondCode a1 b1) (condCondCode a1 d1))) ||
  (isCondCode a2 && isCondCode b2 && isCondCode d2 && decide (c₁ = condIffCode a2 b2) &&
    decide (c = condIffCode (condCondCode a2 d2) (condCondCode b2 d2)))

private lemma primrec_mpStepCode : Primrec fun q : ℕ × ℕ × ℕ ↦ mpStepCode q.1 q.2.1 q.2.2 :=
  Primrec.and.comp (Primrec.and.comp (primrec_isCondCode.comp .fst)
    (primrec_isCondCode.comp (Primrec.snd.comp .snd))) (Primrec.eq.decide.comp
    (Primrec.fst.comp .snd) (primrec₂_condImpCode.comp .fst (Primrec.snd.comp .snd)))

private lemma primrec₂_unaryStepCode : Primrec₂ unaryStepCode := by
  have pc₁ : Primrec fun p : ℕ × ℕ ↦ p.1 := .fst; have pc : Primrec fun p : ℕ × ℕ ↦ p.2 := .snd
  have pl := primrec_binLeft.comp pc; have pr := primrec_binRight.comp pc
  have pa1 := primrec_binLeft.comp pl; have pb1 := primrec_binRight.comp pl
  have pd1 := primrec_binRight.comp pr; have pnl := primrec_binLeft.comp (primrec_negSub.comp pc)
  have pu2 := primrec_binLeft.comp pnl; have pv2 := primrec_binRight.comp pnl
  have pa2 := primrec_binLeft.comp pu2; have pd2 := primrec_binRight.comp pu2
  have pb2 := primrec_binLeft.comp pv2
  have ic {f : ℕ × ℕ → ℕ} (hf : Primrec f) := primrec_isCondCode.comp hf
  have a5 {f₁ f₂ f₃ f₄ f₅ : ℕ × ℕ → Bool} (h1 : Primrec f₁) (h2 : Primrec f₂)
      (h3 : Primrec f₃) (h4 : Primrec f₄) (h5 : Primrec f₅) :=
    Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp h1 h2) h3) h4) h5
  have hug := Primrec.and.comp (ic pc₁)
    (Primrec.eq.decide.comp pc (primrec₂_condAllCode.comp pl pc₁))
  have hnec := Primrec.and.comp (ic pc₁) (Primrec.eq.decide.comp pc (primrec_condBoxCode.comp pc₁))
  have hrcm := a5 (ic pa1) (ic pb1) (ic pd1)
    (Primrec.eq.decide.comp pc₁ (primrec₂_condImpCode.comp pb1 pd1)) (Primrec.eq.decide.comp pc
      (primrec₂_condImpCode.comp (primrec₂_condCondCode.comp pa1 pb1)
        (primrec₂_condCondCode.comp pa1 pd1)))
  have hrcea := a5 (ic pa2) (ic pb2) (ic pd2)
    (Primrec.eq.decide.comp pc₁ (primrec₂_condIffCode.comp pa2 pb2)) (Primrec.eq.decide.comp pc
      (primrec₂_condIffCode.comp (primrec₂_condCondCode.comp pa2 pd2)
        (primrec₂_condCondCode.comp pb2 pd2)))
  exact (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp hug hnec) hrcm) hrcea).to₂

private def isCQStepCode (l : List ℕ) (t c : ℕ) : Bool :=
  isCQAxiomCode c || (bExists t fun t₁ ↦ bExists t fun t₂ ↦ mpStepCode (l.getD t₁ 0)
    (l.getD t₂ 0) c) || (bExists t fun t₁ ↦ unaryStepCode (l.getD t₁ 0) c)

/-- Primitive-recursive finite proof checker for `CQ`: `isCQProofCode (p, m) = true` iff `p`
encodes via `Denumerable.ofNat (List ℕ)` a nonempty finite Hilbert derivation in `CQ` ending
with formula code `m`. -/
def isCQProofCode (pm : ℕ × ℕ) : Bool :=
  let l := Denumerable.ofNat (List ℕ) pm.1
  decide (1 ≤ l.length) && decide (l.getD (l.length - 1) 0 = pm.2) &&
    bForall l.length fun t ↦ isCQStepCode l t (l.getD t 0)

theorem primrec_isCQProofCode : Primrec isCQProofCode := by
  have pl : Primrec fun pm : ℕ × ℕ ↦ Denumerable.ofNat (List ℕ) pm.1 :=
    (Primrec.ofNat (List ℕ)).comp .fst
  have plen := Primrec.list_length.comp pl
  have hstep : Primrec₂ fun (pm : ℕ × ℕ) (t : ℕ) ↦
      isCQStepCode (Denumerable.ofNat (List ℕ) pm.1) t
        ((Denumerable.ofNat (List ℕ) pm.1).getD t 0) := by
    have ql := pl.comp (Primrec.fst (α := ℕ × ℕ) (β := ℕ))
    have qt : Primrec fun q : (ℕ × ℕ) × ℕ ↦ q.2 := .snd
    have qc := (Primrec.list_getD 0).comp ql qt
    have rl := ql.comp (Primrec.fst.comp (Primrec.fst (α := ((ℕ × ℕ) × ℕ) × ℕ) (β := ℕ)))
    have rc := qc.comp (Primrec.fst.comp (Primrec.fst (α := ((ℕ × ℕ) × ℕ) × ℕ) (β := ℕ)))
    have rt₁ : Primrec fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.2 := Primrec.snd.comp .fst
    have hmp := primrec_bExists qt (primrec_bExists (qt.comp .fst)
      (primrec_mpStepCode.comp (((Primrec.list_getD 0).comp rl rt₁).pair
        (((Primrec.list_getD 0).comp rl .snd).pair rc))).to₂).to₂
    have hun := primrec_bExists qt (primrec₂_unaryStepCode.comp
      ((Primrec.list_getD 0).comp (ql.comp .fst) .snd) (qc.comp .fst)).to₂
    exact (Primrec.or.comp (Primrec.or.comp (primrec_isCQAxiomCode.comp qc) hmp) hun).to₂
  exact Primrec.and.comp (Primrec.and.comp (Primrec.nat_le.decide.comp (.const 1) plen)
    (Primrec.eq.decide.comp
      ((Primrec.list_getD 0).comp pl (Primrec.nat_sub.comp plen (.const 1))) .snd))
    (primrec_bForall plen hstep)

private lemma getD_append_left {l₁ l₂ : List ℕ} {k : ℕ} (hk : k < l₁.length) :
    (l₁ ++ l₂).getD k 0 = l₁.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private lemma getD_append_right {l₁ l₂ : List ℕ} {s : ℕ} :
    (l₁ ++ l₂).getD (l₁.length + s) 0 = l₂.getD s 0 := by
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right l₁.length s), Nat.add_sub_cancel_left]

private lemma getD_snoc_last (l : List ℕ) (c : ℕ) : (l ++ [c]).getD l.length 0 = c := by
  have h := getD_append_right (l₁ := l) (l₂ := [c]) (s := 0); rwa [Nat.add_zero] at h

private def isCQValidDeriv (l : List ℕ) : Prop :=
  ∀ t < l.length, isCQStepCode l t (l.getD t 0) = true

private lemma isCQStepCode_prefix {l₁ l₂ : List ℕ} {t : ℕ} (hlt : t < l₁.length)
    (hstep : isCQStepCode l₁ t (l₁.getD t 0) = true) :
    isCQStepCode (l₁ ++ l₂) t ((l₁ ++ l₂).getD t 0) = true := by
  rw [getD_append_left hlt]; simp only [isCQStepCode, Bool.or_eq_true, bExists_iff] at hstep ⊢
  rcases hstep with (hax | ⟨t₁, ht₁, t₂, ht₂, hmp⟩) | ⟨t₁, ht₁, hun⟩
  · exact Or.inl (Or.inl hax)
  · refine Or.inl (Or.inr ⟨t₁, ht₁, t₂, ht₂, ?_⟩)
    rwa [getD_append_left (ht₁.trans hlt), getD_append_left (ht₂.trans hlt)]
  · refine Or.inr ⟨t₁, ht₁, ?_⟩; rwa [getD_append_left (ht₁.trans hlt)]

private lemma isCQValidDeriv_append {l₁ l₂ : List ℕ} (h₁ : isCQValidDeriv l₁)
    (h₂ : isCQValidDeriv l₂) : isCQValidDeriv (l₁ ++ l₂) := by
  intro t ht; rw [List.length_append] at ht
  by_cases hlt : t < l₁.length
  · exact isCQStepCode_prefix hlt (h₁ t hlt)
  · obtain ⟨s, rfl⟩ : ∃ s, t = l₁.length + s := ⟨t - l₁.length, (Nat.add_sub_of_le (by omega)).symm⟩
    have hstep := h₂ s (by omega); rw [getD_append_right]
    simp only [isCQStepCode, Bool.or_eq_true, bExists_iff] at hstep ⊢
    rcases hstep with (hax | ⟨s₁, hs₁, s₂, hs₂, hmp⟩) | ⟨s₁, hs₁, hun⟩
    · exact Or.inl (Or.inl hax)
    · refine Or.inl (Or.inr ⟨l₁.length + s₁, by omega, l₁.length + s₂, by omega, ?_⟩)
      rwa [getD_append_right, getD_append_right]
    · refine Or.inr ⟨l₁.length + s₁, by omega, ?_⟩; rwa [getD_append_right]

private lemma isCQValidDeriv_snoc {l : List ℕ} {c : ℕ} (hl : isCQValidDeriv l)
    (hc : isCQStepCode (l ++ [c]) l.length c = true) : isCQValidDeriv (l ++ [c]) := by
  intro t ht; rw [List.length_append, List.length_singleton] at ht
  by_cases hlt : t < l.length
  · exact isCQStepCode_prefix hlt (hl t hlt)
  · obtain rfl : t = l.length := by omega
    rwa [getD_snoc_last]

private lemma isCQValidDeriv_snoc_unary {pre : List ℕ} {c₁ c : ℕ}
    (h₁ : isCQValidDeriv (pre ++ [c₁])) (hun : unaryStepCode c₁ c = true) :
    isCQValidDeriv ((pre ++ [c₁]) ++ [c]) :=
  isCQValidDeriv_snoc h₁ <| by
    simp only [isCQStepCode, Bool.or_eq_true, bExists_iff]
    refine Or.inr ⟨pre.length, by simp, ?_⟩; rwa [getD_append_left (by simp), getD_snoc_last]

private lemma isCQValidDeriv_snoc_mp {pre₁ pre₂ : List ℕ} {c₁ c₂ c : ℕ}
    (h₁ : isCQValidDeriv (pre₁ ++ [c₁])) (h₂ : isCQValidDeriv (pre₂ ++ [c₂]))
    (hmp : mpStepCode c₁ c₂ c = true) :
    isCQValidDeriv (((pre₁ ++ [c₁]) ++ (pre₂ ++ [c₂])) ++ [c]) :=
  isCQValidDeriv_snoc (isCQValidDeriv_append h₁ h₂) <| by
    simp only [isCQStepCode, Bool.or_eq_true, bExists_iff]
    refine Or.inl (Or.inr ⟨pre₁.length, by simp, (pre₁ ++ [c₁]).length + pre₂.length,
      by simp; omega, ?_⟩)
    rwa [getD_append_left (by simp), getD_append_left (by simp), getD_snoc_last,
      getD_append_left (by simp; omega), getD_append_right, getD_snoc_last]

private lemma exists_deriv_of_cqProves {φ : CondFormula} (h : CQProves φ) :
    ∃ pre : List ℕ, isCQValidDeriv (pre ++ [encodeCondFormula φ]) := by
  induction h with
  | ax hax =>
    refine ⟨[], fun t ht ↦ ?_⟩
    simp only [List.nil_append, List.length_singleton, Nat.lt_one_iff] at ht; subst ht
    simp only [List.nil_append, isCQStepCode, Bool.or_eq_true]
    exact Or.inl (Or.inl ((isCQAxiomCode_iff _).2 ⟨_, rfl, hax⟩))
  | @mp ψ χ _ _ ih₁ ih₂ =>
    exact let ⟨p₁, h₁⟩ := ih₁; let ⟨p₂, h₂⟩ := ih₂
      ⟨(p₁ ++ [encodeCondFormula ψ]) ++ (p₂ ++ [encodeCondFormula (ψ.imp χ)]),
        isCQValidDeriv_snoc_mp h₁ h₂ (by simp [mpStepCode, isCondCode_encode, condImpCode_def])⟩
  | @ug x ψ _ ih =>
    exact let ⟨p, h₁⟩ := ih; ⟨p ++ [encodeCondFormula ψ], isCQValidDeriv_snoc_unary h₁ <| by
      simp [unaryStepCode, binLeft, condAllCode_def, isCondCode_encode]⟩
  | @nec ψ _ ih =>
    exact let ⟨p, h₁⟩ := ih; ⟨p ++ [encodeCondFormula ψ], isCQValidDeriv_snoc_unary h₁ <| by
      simp [unaryStepCode, CondFormula.box_def, condBoxCode_def, condCondCode_def,
        condNegCode_def, condBotCode_eq_encodeCondFormula, isCondCode_encode]⟩
  | @rcm θ ψ χ _ ih =>
    exact let ⟨p, h₁⟩ := ih; ⟨p ++ [encodeCondFormula (ψ.imp χ)], isCQValidDeriv_snoc_unary h₁ <|
      by simp [unaryStepCode, binLeft, binRight, condImpCode_def, condCondCode_def,
        isCondCode_encode]⟩
  | @rcea ψ₁ ψ₂ χ _ ih =>
    exact let ⟨p, h₁⟩ := ih; ⟨p ++ [encodeCondFormula (ψ₁.iff ψ₂)], isCQValidDeriv_snoc_unary h₁ <|
      by simp [unaryStepCode, negSub, binLeft, binRight, CondFormula.iff_def, CondFormula.and_def,
        condIffCode_def, condAndCode_def, condImpCode_def, condNegCode_def, condCondCode_def,
        isCondCode_encode]⟩

private lemma cqProves_of_isCQValidDeriv {l : List ℕ} (h : isCQValidDeriv l) :
    ∀ t < l.length, ∃ φ : CondFormula, encodeCondFormula φ = l.getD t 0 ∧ CQProves φ := by
  intro t; induction t using Nat.strong_induction_on with | ind t ih =>
  intro ht; have hstep := h t ht
  simp only [isCQStepCode, Bool.or_eq_true, bExists_iff] at hstep
  rcases hstep with (hax | ⟨t₁, ht₁, t₂, ht₂, hmp⟩) | ⟨t₁, ht₁, hun⟩
  · obtain ⟨φ, hφ, haxφ⟩ := (isCQAxiomCode_iff _).1 hax; exact ⟨φ, hφ, .ax haxφ⟩
  · obtain ⟨φ₁, hφ₁, hp₁⟩ := ih t₁ ht₁ (ht₁.trans ht)
    obtain ⟨φ₂, hφ₂, hp₂⟩ := ih t₂ ht₂ (ht₂.trans ht)
    simp only [mpStepCode, Bool.and_eq_true, isCondCode_iff, decide_eq_true_eq] at hmp
    obtain ⟨⟨_, ⟨ψ, hψ⟩⟩, hc₂⟩ := hmp; rw [← hφ₁, ← hψ, condImpCode_encodeCondFormula, ← hφ₂] at hc₂
    cases encodeCondFormula_injective hc₂; exact ⟨ψ, hψ, .mp hp₁ hp₂⟩
  · obtain ⟨φ₁, hφ₁, hp₁⟩ := ih t₁ ht₁ (ht₁.trans ht)
    simp only [unaryStepCode, Bool.or_eq_true, Bool.and_eq_true, isCondCode_iff,
      decide_eq_true_eq] at hun
    rcases hun with ((⟨_, hc⟩ | ⟨_, hc⟩) | ⟨⟨⟨⟨⟨θ, hθ⟩, ⟨ψ, hψ⟩⟩, ⟨χ, hχ⟩⟩, hc₁⟩, hc⟩) |
        ⟨⟨⟨⟨⟨ψ₁, hψ₁⟩, ⟨ψ₂, hψ₂⟩⟩, ⟨χ, hχ⟩⟩, hc₁⟩, hc⟩
    · rw [← hφ₁, condAllCode_encodeCondFormula] at hc; exact ⟨.all _ φ₁, hc.symm, .ug _ hp₁⟩
    · rw [← hφ₁, condBoxCode_encodeCondFormula] at hc; exact ⟨φ₁.box, hc.symm, .nec hp₁⟩
    · rw [← hψ, ← hχ, condImpCode_encodeCondFormula, ← hφ₁] at hc₁
      cases encodeCondFormula_injective hc₁
      simp only [← hθ, ← hψ, ← hχ, condCondCode_encodeCondFormula,
        condImpCode_encodeCondFormula] at hc; exact ⟨(θ.cond ψ).imp (θ.cond χ), hc.symm, .rcm θ hp₁⟩
    · rw [← hψ₁, ← hψ₂, condIffCode_encodeCondFormula, ← hφ₁] at hc₁
      cases encodeCondFormula_injective hc₁
      simp only [← hψ₁, ← hψ₂, ← hχ, condCondCode_encodeCondFormula,
        condIffCode_encodeCondFormula] at hc
      exact ⟨(ψ₁.cond χ).iff (ψ₂.cond χ), hc.symm, .rcea χ hp₁⟩

/-- A natural number `m` belongs to `logicCodes cqLogic` if and only if it has a valid finite
`CQ`-proof code `p`. -/
theorem exists_isCQProofCode_iff_logicCodes (m : ℕ) :
    (∃ p : ℕ, isCQProofCode (p, m) = true) ↔ logicCodes cqLogic m := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun hm ↦ ?_⟩
  · simp only [isCQProofCode, Bool.and_eq_true, decide_eq_true_eq, bForall_iff] at hp
    obtain ⟨⟨hlen, hlast⟩, hsteps⟩ := hp
    obtain ⟨φ, hφ, hprov⟩ := cqProves_of_isCQValidDeriv hsteps (_ - 1) (Nat.sub_lt hlen Nat.one_pos)
    exact (logicCodes_iff cqLogic m).2 ⟨φ, hφ.trans hlast, (mem_cqLogic_iff φ).2 hprov⟩
  · obtain ⟨φ, rfl, hφ⟩ := (logicCodes_iff cqLogic m).1 hm
    obtain ⟨pre, hderiv⟩ := exists_deriv_of_cqProves ((mem_cqLogic_iff φ).1 hφ)
    refine ⟨Encodable.encode (pre ++ [encodeCondFormula φ]), ?_⟩
    simp only [isCQProofCode, Denumerable.ofNat_encode, Bool.and_eq_true, decide_eq_true_eq,
      bForall_iff]
    refine ⟨⟨by simp, ?_⟩, hderiv⟩
    rw [show (pre ++ [encodeCondFormula φ]).length - 1 = pre.length by simp, getD_snoc_last]

theorem exists_isCQProofCode_encodeCondFormula_iff (φ : CondFormula) :
    (∃ p : ℕ, isCQProofCode (p, encodeCondFormula φ) = true) ↔ CQProves φ := by
  rw [exists_isCQProofCode_iff_logicCodes, logicCodes_encodeCondFormula_iff, mem_cqLogic_iff]

/-- Total primitive-recursive enumerator whose range is the set of `CQ` theorem codes. -/
def enumCQLogicCodes (n : ℕ) : ℕ :=
  if isCQProofCode n.unpair = true then n.unpair.2
  else condCondCode (condAtomCode 0 (Encodable.encode ([0] : List ℕ)))
    (condAtomCode 0 (Encodable.encode ([0] : List ℕ)))

theorem primrec_enumCQLogicCodes : Primrec enumCQLogicCodes :=
  Primrec.ite (Primrec.eq.comp (primrec_isCQProofCode.comp Primrec.unpair) (.const true))
    (Primrec.snd.comp Primrec.unpair) (.const _)

theorem range_enumCQLogicCodes : Set.range enumCQLogicCodes = {m | logicCodes cqLogic m} := by
  have hdef : logicCodes cqLogic (condCondCode (condAtomCode 0 (Encodable.encode ([0] : List ℕ)))
      (condAtomCode 0 (Encodable.encode ([0] : List ℕ)))) := by
    have ha : condAtomCode 0 (Encodable.encode ([0] : List ℕ)) =
        encodeCondFormula (unaryAtom 0) := by
      rw [unaryAtom_def, ← condAtomCode_eq_encodeCondFormula]; rfl
    rw [ha, condCondCode_encodeCondFormula, logicCodes_encodeCondFormula_iff, mem_cqLogic_iff]
    exact .ax (.id (unaryAtom 0))
  ext m; simp only [Set.mem_range, Set.mem_ofPred, enumCQLogicCodes]
  refine ⟨fun ⟨n, h⟩ ↦ ?_, fun hm ↦ ?_⟩
  · subst h; split_ifs with h
    · exact (exists_isCQProofCode_iff_logicCodes _).1 ⟨n.unpair.1, h⟩
    · exact hdef
  · obtain ⟨p, hp⟩ := (exists_isCQProofCode_iff_logicCodes m).2 hm
    exact ⟨Nat.pair p m, by simp [hp]⟩

/-- The Gödel-code predicate `logicCodes cqLogic` on `ℕ` is recursively enumerable. -/
theorem rePred_logicCodes_cqLogic : REPred (logicCodes cqLogic) := by
  let g : ℕ → ℕ → Option Unit := fun m p ↦ if isCQProofCode (p, m) = true then some () else none
  have hg : Primrec₂ g := (Primrec.ite (Primrec.eq.comp
    (primrec_isCQProofCode.comp (Primrec.snd.pair Primrec.fst)) (.const true))
    (.const (some ())) (.const none)).to₂
  exact (Partrec.rfindOpt hg.to_comp).dom_re.of_eq fun m ↦ by
    rw [Nat.rfindOpt_dom, ← exists_isCQProofCode_iff_logicCodes]; simp [g]

/-- Membership in `cqLogic` is recursively enumerable on `CondFormula`. -/
theorem rePred_cqLogic : REPred (· ∈ cqLogic) :=
  (rePred_mem_iff_rePred_logicCodes cqLogic).2 rePred_logicCodes_cqLogic

/-! ### 4. Frame-Incompleteness Reduction and Non-Vacuity Witnesses -/

theorem eq_logicOf_weaklyStalnakerFrames_of_isFrameComplete {L : Set CondFormula}
    (hCorr : ∀ F : SelectionFrame.{u, v}, F.ValidSet L ↔ F.IsWeaklyStalnakerian)
    (hFC : IsFrameComplete.{u, v} L) : L = logicOf weaklyStalnakerFrames.{u, v} := by
  obtain ⟨C, hLC⟩ := (isFrameComplete_iff L).1 hFC
  refine Set.Subset.antisymm (fun φ hφ ↦ (mem_logicOf_iff _ φ).2 fun F hF ↦
    (F.validSet_iff L).1 ((hCorr F).2 ((mem_weaklyStalnakerFrames_iff F).1 hF)) φ hφ) fun φ hφ ↦ ?_
  rw [hLC, mem_logicOf_iff]; intro F hFC_mem
  have hVF := (F.validSet_iff L).2 fun ψ hψ ↦ ((mem_logicOf_iff _ ψ).1 (hLC ▸ hψ)) F hFC_mem
  exact (mem_logicOf_iff _ φ).1 hφ F ((mem_weaklyStalnakerFrames_iff F).2 ((hCorr F).1 hVF))

/-- General reduction of frame incompleteness: any recursively enumerable logic `L` whose valid
frames are precisely the weakly Stalnakerian frames is frame incomplete whenever
`logicOf weaklyStalnakerFrames` is not recursively enumerable. -/
theorem isFrameIncomplete_of_rePred_of_validSet_iff_isWeaklyStalnakerian {L : Set CondFormula}
    (hRE : REPred (· ∈ L))
    (hCorr : ∀ F : SelectionFrame.{u, v}, F.ValidSet L ↔ F.IsWeaklyStalnakerian)
    (hNotRE : ¬ REPred (· ∈ logicOf weaklyStalnakerFrames.{u, v})) : IsFrameIncomplete.{u, v} L :=
  (isFrameIncomplete_iff L).2 fun hFC ↦
    hNotRE (eq_logicOf_weaklyStalnakerFrames_of_isFrameComplete hCorr hFC ▸ hRE)

theorem cqLogic_eq_logicOf_weaklyStalnakerFrames_of_isFrameComplete
    (hFC : IsFrameComplete.{u, v} cqLogic) : cqLogic = logicOf weaklyStalnakerFrames.{u, v} :=
  eq_logicOf_weaklyStalnakerFrames_of_isFrameComplete validSet_cqLogic_iff_isWeaklyStalnakerian hFC

theorem isFrameIncomplete_cqLogic_of_not_rePred
    (hNotRE : ¬ REPred (· ∈ logicOf weaklyStalnakerFrames.{u, v})) :
    IsFrameIncomplete.{u, v} cqLogic :=
  isFrameIncomplete_of_rePred_of_validSet_iff_isWeaklyStalnakerian
    rePred_cqLogic validSet_cqLogic_iff_isWeaklyStalnakerian hNotRE

theorem cqProves_imp_self (φ : CondFormula) : CQProves (φ.imp φ) :=
  .mp (.ax (.id φ)) (.ax (.mpCond φ φ))

theorem cqProves_top : CQProves .top := CondFormula.top_def ▸ cqProves_imp_self _

theorem not_cqProves_bot : ¬ CQProves .bot := fun hbot ↦ by
  let F₀ : SelectionFrame.{0, 0} := {
    World := PUnit, Domain := PUnit, nonemptyWorld := ⟨()⟩, nonemptyDomain := ⟨()⟩,
    acc := fun _ _ ↦ True, sel := fun P _ ↦ P, localDomain := fun _ ↦ Set.univ,
    sel_subset_acc := fun _ _ _ _ ↦ trivial }
  have hWS : F₀.IsWeaklyStalnakerian := F₀.isWeaklyStalnakerian_iff.2
    ⟨F₀.hasSuccess_iff.2 fun _ _ ↦ Set.Subset.rfl, F₀.hasWeakCentering_iff.2 fun _ _ hw ↦ hw,
      F₀.hasUniformity_iff.2 fun _ _ _ h1 h2 ↦ Set.Subset.antisymm h1 h2,
      F₀.hasUniqueness_iff.2 fun _ _ {_ _} _ _ ↦ Subsingleton.elim _ _⟩
  exact (CondFormula.satisfies_bot _ _ _).1 <|
    satisfies_of_cqProves (M := ⟨F₀, fun _ _ _ ↦ ∅⟩) hWS hbot () (fun _ ↦ ())

end ConditionalLogic
