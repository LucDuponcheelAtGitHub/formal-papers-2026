module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea De Domenico, Giuseppe Greco,
   Alessandra Palmigiano, Mario Piazza, Andrea Sabatini, "Refutation calculi for lattice-based
   logics: from display to tableaux", arXiv:2605.24717, https://arxiv.org/abs/2605.24717.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Papers.arxiv_2605_24717.Completeness
public import Papers.arxiv_2605_24717.Tableaux

/-!
# Computable Tableau Construction and Decidability of Basic Normal LE-Logics

This module formalizes an executable, fully computable tableau construction and decision
procedure for the contrapositive tableau calculus $\mathrm{T.LE}$, the refutation display calculus
$\mathrm{D.LE}^r$, residual-free sequents of $\mathrm{D.LE}$, and the basic normal
lattice-expansion logic $\mathbf{L}_{\mathrm{LE}}$ from Corollary 1 (`cor:completeness`) and
Theorem 3 of `arXiv:2605.24717`, proved under standard Lean axioms over arbitrary signature and
atom universes equipped with `DecidableEq`.

## Main declarations

- `Formula.decEq`, `instDecidableEqFormula`, `Struct.decEq`, `instDecidableEqStruct`,
  `Sequent.decEq`, `instDecidableEqSequent`: computable syntactic equality on formulas, polarized
  display structures, and sequents.
- `Sequent.decidableIsTableauClash`, `instDecidableIsTableauClash`, `instDecidableIsOpenBranch`,
  `instDecidableApplicableOn`, `candidateRulesForSequent`,
  `premise_eq_of_mem_candidateRulesForSequent`, `exists_mem_candidateRulesForSequent`,
  `findApplicableRule`, `isTerminatedBranch_of_findApplicableRule_eq_none`,
  `findApplicableRule_eq_none_iff`, `instDecidableIsTerminatedBranch`,
  `instDecidableIsClosedBranch`: computable clash, rule applicability, and saturation deciders for
  $\mathrm{T.LE}$ branches.
- `Sequent.buildTerminatedTableau`, `TableauTree.decideIsClosed`, `instDecidableHasClosedTableau`:
  computable terminated-tableau builder and closed-tableau decision procedure.
- `instDecidableDLERefDeriv`, `DLEDeriv.decidableOfNoResiduals`,
  `DLECutFreeDeriv.decidableOfNoResiduals`, `Sequent.decidableValidOfNoResiduals`,
  `instDecidableBasicLEDeriv`, `BasicLEDeriv.decideBool`, `BasicLEDeriv.decideBool_eq_true_iff`,
  `BasicLEDeriv.decideBool_eq_false_iff`, `ResiduatedLEDeriv.decidableToExpanded`: computable
  `Decidable` instances and boolean decision function for $\mathrm{D.LE}^r$, residual-free
  $\mathrm{D.LE}$, $\mathbf{L}_{\mathrm{LE}}$, and embedded $\mathbf{L}_{\mathrm{LE}}^*$.
- `decide_var_refl_fin2`, `decide_not_var_ne_fin2`, `decide_opG_inf_distrib_fin2`,
  `decide_not_opG_sup_distrib_fin2`, `decide_dleRefDeriv_opG_sup_fin2`: kernel-executed `by decide`
  verifications on benchmark sequents.

## Source correspondence

- Section 4, Corollary 1 (`cor:completeness`, decidability of $\mathbf{L}_{\mathrm{LE}}$ and
  residual-free $\mathrm{D.LE}$ bipartition): `instDecidableBasicLEDeriv`,
  `BasicLEDeriv.decideBool`, `BasicLEDeriv.decideBool_eq_true_iff`,
  `DLEDeriv.decidableOfNoResiduals`, `DLECutFreeDeriv.decidableOfNoResiduals`,
  `Sequent.decidableValidOfNoResiduals`.
- Section 5, Termination and Theorem 3 (executable $\mathrm{T.LE}$ tableau search and equivalence
  with $\mathrm{D.LE}^r$): `candidateRulesForSequent`, `findApplicableRule`,
  `Sequent.buildTerminatedTableau`, `TableauTree.decideIsClosed`, `instDecidableHasClosedTableau`,
  `instDecidableDLERefDeriv`.
- Section 3, Examples 1–2 and Section 5, Example 3 (executable verification):
  `decide_opG_inf_distrib_fin2`, `decide_not_opG_sup_distrib_fin2`,
  `decide_dleRefDeriv_opG_sup_fin2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_24717

universe u v w

/-! ### Computable syntactic equality on formulas, structures, and sequents -/

section DecidableEquality
variable {F : Type u} {G : Type v} {AtProp : Type w} {L : LESignature F G}

private def decForallFin : ∀ {n : ℕ} {P : Fin n → Prop},
    (∀ k, Decidable (P k)) → Decidable (∀ k, P k)
  | 0, _, _ => isTrue fun k ↦ k.elim0
  | n + 1, _, dec =>
    match dec 0, decForallFin (n := n) (fun k ↦ dec k.succ) with
    | isTrue h0, isTrue hs => isTrue (Fin.cases h0 hs)
    | isFalse h0, _ => isFalse fun hall ↦ h0 (hall 0)
    | _, isFalse hs => isFalse fun hall ↦ hs fun k ↦ hall k.succ

/-- Computable equality decision procedure for $\mathcal{L}_{\mathrm{LE}}$-formulas. -/
def Formula.decEq [DecidableEq F] [DecidableEq G] [DecidableEq AtProp] :
    DecidableEq (Formula L AtProp)
  | .var p₁, ψ => match ψ with
    | .var p₂ =>
      if hp : p₁ = p₂ then isTrue (hp ▸ rfl) else isFalse fun heq ↦ hp (by injection heq)
    | .bot | .top | .inf _ _ | .sup _ _ | .opF _ _ | .opG _ _ => isFalse nofun
  | .bot, ψ => match ψ with
    | .bot => isTrue rfl
    | .var _ | .top | .inf _ _ | .sup _ _ | .opF _ _ | .opG _ _ => isFalse nofun
  | .top, ψ => match ψ with
    | .top => isTrue rfl
    | .var _ | .bot | .inf _ _ | .sup _ _ | .opF _ _ | .opG _ _ => isFalse nofun
  | .inf φ₁ ψ₁, χ => match χ with
    | .inf φ₂ ψ₂ =>
      match Formula.decEq φ₁ φ₂, Formula.decEq ψ₁ ψ₂ with
      | isTrue hφ, isTrue hψ => isTrue (hφ ▸ hψ ▸ rfl)
      | isFalse hφ, _ => isFalse fun heq ↦ hφ (by injection heq with h _)
      | _, isFalse hψ => isFalse fun heq ↦ hψ (by injection heq with _ h)
    | .var _ | .bot | .top | .sup _ _ | .opF _ _ | .opG _ _ => isFalse nofun
  | .sup φ₁ ψ₁, χ => match χ with
    | .sup φ₂ ψ₂ =>
      match Formula.decEq φ₁ φ₂, Formula.decEq ψ₁ ψ₂ with
      | isTrue hφ, isTrue hψ => isTrue (hφ ▸ hψ ▸ rfl)
      | isFalse hφ, _ => isFalse fun heq ↦ hφ (by injection heq with h _)
      | _, isFalse hψ => isFalse fun heq ↦ hψ (by injection heq with _ h)
    | .var _ | .bot | .top | .inf _ _ | .opF _ _ | .opG _ _ => isFalse nofun
  | .opF f₁ φs₁, χ => match χ with
    | .opF f₂ φs₂ =>
      match f₂, φs₂, _root_.decEq f₁ f₂ with
      | _, φs₂, isTrue rfl =>
        match decForallFin (fun k ↦ Formula.decEq (φs₁ k) (φs₂ k)) with
        | isTrue hall => isTrue (congrArg (Formula.opF f₁) (funext hall))
        | isFalse hnot => isFalse fun heq ↦ hnot fun k ↦ by cases heq; rfl
      | f₂, _, isFalse hf => isFalse fun heq ↦ by cases heq; exact hf rfl
    | .var _ | .bot | .top | .inf _ _ | .sup _ _ | .opG _ _ => isFalse nofun
  | .opG g₁ φs₁, χ => match χ with
    | .opG g₂ φs₂ =>
      match g₂, φs₂, _root_.decEq g₁ g₂ with
      | _, φs₂, isTrue rfl =>
        match decForallFin (fun k ↦ Formula.decEq (φs₁ k) (φs₂ k)) with
        | isTrue hall => isTrue (congrArg (Formula.opG g₁) (funext hall))
        | isFalse hnot => isFalse fun heq ↦ hnot fun k ↦ by cases heq; rfl
      | g₂, _, isFalse hg => isFalse fun heq ↦ by cases heq; exact hg rfl
    | .var _ | .bot | .top | .inf _ _ | .sup _ _ | .opF _ _ => isFalse nofun

/-- Computable `DecidableEq` instance for $\mathcal{L}_{\mathrm{LE}}$-formulas. -/
instance instDecidableEqFormula [DecidableEq F] [DecidableEq G] [DecidableEq AtProp] :
    DecidableEq (Formula L AtProp) :=
  Formula.decEq

private def structTag : ∀ {s : Side}, Struct L AtProp s → Fin 6
  | _, .fml _ _ => 0 | _, .unit _ => 1 | _, .hatF _ _ => 2
  | _, .checkG _ _ => 3 | _, .sharpF _ _ _ _ => 4 | _, .flatG _ _ _ _ => 5

private def structSharpFSym :
    ∀ {s : Side}, Struct L AtProp s → Option (Σ f : F, Fin (L.arityF f))
  | _, .sharpF f i _ _ => some ⟨f, i⟩
  | _, .fml _ _ | _, .unit _ | _, .hatF _ _ | _, .checkG _ _ | _, .flatG _ _ _ _ => none

private def structFlatGSym :
    ∀ {s : Side}, Struct L AtProp s → Option (Σ g : G, Fin (L.arityG g))
  | _, .flatG g j _ _ => some ⟨g, j⟩
  | _, .fml _ _ | _, .unit _ | _, .hatF _ _ | _, .checkG _ _ | _, .sharpF _ _ _ _ => none

private theorem congr_struct_heq {α : Type*} (proj : ∀ {s : Side}, Struct L AtProp s → α)
    {s₁ s₂ : Side} {U : Struct L AtProp s₁} {V : Struct L AtProp s₂}
    (hs : s₁ = s₂) (hh : HEq U V) : proj U = proj V := by
  cases hs; cases hh; rfl

private def structHetDecEq [DecidableEq F] [DecidableEq G] [DecidableEq AtProp] :
    ∀ {s₁ s₂ : Side} (U : Struct L AtProp s₁) (V : Struct L AtProp s₂),
      Decidable (s₁ = s₂ ∧ HEq U V)
  | _, s₂, .fml s₁ φ₁, V => match s₂, V with
    | _, .fml s₂ φ₂ =>
      match s₂, decEq s₁ s₂, Formula.decEq φ₁ φ₂ with
      | _, isTrue rfl, isTrue hφ => isTrue ⟨rfl, hφ ▸ HEq.rfl⟩
      | _, isFalse hs, _ => isFalse fun ⟨h, _⟩ ↦ hs h
      | _, _, isFalse hφ => isFalse fun ⟨hs, hh⟩ ↦ by cases hs; cases eq_of_heq hh; exact hφ rfl
    | _, .unit _ | _, .hatF _ _ | _, .checkG _ _ | _, .sharpF _ _ _ _ | _, .flatG _ _ _ _ =>
      isFalse fun ⟨hs, hh⟩ ↦ nomatch congr_struct_heq structTag hs hh
  | _, s₂, .unit s₁, V => match s₂, V with
    | _, .unit s₂ =>
      match s₂, decEq s₁ s₂ with
      | _, isTrue rfl => isTrue ⟨rfl, HEq.rfl⟩
      | _, isFalse hs => isFalse fun ⟨h, _⟩ ↦ hs h
    | _, .fml _ _ | _, .hatF _ _ | _, .checkG _ _ | _, .sharpF _ _ _ _ | _, .flatG _ _ _ _ =>
      isFalse fun ⟨hs, hh⟩ ↦ nomatch congr_struct_heq structTag hs hh
  | _, s₂, .hatF f₁ args₁, V => match s₂, V with
    | _, .hatF f₂ args₂ =>
      match f₂, args₂, decEq f₁ f₂ with
      | _, args₂, isTrue rfl =>
        let decArg : ∀ k, Decidable (args₁ k = args₂ k) := fun k ↦
          match structHetDecEq (args₁ k) (args₂ k) with
          | isTrue ⟨_, hh⟩ => isTrue (eq_of_heq hh)
          | isFalse hnot => isFalse fun heq ↦ hnot ⟨rfl, heq_of_eq heq⟩
        match decForallFin decArg with
        | isTrue hall => isTrue ⟨rfl, heq_of_eq (congrArg (Struct.hatF f₁) (funext hall))⟩
        | isFalse hnot => isFalse fun ⟨_, hh⟩ ↦ by cases eq_of_heq hh; exact hnot fun _ ↦ rfl
      | _, _, isFalse hf => isFalse fun ⟨_, hh⟩ ↦ by cases eq_of_heq hh; exact hf rfl
    | _, .fml _ _ | _, .unit _ | _, .checkG _ _ | _, .sharpF _ _ _ _ | _, .flatG _ _ _ _ =>
      isFalse fun ⟨hs, hh⟩ ↦ nomatch congr_struct_heq structTag hs hh
  | _, s₂, .checkG g₁ args₁, V => match s₂, V with
    | _, .checkG g₂ args₂ =>
      match g₂, args₂, decEq g₁ g₂ with
      | _, args₂, isTrue rfl =>
        let decArg : ∀ k, Decidable (args₁ k = args₂ k) := fun k ↦
          match structHetDecEq (args₁ k) (args₂ k) with
          | isTrue ⟨_, hh⟩ => isTrue (eq_of_heq hh)
          | isFalse hnot => isFalse fun heq ↦ hnot ⟨rfl, heq_of_eq heq⟩
        match decForallFin decArg with
        | isTrue hall => isTrue ⟨rfl, heq_of_eq (congrArg (Struct.checkG g₁) (funext hall))⟩
        | isFalse hnot => isFalse fun ⟨_, hh⟩ ↦ by cases eq_of_heq hh; exact hnot fun _ ↦ rfl
      | _, _, isFalse hg => isFalse fun ⟨_, hh⟩ ↦ by cases eq_of_heq hh; exact hg rfl
    | _, .fml _ _ | _, .unit _ | _, .hatF _ _ | _, .sharpF _ _ _ _ | _, .flatG _ _ _ _ =>
      isFalse fun ⟨hs, hh⟩ ↦ nomatch congr_struct_heq structTag hs hh
  | _, s₂, .sharpF f₁ i₁ pas₁ act₁, V => match s₂, V with
    | _, .sharpF f₂ i₂ pas₂ act₂ =>
      match f₂, i₂, pas₂, decEq f₁ f₂ with
      | _, i₂, pas₂, isTrue rfl =>
        match i₂, pas₂, decEq i₁ i₂ with
        | _, pas₂, isTrue rfl =>
          match structHetDecEq act₁ act₂ with
          | isFalse hact => isFalse fun ⟨_, hh⟩ ↦ by
              cases eq_of_heq hh; exact hact ⟨rfl, HEq.rfl⟩
          | isTrue ⟨_, hact⟩ =>
            let decPas : ∀ k : Fin (L.arityF f₁),
                Decidable (∀ hk : k ≠ i₁, pas₁ k hk = pas₂ k hk) := fun k ↦
              if hk : k = i₁ then isTrue fun hne ↦ False.elim (hne hk)
              else match structHetDecEq (pas₁ k hk) (pas₂ k hk) with
                | isTrue ⟨_, hh⟩ => isTrue fun _ ↦ eq_of_heq hh
                | isFalse hnot => isFalse fun hall ↦ hnot ⟨rfl, heq_of_eq (hall hk)⟩
            match decForallFin decPas with
            | isTrue hall =>
              have hpas : pas₁ = pas₂ := funext fun k ↦ funext (hall k)
              have hact' : act₁ = act₂ := eq_of_heq hact
              isTrue ⟨rfl, heq_of_eq (hpas ▸ hact' ▸ rfl)⟩
            | isFalse hnot => isFalse fun ⟨_, hh⟩ ↦ by
                cases eq_of_heq hh; exact hnot fun _ _ ↦ rfl
        | _, _, isFalse hi => isFalse fun ⟨hs, hh⟩ ↦ by
            have hsym := congr_struct_heq structSharpFSym hs hh
            injection hsym with hsig; exact hi (eq_of_heq (Sigma.mk.inj hsig).2)
      | _, _, _, isFalse hf => isFalse fun ⟨hs, hh⟩ ↦ by
          have hsym := congr_struct_heq structSharpFSym hs hh
          injection hsym with hsig; exact hf (Sigma.mk.inj hsig).1
    | _, .fml _ _ | _, .unit _ | _, .hatF _ _ | _, .checkG _ _ | _, .flatG _ _ _ _ =>
      isFalse fun ⟨hs, hh⟩ ↦ nomatch congr_struct_heq structTag hs hh
  | _, s₂, .flatG g₁ j₁ pas₁ act₁, V => match s₂, V with
    | _, .flatG g₂ j₂ pas₂ act₂ =>
      match g₂, j₂, pas₂, decEq g₁ g₂ with
      | _, j₂, pas₂, isTrue rfl =>
        match j₂, pas₂, decEq j₁ j₂ with
        | _, pas₂, isTrue rfl =>
          match structHetDecEq act₁ act₂ with
          | isFalse hact => isFalse fun ⟨_, hh⟩ ↦ by
              cases eq_of_heq hh; exact hact ⟨rfl, HEq.rfl⟩
          | isTrue ⟨_, hact⟩ =>
            let decPas : ∀ k : Fin (L.arityG g₁),
                Decidable (∀ hk : k ≠ j₁, pas₁ k hk = pas₂ k hk) := fun k ↦
              if hk : k = j₁ then isTrue fun hne ↦ False.elim (hne hk)
              else match structHetDecEq (pas₁ k hk) (pas₂ k hk) with
                | isTrue ⟨_, hh⟩ => isTrue fun _ ↦ eq_of_heq hh
                | isFalse hnot => isFalse fun hall ↦ hnot ⟨rfl, heq_of_eq (hall hk)⟩
            match decForallFin decPas with
            | isTrue hall =>
              have hpas : pas₁ = pas₂ := funext fun k ↦ funext (hall k)
              have hact' : act₁ = act₂ := eq_of_heq hact
              isTrue ⟨rfl, heq_of_eq (hpas ▸ hact' ▸ rfl)⟩
            | isFalse hnot => isFalse fun ⟨_, hh⟩ ↦ by
                cases eq_of_heq hh; exact hnot fun _ _ ↦ rfl
        | _, _, isFalse hj => isFalse fun ⟨hs, hh⟩ ↦ by
            have hsym := congr_struct_heq structFlatGSym hs hh
            injection hsym with hsig; exact hj (eq_of_heq (Sigma.mk.inj hsig).2)
      | _, _, _, isFalse hg => isFalse fun ⟨hs, hh⟩ ↦ by
          have hsym := congr_struct_heq structFlatGSym hs hh
          injection hsym with hsig; exact hg (Sigma.mk.inj hsig).1
    | _, .fml _ _ | _, .unit _ | _, .hatF _ _ | _, .checkG _ _ | _, .sharpF _ _ _ _ =>
      isFalse fun ⟨hs, hh⟩ ↦ nomatch congr_struct_heq structTag hs hh

/-- Computable equality decision procedure for display structures of side `s`. -/
def Struct.decEq [DecidableEq F] [DecidableEq G] [DecidableEq AtProp] {s : Side} :
    DecidableEq (Struct L AtProp s) := fun U V ↦
  match structHetDecEq U V with
  | isTrue ⟨_, hh⟩ => isTrue (eq_of_heq hh)
  | isFalse hnot => isFalse fun heq ↦ hnot ⟨rfl, heq_of_eq heq⟩

/-- Computable `DecidableEq` instance for display structures. -/
instance instDecidableEqStruct [DecidableEq F] [DecidableEq G] [DecidableEq AtProp] {s : Side} :
    DecidableEq (Struct L AtProp s) :=
  Struct.decEq

/-- Computable equality decision procedure for display sequents. -/
def Sequent.decEq [DecidableEq F] [DecidableEq G] [DecidableEq AtProp] :
    DecidableEq (Sequent L AtProp) := fun S₁ S₂ ↦
  match Struct.decEq S₁.lhs S₂.lhs, Struct.decEq S₁.rhs S₂.rhs with
  | isTrue hl, isTrue hr => isTrue (Sequent.ext hl hr)
  | isFalse hl, _ => isFalse fun heq ↦ hl (congrArg Sequent.lhs heq)
  | _, isFalse hr => isFalse fun heq ↦ hr (congrArg Sequent.rhs heq)

/-- Computable `DecidableEq` instance for display sequents. -/
instance instDecidableEqSequent [DecidableEq F] [DecidableEq G] [DecidableEq AtProp] :
    DecidableEq (Sequent L AtProp) :=
  Sequent.decEq

end DecidableEquality

/-! ### Polarized structure views, clash deciders, and candidate tableau rules -/

section CandidateRules
variable {F : Type u} {G : Type v} {AtProp : Type w} {L : LESignature F G}

private abbrev castSide {s₁ s₂ : Side} (h : s₁ = s₂) (U : Struct L AtProp s₁) :
    Struct L AtProp s₂ :=
  h ▸ U

private theorem polarity_cases (e : Polarity) : e = .pos ∨ e = .dual := by
  cases e <;> simp

private theorem actPosPrec {e : Polarity} (he : e = .pos) : Side.act e .prec = .prec := he ▸ rfl
private theorem actDualPrec {e : Polarity} (he : e = .dual) : Side.act e .prec = .succ := he ▸ rfl
private theorem actPosSucc {e : Polarity} (he : e = .pos) : Side.act e .succ = .succ := he ▸ rfl
private theorem actDualSucc {e : Polarity} (he : e = .dual) : Side.act e .succ = .prec := he ▸ rfl

private theorem castSide_symm_cancel {s₁ s₂ : Side} (h : s₁ = s₂) (U : Struct L AtProp s₁) :
    castSide h.symm (castSide h U) = U := by
  cases h; rfl

private theorem castSide_noResiduals {s₁ s₂ : Side} (h : s₁ = s₂) (U : Struct L AtProp s₁) :
    (castSide h U).NoResiduals ↔ U.NoResiduals := by
  cases h; rfl

private theorem clash_noResiduals {S : Sequent L AtProp} (hc : S.IsTableauClash) :
    S.NoResiduals := by
  cases hc <;> simp

private theorem ofPol_pos_rhs {e : Polarity} (he : e = .pos)
    (X : PrecStruct L AtProp) (V : Struct L AtProp (Side.act e .succ)) :
    Sequent.ofPol e (castSide (actPosPrec he).symm X) V = ⟨X, castSide (actPosSucc he) V⟩ := by
  subst he; rfl

private theorem ofPol_dual_lhs {e : Polarity} (he : e = .dual)
    (Y : SuccStruct L AtProp) (V : Struct L AtProp (Side.act e .succ)) :
    Sequent.ofPol e (castSide (actDualPrec he).symm Y) V = ⟨castSide (actDualSucc he) V, Y⟩ := by
  subst he; rfl

private theorem ofPol_pos_lhs {e : Polarity} (he : e = .pos)
    (U : Struct L AtProp (Side.act e .prec)) (Y : SuccStruct L AtProp) :
    Sequent.ofPol e U (castSide (actPosSucc he).symm Y) = ⟨castSide (actPosPrec he) U, Y⟩ := by
  subst he; rfl

private theorem ofPol_dual_rhs {e : Polarity} (he : e = .dual)
    (U : Struct L AtProp (Side.act e .prec)) (X : PrecStruct L AtProp) :
    Sequent.ofPol e U (castSide (actDualSucc he).symm X) = ⟨X, castSide (actDualPrec he) U⟩ := by
  subst he; rfl

private theorem ofPol_pos_mk {e : Polarity} (he : e = .pos)
    (U : Struct L AtProp (Side.act e .prec)) (V : Struct L AtProp (Side.act e .succ)) :
    Sequent.ofPol e U V = ⟨castSide (actPosPrec he) U, castSide (actPosSucc he) V⟩ := by
  subst he; rfl

private theorem ofPol_dual_mk {e : Polarity} (he : e = .dual)
    (U : Struct L AtProp (Side.act e .prec)) (V : Struct L AtProp (Side.act e .succ)) :
    Sequent.ofPol e U V = ⟨castSide (actDualSucc he) V, castSide (actDualPrec he) U⟩ := by
  subst he; rfl

private inductive PrecView (X : PrecStruct L AtProp) : Type (max u v w) where
  | fml (φ : Formula L AtProp) (hX : X = .fml .prec φ)
  | unit (hX : X = .unit .prec)
  | hatF (f : F)
      (args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec))
      (hX : X = .hatF f args)
  | sharpF (f : F) (i : Fin (L.arityF f)) (he : L.epsF f i = .dual)
      (pas : (k : Fin (L.arityF f)) → k ≠ i → Struct L AtProp (Side.act (L.epsF f k) .prec))
      (act : SuccStruct L AtProp) (hX : X = castSide (actDualSucc he) (.sharpF f i pas act))
  | flatG (g : G) (j : Fin (L.arityG g)) (he : L.epsG g j = .pos)
      (pas : (k : Fin (L.arityG g)) → k ≠ j → Struct L AtProp (Side.act (L.epsG g k) .succ))
      (act : PrecStruct L AtProp) (hX : X = castSide (actPosPrec he) (.flatG g j pas act))

private def toPrecViewAux :
    ∀ {s : Side} (U : Struct L AtProp s) (hs : s = .prec), PrecView (castSide hs U)
  | _, .fml _ φ, rfl => .fml φ rfl
  | _, .unit _, rfl => .unit rfl
  | _, .hatF f args, rfl => .hatF f args rfl
  | _, .checkG _ _, hs => nomatch hs
  | _, .sharpF f i pas act, hs =>
    if hpol : L.epsF f i = .dual then .sharpF f i hpol pas act rfl
    else False.elim (by cases hp : L.epsF f i <;> simp_all)
  | _, .flatG g j pas act, hs =>
    if hpol : L.epsG g j = .pos then .flatG g j hpol pas act rfl
    else False.elim (by cases hp : L.epsG g j <;> simp_all)

private def toPrecView (X : PrecStruct L AtProp) : PrecView X := toPrecViewAux X rfl

@[simp] private theorem toPrecView_fml (φ : Formula L AtProp) :
    toPrecView (.fml .prec φ : PrecStruct L AtProp) = .fml φ rfl := rfl
@[simp] private theorem toPrecView_unit :
    toPrecView (.unit .prec : PrecStruct L AtProp) = .unit rfl := rfl
@[simp] private theorem toPrecView_hatF (f : F)
    (args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)) :
    toPrecView (.hatF f args) = .hatF f args rfl := rfl

private theorem toPrecView_cast {s : Side} (hs : s = .prec) (U : Struct L AtProp s) :
    toPrecView (castSide hs U) = toPrecViewAux U hs := by cases hs; rfl

private inductive SuccView (Y : SuccStruct L AtProp) : Type (max u v w) where
  | fml (φ : Formula L AtProp) (hY : Y = .fml .succ φ)
  | unit (hY : Y = .unit .succ)
  | checkG (g : G)
      (args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ))
      (hY : Y = .checkG g args)
  | sharpF (f : F) (i : Fin (L.arityF f)) (he : L.epsF f i = .pos)
      (pas : (k : Fin (L.arityF f)) → k ≠ i → Struct L AtProp (Side.act (L.epsF f k) .prec))
      (act : SuccStruct L AtProp) (hY : Y = castSide (actPosSucc he) (.sharpF f i pas act))
  | flatG (g : G) (j : Fin (L.arityG g)) (he : L.epsG g j = .dual)
      (pas : (k : Fin (L.arityG g)) → k ≠ j → Struct L AtProp (Side.act (L.epsG g k) .succ))
      (act : PrecStruct L AtProp) (hY : Y = castSide (actDualPrec he) (.flatG g j pas act))

private def toSuccViewAux :
    ∀ {s : Side} (U : Struct L AtProp s) (hs : s = .succ), SuccView (castSide hs U)
  | _, .fml _ φ, rfl => .fml φ rfl
  | _, .unit _, rfl => .unit rfl
  | _, .checkG g args, rfl => .checkG g args rfl
  | _, .hatF _ _, hs => nomatch hs
  | _, .sharpF f i pas act, hs =>
    if hpol : L.epsF f i = .pos then .sharpF f i hpol pas act rfl
    else False.elim (by cases hp : L.epsF f i <;> simp_all)
  | _, .flatG g j pas act, hs =>
    if hpol : L.epsG g j = .dual then .flatG g j hpol pas act rfl
    else False.elim (by cases hp : L.epsG g j <;> simp_all)

private def toSuccView (Y : SuccStruct L AtProp) : SuccView Y := toSuccViewAux Y rfl

@[simp] private theorem toSuccView_fml (φ : Formula L AtProp) :
    toSuccView (.fml .succ φ : SuccStruct L AtProp) = .fml φ rfl := rfl
@[simp] private theorem toSuccView_unit :
    toSuccView (.unit .succ : SuccStruct L AtProp) = .unit rfl := rfl
@[simp] private theorem toSuccView_checkG (g : G)
    (args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)) :
    toSuccView (.checkG g args) = .checkG g args rfl := rfl

private theorem toSuccView_cast {s : Side} (hs : s = .succ) (U : Struct L AtProp s) :
    toSuccView (castSide hs U) = toSuccViewAux U hs := by cases hs; rfl

private theorem toPrecView_sharpF {f : F} {i : Fin (L.arityF f)} (he : L.epsF f i = .dual)
    (pas : (k : Fin (L.arityF f)) → k ≠ i → Struct L AtProp (Side.act (L.epsF f k) .prec))
    (act : SuccStruct L AtProp) :
    toPrecView (castSide (actDualSucc he) (.sharpF f i pas act)) = .sharpF f i he pas act rfl := by
  rw [toPrecView_cast]; simp only [toPrecViewAux, he, ↓reduceDIte]

private theorem toPrecView_flatG {g : G} {j : Fin (L.arityG g)} (he : L.epsG g j = .pos)
    (pas : (k : Fin (L.arityG g)) → k ≠ j → Struct L AtProp (Side.act (L.epsG g k) .succ))
    (act : PrecStruct L AtProp) :
    toPrecView (castSide (actPosPrec he) (.flatG g j pas act)) = .flatG g j he pas act rfl := by
  rw [toPrecView_cast]; simp only [toPrecViewAux, he, ↓reduceDIte]

private theorem toSuccView_sharpF {f : F} {i : Fin (L.arityF f)} (he : L.epsF f i = .pos)
    (pas : (k : Fin (L.arityF f)) → k ≠ i → Struct L AtProp (Side.act (L.epsF f k) .prec))
    (act : SuccStruct L AtProp) :
    toSuccView (castSide (actPosSucc he) (.sharpF f i pas act)) = .sharpF f i he pas act rfl := by
  rw [toSuccView_cast]; simp only [toSuccViewAux, he, ↓reduceDIte]

private theorem toSuccView_flatG {g : G} {j : Fin (L.arityG g)} (he : L.epsG g j = .dual)
    (pas : (k : Fin (L.arityG g)) → k ≠ j → Struct L AtProp (Side.act (L.epsG g k) .succ))
    (act : PrecStruct L AtProp) :
    toSuccView (castSide (actDualPrec he) (.flatG g j pas act)) = .flatG g j he pas act rfl := by
  rw [toSuccView_cast]; simp only [toSuccViewAux, he, ↓reduceDIte]

/-- Computable decision procedure for the open-branch clash predicate `Sequent.IsTableauClash`. -/
def Sequent.decidableIsTableauClash [DecidableEq AtProp] (S : Sequent L AtProp) :
    Decidable S.IsTableauClash :=
  match S with
  | ⟨X, Y⟩ =>
    let decideRhs {X₀ : PrecStruct L AtProp}
        (mkUnit : Sequent.IsTableauClash ⟨X₀, .unit .succ⟩)
        (mkVar : ∀ q : AtProp, Decidable (Sequent.IsTableauClash ⟨X₀, .fml .succ (.var q)⟩))
        (mkOpF : ∀ (f : F) (φs : Fin (L.arityF f) → Formula L AtProp),
          Sequent.IsTableauClash ⟨X₀, .fml .succ (.opF f φs)⟩)
        (hX₀ : X = X₀) : Decidable (Sequent.IsTableauClash ⟨X, Y⟩) :=
      match toSuccView Y with
      | .unit hY => isTrue (hX₀ ▸ hY ▸ mkUnit)
      | .fml (.var q) hY =>
        match mkVar q with
        | isTrue hc => isTrue (hX₀ ▸ hY ▸ hc)
        | isFalse hnc => isFalse fun hc ↦ hnc (hX₀ ▸ hY ▸ hc)
      | .fml (.opF f φs) hY => isTrue (hX₀ ▸ hY ▸ mkOpF f φs)
      | .fml .bot hY | .fml .top hY | .fml (.inf _ _) hY | .fml (.sup _ _) hY
      | .fml (.opG _ _) hY | .checkG _ _ hY =>
        isFalse fun hc ↦ by subst hY; nomatch hc
      | .sharpF _ _ _ _ _ hY =>
        isFalse fun hc ↦ by
          have hnr := (clash_noResiduals hc).2; rw [hY, castSide_noResiduals] at hnr; exact hnr
      | .flatG _ _ _ _ _ hY =>
        isFalse fun hc ↦ by
          have hnr := (clash_noResiduals hc).2; rw [hY, castSide_noResiduals] at hnr; exact hnr
    match toPrecView X with
    | .unit hX => decideRhs .ax1 (fun q ↦ isTrue (.ax3 q)) .topOpF hX
    | .fml (.var p) hX =>
      decideRhs (.ax2 p)
        (fun q ↦ if hne : p = q then
            isFalse fun hc ↦ by subst hne; cases hc with | ax4 _ _ h' => exact h' rfl
          else isTrue (.ax4 p q hne))
        (.varOpF p) hX
    | .fml (.opG g ψs) hX => decideRhs (.opGBot g ψs) (fun q ↦ isTrue (.opGVar g ψs q))
        (.opGOpF g ψs) hX
    | .fml .bot hX | .fml .top hX | .fml (.inf _ _) hX | .fml (.sup _ _) hX
    | .fml (.opF _ _) hX | .hatF _ _ hX =>
      isFalse fun hc ↦ by subst hX; nomatch hc
    | .sharpF _ _ _ _ _ hX =>
      isFalse fun hc ↦ by
        have hnr := (clash_noResiduals hc).1; rw [hX, castSide_noResiduals] at hnr; exact hnr
    | .flatG _ _ _ _ _ hX =>
      isFalse fun hc ↦ by
        have hnr := (clash_noResiduals hc).1; rw [hX, castSide_noResiduals] at hnr; exact hnr

/-- Computable `Decidable` instance for `Sequent.IsTableauClash`. -/
instance instDecidableIsTableauClash [DecidableEq AtProp] (S : Sequent L AtProp) :
    Decidable S.IsTableauClash :=
  S.decidableIsTableauClash

/-- Computable `Decidable` instance for `IsOpenBranch`. -/
instance instDecidableIsOpenBranch [DecidableEq AtProp] (B : List (Sequent L AtProp)) :
    Decidable (IsOpenBranch B) :=
  inferInstanceAs (Decidable (∃ S ∈ B, S.IsTableauClash))

/-- Computable `Decidable` instance for `TableauRule.ApplicableOn`. -/
instance instDecidableApplicableOn [DecidableEq F] [DecidableEq G] [DecidableEq AtProp]
    (B : List (Sequent L AtProp)) (r : TableauRule (AtProp := AtProp) L) :
    Decidable (r.ApplicableOn B) :=
  inferInstanceAs (Decidable (r.premise ∈ B ∧ ∀ ext ∈ r.extensions, ∃ S' ∈ ext, S' ∉ B))

private def mkOpFRRule [DecidableEq F] (f₁ : F)
    (argsF : (k : Fin (L.arityF f₁)) → Struct L AtProp (Side.act (L.epsF f₁ k) .prec))
    (hAF : (Struct.hatF f₁ argsF).NoResiduals) (f₂ : F)
    (φs : Fin (L.arityF f₂) → Formula L AtProp) : TableauRule (AtProp := AtProp) L :=
  match f₂, φs, decEq f₁ f₂ with
  | _, φs, isTrue rfl => .opFR f₁ argsF φs hAF
  | f₂, φs, isFalse hne => .opFRNe f₁ f₂ hne argsF φs hAF

private theorem mkOpFRRule_premise [DecidableEq F] (f₁ : F)
    (argsF : (k : Fin (L.arityF f₁)) → Struct L AtProp (Side.act (L.epsF f₁ k) .prec))
    (hAF : (Struct.hatF f₁ argsF).NoResiduals) (f₂ : F)
    (φs : Fin (L.arityF f₂) → Formula L AtProp) :
    (mkOpFRRule f₁ argsF hAF f₂ φs).premise = ⟨.hatF f₁ argsF, .fml .succ (.opF f₂ φs)⟩ := by
  dsimp only [mkOpFRRule]; cases decEq f₁ f₂ with | isTrue h => cases h; rfl | isFalse _ => rfl

private theorem mkOpFRRule_self [DecidableEq F] (f : F)
    (argsF : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec))
    (hAF : (Struct.hatF f argsF).NoResiduals) (φs : Fin (L.arityF f) → Formula L AtProp) :
    mkOpFRRule f argsF hAF f φs = .opFR f argsF φs hAF := by
  dsimp only [mkOpFRRule]
  cases h : decEq f f with
  | isTrue heq => cases Subsingleton.elim heq rfl; rfl
  | isFalse hne => exact absurd rfl hne

private theorem mkOpFRRule_ne [DecidableEq F] {f₁ f₂ : F} (hne : f₁ ≠ f₂)
    (argsF : (k : Fin (L.arityF f₁)) → Struct L AtProp (Side.act (L.epsF f₁ k) .prec))
    (hAF : (Struct.hatF f₁ argsF).NoResiduals) (φs : Fin (L.arityF f₂) → Formula L AtProp) :
    mkOpFRRule f₁ argsF hAF f₂ φs = .opFRNe f₁ f₂ hne argsF φs hAF := by
  dsimp only [mkOpFRRule]
  cases h : decEq f₁ f₂ with
  | isTrue heq => exact absurd heq hne
  | isFalse _ => rfl

private def mkOpGLRule [DecidableEq G] (g₂ : G)
    (argsG : (k : Fin (L.arityG g₂)) → Struct L AtProp (Side.act (L.epsG g₂ k) .succ))
    (hAG : (Struct.checkG g₂ argsG).NoResiduals) (g₁ : G)
    (φs : Fin (L.arityG g₁) → Formula L AtProp) : TableauRule (AtProp := AtProp) L :=
  match g₁, φs, decEq g₁ g₂ with
  | _, φs, isTrue rfl => .opGL g₂ φs argsG hAG
  | g₁, φs, isFalse hne => .opGLNe g₁ g₂ hne φs argsG hAG

private theorem mkOpGLRule_premise [DecidableEq G] (g₂ : G)
    (argsG : (k : Fin (L.arityG g₂)) → Struct L AtProp (Side.act (L.epsG g₂ k) .succ))
    (hAG : (Struct.checkG g₂ argsG).NoResiduals) (g₁ : G)
    (φs : Fin (L.arityG g₁) → Formula L AtProp) :
    (mkOpGLRule g₂ argsG hAG g₁ φs).premise = ⟨.fml .prec (.opG g₁ φs), .checkG g₂ argsG⟩ := by
  dsimp only [mkOpGLRule]; cases decEq g₁ g₂ with | isTrue h => cases h; rfl | isFalse _ => rfl

private theorem mkOpGLRule_self [DecidableEq G] (g : G)
    (argsG : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ))
    (hAG : (Struct.checkG g argsG).NoResiduals) (φs : Fin (L.arityG g) → Formula L AtProp) :
    mkOpGLRule g argsG hAG g φs = .opGL g φs argsG hAG := by
  dsimp only [mkOpGLRule]
  cases h : decEq g g with
  | isTrue heq => cases Subsingleton.elim heq rfl; rfl
  | isFalse hne => exact absurd rfl hne

private theorem mkOpGLRule_ne [DecidableEq G] {g₁ g₂ : G} (hne : g₁ ≠ g₂)
    (argsG : (k : Fin (L.arityG g₂)) → Struct L AtProp (Side.act (L.epsG g₂ k) .succ))
    (hAG : (Struct.checkG g₂ argsG).NoResiduals) (φs : Fin (L.arityG g₁) → Formula L AtProp) :
    mkOpGLRule g₂ argsG hAG g₁ φs = .opGLNe g₁ g₂ hne φs argsG hAG := by
  dsimp only [mkOpGLRule]
  cases h : decEq g₁ g₂ with
  | isTrue heq => exact absurd heq hne
  | isFalse _ => rfl

private def lhsDisplayCandidates (X : PrecStruct L AtProp) (Y : SuccStruct L AtProp) :
    List (TableauRule (AtProp := AtProp) L) :=
  match toPrecView X with
  | .hatF f args _ =>
    (List.finRange (L.arityF f)).map fun i ↦ .display (.hatFToSharpF f i args Y)
  | .sharpF f i he pas act _ =>
    [.display (.sharpFToHatF f i pas (castSide (actDualPrec he).symm Y) act)]
  | .flatG g j he pas act _ =>
    [.display (.flatGToCheckG g j act pas (castSide (actPosSucc he).symm Y))]
  | .fml _ _ | .unit _ => []

private def rhsDisplayCandidates (X : PrecStruct L AtProp) (Y : SuccStruct L AtProp) :
    List (TableauRule (AtProp := AtProp) L) :=
  match toSuccView Y with
  | .checkG g args _ =>
    (List.finRange (L.arityG g)).map fun j ↦ .display (.checkGToFlatG g j X args)
  | .sharpF f i he pas act _ =>
    [.display (.sharpFToHatF f i pas (castSide (actPosPrec he).symm X) act)]
  | .flatG g j he pas act _ =>
    [.display (.flatGToCheckG g j act pas (castSide (actDualSucc he).symm X))]
  | .fml _ _ | .unit _ => []

private def lhsPrincipalCandidates (X : PrecStruct L AtProp) (Y : SuccStruct L AtProp) :
    List (TableauRule (AtProp := AtProp) L) :=
  match toPrecView X with
  | .fml (.opF f φs) _ => [.opFL f φs (Y := Y)]
  | .fml .top _ => [.topL (Y := Y)]
  | .fml (.sup φ ψ) _ => [.supL φ ψ (Y := Y)]
  | .fml (.inf φ ψ) _ =>
    if hY : Y.IsReducedNonBranching then [.infL φ ψ (Y := Y) hY] else []
  | .fml (.var _) _ | .fml .bot _ | .fml (.opG _ _) _
  | .unit _ | .hatF _ _ _ | .sharpF _ _ _ _ _ _ | .flatG _ _ _ _ _ _ => []

private def rhsPrincipalCandidates (X : PrecStruct L AtProp) (Y : SuccStruct L AtProp) :
    List (TableauRule (AtProp := AtProp) L) :=
  match toSuccView Y with
  | .fml (.opG g φs) _ => [.opGR (X := X) g φs]
  | .fml .bot _ => [.botR (X := X)]
  | .fml (.inf φ ψ) _ => [.infR (X := X) φ ψ]
  | .fml (.sup φ ψ) _ =>
    if hX : X.IsReducedNonBranching then [.supR (X := X) φ ψ hX] else []
  | .fml (.var _) _ | .fml .top _ | .fml (.opF _ _) _
  | .unit _ | .checkG _ _ _ | .sharpF _ _ _ _ _ _ | .flatG _ _ _ _ _ _ => []

private def hatFCandidates [DecidableEq F] (X : PrecStruct L AtProp) (Y : SuccStruct L AtProp) :
    List (TableauRule (AtProp := AtProp) L) :=
  match toPrecView X with
  | .hatF f₁ argsF _ =>
    if hAF : (Struct.hatF f₁ argsF).NoResiduals then
      match toSuccView Y with
      | .unit _ => [.hatFBot f₁ argsF hAF]
      | .fml (.var p) _ => [.hatFVar f₁ argsF p hAF]
      | .fml (.opF f₂ φs) _ => [mkOpFRRule f₁ argsF hAF f₂ φs]
      | .checkG g₂ argsG _ =>
        if hAG : (Struct.checkG g₂ argsG).NoResiduals then
          [.hatFCheckG f₁ argsF g₂ argsG hAF hAG]
        else []
      | .fml .bot _ | .fml .top _ | .fml (.inf _ _) _ | .fml (.sup _ _) _ | .fml (.opG _ _) _
      | .sharpF _ _ _ _ _ _ | .flatG _ _ _ _ _ _ => []
    else []
  | .fml _ _ | .unit _ | .sharpF _ _ _ _ _ _ | .flatG _ _ _ _ _ _ => []

private def checkGCandidates [DecidableEq G] (X : PrecStruct L AtProp) (Y : SuccStruct L AtProp) :
    List (TableauRule (AtProp := AtProp) L) :=
  match toSuccView Y with
  | .checkG g₂ argsG _ =>
    if hAG : (Struct.checkG g₂ argsG).NoResiduals then
      match toPrecView X with
      | .unit _ => [.topCheckG g₂ argsG hAG]
      | .fml (.var p) _ => [.varCheckG p g₂ argsG hAG]
      | .fml (.opG g₁ φs) _ => [mkOpGLRule g₂ argsG hAG g₁ φs]
      | .fml .bot _ | .fml .top _ | .fml (.inf _ _) _ | .fml (.sup _ _) _ | .fml (.opF _ _) _
      | .hatF _ _ _ | .sharpF _ _ _ _ _ _ | .flatG _ _ _ _ _ _ => []
    else []
  | .fml _ _ | .unit _ | .sharpF _ _ _ _ _ _ | .flatG _ _ _ _ _ _ => []

/-- Enumerates a complete finite list of candidate $\mathrm{T.LE}$ rule instances with premise
`S`. -/
def candidateRulesForSequent [DecidableEq F] [DecidableEq G] (S : Sequent L AtProp) :
    List (TableauRule (AtProp := AtProp) L) :=
  lhsDisplayCandidates S.lhs S.rhs ++ rhsDisplayCandidates S.lhs S.rhs ++
    lhsPrincipalCandidates S.lhs S.rhs ++ rhsPrincipalCandidates S.lhs S.rhs ++
    hatFCandidates S.lhs S.rhs ++ checkGCandidates S.lhs S.rhs

private theorem premise_eq_of_mem_lhsDisplay {X : PrecStruct L AtProp} {Y : SuccStruct L AtProp}
    {r : TableauRule (AtProp := AtProp) L} (hr : r ∈ lhsDisplayCandidates X Y) :
    r.premise = ⟨X, Y⟩ := by
  unfold lhsDisplayCandidates at hr
  cases hVX : toPrecView X <;> rw [hVX] at hr
  case fml => cases hr
  case unit => cases hr
  case hatF f args hX =>
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr; exact congrArg (Sequent.mk · Y) hX.symm
  case sharpF f i he pas act hX =>
    rcases List.mem_singleton.mp hr with rfl
    exact (ofPol_dual_lhs he Y _).trans (congrArg (Sequent.mk · Y) hX.symm)
  case flatG g j he pas act hX =>
    rcases List.mem_singleton.mp hr with rfl
    exact (ofPol_pos_lhs he _ Y).trans (congrArg (Sequent.mk · Y) hX.symm)

private theorem premise_eq_of_mem_rhsDisplay {X : PrecStruct L AtProp} {Y : SuccStruct L AtProp}
    {r : TableauRule (AtProp := AtProp) L} (hr : r ∈ rhsDisplayCandidates X Y) :
    r.premise = ⟨X, Y⟩ := by
  unfold rhsDisplayCandidates at hr
  cases hVY : toSuccView Y <;> rw [hVY] at hr
  case fml => cases hr
  case unit => cases hr
  case checkG g args hY =>
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr; exact congrArg (Sequent.mk X) hY.symm
  case sharpF f i he pas act hY =>
    rcases List.mem_singleton.mp hr with rfl
    exact (ofPol_pos_rhs he X _).trans (congrArg (Sequent.mk X) hY.symm)
  case flatG g j he pas act hY =>
    rcases List.mem_singleton.mp hr with rfl
    exact (ofPol_dual_rhs he _ X).trans (congrArg (Sequent.mk X) hY.symm)

private theorem premise_eq_of_mem_lhsPrincipal {X : PrecStruct L AtProp} {Y : SuccStruct L AtProp}
    {r : TableauRule (AtProp := AtProp) L} (hr : r ∈ lhsPrincipalCandidates X Y) :
    r.premise = ⟨X, Y⟩ := by
  unfold lhsPrincipalCandidates at hr
  cases hVX : toPrecView X <;> rw [hVX] at hr
  case unit | hatF | sharpF | flatG => cases hr
  case fml θ hX =>
    cases θ with
    | var _ | bot | opG _ _ => cases hr
    | top => rcases List.mem_singleton.mp hr with rfl; exact congrArg (Sequent.mk · Y) hX.symm
    | inf φ ψ =>
      dsimp only at hr; split_ifs at hr with hY
      · rcases List.mem_singleton.mp hr with rfl; exact congrArg (Sequent.mk · Y) hX.symm
      · cases hr
    | sup φ ψ => rcases List.mem_singleton.mp hr with rfl; exact congrArg (Sequent.mk · Y) hX.symm
    | opF f φs => rcases List.mem_singleton.mp hr with rfl; exact congrArg (Sequent.mk · Y) hX.symm

private theorem premise_eq_of_mem_rhsPrincipal {X : PrecStruct L AtProp} {Y : SuccStruct L AtProp}
    {r : TableauRule (AtProp := AtProp) L} (hr : r ∈ rhsPrincipalCandidates X Y) :
    r.premise = ⟨X, Y⟩ := by
  unfold rhsPrincipalCandidates at hr
  cases hVY : toSuccView Y <;> rw [hVY] at hr
  case unit | checkG | sharpF | flatG => cases hr
  case fml θ hY =>
    cases θ with
    | var _ | top | opF _ _ => cases hr
    | bot => rcases List.mem_singleton.mp hr with rfl; exact congrArg (Sequent.mk X) hY.symm
    | inf φ ψ => rcases List.mem_singleton.mp hr with rfl; exact congrArg (Sequent.mk X) hY.symm
    | sup φ ψ =>
      dsimp only at hr; split_ifs at hr with hX
      · rcases List.mem_singleton.mp hr with rfl; exact congrArg (Sequent.mk X) hY.symm
      · cases hr
    | opG g φs => rcases List.mem_singleton.mp hr with rfl; exact congrArg (Sequent.mk X) hY.symm

private theorem premise_eq_of_mem_hatFCandidates [DecidableEq F]
    {X : PrecStruct L AtProp} {Y : SuccStruct L AtProp}
    {r : TableauRule (AtProp := AtProp) L} (hr : r ∈ hatFCandidates X Y) :
    r.premise = ⟨X, Y⟩ := by
  unfold hatFCandidates at hr
  cases hVX : toPrecView X <;> rw [hVX] at hr
  case fml | unit | sharpF | flatG => cases hr
  case hatF f₁ argsF hX =>
    dsimp only at hr; split_ifs at hr with hAF
    · cases hVY : toSuccView Y <;> rw [hVY] at hr
      case sharpF | flatG => cases hr
      case fml θ hY =>
        cases θ with
        | bot | top | inf _ _ | sup _ _ | opG _ _ => cases hr
        | var p => rcases List.mem_singleton.mp hr with rfl; exact Sequent.ext hX.symm hY.symm
        | opF f₂ φs =>
          rcases List.mem_singleton.mp hr with rfl
          exact (mkOpFRRule_premise f₁ argsF hAF f₂ φs).trans (Sequent.ext hX.symm hY.symm)
      case unit hY => rcases List.mem_singleton.mp hr with rfl; exact Sequent.ext hX.symm hY.symm
      case checkG g₂ argsG hY =>
        dsimp only at hr; split_ifs at hr with hAG
        · rcases List.mem_singleton.mp hr with rfl; exact Sequent.ext hX.symm hY.symm
        · cases hr
    · cases hr

private theorem premise_eq_of_mem_checkGCandidates [DecidableEq G]
    {X : PrecStruct L AtProp} {Y : SuccStruct L AtProp}
    {r : TableauRule (AtProp := AtProp) L} (hr : r ∈ checkGCandidates X Y) :
    r.premise = ⟨X, Y⟩ := by
  unfold checkGCandidates at hr
  cases hVY : toSuccView Y <;> rw [hVY] at hr
  case fml | unit | sharpF | flatG => cases hr
  case checkG g₂ argsG hY =>
    dsimp only at hr; split_ifs at hr with hAG
    · cases hVX : toPrecView X <;> rw [hVX] at hr
      case hatF | sharpF | flatG => cases hr
      case fml θ hX =>
        cases θ with
        | bot | top | inf _ _ | sup _ _ | opF _ _ => cases hr
        | var p => rcases List.mem_singleton.mp hr with rfl; exact Sequent.ext hX.symm hY.symm
        | opG g₁ φs =>
          rcases List.mem_singleton.mp hr with rfl
          exact (mkOpGLRule_premise g₂ argsG hAG g₁ φs).trans (Sequent.ext hX.symm hY.symm)
      case unit hX => rcases List.mem_singleton.mp hr with rfl; exact Sequent.ext hX.symm hY.symm
    · cases hr

/-- Every candidate rule generated for `S` has premise equal to `S`. -/
theorem premise_eq_of_mem_candidateRulesForSequent [DecidableEq F] [DecidableEq G]
    {S : Sequent L AtProp} {r : TableauRule (AtProp := AtProp) L}
    (hr : r ∈ candidateRulesForSequent S) : r.premise = S := by
  simp only [candidateRulesForSequent, List.mem_append] at hr
  rcases hr with ((((h1 | h2) | h3) | h4) | h5) | h6
  · exact premise_eq_of_mem_lhsDisplay h1
  · exact premise_eq_of_mem_rhsDisplay h2
  · exact premise_eq_of_mem_lhsPrincipal h3
  · exact premise_eq_of_mem_rhsPrincipal h4
  · exact premise_eq_of_mem_hatFCandidates h5
  · exact premise_eq_of_mem_checkGCandidates h6

private theorem mem_candidateRules_of_lhsDisplay [DecidableEq F] [DecidableEq G]
    {S : Sequent L AtProp} {r : TableauRule L} (h : r ∈ lhsDisplayCandidates S.lhs S.rhs) :
    r ∈ candidateRulesForSequent S := by
  simp only [candidateRulesForSequent, List.mem_append]; tauto

private theorem mem_candidateRules_of_rhsDisplay [DecidableEq F] [DecidableEq G]
    {S : Sequent L AtProp} {r : TableauRule L} (h : r ∈ rhsDisplayCandidates S.lhs S.rhs) :
    r ∈ candidateRulesForSequent S := by
  simp only [candidateRulesForSequent, List.mem_append]; tauto

private theorem mem_candidateRules_of_lhsPrincipal [DecidableEq F] [DecidableEq G]
    {S : Sequent L AtProp} {r : TableauRule L} (h : r ∈ lhsPrincipalCandidates S.lhs S.rhs) :
    r ∈ candidateRulesForSequent S := by
  simp only [candidateRulesForSequent, List.mem_append]; tauto

private theorem mem_candidateRules_of_rhsPrincipal [DecidableEq F] [DecidableEq G]
    {S : Sequent L AtProp} {r : TableauRule L} (h : r ∈ rhsPrincipalCandidates S.lhs S.rhs) :
    r ∈ candidateRulesForSequent S := by
  simp only [candidateRulesForSequent, List.mem_append]; tauto

private theorem mem_candidateRules_of_hatF [DecidableEq F] [DecidableEq G]
    {S : Sequent L AtProp} {r : TableauRule L} (h : r ∈ hatFCandidates S.lhs S.rhs) :
    r ∈ candidateRulesForSequent S := by
  simp only [candidateRulesForSequent, List.mem_append]; tauto

private theorem mem_candidateRules_of_checkG [DecidableEq F] [DecidableEq G]
    {S : Sequent L AtProp} {r : TableauRule L} (h : r ∈ checkGCandidates S.lhs S.rhs) :
    r ∈ candidateRulesForSequent S := by
  simp only [candidateRulesForSequent, List.mem_append]; tauto

/-- Completeness of `candidateRulesForSequent`: every $\mathrm{T.LE}$ rule `r` is matched in
`candidateRulesForSequent r.premise` by a rule `r'` with the same premise and extensions. -/
theorem exists_mem_candidateRulesForSequent [DecidableEq F] [DecidableEq G]
    (r : TableauRule (AtProp := AtProp) L) :
    ∃ r' ∈ candidateRulesForSequent r.premise,
      r'.premise = r.premise ∧ r'.extensions = r.extensions := by
  have exactSelf : r ∈ candidateRulesForSequent r.premise →
      ∃ r' ∈ candidateRulesForSequent r.premise,
        r'.premise = r.premise ∧ r'.extensions = r.extensions :=
    fun hm ↦ ⟨r, hm, rfl, rfl⟩
  cases r with
  | display hs =>
    cases hs with
    | hatFToSharpF f i args Y =>
      exact exactSelf (mem_candidateRules_of_lhsDisplay
        (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
    | checkGToFlatG g j X args =>
      exact exactSelf (mem_candidateRules_of_rhsDisplay
        (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
    | sharpFToHatF f i pas X₀ act =>
      rcases polarity_cases (L.epsF f i) with he | he
      · let S : Sequent L AtProp := Sequent.ofPol (L.epsF f i) X₀ (.sharpF f i pas act)
        have hS : S = ⟨castSide (actPosPrec he) X₀,
            castSide (actPosSucc he) (.sharpF f i pas act)⟩ := ofPol_pos_mk he X₀ _
        let r' : TableauRule L :=
          .display (.sharpFToHatF f i pas (castSide (actPosPrec he).symm S.lhs) act)
        have hmemRhs : r' ∈ rhsDisplayCandidates S.lhs S.rhs := by
          dsimp only [rhsDisplayCandidates]
          rw [congrArg Sequent.rhs hS, toSuccView_sharpF he pas act]
          exact List.mem_singleton.mpr rfl
        have hmem := mem_candidateRules_of_rhsDisplay (S := S) hmemRhs
        refine ⟨r', hmem, premise_eq_of_mem_candidateRulesForSequent hmem, ?_⟩
        change [[Sequent.mk (.hatF f (plugF i pas (castSide (actPosPrec he).symm S.lhs))) act]] =
          [[Sequent.mk (.hatF f (plugF i pas X₀)) act]]
        rw [congrArg Sequent.lhs hS, castSide_symm_cancel]
      · let S : Sequent L AtProp := Sequent.ofPol (L.epsF f i) X₀ (.sharpF f i pas act)
        have hS : S = ⟨castSide (actDualSucc he) (.sharpF f i pas act),
            castSide (actDualPrec he) X₀⟩ := ofPol_dual_mk he X₀ _
        let r' : TableauRule L :=
          .display (.sharpFToHatF f i pas (castSide (actDualPrec he).symm S.rhs) act)
        have hmemLhs : r' ∈ lhsDisplayCandidates S.lhs S.rhs := by
          dsimp only [lhsDisplayCandidates]
          rw [congrArg Sequent.lhs hS, toPrecView_sharpF he pas act]
          exact List.mem_singleton.mpr rfl
        have hmem := mem_candidateRules_of_lhsDisplay (S := S) hmemLhs
        refine ⟨r', hmem, premise_eq_of_mem_candidateRulesForSequent hmem, ?_⟩
        change [[Sequent.mk (.hatF f (plugF i pas (castSide (actDualPrec he).symm S.rhs))) act]] =
          [[Sequent.mk (.hatF f (plugF i pas X₀)) act]]
        rw [congrArg Sequent.rhs hS, castSide_symm_cancel]
    | flatGToCheckG g j act pas Y₀ =>
      rcases polarity_cases (L.epsG g j) with he | he
      · let S : Sequent L AtProp := Sequent.ofPol (L.epsG g j) (.flatG g j pas act) Y₀
        have hS : S = ⟨castSide (actPosPrec he) (.flatG g j pas act),
            castSide (actPosSucc he) Y₀⟩ := ofPol_pos_mk he _ Y₀
        let r' : TableauRule L :=
          .display (.flatGToCheckG g j act pas (castSide (actPosSucc he).symm S.rhs))
        have hmemLhs : r' ∈ lhsDisplayCandidates S.lhs S.rhs := by
          dsimp only [lhsDisplayCandidates]
          rw [congrArg Sequent.lhs hS, toPrecView_flatG he pas act]
          exact List.mem_singleton.mpr rfl
        have hmem := mem_candidateRules_of_lhsDisplay (S := S) hmemLhs
        refine ⟨r', hmem, premise_eq_of_mem_candidateRulesForSequent hmem, ?_⟩
        change [[Sequent.mk act (.checkG g (plugG j pas (castSide (actPosSucc he).symm S.rhs)))]] =
          [[Sequent.mk act (.checkG g (plugG j pas Y₀))]]
        rw [congrArg Sequent.rhs hS, castSide_symm_cancel]
      · let S : Sequent L AtProp := Sequent.ofPol (L.epsG g j) (.flatG g j pas act) Y₀
        have hS : S = ⟨castSide (actDualSucc he) Y₀,
            castSide (actDualPrec he) (.flatG g j pas act)⟩ := ofPol_dual_mk he _ Y₀
        let r' : TableauRule L :=
          .display (.flatGToCheckG g j act pas (castSide (actDualSucc he).symm S.lhs))
        have hmemRhs : r' ∈ rhsDisplayCandidates S.lhs S.rhs := by
          dsimp only [rhsDisplayCandidates]
          rw [congrArg Sequent.rhs hS, toSuccView_flatG he pas act]
          exact List.mem_singleton.mpr rfl
        have hmem := mem_candidateRules_of_rhsDisplay (S := S) hmemRhs
        refine ⟨r', hmem, premise_eq_of_mem_candidateRulesForSequent hmem, ?_⟩
        change [[Sequent.mk act (.checkG g (plugG j pas (castSide (actDualSucc he).symm S.lhs)))]] =
          [[Sequent.mk act (.checkG g (plugG j pas Y₀))]]
        rw [congrArg Sequent.lhs hS, castSide_symm_cancel]
  | opFL f φs => exact exactSelf (mem_candidateRules_of_lhsPrincipal (List.mem_singleton.mpr rfl))
  | topL => exact exactSelf (mem_candidateRules_of_lhsPrincipal (List.mem_singleton.mpr rfl))
  | supL φ ψ => exact exactSelf (mem_candidateRules_of_lhsPrincipal (List.mem_singleton.mpr rfl))
  | @infL φ ψ Y hY =>
    refine exactSelf (mem_candidateRules_of_lhsPrincipal ?_)
    change TableauRule.infL φ ψ hY ∈ lhsPrincipalCandidates (.fml .prec (.inf φ ψ)) Y
    simp only [lhsPrincipalCandidates, toPrecView_fml, hY, ↓reduceDIte, List.mem_singleton]
  | opGR g φs => exact exactSelf (mem_candidateRules_of_rhsPrincipal (List.mem_singleton.mpr rfl))
  | botR => exact exactSelf (mem_candidateRules_of_rhsPrincipal (List.mem_singleton.mpr rfl))
  | infR φ ψ => exact exactSelf (mem_candidateRules_of_rhsPrincipal (List.mem_singleton.mpr rfl))
  | @supR X φ ψ hX =>
    refine exactSelf (mem_candidateRules_of_rhsPrincipal ?_)
    change TableauRule.supR φ ψ hX ∈ rhsPrincipalCandidates X (.fml .succ (.sup φ ψ))
    simp only [rhsPrincipalCandidates, toSuccView_fml, hX, ↓reduceDIte, List.mem_singleton]
  | hatFBot f args hA =>
    have hA' : (Struct.hatF f args).NoResiduals := hA
    refine exactSelf (mem_candidateRules_of_hatF ?_)
    change TableauRule.hatFBot f args hA ∈ hatFCandidates (.hatF f args) (.unit .succ)
    simp only [hatFCandidates, toPrecView_hatF, toSuccView_unit, hA', ↓reduceDIte,
      List.mem_singleton]
  | hatFVar f args p hA =>
    have hA' : (Struct.hatF f args).NoResiduals := hA
    refine exactSelf (mem_candidateRules_of_hatF ?_)
    change TableauRule.hatFVar f args p hA ∈ hatFCandidates (.hatF f args) (.fml .succ (.var p))
    simp only [hatFCandidates, toPrecView_hatF, toSuccView_fml, hA', ↓reduceDIte,
      List.mem_singleton]
  | opFR f args φs hA =>
    have hA' : (Struct.hatF f args).NoResiduals := hA
    refine exactSelf (mem_candidateRules_of_hatF ?_)
    change TableauRule.opFR f args φs hA ∈ hatFCandidates (.hatF f args) (.fml .succ (.opF f φs))
    simp only [hatFCandidates, toPrecView_hatF, toSuccView_fml, hA', ↓reduceDIte, mkOpFRRule_self,
      List.mem_singleton]
  | opFRNe f₁ f₂ hne args φs hA =>
    have hA' : (Struct.hatF f₁ args).NoResiduals := hA
    refine exactSelf (mem_candidateRules_of_hatF ?_)
    change TableauRule.opFRNe f₁ f₂ hne args φs hA ∈
      hatFCandidates (.hatF f₁ args) (.fml .succ (.opF f₂ φs))
    simp only [hatFCandidates, toPrecView_hatF, toSuccView_fml, hA', ↓reduceDIte, mkOpFRRule_ne hne,
      List.mem_singleton]
  | hatFCheckG f argsF g argsG hAF hAG =>
    have hAF' : (Struct.hatF f argsF).NoResiduals := hAF
    have hAG' : (Struct.checkG g argsG).NoResiduals := hAG
    refine exactSelf (mem_candidateRules_of_hatF ?_)
    change TableauRule.hatFCheckG f argsF g argsG hAF hAG ∈
      hatFCandidates (.hatF f argsF) (.checkG g argsG)
    simp only [hatFCandidates, toPrecView_hatF, toSuccView_checkG, hAF', hAG', ↓reduceDIte,
      List.mem_singleton]
  | topCheckG g args hA =>
    have hA' : (Struct.checkG g args).NoResiduals := hA
    refine exactSelf (mem_candidateRules_of_checkG ?_)
    change TableauRule.topCheckG g args hA ∈ checkGCandidates (.unit .prec) (.checkG g args)
    simp only [checkGCandidates, toPrecView_unit, toSuccView_checkG, hA', ↓reduceDIte,
      List.mem_singleton]
  | varCheckG p g args hA =>
    have hA' : (Struct.checkG g args).NoResiduals := hA
    refine exactSelf (mem_candidateRules_of_checkG ?_)
    change TableauRule.varCheckG p g args hA ∈
      checkGCandidates (.fml .prec (.var p)) (.checkG g args)
    simp only [checkGCandidates, toPrecView_fml, toSuccView_checkG, hA', ↓reduceDIte,
      List.mem_singleton]
  | opGL g φs args hA =>
    have hA' : (Struct.checkG g args).NoResiduals := hA
    refine exactSelf (mem_candidateRules_of_checkG ?_)
    change TableauRule.opGL g φs args hA ∈
      checkGCandidates (.fml .prec (.opG g φs)) (.checkG g args)
    simp only [checkGCandidates, toPrecView_fml, toSuccView_checkG, hA', ↓reduceDIte,
      mkOpGLRule_self, List.mem_singleton]
  | opGLNe g₁ g₂ hne φs args hA =>
    have hA' : (Struct.checkG g₂ args).NoResiduals := hA
    refine exactSelf (mem_candidateRules_of_checkG ?_)
    change TableauRule.opGLNe g₁ g₂ hne φs args hA ∈
      checkGCandidates (.fml .prec (.opG g₁ φs)) (.checkG g₂ args)
    simp only [checkGCandidates, toPrecView_fml, toSuccView_checkG, hA', ↓reduceDIte,
      mkOpGLRule_ne hne, List.mem_singleton]

private def findApplicableInList [DecidableEq F] [DecidableEq G] [DecidableEq AtProp]
    (B : List (Sequent L AtProp)) :
    List (TableauRule (AtProp := AtProp) L) →
      Option { r : TableauRule (AtProp := AtProp) L // r.ApplicableOn B }
  | [] => none
  | r :: rs => if hr : r.ApplicableOn B then some ⟨r, hr⟩ else findApplicableInList B rs

private theorem not_applicableOn_of_findApplicableInList_eq_none
    [DecidableEq F] [DecidableEq G] [DecidableEq AtProp]
    {B : List (Sequent L AtProp)} {rs : List (TableauRule (AtProp := AtProp) L)}
    (h : findApplicableInList B rs = none) : ∀ r ∈ rs, ¬ r.ApplicableOn B := by
  induction rs with
  | nil => intro _ hm; nomatch hm
  | cons r₀ tl ih =>
    dsimp only [findApplicableInList] at h
    split_ifs at h with hr₀
    intro r hm
    rcases List.mem_cons.mp hm with rfl | htl
    · exact hr₀
    · exact ih h r htl

/-- Computably searches a cumulative branch `B` for a non-redundantly applicable $\mathrm{T.LE}$
rule, returning `none` if and only if `B` is terminated. -/
def findApplicableRule [DecidableEq F] [DecidableEq G] [DecidableEq AtProp]
    (B : List (Sequent L AtProp)) :
    Option { r : TableauRule (AtProp := AtProp) L // r.ApplicableOn B } :=
  findApplicableInList B (B.flatMap candidateRulesForSequent)

/-- If `findApplicableRule B = none`, then `B` is a terminated $\mathrm{T.LE}$ branch. -/
theorem isTerminatedBranch_of_findApplicableRule_eq_none
    [DecidableEq F] [DecidableEq G] [DecidableEq AtProp]
    {B : List (Sequent L AtProp)} (h : findApplicableRule B = none) : IsTerminatedBranch B := by
  intro r hr
  obtain ⟨r', hmem, hprem, hext⟩ := exists_mem_candidateRulesForSequent r
  have hr' : r'.ApplicableOn B := ⟨hprem ▸ hr.1, hext ▸ hr.2⟩
  exact not_applicableOn_of_findApplicableInList_eq_none h r'
    (List.mem_flatMap.mpr ⟨r.premise, hr.1, hmem⟩) hr'

/-- `findApplicableRule B` returns `none` if and only if `B` is terminated. -/
@[simp] theorem findApplicableRule_eq_none_iff
    [DecidableEq F] [DecidableEq G] [DecidableEq AtProp] (B : List (Sequent L AtProp)) :
    findApplicableRule B = none ↔ IsTerminatedBranch B := by
  refine ⟨isTerminatedBranch_of_findApplicableRule_eq_none, fun hTerm ↦ ?_⟩
  cases h : findApplicableRule B with
  | none => rfl
  | some val => exact False.elim (hTerm val.1 val.2)

/-- Computable `Decidable` instance for `IsTerminatedBranch`. -/
instance instDecidableIsTerminatedBranch [DecidableEq F] [DecidableEq G] [DecidableEq AtProp]
    (B : List (Sequent L AtProp)) : Decidable (IsTerminatedBranch B) :=
  match h : findApplicableRule B with
  | none => isTrue (isTerminatedBranch_of_findApplicableRule_eq_none h)
  | some ⟨r, hr⟩ => isFalse fun hTerm ↦ hTerm r hr

/-- Computable `Decidable` instance for `IsClosedBranch`. -/
instance instDecidableIsClosedBranch [DecidableEq F] [DecidableEq G] [DecidableEq AtProp]
    (B : List (Sequent L AtProp)) : Decidable (IsClosedBranch B) :=
  instDecidableAnd

end CandidateRules

/-! ### Computable terminated-tableau construction and decision procedures -/

section DecisionProcedures
variable {F : Type u} {G : Type v} {AtProp : Type w} {L : LESignature F G}

private def BranchStep (S₀ : Sequent L AtProp) (B' B : List (Sequent L AtProp)) : Prop :=
  (∀ S ∈ B, S ∈ ReachableBound S₀) ∧ (∀ S ∈ B', S ∈ ReachableBound S₀) ∧
    (∀ S ∈ B, S ∈ B') ∧ (∃ S ∈ B', S ∉ B)

private theorem branchStep_wf_classical (S₀ : Sequent L AtProp) :
    WellFounded (BranchStep S₀) := by
  classical
  let U := S₀.finite_reachableBound.toFinset
  let μ : List (Sequent L AtProp) → ℕ := fun B ↦ (U.filter (· ∉ B)).card
  refine Subrelation.wf (r := InvImage (· < ·) μ) (fun {B' B} hStep ↦ ?_)
    (InvImage.wf μ Nat.lt_wfRel.wf)
  obtain ⟨_, hB', hSub, S', hS'B', hS'notB⟩ := hStep
  refine Finset.card_lt_card ⟨fun T hT ↦ ?_, fun hRev ↦ ?_⟩
  · obtain ⟨hTU, hTnotB'⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨hTU, fun hTB ↦ hTnotB' (hSub T hTB)⟩
  · have hS'mem : S' ∈ U.filter (· ∉ B) :=
      Finset.mem_filter.mpr ⟨S₀.finite_reachableBound.mem_toFinset.mpr (hB' S' hS'B'), hS'notB⟩
    exact (Finset.mem_filter.mp (hRev hS'mem)).2 hS'B'

private def buildTerminatedTableauAcc [DecidableEq F] [DecidableEq G] [DecidableEq AtProp]
    (S₀ : Sequent L AtProp) {B : List (Sequent L AtProp)}
    (hAcc : Acc (BranchStep S₀) B) :
    (∀ S ∈ B, S ∈ ReachableBound S₀) → { T : TableauTree L B // T.IsTerminated } :=
  @Acc.rec (List (Sequent L AtProp)) (BranchStep S₀)
    (fun B _ ↦ (∀ S ∈ B, S ∈ ReachableBound S₀) → { T : TableauTree L B // T.IsTerminated })
    (fun B _ ih hB ↦
      match hFind : findApplicableRule B with
      | none =>
        ⟨.leaf B, fun B' hB' ↦
          (List.mem_singleton.mp hB') ▸ isTerminatedBranch_of_findApplicableRule_eq_none hFind⟩
      | some ⟨r, hApp⟩ =>
        let hClosed := r.reachableBound_closed (hB r.premise hApp.1)
        let children : (ext : List (Sequent L AtProp)) → ext ∈ r.extensions →
            { T : TableauTree L (ext ++ B) // T.IsTerminated } :=
          fun ext hext ↦
            have hB' : ∀ S ∈ ext ++ B, S ∈ ReachableBound S₀ := fun S hS ↦
              (List.mem_append.mp hS).elim (hClosed ext hext S) (hB S)
            have hStep : BranchStep S₀ (ext ++ B) B := by
              obtain ⟨S', hS'ext, hS'notB⟩ := hApp.2 ext hext
              exact ⟨hB, hB', fun S hS ↦ List.mem_append_right _ hS,
                S', List.mem_append_left _ hS'ext, hS'notB⟩
            ih (ext ++ B) hStep hB'
        ⟨.step r hApp (fun ext hext ↦ (children ext hext).1), fun B' hB' ↦ by
          obtain ⟨⟨ext, hext⟩, _, hmem⟩ := List.mem_flatMap.mp hB'
          exact (children ext hext).2 B' hmem⟩)
    B hAcc

private def buildTerminatedTableauFuel [DecidableEq F] [DecidableEq G] [DecidableEq AtProp]
    (S₀ : Sequent L AtProp) (fuel : ℕ) :
    ∀ (B : List (Sequent L AtProp)),
      (∀ S ∈ B, S ∈ ReachableBound S₀) → { T : TableauTree L B // T.IsTerminated } :=
  @Nat.rec (fun _ ↦ ∀ (B : List (Sequent L AtProp)),
      (∀ S ∈ B, S ∈ ReachableBound S₀) → { T : TableauTree L B // T.IsTerminated })
    (fun B hB ↦ buildTerminatedTableauAcc S₀ ((branchStep_wf_classical S₀).apply B) hB)
    (fun _ rec B hB ↦
      match hFind : findApplicableRule B with
      | none =>
        ⟨.leaf B, fun B' hB' ↦
          (List.mem_singleton.mp hB') ▸ isTerminatedBranch_of_findApplicableRule_eq_none hFind⟩
      | some ⟨r, hApp⟩ =>
        let hClosed := r.reachableBound_closed (hB r.premise hApp.1)
        let children : (ext : List (Sequent L AtProp)) → ext ∈ r.extensions →
            { T : TableauTree L (ext ++ B) // T.IsTerminated } :=
          fun ext hext ↦
            rec (ext ++ B) fun S hS ↦
              (List.mem_append.mp hS).elim (hClosed ext hext S) (hB S)
        ⟨.step r hApp (fun ext hext ↦ (children ext hext).1), fun B' hB' ↦ by
          obtain ⟨⟨ext, hext⟩, _, hmem⟩ := List.mem_flatMap.mp hB'
          exact (children ext hext).2 B' hmem⟩)
    fuel

/-- Computably constructs a finite terminated $\mathrm{T.LE}$ tableau tree rooted at `[S₀]`. -/
def Sequent.buildTerminatedTableau [DecidableEq F] [DecidableEq G] [DecidableEq AtProp]
    (S₀ : Sequent L AtProp) : { T : TableauTree L [S₀] // T.IsTerminated } :=
  buildTerminatedTableauFuel S₀ 128 [S₀]
    (fun _ hS ↦ (List.mem_singleton.mp hS) ▸ S₀.self_mem_reachableBound)

/-- Computable decision procedure for whether a terminated `TableauTree` is closed. -/
def TableauTree.decideIsClosed [DecidableEq AtProp] {B : List (Sequent L AtProp)}
    (T : TableauTree L B) (hTerm : T.IsTerminated) : Decidable T.IsClosed :=
  if h : ∃ B' ∈ T.leafBranches, ¬ IsOpenBranch B' then
    isTrue ⟨hTerm, let ⟨B', hmem, hno⟩ := h; ⟨B', hmem, hTerm B' hmem, hno⟩⟩
  else
    isFalse fun ⟨_, B', hmem, _, hno⟩ ↦ h ⟨B', hmem, hno⟩

/-- Computable `Decidable` instance for `Sequent.HasClosedTableau`. -/
instance instDecidableHasClosedTableau [DecidableEq F] [DecidableEq G] [DecidableEq AtProp]
    (S : Sequent L AtProp) : Decidable S.HasClosedTableau :=
  let ⟨T, hTerm⟩ := S.buildTerminatedTableau
  match T.decideIsClosed hTerm with
  | isTrue hClosed => isTrue ⟨T, hClosed⟩
  | isFalse hNotClosed => isFalse fun ⟨T', hClosed'⟩ ↦
      hNotClosed ((TableauTree.isClosed_iff_of_isTerminated T' T hClosed'.1 hTerm).mp hClosed')

/-- Computable `Decidable` instance for refutability in $\mathrm{D.LE}^r$. -/
instance instDecidableDLERefDeriv [DecidableEq F] [DecidableEq G] [DecidableEq AtProp]
    (S : Sequent L AtProp) : Decidable (DLERefDeriv L S) :=
  match instDecidableHasClosedTableau S with
  | isTrue hClosed => isFalse (Sequent.hasClosedTableau_iff_not_dleRefDeriv.mp hClosed)
  | isFalse hNotClosed => isTrue
      (let ⟨T, hTerm⟩ := S.buildTerminatedTableau
       T.dleRefDeriv_of_not_isClosed hTerm fun hC ↦ hNotClosed ⟨T, hC⟩)

/-- Computable decision procedure for $\mathrm{D.LE}$-derivability on residual-free sequents. -/
def DLEDeriv.decidableOfNoResiduals [DecidableEq F] [DecidableEq G] [DecidableEq AtProp]
    (S : Sequent L AtProp) (hNoRes : S.NoResiduals) : Decidable (DLEDeriv L S) :=
  decidable_of_iff S.HasClosedTableau
    (Sequent.dleDeriv_iff_hasClosedTableau_of_noResiduals hNoRes).symm

/-- Computable decision procedure for cut-free $\underline{\mathrm{D.LE}}$-derivability on
residual-free sequents. -/
def DLECutFreeDeriv.decidableOfNoResiduals [DecidableEq F] [DecidableEq G] [DecidableEq AtProp]
    (S : Sequent L AtProp) (hNoRes : S.NoResiduals) : Decidable (DLECutFreeDeriv L S) :=
  @decidable_of_iff _ _ DLEDeriv.cut_elimination (DLEDeriv.decidableOfNoResiduals S hNoRes)

/-- Computable decision procedure for algebraic validity in all complete $\mathcal{L}$-algebras on
residual-free sequents. -/
def Sequent.decidableValidOfNoResiduals [DecidableEq F] [DecidableEq G] [DecidableEq AtProp]
    (S : Sequent L AtProp) (hNoRes : S.NoResiduals) : Decidable (Sequent.Valid L S) :=
  decidable_of_iff S.HasClosedTableau
    (Sequent.valid_iff_hasClosedTableau_of_noResiduals hNoRes).symm

/-- Computable `Decidable` instance for consequence $\varphi \vdash \psi$ in the basic normal
lattice-expansion logic $\mathbf{L}_{\mathrm{LE}}$. -/
instance instDecidableBasicLEDeriv [DecidableEq F] [DecidableEq G] [DecidableEq AtProp]
    (φ ψ : Formula L AtProp) : Decidable (BasicLEDeriv L φ ψ) :=
  decidable_of_iff (⟨.fml .prec φ, .fml .succ ψ⟩ : Sequent L AtProp).HasClosedTableau
    BasicLEDeriv.iff_hasClosedTableau.symm

/-- Computable boolean decision function for $\mathbf{L}_{\mathrm{LE}}$-derivability. -/
def BasicLEDeriv.decideBool [DecidableEq F] [DecidableEq G] [DecidableEq AtProp]
    (φ ψ : Formula L AtProp) : Bool :=
  decide (BasicLEDeriv L φ ψ)

/-- `BasicLEDeriv.decideBool φ ψ` evaluates to `true` iff `φ ⊢ ψ` is derivable in
$\mathbf{L}_{\mathrm{LE}}$. -/
@[simp] theorem BasicLEDeriv.decideBool_eq_true_iff
    [DecidableEq F] [DecidableEq G] [DecidableEq AtProp] (φ ψ : Formula L AtProp) :
    BasicLEDeriv.decideBool (L := L) φ ψ = true ↔ BasicLEDeriv L φ ψ :=
  decide_eq_true_iff

/-- `BasicLEDeriv.decideBool φ ψ` evaluates to `false` iff `φ ⊢ ψ` is not derivable in
$\mathbf{L}_{\mathrm{LE}}$. -/
@[simp] theorem BasicLEDeriv.decideBool_eq_false_iff
    [DecidableEq F] [DecidableEq G] [DecidableEq AtProp] (φ ψ : Formula L AtProp) :
    BasicLEDeriv.decideBool (L := L) φ ψ = false ↔ ¬ BasicLEDeriv L φ ψ :=
  decide_eq_false_iff_not

/-- Computable decision procedure for $\mathbf{L}_{\mathrm{LE}}^*$-derivability on formulas
embedded from $\mathcal{L}_{\mathrm{LE}}$. -/
def ResiduatedLEDeriv.decidableToExpanded [DecidableEq F] [DecidableEq G] [DecidableEq AtProp]
    (φ ψ : Formula L AtProp) : Decidable (ResiduatedLEDeriv L φ.toExpanded ψ.toExpanded) :=
  decidable_of_iff (BasicLEDeriv L φ ψ) BasicLEDeriv.iff_residuatedLEDeriv

end DecisionProcedures

/-! ### Executable kernel-verified decision benchmarks -/

section ExecutableExamples

/-- Kernel-executed decision check: atomic identity $p_0 \vdash p_0$ holds in
$\mathbf{L}_{\mathrm{LE}}$ over `unaryPosGSig` and `Fin 2`. -/
theorem decide_var_refl_fin2 :
    BasicLEDeriv unaryPosGSig (.var 0 : Formula unaryPosGSig (Fin 2)) (.var 0) := by
  decide

/-- Kernel-executed decision check: distinct atoms satisfy $p_0 \nvdash p_1$ in
$\mathbf{L}_{\mathrm{LE}}$ over `unaryPosGSig` and `Fin 2`. -/
theorem decide_not_var_ne_fin2 :
    ¬ BasicLEDeriv unaryPosGSig (.var 0 : Formula unaryPosGSig (Fin 2)) (.var 1) := by
  decide

/-- Kernel-executed decision check: monotone $g$ sub-distributes over meet,
$g(p_0 \wedge p_1) \vdash g(p_0) \wedge g(p_1)$, in $\mathbf{L}_{\mathrm{LE}}$. -/
theorem decide_opG_inf_distrib_fin2 :
    BasicLEDeriv unaryPosGSig
      (.opG () (fun _ ↦ .inf (.var 0) (.var 1)) : Formula unaryPosGSig (Fin 2))
      (.inf (.opG () (fun _ ↦ .var 0)) (.opG () (fun _ ↦ .var 1))) := by
  decide

/-- Kernel-executed decision check: a general normal right-adjoint $g$ does not distribute over
join, $g(p_0 \vee p_1) \nvdash g(p_0) \vee g(p_1)$, in $\mathbf{L}_{\mathrm{LE}}$. -/
theorem decide_not_opG_sup_distrib_fin2 :
    ¬ BasicLEDeriv unaryPosGSig
      (.opG () (fun _ ↦ .sup (.var 0) (.var 1)) : Formula unaryPosGSig (Fin 2))
      (.sup (.opG () (fun _ ↦ .var 0)) (.opG () (fun _ ↦ .var 1))) := by
  decide

/-- Kernel-executed refutation check: $g(p_0 \vee p_1) \nvdash g(p_0) \vee g(p_1)$ is derivable in
the refutation display calculus $\mathrm{D.LE}^r$. -/
theorem decide_dleRefDeriv_opG_sup_fin2 :
    DLERefDeriv unaryPosGSig
      (⟨.fml .prec (.opG () (fun _ ↦ .sup (.var 0) (.var 1))),
        .fml .succ (.sup (.opG () (fun _ ↦ .var 0)) (.opG () (fun _ ↦ .var 1)))⟩ :
        Sequent unaryPosGSig (Fin 2)) := by
  decide

end ExecutableExamples

end Papers.arxiv_2605_24717
