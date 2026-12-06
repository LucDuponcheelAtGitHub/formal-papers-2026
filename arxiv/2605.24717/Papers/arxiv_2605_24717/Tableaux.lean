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

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Finite.Lattice
import Papers.arxiv_2605_24717.RefutationSoundness
public import Papers.arxiv_2605_24717.RefutationCompleteness

/-!
# Tableau Calculus $\mathrm{T.LE}$, Termination, and Equivalence with $\mathrm{D.LE}^r$

This module formalizes the contrapositive tableau calculus $\mathrm{T.LE}$ for basic normal
lattice-expansion logics, cumulative-branch tableau trees, unconditional tableau termination over
arbitrary universes, confluence of terminated tableau trees, equivalence with $\mathrm{D.LE}^r$, and
Theorem 3 from Section 5 of `arXiv:2605.24717` under standard Lean axioms, together with Example 3
and counterexamples for Section 5 side conditions.

## Main declarations

- `Sequent.IsTableauClash`, `infLExtensions`, `supRExtensions`, `TableauRule`,
  `TableauRule.ApplicableOn`: clashes, contrapositive $\mathrm{T.LE}$ rules, and branch
  applicability.
- `IsTerminatedBranch`, `IsOpenBranch`, `IsClosedBranch`, `TableauTree`, `Sequent.HasClosedTableau`:
  terminated, open, and closed branches and tableau trees.
- `ReachableBound`, `Sequent.exists_terminated_tableauTree`: finite reachability envelope and
  termination of $\mathrm{T.LE}$ for every initial sequent.
- `Sequent.hasClosedTableau_iff_not_dleRefDeriv`, `TableauTree.isClosed_iff_of_isTerminated`,
  `Sequent.valid_iff_hasClosedTableau_of_noResiduals`, `BasicLEDeriv.iff_hasClosedTableau`:
  Theorem 3 and corollaries.
- `opG_sup_not_distrib_open_tableau`, `errata_twoResidualSequent_hasClosedTableau_fin3`,
  `errata_tableau_top_bot`, `errata_tableau_diag_clash`, `errata_tableau_opFL_residual`: Example 3
  and Section 5 side-condition counterexamples.

## Source correspondence

- Section 5, $\mathrm{T.LE}$ rules, clashes, and terminated/open/closed tableaux:
  `Sequent.IsTableauClash`, `TableauRule`, `IsTerminatedBranch`, `IsOpenBranch`, `IsClosedBranch`,
  `TableauTree`, `Sequent.HasClosedTableau`.
- Section 5, Termination and Theorem 3: `ReachableBound`,
  `Sequent.exists_terminated_tableauTree`, `Sequent.hasClosedTableau_iff_not_dleRefDeriv`,
  `Sequent.valid_iff_hasClosedTableau_of_noResiduals`, `BasicLEDeriv.iff_hasClosedTableau`.
- Section 5, Example 3: `opG_sup_not_distrib_open_tableau`,
  `opG_sup_not_distrib_open_tableau_fin2`.

## Formalization Notes

- Section 5, Theorem 3 (`arXiv:2605.24717`): inherits the residual-free hypothesis from Corollary 1
  (`errata_twoResidualSequent_hasClosedTableau_fin3`).
- Section 5, lattice unit rules and atomic clashes (`arXiv:2605.24717`): $\top \vdash \bot$ requires
  $\top_L / \bot_R$ (`errata_tableau_top_bot`), and $p \vdash q$ clashes require $p \neq q$
  (`errata_tableau_diag_clash`).
- Section 5, logical rules $f_L / g_R$ (`arXiv:2605.24717`): $f_L$ and $g_R$ apply when the passive
  side contains display-introduced residuals (`errata_tableau_opFL_residual`).
-/

public section

namespace Papers.arxiv_2605_24717

universe u v w

/-! ### Contrapositive tableau rules and open-branch clashes -/

/-- Open-branch clash predicate on sequents, covering the nine initial antisequent forms of
$\mathrm{D.LE}^r$ (with $p \neq q$ in atomic clashes $p \vdash q$). -/
inductive Sequent.IsTableauClash {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} : Sequent L AtProp → Prop where
  | ax1 : IsTableauClash ⟨.unit .prec, .unit .succ⟩
  | ax2 (p : AtProp) : IsTableauClash ⟨.fml .prec (.var p), .unit .succ⟩
  | ax3 (q : AtProp) : IsTableauClash ⟨.unit .prec, .fml .succ (.var q)⟩
  | ax4 (p q : AtProp) (hne : p ≠ q) : IsTableauClash ⟨.fml .prec (.var p), .fml .succ (.var q)⟩
  | opGBot (g : G) (ψs : Fin (L.arityG g) → Formula L AtProp) :
      IsTableauClash ⟨.fml .prec (.opG g ψs), .unit .succ⟩
  | opGVar (g : G) (ψs : Fin (L.arityG g) → Formula L AtProp) (p : AtProp) :
      IsTableauClash ⟨.fml .prec (.opG g ψs), .fml .succ (.var p)⟩
  | opGOpF (g : G) (ψs : Fin (L.arityG g) → Formula L AtProp)
      (f : F) (φs : Fin (L.arityF f) → Formula L AtProp) :
      IsTableauClash ⟨.fml .prec (.opG g ψs), .fml .succ (.opF f φs)⟩
  | varOpF (p : AtProp) (f : F) (φs : Fin (L.arityF f) → Formula L AtProp) :
      IsTableauClash ⟨.fml .prec (.var p), .fml .succ (.opF f φs)⟩
  | topOpF (f : F) (φs : Fin (L.arityF f) → Formula L AtProp) :
      IsTableauClash ⟨.unit .prec, .fml .succ (.opF f φs)⟩

/-- Every tableau clash sequent is an initial refutable antisequent in $\mathrm{D.LE}^r$. -/
theorem Sequent.IsTableauClash.dleRefDeriv {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} {S : Sequent L AtProp} : S.IsTableauClash → DLERefDeriv L S
  | .ax1 => .ax1 | .ax2 p => .ax2 p | .ax3 q => .ax3 q | .ax4 p q hne => .ax4 p q hne
  | .opGBot g ψs => .opGBot g ψs | .opGVar g ψs p => .opGVar g ψs p
  | .opGOpF g ψs f φs => .opGOpF g ψs f φs | .varOpF p f φs => .varOpF p f φs
  | .topOpF f φs => .topOpF f φs

/-- Position-level branch extensions for the contrapositive $\wedge_L$ tableau rule. -/
@[expose] def infLPosExts {F : Type u} {G : Type v} {AtProp : Type w} {L : LESignature F G}
    (φ ψ : Formula L AtProp) {Y : SuccStruct L AtProp} :
    (t : Side) → StructPos Y t → Struct L AtProp t → List (List (Sequent L AtProp))
  | s, pos, .fml _ θ => match s, pos, θ with
    | .prec, p, .inf A B =>
      [[⟨.fml .prec (.inf φ ψ), p.replace (.fml .prec A)⟩],
       [⟨.fml .prec (.inf φ ψ), p.replace (.fml .prec B)⟩]]
    | .succ, q, .sup C D =>
      [[⟨.fml .prec (.inf φ ψ), q.replace (.fml .succ C)⟩],
       [⟨.fml .prec (.inf φ ψ), q.replace (.fml .succ D)⟩]]
    | _, _, _ => []
  | _, _, .unit _ | _, _, .hatF _ _ | _, _, .checkG _ _
  | _, _, .sharpF _ _ _ _ | _, _, .flatG _ _ _ _ => []

/-- Branch extensions for the contrapositive $\wedge_L$ tableau rule on $\varphi \wedge \psi \vdash
Y$. -/
@[expose] def infLExtensions {F : Type u} {G : Type v} {AtProp : Type w} {L : LESignature F G}
    (φ ψ : Formula L AtProp) (Y : SuccStruct L AtProp) : List (List (Sequent L AtProp)) :=
  [[⟨.fml .prec φ, Y⟩], [⟨.fml .prec ψ, Y⟩]] ++
    Y.allPos.flatMap fun ⟨t, pos⟩ ↦ infLPosExts φ ψ t pos pos.substruct

/-- Position-level branch extensions for the contrapositive $\vee_R$ tableau rule. -/
@[expose] def supRPosExts {F : Type u} {G : Type v} {AtProp : Type w} {L : LESignature F G}
    {X : PrecStruct L AtProp} (φ ψ : Formula L AtProp) :
    (t : Side) → StructPos X t → Struct L AtProp t → List (List (Sequent L AtProp))
  | s, pos, .fml _ θ => match s, pos, θ with
    | .prec, p, .inf A B =>
      [[⟨p.replace (.fml .prec A), .fml .succ (.sup φ ψ)⟩],
       [⟨p.replace (.fml .prec B), .fml .succ (.sup φ ψ)⟩]]
    | .succ, q, .sup C D =>
      [[⟨q.replace (.fml .succ C), .fml .succ (.sup φ ψ)⟩],
       [⟨q.replace (.fml .succ D), .fml .succ (.sup φ ψ)⟩]]
    | _, _, _ => []
  | _, _, .unit _ | _, _, .hatF _ _ | _, _, .checkG _ _
  | _, _, .sharpF _ _ _ _ | _, _, .flatG _ _ _ _ => []

/-- Branch extensions for the contrapositive $\vee_R$ tableau rule on $X \vdash \varphi \vee \psi$.
-/
@[expose] def supRExtensions {F : Type u} {G : Type v} {AtProp : Type w} {L : LESignature F G}
    (X : PrecStruct L AtProp) (φ ψ : Formula L AtProp) : List (List (Sequent L AtProp)) :=
  [[⟨X, .fml .succ φ⟩], [⟨X, .fml .succ ψ⟩]] ++
    X.allPos.flatMap fun ⟨t, pos⟩ ↦ supRPosExts φ ψ t pos pos.substruct

section ExtensionAPI
variable {F : Type u} {G : Type v} {AtProp : Type w} {L : LESignature F G}

theorem mem_infLExtensions_left (φ ψ : Formula L AtProp) (Y : SuccStruct L AtProp) :
    [⟨.fml .prec φ, Y⟩] ∈ infLExtensions φ ψ Y := by simp [infLExtensions]
theorem mem_infLExtensions_right (φ ψ : Formula L AtProp) (Y : SuccStruct L AtProp) :
    [⟨.fml .prec ψ, Y⟩] ∈ infLExtensions φ ψ Y := by simp [infLExtensions]

theorem mem_infLExtensions_prec (φ ψ : Formula L AtProp) {Y : SuccStruct L AtProp}
    (p : StructPos Y .prec) {A B : Formula L AtProp} (hsub : p.substruct = .fml .prec (.inf A B)) :
    [⟨.fml .prec (.inf φ ψ), p.replace (.fml .prec A)⟩] ∈ infLExtensions φ ψ Y ∧
      [⟨.fml .prec (.inf φ ψ), p.replace (.fml .prec B)⟩] ∈ infLExtensions φ ψ Y := by
  constructor <;> refine List.mem_append_right _
    (List.mem_flatMap.mpr ⟨⟨.prec, p⟩, Struct.mem_allPos p, ?_⟩) <;> simp [hsub, infLPosExts]

theorem mem_infLExtensions_succ (φ ψ : Formula L AtProp) {Y : SuccStruct L AtProp}
    (q : StructPos Y .succ) {C D : Formula L AtProp} (hsub : q.substruct = .fml .succ (.sup C D)) :
    [⟨.fml .prec (.inf φ ψ), q.replace (.fml .succ C)⟩] ∈ infLExtensions φ ψ Y ∧
      [⟨.fml .prec (.inf φ ψ), q.replace (.fml .succ D)⟩] ∈ infLExtensions φ ψ Y := by
  constructor <;> refine List.mem_append_right _
    (List.mem_flatMap.mpr ⟨⟨.succ, q⟩, Struct.mem_allPos q, ?_⟩) <;> simp [hsub, infLPosExts]

/-- Exact characterization of the singleton extensions in `infLExtensions φ ψ Y`. -/
theorem of_mem_infLExtensions {φ ψ : Formula L AtProp} {Y : SuccStruct L AtProp}
    {ext : List (Sequent L AtProp)} (hext : ext ∈ infLExtensions φ ψ Y) :
    ext = [⟨.fml .prec φ, Y⟩] ∨ ext = [⟨.fml .prec ψ, Y⟩] ∨
      (∃ (p : StructPos Y .prec) (A B : Formula L AtProp), p.substruct = .fml .prec (.inf A B) ∧
        (ext = [⟨.fml .prec (.inf φ ψ), p.replace (.fml .prec A)⟩] ∨
         ext = [⟨.fml .prec (.inf φ ψ), p.replace (.fml .prec B)⟩])) ∨
      (∃ (q : StructPos Y .succ) (C D : Formula L AtProp), q.substruct = .fml .succ (.sup C D) ∧
        (ext = [⟨.fml .prec (.inf φ ψ), q.replace (.fml .succ C)⟩] ∨
         ext = [⟨.fml .prec (.inf φ ψ), q.replace (.fml .succ D)⟩])) := by
  simp only [infLExtensions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap] at hext
  rcases hext with (rfl | rfl) | ⟨⟨t, pos⟩, _, hpos⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · generalize hW : pos.substruct = W at hpos
    cases W with
    | fml _ θ =>
      cases t <;> cases θ <;>
        first | (simp only [infLPosExts, List.mem_cons, List.not_mem_nil, or_false] at hpos
                 exact Or.inr (Or.inr (Or.inl ⟨pos, _, _, hW, hpos⟩)))
              | (simp only [infLPosExts, List.mem_cons, List.not_mem_nil, or_false] at hpos
                 exact Or.inr (Or.inr (Or.inr ⟨pos, _, _, hW, hpos⟩)))
              | nomatch hpos
    | _ => nomatch hpos

theorem mem_supRExtensions_left (X : PrecStruct L AtProp) (φ ψ : Formula L AtProp) :
    [⟨X, .fml .succ φ⟩] ∈ supRExtensions X φ ψ := by simp [supRExtensions]
theorem mem_supRExtensions_right (X : PrecStruct L AtProp) (φ ψ : Formula L AtProp) :
    [⟨X, .fml .succ ψ⟩] ∈ supRExtensions X φ ψ := by simp [supRExtensions]

theorem mem_supRExtensions_prec {X : PrecStruct L AtProp} (φ ψ : Formula L AtProp)
    (p : StructPos X .prec) {A B : Formula L AtProp} (hsub : p.substruct = .fml .prec (.inf A B)) :
    [⟨p.replace (.fml .prec A), .fml .succ (.sup φ ψ)⟩] ∈ supRExtensions X φ ψ ∧
      [⟨p.replace (.fml .prec B), .fml .succ (.sup φ ψ)⟩] ∈ supRExtensions X φ ψ := by
  constructor <;> refine List.mem_append_right _
    (List.mem_flatMap.mpr ⟨⟨.prec, p⟩, Struct.mem_allPos p, ?_⟩) <;> simp [hsub, supRPosExts]

theorem mem_supRExtensions_succ {X : PrecStruct L AtProp} (φ ψ : Formula L AtProp)
    (q : StructPos X .succ) {C D : Formula L AtProp} (hsub : q.substruct = .fml .succ (.sup C D)) :
    [⟨q.replace (.fml .succ C), .fml .succ (.sup φ ψ)⟩] ∈ supRExtensions X φ ψ ∧
      [⟨q.replace (.fml .succ D), .fml .succ (.sup φ ψ)⟩] ∈ supRExtensions X φ ψ := by
  constructor <;> refine List.mem_append_right _
    (List.mem_flatMap.mpr ⟨⟨.succ, q⟩, Struct.mem_allPos q, ?_⟩) <;> simp [hsub, supRPosExts]

/-- Exact characterization of the singleton extensions in `supRExtensions X φ ψ`. -/
theorem of_mem_supRExtensions {X : PrecStruct L AtProp} {φ ψ : Formula L AtProp}
    {ext : List (Sequent L AtProp)} (hext : ext ∈ supRExtensions X φ ψ) :
    ext = [⟨X, .fml .succ φ⟩] ∨ ext = [⟨X, .fml .succ ψ⟩] ∨
      (∃ (p : StructPos X .prec) (A B : Formula L AtProp), p.substruct = .fml .prec (.inf A B) ∧
        (ext = [⟨p.replace (.fml .prec A), .fml .succ (.sup φ ψ)⟩] ∨
         ext = [⟨p.replace (.fml .prec B), .fml .succ (.sup φ ψ)⟩])) ∨
      (∃ (q : StructPos X .succ) (C D : Formula L AtProp), q.substruct = .fml .succ (.sup C D) ∧
        (ext = [⟨q.replace (.fml .succ C), .fml .succ (.sup φ ψ)⟩] ∨
         ext = [⟨q.replace (.fml .succ D), .fml .succ (.sup φ ψ)⟩])) := by
  simp only [supRExtensions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap] at hext
  rcases hext with (rfl | rfl) | ⟨⟨t, pos⟩, _, hpos⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · generalize hW : pos.substruct = W at hpos
    cases W with
    | fml _ θ =>
      cases t <;> cases θ <;>
        first | (simp only [supRPosExts, List.mem_cons, List.not_mem_nil, or_false] at hpos
                 exact Or.inr (Or.inr (Or.inl ⟨pos, _, _, hW, hpos⟩)))
              | (simp only [supRPosExts, List.mem_cons, List.not_mem_nil, or_false] at hpos
                 exact Or.inr (Or.inr (Or.inr ⟨pos, _, _, hW, hpos⟩)))
              | nomatch hpos
    | _ => nomatch hpos

end ExtensionAPI

/-- Contrapositive rule instances of the tableau calculus $\mathrm{T.LE}$, corresponding 1-to-1 to
the non-initial rules of $\mathrm{D.LE}^r$. -/
inductive TableauRule {F : Type u} {G : Type v} {AtProp : Type w}
    (L : LESignature F G) : Type (max u v w) where
  | display {S₁ S₂ : Sequent L AtProp} (hs : DisplayStep S₁ S₂)
  | hatFBot (f : F)
      (args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec))
      (hArgs : ∀ k, (args k).NoResiduals)
  | topCheckG (g : G)
      (args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ))
      (hArgs : ∀ k, (args k).NoResiduals)
  | hatFVar (f : F)
      (args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)) (p : AtProp)
      (hArgs : ∀ k, (args k).NoResiduals)
  | varCheckG (p : AtProp) (g : G)
      (args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ))
      (hArgs : ∀ k, (args k).NoResiduals)
  | hatFCheckG (f : F)
      (argsF : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)) (g : G)
      (argsG : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ))
      (hArgsF : ∀ k, (argsF k).NoResiduals) (hArgsG : ∀ k, (argsG k).NoResiduals)
  | opFL (f : F) (φs : Fin (L.arityF f) → Formula L AtProp) {Y : SuccStruct L AtProp}
  | opGR {X : PrecStruct L AtProp} (g : G) (φs : Fin (L.arityG g) → Formula L AtProp)
  | opFR (f : F) (args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec))
      (φs : Fin (L.arityF f) → Formula L AtProp) (hArgs : ∀ k, (args k).NoResiduals)
  | opGL (g : G) (φs : Fin (L.arityG g) → Formula L AtProp)
      (args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ))
      (hArgs : ∀ k, (args k).NoResiduals)
  | opFRNe (f₁ f₂ : F) (hne : f₁ ≠ f₂)
      (args : (k : Fin (L.arityF f₁)) → Struct L AtProp (Side.act (L.epsF f₁ k) .prec))
      (φs : Fin (L.arityF f₂) → Formula L AtProp) (hArgs : ∀ k, (args k).NoResiduals)
  | opGLNe (g₁ g₂ : G) (hne : g₁ ≠ g₂) (φs : Fin (L.arityG g₁) → Formula L AtProp)
      (args : (k : Fin (L.arityG g₂)) → Struct L AtProp (Side.act (L.epsG g₂ k) .succ))
      (hArgs : ∀ k, (args k).NoResiduals)
  | topL {Y : SuccStruct L AtProp}
  | botR {X : PrecStruct L AtProp}
  | infR {X : PrecStruct L AtProp} (φ ψ : Formula L AtProp)
  | supL (φ ψ : Formula L AtProp) {Y : SuccStruct L AtProp}
  | infL (φ ψ : Formula L AtProp) {Y : SuccStruct L AtProp} (hY : Y.IsReducedNonBranching)
  | supR {X : PrecStruct L AtProp} (φ ψ : Formula L AtProp) (hX : X.IsReducedNonBranching)

/-- Premise sequent triggered by a `TableauRule` instance. -/
@[expose] def TableauRule.premise {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} : TableauRule (AtProp := AtProp) L → Sequent L AtProp
  | @display _ _ _ _ S₁ _ _ => S₁
  | .hatFBot f args _ => ⟨.hatF f args, .unit .succ⟩
  | .topCheckG g args _ => ⟨.unit .prec, .checkG g args⟩
  | .hatFVar f args p _ => ⟨.hatF f args, .fml .succ (.var p)⟩
  | .varCheckG p g args _ => ⟨.fml .prec (.var p), .checkG g args⟩
  | .hatFCheckG f argsF g argsG _ _ => ⟨.hatF f argsF, .checkG g argsG⟩
  | @opFL _ _ _ _ f φs Y => ⟨.fml .prec (.opF f φs), Y⟩
  | @opGR _ _ _ _ X g φs => ⟨X, .fml .succ (.opG g φs)⟩
  | .opFR f args φs _ => ⟨.hatF f args, .fml .succ (.opF f φs)⟩
  | .opGL g φs args _ => ⟨.fml .prec (.opG g φs), .checkG g args⟩
  | .opFRNe f₁ f₂ _ args φs _ => ⟨.hatF f₁ args, .fml .succ (.opF f₂ φs)⟩
  | .opGLNe g₁ g₂ _ φs args _ => ⟨.fml .prec (.opG g₁ φs), .checkG g₂ args⟩
  | @topL _ _ _ _ Y => ⟨.fml .prec .top, Y⟩
  | @botR _ _ _ _ X => ⟨X, .fml .succ .bot⟩
  | @infR _ _ _ _ X φ ψ => ⟨X, .fml .succ (.inf φ ψ)⟩
  | @supL _ _ _ _ φ ψ Y => ⟨.fml .prec (.sup φ ψ), Y⟩
  | @infL _ _ _ _ φ ψ Y _ => ⟨.fml .prec (.inf φ ψ), Y⟩
  | @supR _ _ _ _ X φ ψ _ => ⟨X, .fml .succ (.sup φ ψ)⟩

/-- Disjunctive list of child branch-extension lists produced by a `TableauRule` instance. -/
@[expose] def TableauRule.extensions {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} : TableauRule (AtProp := AtProp) L → List (List (Sequent L AtProp))
  | @display _ _ _ _ _ S₂ _ => [[S₂]]
  | .hatFBot f args _ | .hatFVar f args _ _ | .opFRNe f _ _ args _ _ =>
    List.ofFn fun k ↦ [Sequent.ofPol (L.epsF f k) (args k) (unitCheckBotPol (L.epsF f k))]
  | .topCheckG g args _ | .varCheckG _ g args _ | .opGLNe _ g _ _ args _ =>
    List.ofFn fun k ↦ [Sequent.ofPol (L.epsG g k) (unitHatTopPol (L.epsG g k)) (args k)]
  | .hatFCheckG f argsF g argsG _ _ =>
    (List.ofFn fun k ↦ [Sequent.ofPol (L.epsF f k) (argsF k) (unitCheckBotPol (L.epsF f k))]) ++
      (List.ofFn fun k ↦ [Sequent.ofPol (L.epsG g k) (unitHatTopPol (L.epsG g k)) (argsG k)])
  | @opFL _ _ _ _ f φs Y => [[⟨.hatF f (fun k ↦ .fml (Side.act (L.epsF f k) .prec) (φs k)), Y⟩]]
  | @opGR _ _ _ _ X g φs => [[⟨X, .checkG g (fun k ↦ .fml (Side.act (L.epsG g k) .succ) (φs k))⟩]]
  | .opFR f args φs _ =>
    (List.ofFn fun k ↦ [Sequent.ofPol (L.epsF f k) (args k) (unitCheckBotPol (L.epsF f k))]) ++
      [List.ofFn fun k ↦
        Sequent.ofPol (L.epsF f k) (args k) (.fml (Side.act (L.epsF f k) .succ) (φs k))]
  | .opGL g φs args _ =>
    [List.ofFn fun k ↦
        Sequent.ofPol (L.epsG g k) (.fml (Side.act (L.epsG g k) .prec) (φs k)) (args k)] ++
      (List.ofFn fun k ↦ [Sequent.ofPol (L.epsG g k) (unitHatTopPol (L.epsG g k)) (args k)])
  | @topL _ _ _ _ Y => [[⟨.unit .prec, Y⟩]]
  | @botR _ _ _ _ X => [[⟨X, .unit .succ⟩]]
  | @infR _ _ _ _ X φ ψ => [[⟨X, .fml .succ φ⟩, ⟨X, .fml .succ ψ⟩]]
  | @supL _ _ _ _ φ ψ Y => [[⟨.fml .prec φ, Y⟩, ⟨.fml .prec ψ, Y⟩]]
  | @infL _ _ _ _ φ ψ Y _ => infLExtensions φ ψ Y
  | @supR _ _ _ _ X φ ψ _ => supRExtensions X φ ψ

/-- Non-redundant applicability of a tableau rule `r` on a cumulative branch `B`: `r.premise ∈ B`
and every child extension adds at least one sequent not yet on `B` (preventing display cycles). -/
@[expose] def TableauRule.ApplicableOn {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} (B : List (Sequent L AtProp))
    (r : TableauRule (AtProp := AtProp) L) : Prop :=
  r.premise ∈ B ∧ ∀ ext ∈ r.extensions, ∃ S' ∈ ext, S' ∉ B

/-! ### Branches, cumulative tableau trees, and open/closed predicates -/

/-- A branch `B` is terminated (saturated) if no tableau rule is non-redundantly applicable on `B`.
-/
@[expose] def IsTerminatedBranch {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} (B : List (Sequent L AtProp)) : Prop :=
  ∀ r : TableauRule L, ¬ r.ApplicableOn B

/-- A branch `B` is open (refuting) if it contains at least one tableau clash sequent. -/
@[expose] def IsOpenBranch {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} (B : List (Sequent L AtProp)) : Prop :=
  ∃ S ∈ B, S.IsTableauClash

/-- A branch `B` is closed if it is terminated and contains no tableau clash. -/
@[expose] def IsClosedBranch {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} (B : List (Sequent L AtProp)) : Prop :=
  IsTerminatedBranch B ∧ ¬ IsOpenBranch B

/-- Cumulative-branch tableau tree in $\mathrm{T.LE}$ starting from branch `B`. -/
inductive TableauTree {F : Type u} {G : Type v} {AtProp : Type w}
    (L : LESignature F G) : List (Sequent L AtProp) → Type (max u v w) where
  | leaf (B : List (Sequent L AtProp)) : TableauTree L B
  | step {B : List (Sequent L AtProp)} (r : TableauRule L) (hApp : r.ApplicableOn B)
      (children : (ext : List (Sequent L AtProp)) → ext ∈ r.extensions →
        TableauTree L (ext ++ B)) : TableauTree L B

/-- Collects all leaf branches of a cumulative `TableauTree`. -/
@[expose] def TableauTree.leafBranches {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} :
    ∀ {B : List (Sequent L AtProp)}, TableauTree L B → List (List (Sequent L AtProp))
  | _, .leaf B => [B]
  | _, .step r _ children =>
    r.extensions.attach.flatMap fun ⟨ext, hext⟩ ↦ (children ext hext).leafBranches

/-- Every sequent on the root branch `B` belongs to every leaf branch of `T`. -/
theorem TableauTree.subset_of_mem_leafBranches {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} :
    ∀ {B : List (Sequent L AtProp)} (T : TableauTree L B) {B' : List (Sequent L AtProp)},
      B' ∈ T.leafBranches → ∀ S ∈ B, S ∈ B'
  | _, .leaf _, _, hB', S, hS => by
    simp only [leafBranches, List.mem_singleton] at hB'; exact hB' ▸ hS
  | _, .step r _ children, _, hB', S, hS => by
    simp only [leafBranches, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hB'
    obtain ⟨ext, hext, hmem⟩ := hB'
    exact (children ext hext).subset_of_mem_leafBranches hmem S (List.mem_append_right _ hS)

/-- A `TableauTree` is terminated if all of its leaf branches are terminated. -/
@[expose] def TableauTree.IsTerminated {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} {B : List (Sequent L AtProp)} (T : TableauTree L B) : Prop :=
  ∀ B' ∈ T.leafBranches, IsTerminatedBranch B'

/-- A `TableauTree` is closed if it is terminated and has at least one closed leaf branch. -/
@[expose] def TableauTree.IsClosed {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} {B : List (Sequent L AtProp)} (T : TableauTree L B) : Prop :=
  T.IsTerminated ∧ ∃ B' ∈ T.leafBranches, IsClosedBranch B'

/-- A `TableauTree` is open if it is terminated and all of its leaf branches are open. -/
@[expose] def TableauTree.IsOpen {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} {B : List (Sequent L AtProp)} (T : TableauTree L B) : Prop :=
  T.IsTerminated ∧ ∀ B' ∈ T.leafBranches, IsOpenBranch B'

/-- A sequent `S` has a closed tableau in $\mathrm{T.LE}$ if there exists a closed tableau tree
rooted at `[S]`. -/
@[expose] def Sequent.HasClosedTableau {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} (S : Sequent L AtProp) : Prop :=
  ∃ T : TableauTree L [S], T.IsClosed

/-! ### Finite reachability envelope and unconditional termination of $\mathrm{T.LE}$ -/

/-- Set of subformulas of a formula `φ` (including `φ` itself). -/
@[expose] def Formula.subformulas {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} : Formula L AtProp → Set (Formula L AtProp)
  | .var p => {.var p} | .bot => {.bot} | .top => {.top}
  | .inf φ ψ => {.inf φ ψ} ∪ φ.subformulas ∪ ψ.subformulas
  | .sup φ ψ => {.sup φ ψ} ∪ φ.subformulas ∪ ψ.subformulas
  | .opF f args => {.opF f args} ∪ ⋃ k, (args k).subformulas
  | .opG g args => {.opG g args} ∪ ⋃ k, (args k).subformulas

/-- Set of $\mathcal{F}$-connective symbols occurring in a formula. -/
@[expose] def Formula.fSyms {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} : Formula L AtProp → Set F
  | .var _ | .bot | .top => ∅
  | .inf φ ψ | .sup φ ψ => φ.fSyms ∪ ψ.fSyms
  | .opF f args => {f} ∪ ⋃ k, (args k).fSyms
  | .opG _ args => ⋃ k, (args k).fSyms

/-- Set of $\mathcal{G}$-connective symbols occurring in a formula. -/
@[expose] def Formula.gSyms {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} : Formula L AtProp → Set G
  | .var _ | .bot | .top => ∅
  | .inf φ ψ | .sup φ ψ => φ.gSyms ∪ ψ.gSyms
  | .opF _ args => ⋃ k, (args k).gSyms
  | .opG g args => {g} ∪ ⋃ k, (args k).gSyms

/-- Set of formula leaves occurring in a display structure. -/
@[expose] def Struct.fmlLeaves {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} : ∀ {s : Side}, Struct L AtProp s → Set (Formula L AtProp)
  | _, .fml _ φ => {φ} | _, .unit _ => ∅
  | _, .hatF _ args | _, .checkG _ args => ⋃ k, (args k).fmlLeaves
  | _, .sharpF _ i pas act => act.fmlLeaves ∪ ⋃ (k) (hk : k ≠ i), (pas k hk).fmlLeaves
  | _, .flatG _ j pas act => act.fmlLeaves ∪ ⋃ (k) (hk : k ≠ j), (pas k hk).fmlLeaves

/-- Set of subformulas of all formula leaves occurring in a display structure. -/
@[expose] def Struct.subformulas {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} {s : Side} (U : Struct L AtProp s) : Set (Formula L AtProp) :=
  ⋃ φ ∈ U.fmlLeaves, φ.subformulas

/-- Set of $\mathcal{F}$-symbols occurring structurally or inside formula leaves of `U`. -/
@[expose] def Struct.fSyms {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} : ∀ {s : Side}, Struct L AtProp s → Set F
  | _, .fml _ φ => φ.fSyms | _, .unit _ => ∅
  | _, .hatF f args => {f} ∪ ⋃ k, (args k).fSyms | _, .checkG _ args => ⋃ k, (args k).fSyms
  | _, .sharpF f i pas act => {f} ∪ act.fSyms ∪ ⋃ (k) (hk : k ≠ i), (pas k hk).fSyms
  | _, .flatG _ j pas act => act.fSyms ∪ ⋃ (k) (hk : k ≠ j), (pas k hk).fSyms

/-- Set of $\mathcal{G}$-symbols occurring structurally or inside formula leaves of `U`. -/
@[expose] def Struct.gSyms {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} : ∀ {s : Side}, Struct L AtProp s → Set G
  | _, .fml _ φ => φ.gSyms | _, .unit _ => ∅
  | _, .hatF _ args => ⋃ k, (args k).gSyms | _, .checkG g args => {g} ∪ ⋃ k, (args k).gSyms
  | _, .sharpF _ i pas act => act.gSyms ∪ ⋃ (k) (hk : k ≠ i), (pas k hk).gSyms
  | _, .flatG g j pas act => {g} ∪ act.gSyms ∪ ⋃ (k) (hk : k ≠ j), (pas k hk).gSyms

/-- Formula leaves occurring on either side of a sequent. -/
@[expose] def Sequent.fmlLeaves {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} (S : Sequent L AtProp) : Set (Formula L AtProp) :=
  S.lhs.fmlLeaves ∪ S.rhs.fmlLeaves
/-- Subformulas occurring on either side of a sequent. -/
@[expose] def Sequent.subformulas {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} (S : Sequent L AtProp) : Set (Formula L AtProp) :=
  S.lhs.subformulas ∪ S.rhs.subformulas
/-- $\mathcal{F}$-symbols occurring in a sequent. -/
@[expose] def Sequent.fSyms {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} (S : Sequent L AtProp) : Set F := S.lhs.fSyms ∪ S.rhs.fSyms
/-- $\mathcal{G}$-symbols occurring in a sequent. -/
@[expose] def Sequent.gSyms {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} (S : Sequent L AtProp) : Set G := S.lhs.gSyms ∪ S.rhs.gSyms

/-- Finite complexity-and-symbol envelope of sequents reachable from `S₀` under $\mathrm{T.LE}$. -/
@[expose] def ReachableBound {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} (S₀ : Sequent L AtProp) : Set (Sequent L AtProp) :=
  { S | S.complexity ≤ S₀.complexity ∧ S.fSyms ⊆ S₀.fSyms ∧
    S.gSyms ⊆ S₀.gSyms ∧ S.fmlLeaves ⊆ S₀.subformulas }

section Termination
variable {F : Type u} {G : Type v} {AtProp : Type w} {L : LESignature F G}

theorem Formula.self_mem_subformulas (φ : Formula L AtProp) : φ ∈ φ.subformulas := by
  cases φ <;> simp [Formula.subformulas]

theorem Formula.subformulas_subset_of_mem {φ ψ : Formula L AtProp} (h : ψ ∈ φ.subformulas) :
    ψ.subformulas ⊆ φ.subformulas := by
  induction φ with
  | var _ | bot | top => simp only [subformulas, Set.mem_singleton_iff] at h; exact h ▸ subset_rfl
  | inf A B ihA ihB | sup A B ihA ihB =>
    rcases h with (h1 | hA) | hB
    · exact (Set.mem_singleton_iff.mp h1) ▸ subset_rfl
    · exact (ihA hA).trans (Set.subset_union_right.trans Set.subset_union_left)
    · exact (ihB hB).trans Set.subset_union_right
  | opF _ args ih | opG _ args ih =>
    rcases h with h1 | hU
    · exact (Set.mem_singleton_iff.mp h1) ▸ subset_rfl
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hU
      exact (ih k hk).trans
        ((Set.subset_iUnion (fun m ↦ (args m).subformulas) k).trans Set.subset_union_right)

theorem Formula.finite_subformulas (φ : Formula L AtProp) : φ.subformulas.Finite := by
  induction φ with
  | var _ | bot | top => exact Set.finite_singleton _
  | inf _ _ ih₁ ih₂ | sup _ _ ih₁ ih₂ => exact ((Set.finite_singleton _).union ih₁).union ih₂
  | opF _ _ ih | opG _ _ ih => exact (Set.finite_singleton _).union (Set.finite_iUnion ih)

theorem Formula.finite_fSyms (φ : Formula L AtProp) : φ.fSyms.Finite := by
  induction φ with
  | var _ | bot | top => exact Set.finite_empty
  | inf _ _ ih₁ ih₂ | sup _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | opF _ _ ih => exact (Set.finite_singleton _).union (Set.finite_iUnion ih)
  | opG _ _ ih => exact Set.finite_iUnion ih

theorem Formula.finite_gSyms (φ : Formula L AtProp) : φ.gSyms.Finite := by
  induction φ with
  | var _ | bot | top => exact Set.finite_empty
  | inf _ _ ih₁ ih₂ | sup _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | opF _ _ ih => exact Set.finite_iUnion ih
  | opG _ _ ih => exact (Set.finite_singleton _).union (Set.finite_iUnion ih)

theorem Struct.finite_fmlLeaves {s : Side} (U : Struct L AtProp s) : U.fmlLeaves.Finite := by
  induction U with
  | fml _ _ => exact Set.finite_singleton _ | unit _ => exact Set.finite_empty
  | hatF _ _ ih | checkG _ _ ih => exact Set.finite_iUnion ih
  | sharpF _ _ _ _ ihp iha | flatG _ _ _ _ ihp iha =>
    exact iha.union (Set.finite_iUnion fun k ↦ Set.finite_iUnion fun hk ↦ ihp k hk)

theorem Struct.finite_subformulas {s : Side} (U : Struct L AtProp s) : U.subformulas.Finite :=
  U.finite_fmlLeaves.biUnion fun φ _ ↦ φ.finite_subformulas

theorem Struct.finite_fSyms {s : Side} (U : Struct L AtProp s) : U.fSyms.Finite := by
  induction U with
  | fml _ φ => exact φ.finite_fSyms | unit _ => exact Set.finite_empty
  | hatF _ _ ih => exact (Set.finite_singleton _).union (Set.finite_iUnion ih)
  | checkG _ _ ih => exact Set.finite_iUnion ih
  | sharpF _ _ _ _ ihp iha =>
    exact ((Set.finite_singleton _).union iha).union
      (Set.finite_iUnion fun k ↦ Set.finite_iUnion fun hk ↦ ihp k hk)
  | flatG _ _ _ _ ihp iha =>
    exact iha.union (Set.finite_iUnion fun k ↦ Set.finite_iUnion fun hk ↦ ihp k hk)

theorem Struct.finite_gSyms {s : Side} (U : Struct L AtProp s) : U.gSyms.Finite := by
  induction U with
  | fml _ φ => exact φ.finite_gSyms | unit _ => exact Set.finite_empty
  | hatF _ _ ih => exact Set.finite_iUnion ih
  | checkG _ _ ih => exact (Set.finite_singleton _).union (Set.finite_iUnion ih)
  | sharpF _ _ _ _ ihp iha =>
    exact iha.union (Set.finite_iUnion fun k ↦ Set.finite_iUnion fun hk ↦ ihp k hk)
  | flatG _ _ _ _ ihp iha =>
    exact ((Set.finite_singleton _).union iha).union
      (Set.finite_iUnion fun k ↦ Set.finite_iUnion fun hk ↦ ihp k hk)

theorem Sequent.finite_fmlLeaves (S : Sequent L AtProp) : S.fmlLeaves.Finite :=
  S.lhs.finite_fmlLeaves.union S.rhs.finite_fmlLeaves
theorem Sequent.finite_subformulas (S : Sequent L AtProp) : S.subformulas.Finite :=
  S.lhs.finite_subformulas.union S.rhs.finite_subformulas
theorem Sequent.finite_fSyms (S : Sequent L AtProp) : S.fSyms.Finite :=
  S.lhs.finite_fSyms.union S.rhs.finite_fSyms
theorem Sequent.finite_gSyms (S : Sequent L AtProp) : S.gSyms.Finite :=
  S.lhs.finite_gSyms.union S.rhs.finite_gSyms

private def BoundedStruct (fs : Set F) (gs : Set G) (φs : Set (Formula L AtProp))
    (K : ℕ) (s : Side) : Set (Struct L AtProp s) :=
  { U | U.complexity ≤ K ∧ U.fSyms ⊆ fs ∧ U.gSyms ⊆ gs ∧ U.fmlLeaves ⊆ φs }

private theorem fin_coord_le {n : ℕ} (w : Fin n → ℕ) (k : Fin n) : w k ≤ ∑ m, w m := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; omega

/-- Finiteness of display structures of complexity `≤ K` over finite symbol and formula-leaf sets.
-/
theorem Struct.finite_bounded {fs : Set F} {gs : Set G} {φs : Set (Formula L AtProp)}
    (hfs : fs.Finite) (hgs : gs.Finite) (hφs : φs.Finite) (K : ℕ) :
    ∀ s : Side, { U : Struct L AtProp s |
      U.complexity ≤ K ∧ U.fSyms ⊆ fs ∧ U.gSyms ⊆ gs ∧ U.fmlLeaves ⊆ φs }.Finite := by
  change ∀ s, (BoundedStruct fs gs φs K s).Finite
  induction K with
  | zero =>
    exact fun s ↦ (Set.finite_singleton (Struct.unit s)).subset fun U hU ↦
      (Struct.complexity_eq_zero_iff U).mp (Nat.eq_zero_of_le_zero hU.1)
  | succ K ih =>
    intro s
    have hUnit : ∀ t, Struct.unit t ∈ BoundedStruct fs gs φs K t :=
      fun _ ↦ ⟨Nat.zero_le _, Set.empty_subset _, Set.empty_subset _, Set.empty_subset _⟩
    let sHatF : Set (Struct L AtProp s) := ⋃ (hs : Side.prec = s), ⋃ f ∈ fs,
      (fun args ↦ hs ▸ Struct.hatF f args) ''
        { args | ∀ k, args k ∈ BoundedStruct fs gs φs K (Side.act (L.epsF f k) .prec) }
    let sCheckG : Set (Struct L AtProp s) := ⋃ (hs : Side.succ = s), ⋃ g ∈ gs,
      (fun args ↦ hs ▸ Struct.checkG g args) ''
        { args | ∀ k, args k ∈ BoundedStruct fs gs φs K (Side.act (L.epsG g k) .succ) }
    let sSharpF : Set (Struct L AtProp s) :=
      ⋃ f ∈ fs, ⋃ (i : Fin (L.arityF f)), ⋃ (hs : Side.act (L.epsF f i) .succ = s),
        (fun p : Struct L AtProp .succ ×
            ((k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)) ↦
          hs ▸ Struct.sharpF f i (fun k _ ↦ p.2 k) p.1) ''
          (BoundedStruct fs gs φs K .succ ×ˢ
            { args | ∀ k, args k ∈ BoundedStruct fs gs φs K (Side.act (L.epsF f k) .prec) })
    let sFlatG : Set (Struct L AtProp s) :=
      ⋃ g ∈ gs, ⋃ (j : Fin (L.arityG g)), ⋃ (hs : Side.act (L.epsG g j) .prec = s),
        (fun p : Struct L AtProp .prec ×
            ((k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)) ↦
          hs ▸ Struct.flatG g j (fun k _ ↦ p.2 k) p.1) ''
          (BoundedStruct fs gs φs K .prec ×ˢ
            { args | ∀ k, args k ∈ BoundedStruct fs gs φs K (Side.act (L.epsG g k) .succ) })
    have hFin : ({Struct.unit s} ∪ .fml s '' φs ∪ sHatF ∪ sCheckG ∪ sSharpF ∪ sFlatG).Finite :=
      (((((Set.finite_singleton _).union (hφs.image _)).union
        (Set.finite_iUnion fun _ ↦ hfs.biUnion fun f _ ↦
          (Set.Finite.pi' fun k ↦ ih _).image _)).union
        (Set.finite_iUnion fun _ ↦ hgs.biUnion fun g _ ↦
          (Set.Finite.pi' fun k ↦ ih _).image _)).union
        (hfs.biUnion fun f _ ↦ Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦
          ((ih .succ).prod (Set.Finite.pi' fun k ↦ ih _)).image _)).union
        (hgs.biUnion fun g _ ↦ Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦
          ((ih .prec).prod (Set.Finite.pi' fun k ↦ ih _)).image _)
    refine hFin.subset fun U ⟨hCmp, hF, hG, hL⟩ ↦ ?_
    cases U with
    | unit _ => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl))))
    | fml _ φ => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨φ, hL (Set.mem_singleton φ), rfl⟩))))
    | hatF f args =>
      have hf := hF (Set.mem_union_left _ (Set.mem_singleton f))
      refine Or.inl (Or.inl (Or.inl (Or.inr
        (Set.mem_iUnion.mpr ⟨rfl, Set.mem_biUnion hf ⟨args, fun k ↦ ?_, rfl⟩⟩))))
      have hle := fin_coord_le (fun m ↦ (args m).complexity) k
      simp only [Struct.complexity_hatF] at hCmp
      exact ⟨by omega, (Set.subset_iUnion _ k).trans (Set.subset_union_right.trans hF),
        (Set.subset_iUnion _ k).trans hG, (Set.subset_iUnion _ k).trans hL⟩
    | checkG g args =>
      have hg := hG (Set.mem_union_left _ (Set.mem_singleton g))
      refine Or.inl (Or.inl (Or.inr
        (Set.mem_iUnion.mpr ⟨rfl, Set.mem_biUnion hg ⟨args, fun k ↦ ?_, rfl⟩⟩)))
      have hle := fin_coord_le (fun m ↦ (args m).complexity) k
      simp only [Struct.complexity_checkG] at hCmp
      exact ⟨by omega, (Set.subset_iUnion _ k).trans hF,
        (Set.subset_iUnion _ k).trans (Set.subset_union_right.trans hG),
        (Set.subset_iUnion _ k).trans hL⟩
    | sharpF f i pas act =>
      refine Or.inl (Or.inr (Set.mem_biUnion
        (hF (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_singleton f))))
        (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨rfl, ⟨(act, plugF i pas (.unit _)),
          ⟨?_, fun k ↦ ?_⟩, congrArg (Struct.sharpF f i · act) (plugF_restrict i pas _)⟩⟩⟩)))
      · dsimp only; simp only [Struct.complexity_sharpF] at hCmp
        exact ⟨by omega, (Set.subset_union_right.trans Set.subset_union_left).trans hF,
          Set.subset_union_left.trans hG, Set.subset_union_left.trans hL⟩
      · dsimp only; by_cases hk : k = i
        · subst hk; simpa using hUnit _
        · rw [plugF_ne _ _ _ _ hk]
          have hle := fin_coord_le (fun m ↦ if h : m = i then 0 else (pas m h).complexity) k
          simp only [Struct.complexity_sharpF, hk, ↓reduceDIte] at hCmp hle
          exact ⟨by omega, fun x hx ↦ hF (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hk, hx⟩)),
            fun x hx ↦ hG (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hk, hx⟩)),
            fun x hx ↦ hL (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hk, hx⟩))⟩
    | flatG g j pas act =>
      refine Or.inr (Set.mem_biUnion
        (hG (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_singleton g))))
        (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨rfl, ⟨(act, plugG j pas (.unit _)),
          ⟨?_, fun k ↦ ?_⟩, congrArg (Struct.flatG g j · act) (plugG_restrict j pas _)⟩⟩⟩))
      · dsimp only; simp only [Struct.complexity_flatG] at hCmp
        exact ⟨by omega, Set.subset_union_left.trans hF,
          (Set.subset_union_right.trans Set.subset_union_left).trans hG,
          Set.subset_union_left.trans hL⟩
      · dsimp only; by_cases hk : k = j
        · subst hk; simpa using hUnit _
        · rw [plugG_ne _ _ _ _ hk]
          have hle := fin_coord_le (fun m ↦ if h : m = j then 0 else (pas m h).complexity) k
          simp only [Struct.complexity_flatG, hk, ↓reduceDIte] at hCmp hle
          exact ⟨by omega, fun x hx ↦ hF (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hk, hx⟩)),
            fun x hx ↦ hG (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hk, hx⟩)),
            fun x hx ↦ hL (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hk, hx⟩))⟩

/-- The reachability envelope `ReachableBound S₀` is finite for every sequent `S₀`. -/
theorem Sequent.finite_reachableBound (S₀ : Sequent L AtProp) : (ReachableBound S₀).Finite := by
  have hL := Struct.finite_bounded S₀.finite_fSyms S₀.finite_gSyms S₀.finite_subformulas
    S₀.complexity .prec
  have hR := Struct.finite_bounded S₀.finite_fSyms S₀.finite_gSyms S₀.finite_subformulas
    S₀.complexity .succ
  refine ((hL.prod hR).image fun p ↦ (⟨p.1, p.2⟩ : Sequent L AtProp)).subset ?_
  rintro ⟨X, Y⟩ ⟨hCmp, hF, hG, hLeaves⟩; simp only [Sequent.complexity_mk] at hCmp
  exact ⟨(X, Y), ⟨⟨by dsimp; omega, Set.subset_union_left.trans hF, Set.subset_union_left.trans hG,
      Set.subset_union_left.trans hLeaves⟩,
    ⟨by dsimp; omega, Set.subset_union_right.trans hF, Set.subset_union_right.trans hG,
      Set.subset_union_right.trans hLeaves⟩⟩, rfl⟩

/-- Every sequent belongs to its own reachability envelope. -/
theorem Sequent.self_mem_reachableBound (S₀ : Sequent L AtProp) : S₀ ∈ ReachableBound S₀ :=
  ⟨le_rfl, subset_rfl, subset_rfl, fun φ h ↦ h.elim
    (fun hL ↦ Set.mem_union_left _ (Set.mem_biUnion hL φ.self_mem_subformulas))
    (fun hR ↦ Set.mem_union_right _ (Set.mem_biUnion hR φ.self_mem_subformulas))⟩

private theorem subformulas_closed (S₀ : Sequent L AtProp) :
    ∀ φ ∈ S₀.subformulas, φ.subformulas ⊆ S₀.subformulas := by
  rintro φ (hL | hR)
  · obtain ⟨θ, hθ, hφθ⟩ := Set.mem_iUnion₂.mp hL
    exact (Formula.subformulas_subset_of_mem hφθ).trans
      ((Set.subset_biUnion_of_mem hθ).trans Set.subset_union_left)
  · obtain ⟨θ, hθ, hφθ⟩ := Set.mem_iUnion₂.mp hR
    exact (Formula.subformulas_subset_of_mem hφθ).trans
      ((Set.subset_biUnion_of_mem hθ).trans Set.subset_union_right)

private theorem Sequent.fSyms_ofPol (e : Polarity)
    (u : Struct L AtProp (Side.act e .prec)) (v : Struct L AtProp (Side.act e .succ)) :
    (Sequent.ofPol e u v).fSyms = u.fSyms ∪ v.fSyms := by
  revert u v; cases e <;> simp [Sequent.fSyms, Set.union_comm]
private theorem Sequent.gSyms_ofPol (e : Polarity)
    (u : Struct L AtProp (Side.act e .prec)) (v : Struct L AtProp (Side.act e .succ)) :
    (Sequent.ofPol e u v).gSyms = u.gSyms ∪ v.gSyms := by
  revert u v; cases e <;> simp [Sequent.gSyms, Set.union_comm]
private theorem Sequent.fmlLeaves_ofPol (e : Polarity)
    (u : Struct L AtProp (Side.act e .prec)) (v : Struct L AtProp (Side.act e .succ)) :
    (Sequent.ofPol e u v).fmlLeaves = u.fmlLeaves ∪ v.fmlLeaves := by
  revert u v; cases e <;> simp [Sequent.fmlLeaves, Set.union_comm]

private theorem iUnion_plugF {α : Type*} {f : F} (i : Fin (L.arityF f))
    (pas : (k : Fin (L.arityF f)) → k ≠ i → Struct L AtProp (Side.act (L.epsF f k) .prec))
    (X : Struct L AtProp (Side.act (L.epsF f i) .prec)) (P : ∀ {t}, Struct L AtProp t → Set α) :
    (⋃ k, P (plugF i pas X k)) = P X ∪ ⋃ (k) (hk : k ≠ i), P (pas k hk) := by
  ext x; simp only [Set.mem_iUnion, Set.mem_union]; refine ⟨fun ⟨k, hk⟩ ↦ ?_, ?_⟩
  · by_cases hki : k = i
    · subst hki; rw [plugF_self] at hk; exact Or.inl hk
    · rw [plugF_ne _ _ _ _ hki] at hk; exact Or.inr ⟨k, hki, hk⟩
  · rintro (hx | ⟨k, hki, hk⟩); · exact ⟨i, by rwa [plugF_self]⟩
    exact ⟨k, by rwa [plugF_ne _ _ _ _ hki]⟩

private theorem iUnion_plugG {α : Type*} {g : G} (j : Fin (L.arityG g))
    (pas : (k : Fin (L.arityG g)) → k ≠ j → Struct L AtProp (Side.act (L.epsG g k) .succ))
    (Y : Struct L AtProp (Side.act (L.epsG g j) .succ)) (P : ∀ {t}, Struct L AtProp t → Set α) :
    (⋃ k, P (plugG j pas Y k)) = P Y ∪ ⋃ (k) (hk : k ≠ j), P (pas k hk) := by
  ext x; simp only [Set.mem_iUnion, Set.mem_union]; refine ⟨fun ⟨k, hk⟩ ↦ ?_, ?_⟩
  · by_cases hkj : k = j
    · subst hkj; rw [plugG_self] at hk; exact Or.inl hk
    · rw [plugG_ne _ _ _ _ hkj] at hk; exact Or.inr ⟨k, hkj, hk⟩
  · rintro (hy | ⟨k, hkj, hk⟩); · exact ⟨j, by rwa [plugG_self]⟩
    exact ⟨k, by rwa [plugG_ne _ _ _ _ hkj]⟩

private theorem sharpF_invariants_eq (f : F) (i : Fin (L.arityF f))
    (pas : (k : Fin (L.arityF f)) → k ≠ i → Struct L AtProp (Side.act (L.epsF f k) .prec))
    (X : Struct L AtProp (Side.act (L.epsF f i) .prec)) (Y : SuccStruct L AtProp) :
    let S₁ := Sequent.ofPol (L.epsF f i) X (.sharpF f i pas Y)
    let S₂ : Sequent L AtProp := ⟨.hatF f (plugF i pas X), Y⟩
    S₁.fSyms = S₂.fSyms ∧ S₁.gSyms = S₂.gSyms ∧ S₁.fmlLeaves = S₂.fmlLeaves := by
  dsimp only; rw [Sequent.fSyms_ofPol, Sequent.gSyms_ofPol, Sequent.fmlLeaves_ofPol]
  dsimp only [Sequent.fSyms, Sequent.gSyms, Sequent.fmlLeaves, Struct.fSyms, Struct.gSyms,
    Struct.fmlLeaves]
  rw [iUnion_plugF i pas X Struct.fSyms, iUnion_plugF i pas X Struct.gSyms,
    iUnion_plugF i pas X Struct.fmlLeaves]; exact ⟨by ac_rfl, by ac_rfl, by ac_rfl⟩

private theorem flatG_invariants_eq (g : G) (j : Fin (L.arityG g)) (X : PrecStruct L AtProp)
    (pas : (k : Fin (L.arityG g)) → k ≠ j → Struct L AtProp (Side.act (L.epsG g k) .succ))
    (Y : Struct L AtProp (Side.act (L.epsG g j) .succ)) :
    let S₁ := Sequent.ofPol (L.epsG g j) (.flatG g j pas X) Y
    let S₂ : Sequent L AtProp := ⟨X, .checkG g (plugG j pas Y)⟩
    S₁.fSyms = S₂.fSyms ∧ S₁.gSyms = S₂.gSyms ∧ S₁.fmlLeaves = S₂.fmlLeaves := by
  dsimp only; rw [Sequent.fSyms_ofPol, Sequent.gSyms_ofPol, Sequent.fmlLeaves_ofPol]
  dsimp only [Sequent.fSyms, Sequent.gSyms, Sequent.fmlLeaves, Struct.fSyms, Struct.gSyms,
    Struct.fmlLeaves]
  rw [iUnion_plugG j pas Y Struct.fSyms, iUnion_plugG j pas Y Struct.gSyms,
    iUnion_plugG j pas Y Struct.fmlLeaves]; exact ⟨by ac_rfl, by ac_rfl, by ac_rfl⟩

private theorem DisplayStep.invariants_subset {S₁ S₂ : Sequent L AtProp} (hs : DisplayStep S₁ S₂) :
    S₂.fSyms ⊆ S₁.fSyms ∧ S₂.gSyms ⊆ S₁.gSyms ∧ S₂.fmlLeaves ⊆ S₁.fmlLeaves := by
  cases hs with
  | hatFToSharpF f i args Y =>
    have h := sharpF_invariants_eq f i (fun k _ ↦ args k) (args i) Y
    dsimp only at h; simp only [plugF_eta] at h; exact ⟨h.1.le, h.2.1.le, h.2.2.le⟩
  | sharpFToHatF f i pas X Y =>
    have h := sharpF_invariants_eq f i pas X Y; exact ⟨h.1.symm.le, h.2.1.symm.le, h.2.2.symm.le⟩
  | checkGToFlatG g j X args =>
    have h := flatG_invariants_eq g j X (fun k _ ↦ args k) (args j)
    dsimp only at h; simp only [plugG_eta] at h; exact ⟨h.1.le, h.2.1.le, h.2.2.le⟩
  | flatGToCheckG g j X pas Y =>
    have h := flatG_invariants_eq g j X pas Y; exact ⟨h.1.symm.le, h.2.1.symm.le, h.2.2.symm.le⟩

private theorem StructPos.substruct_invariants {s t : Side} {U : Struct L AtProp s}
    (p : StructPos U t) :
    p.substruct.fSyms ⊆ U.fSyms ∧ p.substruct.gSyms ⊆ U.gSyms ∧
      p.substruct.fmlLeaves ⊆ U.fmlLeaves := by
  induction p with
  | here _ => exact ⟨Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl⟩
  | @hatFChild _ args i _ _ ih =>
    exact ⟨ih.1.trans ((Set.subset_iUnion (fun k ↦ (args k).fSyms) i).trans Set.subset_union_right),
      ih.2.1.trans (Set.subset_iUnion (fun k ↦ (args k).gSyms) i),
      ih.2.2.trans (Set.subset_iUnion (fun k ↦ (args k).fmlLeaves) i)⟩
  | @checkGChild _ args j _ _ ih =>
    exact ⟨ih.1.trans (Set.subset_iUnion (fun k ↦ (args k).fSyms) j),
      ih.2.1.trans ((Set.subset_iUnion (fun k ↦ (args k).gSyms) j).trans Set.subset_union_right),
      ih.2.2.trans (Set.subset_iUnion (fun k ↦ (args k).fmlLeaves) j)⟩

private theorem iUnion_sub_of_mem {α : Type*} {n : ℕ} (A : Fin n → Set α) (i : Fin n)
    {X S : Set α} (hX : X ⊆ A i ∪ S) : (X ∪ ⋃ (k) (_ : k ≠ i), A k) ⊆ (⋃ k, A k) ∪ S :=
  Set.union_subset (hX.trans (Set.union_subset_union_left _ (Set.subset_iUnion A i)))
    (Set.iUnion₂_subset fun k _ ↦ (Set.subset_iUnion A k).trans Set.subset_union_left)

private theorem StructPos.replace_invariants {s t : Side} {U : Struct L AtProp s}
    (p : StructPos U t) (V : Struct L AtProp t) :
    (p.replace V).fSyms ⊆ U.fSyms ∪ V.fSyms ∧ (p.replace V).gSyms ⊆ U.gSyms ∪ V.gSyms ∧
      (p.replace V).fmlLeaves ⊆ U.fmlLeaves ∪ V.fmlLeaves := by
  induction p with
  | here _ => exact ⟨Set.subset_union_right, Set.subset_union_right, Set.subset_union_right⟩
  | @hatFChild f args i _ q ih =>
    simp only [StructPos.replace_hatFChild, Struct.fSyms, Struct.gSyms, Struct.fmlLeaves]
    rw [iUnion_plugF i _ _ Struct.fSyms, iUnion_plugF i _ _ Struct.gSyms,
      iUnion_plugF i _ _ Struct.fmlLeaves, Set.union_assoc]
    exact ⟨Set.union_subset_union_right _ (iUnion_sub_of_mem _ i (ih V).1),
      iUnion_sub_of_mem _ i (ih V).2.1, iUnion_sub_of_mem _ i (ih V).2.2⟩
  | @checkGChild g args j _ q ih =>
    simp only [StructPos.replace_checkGChild, Struct.fSyms, Struct.gSyms, Struct.fmlLeaves]
    rw [iUnion_plugG j _ _ Struct.fSyms, iUnion_plugG j _ _ Struct.gSyms,
      iUnion_plugG j _ _ Struct.fmlLeaves, Set.union_assoc]
    exact ⟨iUnion_sub_of_mem _ j (ih V).1,
      Set.union_subset_union_right _ (iUnion_sub_of_mem _ j (ih V).2.1),
      iUnion_sub_of_mem _ j (ih V).2.2⟩

private theorem ofPol_unitCheckBotPol_mem_reachableBound {S₀ : Sequent L AtProp} {f : F}
    {args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)}
    {Y : SuccStruct L AtProp} (hS : ⟨.hatF f args, Y⟩ ∈ ReachableBound S₀)
    (k : Fin (L.arityF f)) :
    Sequent.ofPol (L.epsF f k) (args k) (unitCheckBotPol (L.epsF f k)) ∈ ReachableBound S₀ := by
  rcases hS with ⟨hCmp, hF, hG, hL⟩; have hle := fin_coord_le (fun m ↦ (args m).complexity) k
  obtain ⟨hUF, hUG, hUL⟩ : (unitCheckBotPol (L.epsF f k) : Struct L AtProp _).fSyms = ∅ ∧
      (unitCheckBotPol (L.epsF f k) : Struct L AtProp _).gSyms = ∅ ∧
      (unitCheckBotPol (L.epsF f k) : Struct L AtProp _).fmlLeaves = ∅ := by
    generalize L.epsF f k = e; cases e <;> simp [Struct.fSyms, Struct.gSyms, Struct.fmlLeaves]
  simp only [Sequent.complexity_mk, Struct.complexity_hatF] at hCmp
  refine ⟨by simp only [Sequent.complexity_ofPol, Struct.complexity_unitCheckBotPol]; omega,
    ?_, ?_, ?_⟩ <;> [rw [Sequent.fSyms_ofPol, hUF, Set.union_empty];
      rw [Sequent.gSyms_ofPol, hUG, Set.union_empty];
      rw [Sequent.fmlLeaves_ofPol, hUL, Set.union_empty]]
  exacts [((Set.subset_iUnion _ k).trans Set.subset_union_right).trans
      (Set.subset_union_left.trans hF),
    (Set.subset_iUnion _ k).trans (Set.subset_union_left.trans hG),
    (Set.subset_iUnion _ k).trans (Set.subset_union_left.trans hL)]

private theorem ofPol_unitHatTopPol_mem_reachableBound {S₀ : Sequent L AtProp}
    {X : PrecStruct L AtProp} {g : G}
    {args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)}
    (hS : ⟨X, .checkG g args⟩ ∈ ReachableBound S₀) (k : Fin (L.arityG g)) :
    Sequent.ofPol (L.epsG g k) (unitHatTopPol (L.epsG g k)) (args k) ∈ ReachableBound S₀ := by
  rcases hS with ⟨hCmp, hF, hG, hL⟩; have hle := fin_coord_le (fun m ↦ (args m).complexity) k
  obtain ⟨hUF, hUG, hUL⟩ : (unitHatTopPol (L.epsG g k) : Struct L AtProp _).fSyms = ∅ ∧
      (unitHatTopPol (L.epsG g k) : Struct L AtProp _).gSyms = ∅ ∧
      (unitHatTopPol (L.epsG g k) : Struct L AtProp _).fmlLeaves = ∅ := by
    generalize L.epsG g k = e; cases e <;> simp [Struct.fSyms, Struct.gSyms, Struct.fmlLeaves]
  simp only [Sequent.complexity_mk, Struct.complexity_checkG] at hCmp
  refine ⟨by simp only [Sequent.complexity_ofPol, Struct.complexity_unitHatTopPol]; omega,
    ?_, ?_, ?_⟩ <;> [rw [Sequent.fSyms_ofPol, hUF, Set.empty_union];
      rw [Sequent.gSyms_ofPol, hUG, Set.empty_union];
      rw [Sequent.fmlLeaves_ofPol, hUL, Set.empty_union]]
  exacts [(Set.subset_iUnion _ k).trans (Set.subset_union_right.trans hF),
    ((Set.subset_iUnion _ k).trans Set.subset_union_right).trans (Set.subset_union_right.trans hG),
    (Set.subset_iUnion _ k).trans (Set.subset_union_right.trans hL)]

private theorem pos_bin_invariants {S₀ : Sequent L AtProp} {s t : Side} {U : Struct L AtProp s}
    (p : StructPos U t) {A B : Formula L AtProp} (hUL : U.fmlLeaves ⊆ S₀.subformulas)
    (hsub : p.substruct = .fml t (.inf A B) ∨ p.substruct = .fml t (.sup A B)) :
    ∀ δ ∈ ({A, B} : Set (Formula L AtProp)), (p.replace (.fml t δ)).complexity < U.complexity ∧
      (p.replace (.fml t δ)).fSyms ⊆ U.fSyms ∧ (p.replace (.fml t δ)).gSyms ⊆ U.gSyms ∧
      (p.replace (.fml t δ)).fmlLeaves ⊆ S₀.subformulas := by
  obtain ⟨hSubF, hSubG, hSubL⟩ := p.substruct_invariants
  intro δ hδ; obtain ⟨hRepF, hRepG, hRepL⟩ := p.replace_invariants (.fml t δ)
  rcases hsub with h | h <;> rw [h] at hSubF hSubG hSubL <;>
    rcases Set.mem_insert_iff.mp hδ with rfl | hB <;>
    try obtain rfl := Set.mem_singleton_iff.mp hB
  all_goals exact ⟨p.complexity_replace_lt (by rw [h]; simp; omega),
    hRepF.trans (Set.union_subset .rfl (hSubF.trans' (by simp [Struct.fSyms, Formula.fSyms]))),
    hRepG.trans (Set.union_subset .rfl (hSubG.trans' (by simp [Struct.gSyms, Formula.gSyms]))),
    fun χ hχ ↦ (hRepL hχ).elim (hUL ·) fun h1 ↦ (Set.mem_singleton_iff.mp h1) ▸
      subformulas_closed S₀ _ (hUL (hSubL (Set.mem_singleton _)))
        (by simp [Formula.subformulas, Formula.self_mem_subformulas])⟩

private theorem lhs_bin_mem {S₀ : Sequent L AtProp} {X : PrecStruct L AtProp}
    {Y : SuccStruct L AtProp} {t : Side} (p : StructPos X t) {A B : Formula L AtProp}
    (hPrem : ⟨X, Y⟩ ∈ ReachableBound S₀)
    (hsub : p.substruct = .fml t (.inf A B) ∨ p.substruct = .fml t (.sup A B)) :
    ⟨p.replace (.fml t A), Y⟩ ∈ ReachableBound S₀ ∧
      ⟨p.replace (.fml t B), Y⟩ ∈ ReachableBound S₀ := by
  rcases hPrem with ⟨hCmp, hF, hG, hL⟩; simp only [Sequent.complexity_mk] at hCmp
  have hInv := pos_bin_invariants p (Set.subset_union_left.trans hL) hsub
  have mkMem : ∀ {δ}, δ ∈ ({A, B} : Set _) → ⟨p.replace (.fml t δ), Y⟩ ∈ ReachableBound S₀ :=
    fun hm ↦ let ⟨_, hF', hG', hL'⟩ := hInv _ hm
      ⟨by have := (hInv _ hm).1; simp only [Sequent.complexity_mk]; omega,
        (Set.union_subset_union_left _ hF').trans hF, (Set.union_subset_union_left _ hG').trans hG,
        Set.union_subset hL' (Set.subset_union_right.trans hL)⟩
  exact ⟨mkMem (Set.mem_insert _ _), mkMem (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

private theorem rhs_bin_mem {S₀ : Sequent L AtProp} {X : PrecStruct L AtProp}
    {Y : SuccStruct L AtProp} {t : Side} (p : StructPos Y t) {A B : Formula L AtProp}
    (hPrem : ⟨X, Y⟩ ∈ ReachableBound S₀)
    (hsub : p.substruct = .fml t (.inf A B) ∨ p.substruct = .fml t (.sup A B)) :
    ⟨X, p.replace (.fml t A)⟩ ∈ ReachableBound S₀ ∧
      ⟨X, p.replace (.fml t B)⟩ ∈ ReachableBound S₀ := by
  rcases hPrem with ⟨hCmp, hF, hG, hL⟩; simp only [Sequent.complexity_mk] at hCmp
  have hInv := pos_bin_invariants p (Set.subset_union_right.trans hL) hsub
  have mkMem : ∀ {δ}, δ ∈ ({A, B} : Set _) → ⟨X, p.replace (.fml t δ)⟩ ∈ ReachableBound S₀ :=
    fun hm ↦ let ⟨_, hF', hG', hL'⟩ := hInv _ hm
      ⟨by have := (hInv _ hm).1; simp only [Sequent.complexity_mk]; omega,
        (Set.union_subset_union_right _ hF').trans hF,
        (Set.union_subset_union_right _ hG').trans hG,
        Set.union_subset (Set.subset_union_left.trans hL) hL'⟩
  exact ⟨mkMem (Set.mem_insert _ _), mkMem (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

/-- Closure of `ReachableBound S₀` under every contrapositive rule of $\mathrm{T.LE}$. -/
theorem TableauRule.reachableBound_closed {S₀ : Sequent L AtProp} {r : TableauRule L}
    (hPrem : r.premise ∈ ReachableBound S₀) :
    ∀ ext ∈ r.extensions, ∀ S' ∈ ext, S' ∈ ReachableBound S₀ := by
  have hSubClosed := subformulas_closed S₀; rintro ext hext S' hS'; cases r with
  | display hs =>
    rcases List.mem_singleton.mp hext with rfl; rcases List.mem_singleton.mp hS' with rfl
    obtain ⟨hF, hG, hL⟩ := hs.invariants_subset
    exact ⟨hs.complexity_eq ▸ hPrem.1, hF.trans hPrem.2.1, hG.trans hPrem.2.2.1,
      hL.trans hPrem.2.2.2⟩
  | hatFBot _ _ _ | hatFVar _ _ _ _ | opFRNe _ _ _ _ _ _ =>
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hext; rcases List.mem_singleton.mp hS' with rfl
    exact ofPol_unitCheckBotPol_mem_reachableBound hPrem k
  | topCheckG _ _ _ | varCheckG _ _ _ _ | opGLNe _ _ _ _ _ _ =>
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hext; rcases List.mem_singleton.mp hS' with rfl
    exact ofPol_unitHatTopPol_mem_reachableBound hPrem k
  | hatFCheckG _ _ _ _ _ _ =>
    rcases List.mem_append.mp hext with hext | hext <;> obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hext <;>
      rcases List.mem_singleton.mp hS' with rfl
    · exact ofPol_unitCheckBotPol_mem_reachableBound hPrem k
    · exact ofPol_unitHatTopPol_mem_reachableBound hPrem k
  | @opFL f φs Y =>
    rcases List.mem_singleton.mp hext with rfl; rcases List.mem_singleton.mp hS' with rfl
    rcases hPrem with ⟨hCmp, hF, hG, hL⟩
    refine ⟨by simp only [premise, Sequent.complexity_mk, Struct.complexity_hatF,
        Struct.complexity_fml, Formula.complexity_opF] at hCmp ⊢; omega, hF, hG, ?_⟩
    rintro θ (hθL | hθR)
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hθL
      exact (Set.mem_singleton_iff.mp hk) ▸ hSubClosed _ (hL (Or.inl (Set.mem_singleton _)))
        (Or.inr (Set.mem_iUnion.mpr ⟨k, (φs k).self_mem_subformulas⟩))
    · exact hL (Or.inr hθR)
  | @opGR X g φs =>
    rcases List.mem_singleton.mp hext with rfl; rcases List.mem_singleton.mp hS' with rfl
    rcases hPrem with ⟨hCmp, hF, hG, hL⟩
    refine ⟨by simp only [premise, Sequent.complexity_mk, Struct.complexity_checkG,
        Struct.complexity_fml, Formula.complexity_opG] at hCmp ⊢; omega, hF, hG, ?_⟩
    rintro θ (hθL | hθR); · exact hL (Or.inl hθL)
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hθR
      exact (Set.mem_singleton_iff.mp hk) ▸ hSubClosed _ (hL (Or.inr (Set.mem_singleton _)))
        (Or.inr (Set.mem_iUnion.mpr ⟨k, (φs k).self_mem_subformulas⟩))
  | opFR f args φs _ =>
    rcases List.mem_append.mp hext with hext | hext
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hext; rcases List.mem_singleton.mp hS' with rfl
      exact ofPol_unitCheckBotPol_mem_reachableBound hPrem k
    · rcases List.mem_singleton.mp hext with rfl; obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hS'
      rcases hPrem with ⟨hCmp, hF, hG, hL⟩
      have h1 := fin_coord_le (fun m ↦ (args m).complexity) k
      have h2 := fin_coord_le (fun m ↦ (φs m).complexity) k
      refine ⟨by simp only [premise, Sequent.complexity_ofPol, Sequent.complexity_mk,
          Struct.complexity_hatF, Struct.complexity_fml, Formula.complexity_opF] at hCmp ⊢
                 omega, ?_, ?_, ?_⟩
      · rw [Sequent.fSyms_ofPol]; exact Set.union_subset
          (((Set.subset_iUnion _ k).trans Set.subset_union_right).trans
            (Set.subset_union_left.trans hF))
          (((Set.subset_iUnion _ k).trans Set.subset_union_right).trans
            (Set.subset_union_right.trans hF))
      · rw [Sequent.gSyms_ofPol]; exact Set.union_subset
          ((Set.subset_iUnion _ k).trans (Set.subset_union_left.trans hG))
          ((Set.subset_iUnion _ k).trans (Set.subset_union_right.trans hG))
      · rw [Sequent.fmlLeaves_ofPol]; rintro θ (hθ1 | hθ2)
        · exact hL (Or.inl (Set.mem_iUnion.mpr ⟨k, hθ1⟩))
        · exact (Set.mem_singleton_iff.mp hθ2) ▸ hSubClosed _ (hL (Or.inr (Set.mem_singleton _)))
            (Or.inr (Set.mem_iUnion.mpr ⟨k, (φs k).self_mem_subformulas⟩))
  | opGL g φs args _ =>
    rcases List.mem_append.mp hext with hext | hext
    · rcases List.mem_singleton.mp hext with rfl; obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hS'
      rcases hPrem with ⟨hCmp, hF, hG, hL⟩
      have h1 := fin_coord_le (fun m ↦ (φs m).complexity) k
      have h2 := fin_coord_le (fun m ↦ (args m).complexity) k
      refine ⟨by simp only [premise, Sequent.complexity_ofPol, Sequent.complexity_mk,
          Struct.complexity_fml, Formula.complexity_opG, Struct.complexity_checkG] at hCmp ⊢
                 omega, ?_, ?_, ?_⟩
      · rw [Sequent.fSyms_ofPol]; exact Set.union_subset
          ((Set.subset_iUnion _ k).trans (Set.subset_union_left.trans hF))
          ((Set.subset_iUnion _ k).trans (Set.subset_union_right.trans hF))
      · rw [Sequent.gSyms_ofPol]; exact Set.union_subset
          (((Set.subset_iUnion _ k).trans Set.subset_union_right).trans
            (Set.subset_union_left.trans hG))
          (((Set.subset_iUnion _ k).trans Set.subset_union_right).trans
            (Set.subset_union_right.trans hG))
      · rw [Sequent.fmlLeaves_ofPol]; rintro θ (hθ1 | hθ2)
        · exact (Set.mem_singleton_iff.mp hθ1) ▸ hSubClosed _ (hL (Or.inl (Set.mem_singleton _)))
            (Or.inr (Set.mem_iUnion.mpr ⟨k, (φs k).self_mem_subformulas⟩))
        · exact hL (Or.inr (Set.mem_iUnion.mpr ⟨k, hθ2⟩))
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hext; rcases List.mem_singleton.mp hS' with rfl
      exact ofPol_unitHatTopPol_mem_reachableBound hPrem k
  | topL =>
    rcases List.mem_singleton.mp hext with rfl; rcases List.mem_singleton.mp hS' with rfl
    rcases hPrem with ⟨hCmp, hF, hG, hL⟩; exact ⟨by simp [premise] at hCmp ⊢; omega,
      Set.union_subset (Set.empty_subset _) (Set.subset_union_right.trans hF),
      Set.union_subset (Set.empty_subset _) (Set.subset_union_right.trans hG),
      Set.union_subset (Set.empty_subset _) (Set.subset_union_right.trans hL)⟩
  | botR =>
    rcases List.mem_singleton.mp hext with rfl; rcases List.mem_singleton.mp hS' with rfl
    rcases hPrem with ⟨hCmp, hF, hG, hL⟩; exact ⟨by simp [premise] at hCmp ⊢; omega,
      Set.union_subset (Set.subset_union_left.trans hF) (Set.empty_subset _),
      Set.union_subset (Set.subset_union_left.trans hG) (Set.empty_subset _),
      Set.union_subset (Set.subset_union_left.trans hL) (Set.empty_subset _)⟩
  | infR φ ψ =>
    have hb := rhs_bin_mem (.here (.fml .succ (.inf φ ψ))) hPrem (Or.inl rfl)
    rcases List.mem_singleton.mp hext with rfl
    exact (List.mem_cons.mp hS').elim (· ▸ hb.1) (fun h ↦ (List.mem_singleton.mp h) ▸ hb.2)
  | supL φ ψ =>
    have hb := lhs_bin_mem (.here (.fml .prec (.sup φ ψ))) hPrem (Or.inr rfl)
    rcases List.mem_singleton.mp hext with rfl
    exact (List.mem_cons.mp hS').elim (· ▸ hb.1) (fun h ↦ (List.mem_singleton.mp h) ▸ hb.2)
  | infL φ ψ _ =>
    have hb := lhs_bin_mem (.here (.fml .prec (.inf φ ψ))) hPrem (Or.inl rfl)
    rcases of_mem_infLExtensions hext with
      rfl | rfl | ⟨p, _, _, hp, rfl | rfl⟩ | ⟨q, _, _, hq, rfl | rfl⟩ <;>
      rcases List.mem_singleton.mp hS' with rfl
    exacts [hb.1, hb.2, (rhs_bin_mem p hPrem (Or.inl hp)).1, (rhs_bin_mem p hPrem (Or.inl hp)).2,
      (rhs_bin_mem q hPrem (Or.inr hq)).1, (rhs_bin_mem q hPrem (Or.inr hq)).2]
  | supR φ ψ _ =>
    have hb := rhs_bin_mem (.here (.fml .succ (.sup φ ψ))) hPrem (Or.inr rfl)
    rcases of_mem_supRExtensions hext with
      rfl | rfl | ⟨p, _, _, hp, rfl | rfl⟩ | ⟨q, _, _, hq, rfl | rfl⟩ <;>
      rcases List.mem_singleton.mp hS' with rfl
    exacts [hb.1, hb.2, (lhs_bin_mem p hPrem (Or.inl hp)).1, (lhs_bin_mem p hPrem (Or.inl hp)).2,
      (lhs_bin_mem q hPrem (Or.inr hq)).1, (lhs_bin_mem q hPrem (Or.inr hq)).2]

/-- Unconditional termination of the tableau calculus $\mathrm{T.LE}$: every initial sequent `S`
admits a finite terminated tableau tree over arbitrary signature and atom universes. -/
theorem Sequent.exists_terminated_tableauTree (S : Sequent L AtProp) :
    ∃ T : TableauTree L [S], T.IsTerminated := by
  classical
  let hFin := S.finite_reachableBound
  suffices ∀ (n : ℕ) (B : List (Sequent L AtProp)), (∀ T ∈ B, T ∈ ReachableBound S) →
      (hFin.toFinset.filter (· ∉ B)).card = n → ∃ T : TableauTree L B, T.IsTerminated from
    this _ [S] (fun _ h ↦ (List.mem_singleton.mp h) ▸ S.self_mem_reachableBound) rfl
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro B hB hn; by_cases hEx : ∃ r : TableauRule L, r.ApplicableOn B
  · obtain ⟨r, hApp⟩ := hEx
    have hClosed := r.reachableBound_closed (hB r.premise hApp.1)
    have hChild : ∀ ext ∈ r.extensions, ∃ T : TableauTree L (ext ++ B), T.IsTerminated := by
      intro ext hext; obtain ⟨S', hS'ext, hS'notB⟩ := hApp.2 ext hext
      have hlt : (hFin.toFinset.filter (· ∉ ext ++ B)).card < n := hn ▸ Finset.card_lt_card
        ((Finset.ssubset_iff_of_subset (fun T hT ↦ by
            simp only [Finset.mem_filter, List.mem_append, not_or] at hT ⊢
            exact ⟨hT.1, hT.2.2⟩)).mpr
          ⟨S', Finset.mem_filter.mpr ⟨hFin.mem_toFinset.mpr (hClosed ext hext S' hS'ext), hS'notB⟩,
            fun hmem ↦ (Finset.mem_filter.mp hmem).2 (List.mem_append_left _ hS'ext)⟩)
      exact ih _ hlt (ext ++ B)
        (fun T hT ↦ (List.mem_append.mp hT).elim (hClosed ext hext T) (hB T)) rfl
    refine ⟨.step r hApp fun ext hext ↦ (hChild ext hext).choose, fun B' hB' ↦ ?_⟩
    simp only [TableauTree.leafBranches, List.mem_flatMap, List.mem_attach, true_and,
      Subtype.exists] at hB'
    obtain ⟨ext, hext, hmem⟩ := hB'; exact (hChild ext hext).choose_spec B' hmem
  · refine ⟨.leaf B, fun B' hB' r hr ↦ ?_⟩
    simp only [TableauTree.leafBranches, List.mem_singleton] at hB'
    exact hEx ⟨r, hB' ▸ hr⟩

end Termination

/-! ### Equivalence with $\mathrm{D.LE}^r$, confluence, and Theorem 3 -/

section EquivalenceAndMainTheorem
variable {F : Type u} {G : Type v} {AtProp : Type w} {L : LESignature F G}

/-- Soundness of contrapositive $\mathrm{T.LE}$ rules for $\mathrm{D.LE}^r$ refutability. -/
theorem TableauRule.dleRefDeriv_of_extensions {r : TableauRule (AtProp := AtProp) L}
    (h : ∀ ext ∈ r.extensions, ∃ S' ∈ ext, DLERefDeriv L S') :
    DLERefDeriv L r.premise := by
  have hSing : ∀ {T}, [T] ∈ r.extensions → DLERefDeriv L T := fun hm ↦
    let ⟨_, hS', hd⟩ := h _ hm; (List.mem_singleton.mp hS') ▸ hd
  cases r with
  | display hs => exact .display hs.symm (hSing (List.mem_singleton.mpr rfl))
  | hatFBot f args hA => exact .hatFBot f args hA fun k ↦ hSing (List.mem_ofFn.mpr ⟨k, rfl⟩)
  | topCheckG g args hA => exact .topCheckG g args hA fun k ↦ hSing (List.mem_ofFn.mpr ⟨k, rfl⟩)
  | hatFVar f args p hA => exact .hatFVar f args p hA fun k ↦ hSing (List.mem_ofFn.mpr ⟨k, rfl⟩)
  | varCheckG p g args hA => exact .varCheckG p g args hA fun k ↦ hSing (List.mem_ofFn.mpr ⟨k, rfl⟩)
  | hatFCheckG f argsF g argsG hAF hAG =>
    exact .hatFCheckG f argsF g argsG hAF hAG
      (fun k ↦ hSing (List.mem_append_left _ (List.mem_ofFn.mpr ⟨k, rfl⟩)))
      (fun k ↦ hSing (List.mem_append_right _ (List.mem_ofFn.mpr ⟨k, rfl⟩)))
  | opFL f φs => exact .opFL f φs (hSing (List.mem_singleton.mpr rfl))
  | opGR g φs => exact .opGR g φs (hSing (List.mem_singleton.mpr rfl))
  | opFR f args φs hA =>
    obtain ⟨_, hS', hd⟩ := h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hS'
    exact .opFR f args φs j hA
      (fun k ↦ hSing (List.mem_append_left _ (List.mem_ofFn.mpr ⟨k, rfl⟩))) hd
  | opGL g φs args hA =>
    obtain ⟨_, hS', hd⟩ := h _ (List.mem_append_left _ (List.mem_singleton.mpr rfl))
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hS'
    exact .opGL g φs args j hA
      (fun k ↦ hSing (List.mem_append_right _ (List.mem_ofFn.mpr ⟨k, rfl⟩))) hd
  | opFRNe f₁ f₂ hne args φs hA =>
    exact .opFRNe f₁ f₂ hne args φs hA fun k ↦ hSing (List.mem_ofFn.mpr ⟨k, rfl⟩)
  | opGLNe g₁ g₂ hne φs args hA =>
    exact .opGLNe g₁ g₂ hne φs args hA fun k ↦ hSing (List.mem_ofFn.mpr ⟨k, rfl⟩)
  | topL => exact .topL (hSing (List.mem_singleton.mpr rfl))
  | botR => exact .botR (hSing (List.mem_singleton.mpr rfl))
  | infR φ ψ =>
    obtain ⟨_, hS', hd⟩ := h _ (List.mem_singleton.mpr rfl)
    exact (List.mem_cons.mp hS').elim (fun heq ↦ .infR1 ψ (heq ▸ hd))
      fun hm ↦ .infR2 φ ((List.mem_singleton.mp hm) ▸ hd)
  | supL φ ψ =>
    obtain ⟨_, hS', hd⟩ := h _ (List.mem_singleton.mpr rfl)
    exact (List.mem_cons.mp hS').elim (fun heq ↦ .supL1 ψ (heq ▸ hd))
      fun hm ↦ .supL2 φ ((List.mem_singleton.mp hm) ▸ hd)
  | infL φ ψ hY =>
    exact .infL_and hY (hSing (mem_infLExtensions_left φ ψ _))
      (hSing (mem_infLExtensions_right φ ψ _))
      (fun p _ _ hp ↦ ⟨hSing (mem_infLExtensions_prec φ ψ p hp).1,
        hSing (mem_infLExtensions_prec φ ψ p hp).2⟩)
      (fun q _ _ hq ↦ ⟨hSing (mem_infLExtensions_succ φ ψ q hq).1,
        hSing (mem_infLExtensions_succ φ ψ q hq).2⟩)
  | supR φ ψ hX =>
    exact .supR_and hX (hSing (mem_supRExtensions_left _ φ ψ))
      (hSing (mem_supRExtensions_right _ φ ψ))
      (fun p _ _ hp ↦ ⟨hSing (mem_supRExtensions_prec φ ψ p hp).1,
        hSing (mem_supRExtensions_prec φ ψ p hp).2⟩)
      (fun q _ _ hq ↦ ⟨hSing (mem_supRExtensions_succ φ ψ q hq).1,
        hSing (mem_supRExtensions_succ φ ψ q hq).2⟩)

/-- Every tableau tree whose leaf branches are all open refutes at least one sequent on its root
branch in $\mathrm{D.LE}^r$. -/
theorem TableauTree.exists_dleRefDeriv_of_not_closed {B : List (Sequent L AtProp)}
    (T : TableauTree L B) (hOpen : ∀ B' ∈ T.leafBranches, IsOpenBranch B') :
    ∃ S ∈ B, DLERefDeriv L S := by
  classical
  induction T with
  | leaf B =>
    obtain ⟨S, hS, hc⟩ := hOpen B (List.mem_singleton.mpr rfl); exact ⟨S, hS, hc.dleRefDeriv⟩
  | @step B r hApp _ ih =>
    by_cases hAll : ∀ ext ∈ r.extensions, ∃ S' ∈ ext, DLERefDeriv L S'
    · exact ⟨r.premise, hApp.1, r.dleRefDeriv_of_extensions hAll⟩
    · push Not at hAll; obtain ⟨ext, hext, hNoExt⟩ := hAll
      obtain ⟨S, hS, hd⟩ := ih ext hext fun B' hB' ↦
        hOpen B' (List.mem_flatMap.mpr ⟨⟨ext, hext⟩, List.mem_attach _ _, hB'⟩)
      exact ⟨S, (List.mem_append.mp hS).resolve_left fun hx ↦ hNoExt S hx hd, hd⟩

/-- A terminated, non-closed tableau tree rooted at `[S]` yields a $\mathrm{D.LE}^r$ refutation of
`S`. -/
theorem TableauTree.dleRefDeriv_of_not_isClosed {S : Sequent L AtProp} (T : TableauTree L [S])
    (hTerm : T.IsTerminated) (hNotClosed : ¬ T.IsClosed) : DLERefDeriv L S := by
  have hOpen : ∀ B' ∈ T.leafBranches, IsOpenBranch B' := fun B' hB' ↦
    Classical.byContradiction fun hNO ↦ hNotClosed ⟨hTerm, B', hB', hTerm B' hB', hNO⟩
  obtain ⟨S', hS', hd⟩ := T.exists_dleRefDeriv_of_not_closed hOpen
  exact (List.mem_singleton.mp hS') ▸ hd

/-- No sequent derivable in $\mathrm{D.LE}^r$ can occur on a closed branch of $\mathrm{T.LE}$. -/
theorem IsClosedBranch.not_dleRefDeriv {B : List (Sequent L AtProp)} (hClosed : IsClosedBranch B)
    {S : Sequent L AtProp} (hd : DLERefDeriv L S) : S ∉ B := by
  have hs : ∀ {T : Sequent L AtProp}, T ∉ B → ∃ S' ∈ [T], S' ∉ B :=
    fun hnot ↦ ⟨_, List.mem_singleton.mpr rfl, hnot⟩
  have hOfFn : ∀ {n} (f : Fin n → Sequent L AtProp) (ih : ∀ k, f k ∉ B),
      ∀ ext ∈ List.ofFn (fun k ↦ [f k]), ∃ S' ∈ ext, S' ∉ B :=
    fun _ ih _ hext ↦ let ⟨k, hk⟩ := List.mem_ofFn.mp hext; hk ▸ hs (ih k)
  have hSing : ∀ {T : Sequent L AtProp}, T ∉ B → ∀ ext ∈ [[T]], ∃ S' ∈ ext, S' ∉ B :=
    fun hnot _ hext ↦ (List.mem_singleton.mp hext) ▸ hs hnot
  have hPair1 : ∀ {T₁ T₂ : Sequent L AtProp}, T₁ ∉ B → ∀ ext ∈ [[T₁, T₂]], ∃ S' ∈ ext, S' ∉ B :=
    fun hnot _ hext ↦ (List.mem_singleton.mp hext) ▸ ⟨_, List.mem_cons_self, hnot⟩
  have hPair2 : ∀ {T₁ T₂ : Sequent L AtProp}, T₂ ∉ B → ∀ ext ∈ [[T₁, T₂]], ∃ S' ∈ ext, S' ∉ B :=
    fun hnot _ hext ↦ (List.mem_singleton.mp hext) ▸
      ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), hnot⟩
  induction hd with
  | ax1 => exact fun hm ↦ hClosed.2 ⟨_, hm, .ax1⟩
  | ax2 p => exact fun hm ↦ hClosed.2 ⟨_, hm, .ax2 p⟩
  | ax3 q => exact fun hm ↦ hClosed.2 ⟨_, hm, .ax3 q⟩
  | ax4 p q hne => exact fun hm ↦ hClosed.2 ⟨_, hm, .ax4 p q hne⟩
  | opGBot g ψs => exact fun hm ↦ hClosed.2 ⟨_, hm, .opGBot g ψs⟩
  | opGVar g ψs p => exact fun hm ↦ hClosed.2 ⟨_, hm, .opGVar g ψs p⟩
  | varOpF p f φs => exact fun hm ↦ hClosed.2 ⟨_, hm, .varOpF p f φs⟩
  | topOpF f φs => exact fun hm ↦ hClosed.2 ⟨_, hm, .topOpF f φs⟩
  | opGOpF g ψs f φs => exact fun hm ↦ hClosed.2 ⟨_, hm, .opGOpF g ψs f φs⟩
  | display hs _ ih => exact fun hm ↦ hClosed.1 (.display hs.symm) ⟨hm, hSing ih⟩
  | hatFBot f args hA _ ih => exact fun hm ↦ hClosed.1 (.hatFBot f args hA) ⟨hm, hOfFn _ ih⟩
  | topCheckG g args hA _ ih => exact fun hm ↦ hClosed.1 (.topCheckG g args hA) ⟨hm, hOfFn _ ih⟩
  | hatFVar f args p hA _ ih => exact fun hm ↦ hClosed.1 (.hatFVar f args p hA) ⟨hm, hOfFn _ ih⟩
  | varCheckG p g args hA _ ih => exact fun hm ↦ hClosed.1 (.varCheckG p g args hA) ⟨hm, hOfFn _ ih⟩
  | hatFCheckG f argsF g argsG hAF hAG _ _ ihF ihG =>
    exact fun hm ↦ hClosed.1 (.hatFCheckG f argsF g argsG hAF hAG) ⟨hm, fun ext hext ↦
      (List.mem_append.mp hext).elim (hOfFn _ ihF ext) (hOfFn _ ihG ext)⟩
  | opFL f φs _ ih => exact fun hm ↦ hClosed.1 (.opFL f φs) ⟨hm, hSing ih⟩
  | opGR g φs _ ih => exact fun hm ↦ hClosed.1 (.opGR g φs) ⟨hm, hSing ih⟩
  | opFR f args φs j hA _ _ ihU ihJ =>
    exact fun hm ↦ hClosed.1 (.opFR f args φs hA) ⟨hm, fun ext hext ↦
      (List.mem_append.mp hext).elim (hOfFn _ ihU ext) fun h1 ↦
        (List.mem_singleton.mp h1) ▸ ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, ihJ⟩⟩
  | opGL g φs args j hA _ _ ihU ihJ =>
    exact fun hm ↦ hClosed.1 (.opGL g φs args hA) ⟨hm, fun ext hext ↦
      (List.mem_append.mp hext).elim
        (fun h1 ↦ (List.mem_singleton.mp h1) ▸ ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, ihJ⟩)
        (hOfFn _ ihU ext)⟩
  | opGLNe g₁ g₂ hne φs args hA _ ih =>
    exact fun hm ↦ hClosed.1 (.opGLNe g₁ g₂ hne φs args hA) ⟨hm, hOfFn _ ih⟩
  | opFRNe f₁ f₂ hne args φs hA _ ih =>
    exact fun hm ↦ hClosed.1 (.opFRNe f₁ f₂ hne args φs hA) ⟨hm, hOfFn _ ih⟩
  | topL _ ih => exact fun hm ↦ hClosed.1 .topL ⟨hm, hSing ih⟩
  | botR _ ih => exact fun hm ↦ hClosed.1 .botR ⟨hm, hSing ih⟩
  | supL1 φ₂ _ ih => exact fun hm ↦ hClosed.1 (.supL _ φ₂) ⟨hm, hPair1 ih⟩
  | supL2 φ₁ _ ih => exact fun hm ↦ hClosed.1 (.supL φ₁ _) ⟨hm, hPair2 ih⟩
  | infR1 φ₂ _ ih => exact fun hm ↦ hClosed.1 (.infR _ φ₂) ⟨hm, hPair1 ih⟩
  | infR2 φ₁ _ ih => exact fun hm ↦ hClosed.1 (.infR φ₁ _) ⟨hm, hPair2 ih⟩
  | infL hY _ _ _ _ _ _ ihφ ihψ ihPA ihPB ihQC ihQD =>
    refine fun hm ↦ hClosed.1 (.infL _ _ hY) ⟨hm, fun ext hext ↦ ?_⟩
    rcases of_mem_infLExtensions hext with
      rfl | rfl | ⟨p, A, B, hp, rfl | rfl⟩ | ⟨q, C, D, hq, rfl | rfl⟩
    exacts [hs ihφ, hs ihψ, hs (ihPA p A B hp), hs (ihPB p A B hp),
      hs (ihQC q C D hq), hs (ihQD q C D hq)]
  | supR hX _ _ _ _ _ _ ihφ ihψ ihPA ihPB ihQC ihQD =>
    refine fun hm ↦ hClosed.1 (.supR _ _ hX) ⟨hm, fun ext hext ↦ ?_⟩
    rcases of_mem_supRExtensions hext with
      rfl | rfl | ⟨p, A, B, hp, rfl | rfl⟩ | ⟨q, C, D, hq, rfl | rfl⟩
    exacts [hs ihφ, hs ihψ, hs (ihPA p A B hp), hs (ihPB p A B hp),
      hs (ihQC q C D hq), hs (ihQD q C D hq)]

/-- A closed tableau tree rooted at `[S]` precludes refutability of `S` in $\mathrm{D.LE}^r$. -/
theorem TableauTree.not_dleRefDeriv_of_isClosed {S : Sequent L AtProp} (T : TableauTree L [S])
    (hClosed : T.IsClosed) : ¬ DLERefDeriv L S := by
  obtain ⟨_, B', hB'mem, hB'closed⟩ := hClosed
  exact fun hd ↦ hB'closed.not_dleRefDeriv hd
    (T.subset_of_mem_leafBranches hB'mem S (List.mem_singleton.mpr rfl))

/-- Exact syntactic equivalence between closed tableaux in $\mathrm{T.LE}$ and unrefutability in
$\mathrm{D.LE}^r$ (holding unconditionally for every sequent `S`, with or without residuals). -/
theorem Sequent.hasClosedTableau_iff_not_dleRefDeriv {S : Sequent L AtProp} :
    S.HasClosedTableau ↔ ¬ DLERefDeriv L S :=
  ⟨fun ⟨T, hC⟩ ↦ T.not_dleRefDeriv_of_isClosed hC, fun hNR ↦
    let ⟨T, hT⟩ := S.exists_terminated_tableauTree
    ⟨T, Classical.byContradiction fun hNC ↦ hNR (T.dleRefDeriv_of_not_isClosed hT hNC)⟩⟩

/-- Exact syntactic equivalence between open terminated tableaux in $\mathrm{T.LE}$ and
refutability in $\mathrm{D.LE}^r$. -/
theorem Sequent.exists_open_tableau_iff_dleRefDeriv {S : Sequent L AtProp} :
    (∃ T : TableauTree L [S], T.IsOpen) ↔ DLERefDeriv L S :=
  ⟨fun ⟨T, _, hO⟩ ↦ let ⟨_, hS', hd⟩ := T.exists_dleRefDeriv_of_not_closed hO
    (List.mem_singleton.mp hS') ▸ hd,
   fun hd ↦ let ⟨T, hT⟩ := S.exists_terminated_tableauTree
    ⟨T, hT, fun B' hB' ↦ Classical.byContradiction fun hNO ↦
      T.not_dleRefDeriv_of_isClosed ⟨hT, B', hB', hT B' hB', hNO⟩ hd⟩⟩

/-- Confluence of terminated tableau trees: any two terminated tableau trees for `[S]` agree on
whether they are closed. -/
theorem TableauTree.isClosed_iff_of_isTerminated {S : Sequent L AtProp}
    (T₁ T₂ : TableauTree L [S]) (h₁ : T₁.IsTerminated) (h₂ : T₂.IsTerminated) :
    T₁.IsClosed ↔ T₂.IsClosed :=
  ⟨fun hC₁ ↦ Classical.byContradiction fun hNC₂ ↦
    T₁.not_dleRefDeriv_of_isClosed hC₁ (T₂.dleRefDeriv_of_not_isClosed h₂ hNC₂),
   fun hC₂ ↦ Classical.byContradiction fun hNC₁ ↦
    T₂.not_dleRefDeriv_of_isClosed hC₂ (T₁.dleRefDeriv_of_not_isClosed h₁ hNC₁)⟩

/-- Soundness and completeness of $\mathrm{T.LE}$ on residual-free sequents: a residual-free
sequent `S` is valid in all complete $\mathcal{L}$-algebras if and only if `S` has a closed tableau
in $\mathrm{T.LE}$. -/
theorem Sequent.valid_iff_hasClosedTableau_of_noResiduals {S : Sequent L AtProp}
    (hNoRes : S.NoResiduals) : Sequent.Valid L S ↔ S.HasClosedTableau := by
  rw [Sequent.hasClosedTableau_iff_not_dleRefDeriv,
    DLERefDeriv.iff_not_valid_of_noResiduals hNoRes, Classical.not_not]

/-- Soundness and completeness of $\mathrm{T.LE}$ extended to all sequents display-equivalent to a
residual-free sequent `S₀`. -/
theorem Sequent.valid_iff_hasClosedTableau_of_displayEquiv_noResiduals {S S₀ : Sequent L AtProp}
    (heq : DisplayEquiv S S₀) (hNoRes : S₀.NoResiduals) :
    Sequent.Valid L S ↔ S.HasClosedTableau := by
  rw [Sequent.hasClosedTableau_iff_not_dleRefDeriv,
    DLERefDeriv.iff_not_valid_of_displayEquiv_noResiduals heq hNoRes, Classical.not_not]

/-- Syntactic equivalence between $\mathrm{D.LE}$ derivability and closed $\mathrm{T.LE}$ tableaux
on residual-free sequents. -/
theorem Sequent.dleDeriv_iff_hasClosedTableau_of_noResiduals {S : Sequent L AtProp}
    (hNoRes : S.NoResiduals) : DLEDeriv L S ↔ S.HasClosedTableau := by
  rw [Sequent.hasClosedTableau_iff_not_dleRefDeriv,
    DLERefDeriv.iff_not_dleDeriv_of_noResiduals hNoRes, Classical.not_not]

/-- Soundness and completeness of $\mathrm{T.LE}$ for $\mathbf{L}_{\mathrm{LE}}$-consequence:
$\varphi \vdash \psi$ is derivable in $\mathbf{L}_{\mathrm{LE}}$ if and only if $\varphi \vdash
\psi$ has a closed tableau in $\mathrm{T.LE}$. -/
theorem BasicLEDeriv.iff_hasClosedTableau {φ ψ : Formula L AtProp} :
    BasicLEDeriv L φ ψ ↔ (⟨.fml .prec φ, .fml .succ ψ⟩ : Sequent L AtProp).HasClosedTableau := by
  rw [Sequent.hasClosedTableau_iff_not_dleRefDeriv, basicLEDeriv_iff_not_dleRefDeriv]

end EquivalenceAndMainTheorem

/-! ### Example 3 and Section 5 source discrepancy counterexamples -/

section ExamplesAndErrata
variable {F : Type u} {G : Type v} {AtProp : Type w} {L : LESignature F G}

/-- Open tableau refutation of join-distributivity for unary monotone $g \in \mathcal{G}$ and
distinct atoms $p \neq q$: $g(p \vee q) \vdash g(p) \vee g(q)$ has an open tableau and no closed
tableau. -/
theorem opG_sup_not_distrib_open_tableau (g : G) (hArity : L.arityG g = 1)
    (hEps : L.epsG g ⟨0, by omega⟩ = .pos) {p q : AtProp} (hne : p ≠ q) :
    let S : Sequent L AtProp := ⟨.fml .prec (.opG g (fun _ ↦ .sup (.var p) (.var q))),
      .fml .succ (.sup (.opG g (fun _ ↦ .var p)) (.opG g (fun _ ↦ .var q)))⟩
    (∃ T : TableauTree L [S], T.IsOpen) ∧ ¬ S.HasClosedTableau :=
  have href := opG_sup_not_distrib_refDeriv (L := L) g hArity hEps hne
  ⟨Sequent.exists_open_tableau_iff_dleRefDeriv.mpr href,
    fun hc ↦ Sequent.hasClosedTableau_iff_not_dleRefDeriv.mp hc href⟩

/-- Concrete instantiation of `opG_sup_not_distrib_open_tableau` on `unaryPosGSig` and `Fin 2`. -/
theorem opG_sup_not_distrib_open_tableau_fin2 :
    let S : Sequent unaryPosGSig (Fin 2) := ⟨.fml .prec (.opG () (fun _ ↦ .sup (.var 0) (.var 1))),
      .fml .succ (.sup (.opG () (fun _ ↦ .var 0)) (.opG () (fun _ ↦ .var 1)))⟩
    (∃ T : TableauTree unaryPosGSig [S], T.IsOpen) ∧ ¬ S.HasClosedTableau :=
  opG_sup_not_distrib_open_tableau () rfl rfl (by decide)

/-- Counterexample showing that tableau soundness-and-completeness requires residual-freeness up to
display equivalence: `twoResidualSequent` has a closed tableau in $\mathrm{T.LE}$ yet fails on
`Fin 3`. -/
theorem errata_twoResidualSequent_hasClosedTableau_fin3 :
    twoResidualSequent.HasClosedTableau ∧ ¬ Sequent.Valid twoUnaryFSig twoResidualSequent :=
  ⟨Sequent.hasClosedTableau_iff_not_dleRefDeriv.mpr
    errata_twoResidualSequent_not_dleRefDeriv_fin3.2.2.1,
   errata_twoResidualSequent_not_dleRefDeriv_fin3.1⟩

private theorem displayStep_of_noResiduals {S₁ S₂ : Sequent L AtProp} (hs : DisplayStep S₁ S₂)
    (hNR : S₁.NoResiduals) :
    (∃ f args Y, S₁ = ⟨.hatF f args, Y⟩) ∨ (∃ g X args, S₁ = ⟨X, .checkG g args⟩) := by
  cases hs with
  | hatFToSharpF f _ args Y => exact Or.inl ⟨f, args, Y, rfl⟩
  | checkGToFlatG g _ X args => exact Or.inr ⟨g, X, args, rfl⟩
  | sharpFToHatF _ _ _ _ _ | flatGToCheckG _ _ _ _ _ => simp at hNR

/-- Counterexample showing that $\top \vdash \bot$ requires $\top_L / \bot_R$ in $\mathrm{T.LE}$:
$\top \vdash \bot$ is neither a clash nor valid nor closed, and every tableau rule with premise
$\top \vdash \bot$ is either `topL` or `botR`. -/
theorem errata_tableau_top_bot :
    let S : Sequent L AtProp := ⟨.fml .prec .top, .fml .succ .bot⟩
    ¬ S.IsTableauClash ∧ ¬ Sequent.Valid L S ∧ ¬ S.HasClosedTableau ∧
      (∀ r : TableauRule (AtProp := AtProp) L, r.premise = S →
        r = .topL (Y := S.rhs) ∨ r = .botR (X := S.lhs)) := by
  intro S; have href : DLERefDeriv L S := .topL (.botR .ax1)
  refine ⟨(fun h ↦ by dsimp only [S] at h; nomatch h), href.not_valid,
    fun hc ↦ Sequent.hasClosedTableau_iff_not_dleRefDeriv.mp hc href, fun r hr ↦ ?_⟩
  cases r with
  | display hs =>
    have hNR : (TableauRule.display hs).premise.NoResiduals := hr ▸ ⟨by simp [S], by simp [S]⟩
    rcases displayStep_of_noResiduals hs hNR with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;>
      · dsimp only [S] at hr; rw [TableauRule.premise, h] at hr; nomatch hr
  | topL => dsimp only [S] at hr; injection hr with _ hY; subst hY; exact Or.inl rfl
  | botR => dsimp only [S] at hr; injection hr with hX _; subst hX; exact Or.inr rfl
  | _ => dsimp only [S] at hr; nomatch hr

/-- Counterexample showing that atomic clashes $p \vdash q$ require $p \neq q$: $p \vdash p$ is
valid, has a closed tableau, and is not a clash. -/
theorem errata_tableau_diag_clash (p : AtProp) :
    Sequent.Valid L ⟨.fml .prec (.var p), .fml .succ (.var p)⟩ ∧
      (⟨.fml .prec (.var p), .fml .succ (.var p)⟩ : Sequent L AtProp).HasClosedTableau ∧
      ¬ (⟨.fml .prec (.var p), .fml .succ (.var p)⟩ : Sequent L AtProp).IsTableauClash := by
  have hd : DLEDeriv L ⟨.fml .prec (.var p), .fml .succ (.var p)⟩ := .idVar p
  exact ⟨hd.valid, (Sequent.dleDeriv_iff_hasClosedTableau_of_noResiduals ⟨by simp, by simp⟩).mp hd,
    fun h ↦ by cases h with | ax4 _ _ hne => exact hne rfl⟩

private theorem actPosPrec {e : Polarity} (he : e = .pos) : Side.act e .prec = .prec := he ▸ rfl
private theorem actPosSucc {e : Polarity} (he : e = .pos) : Side.act e .succ = .succ := he ▸ rfl
private theorem ofPol_pos_mk {e : Polarity} (he : e = .pos)
    (u : Struct L AtProp (Side.act e .prec)) (v : Struct L AtProp (Side.act e .succ)) :
    Sequent.ofPol e u v = Sequent.mk (actPosPrec he ▸ u : Struct L AtProp .prec)
      (actPosSucc he ▸ v : Struct L AtProp .succ) := by subst he; rfl
private theorem cast_prec_symm_cancel {e : Polarity} (he : e = .pos) (X : Struct L AtProp .prec) :
    actPosPrec he ▸ (actPosPrec he).symm ▸ X = X := by subst he; rfl
private theorem cast_fml_pos_prec {e : Polarity} (he : e = .pos) (θ : Formula L AtProp) :
    actPosPrec he ▸ Struct.fml (Side.act e .prec) θ = .fml .prec θ := by subst he; rfl
private theorem clash_noResiduals {T : Sequent L AtProp} (h : T.IsTableauClash) :
    T.NoResiduals := by cases h <;> simp

/-- Counterexample showing that $f_L$ in $\mathrm{T.LE}$ must apply when the passive structure
contains a display-introduced residual: from $S_0 = f(f(p)) \vdash q \vee r$, the unique steps
yield $S_1 = \hat{f}(f(p)) \vdash q \vee r$ and $S_2 = f(p) \vdash \check{f}^\sharp_0(q \vee r)$,
and on $B_2 = [S_2, S_1, S_0]$ every applicable rule has premise $S_2$ (`¬ S₂.NoResiduals`). -/
theorem errata_tableau_opFL_residual (f : F) (hArity : L.arityF f = 1)
    (hEps : L.epsF f ⟨0, by omega⟩ = .pos) (p q r : AtProp) :
    let i₀ : Fin (L.arityF f) := ⟨0, by omega⟩
    let S₀ : Sequent L AtProp :=
      ⟨.fml .prec (.opF f (fun _ ↦ .opF f (fun _ ↦ .var p))), .fml .succ (.sup (.var q) (.var r))⟩
    let S₁ : Sequent L AtProp :=
      ⟨.hatF f (fun k ↦ .fml (Side.act (L.epsF f k) .prec) (.opF f (fun _ ↦ .var p))), S₀.rhs⟩
    let pas₁ : (k : Fin (L.arityF f)) → k ≠ i₀ → Struct L AtProp (Side.act (L.epsF f k) .prec) :=
      fun _ hk ↦ False.elim (hk (by ext; omega))
    let S₂ : Sequent L AtProp := Sequent.ofPol (L.epsF f i₀)
      (.fml (Side.act (L.epsF f i₀) .prec) (.opF f (fun _ ↦ .var p))) (.sharpF f i₀ pas₁ S₀.rhs)
    let B₂ : List (Sequent L AtProp) := [S₂, S₁, S₀]
    S₀.NoResiduals ∧ ¬ Sequent.Valid L S₀ ∧ ¬ S₀.HasClosedTableau ∧
      ¬ S₂.NoResiduals ∧ ¬ IsOpenBranch B₂ ∧
      (∀ rt : TableauRule (AtProp := AtProp) L, rt.ApplicableOn B₂ → rt.premise = S₂) := by
  intro i₀ S₀ S₁ pas₁ S₂ B₂
  have hfin : ∀ k : Fin (L.arityF f), k = i₀ := fun _ ↦ by ext; omega
  have heps : ∀ k : Fin (L.arityF f), L.epsF f k = .pos := fun k ↦ (hfin k).symm ▸ hEps
  have hpasEq : ∀ (g : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)),
      (fun k (_ : k ≠ i₀) ↦ g k) = pas₁ :=
    fun _ ↦ funext fun _ ↦ funext fun hk ↦ False.elim (hk (hfin _))
  let u₀ : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec) :=
    fun k ↦ .fml (Side.act (L.epsF f k) .prec) (.var p)
  have hRef₀ : DLERefDeriv L ⟨.hatF f u₀, .unit .succ⟩ := .hatFBot f u₀ (by simp [u₀]) fun k ↦ by
    have hk := heps k; dsimp only [u₀]; generalize L.epsF f k = e at *; subst hk; exact .ax2 p
  let u₁ : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec) :=
    fun k ↦ (actPosPrec (heps k)).symm ▸ .hatF f u₀
  have hu₁NR : ∀ k, (u₁ k).NoResiduals := fun k ↦ by
    dsimp only [u₁]; generalize heps k = hk; generalize L.epsF f k = e at *; subst hk; simp [u₀]
  have hu₁Red : (Struct.hatF f u₁).IsReducedNonBranching := fun k ↦ by
    dsimp only [u₁]; generalize heps k = hk; generalize L.epsF f k = e at *; subst hk; intro m
    have hm := heps m; dsimp only [u₀]; generalize L.epsF f m = em at *; subst hm; simp
  have hu₁Bot : ∀ k,
      DLERefDeriv L (Sequent.ofPol (L.epsF f k) (u₁ k) (unitCheckBotPol (L.epsF f k))) := fun k ↦ by
    dsimp only [u₁]; generalize heps k = hk; generalize L.epsF f k = e at *; subst hk; exact hRef₀
  have hNoLeaf : ∀ {t} (pos : StructPos (.hatF f u₁) t) (θ : Formula L AtProp),
      pos.substruct = .fml t θ → t = .prec ∧ θ = .var p := by
    intro t pos θ hsub; cases pos with
    | here _ => nomatch hsub
    | hatFChild k rest =>
      rw [StructPos.substruct_hatFChild] at hsub; dsimp only [u₁] at rest hsub
      generalize heps k = hk at rest hsub; generalize L.epsF f k = e at *; subst hk
      revert rest hsub; change ∀ (rest : StructPos (.hatF f u₀) t), rest.substruct = .fml t θ → _
      rintro (_ | ⟨m, rest₂⟩) hsub; · nomatch hsub
      rw [StructPos.substruct_hatFChild] at hsub; dsimp only [u₀] at rest₂ hsub
      have hm := heps m; generalize L.epsF f m = em at *; subst hm
      cases t with
      | prec => rw [rest₂.eq_here_of_fml] at hsub; injection hsub with _ hθ; exact ⟨rfl, hθ.symm⟩
      | succ => exact rest₂.fml_prec_succ_elim.elim
  have hSup : DLERefDeriv L ⟨.hatF f u₁, S₀.rhs⟩ :=
    .supR hu₁Red (.hatFVar f u₁ q hu₁NR hu₁Bot) (.hatFVar f u₁ r hu₁NR hu₁Bot)
      (fun pos _ _ h ↦ nomatch (hNoLeaf pos _ h).2) (fun pos _ _ h ↦ nomatch (hNoLeaf pos _ h).2)
      (fun pos _ _ h ↦ nomatch (hNoLeaf pos _ h).1) (fun pos _ _ h ↦ nomatch (hNoLeaf pos _ h).1)
  let Y₂ : Struct L AtProp .succ := actPosSucc hEps ▸ .sharpF f i₀ pas₁ S₀.rhs
  have hS₂_eq : S₂ = ⟨.fml .prec (.opF f (fun _ ↦ .var p)), Y₂⟩ := by
    dsimp only [S₂, Y₂]; rw [ofPol_pos_mk hEps, cast_fml_pos_prec hEps]
  have hStep₃ : DisplayStep ⟨.hatF f u₁, S₀.rhs⟩ ⟨.hatF f u₀, Y₂⟩ := by
    have hs := DisplayStep.hatFToSharpF f i₀ u₁ S₀.rhs
    rw [hpasEq u₁, ofPol_pos_mk hEps] at hs; dsimp only [u₁] at hs
    rwa [Subsingleton.elim (heps i₀) hEps, cast_prec_symm_cancel hEps] at hs
  have hStep₁₂ : DisplayStep S₁ S₂ := by
    have hs := DisplayStep.hatFToSharpF f i₀
      (fun k ↦ .fml (Side.act (L.epsF f k) .prec) (.opF f (fun _ ↦ .var p))) S₀.rhs
    rwa [hpasEq] at hs
  have hRefS₀ : DLERefDeriv L S₀ :=
    .opFL f _ (.display hStep₁₂.symm (hS₂_eq ▸ .opFL f _ (.display hStep₃ hSup)))
  have hS₂NR : ¬ S₂.NoResiduals := by simp [S₂]
  have hNotOpen : ¬ IsOpenBranch B₂ := by
    rintro ⟨T, hT, hC⟩
    rcases List.mem_cons.mp hT with rfl | hT; · exact hS₂NR (clash_noResiduals hC)
    rcases List.mem_cons.mp hT with rfl | hT; · dsimp only [S₁, S₀] at hC; nomatch hC
    rcases List.mem_singleton.mp hT with rfl; dsimp only [S₀] at hC; nomatch hC
  refine ⟨by simp [S₀], hRefS₀.not_valid,
    fun hc ↦ Sequent.hasClosedTableau_iff_not_dleRefDeriv.mp hc hRefS₀, hS₂NR, hNotOpen, ?_⟩
  intro rt ⟨hPremMem, hExt⟩
  rcases List.mem_cons.mp hPremMem with hEq₂ | hRest; · exact hEq₂
  rcases List.mem_cons.mp hRest with hEq₁ | hRest₀
  · exfalso; have hS₁NR : rt.premise.NoResiduals := hEq₁.symm ▸ (by simp [S₁, S₀])
    dsimp only [S₁, S₀] at hEq₁; cases rt with
    | display hs => cases hs with
      | hatFToSharpF f' i' args' Y' =>
        injection hEq₁ with hl hr; subst hr; injection hl with hf hargs
        subst hf; subst hargs; obtain rfl : i' = i₀ := hfin i'
        obtain ⟨S', hS', hnot⟩ := hExt _ (List.mem_singleton.mpr rfl)
        rcases List.mem_singleton.mp hS' with rfl; rw [hpasEq] at hnot
        exact hnot List.mem_cons_self
      | checkGToFlatG _ _ _ _ => nomatch hEq₁
      | sharpFToHatF _ _ _ _ _ | flatGToCheckG _ _ _ _ _ => simp [TableauRule.premise] at hS₁NR
    | supR _ _ hX =>
      injection hEq₁ with hl _; rw [hl] at hX
      have hi : Formula.IsReducedLeaf (L := L) (Side.act (L.epsF f i₀) .prec)
          (.opF f fun _ ↦ .var p) := by simpa using hX i₀
      rw [hEps] at hi; simp at hi
    | _ => nomatch hEq₁
  · exfalso; rcases List.mem_singleton.mp hRest₀ with hEq₀
    have hS₀NR : rt.premise.NoResiduals := hEq₀.symm ▸ (by simp [S₀])
    dsimp only [S₀] at hEq₀; cases rt with
    | display hs =>
      rcases displayStep_of_noResiduals hs hS₀NR with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;>
        · rw [TableauRule.premise, h] at hEq₀; nomatch hEq₀
    | opFL f' φs' =>
      injection hEq₀ with hl hr; injection hl with _ hop; injection hop with hf hφs
      subst hf; subst hφs; subst hr; obtain ⟨S', hS', hnot⟩ := hExt _ (List.mem_singleton.mpr rfl)
      rcases List.mem_singleton.mp hS' with rfl
      exact hnot (List.mem_cons_of_mem _ List.mem_cons_self)
    | supR _ _ hX => injection hEq₀ with hl _; rw [hl] at hX; simp at hX
    | _ => nomatch hEq₀

/-- Concrete instantiation of `errata_tableau_opFL_residual` on `twoUnaryFSig` and `Fin 3`. -/
theorem errata_tableau_opFL_residual_fin3 :
    let S₀ : Sequent twoUnaryFSig (Fin 3) := ⟨.fml .prec (.opF true fun _ ↦ .opF true fun _ ↦
      .var 0), .fml .succ (.sup (.var 1) (.var 2))⟩
    let S₁ : Sequent twoUnaryFSig (Fin 3) := ⟨.hatF true (fun _ ↦ .fml .prec (.opF true fun _ ↦
      .var 0)), S₀.rhs⟩
    let pas₁ : (k : Fin 1) → k ≠ ⟨0, by decide⟩ → PrecStruct twoUnaryFSig (Fin 3) :=
      fun _ hk ↦ (hk (by ext; omega)).elim
    let S₂ : Sequent twoUnaryFSig (Fin 3) := ⟨.fml .prec (.opF true fun _ ↦ .var 0),
      .sharpF true ⟨0, by decide⟩ pas₁ S₀.rhs⟩
    S₀.NoResiduals ∧ ¬ Sequent.Valid twoUnaryFSig S₀ ∧ ¬ S₀.HasClosedTableau ∧
      ¬ S₂.NoResiduals ∧ ¬ IsOpenBranch [S₂, S₁, S₀] ∧
      (∀ rt : TableauRule (AtProp := Fin 3) twoUnaryFSig,
        rt.ApplicableOn [S₂, S₁, S₀] → rt.premise = S₂) :=
  errata_tableau_opFL_residual true rfl rfl 0 1 2

end ExamplesAndErrata
end Papers.arxiv_2605_24717
