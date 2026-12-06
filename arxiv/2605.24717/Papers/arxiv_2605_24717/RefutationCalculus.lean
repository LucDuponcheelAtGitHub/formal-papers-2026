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

public import Papers.arxiv_2605_24717.Syntax

/-!
# Signed Generation Trees, Structural Positions, and the Refutation Calculus $\mathrm{D.LE}^r$

This module formalizes signed generation trees and branching sequents, displayable structural
positions and contexts (with the four-case display decomposition of residual-free sequents), and
the refutation display calculus $\mathrm{D.LE}^r$ from `arXiv:2605.24717`, proved under standard
Lean axioms. It also formalizes the worked derivations and side-condition necessity witnesses
from Section 3 together with counterexamples for literal unguarded readings of $\mathrm{Ax}4$,
$\wedge_L$, and $\vee_R$.

## Main declarations

- `Papers.arxiv_2605_24717.Formula.IsBranching`, `Papers.arxiv_2605_24717.Struct.IsBranching`,
  and `Papers.arxiv_2605_24717.Sequent.IsBranching`: branching predicates via signed generation
  trees.
- `Papers.arxiv_2605_24717.Formula.IsReducedLeaf`,
  `Papers.arxiv_2605_24717.Struct.IsReducedNonBranching`, and
  `Papers.arxiv_2605_24717.Sequent.IsReducedNonBranching`: strengthened non-branching predicates
  excluding residuals and displayable $+\vee, +f, +\top$ or $-\wedge, -g, -\bot$ leaves.
- `Papers.arxiv_2605_24717.Sequent.bySide` and `Papers.arxiv_2605_24717.StructPos`: side-indexed
  sequent assembly, displayable structural positions, replacement, residual display contexts,
  finite enumeration (`Struct.allPos`), and the four-case characterization of display equivalence
  (`DisplayEquiv.decomp_of_noResiduals`, `DisplayEquiv.four_cases_of_noResiduals`).
- `Papers.arxiv_2605_24717.DLERefDeriv`: the refutation display calculus $\mathrm{D.LE}^r$ and
  its display invariance (`DLERefDeriv.displayEquiv_iff`).
- `Papers.arxiv_2605_24717.opG_sup_not_distrib_refDeriv`,
  `Papers.arxiv_2605_24717.opG_inf_distrib_cutFreeDeriv`,
  `Papers.arxiv_2605_24717.errata_ax4_diag_cutFreeDeriv`,
  `Papers.arxiv_2605_24717.errata_infL_empty_fin3`, and
  `Papers.arxiv_2605_24717.errata_infL_opG_fin3`: worked derivations and counterexamples.

## Source correspondence

- Section 3, Definition 3 (`def:branching`): `Formula.IsBranching`, `Struct.IsBranching`,
  `Sequent.IsBranching`.
- Section 3, Rules of $\mathrm{D.LE}^r$ and Section 4, Theorem 2 (`th:refutationcomplete`):
  `Formula.IsReducedLeaf`, `Struct.IsReducedNonBranching`, `DLERefDeriv`.
- Section 3, Examples 1 and 2: `unaryPosGSig`, `opG_sup_not_distrib_refDeriv`,
  `opG_sup_not_distrib_refDeriv_fin2`, `opG_inf_distrib_cutFreeDeriv`,
  `opG_inf_branching_premises_refDeriv`, `checkG_inf_isBranching`, `sharpF_opF_not_noResiduals`.
- Section 4 (`eq:1`–`eq:4` display decomposition): `StructPos`, `StructPos.displayEquiv_replace`,
  `DisplayEquiv.decomp_of_noResiduals`, `DisplayEquiv.four_cases_of_noResiduals`.

## Formalization Notes

- Section 3, initial rule $\mathrm{Ax}4$ (`arXiv:2605.24717`): printed as $p \nvdash q$ without
  $p \neq q$ (used with distinct atoms in Theorem 2). Since $p \vdash p$ is derivable in
  $\underline{\mathrm{D.LE}}$ (`errata_ax4_diag_cutFreeDeriv`), `DLERefDeriv.ax4` requires `p ≠ q`.
- Section 3, lattice rules $\wedge_L$ and $\vee_R$ (`arXiv:2605.24717`): first, if $I, J$ are not
  exhaustive ($I = J = \emptyset$), $p \wedge q \vdash (p \wedge q) \vee r$ is cut-free derivable
  while both $p \nvdash (p \wedge q) \vee r$ and $q \nvdash (p \wedge q) \vee r$ are derivable in
  $\mathrm{D.LE}^r$ (`errata_infL_empty_fin3`). Second, even with exhaustive structural $+\wedge /
  -\vee$ replacement, for unary monotone $g$, $g(p) \wedge g(q) \vdash g((p \wedge q) \vee r)$ is
  cut-free derivable while $g((p \wedge q) \vee r)$ is residual-free, non-branching under
  Definition 3, and has no $+\wedge / -\vee$ structural positions, yet both $g(p)$ and $g(q)$
  refute against it (`errata_infL_opG_fin3`). Thus `DLERefDeriv.infL` and `DLERefDeriv.supR`
  require `Struct.IsReducedNonBranching` and quantify over all $+\wedge / -\vee$ positions.
-/

public section

namespace Papers.arxiv_2605_24717

/-! ### Signed generation trees, branching, and reduced non-branching -/

/-- Branching predicate on a signed formula (`Side.prec` for $+$, `Side.succ` for $-$): true iff
its signed generation tree contains a $+\vee$ or $-\wedge$ node whose proper ancestors all lie in
$\{+f \mid f \in \mathcal{F}\} \cup \{-g \mid g \in \mathcal{G}\}$. -/
@[expose] def Formula.IsBranching {F G AtProp : Type*} {L : LESignature F G} :
    Side → Formula L AtProp → Prop
  | .prec, .sup _ _ => True
  | .prec, .opF f args => ∃ k, Formula.IsBranching (Side.act (L.epsF f k) .prec) (args k)
  | .prec, .var _ | .prec, .bot | .prec, .top | .prec, .inf _ _ | .prec, .opG _ _ => False
  | .succ, .inf _ _ => True
  | .succ, .opG g args => ∃ k, Formula.IsBranching (Side.act (L.epsG g k) .succ) (args k)
  | .succ, .var _ | .succ, .bot | .succ, .top | .succ, .sup _ _ | .succ, .opF _ _ => False

/-- Branching predicate on a display structure (`s = .prec` for $+$, `s = .succ` for $-$): true iff
its signed generation tree contains a $+\vee$ or $-\wedge$ node whose proper ancestors all lie in
$\{+f, +\hat{f} \mid f \in \mathcal{F}\} \cup \{-g, -\check{g} \mid g \in \mathcal{G}\}$. -/
@[expose] def Struct.IsBranching {F G AtProp : Type*} {L : LESignature F G} :
    ∀ {s : Side}, Struct L AtProp s → Prop
  | _, .fml s φ => Formula.IsBranching s φ
  | _, .unit _ => False
  | _, .hatF _ args | _, .checkG _ args => ∃ k, (args k).IsBranching
  | _, .sharpF _ _ _ _ | _, .flatG _ _ _ _ => False

/-- A sequent $\Pi \vdash \Sigma$ is branching iff either $\Pi$ or $\Sigma$ is branching. -/
@[expose] def Sequent.IsBranching {F G AtProp : Type*} {L : LESignature F G}
    (S : Sequent L AtProp) : Prop := S.lhs.IsBranching ∨ S.rhs.IsBranching

/-- Reduced formula leaf predicate: at precedent sign (`prec`, $+$), excludes $\vee$, $f \in
\mathcal{F}$, and $\top$; at succedent sign (`succ`, $-$), excludes $\wedge$, $g \in \mathcal{G}$,
and $\bot$. -/
@[expose] def Formula.IsReducedLeaf {F G AtProp : Type*} {L : LESignature F G} :
    Side → Formula L AtProp → Prop
  | .prec, .var _ | .prec, .bot | .prec, .inf _ _ | .prec, .opG _ _ => True
  | .prec, .top | .prec, .sup _ _ | .prec, .opF _ _ => False
  | .succ, .var _ | .succ, .top | .succ, .sup _ _ | .succ, .opF _ _ => True
  | .succ, .bot | .succ, .inf _ _ | .succ, .opG _ _ => False

/-- Strengthened non-branching predicate on structures: residual-free and every formula leaf is
reduced at its inherited sequent side (excluding displayable $+\vee, +f, +\top$ and
$-\wedge, -g, -\bot$). -/
@[expose] def Struct.IsReducedNonBranching {F G AtProp : Type*} {L : LESignature F G} :
    ∀ {s : Side}, Struct L AtProp s → Prop
  | _, .fml s φ => Formula.IsReducedLeaf s φ
  | _, .unit _ => True
  | _, .hatF _ args | _, .checkG _ args => ∀ k, (args k).IsReducedNonBranching
  | _, .sharpF _ _ _ _ | _, .flatG _ _ _ _ => False

/-- A sequent is reduced non-branching iff both sides are reduced non-branching. -/
@[expose] def Sequent.IsReducedNonBranching {F G AtProp : Type*} {L : LESignature F G}
    (S : Sequent L AtProp) : Prop := S.lhs.IsReducedNonBranching ∧ S.rhs.IsReducedNonBranching

section BranchingAPI
variable {F G AtProp : Type*} {L : LESignature F G}

@[simp] theorem Formula.isBranching_prec_sup (φ ψ : Formula L AtProp) :
    Formula.IsBranching .prec (.sup φ ψ) := trivial
@[simp] theorem Formula.isBranching_prec_opF (f : F) (args : Fin (L.arityF f) → Formula L AtProp) :
    Formula.IsBranching .prec (.opF f args) ↔
      ∃ k, Formula.IsBranching (Side.act (L.epsF f k) .prec) (args k) := Iff.rfl
@[simp] theorem Formula.not_isBranching_prec_var (p : AtProp) :
    ¬ Formula.IsBranching .prec (.var p : Formula L AtProp) := id
@[simp] theorem Formula.not_isBranching_prec_bot :
    ¬ Formula.IsBranching .prec (.bot : Formula L AtProp) := id
@[simp] theorem Formula.not_isBranching_prec_top :
    ¬ Formula.IsBranching .prec (.top : Formula L AtProp) := id
@[simp] theorem Formula.not_isBranching_prec_inf (φ ψ : Formula L AtProp) :
    ¬ Formula.IsBranching .prec (.inf φ ψ) := id
@[simp] theorem Formula.not_isBranching_prec_opG (g : G)
    (args : Fin (L.arityG g) → Formula L AtProp) : ¬ Formula.IsBranching .prec (.opG g args) := id
@[simp] theorem Formula.isBranching_succ_inf (φ ψ : Formula L AtProp) :
    Formula.IsBranching .succ (.inf φ ψ) := trivial
@[simp] theorem Formula.isBranching_succ_opG (g : G) (args : Fin (L.arityG g) → Formula L AtProp) :
    Formula.IsBranching .succ (.opG g args) ↔
      ∃ k, Formula.IsBranching (Side.act (L.epsG g k) .succ) (args k) := Iff.rfl
@[simp] theorem Formula.not_isBranching_succ_var (p : AtProp) :
    ¬ Formula.IsBranching .succ (.var p : Formula L AtProp) := id
@[simp] theorem Formula.not_isBranching_succ_bot :
    ¬ Formula.IsBranching .succ (.bot : Formula L AtProp) := id
@[simp] theorem Formula.not_isBranching_succ_top :
    ¬ Formula.IsBranching .succ (.top : Formula L AtProp) := id
@[simp] theorem Formula.not_isBranching_succ_sup (φ ψ : Formula L AtProp) :
    ¬ Formula.IsBranching .succ (.sup φ ψ) := id
@[simp] theorem Formula.not_isBranching_succ_opF (f : F)
    (args : Fin (L.arityF f) → Formula L AtProp) : ¬ Formula.IsBranching .succ (.opF f args) := id

@[simp] theorem Struct.isBranching_fml (s : Side) (φ : Formula L AtProp) :
    (Struct.fml s φ).IsBranching ↔ Formula.IsBranching s φ := Iff.rfl
@[simp] theorem Struct.not_isBranching_unit (s : Side) :
    ¬ (Struct.unit s : Struct L AtProp s).IsBranching := id
@[simp] theorem Struct.isBranching_hatF (f : F)
    (args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)) :
    (Struct.hatF f args).IsBranching ↔ ∃ k, (args k).IsBranching := Iff.rfl
@[simp] theorem Struct.isBranching_checkG (g : G)
    (args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)) :
    (Struct.checkG g args).IsBranching ↔ ∃ k, (args k).IsBranching := Iff.rfl
@[simp] theorem Struct.not_isBranching_sharpF (f : F) (i : Fin (L.arityF f))
    (pas : (k : Fin (L.arityF f)) → k ≠ i → Struct L AtProp (Side.act (L.epsF f k) .prec))
    (act : SuccStruct L AtProp) : ¬ (Struct.sharpF f i pas act).IsBranching := id
@[simp] theorem Struct.not_isBranching_flatG (g : G) (j : Fin (L.arityG g))
    (pas : (k : Fin (L.arityG g)) → k ≠ j → Struct L AtProp (Side.act (L.epsG g k) .succ))
    (act : PrecStruct L AtProp) : ¬ (Struct.flatG g j pas act).IsBranching := id
@[simp] theorem Sequent.isBranching_mk (X : PrecStruct L AtProp) (Y : SuccStruct L AtProp) :
    (Sequent.mk X Y).IsBranching ↔ X.IsBranching ∨ Y.IsBranching := Iff.rfl

/-- Decidability of `Formula.IsBranching`. -/
@[expose] def Formula.decidableIsBranching :
    (s : Side) → (φ : Formula L AtProp) → Decidable (Formula.IsBranching s φ)
  | .prec, .sup _ _ | .succ, .inf _ _ => isTrue trivial
  | .prec, .opF f args =>
    @Fintype.decidableExistsFintype _ _
      (fun k ↦ Formula.decidableIsBranching (Side.act (L.epsF f k) .prec) (args k)) _
  | .succ, .opG g args =>
    @Fintype.decidableExistsFintype _ _
      (fun k ↦ Formula.decidableIsBranching (Side.act (L.epsG g k) .succ) (args k)) _
  | .prec, .var _ | .prec, .bot | .prec, .top | .prec, .inf _ _ | .prec, .opG _ _
  | .succ, .var _ | .succ, .bot | .succ, .top | .succ, .sup _ _ | .succ, .opF _ _ => isFalse id

instance instDecidableFormulaIsBranching (s : Side) (φ : Formula L AtProp) :
    Decidable (Formula.IsBranching s φ) := Formula.decidableIsBranching s φ

/-- Decidability of `Struct.IsBranching`. -/
@[expose] def Struct.decidableIsBranching :
    ∀ {s : Side} (U : Struct L AtProp s), Decidable U.IsBranching
  | _, .fml s φ => Formula.decidableIsBranching s φ
  | _, .hatF _ args | _, .checkG _ args =>
    @Fintype.decidableExistsFintype _ _ (fun k ↦ Struct.decidableIsBranching (args k)) _
  | _, .unit _ | _, .sharpF _ _ _ _ | _, .flatG _ _ _ _ => isFalse id

instance instDecidableStructIsBranching {s : Side} (U : Struct L AtProp s) :
    Decidable U.IsBranching := Struct.decidableIsBranching U
instance instDecidableSequentIsBranching (S : Sequent L AtProp) : Decidable S.IsBranching :=
  instDecidableOr

@[simp] theorem Formula.isReducedLeaf_prec_var (p : AtProp) :
    Formula.IsReducedLeaf .prec (.var p : Formula L AtProp) := trivial
@[simp] theorem Formula.isReducedLeaf_prec_bot :
    Formula.IsReducedLeaf .prec (.bot : Formula L AtProp) := trivial
@[simp] theorem Formula.isReducedLeaf_prec_inf (φ ψ : Formula L AtProp) :
    Formula.IsReducedLeaf .prec (.inf φ ψ) := trivial
@[simp] theorem Formula.isReducedLeaf_prec_opG (g : G)
    (args : Fin (L.arityG g) → Formula L AtProp) :
    Formula.IsReducedLeaf .prec (.opG g args) := trivial
@[simp] theorem Formula.not_isReducedLeaf_prec_top :
    ¬ Formula.IsReducedLeaf .prec (.top : Formula L AtProp) := id
@[simp] theorem Formula.not_isReducedLeaf_prec_sup (φ ψ : Formula L AtProp) :
    ¬ Formula.IsReducedLeaf .prec (.sup φ ψ) := id
@[simp] theorem Formula.not_isReducedLeaf_prec_opF (f : F)
    (args : Fin (L.arityF f) → Formula L AtProp) :
    ¬ Formula.IsReducedLeaf .prec (.opF f args) := id
@[simp] theorem Formula.isReducedLeaf_succ_var (p : AtProp) :
    Formula.IsReducedLeaf .succ (.var p : Formula L AtProp) := trivial
@[simp] theorem Formula.isReducedLeaf_succ_top :
    Formula.IsReducedLeaf .succ (.top : Formula L AtProp) := trivial
@[simp] theorem Formula.isReducedLeaf_succ_sup (φ ψ : Formula L AtProp) :
    Formula.IsReducedLeaf .succ (.sup φ ψ) := trivial
@[simp] theorem Formula.isReducedLeaf_succ_opF (f : F)
    (args : Fin (L.arityF f) → Formula L AtProp) :
    Formula.IsReducedLeaf .succ (.opF f args) := trivial
@[simp] theorem Formula.not_isReducedLeaf_succ_bot :
    ¬ Formula.IsReducedLeaf .succ (.bot : Formula L AtProp) := id
@[simp] theorem Formula.not_isReducedLeaf_succ_inf (φ ψ : Formula L AtProp) :
    ¬ Formula.IsReducedLeaf .succ (.inf φ ψ) := id
@[simp] theorem Formula.not_isReducedLeaf_succ_opG (g : G)
    (args : Fin (L.arityG g) → Formula L AtProp) :
    ¬ Formula.IsReducedLeaf .succ (.opG g args) := id

@[simp] theorem Struct.isReducedNonBranching_fml (s : Side) (φ : Formula L AtProp) :
    (Struct.fml s φ).IsReducedNonBranching ↔ Formula.IsReducedLeaf s φ := Iff.rfl
@[simp] theorem Struct.isReducedNonBranching_unit (s : Side) :
    (Struct.unit s : Struct L AtProp s).IsReducedNonBranching := trivial
@[simp] theorem Struct.isReducedNonBranching_hatF (f : F)
    (args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)) :
    (Struct.hatF f args).IsReducedNonBranching ↔ ∀ k, (args k).IsReducedNonBranching := Iff.rfl
@[simp] theorem Struct.isReducedNonBranching_checkG (g : G)
    (args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)) :
    (Struct.checkG g args).IsReducedNonBranching ↔ ∀ k, (args k).IsReducedNonBranching := Iff.rfl
@[simp] theorem Struct.not_isReducedNonBranching_sharpF (f : F) (i : Fin (L.arityF f))
    (pas : (k : Fin (L.arityF f)) → k ≠ i → Struct L AtProp (Side.act (L.epsF f k) .prec))
    (act : SuccStruct L AtProp) : ¬ (Struct.sharpF f i pas act).IsReducedNonBranching := id
@[simp] theorem Struct.not_isReducedNonBranching_flatG (g : G) (j : Fin (L.arityG g))
    (pas : (k : Fin (L.arityG g)) → k ≠ j → Struct L AtProp (Side.act (L.epsG g k) .succ))
    (act : PrecStruct L AtProp) : ¬ (Struct.flatG g j pas act).IsReducedNonBranching := id
@[simp] theorem Sequent.isReducedNonBranching_mk (X : PrecStruct L AtProp)
    (Y : SuccStruct L AtProp) :
    (Sequent.mk X Y).IsReducedNonBranching ↔ X.IsReducedNonBranching ∧ Y.IsReducedNonBranching :=
  Iff.rfl

/-- Decidability of `Formula.IsReducedLeaf`. -/
@[expose] def Formula.decidableIsReducedLeaf :
    (s : Side) → (φ : Formula L AtProp) → Decidable (Formula.IsReducedLeaf s φ)
  | .prec, .var _ | .prec, .bot | .prec, .inf _ _ | .prec, .opG _ _
  | .succ, .var _ | .succ, .top | .succ, .sup _ _ | .succ, .opF _ _ => isTrue trivial
  | .prec, .top | .prec, .sup _ _ | .prec, .opF _ _
  | .succ, .bot | .succ, .inf _ _ | .succ, .opG _ _ => isFalse id

instance instDecidableFormulaIsReducedLeaf (s : Side) (φ : Formula L AtProp) :
    Decidable (Formula.IsReducedLeaf s φ) := Formula.decidableIsReducedLeaf s φ

/-- Decidability of `Struct.IsReducedNonBranching`. -/
@[expose] def Struct.decidableIsReducedNonBranching :
    ∀ {s : Side} (U : Struct L AtProp s), Decidable U.IsReducedNonBranching
  | _, .fml s φ => Formula.decidableIsReducedLeaf s φ
  | _, .unit _ => isTrue trivial
  | _, .hatF _ args | _, .checkG _ args =>
    @Fintype.decidableForallFintype _ _
      (fun k ↦ Struct.decidableIsReducedNonBranching (args k)) _
  | _, .sharpF _ _ _ _ | _, .flatG _ _ _ _ => isFalse id

instance instDecidableStructIsReducedNonBranching {s : Side} (U : Struct L AtProp s) :
    Decidable U.IsReducedNonBranching := Struct.decidableIsReducedNonBranching U
instance instDecidableSequentIsReducedNonBranching (S : Sequent L AtProp) :
    Decidable S.IsReducedNonBranching := instDecidableAnd

/-- Every reduced formula leaf is non-branching. -/
theorem Formula.not_isBranching_of_isReducedLeaf {s : Side} {φ : Formula L AtProp}
    (h : Formula.IsReducedLeaf s φ) : ¬ Formula.IsBranching s φ := by
  cases s <;> cases φ <;> simp_all

/-- Every reduced non-branching structure is non-branching. -/
theorem Struct.not_isBranching_of_isReducedNonBranching {s : Side} {U : Struct L AtProp s}
    (h : U.IsReducedNonBranching) : ¬ U.IsBranching := by
  induction U with
  | fml _ _ => exact Formula.not_isBranching_of_isReducedLeaf h
  | unit _ | sharpF _ _ _ _ | flatG _ _ _ _ => exact id
  | hatF _ _ ih | checkG _ _ ih => rintro ⟨k, hk⟩; exact ih k (h k) hk

/-- Every reduced non-branching structure is residual-free. -/
theorem Struct.noResiduals_of_isReducedNonBranching {s : Side} {U : Struct L AtProp s}
    (h : U.IsReducedNonBranching) : U.NoResiduals := by
  induction U with
  | fml _ _ | unit _ => trivial
  | hatF _ _ ih | checkG _ _ ih => exact fun k ↦ ih k (h k)
  | sharpF _ _ _ _ | flatG _ _ _ _ => exact False.elim h

/-- Every reduced non-branching sequent is non-branching. -/
theorem Sequent.not_isBranching_of_isReducedNonBranching {S : Sequent L AtProp}
    (h : S.IsReducedNonBranching) : ¬ S.IsBranching := by
  rintro (hl | hr)
  · exact Struct.not_isBranching_of_isReducedNonBranching h.1 hl
  · exact Struct.not_isBranching_of_isReducedNonBranching h.2 hr

/-- Every reduced non-branching sequent is residual-free. -/
theorem Sequent.noResiduals_of_isReducedNonBranching {S : Sequent L AtProp}
    (h : S.IsReducedNonBranching) : S.NoResiduals :=
  ⟨Struct.noResiduals_of_isReducedNonBranching h.1,
    Struct.noResiduals_of_isReducedNonBranching h.2⟩

end BranchingAPI

/-! ### Structural positions, display contexts, and four-case display decomposition -/

/-- Assembles a sequent from a structure on side `s` and an opposite structure on side `s.flip`. -/
@[expose] def Sequent.bySide {F G AtProp : Type*} {L : LESignature F G} :
    (s : Side) → Struct L AtProp s → Struct L AtProp s.flip → Sequent L AtProp
  | .prec, X, Y => ⟨X, Y⟩
  | .succ, Y, X => ⟨X, Y⟩

/-- Path to a displayable substructure of side `t` inside a structure `U` of side `s` (traversing
only primitive structural connectives $\hat{f}$ and $\check{g}$). -/
inductive StructPos {F G AtProp : Type*} {L : LESignature F G} :
    ∀ {s : Side}, Struct L AtProp s → Side → Type _ where
  | here {s : Side} (U : Struct L AtProp s) : StructPos U s
  | hatFChild {f : F}
      {args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)}
      (i : Fin (L.arityF f)) {t : Side} (rest : StructPos (args i) t) :
      StructPos (.hatF f args) t
  | checkGChild {g : G}
      {args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)}
      (j : Fin (L.arityG g)) {t : Side} (rest : StructPos (args j) t) :
      StructPos (.checkG g args) t

/-- Extracts the substructure at position `p`. -/
@[expose] def StructPos.substruct {F G AtProp : Type*} {L : LESignature F G}
    {s t : Side} {U : Struct L AtProp s} : StructPos U t → Struct L AtProp t
  | .here U => U
  | .hatFChild _ rest | .checkGChild _ rest => rest.substruct

/-- Replaces the substructure at position `p` in `U` with `V`
($\Upsilon[\Upsilon'' / \Upsilon']$). -/
@[expose] def StructPos.replace {F G AtProp : Type*} {L : LESignature F G}
    {s t : Side} {U : Struct L AtProp s} :
    StructPos U t → Struct L AtProp t → Struct L AtProp s
  | .here _, V => V
  | @StructPos.hatFChild _ _ _ _ f args i _ rest, V =>
    .hatF f (plugF i (fun k _ ↦ args k) (rest.replace V))
  | @StructPos.checkGChild _ _ _ _ g args j _ rest, V =>
    .checkG g (plugG j (fun k _ ↦ args k) (rest.replace V))

/-- Builds the opposite-side residual context displaying position `p` against `opp`. -/
@[expose] def StructPos.context {F G AtProp : Type*} {L : LESignature F G}
    {s t : Side} {U : Struct L AtProp s} :
    StructPos U t → Struct L AtProp s.flip → Struct L AtProp t.flip
  | .here _, opp => opp
  | @StructPos.hatFChild _ _ _ _ f args i _ rest, opp =>
    rest.context ((Side.flip_act (L.epsF f i) .prec).symm ▸ .sharpF f i (fun k _ ↦ args k) opp)
  | @StructPos.checkGChild _ _ _ _ g args j _ rest, opp =>
    rest.context ((Side.flip_act (L.epsG g j) .succ).symm ▸ .flatG g j (fun k _ ↦ args k) opp)

/-- The sequent displaying `p.substruct` on side `t` against `p.context opp`. -/
@[expose] def StructPos.dispSequent {F G AtProp : Type*} {L : LESignature F G}
    {s t : Side} {U : Struct L AtProp s}
    (p : StructPos U t) (opp : Struct L AtProp s.flip) : Sequent L AtProp :=
  Sequent.bySide t p.substruct (p.context opp)

/-- Boolean test whether a structural position is the root position `here`. -/
@[expose] def StructPos.isHere {F G AtProp : Type*} {L : LESignature F G}
    {s t : Side} {U : Struct L AtProp s} : StructPos U t → Bool
  | .here _ => true
  | .hatFChild _ _ | .checkGChild _ _ => false

/-- Finite enumeration of all displayable structural positions inside `U`. -/
@[expose] def Struct.allPos {F G AtProp : Type*} {L : LESignature F G} :
    ∀ {s : Side} (U : Struct L AtProp s), List (Σ t, StructPos U t)
  | s, .fml _ φ => [⟨s, .here (.fml s φ)⟩]
  | s, .unit _ => [⟨s, .here (.unit s)⟩]
  | _, .hatF f args =>
    ⟨.prec, .here (.hatF f args)⟩ ::
      (List.finRange (L.arityF f)).flatMap fun i ↦
        (args i).allPos.map fun ⟨t, rest⟩ ↦ ⟨t, .hatFChild i rest⟩
  | _, .checkG g args =>
    ⟨.succ, .here (.checkG g args)⟩ ::
      (List.finRange (L.arityG g)).flatMap fun j ↦
        (args j).allPos.map fun ⟨t, rest⟩ ↦ ⟨t, .checkGChild j rest⟩
  | _, .sharpF f i pas act => [⟨_, .here (.sharpF f i pas act)⟩]
  | _, .flatG g j pas act => [⟨_, .here (.flatG g j pas act)⟩]

section StructPosAPI
variable {F G AtProp : Type*} {L : LESignature F G}

@[simp] theorem Sequent.bySide_prec (X : PrecStruct L AtProp) (Y : SuccStruct L AtProp) :
    Sequent.bySide .prec X Y = ⟨X, Y⟩ := rfl
@[simp] theorem Sequent.bySide_succ (Y : SuccStruct L AtProp) (X : PrecStruct L AtProp) :
    Sequent.bySide .succ Y X = ⟨X, Y⟩ := rfl
@[simp] theorem Sequent.complexity_bySide (s : Side)
    (U : Struct L AtProp s) (V : Struct L AtProp s.flip) :
    (Sequent.bySide s U V).complexity = U.complexity + V.complexity := by
  cases s <;> [rfl; exact Nat.add_comm _ _]
@[simp] theorem Sequent.noResiduals_bySide (s : Side)
    (U : Struct L AtProp s) (V : Struct L AtProp s.flip) :
    (Sequent.bySide s U V).NoResiduals ↔ U.NoResiduals ∧ V.NoResiduals := by
  cases s <;> [exact Iff.rfl; exact and_comm]

/-- Connects `Sequent.bySide` at `Side.act e .prec` with `Sequent.ofPol`. -/
theorem Sequent.bySide_act_prec (e : Polarity)
    (u : Struct L AtProp (Side.act e .prec)) (v : Struct L AtProp (Side.act e .succ)) :
    Sequent.bySide (Side.act e .prec) u ((Side.flip_act e .prec).symm ▸ v) =
      Sequent.ofPol e u v := by cases e <;> rfl

/-- Connects `Sequent.bySide` at `Side.act e .succ` with `Sequent.ofPol`. -/
theorem Sequent.bySide_act_succ (e : Polarity)
    (x : Struct L AtProp (Side.act e .prec)) (y : Struct L AtProp (Side.act e .succ)) :
    Sequent.bySide (Side.act e .succ) y ((Side.flip_act e .succ).symm ▸ x) =
      Sequent.ofPol e x y := by cases e <;> rfl

@[simp] theorem StructPos.substruct_here {s : Side} (U : Struct L AtProp s) :
    (StructPos.here U).substruct = U := rfl
@[simp] theorem StructPos.substruct_hatFChild {f : F}
    {args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)}
    (i : Fin (L.arityF f)) {t : Side} (rest : StructPos (args i) t) :
    (StructPos.hatFChild i rest).substruct = rest.substruct := rfl
@[simp] theorem StructPos.substruct_checkGChild {g : G}
    {args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)}
    (j : Fin (L.arityG g)) {t : Side} (rest : StructPos (args j) t) :
    (StructPos.checkGChild j rest).substruct = rest.substruct := rfl
@[simp] theorem StructPos.replace_here {s : Side} (U V : Struct L AtProp s) :
    (StructPos.here U).replace V = V := rfl
@[simp] theorem StructPos.replace_hatFChild {f : F}
    {args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)}
    (i : Fin (L.arityF f)) {t : Side} (rest : StructPos (args i) t) (V : Struct L AtProp t) :
    (StructPos.hatFChild i rest).replace V =
      .hatF f (plugF i (fun k _ ↦ args k) (rest.replace V)) := rfl
@[simp] theorem StructPos.replace_checkGChild {g : G}
    {args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)}
    (j : Fin (L.arityG g)) {t : Side} (rest : StructPos (args j) t) (V : Struct L AtProp t) :
    (StructPos.checkGChild j rest).replace V =
      .checkG g (plugG j (fun k _ ↦ args k) (rest.replace V)) := rfl
@[simp] theorem StructPos.context_here {s : Side} (U : Struct L AtProp s)
    (opp : Struct L AtProp s.flip) : (StructPos.here U).context opp = opp := rfl
@[simp] theorem StructPos.context_hatFChild {f : F}
    {args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)}
    (i : Fin (L.arityF f)) {t : Side} (rest : StructPos (args i) t)
    (opp : Struct L AtProp .succ) :
    (StructPos.hatFChild i rest).context opp =
      rest.context ((Side.flip_act (L.epsF f i) .prec).symm ▸
        .sharpF f i (fun k _ ↦ args k) opp) := rfl
@[simp] theorem StructPos.context_checkGChild {g : G}
    {args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)}
    (j : Fin (L.arityG g)) {t : Side} (rest : StructPos (args j) t)
    (opp : Struct L AtProp .prec) :
    (StructPos.checkGChild j rest).context opp =
      rest.context ((Side.flip_act (L.epsG g j) .succ).symm ▸
        .flatG g j (fun k _ ↦ args k) opp) := rfl
@[simp] theorem StructPos.isHere_here {s : Side} (U : Struct L AtProp s) :
    (StructPos.here U).isHere = true := rfl
@[simp] theorem StructPos.isHere_hatFChild {f : F}
    {args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)}
    (i : Fin (L.arityF f)) {t : Side} (rest : StructPos (args i) t) :
    (StructPos.hatFChild i rest).isHere = false := rfl
@[simp] theorem StructPos.isHere_checkGChild {g : G}
    {args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)}
    (j : Fin (L.arityG g)) {t : Side} (rest : StructPos (args j) t) :
    (StructPos.checkGChild j rest).isHere = false := rfl

/-- Completeness of `Struct.allPos`: every structural position appears in `U.allPos`. -/
theorem Struct.mem_allPos {s t : Side} {U : Struct L AtProp s} (p : StructPos U t) :
    (⟨t, p⟩ : Σ t', StructPos U t') ∈ U.allPos := by
  induction p with
  | here U => cases U <;> simp [Struct.allPos]
  | hatFChild i rest ih =>
    simp only [Struct.allPos, List.mem_cons, List.mem_flatMap, List.mem_map]
    exact Or.inr ⟨i, List.mem_finRange i, ⟨_, rest⟩, ih, rfl⟩
  | checkGChild j rest ih =>
    simp only [Struct.allPos, List.mem_cons, List.mem_flatMap, List.mem_map]
    exact Or.inr ⟨j, List.mem_finRange j, ⟨_, rest⟩, ih, rfl⟩

/-- Replacing `p.substruct` at `p` yields the original structure `U`. -/
@[simp] theorem StructPos.replace_substruct {s t : Side} {U : Struct L AtProp s}
    (p : StructPos U t) : p.replace p.substruct = U := by
  induction p with | here _ => rfl | hatFChild _ _ ih | checkGChild _ _ ih => simp [ih]

/-- Every substructure of a residual-free structure is residual-free. -/
theorem StructPos.noResiduals_substruct {s t : Side} {U : Struct L AtProp s}
    (p : StructPos U t) (hU : U.NoResiduals) : p.substruct.NoResiduals := by
  induction p with | here _ => exact hU | hatFChild i _ ih | checkGChild i _ ih => exact ih (hU i)

/-- Replacing a substructure of a residual-free structure by a residual-free structure preserves
`NoResiduals`. -/
theorem StructPos.noResiduals_replace {s t : Side} {U : Struct L AtProp s}
    (p : StructPos U t) {V : Struct L AtProp t} (hU : U.NoResiduals) (hV : V.NoResiduals) :
    (p.replace V).NoResiduals := by
  induction p with
  | here _ => exact hV
  | hatFChild i _ ih =>
    intro k; by_cases hk : k = i <;> [subst hk; skip]
    · simpa using ih (hU k) hV
    · simpa [hk] using hU k
  | checkGChild j _ ih =>
    intro k; by_cases hk : k = j <;> [subst hk; skip]
    · simpa using ih (hU k) hV
    · simpa [hk] using hU k

/-- Every substructure of a reduced non-branching structure is reduced non-branching. -/
theorem StructPos.isReducedNonBranching_substruct {s t : Side} {U : Struct L AtProp s}
    (p : StructPos U t) (hU : U.IsReducedNonBranching) : p.substruct.IsReducedNonBranching := by
  induction p with | here _ => exact hU | hatFChild i _ ih | checkGChild i _ ih => exact ih (hU i)

/-- Replacing a substructure in a reduced non-branching structure by a reduced non-branching
structure preserves `IsReducedNonBranching`. -/
theorem StructPos.isReducedNonBranching_replace {s t : Side} {U : Struct L AtProp s}
    (p : StructPos U t) {V : Struct L AtProp t}
    (hU : U.IsReducedNonBranching) (hV : V.IsReducedNonBranching) :
    (p.replace V).IsReducedNonBranching := by
  induction p with
  | here _ => exact hV
  | hatFChild i _ ih =>
    intro k; by_cases hk : k = i <;> [subst hk; skip]
    · simpa using ih (hU k) hV
    · simpa [hk] using hU k
  | checkGChild j _ ih =>
    intro k; by_cases hk : k = j <;> [subst hk; skip]
    · simpa using ih (hU k) hV
    · simpa [hk] using hU k

/-- Replacing any displayable substructure by `.unit t` preserves `IsReducedNonBranching`. -/
theorem StructPos.isReducedNonBranching_replace_unit {s t : Side} {U : Struct L AtProp s}
    (p : StructPos U t) (hU : U.IsReducedNonBranching) :
    (p.replace (.unit t)).IsReducedNonBranching := p.isReducedNonBranching_replace hU trivial

/-- Strictly decreasing the complexity of `p.substruct` strictly decreases the complexity of `U`. -/
theorem StructPos.complexity_replace_lt {s t : Side} {U : Struct L AtProp s}
    (p : StructPos U t) {V : Struct L AtProp t} (h : V.complexity < p.substruct.complexity) :
    (p.replace V).complexity < U.complexity := by
  induction p with
  | here _ => exact h
  | @hatFChild f args i _ rest ih =>
    simp only [replace_hatFChild, Struct.complexity_hatF]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun k ↦ (args k).complexity) (Finset.mem_univ i)]
    have hself : (plugF i (fun k _ ↦ args k) (rest.replace V) i).complexity <
        (args i).complexity := by simpa using ih h
    have hrest : (∑ k ∈ Finset.univ.erase i,
        (plugF i (fun k _ ↦ args k) (rest.replace V) k).complexity) =
        ∑ k ∈ Finset.univ.erase i, (args k).complexity :=
      Finset.sum_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
    omega
  | @checkGChild g args j _ rest ih =>
    simp only [replace_checkGChild, Struct.complexity_checkG]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ (fun k ↦ (args k).complexity) (Finset.mem_univ j)]
    have hself : (plugG j (fun k _ ↦ args k) (rest.replace V) j).complexity <
        (args j).complexity := by simpa using ih h
    have hrest : (∑ k ∈ Finset.univ.erase j,
        (plugG j (fun k _ ↦ args k) (rest.replace V) k).complexity) =
        ∑ k ∈ Finset.univ.erase j, (args k).complexity :=
      Finset.sum_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
    omega

private theorem noResiduals_cast_iff {s₁ s₂ : Side} (h : s₁ = s₂) (W : Struct L AtProp s₁) :
    (h ▸ W).NoResiduals ↔ W.NoResiduals := by cases h; exact Iff.rfl

/-- If `opp` already contains a residual, so does `p.context opp`. -/
theorem StructPos.not_noResiduals_context {s t : Side} {U : Struct L AtProp s}
    (p : StructPos U t) (opp : Struct L AtProp s.flip) (hopp : ¬ opp.NoResiduals) :
    ¬ (p.context opp).NoResiduals := by
  induction p with
  | here _ => exact hopp
  | hatFChild _ _ ih | checkGChild _ _ ih =>
    exact ih _ ((noResiduals_cast_iff _ _).not.mpr id)

/-- Every non-root structural position produces a context containing at least one residual. -/
theorem StructPos.not_noResiduals_context_of_isHere_false {s t : Side} {U : Struct L AtProp s}
    (p : StructPos U t) (opp : Struct L AtProp s.flip) (hp : p.isHere = false) :
    ¬ (p.context opp).NoResiduals := by
  cases p with
  | here _ => simp at hp
  | hatFChild _ rest | checkGChild _ rest =>
    exact rest.not_noResiduals_context _ ((noResiduals_cast_iff _ _).not.mpr id)

/-- Every structural position distinct from `here U` produces a context containing residuals. -/
theorem StructPos.not_noResiduals_context_of_ne_here {s t : Side} {U : Struct L AtProp s}
    (p : StructPos U t) (opp : Struct L AtProp s.flip)
    (hne : s = t → p ≍ StructPos.here U → False) : ¬ (p.context opp).NoResiduals := by
  apply p.not_noResiduals_context_of_isHere_false opp
  cases p with
  | here _ => exact False.elim (hne rfl HEq.rfl)
  | hatFChild _ _ | checkGChild _ _ => rfl

/-- If `(p.context opp).NoResiduals` holds, then `p` must be the root position `here`. -/
theorem StructPos.isHere_eq_true_of_noResiduals_context {s t : Side} {U : Struct L AtProp s}
    (p : StructPos U t) {opp : Struct L AtProp s.flip} (h : (p.context opp).NoResiduals) :
    p.isHere = true := by
  cases hp : p.isHere
  · exact False.elim (p.not_noResiduals_context_of_isHere_false opp hp h)
  · rfl

/-- Elimination of structural positions on formula leaves and units. -/
theorem StructPos.eq_here_of_fml {s : Side} {φ : Formula L AtProp}
    (p : StructPos (.fml s φ) s) : p = .here (.fml s φ) := by cases p; rfl
theorem StructPos.fml_prec_succ_elim {φ : Formula L AtProp}
    (p : StructPos (.fml .prec φ) .succ) : False := by cases p
theorem StructPos.fml_succ_prec_elim {φ : Formula L AtProp}
    (p : StructPos (.fml .succ φ) .prec) : False := by cases p
theorem StructPos.eq_here_of_unit {s : Side}
    (p : StructPos (.unit s : Struct L AtProp s) s) : p = .here (.unit s) := by cases p; rfl
theorem StructPos.unit_prec_succ_elim (p : StructPos (.unit .prec : PrecStruct L AtProp) .succ) :
    False := by cases p
theorem StructPos.unit_succ_prec_elim (p : StructPos (.unit .succ : SuccStruct L AtProp) .prec) :
    False := by cases p

/-- Non-root and cross-side decomposition of structural positions on `.hatF` and `.checkG`. -/
theorem StructPos.hatF_of_isHere_false {f : F}
    {args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)}
    {t : Side} (p : StructPos (.hatF f args) t) (hp : p.isHere = false) :
    ∃ (i : Fin (L.arityF f)) (rest : StructPos (args i) t), p = .hatFChild i rest := by
  cases p with | here _ => simp at hp | hatFChild i rest => exact ⟨i, rest, rfl⟩
theorem StructPos.hatF_succ_cases {f : F}
    {args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)}
    (p : StructPos (.hatF f args) .succ) :
    ∃ (i : Fin (L.arityF f)) (rest : StructPos (args i) .succ), p = .hatFChild i rest := by
  cases p with | hatFChild i rest => exact ⟨i, rest, rfl⟩
theorem StructPos.checkG_of_isHere_false {g : G}
    {args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)}
    {t : Side} (p : StructPos (.checkG g args) t) (hp : p.isHere = false) :
    ∃ (j : Fin (L.arityG g)) (rest : StructPos (args j) t), p = .checkGChild j rest := by
  cases p with | here _ => simp at hp | checkGChild j rest => exact ⟨j, rest, rfl⟩
theorem StructPos.checkG_prec_cases {g : G}
    {args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)}
    (p : StructPos (.checkG g args) .prec) :
    ∃ (j : Fin (L.arityG g)) (rest : StructPos (args j) .prec), p = .checkGChild j rest := by
  cases p with | checkGChild j rest => exact ⟨j, rest, rfl⟩

/-- Display equivalence theorem for `StructPos.replace`: replacing `p` with `V` in `U` against
`opp` is display-equivalent to displaying `V` against `p.context opp`. -/
theorem StructPos.displayEquiv_replace {s t : Side} {U : Struct L AtProp s}
    (p : StructPos U t) (V : Struct L AtProp t) (opp : Struct L AtProp s.flip) :
    DisplayEquiv (Sequent.bySide s (p.replace V) opp) (Sequent.bySide t V (p.context opp)) := by
  induction p with
  | here _ => exact DisplayEquiv.refl _
  | @hatFChild f args i _ rest ih =>
    change Struct L AtProp .succ at opp
    let args' := plugF i (fun k _ ↦ args k) (rest.replace V)
    have hstep : DisplayStep ⟨.hatF f args', opp⟩
        (Sequent.ofPol (L.epsF f i) (args' i) (.sharpF f i (fun k _ ↦ args' k) opp)) :=
      .hatFToSharpF f i args' opp
    dsimp only [args'] at hstep
    rw [plugF_self, Struct.sharpF_plugF, ← Sequent.bySide_act_prec] at hstep
    exact (DisplayEquiv.ofStep hstep).trans (ih V _)
  | @checkGChild g args j _ rest ih =>
    change Struct L AtProp .prec at opp
    let args' := plugG j (fun k _ ↦ args k) (rest.replace V)
    have hstep : DisplayStep ⟨opp, .checkG g args'⟩
        (Sequent.ofPol (L.epsG g j) (.flatG g j (fun k _ ↦ args' k) opp) (args' j)) :=
      .checkGToFlatG g j opp args'
    dsimp only [args'] at hstep
    rw [plugG_self, Struct.flatG_plugG, ← Sequent.bySide_act_succ] at hstep
    exact (DisplayEquiv.ofStep hstep).trans (ih V _)

/-- Every sequent `Sequent.bySide s U opp` is display-equivalent to `p.dispSequent opp`. -/
theorem StructPos.displayEquiv_dispSequent {s t : Side} {U : Struct L AtProp s}
    (p : StructPos U t) (opp : Struct L AtProp s.flip) :
    DisplayEquiv (Sequent.bySide s U opp) (p.dispSequent opp) := by
  simpa [StructPos.dispSequent] using p.displayEquiv_replace p.substruct opp

/-- Polarized display equivalence for a position inside a coordinate of $\hat{f}$. -/
theorem StructPos.displayEquiv_ofPol_prec {e : Polarity}
    {U : Struct L AtProp (Side.act e .prec)} {t : Side}
    (p : StructPos U t) (V : Struct L AtProp t) (W : Struct L AtProp (Side.act e .succ)) :
    DisplayEquiv (Sequent.ofPol e (p.replace V) W)
      (Sequent.bySide t V (p.context ((Side.flip_act e .prec).symm ▸ W))) := by
  rw [← Sequent.bySide_act_prec]; exact p.displayEquiv_replace V _

/-- Polarized display equivalence for a position inside a coordinate of $\check{g}$. -/
theorem StructPos.displayEquiv_ofPol_succ {e : Polarity}
    {U : Struct L AtProp (Side.act e .succ)} {t : Side}
    (p : StructPos U t) (V : Struct L AtProp t) (W : Struct L AtProp (Side.act e .prec)) :
    DisplayEquiv (Sequent.ofPol e W (p.replace V))
      (Sequent.bySide t V (p.context ((Side.flip_act e .succ).symm ▸ W))) := by
  rw [← Sequent.bySide_act_succ]; exact p.displayEquiv_replace V _

end StructPosAPI

/-! ### Exact four-case characterization of display equivalence -/

section DisplayDecomp
variable {F G AtProp : Type*} {L : LESignature F G}

private inductive SnocPos {s : Side} (U : Struct L AtProp s) :
    ∀ (t : Side), Struct L AtProp t → Type _ where
  | here : SnocPos U s U
  | hatFStep {f : F}
      {args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)}
      (prev : SnocPos U .prec (.hatF f args)) (i : Fin (L.arityF f)) :
      SnocPos U (Side.act (L.epsF f i) .prec) (args i)
  | checkGStep {g : G}
      {args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)}
      (prev : SnocPos U .succ (.checkG g args)) (j : Fin (L.arityG g)) :
      SnocPos U (Side.act (L.epsG g j) .succ) (args j)

private def SnocPos.context {s : Side} {U : Struct L AtProp s} (opp : Struct L AtProp s.flip) :
    ∀ {t : Side} {V : Struct L AtProp t}, SnocPos U t V → Struct L AtProp t.flip
  | _, _, .here => opp
  | _, _, @SnocPos.hatFStep _ _ _ _ _ _ f args prev i =>
    (Side.flip_act (L.epsF f i) .prec).symm ▸ .sharpF f i (fun k _ ↦ args k) (prev.context opp)
  | _, _, @SnocPos.checkGStep _ _ _ _ _ _ g args prev j =>
    (Side.flip_act (L.epsG g j) .succ).symm ▸ .flatG g j (fun k _ ↦ args k) (prev.context opp)

private def SnocPos.dispSequent {s t : Side} {U : Struct L AtProp s} {V : Struct L AtProp t}
    (z : SnocPos U t V) (opp : Struct L AtProp s.flip) : Sequent L AtProp :=
  Sequent.bySide t V (z.context opp)

private theorem SnocPos.noResiduals {s t : Side} {U : Struct L AtProp s} {V : Struct L AtProp t}
    (z : SnocPos U t V) (hU : U.NoResiduals) : V.NoResiduals := by
  induction z with | here => exact hU | hatFStep _ i ih => exact ih i | checkGStep _ j ih =>
    exact ih j

private def extendHatF {f : F}
    {args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)}
    (i : Fin (L.arityF f)) :
    ∀ {s t : Side} {U : Struct L AtProp s} (p : StructPos U t) (ht : t = .prec),
      ht ▸ p.substruct = Struct.hatF f args → StructPos U (Side.act (L.epsF f i) .prec)
  | _, _, _, .here _, rfl, h => by cases h; exact .hatFChild i (.here (args i))
  | _, _, _, .hatFChild k rest, ht, h => .hatFChild k (extendHatF i rest ht h)
  | _, _, _, .checkGChild k rest, ht, h => .checkGChild k (extendHatF i rest ht h)

private theorem extendHatF_spec {f : F}
    {args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)}
    (i : Fin (L.arityF f)) {s t : Side} {U : Struct L AtProp s} (p : StructPos U t)
    (ht : t = .prec) (h : ht ▸ p.substruct = Struct.hatF f args) (opp : Struct L AtProp s.flip) :
    (extendHatF i p ht h).substruct = args i ∧
      (extendHatF i p ht h).context opp = ((Side.flip_act (L.epsF f i) .prec).symm ▸
        .sharpF f i (fun k _ ↦ args k) (((congrArg Side.flip ht).trans Side.flip_prec) ▸
          p.context opp)) := by
  induction p with
  | here _ => cases ht; cases h; exact ⟨rfl, rfl⟩
  | hatFChild _ _ ih | checkGChild _ _ ih => exact ih ht h _

private def extendCheckG {g : G}
    {args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)}
    (j : Fin (L.arityG g)) :
    ∀ {s t : Side} {U : Struct L AtProp s} (p : StructPos U t) (ht : t = .succ),
      ht ▸ p.substruct = Struct.checkG g args → StructPos U (Side.act (L.epsG g j) .succ)
  | _, _, _, .here _, rfl, h => by cases h; exact .checkGChild j (.here (args j))
  | _, _, _, .hatFChild k rest, ht, h => .hatFChild k (extendCheckG j rest ht h)
  | _, _, _, .checkGChild k rest, ht, h => .checkGChild k (extendCheckG j rest ht h)

private theorem extendCheckG_spec {g : G}
    {args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)}
    (j : Fin (L.arityG g)) {s t : Side} {U : Struct L AtProp s} (p : StructPos U t)
    (ht : t = .succ) (h : ht ▸ p.substruct = Struct.checkG g args) (opp : Struct L AtProp s.flip) :
    (extendCheckG j p ht h).substruct = args j ∧
      (extendCheckG j p ht h).context opp = ((Side.flip_act (L.epsG g j) .succ).symm ▸
        .flatG g j (fun k _ ↦ args k) (((congrArg Side.flip ht).trans Side.flip_succ) ▸
          p.context opp)) := by
  induction p with
  | here _ => cases ht; cases h; exact ⟨rfl, rfl⟩
  | hatFChild _ _ ih | checkGChild _ _ ih => exact ih ht h _

private theorem SnocPos.toStructPos {s t : Side} {U : Struct L AtProp s} {V : Struct L AtProp t}
    (z : SnocPos U t V) (opp : Struct L AtProp s.flip) :
    ∃ p : StructPos U t, p.substruct = V ∧ p.context opp = z.context opp := by
  induction z with
  | here => exact ⟨.here U, rfl, rfl⟩
  | hatFStep _ i ih =>
    rcases ih with ⟨p₀, hsub, hctx⟩; obtain ⟨hs, hc⟩ := extendHatF_spec i p₀ rfl hsub opp
    exact ⟨extendHatF i p₀ rfl hsub, hs, hc.trans (by rw [hctx]; rfl)⟩
  | checkGStep _ j ih =>
    rcases ih with ⟨p₀, hsub, hctx⟩; obtain ⟨hs, hc⟩ := extendCheckG_spec j p₀ rfl hsub opp
    exact ⟨extendCheckG j p₀ rfl hsub, hs, hc.trans (by rw [hctx]; rfl)⟩

private def outerTag : ∀ {r : Side}, Struct L AtProp r → ℕ
  | _, .sharpF _ _ _ _ => 1
  | _, .flatG _ _ _ _ => 3
  | _, .fml _ _ | _, .unit _ | _, .hatF _ _ | _, .checkG _ _ => 0

private theorem outerTag_cast {s₁ s₂ : Side} (h : s₁ = s₂) (W : Struct L AtProp s₁) :
    outerTag (h ▸ W) = outerTag W := by cases h; rfl
private theorem outerTag_eq_zero_of_noResiduals {r : Side} {W : Struct L AtProp r}
    (h : W.NoResiduals) : outerTag W = 0 := by
  cases W <;> [rfl; rfl; rfl; rfl; exact False.elim h; exact False.elim h]
private theorem outerTag_ne_two {r : Side} (W : Struct L AtProp r) : outerTag W ≠ 2 := by
  cases W <;> simp [outerTag]
private theorem outerTag_sum_ofPol (e : Polarity)
    (u : Struct L AtProp (Side.act e .prec)) (v : Struct L AtProp (Side.act e .succ)) :
    outerTag (Sequent.ofPol e u v).lhs + outerTag (Sequent.ofPol e u v).rhs =
      outerTag u + outerTag v := by cases e <;> [rfl; exact Nat.add_comm _ _]

private def rebuildFromSharpF :
    ∀ {r : Side}, Struct L AtProp r → Struct L AtProp r.flip → Option (Sequent L AtProp)
  | _, @Struct.sharpF _ _ _ _ f i pas Y, X =>
    some ⟨.hatF f (plugF i pas ((Side.flip_act (L.epsF f i) .succ) ▸ X)), Y⟩
  | _, _, _ => none
private def rebuildFromFlatG :
    ∀ {r : Side}, Struct L AtProp r → Struct L AtProp r.flip → Option (Sequent L AtProp)
  | _, @Struct.flatG _ _ _ _ g j pas X, Y =>
    some ⟨X, .checkG g (plugG j pas ((Side.flip_act (L.epsG g j) .prec) ▸ Y))⟩
  | _, _, _ => none

private theorem rebuildFromSharpF_eq_none {r : Side} {W : Struct L AtProp r}
    (hW : outerTag W ≠ 1) (X : Struct L AtProp r.flip) : rebuildFromSharpF W X = none := by
  cases W <;> [rfl; rfl; rfl; rfl; exact False.elim (hW rfl); rfl]
private theorem rebuildFromFlatG_eq_none {r : Side} {W : Struct L AtProp r}
    (hW : outerTag W ≠ 3) (Y : Struct L AtProp r.flip) : rebuildFromFlatG W Y = none := by
  cases W <;> [rfl; rfl; rfl; rfl; rfl; exact False.elim (hW rfl)]

private def sharpFOfPolRebuild (S : Sequent L AtProp) : Option (Sequent L AtProp) :=
  (rebuildFromSharpF S.rhs S.lhs).or (rebuildFromSharpF S.lhs S.rhs)
private def flatGOfPolRebuild (S : Sequent L AtProp) : Option (Sequent L AtProp) :=
  (rebuildFromFlatG S.lhs S.rhs).or (rebuildFromFlatG S.rhs S.lhs)

private theorem sharpFOfPolRebuild_ofPol (e : Polarity)
    (u : Struct L AtProp (Side.act e .prec)) (v : Struct L AtProp (Side.act e .succ))
    (hu : outerTag u ≠ 1) : sharpFOfPolRebuild (Sequent.ofPol e u v) =
      rebuildFromSharpF v ((Side.flip_act e .succ).symm ▸ u) := by
  cases e
  · exact (congrArg (rebuildFromSharpF v u).or (rebuildFromSharpF_eq_none hu v)).trans
      Option.or_none
  · exact congrArg (·.or (rebuildFromSharpF v u)) (rebuildFromSharpF_eq_none hu v)

private theorem flatGOfPolRebuild_ofPol (e : Polarity)
    (u : Struct L AtProp (Side.act e .prec)) (v : Struct L AtProp (Side.act e .succ))
    (hv : outerTag v ≠ 3) : flatGOfPolRebuild (Sequent.ofPol e u v) =
      rebuildFromFlatG u ((Side.flip_act e .prec).symm ▸ v) := by
  cases e
  · exact (congrArg (rebuildFromFlatG u v).or (rebuildFromFlatG_eq_none hv u)).trans
      Option.or_none
  · exact congrArg (·.or (rebuildFromFlatG u v)) (rebuildFromFlatG_eq_none hv u)

private theorem sharpF_eq_cast_cancel {e : Polarity}
    (u : Struct L AtProp (Side.act e .prec)) :
    (Side.flip_act e .succ) ▸ ((Side.flip_act e .succ).symm ▸ u) = u := by cases e <;> rfl
private theorem flatG_eq_cast_cancel {e : Polarity}
    (v : Struct L AtProp (Side.act e .succ)) :
    (Side.flip_act e .prec) ▸ ((Side.flip_act e .prec).symm ▸ v) = v := by cases e <;> rfl

private theorem snoc_step_into_hatF {s t : Side} {U : Struct L AtProp s}
    {opp : Struct L AtProp s.flip} {V : Struct L AtProp t} (z : SnocPos U t V)
    (htag : outerTag (z.context opp) ≠ 0) (f' : F)
    (args' : (k : Fin (L.arityF f')) → Struct L AtProp (Side.act (L.epsF f' k) .prec))
    (i' : Fin (L.arityF f')) (Y' : SuccStruct L AtProp)
    (hS₁ : ⟨.hatF f' args', Y'⟩ = z.dispSequent opp) :
    ∃ (t' : Side) (V' : Struct L AtProp t') (z' : SnocPos U t' V'),
      Sequent.ofPol (L.epsF f' i') (args' i') (.sharpF f' i' (fun k _ ↦ args' k) Y') =
        z'.dispSequent opp := by
  cases t <;> dsimp [SnocPos.dispSequent] at hS₁
  · injection hS₁ with hV hY; subst hV; refine ⟨_, args' i', .hatFStep z i', ?_⟩
    rw [SnocPos.dispSequent, SnocPos.context, ← hY]
    exact (Sequent.bySide_act_prec (L.epsF f' i') (args' i') _).symm
  · injection hS₁ with hX _; exact False.elim (htag (hX ▸ rfl))

private theorem snoc_step_into_checkG {s t : Side} {U : Struct L AtProp s}
    {opp : Struct L AtProp s.flip} {V : Struct L AtProp t} (z : SnocPos U t V)
    (htag : outerTag (z.context opp) ≠ 0) (g' : G) (j' : Fin (L.arityG g'))
    (X' : PrecStruct L AtProp)
    (args' : (k : Fin (L.arityG g')) → Struct L AtProp (Side.act (L.epsG g' k) .succ))
    (hS₁ : ⟨X', .checkG g' args'⟩ = z.dispSequent opp) :
    ∃ (t' : Side) (V' : Struct L AtProp t') (z' : SnocPos U t' V'),
      Sequent.ofPol (L.epsG g' j') (.flatG g' j' (fun k _ ↦ args' k) X') (args' j') =
        z'.dispSequent opp := by
  cases t <;> dsimp [SnocPos.dispSequent] at hS₁
  · injection hS₁ with _ hY; exact False.elim (htag (hY ▸ rfl))
  · injection hS₁ with hX hV; subst hV; refine ⟨_, args' j', .checkGStep z j', ?_⟩
    rw [SnocPos.dispSequent, SnocPos.context, ← hX]
    exact (Sequent.bySide_act_succ (L.epsG g' j') _ (args' j')).symm

private theorem snoc_step_closed {S₁ S₂ : Sequent L AtProp} (hstep : DisplayStep S₁ S₂)
    {s : Side} {U : Struct L AtProp s} {opp : Struct L AtProp s.flip}
    (hU : U.NoResiduals) (hopp : opp.NoResiduals)
    {t : Side} {V : Struct L AtProp t} (z : SnocPos U t V) (hS₁ : S₁ = z.dispSequent opp) :
    (∃ (t' : Side) (V' : Struct L AtProp t') (z' : SnocPos U t' V'), S₂ = z'.dispSequent opp) ∨
    (∃ (t' : Side) (W' : Struct L AtProp t') (w' : SnocPos opp t' W'),
      S₂ = w'.dispSequent ((Side.flip_flip s).symm ▸ U)) := by
  cases z with
  | here =>
    have htag0 : outerTag S₁.lhs + outerTag S₁.rhs = 0 := by
      cases s
      · change Struct L AtProp .succ at opp; rw [hS₁]; exact Nat.add_eq_zero_iff.mpr
          ⟨outerTag_eq_zero_of_noResiduals hU, outerTag_eq_zero_of_noResiduals hopp⟩
      · change Struct L AtProp .prec at opp; rw [hS₁]; exact Nat.add_eq_zero_iff.mpr
          ⟨outerTag_eq_zero_of_noResiduals hopp, outerTag_eq_zero_of_noResiduals hU⟩
    cases hstep with
    | hatFToSharpF f i args Y =>
      cases s <;> (injection hS₁ with hl hr; subst hl hr)
      · exact Or.inl ⟨_, args i, .hatFStep .here i, (Sequent.bySide_act_prec _ _ _).symm⟩
      · exact Or.inr ⟨_, args i, .hatFStep .here i, (Sequent.bySide_act_prec _ _ _).symm⟩
    | sharpFToHatF _ _ _ X _ =>
      rw [outerTag_sum_ofPol] at htag0; change outerTag X + 1 = 0 at htag0; omega
    | checkGToFlatG g j X args =>
      cases s <;> (injection hS₁ with hl hr; subst hl hr)
      · exact Or.inr ⟨_, args j, .checkGStep .here j, (Sequent.bySide_act_succ _ _ _).symm⟩
      · exact Or.inl ⟨_, args j, .checkGStep .here j, (Sequent.bySide_act_succ _ _ _).symm⟩
    | flatGToCheckG _ _ _ _ Y =>
      rw [outerTag_sum_ofPol] at htag0; change 3 + outerTag Y = 0 at htag0; omega
  | @hatFStep f args prev i =>
    have hargTag := outerTag_eq_zero_of_noResiduals ((SnocPos.hatFStep prev i).noResiduals hU)
    have hctxTag : outerTag ((SnocPos.hatFStep prev i).context opp) ≠ 0 :=
      (outerTag_cast (Side.flip_act (L.epsF f i) .prec).symm
        (Struct.sharpF f i (fun k _ ↦ args k) (prev.context opp))).symm ▸ Nat.succ_ne_zero 0
    have hdisp : (SnocPos.hatFStep prev i).dispSequent opp =
        Sequent.ofPol (L.epsF f i) (args i) (.sharpF f i (fun k _ ↦ args k) (prev.context opp)) :=
      Sequent.bySide_act_prec (L.epsF f i) (args i) _
    cases hstep with
    | hatFToSharpF f' i' args' Y' =>
      exact Or.inl (snoc_step_into_hatF _ hctxTag f' args' i' Y' hS₁)
    | sharpFToHatF f' i' pas' X' Y' =>
      rw [hdisp] at hS₁; have hsum := congrArg (fun T ↦ outerTag T.lhs + outerTag T.rhs) hS₁
      simp only [outerTag_sum_ofPol, hargTag] at hsum; change outerTag X' + 1 = 0 + 1 at hsum
      have h1 := sharpFOfPolRebuild_ofPol (L.epsF f' i') X' (.sharpF f' i' pas' Y') (by omega)
      have h2 := sharpFOfPolRebuild_ofPol (L.epsF f i) (args i)
        (.sharpF f i (fun k _ ↦ args k) (prev.context opp)) (by omega)
      simp only [rebuildFromSharpF, sharpF_eq_cast_cancel, plugF_eta] at h1 h2
      rw [hS₁, h2] at h1; injection h1 with h1'; exact Or.inl ⟨.prec, .hatF f args, prev, h1'.symm⟩
    | checkGToFlatG g' j' X' args' =>
      exact Or.inl (snoc_step_into_checkG _ hctxTag g' j' X' args' hS₁)
    | flatGToCheckG _ _ _ _ Y' =>
      rw [hdisp] at hS₁; have hsum := congrArg (fun T ↦ outerTag T.lhs + outerTag T.rhs) hS₁
      simp only [outerTag_sum_ofPol, hargTag] at hsum; change 3 + outerTag Y' = 0 + 1 at hsum; omega
  | @checkGStep g args prev j =>
    have hargTag := outerTag_eq_zero_of_noResiduals ((SnocPos.checkGStep prev j).noResiduals hU)
    have hctxTag : outerTag ((SnocPos.checkGStep prev j).context opp) ≠ 0 :=
      (outerTag_cast (Side.flip_act (L.epsG g j) .succ).symm
        (Struct.flatG g j (fun k _ ↦ args k) (prev.context opp))).symm ▸ Nat.succ_ne_zero 2
    have hdisp : (SnocPos.checkGStep prev j).dispSequent opp =
        Sequent.ofPol (L.epsG g j) (.flatG g j (fun k _ ↦ args k) (prev.context opp)) (args j) :=
      Sequent.bySide_act_succ (L.epsG g j) _ (args j)
    cases hstep with
    | hatFToSharpF f' i' args' Y' =>
      exact Or.inl (snoc_step_into_hatF _ hctxTag f' args' i' Y' hS₁)
    | sharpFToHatF _ _ _ X' _ =>
      rw [hdisp] at hS₁; have hsum := congrArg (fun T ↦ outerTag T.lhs + outerTag T.rhs) hS₁
      simp only [outerTag_sum_ofPol, hargTag] at hsum; change outerTag X' + 1 = 3 + 0 at hsum
      exact False.elim (outerTag_ne_two X' (by omega))
    | checkGToFlatG g' j' X' args' =>
      exact Or.inl (snoc_step_into_checkG _ hctxTag g' j' X' args' hS₁)
    | flatGToCheckG g' j' X' pas' Y' =>
      rw [hdisp] at hS₁; have hsum := congrArg (fun T ↦ outerTag T.lhs + outerTag T.rhs) hS₁
      simp only [outerTag_sum_ofPol, hargTag] at hsum; change 3 + outerTag Y' = 3 + 0 at hsum
      have h1 := flatGOfPolRebuild_ofPol (L.epsG g' j') (.flatG g' j' pas' X') Y' (by omega)
      have h2 := flatGOfPolRebuild_ofPol (L.epsG g j)
        (.flatG g j (fun k _ ↦ args k) (prev.context opp)) (args j) (by omega)
      simp only [rebuildFromFlatG, flatG_eq_cast_cancel, plugG_eta] at h1 h2
      rw [hS₁, h2] at h1; injection h1 with h1'
      exact Or.inl ⟨.succ, .checkG g args, prev, h1'.symm⟩

/-- Exact characterization of display equivalence from a residual-free sequent `S`: every
display-equivalent sequent `S'` displays either a substructure of `S.lhs` against a residual
context over `S.rhs`, or a substructure of `S.rhs` against a residual context over `S.lhs`. -/
theorem DisplayEquiv.decomp_of_noResiduals {S S' : Sequent L AtProp}
    (hS : S.NoResiduals) (heq : DisplayEquiv S S') :
    (∃ (t : Side) (p : StructPos S.lhs t), S' = p.dispSequent S.rhs) ∨
      (∃ (t : Side) (q : StructPos S.rhs t), S' = q.dispSequent S.lhs) := by
  let P : Sequent L AtProp → Prop := fun T ↦
    (∃ (t : Side) (V : Struct L AtProp t) (z : SnocPos S.lhs t V), T = z.dispSequent S.rhs) ∨
      (∃ (t : Side) (W : Struct L AtProp t) (w : SnocPos S.rhs t W), T = w.dispSequent S.lhs)
  have hclosed : ∀ {T₁ T₂ : Sequent L AtProp}, DisplayStep T₁ T₂ → P T₁ → P T₂ := by
    rintro T₁ T₂ hs (⟨t, V, z, hT₁⟩ | ⟨t, W, w, hT₁⟩)
    · exact snoc_step_closed hs hS.1 hS.2 z hT₁
    · exact (snoc_step_closed hs hS.2 hS.1 w hT₁).symm
  have hrel : ∀ {T₁ T₂ : Sequent L AtProp}, DisplayEquiv T₁ T₂ → (P T₁ ↔ P T₂) := by
    intro T₁ T₂ h; induction h with
    | rel _ _ hs => exact ⟨hclosed hs, hclosed hs.symm⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  rcases (hrel heq).mp (Or.inl ⟨.prec, S.lhs, .here, by cases S; rfl⟩) with
    ⟨t, _, z, rfl⟩ | ⟨t, _, w, rfl⟩
  · obtain ⟨p, hs, hc⟩ := z.toStructPos S.rhs
    exact Or.inl ⟨t, p, by simp [StructPos.dispSequent, SnocPos.dispSequent, hs, hc]⟩
  · obtain ⟨q, hs, hc⟩ := w.toStructPos S.lhs
    exact Or.inr ⟨t, q, by simp [StructPos.dispSequent, SnocPos.dispSequent, hs, hc]⟩

/-- Four-case display decomposition of `DisplayEquiv S S'` when `S` is residual-free:
(1) $\Pi'[\Pi]$ and $\Sigma[\Sigma']$, (2) $\Pi[\Pi']$ and $\Sigma'[\Sigma]$,
(3) $\Sigma'[\Pi]$ and $\Sigma[\Pi']$, or (4) $\Pi[\Sigma']$ and $\Pi'[\Sigma]$. -/
theorem DisplayEquiv.four_cases_of_noResiduals {S S' : Sequent L AtProp}
    (hS : S.NoResiduals) (heq : DisplayEquiv S S') :
    (∃ q : StructPos S.rhs .succ, S'.lhs = q.context S.lhs ∧ S'.rhs = q.substruct) ∨
      (∃ p : StructPos S.lhs .prec, S'.lhs = p.substruct ∧ S'.rhs = p.context S.rhs) ∨
      (∃ q : StructPos S.rhs .prec, S'.lhs = q.substruct ∧ S'.rhs = q.context S.lhs) ∨
      (∃ p : StructPos S.lhs .succ, S'.lhs = p.context S.rhs ∧ S'.rhs = p.substruct) := by
  rcases DisplayEquiv.decomp_of_noResiduals hS heq with ⟨t, p, rfl⟩ | ⟨t, q, rfl⟩
  · cases t <;> [exact Or.inr (Or.inl ⟨p, rfl, rfl⟩);
      exact Or.inr (Or.inr (Or.inr ⟨p, rfl, rfl⟩))]
  · cases t <;> [exact Or.inr (Or.inr (Or.inl ⟨q, rfl, rfl⟩)); exact Or.inl ⟨q, rfl, rfl⟩]

end DisplayDecomp

/-! ### Refutation display calculus $\mathrm{D.LE}^r$ -/

/-- Derivability of an antisequent $\Pi \nvdash \Sigma$ in the refutation display calculus
$\mathrm{D.LE}^r$. -/
inductive DLERefDeriv {F G AtProp : Type*} (L : LESignature F G) :
    Sequent L AtProp → Prop where
  | ax1 : DLERefDeriv L ⟨.unit .prec, .unit .succ⟩
  | ax2 (p : AtProp) : DLERefDeriv L ⟨.fml .prec (.var p), .unit .succ⟩
  | ax3 (q : AtProp) : DLERefDeriv L ⟨.unit .prec, .fml .succ (.var q)⟩
  | ax4 (p q : AtProp) (hne : p ≠ q) : DLERefDeriv L ⟨.fml .prec (.var p), .fml .succ (.var q)⟩
  | display {S₁ S₂ : Sequent L AtProp} :
      DisplayStep S₁ S₂ → DLERefDeriv L S₁ → DLERefDeriv L S₂
  | hatFBot (f : F)
      (args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)) :
      (∀ k, (args k).NoResiduals) →
      (∀ k, DLERefDeriv L (Sequent.ofPol (L.epsF f k) (args k) (unitCheckBotPol (L.epsF f k)))) →
      DLERefDeriv L ⟨.hatF f args, .unit .succ⟩
  | topCheckG (g : G)
      (args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)) :
      (∀ k, (args k).NoResiduals) →
      (∀ k, DLERefDeriv L (Sequent.ofPol (L.epsG g k) (unitHatTopPol (L.epsG g k)) (args k))) →
      DLERefDeriv L ⟨.unit .prec, .checkG g args⟩
  | hatFVar (f : F)
      (args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)) (p : AtProp) :
      (∀ k, (args k).NoResiduals) →
      (∀ k, DLERefDeriv L (Sequent.ofPol (L.epsF f k) (args k) (unitCheckBotPol (L.epsF f k)))) →
      DLERefDeriv L ⟨.hatF f args, .fml .succ (.var p)⟩
  | varCheckG (p : AtProp) (g : G)
      (args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)) :
      (∀ k, (args k).NoResiduals) →
      (∀ k, DLERefDeriv L (Sequent.ofPol (L.epsG g k) (unitHatTopPol (L.epsG g k)) (args k))) →
      DLERefDeriv L ⟨.fml .prec (.var p), .checkG g args⟩
  | hatFCheckG (f : F)
      (argsF : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)) (g : G)
      (argsG : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)) :
      (∀ k, (argsF k).NoResiduals) → (∀ k, (argsG k).NoResiduals) →
      (∀ k, DLERefDeriv L (Sequent.ofPol (L.epsF f k) (argsF k) (unitCheckBotPol (L.epsF f k)))) →
      (∀ k, DLERefDeriv L (Sequent.ofPol (L.epsG g k) (unitHatTopPol (L.epsG g k)) (argsG k))) →
      DLERefDeriv L ⟨.hatF f argsF, .checkG g argsG⟩
  | opGBot (g : G) (φs : Fin (L.arityG g) → Formula L AtProp) :
      DLERefDeriv L ⟨.fml .prec (.opG g φs), .unit .succ⟩
  | opGVar (g : G) (φs : Fin (L.arityG g) → Formula L AtProp) (p : AtProp) :
      DLERefDeriv L ⟨.fml .prec (.opG g φs), .fml .succ (.var p)⟩
  | varOpF (p : AtProp) (f : F) (φs : Fin (L.arityF f) → Formula L AtProp) :
      DLERefDeriv L ⟨.fml .prec (.var p), .fml .succ (.opF f φs)⟩
  | topOpF (f : F) (φs : Fin (L.arityF f) → Formula L AtProp) :
      DLERefDeriv L ⟨.unit .prec, .fml .succ (.opF f φs)⟩
  | opFL (f : F) (φs : Fin (L.arityF f) → Formula L AtProp) {Y : SuccStruct L AtProp} :
      DLERefDeriv L ⟨.hatF f (fun k ↦ .fml (Side.act (L.epsF f k) .prec) (φs k)), Y⟩ →
      DLERefDeriv L ⟨.fml .prec (.opF f φs), Y⟩
  | opGOpF (g : G) (ψs : Fin (L.arityG g) → Formula L AtProp)
      (f : F) (φs : Fin (L.arityF f) → Formula L AtProp) :
      DLERefDeriv L ⟨.fml .prec (.opG g ψs), .fml .succ (.opF f φs)⟩
  | opGR {X : PrecStruct L AtProp} (g : G) (φs : Fin (L.arityG g) → Formula L AtProp) :
      DLERefDeriv L ⟨X, .checkG g (fun k ↦ .fml (Side.act (L.epsG g k) .succ) (φs k))⟩ →
      DLERefDeriv L ⟨X, .fml .succ (.opG g φs)⟩
  | opFR (f : F) (args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec))
      (φs : Fin (L.arityF f) → Formula L AtProp) (j : Fin (L.arityF f)) :
      (∀ k, (args k).NoResiduals) →
      (∀ k, DLERefDeriv L (Sequent.ofPol (L.epsF f k) (args k) (unitCheckBotPol (L.epsF f k)))) →
      DLERefDeriv L
        (Sequent.ofPol (L.epsF f j) (args j) (.fml (Side.act (L.epsF f j) .succ) (φs j))) →
      DLERefDeriv L ⟨.hatF f args, .fml .succ (.opF f φs)⟩
  | opGL (g : G) (φs : Fin (L.arityG g) → Formula L AtProp)
      (args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ))
      (j : Fin (L.arityG g)) : (∀ k, (args k).NoResiduals) →
      (∀ k, DLERefDeriv L (Sequent.ofPol (L.epsG g k) (unitHatTopPol (L.epsG g k)) (args k))) →
      DLERefDeriv L
        (Sequent.ofPol (L.epsG g j) (.fml (Side.act (L.epsG g j) .prec) (φs j)) (args j)) →
      DLERefDeriv L ⟨.fml .prec (.opG g φs), .checkG g args⟩
  | opGLNe (g₁ g₂ : G) (hne : g₁ ≠ g₂) (φs : Fin (L.arityG g₁) → Formula L AtProp)
      (args : (k : Fin (L.arityG g₂)) → Struct L AtProp (Side.act (L.epsG g₂ k) .succ)) :
      (∀ k, (args k).NoResiduals) →
      (∀ k, DLERefDeriv L (Sequent.ofPol (L.epsG g₂ k) (unitHatTopPol (L.epsG g₂ k)) (args k))) →
      DLERefDeriv L ⟨.fml .prec (.opG g₁ φs), .checkG g₂ args⟩
  | opFRNe (f₁ f₂ : F) (hne : f₁ ≠ f₂)
      (args : (k : Fin (L.arityF f₁)) → Struct L AtProp (Side.act (L.epsF f₁ k) .prec))
      (φs : Fin (L.arityF f₂) → Formula L AtProp) : (∀ k, (args k).NoResiduals) →
      (∀ k, DLERefDeriv L (Sequent.ofPol (L.epsF f₁ k) (args k) (unitCheckBotPol (L.epsF f₁ k)))) →
      DLERefDeriv L ⟨.hatF f₁ args, .fml .succ (.opF f₂ φs)⟩
  | topL {Y : SuccStruct L AtProp} :
      DLERefDeriv L ⟨.unit .prec, Y⟩ → DLERefDeriv L ⟨.fml .prec .top, Y⟩
  | supL1 {φ₁ : Formula L AtProp} (φ₂ : Formula L AtProp) {Y : SuccStruct L AtProp} :
      DLERefDeriv L ⟨.fml .prec φ₁, Y⟩ → DLERefDeriv L ⟨.fml .prec (.sup φ₁ φ₂), Y⟩
  | supL2 (φ₁ : Formula L AtProp) {φ₂ : Formula L AtProp} {Y : SuccStruct L AtProp} :
      DLERefDeriv L ⟨.fml .prec φ₂, Y⟩ → DLERefDeriv L ⟨.fml .prec (.sup φ₁ φ₂), Y⟩
  | infR1 {X : PrecStruct L AtProp} {φ₁ : Formula L AtProp} (φ₂ : Formula L AtProp) :
      DLERefDeriv L ⟨X, .fml .succ φ₁⟩ → DLERefDeriv L ⟨X, .fml .succ (.inf φ₁ φ₂)⟩
  | infR2 {X : PrecStruct L AtProp} (φ₁ : Formula L AtProp) {φ₂ : Formula L AtProp} :
      DLERefDeriv L ⟨X, .fml .succ φ₂⟩ → DLERefDeriv L ⟨X, .fml .succ (.inf φ₁ φ₂)⟩
  | botR {X : PrecStruct L AtProp} :
      DLERefDeriv L ⟨X, .unit .succ⟩ → DLERefDeriv L ⟨X, .fml .succ .bot⟩
  | infL {φ ψ : Formula L AtProp} {Y : SuccStruct L AtProp} : Y.IsReducedNonBranching →
      DLERefDeriv L ⟨.fml .prec φ, Y⟩ → DLERefDeriv L ⟨.fml .prec ψ, Y⟩ →
      (∀ (p : StructPos Y .prec) (A B : Formula L AtProp), p.substruct = .fml .prec (.inf A B) →
        DLERefDeriv L ⟨.fml .prec (.inf φ ψ), p.replace (.fml .prec A)⟩) →
      (∀ (p : StructPos Y .prec) (A B : Formula L AtProp), p.substruct = .fml .prec (.inf A B) →
        DLERefDeriv L ⟨.fml .prec (.inf φ ψ), p.replace (.fml .prec B)⟩) →
      (∀ (q : StructPos Y .succ) (C D : Formula L AtProp), q.substruct = .fml .succ (.sup C D) →
        DLERefDeriv L ⟨.fml .prec (.inf φ ψ), q.replace (.fml .succ C)⟩) →
      (∀ (q : StructPos Y .succ) (C D : Formula L AtProp), q.substruct = .fml .succ (.sup C D) →
        DLERefDeriv L ⟨.fml .prec (.inf φ ψ), q.replace (.fml .succ D)⟩) →
      DLERefDeriv L ⟨.fml .prec (.inf φ ψ), Y⟩
  | supR {X : PrecStruct L AtProp} {φ ψ : Formula L AtProp} : X.IsReducedNonBranching →
      DLERefDeriv L ⟨X, .fml .succ φ⟩ → DLERefDeriv L ⟨X, .fml .succ ψ⟩ →
      (∀ (p : StructPos X .prec) (A B : Formula L AtProp), p.substruct = .fml .prec (.inf A B) →
        DLERefDeriv L ⟨p.replace (.fml .prec A), .fml .succ (.sup φ ψ)⟩) →
      (∀ (p : StructPos X .prec) (A B : Formula L AtProp), p.substruct = .fml .prec (.inf A B) →
        DLERefDeriv L ⟨p.replace (.fml .prec B), .fml .succ (.sup φ ψ)⟩) →
      (∀ (q : StructPos X .succ) (C D : Formula L AtProp), q.substruct = .fml .succ (.sup C D) →
        DLERefDeriv L ⟨q.replace (.fml .succ C), .fml .succ (.sup φ ψ)⟩) →
      (∀ (q : StructPos X .succ) (C D : Formula L AtProp), q.substruct = .fml .succ (.sup C D) →
        DLERefDeriv L ⟨q.replace (.fml .succ D), .fml .succ (.sup φ ψ)⟩) →
      DLERefDeriv L ⟨X, .fml .succ (.sup φ ψ)⟩

section DLERefMeta
variable {F G AtProp : Type*} {L : LESignature F G}

/-- Bundled conjunction-premise constructor for `DLERefDeriv.infL`. -/
theorem DLERefDeriv.infL_and {φ ψ : Formula L AtProp} {Y : SuccStruct L AtProp}
    (hY : Y.IsReducedNonBranching)
    (hφ : DLERefDeriv L ⟨.fml .prec φ, Y⟩) (hψ : DLERefDeriv L ⟨.fml .prec ψ, Y⟩)
    (hPre : ∀ p : StructPos Y .prec, ∀ A B, p.substruct = .fml .prec (.inf A B) →
      DLERefDeriv L ⟨.fml .prec (.inf φ ψ), p.replace (.fml .prec A)⟩ ∧
        DLERefDeriv L ⟨.fml .prec (.inf φ ψ), p.replace (.fml .prec B)⟩)
    (hSuc : ∀ q : StructPos Y .succ, ∀ C D, q.substruct = .fml .succ (.sup C D) →
      DLERefDeriv L ⟨.fml .prec (.inf φ ψ), q.replace (.fml .succ C)⟩ ∧
        DLERefDeriv L ⟨.fml .prec (.inf φ ψ), q.replace (.fml .succ D)⟩) :
    DLERefDeriv L ⟨.fml .prec (.inf φ ψ), Y⟩ :=
  .infL hY hφ hψ (fun p A B h ↦ (hPre p A B h).1) (fun p A B h ↦ (hPre p A B h).2)
    (fun q C D h ↦ (hSuc q C D h).1) (fun q C D h ↦ (hSuc q C D h).2)

/-- Bundled conjunction-premise constructor for `DLERefDeriv.supR`. -/
theorem DLERefDeriv.supR_and {X : PrecStruct L AtProp} {φ ψ : Formula L AtProp}
    (hX : X.IsReducedNonBranching)
    (hφ : DLERefDeriv L ⟨X, .fml .succ φ⟩) (hψ : DLERefDeriv L ⟨X, .fml .succ ψ⟩)
    (hPre : ∀ p : StructPos X .prec, ∀ A B, p.substruct = .fml .prec (.inf A B) →
      DLERefDeriv L ⟨p.replace (.fml .prec A), .fml .succ (.sup φ ψ)⟩ ∧
        DLERefDeriv L ⟨p.replace (.fml .prec B), .fml .succ (.sup φ ψ)⟩)
    (hSuc : ∀ q : StructPos X .succ, ∀ C D, q.substruct = .fml .succ (.sup C D) →
      DLERefDeriv L ⟨q.replace (.fml .succ C), .fml .succ (.sup φ ψ)⟩ ∧
        DLERefDeriv L ⟨q.replace (.fml .succ D), .fml .succ (.sup φ ψ)⟩) :
    DLERefDeriv L ⟨X, .fml .succ (.sup φ ψ)⟩ :=
  .supR hX hφ hψ (fun p A B h ↦ (hPre p A B h).1) (fun p A B h ↦ (hPre p A B h).2)
    (fun q C D h ↦ (hSuc q C D h).1) (fun q C D h ↦ (hSuc q C D h).2)

/-- Refutation derivability in $\mathrm{D.LE}^r$ is invariant under display equivalence. -/
theorem DLERefDeriv.displayEquiv_iff {S₁ S₂ : Sequent L AtProp} (h : DisplayEquiv S₁ S₂) :
    DLERefDeriv L S₁ ↔ DLERefDeriv L S₂ := by
  induction h with
  | rel _ _ hs => exact ⟨.display hs, .display hs.symm⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Transport of $\mathrm{D.LE}^r$-derivations along display equivalence. -/
theorem DLERefDeriv.displayEquiv {S₁ S₂ : Sequent L AtProp}
    (heq : DisplayEquiv S₁ S₂) (h : DLERefDeriv L S₁) : DLERefDeriv L S₂ :=
  (DLERefDeriv.displayEquiv_iff heq).mp h

end DLERefMeta

/-! ### Worked derivations and side-condition counterexamples -/

/-- Benchmark unary monotone LE-signature with unary $f$ and $g$ of order-type $\langle 1 \rangle$.
-/
@[expose] def unaryPosGSig : LESignature Unit Unit where
  arityF _ := 1
  arityG _ := 1
  epsF _ _ := .pos
  epsG _ _ := .pos

@[simp] theorem unaryPosGSig_arityF (u : Unit) : unaryPosGSig.arityF u = 1 := rfl
@[simp] theorem unaryPosGSig_arityG (u : Unit) : unaryPosGSig.arityG u = 1 := rfl
@[simp] theorem unaryPosGSig_epsF (u : Unit) (k : Fin 1) : unaryPosGSig.epsF u k = .pos := rfl
@[simp] theorem unaryPosGSig_epsG (u : Unit) (k : Fin 1) : unaryPosGSig.epsG u k = .pos := rfl

section ExamplesAndErrata
variable {F G AtProp : Type*} {L : LESignature F G}

private theorem unary_fin_eq_zero {n : ℕ} (hn : n = 1) (k : Fin n) : k = ⟨0, by omega⟩ :=
  Fin.ext (by omega)

private theorem dle_ofPol_pos_infR {e : Polarity} (he : e = .pos)
    {U : Struct L AtProp (Side.act e .prec)} {α β : Formula L AtProp}
    (hα : DLECutFreeDeriv L (Sequent.ofPol e U (.fml (Side.act e .succ) α)))
    (hβ : DLECutFreeDeriv L (Sequent.ofPol e U (.fml (Side.act e .succ) β))) :
    DLECutFreeDeriv L (Sequent.ofPol e U (.fml (Side.act e .succ) (.inf α β))) := by
  subst he; exact .infR hα hβ

private theorem dle_ofPol_pos_supR1 {e : Polarity} (he : e = .pos)
    {U : Struct L AtProp (Side.act e .prec)} {α : Formula L AtProp} (β : Formula L AtProp)
    (hα : DLECutFreeDeriv L (Sequent.ofPol e U (.fml (Side.act e .succ) α))) :
    DLECutFreeDeriv L (Sequent.ofPol e U (.fml (Side.act e .succ) (.sup α β))) := by
  subst he; exact .supR1 β hα

private theorem dle_unaryPosG_opGL (g : G) (hArity : L.arityG g = 1)
    (hEps : L.epsG g ⟨0, by omega⟩ = .pos) {φ ψ : Formula L AtProp}
    (h : DLECutFreeDeriv L ⟨.fml .prec φ, .fml .succ ψ⟩) :
    DLECutFreeDeriv L ⟨.fml .prec (.opG g (fun _ ↦ φ)),
      .checkG g (fun k ↦ .fml (Side.act (L.epsG g k) .succ) ψ)⟩ := by
  refine .opGL g (fun _ ↦ φ) _ fun k ↦ ?_
  have hk : L.epsG g k = .pos := by rw [unary_fin_eq_zero hArity k]; exact hEps
  generalize he : L.epsG g k = e; rw [hk] at he; subst he; exact h

private theorem dle_unaryPosG_flatG_iff (g : G) (hArity : L.arityG g = 1)
    (X : PrecStruct L AtProp) (θ : Formula L AtProp) :
    let j₀ : Fin (L.arityG g) := ⟨0, by omega⟩
    let pas : (k : Fin (L.arityG g)) → k ≠ j₀ → Struct L AtProp (Side.act (L.epsG g k) .succ) :=
      fun k hk ↦ False.elim (hk (unary_fin_eq_zero hArity k))
    DLECutFreeDeriv L ⟨X, .checkG g (fun k ↦ .fml (Side.act (L.epsG g k) .succ) θ)⟩ ↔
      DLECutFreeDeriv L (Sequent.ofPol (L.epsG g j₀) (.flatG g j₀ pas X)
        (.fml (Side.act (L.epsG g j₀) .succ) θ)) := by
  intro j₀ pas
  have hpas : (fun k (_ : k ≠ j₀) ↦ Struct.fml (Side.act (L.epsG g k) .succ) θ) = pas :=
    funext fun k ↦ funext fun hk ↦ False.elim (hk (unary_fin_eq_zero hArity k))
  have hplug : plugG j₀ pas (.fml (Side.act (L.epsG g j₀) .succ) θ) =
      fun k ↦ .fml (Side.act (L.epsG g k) .succ) θ := by
    funext k; rcases unary_fin_eq_zero hArity k with rfl; exact plugG_self j₀ pas _
  exact ⟨fun h ↦ by simpa [hpas] using DLECutFreeDeriv.display (.checkGToFlatG g j₀ X _) h,
    fun h ↦ by rw [← hplug]; exact .display (.flatGToCheckG g j₀ X pas _) h⟩

private theorem dle_unaryPosG_checkG_infR (g : G) (hArity : L.arityG g = 1)
    (hEps : L.epsG g ⟨0, by omega⟩ = .pos) {X : PrecStruct L AtProp} {α β : Formula L AtProp}
    (hα : DLECutFreeDeriv L ⟨X, .checkG g (fun k ↦ .fml (Side.act (L.epsG g k) .succ) α)⟩)
    (hβ : DLECutFreeDeriv L ⟨X, .checkG g (fun k ↦ .fml (Side.act (L.epsG g k) .succ) β)⟩) :
    DLECutFreeDeriv L ⟨X, .checkG g (fun k ↦ .fml (Side.act (L.epsG g k) .succ) (.inf α β))⟩ :=
  (dle_unaryPosG_flatG_iff g hArity X (.inf α β)).mpr
    (dle_ofPol_pos_infR hEps ((dle_unaryPosG_flatG_iff g hArity X α).mp hα)
      ((dle_unaryPosG_flatG_iff g hArity X β).mp hβ))

private theorem dle_unaryPosG_checkG_supR1 (g : G) (hArity : L.arityG g = 1)
    (hEps : L.epsG g ⟨0, by omega⟩ = .pos) {X : PrecStruct L AtProp} {α : Formula L AtProp}
    (β : Formula L AtProp)
    (hα : DLECutFreeDeriv L ⟨X, .checkG g (fun k ↦ .fml (Side.act (L.epsG g k) .succ) α)⟩) :
    DLECutFreeDeriv L ⟨X, .checkG g (fun k ↦ .fml (Side.act (L.epsG g k) .succ) (.sup α β))⟩ :=
  (dle_unaryPosG_flatG_iff g hArity X (.sup α β)).mpr
    (dle_ofPol_pos_supR1 hEps β ((dle_unaryPosG_flatG_iff g hArity X α).mp hα))

private theorem ref_unaryPosG_opGL (g : G) (hArity : L.arityG g = 1)
    (hEps : L.epsG g ⟨0, by omega⟩ = .pos) {φ ψ : Formula L AtProp}
    (hTop : DLERefDeriv L ⟨.unit .prec, .fml .succ ψ⟩)
    (hBody : DLERefDeriv L ⟨.fml .prec φ, .fml .succ ψ⟩) :
    DLERefDeriv L ⟨.fml .prec (.opG g (fun _ ↦ φ)),
      .checkG g (fun k ↦ .fml (Side.act (L.epsG g k) .succ) ψ)⟩ := by
  let j₀ : Fin (L.arityG g) := ⟨0, by omega⟩
  refine .opGL g (fun _ ↦ φ) _ j₀ (fun _ ↦ trivial) (fun k ↦ ?_) ?_
  · have hk : L.epsG g k = .pos := by rw [unary_fin_eq_zero hArity k]; exact hEps
    generalize he : L.epsG g k = e; rw [hk] at he; subst he; exact hTop
  · generalize he : L.epsG g j₀ = e; rw [hEps] at he; subst he; exact hBody

private theorem ref_supR_fml {χ φ ψ : Formula L AtProp} (hRed : Formula.IsReducedLeaf .prec χ)
    (hNotInf : ∀ A B, χ ≠ .inf A B)
    (hφ : DLERefDeriv L ⟨.fml .prec χ, .fml .succ φ⟩)
    (hψ : DLERefDeriv L ⟨.fml .prec χ, .fml .succ ψ⟩) :
    DLERefDeriv L ⟨.fml .prec χ, .fml .succ (.sup φ ψ)⟩ := by
  have hPre : ∀ (pos : StructPos (.fml .prec χ) .prec) A B,
      pos.substruct ≠ .fml .prec (.inf A B) := by
    intro pos A B hsub; rw [pos.eq_here_of_fml] at hsub; cases hsub
    exact hNotInf A B rfl
  exact .supR hRed hφ hψ (fun pos A B h ↦ (hPre pos A B h).elim)
    (fun pos A B h ↦ (hPre pos A B h).elim)
    (fun pos _ _ _ ↦ pos.fml_prec_succ_elim.elim)
    (fun pos _ _ _ ↦ pos.fml_prec_succ_elim.elim)

/-- Worked refutation derivation of $g(p \vee q) \nvdash g(p) \vee g(q)$ in $\mathrm{D.LE}^r$ for
any unary monotone connective $g \in \mathcal{G}$ and distinct atoms $p \neq q$. -/
theorem opG_sup_not_distrib_refDeriv (g : G) (hArity : L.arityG g = 1)
    (hEps : L.epsG g ⟨0, by omega⟩ = .pos) {p q : AtProp} (hne : p ≠ q) :
    DLERefDeriv L ⟨.fml .prec (.opG g (fun _ ↦ .sup (.var p) (.var q))),
      .fml .succ (.sup (.opG g (fun _ ↦ .var p)) (.opG g (fun _ ↦ .var q)))⟩ :=
  ref_supR_fml trivial (fun _ _ ↦ nofun)
    (.opGR g _ (ref_unaryPosG_opGL g hArity hEps (.ax3 p) (.supL2 (.var p) (.ax4 q p hne.symm))))
    (.opGR g _ (ref_unaryPosG_opGL g hArity hEps (.ax3 q) (.supL1 (.var q) (.ax4 p q hne))))

/-- Concrete instantiation of $g(p \vee q) \nvdash g(p) \vee g(q)$ on `unaryPosGSig` and `Fin 2`. -/
theorem opG_sup_not_distrib_refDeriv_fin2 :
    DLERefDeriv unaryPosGSig
      ⟨.fml .prec (.opG () (fun _ ↦ .sup (.var (0 : Fin 2)) (.var 1))),
       .fml .succ (.sup (.opG () (fun _ ↦ .var 0)) (.opG () (fun _ ↦ .var 1)))⟩ :=
  opG_sup_not_distrib_refDeriv () rfl rfl (by decide)

/-- Cut-free derivability of $g(p) \wedge g(q) \vdash g(p \wedge q)$ in
$\underline{\mathrm{D.LE}}$ for any unary monotone $g \in \mathcal{G}$. -/
theorem opG_inf_distrib_cutFreeDeriv (g : G) (hArity : L.arityG g = 1)
    (hEps : L.epsG g ⟨0, by omega⟩ = .pos) (p q : AtProp) :
    DLECutFreeDeriv L
      ⟨.fml .prec (.inf (.opG g (fun _ ↦ .var p)) (.opG g (fun _ ↦ .var q))),
       .fml .succ (.opG g (fun _ ↦ .inf (.var p) (.var q)))⟩ :=
  .opGR g _ (dle_unaryPosG_checkG_infR g hArity hEps
    (.infL1 _ (dle_unaryPosG_opGL g hArity hEps (.idVar p)))
    (.infL2 _ (dle_unaryPosG_opGL g hArity hEps (.idVar q))))

/-- Derivability of $g(p) \wedge g(q) \vdash g(p \wedge q)$ in $\mathrm{D.LE}$ for unary monotone
$g \in \mathcal{G}$. -/
theorem opG_inf_distrib_deriv (g : G) (hArity : L.arityG g = 1)
    (hEps : L.epsG g ⟨0, by omega⟩ = .pos) (p q : AtProp) :
    DLEDeriv L
      ⟨.fml .prec (.inf (.opG g (fun _ ↦ .var p)) (.opG g (fun _ ↦ .var q))),
       .fml .succ (.opG g (fun _ ↦ .inf (.var p) (.var q)))⟩ :=
  (opG_inf_distrib_cutFreeDeriv g hArity hEps p q).toDLEDeriv

/-- Cut-free derivability of $f(p) \vdash f(p)$ in $\underline{\mathrm{D.LE}}$. -/
theorem opF_id_cutFreeDeriv (f : F) (p : AtProp) :
    DLECutFreeDeriv L ⟨.fml .prec (.opF f (fun _ ↦ .var p)),
      .fml .succ (.opF f (fun _ ↦ .var p))⟩ :=
  DLECutFreeDeriv.id_formula _

/-- Both premises $g(p) \nvdash \check{g}(p \wedge q)$ and $g(q) \nvdash \check{g}(p \wedge q)$ of
the blocked $\wedge_L$ step are derivable in $\mathrm{D.LE}^r$ for distinct $p \neq q$. -/
theorem opG_inf_branching_premises_refDeriv (g : G) (hArity : L.arityG g = 1)
    (hEps : L.epsG g ⟨0, by omega⟩ = .pos) {p q : AtProp} (hne : p ≠ q) :
    DLERefDeriv L ⟨.fml .prec (.opG g (fun _ ↦ .var p)),
        .checkG g (fun k ↦ .fml (Side.act (L.epsG g k) .succ) (.inf (.var p) (.var q)))⟩ ∧
      DLERefDeriv L ⟨.fml .prec (.opG g (fun _ ↦ .var q)),
        .checkG g (fun k ↦ .fml (Side.act (L.epsG g k) .succ) (.inf (.var p) (.var q)))⟩ :=
  ⟨ref_unaryPosG_opGL g hArity hEps (.infR2 (.var p) (.ax3 q)) (.infR2 (.var p) (.ax4 p q hne)),
   ref_unaryPosG_opGL g hArity hEps (.infR1 (.var q) (.ax3 p))
     (.infR1 (.var q) (.ax4 q p hne.symm))⟩

/-- The succedent $\check{g}(p \wedge q)$ is branching (and hence not `IsReducedNonBranching`),
blocking the unsound application of $\wedge_L$ to $g(p) \wedge g(q) \nvdash \check{g}(p \wedge q)$.
-/
theorem checkG_inf_isBranching (g : G) (hArity : L.arityG g = 1)
    (hEps : L.epsG g ⟨0, by omega⟩ = .pos) (p q : AtProp) :
    (Struct.checkG g (fun k : Fin (L.arityG g) ↦
      Struct.fml (Side.act (L.epsG g k) .succ) (.inf (.var p) (.var q)))).IsBranching ∧
    ¬ (Struct.checkG g (fun k : Fin (L.arityG g) ↦
      Struct.fml (Side.act (L.epsG g k) .succ) (.inf (.var p) (.var q)))).IsReducedNonBranching :=
  have hb : (Struct.checkG g (fun k : Fin (L.arityG g) ↦
      Struct.fml (Side.act (L.epsG g k) .succ) (.inf (.var p) (.var q)))).IsBranching :=
    ⟨⟨0, by omega⟩, by simp [hEps]⟩
  ⟨hb, fun hr ↦ Struct.not_isBranching_of_isReducedNonBranching hr hb⟩

/-- The premise $\hat{\top} \nvdash f(p)$ is derivable via `topOpF`, while the displayed
endsequent $p \nvdash \check{f}^\sharp_i(f(p))$ violates `Sequent.NoResiduals`. -/
theorem sharpF_opF_not_noResiduals (f : F) (i : Fin (L.arityF f)) (p : AtProp)
    (pas : (k : Fin (L.arityF f)) → k ≠ i → Struct L AtProp (Side.act (L.epsF f k) .prec)) :
    DLERefDeriv L ⟨.unit .prec, .fml .succ (.opF f (fun _ ↦ .var p))⟩ ∧
      ¬ (Sequent.ofPol (L.epsF f i) (.fml (Side.act (L.epsF f i) .prec) (.var p))
          (.sharpF f i pas (.fml .succ (.opF f (fun _ ↦ .var p))))).NoResiduals :=
  ⟨.topOpF f (fun _ ↦ .var p), by simp⟩

/-! #### Source discrepancy counterexamples -/

/-- Counterexample to an unguarded $\mathrm{Ax}4$ rule without $p \neq q$: for every atom `p`,
$p \vdash p$ is cut-free derivable in $\underline{\mathrm{D.LE}}$ (and in $\mathrm{D.LE}$). -/
theorem errata_ax4_diag_cutFreeDeriv (p : AtProp) :
    DLECutFreeDeriv L ⟨.fml .prec (.var p), .fml .succ (.var p)⟩ ∧
      DLEDeriv L ⟨.fml .prec (.var p), .fml .succ (.var p)⟩ :=
  ⟨.idVar p, .idVar p⟩

/-- Counterexample to $\wedge_L$ with non-exhaustive $+\wedge / -\vee$ replacement ($I = J =
\emptyset$): for pairwise distinct atoms `p, q, r`, $p \wedge q \vdash (p \wedge q) \vee r$ is
cut-free derivable in $\underline{\mathrm{D.LE}}$, its succedent $(p \wedge q) \vee r$ is reduced
non-branching (hence residual-free and non-branching), and both $p \nvdash (p \wedge q) \vee r$ and
$q \nvdash (p \wedge q) \vee r$ are derivable in $\mathrm{D.LE}^r$. -/
theorem errata_infL_empty_subset {p q r : AtProp} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    let Y : SuccStruct L AtProp := .fml .succ (.sup (.inf (.var p) (.var q)) (.var r))
    DLECutFreeDeriv L ⟨.fml .prec (.inf (.var p) (.var q)), Y⟩ ∧
      Y.IsReducedNonBranching ∧ ¬ Y.IsBranching ∧
      DLERefDeriv L ⟨.fml .prec (.var p), Y⟩ ∧ DLERefDeriv L ⟨.fml .prec (.var q), Y⟩ :=
  ⟨.supR1 (.var r) (DLECutFreeDeriv.id_formula _), trivial, id,
   ref_supR_fml trivial (fun _ _ ↦ nofun) (.infR2 (.var p) (.ax4 p q hpq)) (.ax4 p r hpr),
   ref_supR_fml trivial (fun _ _ ↦ nofun) (.infR1 (.var q) (.ax4 q p hpq.symm)) (.ax4 q r hqr)⟩

/-- Concrete instantiation of `errata_infL_empty_subset` on `unaryPosGSig` and `Fin 3`. -/
theorem errata_infL_empty_fin3 :
    let Y : SuccStruct unaryPosGSig (Fin 3) :=
      .fml .succ (.sup (.inf (.var 0) (.var 1)) (.var 2))
    DLECutFreeDeriv unaryPosGSig ⟨.fml .prec (.inf (.var 0) (.var 1)), Y⟩ ∧
      Y.IsReducedNonBranching ∧ ¬ Y.IsBranching ∧
      DLERefDeriv unaryPosGSig ⟨.fml .prec (.var 0), Y⟩ ∧
      DLERefDeriv unaryPosGSig ⟨.fml .prec (.var 1), Y⟩ :=
  errata_infL_empty_subset (by decide) (by decide) (by decide)

/-- Counterexample to $\wedge_L$ under `NoResiduals ∧ ¬ IsBranching` without excluding displayable
$-g$ leaves: for unary monotone $g$ and pairwise distinct atoms `p, q, r`,
$g(p) \wedge g(q) \vdash g((p \wedge q) \vee r)$ is cut-free derivable in
$\underline{\mathrm{D.LE}}$, its succedent $Y = g((p \wedge q) \vee r)$ is residual-free,
non-branching, and has no $+\wedge$ or $-\vee$ structural positions, and both
$g(p) \nvdash Y$ and $g(q) \nvdash Y$ are derivable in $\mathrm{D.LE}^r$, while
`¬ Y.IsReducedNonBranching` blocks the unsound inference. -/
theorem errata_infL_opG_nonReduced (g : G) (hArity : L.arityG g = 1)
    (hEps : L.epsG g ⟨0, by omega⟩ = .pos)
    {p q r : AtProp} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    let Y : SuccStruct L AtProp :=
      .fml .succ (.opG g (fun _ ↦ .sup (.inf (.var p) (.var q)) (.var r)))
    DLECutFreeDeriv L
        ⟨.fml .prec (.inf (.opG g (fun _ ↦ .var p)) (.opG g (fun _ ↦ .var q))), Y⟩ ∧
      Y.NoResiduals ∧ ¬ Y.IsBranching ∧
      (∀ (pos : StructPos Y .prec) (A B : Formula L AtProp),
        pos.substruct ≠ .fml .prec (.inf A B)) ∧
      (∀ (pos : StructPos Y .succ) (C D : Formula L AtProp),
        pos.substruct ≠ .fml .succ (.sup C D)) ∧
      DLERefDeriv L ⟨.fml .prec (.opG g (fun _ ↦ .var p)), Y⟩ ∧
      DLERefDeriv L ⟨.fml .prec (.opG g (fun _ ↦ .var q)), Y⟩ ∧
      ¬ Y.IsReducedNonBranching := by
  intro Y
  have hValid : DLECutFreeDeriv L
      ⟨.fml .prec (.inf (.opG g (fun _ ↦ .var p)) (.opG g (fun _ ↦ .var q))), Y⟩ :=
    .opGR g _ (dle_unaryPosG_checkG_supR1 g hArity hEps (.var r)
      (dle_unaryPosG_checkG_infR g hArity hEps
        (.infL1 _ (dle_unaryPosG_opGL g hArity hEps (.idVar p)))
        (.infL2 _ (dle_unaryPosG_opGL g hArity hEps (.idVar q)))))
  have hNotBr : ¬ Y.IsBranching := by
    rintro ⟨k, hk⟩
    have hk0 : L.epsG g k = .pos := by rw [unary_fin_eq_zero hArity k]; exact hEps
    rw [hk0] at hk; exact hk
  have hTopSup : DLERefDeriv L
      ⟨.unit .prec, .fml .succ (.sup (.inf (.var p) (.var q)) (.var r))⟩ :=
    .supR trivial (.infR1 (.var q) (.ax3 p)) (.ax3 r)
      (fun pos _ _ hsub ↦ by rw [pos.eq_here_of_unit] at hsub; cases hsub)
      (fun pos _ _ hsub ↦ by rw [pos.eq_here_of_unit] at hsub; cases hsub)
      (fun pos _ _ _ ↦ pos.unit_prec_succ_elim.elim)
      (fun pos _ _ _ ↦ pos.unit_prec_succ_elim.elim)
  obtain ⟨_, _, _, hpRef, hqRef⟩ := errata_infL_empty_subset (L := L) hpq hpr hqr
  exact ⟨hValid, trivial, hNotBr,
    fun pos _ _ _ ↦ pos.fml_succ_prec_elim,
    fun pos _ _ hsub ↦ (by rw [pos.eq_here_of_fml] at hsub; cases hsub),
    .opGR g _ (ref_unaryPosG_opGL g hArity hEps hTopSup hpRef),
    .opGR g _ (ref_unaryPosG_opGL g hArity hEps hTopSup hqRef),
    id⟩

/-- Concrete instantiation of `errata_infL_opG_nonReduced` on `unaryPosGSig` and `Fin 3`. -/
theorem errata_infL_opG_fin3 :
    let Y : SuccStruct unaryPosGSig (Fin 3) :=
      .fml .succ (.opG () (fun _ ↦ .sup (.inf (.var 0) (.var 1)) (.var 2)))
    DLECutFreeDeriv unaryPosGSig
        ⟨.fml .prec (.inf (.opG () (fun _ ↦ .var 0)) (.opG () (fun _ ↦ .var 1))), Y⟩ ∧
      Y.NoResiduals ∧ ¬ Y.IsBranching ∧
      (∀ (pos : StructPos Y .prec) (A B : Formula unaryPosGSig (Fin 3)),
        pos.substruct ≠ .fml .prec (.inf A B)) ∧
      (∀ (pos : StructPos Y .succ) (C D : Formula unaryPosGSig (Fin 3)),
        pos.substruct ≠ .fml .succ (.sup C D)) ∧
      DLERefDeriv unaryPosGSig ⟨.fml .prec (.opG () (fun _ ↦ .var 0)), Y⟩ ∧
      DLERefDeriv unaryPosGSig ⟨.fml .prec (.opG () (fun _ ↦ .var 1)), Y⟩ ∧
      ¬ Y.IsReducedNonBranching :=
  errata_infL_opG_nonReduced () rfl rfl (by decide) (by decide) (by decide)

end ExamplesAndErrata

end Papers.arxiv_2605_24717
