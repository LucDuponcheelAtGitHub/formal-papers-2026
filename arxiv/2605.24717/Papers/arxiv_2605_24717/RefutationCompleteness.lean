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

import Mathlib.Data.Fintype.Order
import Papers.arxiv_2605_24717.Completeness
import Papers.arxiv_2605_24717.RefutationSoundness
public import Papers.arxiv_2605_24717.AlgebraicSemantics
public import Papers.arxiv_2605_24717.RefutationCalculus

/-!
# Operational Counterparts and Completeness of the Refutation Display Calculus $\mathrm{D.LE}^r$

This module formalizes the operational counterpart translation on residual-free display structures,
completeness of the refutation display calculus $\mathrm{D.LE}^r$ on residual-free sequents
(Theorem 2), Corollary 1 (soundness-and-completeness equivalences and syntactic bipartition of
$\mathrm{D.LE}$ and $\mathbf{L}_{\mathrm{LE}}$), and a three-element algebraic counterexample
showing that the residual-freeness hypothesis cannot be omitted in general from Corollary 1 of
`arXiv:2605.24717`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_24717.Struct.exists_nonReducedLeaf_pos` and
  `Papers.arxiv_2605_24717.Sequent.exists_reduction_of_not_isReducedNonBranching`: extraction of
  displayable non-reduced formula leaves in residual-free structures and complexity-decreasing
  one-step reduction of unprovable sequents.
- `Papers.arxiv_2605_24717.Struct.opCounterpart`,
  `Papers.arxiv_2605_24717.Struct.dleDeriv_opCounterpart_prec`,
  `Papers.arxiv_2605_24717.Struct.dleDeriv_opCounterpart_succ`,
  `Papers.arxiv_2605_24717.DLEDeriv.hatF_of_unitCheckBotPol`, and
  `Papers.arxiv_2605_24717.DLEDeriv.checkG_of_unitHatTopPol`: operational formula counterparts
  $X^\tau$ / $Y^\sigma$ of residual-free structures and structural unit-annihilation lemmas in
  $\mathrm{D.LE}$.
- `Papers.arxiv_2605_24717.DLERefDeriv.of_not_dleDeriv`,
  `Papers.arxiv_2605_24717.DLERefDeriv.iff_not_valid_of_noResiduals`,
  `Papers.arxiv_2605_24717.DLERefDeriv.iff_not_dleDeriv_of_noResiduals`,
  `Papers.arxiv_2605_24717.DLERefDeriv.iff_not_valid_of_displayEquiv_noResiduals`,
  `Papers.arxiv_2605_24717.dleDeriv_xor_dleRefDeriv_of_noResiduals`,
  `Papers.arxiv_2605_24717.basicLEDeriv_iff_not_dleRefDeriv`, and
  `Papers.arxiv_2605_24717.basicLEDeriv_xor_dleRefDeriv`: Theorem 2 and Corollary 1.
- `Papers.arxiv_2605_24717.twoUnaryFSig`, `Papers.arxiv_2605_24717.fin3TwoUnaryFAlgebra`,
  `Papers.arxiv_2605_24717.twoResidualSequent`, and
  `Papers.arxiv_2605_24717.errata_twoResidualSequent_not_dleRefDeriv_fin3`: counterexample on
  `Fin 3` for sequents whose entire display-equivalence class contains residual connectives.

## Source correspondence

- Section 4, Operational counterparts and Theorem 2 (`th:refutationcomplete`):
  `Struct.opCounterpart`, `Struct.dleDeriv_opCounterpart_prec`,
  `Struct.dleDeriv_opCounterpart_succ`, `DLEDeriv.hatF_of_unitCheckBotPol`,
  `DLEDeriv.checkG_of_unitHatTopPol`, `DLERefDeriv.of_not_dleDeriv`.
- Section 4, Corollary 1 (`cor:completeness`):
  `DLERefDeriv.of_not_valid`, `DLERefDeriv.iff_not_valid_of_noResiduals`,
  `DLERefDeriv.iff_not_dleDeriv_of_noResiduals`,
  `DLERefDeriv.iff_not_valid_of_displayEquiv_noResiduals`,
  `dleDeriv_xor_dleRefDeriv_of_noResiduals`, `basicLEDeriv_iff_not_dleRefDeriv`,
  `basicLEDeriv_xor_dleRefDeriv` (with constructive decidability in `Decidability.lean`).

## Formalization Notes

- Section 4, Corollary 1 (`cor:completeness`, `arXiv:2605.24717`): stated for arbitrary
  $\mathrm{D.LE}$-sequents $\Pi \vdash \Sigma$ without carrying forward the residual-freeness
  assumption of Theorem 2. For `twoUnaryFSig` with unary antitone $f_0$ and unary monotone $f_1$,
  the sequent $\hat{f}_0^\sharp(\check{\bot}) \vdash \check{f}_1^\sharp(\check{\bot})$
  (`twoResidualSequent`) fails in a three-element complete $\mathcal{L}$-algebra on `Fin 3`
  (`fin3TwoUnaryFAlgebra`), yet every display-equivalent sequent contains a residual connective and
  the antisequent is not derivable in $\mathrm{D.LE}^r$
  (`errata_twoResidualSequent_not_dleRefDeriv_fin3`). Accordingly, `DLERefDeriv.of_not_valid`
  assumes `S.NoResiduals`, and `DLERefDeriv.of_not_valid_of_displayEquiv_noResiduals` covers all
  sequents display-equivalent to a residual-free sequent.
-/

public section

namespace Papers.arxiv_2605_24717

universe u v w

/-! ### Non-reduced leaf extraction and one-step complexity reduction -/

section NonReducedReduction
variable {F : Type u} {G : Type v} {AtProp : Type w} {L : LESignature F G}

/-- Every residual-free display structure that is not `IsReducedNonBranching` contains a
displayable formula leaf `p.substruct = .fml t φ` that is not `Formula.IsReducedLeaf t φ`. -/
theorem Struct.exists_nonReducedLeaf_pos {s : Side} {U : Struct L AtProp s}
    (hU : U.NoResiduals) (hNR : ¬ U.IsReducedNonBranching) :
    ∃ (t : Side) (p : StructPos U t) (φ : Formula L AtProp),
      p.substruct = .fml t φ ∧ ¬ Formula.IsReducedLeaf t φ := by
  classical
  induction U with
  | fml s φ => exact ⟨s, .here (.fml s φ), φ, rfl, hNR⟩
  | unit _ => exact False.elim (hNR trivial)
  | hatF _ args ih =>
    rw [Struct.isReducedNonBranching_hatF, not_forall] at hNR
    obtain ⟨k, hk⟩ := hNR
    obtain ⟨t, rest, φ, hsub, hleaf⟩ := ih k (hU k) hk
    exact ⟨t, .hatFChild k rest, φ, hsub, hleaf⟩
  | checkG _ args ih =>
    rw [Struct.isReducedNonBranching_checkG, not_forall] at hNR
    obtain ⟨k, hk⟩ := hNR
    obtain ⟨t, rest, φ, hsub, hleaf⟩ := ih k (hU k) hk
    exact ⟨t, .checkGChild k rest, φ, hsub, hleaf⟩
  | sharpF _ _ _ _ | flatG _ _ _ _ => exact False.elim hU

/-- One-step reduction for a displayed non-reduced formula leaf `.fml t φ` against context `ctx`. -/
private theorem exists_displayed_leaf_step {t : Side} {φ : Formula L AtProp}
    (hleaf : ¬ Formula.IsReducedLeaf t φ) (ctx : Struct L AtProp t.flip)
    (hNot : ¬ DLEDeriv L (Sequent.bySide t (.fml t φ) ctx)) :
    ∃ V : Struct L AtProp t,
      V.NoResiduals ∧ V.complexity < (Struct.fml t φ).complexity ∧
        ¬ DLEDeriv L (Sequent.bySide t V ctx) ∧
        (DLERefDeriv L (Sequent.bySide t V ctx) →
          DLERefDeriv L (Sequent.bySide t (.fml t φ) ctx)) := by
  classical
  cases t with
  | prec =>
    change Struct L AtProp .succ at ctx
    cases φ with
    | var _ | bot | inf _ _ | opG _ _ => exact False.elim (hleaf trivial)
    | top =>
      exact ⟨.unit .prec, trivial, complexity_unit_lt_top,
        fun hd ↦ hNot (.topL hd), DLERefDeriv.topL⟩
    | sup A B =>
      by_cases hA : DLEDeriv L ⟨.fml .prec A, ctx⟩
      · exact ⟨.fml .prec B, trivial, by simp; omega,
          fun hB ↦ hNot (.supL hA hB), DLERefDeriv.supL2 A⟩
      · exact ⟨.fml .prec A, trivial, by simp; omega, hA, DLERefDeriv.supL1 B⟩
    | opF f φs =>
      exact ⟨.hatF f (fun k ↦ .fml (Side.act (L.epsF f k) .prec) (φs k)),
        fun _ ↦ trivial, complexity_hatF_lt_opF f φs,
        fun hd ↦ hNot (.opFL f φs hd), DLERefDeriv.opFL f φs⟩
  | succ =>
    change Struct L AtProp .prec at ctx
    cases φ with
    | var _ | top | sup _ _ | opF _ _ => exact False.elim (hleaf trivial)
    | bot =>
      exact ⟨.unit .succ, trivial, complexity_unit_lt_bot,
        fun hd ↦ hNot (.botR hd), DLERefDeriv.botR⟩
    | inf A B =>
      by_cases hA : DLEDeriv L ⟨ctx, .fml .succ A⟩
      · exact ⟨.fml .succ B, trivial, by simp; omega,
          fun hB ↦ hNot (.infR hA hB), DLERefDeriv.infR2 A⟩
      · exact ⟨.fml .succ A, trivial, by simp; omega, hA, DLERefDeriv.infR1 B⟩
    | opG g φs =>
      exact ⟨.checkG g (fun k ↦ .fml (Side.act (L.epsG g k) .succ) (φs k)),
        fun _ ↦ trivial, complexity_checkG_lt_opG g φs,
        fun hd ↦ hNot (.opGR g φs hd), DLERefDeriv.opGR g φs⟩

/-- Side-uniform one-step complexity reduction when side `s` of `Sequent.bySide s U opp` is
residual-free but not `IsReducedNonBranching`. -/
private theorem exists_bySide_reduction {s : Side} {U : Struct L AtProp s}
    {opp : Struct L AtProp s.flip} (hU : U.NoResiduals) (hopp : opp.NoResiduals)
    (hNR : ¬ U.IsReducedNonBranching) (hNot : ¬ DLEDeriv L (Sequent.bySide s U opp)) :
    ∃ S' : Sequent L AtProp,
      S'.NoResiduals ∧ S'.complexity < (Sequent.bySide s U opp).complexity ∧
        ¬ DLEDeriv L S' ∧ (DLERefDeriv L S' → DLERefDeriv L (Sequent.bySide s U opp)) := by
  obtain ⟨t, p, φ, hsub, hleaf⟩ := Struct.exists_nonReducedLeaf_pos hU hNR
  have heqU : DisplayEquiv (Sequent.bySide s U opp) (Sequent.bySide t (.fml t φ) (p.context opp)) :=
    hsub ▸ p.displayEquiv_dispSequent opp
  have hNotDisp : ¬ DLEDeriv L (Sequent.bySide t (.fml t φ) (p.context opp)) :=
    fun hd ↦ hNot ((DLEDeriv.displayEquiv_iff heqU).mpr hd)
  obtain ⟨V, hVNoRes, hVCmp, hVNot, hVLift⟩ :=
    exists_displayed_leaf_step hleaf (p.context opp) hNotDisp
  let S' := Sequent.bySide s (p.replace V) opp
  have heqV : DisplayEquiv S' (Sequent.bySide t V (p.context opp)) :=
    p.displayEquiv_replace V opp
  have hRepLt : (p.replace V).complexity < U.complexity :=
    p.complexity_replace_lt (hsub.symm ▸ hVCmp)
  refine ⟨S', (Sequent.noResiduals_bySide s _ opp).mpr ⟨p.noResiduals_replace hU hVNoRes, hopp⟩,
    ?_, fun hd ↦ hVNot (hd.displayEquiv heqV),
    fun hr ↦ (hVLift (hr.displayEquiv heqV)).displayEquiv heqU.symm⟩
  simp only [S', Sequent.complexity_bySide]
  omega

/-- One-step complexity reduction for residual-free sequents that are not reduced non-branching:
if `S` is residual-free, not derivable in $\mathrm{D.LE}$, and not `IsReducedNonBranching`, then
there exists a residual-free sequent `S'` of strictly smaller complexity that is also not derivable
in $\mathrm{D.LE}$ and whose refutation in $\mathrm{D.LE}^r$ yields a refutation of `S`. -/
theorem Sequent.exists_reduction_of_not_isReducedNonBranching {S : Sequent L AtProp}
    (hNoRes : S.NoResiduals) (hNotDeriv : ¬ DLEDeriv L S)
    (hNR : ¬ (S.lhs.IsReducedNonBranching ∧ S.rhs.IsReducedNonBranching)) :
    ∃ S' : Sequent L AtProp,
      S'.NoResiduals ∧ S'.complexity < S.complexity ∧
        ¬ DLEDeriv L S' ∧ (DLERefDeriv L S' → DLERefDeriv L S) := by
  classical
  rcases S with ⟨X, Y⟩
  by_cases hX : X.IsReducedNonBranching
  · have hY : ¬ Y.IsReducedNonBranching := fun hy ↦ hNR ⟨hX, hy⟩
    exact exists_bySide_reduction (s := .succ) hNoRes.2 hNoRes.1 hY hNotDeriv
  · exact exists_bySide_reduction (s := .prec) hNoRes.1 hNoRes.2 hX hNotDeriv

end NonReducedReduction

/-! ### Operational counterparts and structural unit-annihilation in $\mathrm{D.LE}$ -/

/-- Operational formula counterpart $X^\tau$ (`s = .prec`) and $Y^\sigma$ (`s = .succ`) of a
residual-free display structure, replacing $\hat{\top} \mapsto \top$, $\check{\bot} \mapsto \bot$,
$\hat{f} \mapsto f$, and $\check{g} \mapsto g$. -/
@[expose] def Struct.opCounterpart {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} : ∀ {s : Side} (U : Struct L AtProp s), U.NoResiduals → Formula L AtProp
  | _, .fml _ φ, _ => φ
  | _, .unit .prec, _ => .top
  | _, .unit .succ, _ => .bot
  | _, .hatF f args, h => .opF f (fun k ↦ (args k).opCounterpart (h k))
  | _, .checkG g args, h => .opG g (fun k ↦ (args k).opCounterpart (h k))
  | _, .sharpF _ _ _ _, h => False.elim h
  | _, .flatG _ _ _ _, h => False.elim h

section OpCounterpartAPI
variable {F : Type u} {G : Type v} {AtProp : Type w} {L : LESignature F G}

@[simp] theorem Struct.opCounterpart_fml (s : Side) (φ : Formula L AtProp)
    (h : (Struct.fml s φ).NoResiduals) : (Struct.fml s φ).opCounterpart h = φ := rfl

@[simp] theorem Struct.opCounterpart_unit_prec
    (h : (Struct.unit .prec : PrecStruct L AtProp).NoResiduals) :
    (Struct.unit .prec : PrecStruct L AtProp).opCounterpart h = .top := rfl

@[simp] theorem Struct.opCounterpart_unit_succ
    (h : (Struct.unit .succ : SuccStruct L AtProp).NoResiduals) :
    (Struct.unit .succ : SuccStruct L AtProp).opCounterpart h = .bot := rfl

@[simp] theorem Struct.opCounterpart_hatF (f : F)
    (args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec))
    (h : (Struct.hatF f args).NoResiduals) :
    (Struct.hatF f args).opCounterpart h = .opF f (fun k ↦ (args k).opCounterpart (h k)) := rfl

@[simp] theorem Struct.opCounterpart_checkG (g : G)
    (args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ))
    (h : (Struct.checkG g args).NoResiduals) :
    (Struct.checkG g args).opCounterpart h = .opG g (fun k ↦ (args k).opCounterpart (h k)) := rfl

private theorem bySide_to_ofPol_prec (e : Polarity)
    {U : Struct L AtProp (Side.act e .prec)} {φ : Formula L AtProp}
    (h : DLEDeriv L (Sequent.bySide (Side.act e .prec) U (.fml (Side.act e .prec).flip φ))) :
    DLEDeriv L (Sequent.ofPol e U (.fml (Side.act e .succ) φ)) := by cases e <;> exact h

private theorem bySide_to_ofPol_succ (e : Polarity)
    {V : Struct L AtProp (Side.act e .succ)} {φ : Formula L AtProp}
    (h : DLEDeriv L (Sequent.bySide (Side.act e .succ) V (.fml (Side.act e .succ).flip φ))) :
    DLEDeriv L (Sequent.ofPol e (.fml (Side.act e .prec) φ) V) := by cases e <;> exact h

/-- Simultaneous structural induction proving both $X \vdash X^\tau$ (`s = .prec`) and
$Y^\sigma \vdash Y$ (`s = .succ`) in $\mathrm{D.LE}$ for residual-free structures. -/
private theorem dleDeriv_opCounterpart_bySide :
    ∀ {s : Side} (U : Struct L AtProp s) (hU : U.NoResiduals),
      DLEDeriv L (Sequent.bySide s U (.fml s.flip (U.opCounterpart hU))) := by
  intro s U hU
  induction U with
  | fml s φ => cases s <;> exact DLEDeriv.id_formula φ
  | unit s => cases s <;> [exact .topR; exact .botL]
  | hatF f args ih =>
    exact .opFR f args (fun k ↦ (args k).opCounterpart (hU k))
      fun k ↦ bySide_to_ofPol_prec (L.epsF f k) (ih k (hU k))
  | checkG g args ih =>
    exact .opGL g (fun k ↦ (args k).opCounterpart (hU k)) args
      fun k ↦ bySide_to_ofPol_succ (L.epsG g k) (ih k (hU k))
  | sharpF _ _ _ _ | flatG _ _ _ _ => exact False.elim hU

/-- Every residual-free precedent structure $X$ satisfies $X \vdash X^\tau$ in $\mathrm{D.LE}$. -/
theorem Struct.dleDeriv_opCounterpart_prec {X : PrecStruct L AtProp} (hX : X.NoResiduals) :
    DLEDeriv L ⟨X, .fml .succ (X.opCounterpart hX)⟩ :=
  dleDeriv_opCounterpart_bySide X hX

/-- Every residual-free succedent structure $Y$ satisfies $Y^\sigma \vdash Y$ in $\mathrm{D.LE}$. -/
theorem Struct.dleDeriv_opCounterpart_succ {Y : SuccStruct L AtProp} (hY : Y.NoResiduals) :
    DLEDeriv L ⟨.fml .prec (Y.opCounterpart hY), Y⟩ :=
  dleDeriv_opCounterpart_bySide Y hY

/-- Polarized operational counterpart derivability for precedent-polarity structures:
$U \vdash^e U^\tau$ (`e = .pos`) and $U^\sigma \vdash U$ (`e = .dual`). -/
theorem Struct.dleDeriv_opCounterpart_ofPol_prec (e : Polarity)
    {U : Struct L AtProp (Side.act e .prec)} (hU : U.NoResiduals) :
    DLEDeriv L (Sequent.ofPol e U (.fml (Side.act e .succ) (U.opCounterpart hU))) := by
  cases e <;> [exact Struct.dleDeriv_opCounterpart_prec hU;
    exact Struct.dleDeriv_opCounterpart_succ hU]

/-- Polarized operational counterpart derivability for succedent-polarity structures:
$V^\sigma \vdash V$ (`e = .pos`) and $V \vdash^\partial V^\tau$ (`e = .dual`). -/
theorem Struct.dleDeriv_opCounterpart_ofPol_succ (e : Polarity)
    {V : Struct L AtProp (Side.act e .succ)} (hV : V.NoResiduals) :
    DLEDeriv L (Sequent.ofPol e (.fml (Side.act e .prec) (V.opCounterpart hV)) V) := by
  cases e <;> [exact Struct.dleDeriv_opCounterpart_succ hV;
    exact Struct.dleDeriv_opCounterpart_prec hV]

private theorem dleDeriv_ofPol_botPol_of_unitCheckBotPol (e : Polarity)
    {U : Struct L AtProp (Side.act e .prec)}
    (h : DLEDeriv L (Sequent.ofPol e U (unitCheckBotPol e))) :
    DLEDeriv L (Sequent.ofPol e U (.fml (Side.act e .succ) (Formula.botPol e))) := by
  cases e <;> [exact .botR h; exact .topL h]

private theorem dleDeriv_ofPol_topPol_of_unitHatTopPol (e : Polarity)
    {V : Struct L AtProp (Side.act e .succ)}
    (h : DLEDeriv L (Sequent.ofPol e (unitHatTopPol e) V)) :
    DLEDeriv L (Sequent.ofPol e (.fml (Side.act e .prec) (Formula.topPol e)) V) := by
  cases e <;> [exact .topL h; exact .botR h]

/-- Structural unit-annihilation for $\hat{f}$ in $\mathrm{D.LE}$: if all arguments of $\hat{f}$
are residual-free and the $i$-th argument satisfies $\Pi_i \vdash^{\varepsilon_f(i)}
\check{\bot}^{\varepsilon_f(i)}$, then $\hat{f}(\overline{\Pi}) \vdash Y$ is derivable for every
succedent structure $Y$. -/
theorem DLEDeriv.hatF_of_unitCheckBotPol {f : F}
    {args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)}
    {i : Fin (L.arityF f)} (hArgs : ∀ k, (args k).NoResiduals)
    (hi : DLEDeriv L (Sequent.ofPol (L.epsF f i) (args i) (unitCheckBotPol (L.epsF f i))))
    (Y : SuccStruct L AtProp) :
    DLEDeriv L ⟨.hatF f args, Y⟩ := by
  let θ : Fin (L.arityF f) → Formula L AtProp := fun k ↦ (args k).opCounterpart (hArgs k)
  let φs : Fin (L.arityF f) → Formula L AtProp := updateArg θ i (Formula.botPol (L.epsF f i))
  have h1 : DLEDeriv L ⟨.hatF f args, .fml .succ (.opF f φs)⟩ := by
    refine .opFR f args φs fun k ↦ ?_
    by_cases hk : k = i
    · subst hk; simp only [φs, updateArg_self]
      exact dleDeriv_ofPol_botPol_of_unitCheckBotPol (L.epsF f k) hi
    · simp only [φs, updateArg_ne _ _ _ _ hk]
      exact Struct.dleDeriv_opCounterpart_ofPol_prec (L.epsF f k) (hArgs k)
  exact .cut h1 (.cut (BasicLEDeriv.opFBot f i θ).toDLEDeriv (.botW Y .botL))

/-- Dual structural unit-annihilation for $\check{g}$ in $\mathrm{D.LE}$: if all arguments of
$\check{g}$ are residual-free and the $j$-th argument satisfies
$\hat{\top}^{\varepsilon_g(j)} \vdash^{\varepsilon_g(j)} \Sigma_j$, then
$X \vdash \check{g}(\overline{\Sigma})$ is derivable for every precedent structure $X$. -/
theorem DLEDeriv.checkG_of_unitHatTopPol {g : G}
    {args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)}
    {j : Fin (L.arityG g)} (hArgs : ∀ k, (args k).NoResiduals)
    (hj : DLEDeriv L (Sequent.ofPol (L.epsG g j) (unitHatTopPol (L.epsG g j)) (args j)))
    (X : PrecStruct L AtProp) :
    DLEDeriv L ⟨X, .checkG g args⟩ := by
  let θ : Fin (L.arityG g) → Formula L AtProp := fun k ↦ (args k).opCounterpart (hArgs k)
  let φs : Fin (L.arityG g) → Formula L AtProp := updateArg θ j (Formula.topPol (L.epsG g j))
  have h1 : DLEDeriv L ⟨.fml .prec (.opG g φs), .checkG g args⟩ := by
    refine .opGL g φs args fun k ↦ ?_
    by_cases hk : k = j
    · subst hk; simp only [φs, updateArg_self]
      exact dleDeriv_ofPol_topPol_of_unitHatTopPol (L.epsG g k) hj
    · simp only [φs, updateArg_ne _ _ _ _ hk]
      exact Struct.dleDeriv_opCounterpart_ofPol_succ (L.epsG g k) (hArgs k)
  exact .cut (.topW X .topR) (.cut (BasicLEDeriv.opGTop g j θ).toDLEDeriv h1)

end OpCounterpartAPI

/-! ### Theorem 2: Completeness of $\mathrm{D.LE}^r$ on residual-free sequents -/

section RefutationCompleteness
variable {F : Type u} {G : Type v} {AtProp : Type w} {L : LESignature F G}

private inductive ReducedPrecView : PrecStruct L AtProp → Type _
  | bot : ReducedPrecView (.fml .prec .bot)
  | inf (φ₁ φ₂ : Formula L AtProp) : ReducedPrecView (.fml .prec (.inf φ₁ φ₂))
  | var (p : AtProp) : ReducedPrecView (.fml .prec (.var p))
  | opG (g : G) (ψs : Fin (L.arityG g) → Formula L AtProp) :
      ReducedPrecView (.fml .prec (.opG g ψs))
  | unit : ReducedPrecView (.unit .prec)
  | hatF (f : F) (args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec))
      (hArgs : ∀ k, (args k).IsReducedNonBranching) : ReducedPrecView (.hatF f args)

private def toReducedPrecViewAux {s : Side} (U : Struct L AtProp s)
    (hs : s = .prec) (hU : U.IsReducedNonBranching) : ReducedPrecView (hs ▸ U) := by
  cases U with
  | sharpF _ _ _ _ | flatG _ _ _ _ => exact False.elim hU
  | checkG _ _ => nomatch hs
  | unit _ => subst hs; exact .unit
  | hatF f args => exact .hatF f args hU
  | fml _ φ =>
    subst hs; cases φ with
    | bot => exact .bot | inf φ₁ φ₂ => exact .inf φ₁ φ₂ | var p => exact .var p
    | opG g ψs => exact .opG g ψs | top | sup _ _ | opF _ _ => exact False.elim hU

private def toReducedPrecView {X : PrecStruct L AtProp} (hX : X.IsReducedNonBranching) :
    ReducedPrecView X := toReducedPrecViewAux X rfl hX

private inductive ReducedSuccView : SuccStruct L AtProp → Type _
  | top : ReducedSuccView (.fml .succ .top)
  | sup (χ₁ χ₂ : Formula L AtProp) : ReducedSuccView (.fml .succ (.sup χ₁ χ₂))
  | var (q : AtProp) : ReducedSuccView (.fml .succ (.var q))
  | opF (f : F) (φs : Fin (L.arityF f) → Formula L AtProp) :
      ReducedSuccView (.fml .succ (.opF f φs))
  | unit : ReducedSuccView (.unit .succ)
  | checkG (g : G) (args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ))
      (hArgs : ∀ k, (args k).IsReducedNonBranching) : ReducedSuccView (.checkG g args)

private def toReducedSuccViewAux {s : Side} (U : Struct L AtProp s)
    (hs : s = .succ) (hU : U.IsReducedNonBranching) : ReducedSuccView (hs ▸ U) := by
  cases U with
  | sharpF _ _ _ _ | flatG _ _ _ _ => exact False.elim hU
  | hatF _ _ => nomatch hs
  | unit _ => subst hs; exact .unit
  | checkG g args => exact .checkG g args hU
  | fml _ φ =>
    subst hs; cases φ with
    | top => exact .top | sup χ₁ χ₂ => exact .sup χ₁ χ₂ | var q => exact .var q
    | opF f φs => exact .opF f φs | bot | inf _ _ | opG _ _ => exact False.elim hU

private def toReducedSuccView {Y : SuccStruct L AtProp} (hY : Y.IsReducedNonBranching) :
    ReducedSuccView Y := toReducedSuccViewAux Y rfl hY

private theorem not_dleDeriv_replace_inf {s : Side} {U : Struct L AtProp s}
    {opp : Struct L AtProp s.flip} (hNot : ¬ DLEDeriv L (Sequent.bySide s U opp))
    (p : StructPos U .prec) (A B : Formula L AtProp) (hsub : p.substruct = .fml .prec (.inf A B)) :
    ¬ DLEDeriv L (Sequent.bySide s (p.replace (.fml .prec A)) opp) ∧
      ¬ DLEDeriv L (Sequent.bySide s (p.replace (.fml .prec B)) opp) := by
  have heqU : DisplayEquiv (Sequent.bySide s U opp) ⟨.fml .prec (.inf A B), p.context opp⟩ :=
    hsub ▸ p.displayEquiv_dispSequent opp
  exact ⟨fun hA ↦ hNot ((DLEDeriv.infL1 B
      (hA.displayEquiv (p.displayEquiv_replace (.fml .prec A) opp))).displayEquiv heqU.symm),
    fun hB ↦ hNot ((DLEDeriv.infL2 A
      (hB.displayEquiv (p.displayEquiv_replace (.fml .prec B) opp))).displayEquiv heqU.symm)⟩

private theorem not_dleDeriv_replace_sup {s : Side} {U : Struct L AtProp s}
    {opp : Struct L AtProp s.flip} (hNot : ¬ DLEDeriv L (Sequent.bySide s U opp))
    (q : StructPos U .succ) (C D : Formula L AtProp) (hsub : q.substruct = .fml .succ (.sup C D)) :
    ¬ DLEDeriv L (Sequent.bySide s (q.replace (.fml .succ C)) opp) ∧
      ¬ DLEDeriv L (Sequent.bySide s (q.replace (.fml .succ D)) opp) := by
  have heqU : DisplayEquiv (Sequent.bySide s U opp) ⟨q.context opp, .fml .succ (.sup C D)⟩ :=
    hsub ▸ q.displayEquiv_dispSequent opp
  exact ⟨fun hC ↦ hNot ((DLEDeriv.supR1 D
      (hC.displayEquiv (q.displayEquiv_replace (.fml .succ C) opp))).displayEquiv heqU.symm),
    fun hD ↦ hNot ((DLEDeriv.supR2 C
      (hD.displayEquiv (q.displayEquiv_replace (.fml .succ D) opp))).displayEquiv heqU.symm)⟩

private theorem complexity_coord_le {n : ℕ} (w : Fin n → ℕ) (k : Fin n) :
    w k ≤ ∑ m, w m := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; omega

private theorem dleRefDeriv_supR_step {X : PrecStruct L AtProp} {χ₁ χ₂ : Formula L AtProp}
    (hX : X.IsReducedNonBranching)
    (hNotDeriv : ¬ DLEDeriv L ⟨X, .fml .succ (.sup χ₁ χ₂)⟩)
    (ihS : ∀ {T : Sequent L AtProp},
      T.complexity < (Sequent.mk X (.fml .succ (.sup χ₁ χ₂))).complexity →
      T.NoResiduals → ¬ DLEDeriv L T → DLERefDeriv L T) :
    DLERefDeriv L ⟨X, .fml .succ (.sup χ₁ χ₂)⟩ := by
  have hXNoRes := Struct.noResiduals_of_isReducedNonBranching hX
  refine DLERefDeriv.supR_and hX
    (ihS (by simp; omega) ⟨hXNoRes, trivial⟩ fun hd ↦ hNotDeriv (.supR1 χ₂ hd))
    (ihS (by simp; omega) ⟨hXNoRes, trivial⟩ fun hd ↦ hNotDeriv (.supR2 χ₁ hd))
    (fun p A B hsub ↦ ?_) (fun q C D hsub ↦ ?_)
  · obtain ⟨hNA, hNB⟩ := not_dleDeriv_replace_inf (s := .prec) hNotDeriv p A B hsub
    have hltA := p.complexity_replace_lt (V := .fml .prec A) (by rw [hsub]; simp; omega)
    have hltB := p.complexity_replace_lt (V := .fml .prec B) (by rw [hsub]; simp; omega)
    exact ⟨ihS (by simp; omega) ⟨p.noResiduals_replace hXNoRes trivial, trivial⟩ hNA,
      ihS (by simp; omega) ⟨p.noResiduals_replace hXNoRes trivial, trivial⟩ hNB⟩
  · obtain ⟨hNC, hND⟩ := not_dleDeriv_replace_sup (s := .prec) hNotDeriv q C D hsub
    have hltC := q.complexity_replace_lt (V := .fml .succ C) (by rw [hsub]; simp; omega)
    have hltD := q.complexity_replace_lt (V := .fml .succ D) (by rw [hsub]; simp; omega)
    exact ⟨ihS (by simp; omega) ⟨q.noResiduals_replace hXNoRes trivial, trivial⟩ hNC,
      ihS (by simp; omega) ⟨q.noResiduals_replace hXNoRes trivial, trivial⟩ hND⟩

private theorem dleRefDeriv_checkG_premises {X : PrecStruct L AtProp} {g : G}
    {argsG : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)}
    (hAG : ∀ k, (argsG k).NoResiduals) (hNotDeriv : ¬ DLEDeriv L ⟨X, .checkG g argsG⟩)
    (ihXY : ∀ {T : Sequent L AtProp}, T.complexity < (Sequent.mk X (.checkG g argsG)).complexity →
      T.NoResiduals → ¬ DLEDeriv L T → DLERefDeriv L T) :
    ∀ k, DLERefDeriv L (Sequent.ofPol (L.epsG g k) (unitHatTopPol (L.epsG g k)) (argsG k)) := by
  intro k
  refine ihXY ?_ ((Sequent.noResiduals_ofPol _ _ _).mpr ⟨trivial, hAG k⟩)
    fun hk ↦ hNotDeriv (DLEDeriv.checkG_of_unitHatTopPol hAG hk X)
  have hle := complexity_coord_le (fun m ↦ (argsG m).complexity) k
  simp only [Sequent.complexity_ofPol, Struct.complexity_unitHatTopPol,
    Sequent.complexity_mk, Struct.complexity_checkG]
  omega

/-- Syntactic refutation completeness on residual-free sequents: every residual-free sequent `S`
that is not derivable in $\mathrm{D.LE}$ has a refutation derivation in $\mathrm{D.LE}^r$. -/
theorem DLERefDeriv.of_not_dleDeriv {S : Sequent L AtProp}
    (hNoRes : S.NoResiduals) (hNotDeriv : ¬ DLEDeriv L S) : DLERefDeriv L S := by
  classical
  generalize hn : S.complexity = n
  induction n using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hRed : S.lhs.IsReducedNonBranching ∧ S.rhs.IsReducedNonBranching
    · rcases S with ⟨X, Y⟩
      rcases hRed with ⟨hX, hY⟩
      rcases hNoRes with ⟨hXNoRes, hYNoRes⟩
      have ihXY : ∀ {T : Sequent L AtProp}, T.complexity < (Sequent.mk X Y).complexity →
          T.NoResiduals → ¬ DLEDeriv L T → DLERefDeriv L T :=
        fun hlt hNR hND ↦ ih _ (hn ▸ hlt) hNR hND rfl
      rcases toReducedPrecView hX with _ | ⟨φ₁, φ₂⟩ | ⟨p⟩ | ⟨g₁, ψs⟩ | _ | ⟨f₁, argsF, _⟩
      · exact False.elim (hNotDeriv (.botW Y .botL))
      · refine DLERefDeriv.infL_and hY
          (ihXY (by simp; omega) ⟨trivial, hYNoRes⟩ fun hd ↦ hNotDeriv (.infL1 φ₂ hd))
          (ihXY (by simp; omega) ⟨trivial, hYNoRes⟩ fun hd ↦ hNotDeriv (.infL2 φ₁ hd))
          (fun p A B hsub ↦ ?_) (fun q C D hsub ↦ ?_)
        · obtain ⟨hNA, hNB⟩ := not_dleDeriv_replace_inf (s := .succ) hNotDeriv p A B hsub
          have hltA := p.complexity_replace_lt (V := .fml .prec A) (by rw [hsub]; simp; omega)
          have hltB := p.complexity_replace_lt (V := .fml .prec B) (by rw [hsub]; simp; omega)
          exact ⟨ihXY (by simp; omega) ⟨trivial, p.noResiduals_replace hYNoRes trivial⟩ hNA,
            ihXY (by simp; omega) ⟨trivial, p.noResiduals_replace hYNoRes trivial⟩ hNB⟩
        · obtain ⟨hNC, hND⟩ := not_dleDeriv_replace_sup (s := .succ) hNotDeriv q C D hsub
          have hltC := q.complexity_replace_lt (V := .fml .succ C) (by rw [hsub]; simp; omega)
          have hltD := q.complexity_replace_lt (V := .fml .succ D) (by rw [hsub]; simp; omega)
          exact ⟨ihXY (by simp; omega) ⟨trivial, q.noResiduals_replace hYNoRes trivial⟩ hNC,
            ihXY (by simp; omega) ⟨trivial, q.noResiduals_replace hYNoRes trivial⟩ hND⟩
      · rcases toReducedSuccView hY with _ | ⟨χ₁, χ₂⟩ | ⟨q⟩ | ⟨f₂, φs⟩ | _ | ⟨g₂, argsG, _⟩
        · exact False.elim (hNotDeriv (.topW _ .topR))
        · exact dleRefDeriv_supR_step hX hNotDeriv ihXY
        · by_cases hpq : p = q
          · subst hpq; exact False.elim (hNotDeriv (.idVar p))
          · exact .ax4 p q hpq
        · exact .varOpF p f₂ φs
        · exact .ax2 p
        · exact .varCheckG p g₂ argsG hYNoRes (dleRefDeriv_checkG_premises hYNoRes hNotDeriv ihXY)
      · rcases toReducedSuccView hY with _ | ⟨χ₁, χ₂⟩ | ⟨q⟩ | ⟨f₂, φs⟩ | _ | ⟨g₂, argsG, _⟩
        · exact False.elim (hNotDeriv (.topW _ .topR))
        · exact dleRefDeriv_supR_step hX hNotDeriv ihXY
        · exact .opGVar g₁ ψs q
        · exact .opGOpF g₁ ψs f₂ φs
        · exact .opGBot g₁ ψs
        · have hRG := dleRefDeriv_checkG_premises hYNoRes hNotDeriv ihXY
          by_cases hgg : g₁ = g₂
          · subst hgg
            obtain ⟨j, hj⟩ := not_forall.mp fun hAll ↦ hNotDeriv (.opGL g₁ ψs argsG hAll)
            refine .opGL g₁ ψs argsG j hYNoRes hRG
              (ihXY ?_ ((Sequent.noResiduals_ofPol _ _ _).mpr ⟨trivial, hYNoRes j⟩) hj)
            have h1 := complexity_coord_le (fun k ↦ (ψs k).complexity) j
            have h2 := complexity_coord_le (fun k ↦ (argsG k).complexity) j
            simp only [Sequent.complexity_ofPol, Struct.complexity_fml, Sequent.complexity_mk,
              Formula.complexity_opG, Struct.complexity_checkG]
            omega
          · exact .opGLNe g₁ g₂ hgg ψs argsG hYNoRes hRG
      · rcases toReducedSuccView hY with _ | ⟨χ₁, χ₂⟩ | ⟨q⟩ | ⟨f₂, φs⟩ | _ | ⟨g₂, argsG, _⟩
        · exact False.elim (hNotDeriv (.topW _ .topR))
        · exact dleRefDeriv_supR_step hX hNotDeriv ihXY
        · exact .ax3 q
        · exact .topOpF f₂ φs
        · exact .ax1
        · exact .topCheckG g₂ argsG hYNoRes (dleRefDeriv_checkG_premises hYNoRes hNotDeriv ihXY)
      · have hRF : ∀ k, DLERefDeriv L
            (Sequent.ofPol (L.epsF f₁ k) (argsF k) (unitCheckBotPol (L.epsF f₁ k))) := by
          intro k
          refine ihXY ?_ ((Sequent.noResiduals_ofPol _ _ _).mpr ⟨hXNoRes k, trivial⟩)
            fun hk ↦ hNotDeriv (DLEDeriv.hatF_of_unitCheckBotPol hXNoRes hk Y)
          have hle := complexity_coord_le (fun m ↦ (argsF m).complexity) k
          simp only [Sequent.complexity_ofPol, Struct.complexity_unitCheckBotPol,
            Sequent.complexity_mk, Struct.complexity_hatF]
          omega
        rcases toReducedSuccView hY with _ | ⟨χ₁, χ₂⟩ | ⟨q⟩ | ⟨f₂, φs⟩ | _ | ⟨g₂, argsG, _⟩
        · exact False.elim (hNotDeriv (.topW _ .topR))
        · exact dleRefDeriv_supR_step hX hNotDeriv ihXY
        · exact .hatFVar f₁ argsF q hXNoRes hRF
        · by_cases hff : f₁ = f₂
          · subst hff
            obtain ⟨j, hj⟩ := not_forall.mp fun hAll ↦ hNotDeriv (.opFR f₁ argsF φs hAll)
            refine .opFR f₁ argsF φs j hXNoRes hRF
              (ihXY ?_ ((Sequent.noResiduals_ofPol _ _ _).mpr ⟨hXNoRes j, trivial⟩) hj)
            have h1 := complexity_coord_le (fun k ↦ (argsF k).complexity) j
            have h2 := complexity_coord_le (fun k ↦ (φs k).complexity) j
            simp only [Sequent.complexity_ofPol, Struct.complexity_fml, Sequent.complexity_mk,
              Struct.complexity_hatF, Formula.complexity_opF]
            omega
          · exact .opFRNe f₁ f₂ hff argsF φs hXNoRes hRF
        · exact .hatFBot f₁ argsF hXNoRes hRF
        · exact .hatFCheckG f₁ argsF g₂ argsG hXNoRes hYNoRes hRF
            (dleRefDeriv_checkG_premises hYNoRes hNotDeriv ihXY)
    · obtain ⟨S', hS'NoRes, hS'Cmp, hS'NotDeriv, hLift⟩ :=
        Sequent.exists_reduction_of_not_isReducedNonBranching hNoRes hNotDeriv hRed
      exact hLift (ih _ (hn ▸ hS'Cmp) hS'NoRes hS'NotDeriv rfl)

/-- Cut-free completeness corollary: every residual-free sequent not cut-free derivable in
$\underline{\mathrm{D.LE}}$ is refutable in $\mathrm{D.LE}^r$. -/
theorem DLERefDeriv.of_not_dleCutFreeDeriv {S : Sequent L AtProp}
    (hNoRes : S.NoResiduals) (h : ¬ DLECutFreeDeriv L S) : DLERefDeriv L S :=
  DLERefDeriv.of_not_dleDeriv hNoRes fun hd ↦ h (DLEDeriv.cut_elimination.mp hd)

/-- Algebraic refutation completeness on residual-free sequents: every residual-free sequent `S`
that is not valid in the class of complete $\mathcal{L}$-algebras is refutable in
$\mathrm{D.LE}^r$. -/
theorem DLERefDeriv.of_not_valid {S : Sequent L AtProp}
    (hNoRes : S.NoResiduals) (h : ¬ Sequent.Valid L S) : DLERefDeriv L S :=
  DLERefDeriv.of_not_dleDeriv hNoRes fun hd ↦ h hd.valid

/-- Refutation completeness for any sequent display-equivalent to a residual-free sequent `S₀`:
if `S` is not derivable in $\mathrm{D.LE}$, then `S` is refutable in $\mathrm{D.LE}^r$. -/
theorem DLERefDeriv.of_not_dleDeriv_of_displayEquiv_noResiduals {S S₀ : Sequent L AtProp}
    (heq : DisplayEquiv S S₀) (hNoRes : S₀.NoResiduals) (h : ¬ DLEDeriv L S) :
    DLERefDeriv L S :=
  (DLERefDeriv.of_not_dleDeriv hNoRes fun hd₀ ↦
    h ((DLEDeriv.displayEquiv_iff heq).mpr hd₀)).displayEquiv heq.symm

/-- Algebraic refutation completeness for any sequent display-equivalent to a residual-free sequent
`S₀`: if `S` is not valid in all complete $\mathcal{L}$-algebras, then `S` is refutable in
$\mathrm{D.LE}^r$. -/
theorem DLERefDeriv.of_not_valid_of_displayEquiv_noResiduals {S S₀ : Sequent L AtProp}
    (heq : DisplayEquiv S S₀) (hNoRes : S₀.NoResiduals) (h : ¬ Sequent.Valid L S) :
    DLERefDeriv L S :=
  DLERefDeriv.of_not_dleDeriv_of_displayEquiv_noResiduals heq hNoRes fun hd ↦ h hd.valid

/-- Soundness and completeness of $\mathrm{D.LE}^r$ with respect to algebraic non-validity on
residual-free sequents. -/
theorem DLERefDeriv.iff_not_valid_of_noResiduals {S : Sequent L AtProp} (hNoRes : S.NoResiduals) :
    DLERefDeriv L S ↔ ¬ Sequent.Valid L S :=
  ⟨DLERefDeriv.not_valid, DLERefDeriv.of_not_valid hNoRes⟩

/-- Syntactic soundness and completeness of $\mathrm{D.LE}^r$ against $\mathrm{D.LE}$ on
residual-free sequents. -/
theorem DLERefDeriv.iff_not_dleDeriv_of_noResiduals {S : Sequent L AtProp}
    (hNoRes : S.NoResiduals) : DLERefDeriv L S ↔ ¬ DLEDeriv L S :=
  ⟨DLERefDeriv.not_dleDeriv, DLERefDeriv.of_not_dleDeriv hNoRes⟩

/-- Soundness and completeness of $\mathrm{D.LE}^r$ with respect to algebraic non-validity for any
sequent display-equivalent to a residual-free sequent `S₀`. -/
theorem DLERefDeriv.iff_not_valid_of_displayEquiv_noResiduals {S S₀ : Sequent L AtProp}
    (heq : DisplayEquiv S S₀) (hNoRes : S₀.NoResiduals) :
    DLERefDeriv L S ↔ ¬ Sequent.Valid L S :=
  ⟨DLERefDeriv.not_valid, DLERefDeriv.of_not_valid_of_displayEquiv_noResiduals heq hNoRes⟩

/-- Exclusive syntactic bipartition: every residual-free sequent is derivable in $\mathrm{D.LE}$ or
refutable in $\mathrm{D.LE}^r$, and never both. -/
theorem dleDeriv_xor_dleRefDeriv_of_noResiduals {S : Sequent L AtProp} (hNoRes : S.NoResiduals) :
    Xor (DLEDeriv L S) (DLERefDeriv L S) := by
  classical
  by_cases h : DLEDeriv L S
  · exact Or.inl ⟨h, fun hr ↦ hr.not_dleDeriv h⟩
  · exact Or.inr ⟨DLERefDeriv.of_not_dleDeriv hNoRes h, h⟩

/-- Proof-or-refutation dichotomy for the basic normal logic $\mathbf{L}_{\mathrm{LE}}$: for every
pair of formulas `φ, ψ`, either $\varphi \vdash \psi$ is derivable in $\mathbf{L}_{\mathrm{LE}}$ or
$\varphi \nvdash \psi$ is derivable in $\mathrm{D.LE}^r$. -/
theorem BasicLEDeriv.or_dleRefDeriv (φ ψ : Formula L AtProp) :
    BasicLEDeriv L φ ψ ∨ DLERefDeriv L ⟨.fml .prec φ, .fml .succ ψ⟩ := by
  classical
  by_cases h : BasicLEDeriv L φ ψ
  · exact Or.inl h
  · exact Or.inr (DLERefDeriv.of_not_dleDeriv ⟨trivial, trivial⟩
      fun hd ↦ h (BasicLEDeriv.iff_dleDeriv.mpr hd))

/-- Equivalence on $\mathcal{L}_{\mathrm{LE}}$-formulas: $\varphi \vdash \psi$ is derivable in
$\mathbf{L}_{\mathrm{LE}}$ if and only if $\varphi \nvdash \psi$ is not derivable in
$\mathrm{D.LE}^r$. -/
theorem basicLEDeriv_iff_not_dleRefDeriv (φ ψ : Formula L AtProp) :
    BasicLEDeriv L φ ψ ↔ ¬ DLERefDeriv L ⟨.fml .prec φ, .fml .succ ψ⟩ :=
  ⟨BasicLEDeriv.not_dleRefDeriv, fun hnr ↦ (BasicLEDeriv.or_dleRefDeriv φ ψ).resolve_right hnr⟩

/-- Exclusive syntactic bipartition for $\mathbf{L}_{\mathrm{LE}}$-formulas: every formula sequent
$\varphi \vdash \psi$ is either derivable in $\mathbf{L}_{\mathrm{LE}}$ or refutable in
$\mathrm{D.LE}^r$, and never both. -/
theorem basicLEDeriv_xor_dleRefDeriv (φ ψ : Formula L AtProp) :
    Xor (BasicLEDeriv L φ ψ) (DLERefDeriv L ⟨.fml .prec φ, .fml .succ ψ⟩) :=
  (BasicLEDeriv.or_dleRefDeriv φ ψ).imp
    (fun h ↦ ⟨h, h.not_dleRefDeriv⟩) (fun hr ↦ ⟨hr, fun h ↦ h.not_dleRefDeriv hr⟩)

end RefutationCompleteness

/-! ### Source discrepancy counterexample for Corollary 1 without residual-freeness -/

/-- LE-signature with two unary $\mathcal{F}$-connectives (`false` antitone of order-type
$\langle \partial \rangle$, `true` monotone of order-type $\langle 1 \rangle$) and no
$\mathcal{G}$-connectives. -/
abbrev twoUnaryFSig : LESignature Bool Empty where
  arityF _ := 1
  arityG := Empty.elim
  epsF
    | false, _ => .dual
    | true, _ => .pos
  epsG g := g.elim

section Fin3Counterexample

/-- Complete lattice structure on the finite chain `Fin 3` (`0 < 1 < 2`). -/
@[instance_reducible]
noncomputable local instance instCompleteLatticeFin3 : CompleteLattice (Fin 3) :=
  Fintype.toCompleteLattice (Fin 3)

/-- Three-element complete $\mathcal{L}$-algebra on `Fin 3` (`0 < 1 < 2`) for `twoUnaryFSig`, where
antitone `opF false` maps `2 ↦ 0, 1 ↦ 0, 0 ↦ 2` (preserving all infima by reversing them to
suprema) and monotone `opF true` maps `0 ↦ 0, 1 ↦ 2, 2 ↦ 2` (preserving all suprema). -/
@[expose] noncomputable def fin3TwoUnaryFAlgebra : CompleteLEAlgebra twoUnaryFSig (Fin 3) where
  opF b c := match b with
    | false => if c 0 = 2 then 0 else if c 0 = 1 then 0 else 2
    | true => if c 0 = 0 then 0 else 2
  opG g := g.elim
  opF_sSup_pos := by
    rintro (_ | _) i hi args S
    · nomatch hi
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      simp only [updateArg_self]
      by_cases h0 : ∀ x ∈ S, x = (0 : Fin 3)
      · have hs : sSup S = 0 := le_antisymm (sSup_le fun x hx ↦ (h0 x hx).le) (Fin.zero_le _)
        have hr : (⨆ x ∈ S, if x = (0 : Fin 3) then (0 : Fin 3) else 2) = 0 :=
          le_antisymm (iSup₂_le fun x hx ↦ by simp [h0 x hx]) (Fin.zero_le _)
        simp [hs, hr]
      · push Not at h0
        obtain ⟨x₀, hx₀S, hx₀ne⟩ := h0
        have hs : sSup S ≠ 0 :=
          fun heq ↦ hx₀ne (le_antisymm (heq ▸ le_sSup hx₀S) (Fin.zero_le _))
        have hr : (⨆ x ∈ S, if x = (0 : Fin 3) then (0 : Fin 3) else 2) = 2 :=
          le_antisymm (iSup₂_le fun _ _ ↦ by omega) (le_iSup₂_of_le x₀ hx₀S (by simp [hx₀ne]))
        simp [hs, hr]
  opF_sInf_dual := by
    rintro (_ | _) i hi args S
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      simp only [updateArg_self]
      have hfn : ∀ x : Fin 3, (if x = 2 then (0 : Fin 3) else if x = 1 then 0 else 2) =
          if x = 0 then 2 else 0 := by rintro ⟨_ | _ | _ | _, _⟩ <;> [rfl; rfl; rfl; omega]
      simp_rw [hfn]
      by_cases h0 : (0 : Fin 3) ∈ S
      · have hs : sInf S = 0 := le_antisymm (sInf_le h0) (Fin.zero_le _)
        have hr : (⨆ x ∈ S, if x = (0 : Fin 3) then (2 : Fin 3) else 0) = 2 :=
          le_antisymm (iSup₂_le fun _ _ ↦ by omega) (le_iSup₂_of_le 0 h0 le_rfl)
        simp [hs, hr]
      · have hs : sInf S ≠ 0 := by
          have h1 : (1 : Fin 3) ≤ sInf S := le_sInf fun x hx ↦ by
            have hne : x ≠ 0 := fun heq ↦ h0 (heq ▸ hx); omega
          omega
        have hr : (⨆ x ∈ S, if x = (0 : Fin 3) then (2 : Fin 3) else 0) = 0 :=
          le_antisymm (iSup₂_le fun x hx ↦ by
            have hne : x ≠ 0 := fun heq ↦ h0 (heq ▸ hx); simp [hne]) (Fin.zero_le _)
        simp [hs, hr]
    · nomatch hi
  opG_sInf_pos g := g.elim
  opG_sSup_dual g := g.elim

/-- Sequent $\hat{f}_0^\sharp(\check{\bot}) \vdash \check{f}_1^\sharp(\check{\bot})$ containing
residual structural connectives on both sides. -/
@[expose] def twoResidualSequent : Sequent twoUnaryFSig Unit :=
  ⟨.sharpF false ⟨0, by decide⟩
      (fun _ hk ↦ False.elim (hk (Subsingleton.elim _ _))) (.unit .succ),
   .sharpF true ⟨0, by decide⟩
      (fun _ hk ↦ False.elim (hk (Subsingleton.elim _ _))) (.unit .succ)⟩

private def errataSeq1 : Sequent twoUnaryFSig Unit :=
  ⟨.hatF true (fun _ ↦ twoResidualSequent.lhs), .unit .succ⟩
private def errataSeq2 : Sequent twoUnaryFSig Unit :=
  ⟨.hatF false (fun _ ↦ twoResidualSequent.rhs), .unit .succ⟩
private def inErrataOrbit (S : Sequent twoUnaryFSig Unit) : Prop :=
  S = twoResidualSequent ∨ S = errataSeq1 ∨ S = errataSeq2

private theorem errata_pas_eq {α : Fin 1 → Type} (u : (k : Fin 1) → α k) :
    (fun k (_ : k ≠ (⟨0, by decide⟩ : Fin 1)) ↦ u k) =
      fun _ hk ↦ False.elim (hk (Subsingleton.elim _ _)) :=
  funext fun _ ↦ funext fun hk ↦ False.elim (hk (Subsingleton.elim _ _))

private theorem inErrataOrbit_step {T₁ T₂ : Sequent twoUnaryFSig Unit}
    (hs : DisplayStep T₁ T₂) (h₁ : inErrataOrbit T₁) : inErrataOrbit T₂ := by
  cases hs with
  | checkGToFlatG g | flatGToCheckG g => exact g.elim
  | hatFToSharpF b i args Y =>
    rcases h₁ with h | h | h
    · nomatch h
    · injection h with hl hr; subst hr
      cases b
      · nomatch hl
      · injection hl with _ hargs; subst hargs
        obtain rfl : i = ⟨0, by decide⟩ := Subsingleton.elim _ _
        rw [errata_pas_eq (fun _ ↦ twoResidualSequent.lhs)]; exact Or.inl rfl
    · injection h with hl hr; subst hr
      cases b
      · injection hl with _ hargs; subst hargs
        obtain rfl : i = ⟨0, by decide⟩ := Subsingleton.elim _ _
        rw [errata_pas_eq (fun _ ↦ twoResidualSequent.rhs)]; exact Or.inl rfl
      · nomatch hl
  | sharpFToHatF b i pas X Y =>
    cases b <;> obtain rfl : i = ⟨0, by decide⟩ := Subsingleton.elim _ _
    · rcases h₁ with h | h | h
      · injection h with hl hr; injection hl with _ _ _ hY; subst hY
        refine Or.inr (Or.inr (Sequent.ext (congrArg (Struct.hatF false) (funext fun k ↦ ?_)) rfl))
        obtain rfl : k = ⟨0, by decide⟩ := Subsingleton.elim _ _
        exact (plugF_self _ pas X).trans hr
      · nomatch h
      · nomatch h
    · rcases h₁ with h | h | h
      · injection h with hl hr; injection hr with _ _ _ hY; subst hY
        refine Or.inr (Or.inl (Sequent.ext (congrArg (Struct.hatF true) (funext fun k ↦ ?_)) rfl))
        obtain rfl : k = ⟨0, by decide⟩ := Subsingleton.elim _ _
        exact (plugF_self _ pas X).trans hl
      · nomatch h
      · nomatch h

private theorem inErrataOrbit_of_displayEquiv {S' : Sequent twoUnaryFSig Unit}
    (heq : DisplayEquiv twoResidualSequent S') : inErrataOrbit S' := by
  suffices ∀ {T₁ T₂}, DisplayEquiv T₁ T₂ → (inErrataOrbit T₁ ↔ inErrataOrbit T₂) from
    (this heq).mp (Or.inl rfl)
  intro T₁ T₂ h
  induction h with
  | rel _ _ hs => exact ⟨inErrataOrbit_step hs, inErrataOrbit_step hs.symm⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem not_noResiduals_of_inErrataOrbit {S : Sequent twoUnaryFSig Unit}
    (horb : inErrataOrbit S) : ¬ S.NoResiduals := by
  rcases horb with rfl | rfl | rfl <;> [exact fun h ↦ h.1; exact fun h ↦ h.1 0; exact fun h ↦ h.1 0]

private theorem not_inErrataOrbit_of_dleRefDeriv {S : Sequent twoUnaryFSig Unit}
    (h : DLERefDeriv twoUnaryFSig S) : ¬ inErrataOrbit S := by
  induction h with
  | display hs _ ih => exact fun horb ↦ ih (inErrataOrbit_step hs.symm horb)
  | hatFBot _ _ hNoRes _ =>
    exact fun horb ↦ not_noResiduals_of_inErrataOrbit horb ⟨hNoRes, trivial⟩
  | _ => rintro (horb | horb | horb) <;> nomatch horb

/-- Counterexample showing that algebraic refutation completeness of $\mathrm{D.LE}^r$ requires
residual-freeness up to display equivalence: `twoResidualSequent` is not algebraically valid
(failing in `fin3TwoUnaryFAlgebra` on `Fin 3`) and hence not derivable in $\mathrm{D.LE}$, yet it
is not derivable in $\mathrm{D.LE}^r$ and every display-equivalent sequent contains residuals. -/
theorem errata_twoResidualSequent_not_dleRefDeriv_fin3 :
    ¬ Sequent.Valid twoUnaryFSig twoResidualSequent ∧
      ¬ DLEDeriv twoUnaryFSig twoResidualSequent ∧
      ¬ DLERefDeriv twoUnaryFSig twoResidualSequent ∧
      (∀ S', DisplayEquiv twoResidualSequent S' → ¬ S'.NoResiduals) := by
  have hNotValid : ¬ Sequent.Valid twoUnaryFSig twoResidualSequent := by
    intro hval
    have hbot : (⊥ : Fin 3) = 0 := le_antisymm bot_le (Fin.zero_le _)
    let v : Unit → Fin 3 := fun _ ↦ 0
    have hstep : DisplayStep errataSeq1 twoResidualSequent := by
      have hs := DisplayStep.hatFToSharpF (L := twoUnaryFSig) true ⟨0, by decide⟩
        (fun _ ↦ twoResidualSequent.lhs) (.unit .succ)
      rwa [errata_pas_eq (fun _ ↦ twoResidualSequent.lhs)] at hs
    have hS1 : Sequent.ValidIn fin3TwoUnaryFAlgebra v errataSeq1 :=
      (hstep.validIn_iff fin3TwoUnaryFAlgebra v).mpr (hval (Fin 3) fin3TwoUnaryFAlgebra v)
    let x₀ : Fin 3 := fin3TwoUnaryFAlgebra.evalStruct v twoResidualSequent.lhs
    have hx₀_ne : x₀ ≠ 0 := by
      intro hx0
      have hx0_eq : x₀ = fin3TwoUnaryFAlgebra.sharpF false ⟨0, by decide⟩ (fun _ ↦ ⊥) ⊥ :=
        fin3TwoUnaryFAlgebra.sharpF_congr false ⟨0, by decide⟩
          (fun _ hk ↦ False.elim (hk (Subsingleton.elim _ _))) ⊥
      have hiff := fin3TwoUnaryFAlgebra.opF_le_iff_sharpF false ⟨0, by decide⟩ (fun _ ↦ ⊥) 0 ⊥
      have hle : fin3TwoUnaryFAlgebra.opF false
          (updateArg (fun _ : Fin 1 ↦ (⊥ : Fin 3)) ⟨0, by decide⟩ 0) ≤ ⊥ :=
        hiff.mpr (hx0_eq ▸ hx0.le)
      have heval : fin3TwoUnaryFAlgebra.opF false
          (updateArg (fun _ : Fin 1 ↦ (⊥ : Fin 3)) ⟨0, by decide⟩ 0) = 2 := by
        change (if updateArg (fun _ : Fin 1 ↦ (⊥ : Fin 3)) ⟨0, by decide⟩ 0 0 = 2 then (0 : Fin 3)
          else if updateArg (fun _ : Fin 1 ↦ (⊥ : Fin 3)) ⟨0, by decide⟩ 0 0 = 1 then 0
          else 2) = 2
        rw [show (0 : Fin 1) = ⟨0, by decide⟩ from rfl, updateArg_self]; decide
      rw [heval, hbot] at hle; exact absurd hle (by decide)
    change (if x₀ = 0 then (0 : Fin 3) else 2) ≤ ⊥ at hS1
    simp only [hx₀_ne, ↓reduceIte, hbot] at hS1
    exact absurd hS1 (by decide)
  exact ⟨hNotValid, fun hd ↦ hNotValid hd.valid,
    fun hr ↦ not_inErrataOrbit_of_dleRefDeriv hr (Or.inl rfl),
    fun S' heq ↦ not_noResiduals_of_inErrataOrbit (inErrataOrbit_of_displayEquiv heq)⟩

end Fin3Counterexample

end Papers.arxiv_2605_24717
