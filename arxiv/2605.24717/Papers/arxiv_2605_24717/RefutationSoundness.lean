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
public import Papers.arxiv_2605_24717.AlgebraicSemantics
public import Papers.arxiv_2605_24717.RefutationCalculus

/-!
# Proof-Theoretic Inversion and Soundness of the Refutation Display Calculus $\mathrm{D.LE}^r$

This module formalizes the contrapositive cut-free $\underline{\mathrm{D.LE}}$ proof-analysis
lemmas and Theorem 1 (`thm:soundness`: soundness of the refutation display calculus
$\mathrm{D.LE}^r$ with respect to complete $\mathcal{L}$-algebras) from Section 4 of
`arXiv:2605.24717`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_24717.StructPos.dleCutFreeDeriv_of_replace_unit`,
  `Papers.arxiv_2605_24717.DLECutFreeDeriv.of_unitCheckBotPol`,
  `Papers.arxiv_2605_24717.DLECutFreeDeriv.of_unitHatTopPol`, and
  `Papers.arxiv_2605_24717.StructPos.lift_of_replace_unit_fml`: structural unit-weakening and
  disjoint formula-position lifting along unit replacements.
- `Papers.arxiv_2605_24717.DLECutFreeDeriv.hatFBot_inv`,
  `Papers.arxiv_2605_24717.DLECutFreeDeriv.topCheckG_inv`,
  `Papers.arxiv_2605_24717.DLECutFreeDeriv.hatFVar_inv`,
  `Papers.arxiv_2605_24717.DLECutFreeDeriv.varCheckG_inv`,
  `Papers.arxiv_2605_24717.DLECutFreeDeriv.hatFCheckG_inv`,
  `Papers.arxiv_2605_24717.DLECutFreeDeriv.opFR_inv`,
  `Papers.arxiv_2605_24717.DLECutFreeDeriv.opGL_inv`,
  `Papers.arxiv_2605_24717.DLECutFreeDeriv.opFRNe_inv`,
  `Papers.arxiv_2605_24717.DLECutFreeDeriv.opGLNe_inv`,
  `Papers.arxiv_2605_24717.DLECutFreeDeriv.infL_inv`, and
  `Papers.arxiv_2605_24717.DLECutFreeDeriv.supR_inv`: contrapositive cut-free
  $\underline{\mathrm{D.LE}}$ proof-analysis lemmas on residual-free and reduced non-branching
  sequents.
- `Papers.arxiv_2605_24717.DLERefDeriv.not_dleCutFreeDeriv`,
  `Papers.arxiv_2605_24717.DLERefDeriv.not_dleDeriv`,
  `Papers.arxiv_2605_24717.DLERefDeriv.not_valid`, and
  `Papers.arxiv_2605_24717.BasicLEDeriv.not_dleRefDeriv`: Theorem 1 soundness of
  $\mathrm{D.LE}^r$ with respect to $\underline{\mathrm{D.LE}}$, $\mathrm{D.LE}$, complete
  $\mathcal{L}$-algebras, and $\mathbf{L}_{\mathrm{LE}}$.

## Source correspondence

- Section 4, Theorem 1 (`thm:soundness`): contrapositive cut-free $\underline{\mathrm{D.LE}}$
  inversion analysis and soundness of $\mathrm{D.LE}^r$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_24717

universe u v w

/-! ### Structural unit-weakening and disjoint-position lifting -/

section UnitWeakeningAndLift
variable {F G AtProp : Type*} {L : LESignature F G}

/-- Structural unit-weakening at an arbitrary displayable position `p`: if replacing `p` with
`.unit t` yields a cut-free derivable sequent, then the original sequent is cut-free derivable. -/
theorem StructPos.dleCutFreeDeriv_of_replace_unit {s t : Side} {U : Struct L AtProp s}
    (p : StructPos U t) {opp : Struct L AtProp s.flip}
    (h : DLECutFreeDeriv L (Sequent.bySide s (p.replace (.unit t)) opp)) :
    DLECutFreeDeriv L (Sequent.bySide s U opp) := by
  have hdisp := (DLECutFreeDeriv.displayEquiv_iff (p.displayEquiv_replace (.unit t) opp)).mp h
  have hw : DLECutFreeDeriv L (p.dispSequent opp) := by
    cases t
    · exact .topW p.substruct hdisp
    · exact .botW p.substruct hdisp
  exact (DLECutFreeDeriv.displayEquiv_iff (p.displayEquiv_dispSequent opp)).mpr hw

/-- Polarized precedent unit-weakening at a displayable position `p`. -/
theorem StructPos.dleCutFreeDeriv_ofPol_prec_of_replace_unit {e : Polarity}
    {U : Struct L AtProp (Side.act e .prec)} {t : Side} (p : StructPos U t)
    {W : Struct L AtProp (Side.act e .succ)}
    (h : DLECutFreeDeriv L (Sequent.ofPol e (p.replace (.unit t)) W)) :
    DLECutFreeDeriv L (Sequent.ofPol e U W) := by
  rw [← Sequent.bySide_act_prec] at h ⊢
  exact p.dleCutFreeDeriv_of_replace_unit h

/-- Polarized succedent unit-weakening at a displayable position `p`. -/
theorem StructPos.dleCutFreeDeriv_ofPol_succ_of_replace_unit {e : Polarity}
    {U : Struct L AtProp (Side.act e .succ)} {t : Side} (p : StructPos U t)
    {W : Struct L AtProp (Side.act e .prec)}
    (h : DLECutFreeDeriv L (Sequent.ofPol e W (p.replace (.unit t)))) :
    DLECutFreeDeriv L (Sequent.ofPol e W U) := by
  rw [← Sequent.bySide_act_succ] at h ⊢
  exact p.dleCutFreeDeriv_of_replace_unit h

/-- Weakening from a polarized $\check{\bot}^e$ succedent to an arbitrary structure `V`. -/
theorem DLECutFreeDeriv.of_unitCheckBotPol {e : Polarity}
    {U : Struct L AtProp (Side.act e .prec)}
    (h : DLECutFreeDeriv L (Sequent.ofPol e U (unitCheckBotPol e)))
    (V : Struct L AtProp (Side.act e .succ)) :
    DLECutFreeDeriv L (Sequent.ofPol e U V) := by
  cases e
  · exact .botW V h
  · exact .topW V h

/-- Weakening from a polarized $\hat{\top}^e$ precedent to an arbitrary structure `V`. -/
theorem DLECutFreeDeriv.of_unitHatTopPol {e : Polarity}
    {U : Struct L AtProp (Side.act e .succ)}
    (h : DLECutFreeDeriv L (Sequent.ofPol e (unitHatTopPol e) U))
    (V : Struct L AtProp (Side.act e .prec)) :
    DLECutFreeDeriv L (Sequent.ofPol e V U) := by
  cases e
  · exact .topW V h
  · exact .botW V h

private theorem StructPos.dleCutFreeDeriv_of_substruct_unit {s t : Side} {U : Struct L AtProp s}
    (p : StructPos U t) (h : DLECutFreeDeriv L (Sequent.bySide t p.substruct (.unit t.flip)))
    (opp : Struct L AtProp s.flip) :
    DLECutFreeDeriv L (Sequent.bySide s U opp) := by
  have hw : DLECutFreeDeriv L (p.dispSequent opp) := by
    cases t
    · exact .botW (p.context opp) h
    · exact .topW (p.context opp) h
  exact (DLECutFreeDeriv.displayEquiv_iff (p.displayEquiv_dispSequent opp)).mpr hw

private def castPos {s t : Side} {U₁ U₂ : Struct L AtProp s}
    (h : U₁ = U₂) (p : StructPos U₁ t) : StructPos U₂ t :=
  h ▸ p

@[simp] private theorem substruct_castPos {s t : Side} {U₁ U₂ : Struct L AtProp s}
    (h : U₁ = U₂) (p : StructPos U₁ t) : (castPos h p).substruct = p.substruct := by
  cases h; rfl

@[simp] private theorem replace_castPos {s t : Side} {U₁ U₂ : Struct L AtProp s}
    (h : U₁ = U₂) (p : StructPos U₁ t) (V : Struct L AtProp t) :
    (castPos h p).replace V = p.replace V := by
  cases h; rfl

private theorem substruct_unit_ne_fml {s t : Side}
    (p : StructPos (.unit s : Struct L AtProp s) t) (θ : Formula L AtProp) :
    p.substruct ≠ .fml t θ := by
  cases s <;> cases t
  · rw [p.eq_here_of_unit]; nofun
  · exact p.unit_prec_succ_elim.elim
  · exact p.unit_succ_prec_elim.elim
  · rw [p.eq_here_of_unit]; nofun

/-- Lifting a formula leaf position `p'` in `q.replace (.unit t₁)` back to `U` together with a
residual unit position `q'` commuting with arbitrary replacements at the lifted position. -/
theorem StructPos.lift_of_replace_unit_fml {s t₁ t₂ : Side} {U : Struct L AtProp s}
    (q : StructPos U t₁) (p' : StructPos (q.replace (.unit t₁)) t₂) {θ : Formula L AtProp}
    (hp' : p'.substruct = .fml t₂ θ) :
    ∃ p : StructPos U t₂, p.substruct = .fml t₂ θ ∧
      ∀ V : Struct L AtProp t₂, ∃ q' : StructPos (p.replace V) t₁,
        q'.replace (.unit t₁) = p'.replace V := by
  induction q with
  | here U => exact False.elim (substruct_unit_ne_fml p' θ hp')
  | @hatFChild f args i t₁ qrest ih =>
    cases p' with
    | here _ => nomatch hp'
    | hatFChild k prest =>
      by_cases hk : k = i
      · subst k
        have heq := plugF_self i (fun m _ ↦ args m) (qrest.replace (.unit t₁))
        obtain ⟨p₀, hp₀, hq₀⟩ := ih (castPos heq prest) (by simpa using hp')
        refine ⟨.hatFChild i p₀, hp₀, fun V ↦ ?_⟩
        obtain ⟨q₀, hq₀V⟩ := hq₀ V
        have heqV := plugF_self i (fun m _ ↦ args m) (p₀.replace V)
        refine ⟨.hatFChild i (castPos heqV.symm q₀), ?_⟩
        simp only [StructPos.replace_hatFChild, replace_castPos, hq₀V]
        congr 1; funext m; by_cases hm : m = i
        · subst hm; simp
        · simp [hm]
      · have heq := plugF_ne i k (fun m _ ↦ args m) (qrest.replace (.unit t₁)) hk
        refine ⟨.hatFChild k (castPos heq prest), by simpa using hp', fun V ↦ ?_⟩
        have heqV := plugF_ne k i (fun m _ ↦ args m) (prest.replace V) (Ne.symm hk)
        refine ⟨.hatFChild i (castPos (by simpa using heqV.symm) qrest), ?_⟩
        simp only [StructPos.replace_hatFChild, replace_castPos]
        congr 1; funext m; by_cases hm1 : m = i
        · subst hm1; simp [Ne.symm hk]
        · by_cases hm2 : m = k
          · subst hm2; simp [hk]
          · simp [hm1, hm2]
  | @checkGChild g args j t₁ qrest ih =>
    cases p' with
    | here _ => nomatch hp'
    | checkGChild k prest =>
      by_cases hk : k = j
      · subst k
        have heq := plugG_self j (fun m _ ↦ args m) (qrest.replace (.unit t₁))
        obtain ⟨p₀, hp₀, hq₀⟩ := ih (castPos heq prest) (by simpa using hp')
        refine ⟨.checkGChild j p₀, hp₀, fun V ↦ ?_⟩
        obtain ⟨q₀, hq₀V⟩ := hq₀ V
        have heqV := plugG_self j (fun m _ ↦ args m) (p₀.replace V)
        refine ⟨.checkGChild j (castPos heqV.symm q₀), ?_⟩
        simp only [StructPos.replace_checkGChild, replace_castPos, hq₀V]
        congr 1; funext m; by_cases hm : m = j
        · subst hm; simp
        · simp [hm]
      · have heq := plugG_ne j k (fun m _ ↦ args m) (qrest.replace (.unit t₁)) hk
        refine ⟨.checkGChild k (castPos heq prest), by simpa using hp', fun V ↦ ?_⟩
        have heqV := plugG_ne k j (fun m _ ↦ args m) (prest.replace V) (Ne.symm hk)
        refine ⟨.checkGChild j (castPos (by simpa using heqV.symm) qrest), ?_⟩
        simp only [StructPos.replace_checkGChild, replace_castPos]
        congr 1; funext m; by_cases hm1 : m = j
        · subst hm1; simp [Ne.symm hk]
        · by_cases hm2 : m = k
          · subst hm2; simp [hk]
          · simp [hm1, hm2]

end UnitWeakeningAndLift

/-! ### Display-context outer residuals and one-step cut-free decomposition -/

section DisplayStepDecomp
variable {F G AtProp : Type*} {L : LESignature F G}

private theorem dispSequent_eq_of_isHere_true {s t : Side} {U : Struct L AtProp s}
    (p : StructPos U t) (opp : Struct L AtProp s.flip) (hp : p.isHere = true) :
    p.dispSequent opp = Sequent.bySide s U opp := by
  cases p with
  | here _ => rfl
  | hatFChild _ _ | checkGChild _ _ => simp at hp

private theorem isHere_false_of_ne_side {s t : Side} {U : Struct L AtProp s}
    (p : StructPos U t) (hne : s ≠ t) : p.isHere = false := by
  cases p with
  | here _ => exact False.elim (hne rfl)
  | hatFChild _ _ | checkGChild _ _ => rfl

private theorem substruct_context_of_isHere_true {s : Side} {U : Struct L AtProp s}
    (p : StructPos U s) (opp : Struct L AtProp s.flip) (hp : p.isHere = true) :
    p.substruct = U ∧ p.context opp = opp := by
  cases p with
  | here _ => exact ⟨rfl, rfl⟩
  | hatFChild _ _ | checkGChild _ _ => simp at hp

private def Struct.IsOuterResidual : ∀ {r : Side}, Struct L AtProp r → Prop
  | _, .sharpF _ _ _ _ | _, .flatG _ _ _ _ => True
  | _, .fml _ _ | _, .unit _ | _, .hatF _ _ | _, .checkG _ _ => False

private theorem isOuterResidual_cast {s₁ s₂ : Side} (h : s₁ = s₂) (W : Struct L AtProp s₁) :
    (h ▸ W).IsOuterResidual ↔ W.IsOuterResidual := by cases h; exact Iff.rfl

private theorem isOuterResidual_context_of_opp {s t : Side} {U : Struct L AtProp s}
    (p : StructPos U t) {opp : Struct L AtProp s.flip} (hopp : opp.IsOuterResidual) :
    (p.context opp).IsOuterResidual := by
  induction p with
  | here _ => exact hopp
  | hatFChild _ _ ih | checkGChild _ _ ih =>
    exact ih ((isOuterResidual_cast _ _).mpr trivial)

private theorem isOuterResidual_context_of_isHere_false {s t : Side} {U : Struct L AtProp s}
    (p : StructPos U t) (opp : Struct L AtProp s.flip) (hp : p.isHere = false) :
    (p.context opp).IsOuterResidual := by
  cases p with
  | here _ => simp at hp
  | hatFChild _ rest | checkGChild _ rest =>
    exact isOuterResidual_context_of_opp rest ((isOuterResidual_cast _ _).mpr trivial)

private theorem isHere_eq_true_of_not_isOuterResidual_context {s t : Side} {U : Struct L AtProp s}
    (p : StructPos U t) {opp : Struct L AtProp s.flip} (h : ¬ (p.context opp).IsOuterResidual) :
    p.isHere = true := by
  cases hp : p.isHere
  · exact False.elim (h (isOuterResidual_context_of_isHere_false p opp hp))
  · rfl

private theorem eq_of_displayEquiv_of_not_isOuterResidual {S S' : Sequent L AtProp}
    (hS : S.NoResiduals) (heq : DisplayEquiv S S')
    (hl : ¬ S'.lhs.IsOuterResidual) (hr : ¬ S'.rhs.IsOuterResidual) : S = S' := by
  rcases DisplayEquiv.decomp_of_noResiduals hS heq with ⟨t, p, rfl⟩ | ⟨t, q, rfl⟩
  · have hp : p.isHere = true := by
      cases t
      · exact isHere_eq_true_of_not_isOuterResidual_context p hr
      · exact isHere_eq_true_of_not_isOuterResidual_context p hl
    rw [dispSequent_eq_of_isHere_true p S.rhs hp]; cases S; rfl
  · have hq : q.isHere = true := by
      cases t
      · exact isHere_eq_true_of_not_isOuterResidual_context q hr
      · exact isHere_eq_true_of_not_isOuterResidual_context q hl
    rw [dispSequent_eq_of_isHere_true q S.lhs hq]; cases S; rfl

private theorem prec_pos_of_displayEquiv_not_isOuterResidual_lhs {S : Sequent L AtProp}
    {X' : PrecStruct L AtProp} {Y' : SuccStruct L AtProp} (hS : S.NoResiduals)
    (heq : DisplayEquiv S ⟨X', Y'⟩) (hl : ¬ X'.IsOuterResidual) :
    (∃ p : StructPos S.lhs .prec, X' = p.substruct ∧ Y' = p.context S.rhs) ∨
      (∃ q : StructPos S.rhs .prec, X' = q.substruct ∧ Y' = q.context S.lhs) := by
  rcases DisplayEquiv.four_cases_of_noResiduals hS heq with
    ⟨q, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨q, h1, h2⟩ | ⟨p, h1, _⟩
  · dsimp only at h1 h2
    have hq := isHere_eq_true_of_not_isOuterResidual_context q (h1 ▸ hl)
    obtain ⟨hsub, hctx⟩ := substruct_context_of_isHere_true q S.lhs hq
    exact Or.inl ⟨.here S.lhs, h1.trans hctx, h2.trans hsub⟩
  · exact Or.inl ⟨p, h1, h2⟩
  · exact Or.inr ⟨q, h1, h2⟩
  · dsimp only at h1
    have hp := isHere_false_of_ne_side p nofun
    exact False.elim (hl (h1 ▸ isOuterResidual_context_of_isHere_false p S.rhs hp))

private theorem succ_pos_of_displayEquiv_not_isOuterResidual_rhs {S : Sequent L AtProp}
    {X' : PrecStruct L AtProp} {Y' : SuccStruct L AtProp} (hS : S.NoResiduals)
    (heq : DisplayEquiv S ⟨X', Y'⟩) (hr : ¬ Y'.IsOuterResidual) :
    (∃ p : StructPos S.lhs .succ, X' = p.context S.rhs ∧ Y' = p.substruct) ∨
      (∃ q : StructPos S.rhs .succ, X' = q.context S.lhs ∧ Y' = q.substruct) := by
  rcases DisplayEquiv.four_cases_of_noResiduals hS heq with
    ⟨q, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨q, _, h2⟩ | ⟨p, h1, h2⟩
  · exact Or.inr ⟨q, h1, h2⟩
  · dsimp only at h1 h2
    have hp := isHere_eq_true_of_not_isOuterResidual_context p (h2 ▸ hr)
    obtain ⟨hsub, hctx⟩ := substruct_context_of_isHere_true p S.rhs hp
    exact Or.inr ⟨.here S.rhs, h1.trans hsub, h2.trans hctx⟩
  · dsimp only at h2
    have hq := isHere_false_of_ne_side q nofun
    exact False.elim (hr (h2 ▸ isOuterResidual_context_of_isHere_false q S.lhs hq))
  · exact Or.inl ⟨p, h1, h2⟩

private inductive UnaryLogicalStep : ∀ {t : Side}, Struct L AtProp t → Struct L AtProp t → Prop
  | topL : UnaryLogicalStep (.fml .prec .top) (.unit .prec)
  | botR : UnaryLogicalStep (.fml .succ .bot) (.unit .succ)
  | infL1 (α β : Formula L AtProp) :
      UnaryLogicalStep (.fml .prec (.inf α β)) (.fml .prec α)
  | infL2 (α β : Formula L AtProp) :
      UnaryLogicalStep (.fml .prec (.inf α β)) (.fml .prec β)
  | supR1 (α β : Formula L AtProp) :
      UnaryLogicalStep (.fml .succ (.sup α β)) (.fml .succ α)
  | supR2 (α β : Formula L AtProp) :
      UnaryLogicalStep (.fml .succ (.sup α β)) (.fml .succ β)
  | opFL (f : F) (φs : Fin (L.arityF f) → Formula L AtProp) :
      UnaryLogicalStep (.fml .prec (.opF f φs))
        (.hatF f (fun k ↦ .fml (Side.act (L.epsF f k) .prec) (φs k)))
  | opGR (g : G) (φs : Fin (L.arityG g) → Formula L AtProp) :
      UnaryLogicalStep (.fml .succ (.opG g φs))
        (.checkG g (fun k ↦ .fml (Side.act (L.epsG g k) .succ) (φs k)))

private theorem UnaryLogicalStep.complexity_lt {t : Side} {W V : Struct L AtProp t}
    (hs : UnaryLogicalStep W V) : V.complexity < W.complexity := by
  cases hs <;> simp <;> omega

private theorem UnaryLogicalStep.noResiduals {t : Side} {W V : Struct L AtProp t}
    (hs : UnaryLogicalStep W V) : V.NoResiduals := by
  cases hs <;> simp

private theorem UnaryLogicalStep.apply_bySide {t : Side} {W V : Struct L AtProp t}
    (hs : UnaryLogicalStep W V) {ctx : Struct L AtProp t.flip}
    (h : DLECutFreeDeriv L (Sequent.bySide t V ctx)) :
    DLECutFreeDeriv L (Sequent.bySide t W ctx) := by
  cases hs with
  | topL => exact .topL h
  | botR => exact .botR h
  | infL1 _ β => exact .infL1 β h
  | infL2 α _ => exact .infL2 α h
  | supR1 _ β => exact .supR1 β h
  | supR2 α _ => exact .supR2 α h
  | opFL f φs => exact .opFL f φs h
  | opGR g φs => exact .opGR g φs h

private theorem StructPos.dleCutFreeDeriv_of_unaryLogicalStep {s t : Side}
    {U : Struct L AtProp s} (p : StructPos U t) {V : Struct L AtProp t}
    (hs : UnaryLogicalStep p.substruct V) {opp : Struct L AtProp s.flip}
    (h : DLECutFreeDeriv L (Sequent.bySide s (p.replace V) opp)) :
    DLECutFreeDeriv L (Sequent.bySide s U opp) := by
  have hdisp := (DLECutFreeDeriv.displayEquiv_iff (p.displayEquiv_replace V opp)).mp h
  exact (DLECutFreeDeriv.displayEquiv_iff (p.displayEquiv_dispSequent opp)).mpr
    (hs.apply_bySide hdisp)

private inductive BinaryLogicalStep :
    ∀ {t : Side}, Struct L AtProp t → Struct L AtProp t → Struct L AtProp t → Prop
  | supL (α β : Formula L AtProp) :
      BinaryLogicalStep (.fml .prec (.sup α β)) (.fml .prec α) (.fml .prec β)
  | infR (α β : Formula L AtProp) :
      BinaryLogicalStep (.fml .succ (.inf α β)) (.fml .succ α) (.fml .succ β)

private theorem BinaryLogicalStep.complexity_lt {t : Side} {W V₁ V₂ : Struct L AtProp t}
    (hs : BinaryLogicalStep W V₁ V₂) :
    V₁.complexity < W.complexity ∧ V₂.complexity < W.complexity := by
  cases hs <;> simp <;> omega

private theorem BinaryLogicalStep.noResiduals {t : Side} {W V₁ V₂ : Struct L AtProp t}
    (hs : BinaryLogicalStep W V₁ V₂) : V₁.NoResiduals ∧ V₂.NoResiduals := by
  cases hs <;> simp

private theorem BinaryLogicalStep.apply_bySide {t : Side} {W V₁ V₂ : Struct L AtProp t}
    (hs : BinaryLogicalStep W V₁ V₂) {ctx : Struct L AtProp t.flip}
    (h₁ : DLECutFreeDeriv L (Sequent.bySide t V₁ ctx))
    (h₂ : DLECutFreeDeriv L (Sequent.bySide t V₂ ctx)) :
    DLECutFreeDeriv L (Sequent.bySide t W ctx) := by
  cases hs with
  | supL _ _ => exact .supL h₁ h₂
  | infR _ _ => exact .infR h₁ h₂

private theorem StructPos.dleCutFreeDeriv_of_binaryLogicalStep {s t : Side}
    {U : Struct L AtProp s} (p : StructPos U t) {V₁ V₂ : Struct L AtProp t}
    (hs : BinaryLogicalStep p.substruct V₁ V₂) {opp : Struct L AtProp s.flip}
    (h₁ : DLECutFreeDeriv L (Sequent.bySide s (p.replace V₁) opp))
    (h₂ : DLECutFreeDeriv L (Sequent.bySide s (p.replace V₂) opp)) :
    DLECutFreeDeriv L (Sequent.bySide s U opp) := by
  have hd₁ := (DLECutFreeDeriv.displayEquiv_iff (p.displayEquiv_replace V₁ opp)).mp h₁
  have hd₂ := (DLECutFreeDeriv.displayEquiv_iff (p.displayEquiv_replace V₂ opp)).mp h₂
  exact (DLECutFreeDeriv.displayEquiv_iff (p.displayEquiv_dispSequent opp)).mpr
    (hs.apply_bySide hd₁ hd₂)

private inductive RootCutFreeCase : Sequent L AtProp → Prop
  | idVar (a : AtProp) : RootCutFreeCase ⟨.fml .prec (.var a), .fml .succ (.var a)⟩
  | topR : RootCutFreeCase ⟨.unit .prec, .fml .succ .top⟩
  | botL : RootCutFreeCase ⟨.fml .prec .bot, .unit .succ⟩
  | opGL (g : G) (φs : Fin (L.arityG g) → Formula L AtProp)
      (args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)) :
      (∀ k, DLECutFreeDeriv L
        (Sequent.ofPol (L.epsG g k) (.fml (Side.act (L.epsG g k) .prec) (φs k)) (args k))) →
      RootCutFreeCase ⟨.fml .prec (.opG g φs), .checkG g args⟩
  | opFR (f : F)
      (args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec))
      (φs : Fin (L.arityF f) → Formula L AtProp) :
      (∀ k, DLECutFreeDeriv L
        (Sequent.ofPol (L.epsF f k) (args k) (.fml (Side.act (L.epsF f k) .succ) (φs k)))) →
      RootCutFreeCase ⟨.hatF f args, .fml .succ (.opF f φs)⟩

private inductive CutFreeDecomp (S : Sequent L AtProp) : Prop
  | root : RootCutFreeCase S → CutFreeDecomp S
  | unitSubL {t : Side} (p : StructPos S.lhs t) :
      p.isHere = false → DLECutFreeDeriv L (Sequent.bySide t p.substruct (.unit t.flip)) →
      CutFreeDecomp S
  | unitSubR {t : Side} (q : StructPos S.rhs t) :
      q.isHere = false → DLECutFreeDeriv L (Sequent.bySide t q.substruct (.unit t.flip)) →
      CutFreeDecomp S
  | unitRepL {t : Side} (p : StructPos S.lhs t) :
      p.substruct ≠ .unit t → DLECutFreeDeriv L ⟨p.replace (.unit t), S.rhs⟩ →
      CutFreeDecomp S
  | unitRepR {t : Side} (q : StructPos S.rhs t) :
      q.substruct ≠ .unit t → DLECutFreeDeriv L ⟨S.lhs, q.replace (.unit t)⟩ →
      CutFreeDecomp S
  | unaryL {t : Side} (p : StructPos S.lhs t) {V : Struct L AtProp t} :
      UnaryLogicalStep p.substruct V → DLECutFreeDeriv L ⟨p.replace V, S.rhs⟩ →
      CutFreeDecomp S
  | unaryR {t : Side} (q : StructPos S.rhs t) {V : Struct L AtProp t} :
      UnaryLogicalStep q.substruct V → DLECutFreeDeriv L ⟨S.lhs, q.replace V⟩ →
      CutFreeDecomp S
  | binaryL {t : Side} (p : StructPos S.lhs t) {V₁ V₂ : Struct L AtProp t} :
      BinaryLogicalStep p.substruct V₁ V₂ →
      DLECutFreeDeriv L ⟨p.replace V₁, S.rhs⟩ →
      DLECutFreeDeriv L ⟨p.replace V₂, S.rhs⟩ →
      CutFreeDecomp S
  | binaryR {t : Side} (q : StructPos S.rhs t) {V₁ V₂ : Struct L AtProp t} :
      BinaryLogicalStep q.substruct V₁ V₂ →
      DLECutFreeDeriv L ⟨S.lhs, q.replace V₁⟩ →
      DLECutFreeDeriv L ⟨S.lhs, q.replace V₂⟩ →
      CutFreeDecomp S

private theorem apply_prec_unary {S : Sequent L AtProp} {θ : Formula L AtProp}
    {V : PrecStruct L AtProp} {Y' : SuccStruct L AtProp} (hS : S.NoResiduals)
    (heq : DisplayEquiv S ⟨.fml .prec θ, Y'⟩)
    (hs : UnaryLogicalStep (.fml .prec θ) V) (hprem : DLECutFreeDeriv L ⟨V, Y'⟩) :
    CutFreeDecomp S := by
  rcases prec_pos_of_displayEquiv_not_isOuterResidual_lhs hS heq id with
    ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
  · exact .unaryL p (hp ▸ hs)
      ((DLECutFreeDeriv.displayEquiv_iff (p.displayEquiv_replace V S.rhs)).mpr hprem)
  · exact .unaryR q (hq ▸ hs)
      ((DLECutFreeDeriv.displayEquiv_iff (q.displayEquiv_replace V S.lhs)).mpr hprem)

private theorem apply_succ_unary {S : Sequent L AtProp} {X' : PrecStruct L AtProp}
    {θ : Formula L AtProp} {V : SuccStruct L AtProp} (hS : S.NoResiduals)
    (heq : DisplayEquiv S ⟨X', .fml .succ θ⟩)
    (hs : UnaryLogicalStep (.fml .succ θ) V) (hprem : DLECutFreeDeriv L ⟨X', V⟩) :
    CutFreeDecomp S := by
  rcases succ_pos_of_displayEquiv_not_isOuterResidual_rhs hS heq id with
    ⟨p, rfl, hp⟩ | ⟨q, rfl, hq⟩
  · exact .unaryL p (hp ▸ hs)
      ((DLECutFreeDeriv.displayEquiv_iff (p.displayEquiv_replace V S.rhs)).mpr hprem)
  · exact .unaryR q (hq ▸ hs)
      ((DLECutFreeDeriv.displayEquiv_iff (q.displayEquiv_replace V S.lhs)).mpr hprem)

private theorem dleCutFreeDeriv_decomp_aux {S S' : Sequent L AtProp}
    (hS : S.NoResiduals) (hder : DLECutFreeDeriv L S') (heq : DisplayEquiv S S') :
    CutFreeDecomp S := by
  induction hder with
  | idVar a =>
    exact eq_of_displayEquiv_of_not_isOuterResidual hS heq id id ▸ .root (.idVar a)
  | display hs _ ih => exact ih (heq.trans (.ofStep hs.symm))
  | @topW X' Y' h0 ih =>
    by_cases hX : X' = .unit .prec
    · subst hX; exact ih heq
    · rcases DisplayEquiv.four_cases_of_noResiduals hS heq with
        ⟨q, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨q, h1, h2⟩ | ⟨p, h1, h2⟩
      · dsimp only at h1 h2; subst h1 h2
        cases hq : q.isHere
        · exact .unitSubR q hq h0
        · obtain ⟨hsub, hctx⟩ := substruct_context_of_isHere_true q S.lhs hq
          exact .unitRepL (.here S.lhs) (hctx ▸ hX) (hsub ▸ h0)
      · dsimp only at h1 h2; subst h1 h2
        exact .unitRepL p hX
          ((DLECutFreeDeriv.displayEquiv_iff (p.displayEquiv_replace (.unit .prec) S.rhs)).mpr h0)
      · dsimp only at h1 h2; subst h1 h2
        exact .unitRepR q hX
          ((DLECutFreeDeriv.displayEquiv_iff (q.displayEquiv_replace (.unit .prec) S.lhs)).mpr h0)
      · dsimp only at h1 h2; subst h1 h2
        exact .unitSubL p (isHere_false_of_ne_side p nofun) h0
  | @botW X' Y' h0 ih =>
    by_cases hY : Y' = .unit .succ
    · subst hY; exact ih heq
    · rcases DisplayEquiv.four_cases_of_noResiduals hS heq with
        ⟨q, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨q, h1, h2⟩ | ⟨p, h1, h2⟩
      · dsimp only at h1 h2; subst h1 h2
        exact .unitRepR q hY
          ((DLECutFreeDeriv.displayEquiv_iff (q.displayEquiv_replace (.unit .succ) S.lhs)).mpr h0)
      · dsimp only at h1 h2; subst h1 h2
        cases hp : p.isHere
        · exact .unitSubL p hp h0
        · obtain ⟨hsub, hctx⟩ := substruct_context_of_isHere_true p S.rhs hp
          exact .unitRepR (.here S.rhs) (hctx ▸ hY) (hsub ▸ h0)
      · dsimp only at h1 h2; subst h1 h2
        exact .unitSubR q (isHere_false_of_ne_side q nofun) h0
      · dsimp only at h1 h2; subst h1 h2
        exact .unitRepL p hY
          ((DLECutFreeDeriv.displayEquiv_iff (p.displayEquiv_replace (.unit .succ) S.rhs)).mpr h0)
  | topL h0 => exact apply_prec_unary hS heq .topL h0
  | topR => exact eq_of_displayEquiv_of_not_isOuterResidual hS heq id id ▸ .root .topR
  | botL => exact eq_of_displayEquiv_of_not_isOuterResidual hS heq id id ▸ .root .botL
  | botR h0 => exact apply_succ_unary hS heq .botR h0
  | infL1 ψ h0 => exact apply_prec_unary hS heq (.infL1 _ ψ) h0
  | infL2 φ h0 => exact apply_prec_unary hS heq (.infL2 φ _) h0
  | @infR X' α β h₁ h₂ =>
    rcases succ_pos_of_displayEquiv_not_isOuterResidual_rhs hS heq id with
      ⟨p, rfl, hp⟩ | ⟨q, rfl, hq⟩
    · exact .binaryL p (hp ▸ .infR α β)
        ((DLECutFreeDeriv.displayEquiv_iff
          (p.displayEquiv_replace (.fml .succ α) S.rhs)).mpr h₁)
        ((DLECutFreeDeriv.displayEquiv_iff
          (p.displayEquiv_replace (.fml .succ β) S.rhs)).mpr h₂)
    · exact .binaryR q (hq ▸ .infR α β)
        ((DLECutFreeDeriv.displayEquiv_iff
          (q.displayEquiv_replace (.fml .succ α) S.lhs)).mpr h₁)
        ((DLECutFreeDeriv.displayEquiv_iff
          (q.displayEquiv_replace (.fml .succ β) S.lhs)).mpr h₂)
  | @supL α β Y' h₁ h₂ =>
    rcases prec_pos_of_displayEquiv_not_isOuterResidual_lhs hS heq id with
      ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
    · exact .binaryL p (hp ▸ .supL α β)
        ((DLECutFreeDeriv.displayEquiv_iff
          (p.displayEquiv_replace (.fml .prec α) S.rhs)).mpr h₁)
        ((DLECutFreeDeriv.displayEquiv_iff
          (p.displayEquiv_replace (.fml .prec β) S.rhs)).mpr h₂)
    · exact .binaryR q (hq ▸ .supL α β)
        ((DLECutFreeDeriv.displayEquiv_iff
          (q.displayEquiv_replace (.fml .prec α) S.lhs)).mpr h₁)
        ((DLECutFreeDeriv.displayEquiv_iff
          (q.displayEquiv_replace (.fml .prec β) S.lhs)).mpr h₂)
  | supR1 ψ h0 => exact apply_succ_unary hS heq (.supR1 _ ψ) h0
  | supR2 φ h0 => exact apply_succ_unary hS heq (.supR2 φ _) h0
  | opGL g φs args h0 =>
    exact eq_of_displayEquiv_of_not_isOuterResidual hS heq id id ▸ .root (.opGL g φs args h0)
  | opFR f args φs h0 =>
    exact eq_of_displayEquiv_of_not_isOuterResidual hS heq id id ▸ .root (.opFR f args φs h0)
  | opFL f φs h0 => exact apply_prec_unary hS heq (.opFL f φs) h0
  | opGR g φs h0 => exact apply_succ_unary hS heq (.opGR g φs) h0

private theorem dleCutFreeDeriv_decomp_of_noResiduals {S : Sequent L AtProp}
    (hder : DLECutFreeDeriv L S) (hS : S.NoResiduals) : CutFreeDecomp S :=
  dleCutFreeDeriv_decomp_aux hS hder (.refl S)

end DisplayStepDecomp

/-! ### Contrapositive cut-free $\underline{\mathrm{D.LE}}$ proof-analysis lemmas -/

section CutFreeInversion
variable {F G AtProp : Type*} {L : LESignature F G}

private theorem StructPos.complexity_replace_unit_lt {s t : Side} {U : Struct L AtProp s}
    (p : StructPos U t) (hne : p.substruct ≠ .unit t) :
    (p.replace (.unit t)).complexity < U.complexity :=
  p.complexity_replace_lt (V := .unit t)
    (by simpa using (Struct.complexity_pos_iff_ne_unit _).mpr hne)

private theorem StructPos.noResiduals_replace_unit {s t : Side} {U : Struct L AtProp s}
    (p : StructPos U t) (hU : U.NoResiduals) : (p.replace (.unit t)).NoResiduals :=
  p.noResiduals_replace (V := .unit t) hU trivial

private theorem noResiduals_plugF {f : F} (i : Fin (L.arityF f))
    {args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)}
    {W : Struct L AtProp (Side.act (L.epsF f i) .prec)}
    (hargs : ∀ k, (args k).NoResiduals) (hW : W.NoResiduals) :
    ∀ k, (plugF i (fun m _ ↦ args m) W k).NoResiduals := fun k ↦ by
  by_cases hk : k = i
  · subst k; simpa using hW
  · simpa [hk] using hargs k

private theorem noResiduals_plugG {g : G} (j : Fin (L.arityG g))
    {args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)}
    {W : Struct L AtProp (Side.act (L.epsG g j) .succ)}
    (hargs : ∀ k, (args k).NoResiduals) (hW : W.NoResiduals) :
    ∀ k, (plugG j (fun m _ ↦ args m) W k).NoResiduals := fun k ↦ by
  by_cases hk : k = j
  · subst k; simpa using hW
  · simpa [hk] using hargs k

private theorem lift_plugF_unit {f : F} {i k : Fin (L.arityF f)}
    {args : (m : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f m) .prec)}
    {t : Side} (rest : StructPos (args i) t)
    {Z : Struct L AtProp (Side.act (L.epsF f k) .succ)}
    (h : DLECutFreeDeriv L
      (Sequent.ofPol (L.epsF f k) (plugF i (fun m _ ↦ args m) (rest.replace (.unit t)) k) Z)) :
    DLECutFreeDeriv L (Sequent.ofPol (L.epsF f k) (args k) Z) := by
  by_cases hk : k = i
  · subst k; rw [plugF_self] at h; exact rest.dleCutFreeDeriv_ofPol_prec_of_replace_unit h
  · simpa [hk] using h

private theorem lift_plugG_unit {g : G} {j k : Fin (L.arityG g)}
    {args : (m : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g m) .succ)}
    {t : Side} (rest : StructPos (args j) t)
    {Z : Struct L AtProp (Side.act (L.epsG g k) .prec)}
    (h : DLECutFreeDeriv L
      (Sequent.ofPol (L.epsG g k) Z (plugG j (fun m _ ↦ args m) (rest.replace (.unit t)) k))) :
    DLECutFreeDeriv L (Sequent.ofPol (L.epsG g k) Z (args k)) := by
  by_cases hk : k = j
  · subst k; rw [plugG_self] at h; exact rest.dleCutFreeDeriv_ofPol_succ_of_replace_unit h
  · simpa [hk] using h

private theorem lift_plugF_unary {f : F} {i k : Fin (L.arityF f)}
    {args : (m : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f m) .prec)}
    {t : Side} (rest : StructPos (args i) t) {V : Struct L AtProp t}
    (hs : UnaryLogicalStep rest.substruct V)
    {Z : Struct L AtProp (Side.act (L.epsF f k) .succ)}
    (h : DLECutFreeDeriv L
      (Sequent.ofPol (L.epsF f k) (plugF i (fun m _ ↦ args m) (rest.replace V) k) Z)) :
    DLECutFreeDeriv L (Sequent.ofPol (L.epsF f k) (args k) Z) := by
  by_cases hk : k = i
  · subst k; rw [plugF_self, ← Sequent.bySide_act_prec] at h
    rw [← Sequent.bySide_act_prec]
    exact rest.dleCutFreeDeriv_of_unaryLogicalStep hs h
  · simpa [hk] using h

private theorem lift_plugG_unary {g : G} {j k : Fin (L.arityG g)}
    {args : (m : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g m) .succ)}
    {t : Side} (rest : StructPos (args j) t) {V : Struct L AtProp t}
    (hs : UnaryLogicalStep rest.substruct V)
    {Z : Struct L AtProp (Side.act (L.epsG g k) .prec)}
    (h : DLECutFreeDeriv L
      (Sequent.ofPol (L.epsG g k) Z (plugG j (fun m _ ↦ args m) (rest.replace V) k))) :
    DLECutFreeDeriv L (Sequent.ofPol (L.epsG g k) Z (args k)) := by
  by_cases hk : k = j
  · subst k; rw [plugG_self, ← Sequent.bySide_act_succ] at h
    rw [← Sequent.bySide_act_succ]
    exact rest.dleCutFreeDeriv_of_unaryLogicalStep hs h
  · simpa [hk] using h

private theorem lift_plugF_binary_ex {f : F} {i : Fin (L.arityF f)}
    {args : (m : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f m) .prec)}
    {t : Side} (rest : StructPos (args i) t) {V₁ V₂ : Struct L AtProp t}
    (hs : BinaryLogicalStep rest.substruct V₁ V₂)
    (h₁ : ∃ k, DLECutFreeDeriv L (Sequent.ofPol (L.epsF f k)
      (plugF i (fun m _ ↦ args m) (rest.replace V₁) k) (unitCheckBotPol (L.epsF f k))))
    (h₂ : ∃ k, DLECutFreeDeriv L (Sequent.ofPol (L.epsF f k)
      (plugF i (fun m _ ↦ args m) (rest.replace V₂) k) (unitCheckBotPol (L.epsF f k)))) :
    ∃ k, DLECutFreeDeriv L
      (Sequent.ofPol (L.epsF f k) (args k) (unitCheckBotPol (L.epsF f k))) := by
  obtain ⟨k₁, hk₁⟩ := h₁; obtain ⟨k₂, hk₂⟩ := h₂
  by_cases h1 : k₁ = i
  · by_cases h2 : k₂ = i
    · subst k₁ k₂; rw [plugF_self, ← Sequent.bySide_act_prec] at hk₁ hk₂
      refine ⟨i, ?_⟩; rw [← Sequent.bySide_act_prec]
      exact rest.dleCutFreeDeriv_of_binaryLogicalStep hs hk₁ hk₂
    · exact ⟨k₂, by simpa [h2] using hk₂⟩
  · exact ⟨k₁, by simpa [h1] using hk₁⟩

private theorem lift_plugG_binary_ex {g : G} {j : Fin (L.arityG g)}
    {args : (m : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g m) .succ)}
    {t : Side} (rest : StructPos (args j) t) {V₁ V₂ : Struct L AtProp t}
    (hs : BinaryLogicalStep rest.substruct V₁ V₂)
    (h₁ : ∃ k, DLECutFreeDeriv L (Sequent.ofPol (L.epsG g k)
      (unitHatTopPol (L.epsG g k)) (plugG j (fun m _ ↦ args m) (rest.replace V₁) k)))
    (h₂ : ∃ k, DLECutFreeDeriv L (Sequent.ofPol (L.epsG g k)
      (unitHatTopPol (L.epsG g k)) (plugG j (fun m _ ↦ args m) (rest.replace V₂) k))) :
    ∃ k, DLECutFreeDeriv L
      (Sequent.ofPol (L.epsG g k) (unitHatTopPol (L.epsG g k)) (args k)) := by
  obtain ⟨k₁, hk₁⟩ := h₁; obtain ⟨k₂, hk₂⟩ := h₂
  by_cases h1 : k₁ = j
  · by_cases h2 : k₂ = j
    · subst k₁ k₂; rw [plugG_self, ← Sequent.bySide_act_succ] at hk₁ hk₂
      refine ⟨j, ?_⟩; rw [← Sequent.bySide_act_succ]
      exact rest.dleCutFreeDeriv_of_binaryLogicalStep hs hk₁ hk₂
    · exact ⟨k₂, by simpa [h2] using hk₂⟩
  · exact ⟨k₁, by simpa [h1] using hk₁⟩

private theorem hatFChild_substruct_unit {f : F}
    {args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)}
    {t : Side} (p : StructPos (.hatF f args) t) (hp : p.isHere = false)
    (h0 : DLECutFreeDeriv L (Sequent.bySide t p.substruct (.unit t.flip))) :
    ∃ k, DLECutFreeDeriv L
      (Sequent.ofPol (L.epsF f k) (args k) (unitCheckBotPol (L.epsF f k))) := by
  obtain ⟨i, rest, rfl⟩ := p.hatF_of_isHere_false hp
  refine ⟨i, ?_⟩; rw [← Sequent.bySide_act_prec]
  exact rest.dleCutFreeDeriv_of_substruct_unit h0 _

private theorem checkGChild_substruct_unit {g : G}
    {args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)}
    {t : Side} (q : StructPos (.checkG g args) t) (hq : q.isHere = false)
    (h0 : DLECutFreeDeriv L (Sequent.bySide t q.substruct (.unit t.flip))) :
    ∃ k, DLECutFreeDeriv L
      (Sequent.ofPol (L.epsG g k) (unitHatTopPol (L.epsG g k)) (args k)) := by
  obtain ⟨j, rest, rfl⟩ := q.checkG_of_isHere_false hq
  refine ⟨j, ?_⟩; rw [← Sequent.bySide_act_succ]
  exact rest.dleCutFreeDeriv_of_substruct_unit h0 _

private inductive HatFRejectRhs (f : F) : SuccStruct L AtProp → Prop
  | bot : HatFRejectRhs f (.unit .succ)
  | var (p : AtProp) : HatFRejectRhs f (.fml .succ (.var p))
  | opFNe (f₂ : F) (φs : Fin (L.arityF f₂) → Formula L AtProp) :
      f ≠ f₂ → HatFRejectRhs f (.fml .succ (.opF f₂ φs))

private theorem HatFRejectRhs.noResiduals {f : F} {Y : SuccStruct L AtProp}
    (hY : HatFRejectRhs f Y) : Y.NoResiduals := by cases hY <;> trivial

private theorem HatFRejectRhs.not_top_deriv {f : F} {Y : SuccStruct L AtProp}
    (hY : HatFRejectRhs f Y) : ¬ DLECutFreeDeriv L ⟨.unit .prec, Y⟩ := fun hd ↦ by
  have hv := hd.validIn (boolConstAlgebra L) (fun _ ↦ false)
  cases hY <;> exact absurd hv (by simp)

private theorem HatFRejectRhs.not_root {f : F}
    {args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)}
    {Y : SuccStruct L AtProp} (hY : HatFRejectRhs f Y)
    (hr : RootCutFreeCase ⟨.hatF f args, Y⟩) : False := by
  generalize hS : (⟨.hatF f args, Y⟩ : Sequent L AtProp) = S₀ at hr
  cases hr with
  | idVar _ | topR | botL | opGL _ _ _ _ => nomatch hS
  | opFR f' _ φs' _ =>
    injection hS with hl hr'; injection hl with hf _
    subst hf; subst hr'; cases hY with | opFNe _ _ hne => exact hne rfl

private theorem HatFRejectRhs.eq_here {f : F} {Y : SuccStruct L AtProp}
    (hY : HatFRejectRhs f Y) {t : Side} (q : StructPos Y t) :
    t = .succ ∧ q ≍ StructPos.here Y := by
  cases hY <;> cases t
  · exact q.unit_succ_prec_elim.elim
  · exact ⟨rfl, heq_of_eq q.eq_here_of_unit⟩
  · exact q.fml_succ_prec_elim.elim
  · exact ⟨rfl, heq_of_eq q.eq_here_of_fml⟩
  · exact q.fml_succ_prec_elim.elim
  · exact ⟨rfl, heq_of_eq q.eq_here_of_fml⟩

private theorem hatF_reject_inv {f : F} :
    ∀ (n : ℕ) {args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)}
      {Y : SuccStruct L AtProp},
      (Sequent.mk (.hatF f args) Y).complexity = n →
      (∀ k, (args k).NoResiduals) → HatFRejectRhs f Y →
      DLECutFreeDeriv L ⟨.hatF f args, Y⟩ →
      ∃ k, DLECutFreeDeriv L
        (Sequent.ofPol (L.epsF f k) (args k) (unitCheckBotPol (L.epsF f k))) := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  rintro args Y rfl hnr hY h
  rcases dleCutFreeDeriv_decomp_of_noResiduals h ⟨hnr, hY.noResiduals⟩ with
    hr | ⟨p, hp, h0⟩ | ⟨q, hq, _⟩ | ⟨p, hne, h0⟩ | ⟨q, hne, h0⟩ |
    ⟨p, hs, h0⟩ | ⟨q, hs, _⟩ | ⟨p, hs, h₁, h₂⟩ | ⟨q, hs, _, _⟩
  · exact (hY.not_root hr).elim
  · exact hatFChild_substruct_unit p hp h0
  · obtain ⟨rfl, hq'⟩ := hY.eq_here q; cases eq_of_heq hq'; simp at hq
  · cases p with
    | here _ => exact (hY.not_top_deriv h0).elim
    | hatFChild i rest =>
      have hlt := (StructPos.hatFChild i rest).complexity_replace_unit_lt hne
      obtain ⟨k, hk⟩ := ih _ (Nat.add_lt_add_right hlt _) rfl
        (noResiduals_plugF i hnr (rest.noResiduals_replace_unit (hnr i))) hY h0
      exact ⟨k, lift_plugF_unit rest hk⟩
  · obtain ⟨rfl, hq'⟩ := hY.eq_here q; cases eq_of_heq hq'
    have hYpos := (Struct.complexity_pos_iff_ne_unit Y).mpr hne
    exact ih _ (by simp; omega) rfl hnr .bot h0
  · cases p with
    | here _ => nomatch hs
    | hatFChild i rest =>
      have hlt := (StructPos.hatFChild i rest).complexity_replace_lt hs.complexity_lt
      obtain ⟨k, hk⟩ := ih _ (Nat.add_lt_add_right hlt _) rfl
        (noResiduals_plugF i hnr (rest.noResiduals_replace (hnr i) hs.noResiduals)) hY h0
      exact ⟨k, lift_plugF_unary rest hs hk⟩
  · obtain ⟨rfl, hq'⟩ := hY.eq_here q; cases eq_of_heq hq'; cases hY <;> nomatch hs
  · cases p with
    | here _ => nomatch hs
    | hatFChild i rest =>
      have hlt₁ := (StructPos.hatFChild i rest).complexity_replace_lt hs.complexity_lt.1
      have hlt₂ := (StructPos.hatFChild i rest).complexity_replace_lt hs.complexity_lt.2
      exact lift_plugF_binary_ex rest hs
        (ih _ (Nat.add_lt_add_right hlt₁ _) rfl
          (noResiduals_plugF i hnr (rest.noResiduals_replace (hnr i) hs.noResiduals.1)) hY h₁)
        (ih _ (Nat.add_lt_add_right hlt₂ _) rfl
          (noResiduals_plugF i hnr (rest.noResiduals_replace (hnr i) hs.noResiduals.2)) hY h₂)
  · obtain ⟨rfl, hq'⟩ := hY.eq_here q; cases eq_of_heq hq'; cases hY <;> nomatch hs

private inductive CheckGRejectLhs (g : G) : PrecStruct L AtProp → Prop
  | top : CheckGRejectLhs g (.unit .prec)
  | var (p : AtProp) : CheckGRejectLhs g (.fml .prec (.var p))
  | opGNe (g₁ : G) (φs : Fin (L.arityG g₁) → Formula L AtProp) :
      g₁ ≠ g → CheckGRejectLhs g (.fml .prec (.opG g₁ φs))

private theorem CheckGRejectLhs.noResiduals {g : G} {X : PrecStruct L AtProp}
    (hX : CheckGRejectLhs g X) : X.NoResiduals := by cases hX <;> trivial

private theorem CheckGRejectLhs.not_bot_deriv {g : G} {X : PrecStruct L AtProp}
    (hX : CheckGRejectLhs g X) : ¬ DLECutFreeDeriv L ⟨X, .unit .succ⟩ := fun hd ↦ by
  have hv := hd.validIn (boolConstAlgebra L) (fun _ ↦ true)
  cases hX <;> exact absurd hv (by simp)

private theorem CheckGRejectLhs.not_root {g : G} {X : PrecStruct L AtProp}
    {args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)}
    (hX : CheckGRejectLhs g X) (hr : RootCutFreeCase ⟨X, .checkG g args⟩) : False := by
  generalize hS : (⟨X, .checkG g args⟩ : Sequent L AtProp) = S₀ at hr
  cases hr with
  | idVar _ | topR | botL | opFR _ _ _ _ => nomatch hS
  | opGL g' φs' _ _ =>
    injection hS with hl' hr'; injection hr' with hg _
    subst hg; subst hl'; cases hX with | opGNe _ _ hne => exact hne rfl

private theorem CheckGRejectLhs.eq_here {g : G} {X : PrecStruct L AtProp}
    (hX : CheckGRejectLhs g X) {t : Side} (p : StructPos X t) :
    t = .prec ∧ p ≍ StructPos.here X := by
  cases hX <;> cases t
  · exact ⟨rfl, heq_of_eq p.eq_here_of_unit⟩
  · exact p.unit_prec_succ_elim.elim
  · exact ⟨rfl, heq_of_eq p.eq_here_of_fml⟩
  · exact p.fml_prec_succ_elim.elim
  · exact ⟨rfl, heq_of_eq p.eq_here_of_fml⟩
  · exact p.fml_prec_succ_elim.elim

private theorem checkG_reject_inv {g : G} :
    ∀ (n : ℕ) {X : PrecStruct L AtProp}
      {args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)},
      (Sequent.mk X (.checkG g args)).complexity = n →
      CheckGRejectLhs g X → (∀ k, (args k).NoResiduals) →
      DLECutFreeDeriv L ⟨X, .checkG g args⟩ →
      ∃ k, DLECutFreeDeriv L
        (Sequent.ofPol (L.epsG g k) (unitHatTopPol (L.epsG g k)) (args k)) := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  rintro X args rfl hX hnr h
  rcases dleCutFreeDeriv_decomp_of_noResiduals h ⟨hX.noResiduals, hnr⟩ with
    hr | ⟨p, hp, _⟩ | ⟨q, hq, h0⟩ | ⟨p, hne, h0⟩ | ⟨q, hne, h0⟩ |
    ⟨p, hs, _⟩ | ⟨q, hs, h0⟩ | ⟨p, hs, _, _⟩ | ⟨q, hs, h₁, h₂⟩
  · exact (hX.not_root hr).elim
  · obtain ⟨rfl, hp'⟩ := hX.eq_here p; cases eq_of_heq hp'; simp at hp
  · exact checkGChild_substruct_unit q hq h0
  · obtain ⟨rfl, hp'⟩ := hX.eq_here p; cases eq_of_heq hp'
    have hXpos := (Struct.complexity_pos_iff_ne_unit X).mpr hne
    exact ih _ (by simp; omega) rfl .top hnr h0
  · cases q with
    | here _ => exact (hX.not_bot_deriv h0).elim
    | checkGChild j rest =>
      have hlt := (StructPos.checkGChild j rest).complexity_replace_unit_lt hne
      obtain ⟨k, hk⟩ := ih _ (Nat.add_lt_add_left hlt _) rfl hX
        (noResiduals_plugG j hnr (rest.noResiduals_replace_unit (hnr j))) h0
      exact ⟨k, lift_plugG_unit rest hk⟩
  · obtain ⟨rfl, hp'⟩ := hX.eq_here p; cases eq_of_heq hp'; cases hX <;> nomatch hs
  · cases q with
    | here _ => nomatch hs
    | checkGChild j rest =>
      have hlt := (StructPos.checkGChild j rest).complexity_replace_lt hs.complexity_lt
      obtain ⟨k, hk⟩ := ih _ (Nat.add_lt_add_left hlt _) rfl hX
        (noResiduals_plugG j hnr (rest.noResiduals_replace (hnr j) hs.noResiduals)) h0
      exact ⟨k, lift_plugG_unary rest hs hk⟩
  · obtain ⟨rfl, hp'⟩ := hX.eq_here p; cases eq_of_heq hp'; cases hX <;> nomatch hs
  · cases q with
    | here _ => nomatch hs
    | checkGChild j rest =>
      have hlt₁ := (StructPos.checkGChild j rest).complexity_replace_lt hs.complexity_lt.1
      have hlt₂ := (StructPos.checkGChild j rest).complexity_replace_lt hs.complexity_lt.2
      exact lift_plugG_binary_ex rest hs
        (ih _ (Nat.add_lt_add_left hlt₁ _) rfl hX
          (noResiduals_plugG j hnr (rest.noResiduals_replace (hnr j) hs.noResiduals.1)) h₁)
        (ih _ (Nat.add_lt_add_left hlt₂ _) rfl hX
          (noResiduals_plugG j hnr (rest.noResiduals_replace (hnr j) hs.noResiduals.2)) h₂)

/-- Cut-free inversion for $\hat{f}(\overline{\Upsilon}) \vdash \check{\bot}$: some coordinate
$\Upsilon_k \vdash^{\varepsilon_f(k)} \check{\bot}^{\varepsilon_f(k)}$ is cut-free derivable. -/
theorem DLECutFreeDeriv.hatFBot_inv {f : F}
    {args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)}
    (hnr : ∀ k, (args k).NoResiduals) (h : DLECutFreeDeriv L ⟨.hatF f args, .unit .succ⟩) :
    ∃ k, DLECutFreeDeriv L (Sequent.ofPol (L.epsF f k) (args k) (unitCheckBotPol (L.epsF f k))) :=
  hatF_reject_inv _ rfl hnr .bot h

/-- Cut-free inversion for $\hat{\top} \vdash \check{g}(\overline{\Upsilon})$: some coordinate
$\hat{\top}^{\varepsilon_g(k)} \vdash^{\varepsilon_g(k)} \Upsilon_k$ is cut-free derivable. -/
theorem DLECutFreeDeriv.topCheckG_inv {g : G}
    {args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)}
    (hnr : ∀ k, (args k).NoResiduals) (h : DLECutFreeDeriv L ⟨.unit .prec, .checkG g args⟩) :
    ∃ k, DLECutFreeDeriv L (Sequent.ofPol (L.epsG g k) (unitHatTopPol (L.epsG g k)) (args k)) :=
  checkG_reject_inv _ rfl .top hnr h

/-- Cut-free inversion for $\hat{f}(\overline{\Upsilon}) \vdash p$. -/
theorem DLECutFreeDeriv.hatFVar_inv {f : F}
    {args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)} {p : AtProp}
    (hnr : ∀ k, (args k).NoResiduals)
    (h : DLECutFreeDeriv L ⟨.hatF f args, .fml .succ (.var p)⟩) :
    ∃ k, DLECutFreeDeriv L (Sequent.ofPol (L.epsF f k) (args k) (unitCheckBotPol (L.epsF f k))) :=
  hatF_reject_inv _ rfl hnr (.var p) h

/-- Cut-free inversion for $p \vdash \check{g}(\overline{\Upsilon})$. -/
theorem DLECutFreeDeriv.varCheckG_inv {p : AtProp} {g : G}
    {args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)}
    (hnr : ∀ k, (args k).NoResiduals)
    (h : DLECutFreeDeriv L ⟨.fml .prec (.var p), .checkG g args⟩) :
    ∃ k, DLECutFreeDeriv L (Sequent.ofPol (L.epsG g k) (unitHatTopPol (L.epsG g k)) (args k)) :=
  checkG_reject_inv _ rfl (.var p) hnr h

/-- Cut-free inversion for mismatched
$\hat{f}_1(\overline{\Upsilon}) \vdash f_2(\overline{\varphi})$ with $f_1 \neq f_2$. -/
theorem DLECutFreeDeriv.opFRNe_inv {f₁ f₂ : F} (hne : f₁ ≠ f₂)
    {args : (k : Fin (L.arityF f₁)) → Struct L AtProp (Side.act (L.epsF f₁ k) .prec)}
    {φs : Fin (L.arityF f₂) → Formula L AtProp}
    (hnr : ∀ k, (args k).NoResiduals)
    (h : DLECutFreeDeriv L ⟨.hatF f₁ args, .fml .succ (.opF f₂ φs)⟩) :
    ∃ k, DLECutFreeDeriv L
      (Sequent.ofPol (L.epsF f₁ k) (args k) (unitCheckBotPol (L.epsF f₁ k))) :=
  hatF_reject_inv _ rfl hnr (.opFNe f₂ φs hne) h

/-- Cut-free inversion for mismatched
$g_1(\overline{\varphi}) \vdash \check{g}_2(\overline{\Upsilon})$ with $g_1 \neq g_2$. -/
theorem DLECutFreeDeriv.opGLNe_inv {g₁ g₂ : G} (hne : g₁ ≠ g₂)
    {φs : Fin (L.arityG g₁) → Formula L AtProp}
    {args : (k : Fin (L.arityG g₂)) → Struct L AtProp (Side.act (L.epsG g₂ k) .succ)}
    (hnr : ∀ k, (args k).NoResiduals)
    (h : DLECutFreeDeriv L ⟨.fml .prec (.opG g₁ φs), .checkG g₂ args⟩) :
    ∃ k, DLECutFreeDeriv L
      (Sequent.ofPol (L.epsG g₂ k) (unitHatTopPol (L.epsG g₂ k)) (args k)) :=
  checkG_reject_inv _ rfl (.opGNe g₁ φs hne) hnr h

/-- Cut-free inversion for $\hat{f}(\overline{\Upsilon}) \vdash \check{g}(\overline{\Xi})$: either
some coordinate of $\hat{f}$ derives $\check{\bot}^{\varepsilon_f(k)}$ or some coordinate of
$\check{g}$ derives from $\hat{\top}^{\varepsilon_g(k)}$. -/
theorem DLECutFreeDeriv.hatFCheckG_inv {f : F}
    {argsF : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)}
    {g : G} {argsG : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)}
    (hnrF : ∀ k, (argsF k).NoResiduals) (hnrG : ∀ k, (argsG k).NoResiduals)
    (h : DLECutFreeDeriv L ⟨.hatF f argsF, .checkG g argsG⟩) :
    (∃ k, DLECutFreeDeriv L
        (Sequent.ofPol (L.epsF f k) (argsF k) (unitCheckBotPol (L.epsF f k)))) ∨
      (∃ k, DLECutFreeDeriv L
        (Sequent.ofPol (L.epsG g k) (unitHatTopPol (L.epsG g k)) (argsG k))) := by
  generalize hn : (Sequent.mk (.hatF f argsF) (.checkG g argsG)).complexity = n
  induction n using Nat.strong_induction_on generalizing argsF argsG with | ind n ih =>
  subst hn
  rcases dleCutFreeDeriv_decomp_of_noResiduals h ⟨hnrF, hnrG⟩ with
    hr | ⟨p, hp, h0⟩ | ⟨q, hq, h0⟩ | ⟨p, hne, h0⟩ | ⟨q, hne, h0⟩ |
    ⟨p, hs, h0⟩ | ⟨q, hs, h0⟩ | ⟨p, hs, h₁, h₂⟩ | ⟨q, hs, h₁, h₂⟩
  · nomatch hr
  · exact Or.inl (hatFChild_substruct_unit p hp h0)
  · exact Or.inr (checkGChild_substruct_unit q hq h0)
  · cases p with
    | here _ => exact Or.inr (DLECutFreeDeriv.topCheckG_inv hnrG h0)
    | hatFChild i rest =>
      have hlt := (StructPos.hatFChild i rest).complexity_replace_unit_lt hne
      rcases ih _ (Nat.add_lt_add_right hlt _)
          (noResiduals_plugF i hnrF (rest.noResiduals_replace_unit (hnrF i))) hnrG h0 rfl with
        ⟨k, hk⟩ | hr'
      · exact Or.inl ⟨k, lift_plugF_unit rest hk⟩
      · exact Or.inr hr'
  · cases q with
    | here _ => exact Or.inl (DLECutFreeDeriv.hatFBot_inv hnrF h0)
    | checkGChild j rest =>
      have hlt := (StructPos.checkGChild j rest).complexity_replace_unit_lt hne
      rcases ih _ (Nat.add_lt_add_left hlt _) hnrF
          (noResiduals_plugG j hnrG (rest.noResiduals_replace_unit (hnrG j))) h0 rfl with
        hl' | ⟨k, hk⟩
      · exact Or.inl hl'
      · exact Or.inr ⟨k, lift_plugG_unit rest hk⟩
  · cases p with
    | here _ => nomatch hs
    | hatFChild i rest =>
      have hlt := (StructPos.hatFChild i rest).complexity_replace_lt hs.complexity_lt
      rcases ih _ (Nat.add_lt_add_right hlt _)
          (noResiduals_plugF i hnrF (rest.noResiduals_replace (hnrF i) hs.noResiduals))
          hnrG h0 rfl with ⟨k, hk⟩ | hr'
      · exact Or.inl ⟨k, lift_plugF_unary rest hs hk⟩
      · exact Or.inr hr'
  · cases q with
    | here _ => nomatch hs
    | checkGChild j rest =>
      have hlt := (StructPos.checkGChild j rest).complexity_replace_lt hs.complexity_lt
      rcases ih _ (Nat.add_lt_add_left hlt _) hnrF
          (noResiduals_plugG j hnrG (rest.noResiduals_replace (hnrG j) hs.noResiduals))
          h0 rfl with hl' | ⟨k, hk⟩
      · exact Or.inl hl'
      · exact Or.inr ⟨k, lift_plugG_unary rest hs hk⟩
  · cases p with
    | here _ => nomatch hs
    | hatFChild i rest =>
      have hlt₁ := (StructPos.hatFChild i rest).complexity_replace_lt hs.complexity_lt.1
      have hlt₂ := (StructPos.hatFChild i rest).complexity_replace_lt hs.complexity_lt.2
      rcases ih _ (Nat.add_lt_add_right hlt₁ _)
          (noResiduals_plugF i hnrF (rest.noResiduals_replace (hnrF i) hs.noResiduals.1))
          hnrG h₁ rfl with hl₁ | hr₁
      · rcases ih _ (Nat.add_lt_add_right hlt₂ _)
            (noResiduals_plugF i hnrF (rest.noResiduals_replace (hnrF i) hs.noResiduals.2))
            hnrG h₂ rfl with hl₂ | hr₂
        · exact Or.inl (lift_plugF_binary_ex rest hs hl₁ hl₂)
        · exact Or.inr hr₂
      · exact Or.inr hr₁
  · cases q with
    | here _ => nomatch hs
    | checkGChild j rest =>
      have hlt₁ := (StructPos.checkGChild j rest).complexity_replace_lt hs.complexity_lt.1
      have hlt₂ := (StructPos.checkGChild j rest).complexity_replace_lt hs.complexity_lt.2
      rcases ih _ (Nat.add_lt_add_left hlt₁ _) hnrF
          (noResiduals_plugG j hnrG (rest.noResiduals_replace (hnrG j) hs.noResiduals.1))
          h₁ rfl with hl₁ | hr₁
      · exact Or.inl hl₁
      · rcases ih _ (Nat.add_lt_add_left hlt₂ _) hnrF
            (noResiduals_plugG j hnrG (rest.noResiduals_replace (hnrG j) hs.noResiduals.2))
            h₂ rfl with hl₂ | hr₂
        · exact Or.inl hl₂
        · exact Or.inr (lift_plugG_binary_ex rest hs hr₁ hr₂)

/-- Cut-free inversion for $\hat{f}(\overline{\Upsilon}) \vdash f(\overline{\varphi})$: either some
coordinate derives $\check{\bot}^{\varepsilon_f(k)}$ or every coordinate $k$ derives
$\Upsilon_k \vdash^{\varepsilon_f(k)} \varphi_k$. -/
theorem DLECutFreeDeriv.opFR_inv {f : F}
    {args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)}
    {φs : Fin (L.arityF f) → Formula L AtProp}
    (hnr : ∀ k, (args k).NoResiduals)
    (h : DLECutFreeDeriv L ⟨.hatF f args, .fml .succ (.opF f φs)⟩) :
    (∃ k, DLECutFreeDeriv L
        (Sequent.ofPol (L.epsF f k) (args k) (unitCheckBotPol (L.epsF f k)))) ∨
      (∀ k, DLECutFreeDeriv L
        (Sequent.ofPol (L.epsF f k) (args k) (.fml (Side.act (L.epsF f k) .succ) (φs k)))) := by
  have combineCross : ∀ {i : Fin (L.arityF f)}
      {aF : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)}
      {t : Side} (rest : StructPos (aF i) t) {W₁ W₂ : Struct L AtProp t},
      (∀ {Z : Struct L AtProp (Side.act (L.epsF f i) .succ)},
        DLECutFreeDeriv L (Sequent.ofPol (L.epsF f i) (rest.replace W₁) Z) →
        DLECutFreeDeriv L (Sequent.ofPol (L.epsF f i) (rest.replace W₂) Z) →
        DLECutFreeDeriv L (Sequent.ofPol (L.epsF f i) (aF i) Z)) →
      (∃ k, DLECutFreeDeriv L (Sequent.ofPol (L.epsF f k)
        (plugF i (fun m _ ↦ aF m) (rest.replace W₁) k) (unitCheckBotPol (L.epsF f k)))) →
      (∀ k, DLECutFreeDeriv L (Sequent.ofPol (L.epsF f k)
        (plugF i (fun m _ ↦ aF m) (rest.replace W₂) k)
        (.fml (Side.act (L.epsF f k) .succ) (φs k)))) →
      (∃ k, DLECutFreeDeriv L
          (Sequent.ofPol (L.epsF f k) (aF k) (unitCheckBotPol (L.epsF f k)))) ∨
        (∀ k, DLECutFreeDeriv L
          (Sequent.ofPol (L.epsF f k) (aF k) (.fml (Side.act (L.epsF f k) .succ) (φs k)))) := by
    rintro i aF t rest W₁ W₂ hcomb ⟨k₁, hk₁⟩ hall₂
    by_cases hk : k₁ = i
    · subst k₁; rw [plugF_self] at hk₁
      refine Or.inr fun k ↦ ?_
      by_cases hm : k = i
      · subst k; have hi₂ := hall₂ i; rw [plugF_self] at hi₂
        exact hcomb (hk₁.of_unitCheckBotPol _) hi₂
      · simpa [hm] using hall₂ k
    · exact Or.inl ⟨k₁, by simpa [hk] using hk₁⟩
  generalize hn : (Struct.hatF f args).complexity = n
  induction n using Nat.strong_induction_on generalizing args with | ind n ih =>
  subst hn
  rcases dleCutFreeDeriv_decomp_of_noResiduals h ⟨hnr, trivial⟩ with
    hr | ⟨p, hp, h0⟩ | ⟨q, hq, _⟩ | ⟨p, hne, h0⟩ | ⟨q, _, h0⟩ |
    ⟨p, hs, h0⟩ | ⟨q, hs, _⟩ | ⟨p, hs, h₁, h₂⟩ | ⟨q, hs, _, _⟩
  · generalize hS : (⟨.hatF f args, .fml .succ (.opF f φs)⟩ : Sequent L AtProp) = S₀ at hr
    cases hr with
    | idVar _ | topR | botL | opGL _ _ _ _ => nomatch hS
    | opFR f' aF' φs' hprem =>
      injection hS with hl hr'; injection hl with hf haF; subst hf
      injection hr' with _ hfml; injection hfml with _ hφs
      cases eq_of_heq haF; subst hφs; exact Or.inr hprem
  · exact Or.inl (hatFChild_substruct_unit p hp h0)
  · cases q with | here _ => simp at hq
  · cases p with
    | here _ => exact absurd (h0.validIn (boolConstAlgebra L) (fun _ ↦ false)) (by simp)
    | hatFChild i rest =>
      have hlt := (StructPos.hatFChild i rest).complexity_replace_unit_lt hne
      rcases ih _ hlt (noResiduals_plugF i hnr (rest.noResiduals_replace_unit (hnr i))) h0 rfl with
        ⟨k, hk⟩ | hall
      · exact Or.inl ⟨k, lift_plugF_unit rest hk⟩
      · exact Or.inr fun k ↦ lift_plugF_unit rest (hall k)
  · cases q with | here _ => exact Or.inl (DLECutFreeDeriv.hatFBot_inv hnr h0)
  · cases p with
    | here _ => nomatch hs
    | hatFChild i rest =>
      have hlt := (StructPos.hatFChild i rest).complexity_replace_lt hs.complexity_lt
      rcases ih _ hlt
          (noResiduals_plugF i hnr (rest.noResiduals_replace (hnr i) hs.noResiduals)) h0 rfl with
        ⟨k, hk⟩ | hall
      · exact Or.inl ⟨k, lift_plugF_unary rest hs hk⟩
      · exact Or.inr fun k ↦ lift_plugF_unary rest hs (hall k)
  · cases q with | here _ => nomatch hs
  · cases p with
    | here _ => nomatch hs
    | hatFChild i rest =>
      have hlt₁ := (StructPos.hatFChild i rest).complexity_replace_lt hs.complexity_lt.1
      have hlt₂ := (StructPos.hatFChild i rest).complexity_replace_lt hs.complexity_lt.2
      have hcomb12 : ∀ {Z : Struct L AtProp (Side.act (L.epsF f i) .succ)},
          DLECutFreeDeriv L (Sequent.ofPol (L.epsF f i) (rest.replace _) Z) →
          DLECutFreeDeriv L (Sequent.ofPol (L.epsF f i) (rest.replace _) Z) →
          DLECutFreeDeriv L (Sequent.ofPol (L.epsF f i) (args i) Z) := fun ha hb ↦ by
        rw [← Sequent.bySide_act_prec] at ha hb ⊢
        exact rest.dleCutFreeDeriv_of_binaryLogicalStep hs ha hb
      rcases ih _ hlt₁
          (noResiduals_plugF i hnr (rest.noResiduals_replace (hnr i) hs.noResiduals.1)) h₁ rfl with
        hl₁ | hr₁
      · rcases ih _ hlt₂
            (noResiduals_plugF i hnr (rest.noResiduals_replace (hnr i) hs.noResiduals.2))
            h₂ rfl with hl₂ | hr₂
        · exact Or.inl (lift_plugF_binary_ex rest hs hl₁ hl₂)
        · exact combineCross rest hcomb12 hl₁ hr₂
      · rcases ih _ hlt₂
            (noResiduals_plugF i hnr (rest.noResiduals_replace (hnr i) hs.noResiduals.2))
            h₂ rfl with hl₂ | hr₂
        · exact combineCross rest (fun ha hb ↦ hcomb12 hb ha) hl₂ hr₁
        · refine Or.inr fun k ↦ ?_
          by_cases hk : k = i
          · subst k; have h1i := hr₁ i; have h2i := hr₂ i
            rw [plugF_self] at h1i h2i; exact hcomb12 h1i h2i
          · simpa [hk] using hr₁ k
  · cases q with | here _ => nomatch hs

/-- Cut-free inversion for $g(\overline{\varphi}) \vdash \check{g}(\overline{\Upsilon})$: either
some coordinate derives from $\hat{\top}^{\varepsilon_g(k)}$ or every coordinate $k$ derives
$\varphi_k \vdash^{\varepsilon_g(k)} \Upsilon_k$. -/
theorem DLECutFreeDeriv.opGL_inv {g : G} {φs : Fin (L.arityG g) → Formula L AtProp}
    {args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)}
    (hnr : ∀ k, (args k).NoResiduals)
    (h : DLECutFreeDeriv L ⟨.fml .prec (.opG g φs), .checkG g args⟩) :
    (∃ k, DLECutFreeDeriv L
        (Sequent.ofPol (L.epsG g k) (unitHatTopPol (L.epsG g k)) (args k))) ∨
      (∀ k, DLECutFreeDeriv L
        (Sequent.ofPol (L.epsG g k) (.fml (Side.act (L.epsG g k) .prec) (φs k)) (args k))) := by
  have combineCross : ∀ {j : Fin (L.arityG g)}
      {aG : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)}
      {t : Side} (rest : StructPos (aG j) t) {W₁ W₂ : Struct L AtProp t},
      (∀ {Z : Struct L AtProp (Side.act (L.epsG g j) .prec)},
        DLECutFreeDeriv L (Sequent.ofPol (L.epsG g j) Z (rest.replace W₁)) →
        DLECutFreeDeriv L (Sequent.ofPol (L.epsG g j) Z (rest.replace W₂)) →
        DLECutFreeDeriv L (Sequent.ofPol (L.epsG g j) Z (aG j))) →
      (∃ k, DLECutFreeDeriv L (Sequent.ofPol (L.epsG g k)
        (unitHatTopPol (L.epsG g k)) (plugG j (fun m _ ↦ aG m) (rest.replace W₁) k))) →
      (∀ k, DLECutFreeDeriv L (Sequent.ofPol (L.epsG g k)
        (.fml (Side.act (L.epsG g k) .prec) (φs k))
        (plugG j (fun m _ ↦ aG m) (rest.replace W₂) k))) →
      (∃ k, DLECutFreeDeriv L
          (Sequent.ofPol (L.epsG g k) (unitHatTopPol (L.epsG g k)) (aG k))) ∨
        (∀ k, DLECutFreeDeriv L
          (Sequent.ofPol (L.epsG g k) (.fml (Side.act (L.epsG g k) .prec) (φs k)) (aG k))) := by
    rintro j aG t rest W₁ W₂ hcomb ⟨k₁, hk₁⟩ hall₂
    by_cases hk : k₁ = j
    · subst k₁; rw [plugG_self] at hk₁
      refine Or.inr fun k ↦ ?_
      by_cases hm : k = j
      · subst k; have hj₂ := hall₂ j; rw [plugG_self] at hj₂
        exact hcomb (hk₁.of_unitHatTopPol _) hj₂
      · simpa [hm] using hall₂ k
    · exact Or.inl ⟨k₁, by simpa [hk] using hk₁⟩
  generalize hn : (Struct.checkG g args).complexity = n
  induction n using Nat.strong_induction_on generalizing args with | ind n ih =>
  subst hn
  rcases dleCutFreeDeriv_decomp_of_noResiduals h ⟨trivial, hnr⟩ with
    hr | ⟨p, hp, _⟩ | ⟨q, hq, h0⟩ | ⟨p, _, h0⟩ | ⟨q, hne, h0⟩ |
    ⟨p, hs, _⟩ | ⟨q, hs, h0⟩ | ⟨p, hs, _, _⟩ | ⟨q, hs, h₁, h₂⟩
  · generalize hS : (⟨.fml .prec (.opG g φs), .checkG g args⟩ : Sequent L AtProp) = S₀ at hr
    cases hr with
    | idVar _ | topR | botL | opFR _ _ _ _ => nomatch hS
    | opGL g' φs' aG' hprem =>
      injection hS with hl' hr'; injection hr' with hg haG; subst hg
      injection hl' with _ hfml; injection hfml with _ hφs
      cases eq_of_heq haG; subst hφs; exact Or.inr hprem
  · cases p with | here _ => simp at hp
  · exact Or.inl (checkGChild_substruct_unit q hq h0)
  · cases p with | here _ => exact Or.inl (DLECutFreeDeriv.topCheckG_inv hnr h0)
  · cases q with
    | here _ => exact absurd (h0.validIn (boolConstAlgebra L) (fun _ ↦ false)) (by simp)
    | checkGChild j rest =>
      have hlt := (StructPos.checkGChild j rest).complexity_replace_unit_lt hne
      rcases ih _ hlt (noResiduals_plugG j hnr (rest.noResiduals_replace_unit (hnr j))) h0 rfl with
        ⟨k, hk⟩ | hall
      · exact Or.inl ⟨k, lift_plugG_unit rest hk⟩
      · exact Or.inr fun k ↦ lift_plugG_unit rest (hall k)
  · cases p with | here _ => nomatch hs
  · cases q with
    | here _ => nomatch hs
    | checkGChild j rest =>
      have hlt := (StructPos.checkGChild j rest).complexity_replace_lt hs.complexity_lt
      rcases ih _ hlt
          (noResiduals_plugG j hnr (rest.noResiduals_replace (hnr j) hs.noResiduals)) h0 rfl with
        ⟨k, hk⟩ | hall
      · exact Or.inl ⟨k, lift_plugG_unary rest hs hk⟩
      · exact Or.inr fun k ↦ lift_plugG_unary rest hs (hall k)
  · cases p with | here _ => nomatch hs
  · cases q with
    | here _ => nomatch hs
    | checkGChild j rest =>
      have hlt₁ := (StructPos.checkGChild j rest).complexity_replace_lt hs.complexity_lt.1
      have hlt₂ := (StructPos.checkGChild j rest).complexity_replace_lt hs.complexity_lt.2
      have hcomb12 : ∀ {Z : Struct L AtProp (Side.act (L.epsG g j) .prec)},
          DLECutFreeDeriv L (Sequent.ofPol (L.epsG g j) Z (rest.replace _)) →
          DLECutFreeDeriv L (Sequent.ofPol (L.epsG g j) Z (rest.replace _)) →
          DLECutFreeDeriv L (Sequent.ofPol (L.epsG g j) Z (args j)) := fun ha hb ↦ by
        rw [← Sequent.bySide_act_succ] at ha hb ⊢
        exact rest.dleCutFreeDeriv_of_binaryLogicalStep hs ha hb
      rcases ih _ hlt₁
          (noResiduals_plugG j hnr (rest.noResiduals_replace (hnr j) hs.noResiduals.1)) h₁ rfl with
        hl₁ | hr₁
      · rcases ih _ hlt₂
            (noResiduals_plugG j hnr (rest.noResiduals_replace (hnr j) hs.noResiduals.2))
            h₂ rfl with hl₂ | hr₂
        · exact Or.inl (lift_plugG_binary_ex rest hs hl₁ hl₂)
        · exact combineCross rest hcomb12 hl₁ hr₂
      · rcases ih _ hlt₂
            (noResiduals_plugG j hnr (rest.noResiduals_replace (hnr j) hs.noResiduals.2))
            h₂ rfl with hl₂ | hr₂
        · exact combineCross rest (fun ha hb ↦ hcomb12 hb ha) hl₂ hr₁
        · refine Or.inr fun k ↦ ?_
          by_cases hk : k = j
          · subst k; have h1j := hr₁ j; have h2j := hr₂ j
            rw [plugG_self] at h1j h2j; exact hcomb12 h1j h2j
          · simpa [hk] using hr₁ k

/-- Cut-free inversion for $\varphi \wedge \psi \vdash \Sigma$ when $\Sigma$ is reduced
non-branching: either $\varphi \vdash \Sigma$, or $\psi \vdash \Sigma$, or some displayable
$+\wedge$ or $-\vee$ leaf in $\Sigma$ steps to one of its operands. -/
theorem DLECutFreeDeriv.infL_inv {φ ψ : Formula L AtProp} {Y : SuccStruct L AtProp}
    (hY : Y.IsReducedNonBranching) (h : DLECutFreeDeriv L ⟨.fml .prec (.inf φ ψ), Y⟩) :
    DLECutFreeDeriv L ⟨.fml .prec φ, Y⟩ ∨ DLECutFreeDeriv L ⟨.fml .prec ψ, Y⟩ ∨
      (∃ (p : StructPos Y .prec) (A B : Formula L AtProp),
        p.substruct = .fml .prec (.inf A B) ∧
        (DLECutFreeDeriv L ⟨.fml .prec (.inf φ ψ), p.replace (.fml .prec A)⟩ ∨
          DLECutFreeDeriv L ⟨.fml .prec (.inf φ ψ), p.replace (.fml .prec B)⟩)) ∨
      (∃ (q : StructPos Y .succ) (C D : Formula L AtProp),
        q.substruct = .fml .succ (.sup C D) ∧
        (DLECutFreeDeriv L ⟨.fml .prec (.inf φ ψ), q.replace (.fml .succ C)⟩ ∨
          DLECutFreeDeriv L ⟨.fml .prec (.inf φ ψ), q.replace (.fml .succ D)⟩)) := by
  generalize hn : Y.complexity = n
  induction n using Nat.strong_induction_on generalizing Y with | ind n ih =>
  subst hn
  rcases dleCutFreeDeriv_decomp_of_noResiduals h
      ⟨trivial, Struct.noResiduals_of_isReducedNonBranching hY⟩ with
    hr | ⟨p, hp, _⟩ | ⟨q, _, h0⟩ | ⟨p, _, h0⟩ | ⟨q, hne, h0⟩ |
    ⟨p, hs, h0⟩ | ⟨q, hs, h0⟩ | ⟨p, hs, _, _⟩ | ⟨q, hs, _, _⟩
  · nomatch hr
  · cases p with | here _ => simp at hp
  · exact Or.inl (.topW (.fml .prec φ) (q.dleCutFreeDeriv_of_substruct_unit h0 (.unit .prec)))
  · cases p with | here _ => exact Or.inl (.topW (.fml .prec φ) h0)
  · rcases ih _ (q.complexity_replace_unit_lt hne)
        (q.isReducedNonBranching_replace_unit hY) h0 rfl with
      h1 | h2 | ⟨p', A, B, hp', hAB⟩ | ⟨r', C, D, hr', hCD⟩
    · exact Or.inl (q.dleCutFreeDeriv_of_replace_unit h1)
    · exact Or.inr (Or.inl (q.dleCutFreeDeriv_of_replace_unit h2))
    · obtain ⟨p, hp, hlift⟩ := q.lift_of_replace_unit_fml p' hp'
      refine Or.inr (Or.inr (Or.inl ⟨p, A, B, hp, ?_⟩))
      rcases hAB with hA | hB
      · obtain ⟨q', hq'⟩ := hlift (.fml .prec A); rw [← hq'] at hA
        exact Or.inl (q'.dleCutFreeDeriv_of_replace_unit hA)
      · obtain ⟨q', hq'⟩ := hlift (.fml .prec B); rw [← hq'] at hB
        exact Or.inr (q'.dleCutFreeDeriv_of_replace_unit hB)
    · obtain ⟨r, hr, hlift⟩ := q.lift_of_replace_unit_fml r' hr'
      refine Or.inr (Or.inr (Or.inr ⟨r, C, D, hr, ?_⟩))
      rcases hCD with hC | hD
      · obtain ⟨q', hq'⟩ := hlift (.fml .succ C); rw [← hq'] at hC
        exact Or.inl (q'.dleCutFreeDeriv_of_replace_unit hC)
      · obtain ⟨q', hq'⟩ := hlift (.fml .succ D); rw [← hq'] at hD
        exact Or.inr (q'.dleCutFreeDeriv_of_replace_unit hD)
  · cases p with
    | here _ =>
      cases hs with
      | infL1 _ _ => exact Or.inl h0
      | infL2 _ _ => exact Or.inr (Or.inl h0)
  · have hred := q.isReducedNonBranching_substruct hY
    generalize hW : q.substruct = W at hs hred
    cases hs with
    | topL | botR | opFL _ _ | opGR _ _ => exact False.elim hred
    | infL1 A B => exact Or.inr (Or.inr (Or.inl ⟨q, A, B, hW, Or.inl h0⟩))
    | infL2 A B => exact Or.inr (Or.inr (Or.inl ⟨q, A, B, hW, Or.inr h0⟩))
    | supR1 C D => exact Or.inr (Or.inr (Or.inr ⟨q, C, D, hW, Or.inl h0⟩))
    | supR2 C D => exact Or.inr (Or.inr (Or.inr ⟨q, C, D, hW, Or.inr h0⟩))
  · cases p with | here _ => nomatch hs
  · have hred := q.isReducedNonBranching_substruct hY
    generalize hW : q.substruct = W at hs hred
    cases hs <;> exact False.elim hred

/-- Cut-free inversion for $\Pi \vdash \varphi \vee \psi$ when $\Pi$ is reduced non-branching:
either $\Pi \vdash \varphi$, or $\Pi \vdash \psi$, or some displayable $+\wedge$ or $-\vee$ leaf
in $\Pi$ steps to one of its operands. -/
theorem DLECutFreeDeriv.supR_inv {X : PrecStruct L AtProp} {φ ψ : Formula L AtProp}
    (hX : X.IsReducedNonBranching) (h : DLECutFreeDeriv L ⟨X, .fml .succ (.sup φ ψ)⟩) :
    DLECutFreeDeriv L ⟨X, .fml .succ φ⟩ ∨ DLECutFreeDeriv L ⟨X, .fml .succ ψ⟩ ∨
      (∃ (p : StructPos X .prec) (A B : Formula L AtProp),
        p.substruct = .fml .prec (.inf A B) ∧
        (DLECutFreeDeriv L ⟨p.replace (.fml .prec A), .fml .succ (.sup φ ψ)⟩ ∨
          DLECutFreeDeriv L ⟨p.replace (.fml .prec B), .fml .succ (.sup φ ψ)⟩)) ∨
      (∃ (q : StructPos X .succ) (C D : Formula L AtProp),
        q.substruct = .fml .succ (.sup C D) ∧
        (DLECutFreeDeriv L ⟨q.replace (.fml .succ C), .fml .succ (.sup φ ψ)⟩ ∨
          DLECutFreeDeriv L ⟨q.replace (.fml .succ D), .fml .succ (.sup φ ψ)⟩)) := by
  generalize hn : X.complexity = n
  induction n using Nat.strong_induction_on generalizing X with | ind n ih =>
  subst hn
  rcases dleCutFreeDeriv_decomp_of_noResiduals h
      ⟨Struct.noResiduals_of_isReducedNonBranching hX, trivial⟩ with
    hr | ⟨p, _, h0⟩ | ⟨q, hq, _⟩ | ⟨p, hne, h0⟩ | ⟨q, _, h0⟩ |
    ⟨p, hs, h0⟩ | ⟨q, hs, h0⟩ | ⟨p, hs, _, _⟩ | ⟨q, hs, _, _⟩
  · nomatch hr
  · exact Or.inl (.botW (.fml .succ φ) (p.dleCutFreeDeriv_of_substruct_unit h0 (.unit .succ)))
  · cases q with | here _ => simp at hq
  · rcases ih _ (p.complexity_replace_unit_lt hne)
        (p.isReducedNonBranching_replace_unit hX) h0 rfl with
      h1 | h2 | ⟨p', A, B, hp', hAB⟩ | ⟨r', C, D, hr', hCD⟩
    · exact Or.inl (p.dleCutFreeDeriv_of_replace_unit h1)
    · exact Or.inr (Or.inl (p.dleCutFreeDeriv_of_replace_unit h2))
    · obtain ⟨r, hr, hlift⟩ := p.lift_of_replace_unit_fml p' hp'
      refine Or.inr (Or.inr (Or.inl ⟨r, A, B, hr, ?_⟩))
      rcases hAB with hA | hB
      · obtain ⟨p', hp'⟩ := hlift (.fml .prec A); rw [← hp'] at hA
        exact Or.inl (p'.dleCutFreeDeriv_of_replace_unit hA)
      · obtain ⟨p', hp'⟩ := hlift (.fml .prec B); rw [← hp'] at hB
        exact Or.inr (p'.dleCutFreeDeriv_of_replace_unit hB)
    · obtain ⟨q, hq, hlift⟩ := p.lift_of_replace_unit_fml r' hr'
      refine Or.inr (Or.inr (Or.inr ⟨q, C, D, hq, ?_⟩))
      rcases hCD with hC | hD
      · obtain ⟨p', hp'⟩ := hlift (.fml .succ C); rw [← hp'] at hC
        exact Or.inl (p'.dleCutFreeDeriv_of_replace_unit hC)
      · obtain ⟨p', hp'⟩ := hlift (.fml .succ D); rw [← hp'] at hD
        exact Or.inr (p'.dleCutFreeDeriv_of_replace_unit hD)
  · cases q with | here _ => exact Or.inl (.botW (.fml .succ φ) h0)
  · have hred := p.isReducedNonBranching_substruct hX
    generalize hW : p.substruct = W at hs hred
    cases hs with
    | topL | botR | opFL _ _ | opGR _ _ => exact False.elim hred
    | infL1 A B => exact Or.inr (Or.inr (Or.inl ⟨p, A, B, hW, Or.inl h0⟩))
    | infL2 A B => exact Or.inr (Or.inr (Or.inl ⟨p, A, B, hW, Or.inr h0⟩))
    | supR1 C D => exact Or.inr (Or.inr (Or.inr ⟨p, C, D, hW, Or.inl h0⟩))
    | supR2 C D => exact Or.inr (Or.inr (Or.inr ⟨p, C, D, hW, Or.inr h0⟩))
  · cases q with
    | here _ =>
      cases hs with
      | supR1 _ _ => exact Or.inl h0
      | supR2 _ _ => exact Or.inr (Or.inl h0)
  · have hred := p.isReducedNonBranching_substruct hX
    generalize hW : p.substruct = W at hs hred
    cases hs <;> exact False.elim hred
  · cases q with | here _ => nomatch hs

end CutFreeInversion

/-! ### Theorem 1: Soundness of the refutation display calculus $\mathrm{D.LE}^r$ -/

/-- Cut-free proof-theoretic soundness of $\mathrm{D.LE}^r$: no antisequent derivable in
$\mathrm{D.LE}^r$ is cut-free derivable in $\underline{\mathrm{D.LE}}$. -/
theorem DLERefDeriv.not_dleCutFreeDeriv {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} {S : Sequent L AtProp} (h : DLERefDeriv L S) :
    ¬ DLECutFreeDeriv L S := by
  induction h with
  | ax1 | ax3 _ | opGBot _ _ | opGVar _ _ _ | topOpF _ _ | opGOpF _ _ _ _ =>
    exact fun hc ↦ absurd (hc.validIn (boolConstAlgebra L) (fun _ ↦ false)) (by simp)
  | ax2 _ | varOpF _ _ _ =>
    exact fun hc ↦ absurd (hc.validIn (boolConstAlgebra L) (fun _ ↦ true)) (by simp)
  | ax4 p q hne =>
    intro hc; classical
    exact absurd (hc.validIn (boolConstAlgebra L) (fun r ↦ decide (r = p)))
      (by simp [Ne.symm hne])
  | display hs _ ih => exact fun hc ↦ ih (.display hs.symm hc)
  | hatFBot _ _ hnr _ ih =>
    intro hc; obtain ⟨k, hk⟩ := DLECutFreeDeriv.hatFBot_inv hnr hc; exact ih k hk
  | topCheckG _ _ hnr _ ih =>
    intro hc; obtain ⟨k, hk⟩ := DLECutFreeDeriv.topCheckG_inv hnr hc; exact ih k hk
  | hatFVar _ _ _ hnr _ ih =>
    intro hc; obtain ⟨k, hk⟩ := DLECutFreeDeriv.hatFVar_inv hnr hc; exact ih k hk
  | varCheckG _ _ _ hnr _ ih =>
    intro hc; obtain ⟨k, hk⟩ := DLECutFreeDeriv.varCheckG_inv hnr hc; exact ih k hk
  | hatFCheckG _ _ _ _ hnrF hnrG _ _ ihF ihG =>
    intro hc
    rcases DLECutFreeDeriv.hatFCheckG_inv hnrF hnrG hc with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ihF k hk
    · exact ihG k hk
  | opFL _ _ _ ih =>
    exact fun hc ↦ ih (DLEDeriv.cut_elimination.mp hc.toDLEDeriv.opFL_inv)
  | opGR _ _ _ ih =>
    exact fun hc ↦ ih (DLEDeriv.cut_elimination.mp hc.toDLEDeriv.opGR_inv)
  | opFR _ _ _ j hnr _ _ ihBot ihj =>
    intro hc
    rcases DLECutFreeDeriv.opFR_inv hnr hc with ⟨k, hk⟩ | hall
    · exact ihBot k hk
    · exact ihj (hall j)
  | opGL _ _ _ j hnr _ _ ihTop ihj =>
    intro hc
    rcases DLECutFreeDeriv.opGL_inv hnr hc with ⟨k, hk⟩ | hall
    · exact ihTop k hk
    · exact ihj (hall j)
  | opGLNe _ _ hne _ _ hnr _ ih =>
    intro hc; obtain ⟨k, hk⟩ := DLECutFreeDeriv.opGLNe_inv hne hnr hc; exact ih k hk
  | opFRNe _ _ hne _ _ hnr _ ih =>
    intro hc; obtain ⟨k, hk⟩ := DLECutFreeDeriv.opFRNe_inv hne hnr hc; exact ih k hk
  | topL _ ih => exact fun hc ↦ ih (DLEDeriv.cut_elimination.mp hc.toDLEDeriv.topL_inv)
  | supL1 _ _ ih => exact fun hc ↦ ih (DLEDeriv.cut_elimination.mp hc.toDLEDeriv.supL_inv1)
  | supL2 _ _ ih => exact fun hc ↦ ih (DLEDeriv.cut_elimination.mp hc.toDLEDeriv.supL_inv2)
  | infR1 _ _ ih => exact fun hc ↦ ih (DLEDeriv.cut_elimination.mp hc.toDLEDeriv.infR_inv1)
  | infR2 _ _ ih => exact fun hc ↦ ih (DLEDeriv.cut_elimination.mp hc.toDLEDeriv.infR_inv2)
  | botR _ ih => exact fun hc ↦ ih (DLEDeriv.cut_elimination.mp hc.toDLEDeriv.botR_inv)
  | infL hY _ _ _ _ _ _ ihφ ihψ ihA ihB ihC ihD =>
    intro hc
    rcases DLECutFreeDeriv.infL_inv hY hc with
      h1 | h2 | ⟨p, A, B, hp, hA | hB⟩ | ⟨q, C, D, hq, hC | hD⟩
    · exact ihφ h1
    · exact ihψ h2
    · exact ihA p A B hp hA
    · exact ihB p A B hp hB
    · exact ihC q C D hq hC
    · exact ihD q C D hq hD
  | supR hX _ _ _ _ _ _ ihφ ihψ ihA ihB ihC ihD =>
    intro hc
    rcases DLECutFreeDeriv.supR_inv hX hc with
      h1 | h2 | ⟨p, A, B, hp, hA | hB⟩ | ⟨q, C, D, hq, hC | hD⟩
    · exact ihφ h1
    · exact ihψ h2
    · exact ihA p A B hp hA
    · exact ihB p A B hp hB
    · exact ihC q C D hq hC
    · exact ihD q C D hq hD

/-- Proof-theoretic soundness of $\mathrm{D.LE}^r$ against $\mathrm{D.LE}$: no antisequent derivable
in $\mathrm{D.LE}^r$ is derivable in $\mathrm{D.LE}$. -/
theorem DLERefDeriv.not_dleDeriv {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} {S : Sequent L AtProp} (h : DLERefDeriv L S) :
    ¬ DLEDeriv L S :=
  fun hd ↦ h.not_dleCutFreeDeriv (DLEDeriv.cut_elimination.mp hd)

/-- Algebraic soundness of $\mathrm{D.LE}^r$: every antisequent $\Pi \nvdash \Sigma$ derivable in
$\mathrm{D.LE}^r$ is invalid in the class of complete $\mathcal{L}$-algebras. -/
theorem DLERefDeriv.not_valid {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} {S : Sequent L AtProp} (h : DLERefDeriv L S) :
    ¬ Sequent.Valid L S :=
  fun hv ↦ h.not_dleCutFreeDeriv (Sequent.valid_iff_dleCutFreeDeriv.mp hv)

/-- Disjointness of $\mathbf{L}_{\mathrm{LE}}$-derivability and $\mathrm{D.LE}^r$-refutability on
formula sequents. -/
theorem BasicLEDeriv.not_dleRefDeriv {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} {φ ψ : Formula L AtProp} (h : BasicLEDeriv L φ ψ) :
    ¬ DLERefDeriv L ⟨.fml .prec φ, .fml .succ ψ⟩ :=
  fun hr ↦ hr.not_dleDeriv h.toDLEDeriv

end Papers.arxiv_2605_24717
