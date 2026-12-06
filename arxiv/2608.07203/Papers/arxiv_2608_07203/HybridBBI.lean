module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Sansoni, Ranald Clouston,
   "Embedding Modal Logics into Logics of Bunched Implications", arXiv:2608.07203 (v1),
   https://arxiv.org/abs/2608.07203. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07203.HybridExtension
public import Papers.arxiv_2608_07203.BBICompleteness

/-!
# Axiomatic Hybrid BBI (`HyBBI`), Soundness, and BBI Lifting

This module formalizes the axiomatic system for Hybrid BBI (**HyBBI**) from Appendix A.2 of
Daniele Sansoni and Ranald Clouston, "Embedding Modal Logics into Logics of Bunched Implications"
(`arXiv:2608.07203v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `HyBBIExtDerives`, `HyBBIDerives`: axiomatic Hilbert system for `HyBBI + Ax` with the distinct
  nominal side condition $k \neq k'$ in the substructural paste rules `sr1` (`Paste *`) and `sr2`
  (`Paste -⊛`).
- `HyBBIExtDerives.validInModel`, `HyBBIExtDerives.validOnFrame`: soundness with respect to hybrid
  relational resource models and frames.
- `HyBBIExtDerives.of_propTaut`, `HyBBIExtDerives.of_bbiFormula`, `HyBBIExtDerives.of_bbiValid`:
  lifting classical propositional tautologies and base `BBIDerives` theorems directly into
  `HyBBIExtDerives`.
- `HyBBIRawDerives`, `not_hyBBIRawDerives_sound`: the verbatim Appendix A.2 rules omitting
  $k \neq k'$ in `sr1`/`sr2`, together with explicit unsoundness counterexamples refuted on a
  2-element XOR resource frame (`Bool`).

## Source correspondence

- `main_archive_version.tex` (Appendix A.2, Definition "Axiomatic System for Hybrid BBI",
  L1350–1382): `HyBBIExtDerives`, `HyBBIDerives`, and `HyBBIRawDerives`.

## Formalization Notes

1. Appendix A.2 Definition "Axiomatic System for Hybrid BBI" (`main_archive_version.tex`
   L1373–1375) omits the distinctness side condition $k \neq k'$ in `SR1` (`Paste *`) and `SR2`
   (`Paste -⊛`); setting $k = k' = 1$ in `HyBBIRawDerives` derives both $\neg @_0(p_0 * \neg p_0)$
   and $\neg @_0(p_0 \mathrel{-\!\!\circledast} \neg p_0)$, which are falsified on `twoElemXorFrame`
   (`not_hyBBIRawDerives_sound`).
2. `main_archive_version.tex` L1368 cites "R1-R5 of $\mathbf{S4}_{\mathcal{H}(@)}$", whereas
   `R3` of `HyS4` (`L1332`) is modal `Generalization-□` ($\Box$ is absent in `HyBBI`); the
   intended rules are `R1`, `R2`, `R4`, and `R5` alongside **BBI**'s `wand1`, `wand2`, and
   `sep_mono`.
-/

public section

namespace Papers.arxiv_2608_07203

universe u v w

section HybridBBICalculus

/-- Repaired axiomatic system for Hybrid BBI (`HyBBI + Ax`) over propositional variables `K`
and nominals `N`, enforcing the distinctness condition $k \neq k'$ in rules `sr1` (`Paste *`) and
`sr2` (`Paste -⊛`) required for soundness. -/
inductive HyBBIExtDerives {K : Type u} {N : Type v} (Ax : Set (HyBBIFormula K N)) :
    HyBBIFormula K N → Prop
  /-- Classical propositional axiom schema. -/
  | cpc {φ : HyBBIFormula K N} :
      ClassicalAxiom .top .bot .neg .and .or φ → HyBBIExtDerives Ax φ
  /-- Extra axiom membership $\varphi \in Ax$. -/
  | ax_mem {φ : HyBBIFormula K N} : φ ∈ Ax → HyBBIExtDerives Ax φ
  /-- BBI identity left: $\varphi \to (I * \varphi)$. -/
  | b1 (φ : HyBBIFormula K N) : HyBBIExtDerives Ax (φ.imp (.sepConj .unitI φ))
  /-- BBI identity right: $(I * \varphi) \to \varphi$. -/
  | b2 (φ : HyBBIFormula K N) : HyBBIExtDerives Ax ((HyBBIFormula.sepConj .unitI φ).imp φ)
  /-- BBI commutativity: $(\varphi * \psi) \to (\psi * \varphi)$. -/
  | b3 (φ ψ : HyBBIFormula K N) : HyBBIExtDerives Ax ((φ.sepConj ψ).imp (ψ.sepConj φ))
  /-- BBI associativity: $(\varphi * (\psi * \chi)) \to ((\varphi * \psi) * \chi)$. -/
  | b4 (φ ψ χ : HyBBIFormula K N) :
      HyBBIExtDerives Ax ((φ.sepConj (ψ.sepConj χ)).imp ((φ.sepConj ψ).sepConj χ))
  /-- Axiom 1: $@_i(\alpha \to \beta) \to (@_i\alpha \to @_i\beta)$. -/
  | axAtK (i : N) (α β : HyBBIFormula K N) :
      HyBBIExtDerives Ax ((HyBBIFormula.at i (α.imp β)).imp
        ((HyBBIFormula.at i α).imp (.at i β)))
  /-- Axiom 2: $@_i\alpha \leftrightarrow \neg @_i\neg\alpha$. -/
  | axAtNeg (i : N) (α : HyBBIFormula K N) :
      HyBBIExtDerives Ax (HyBBIFormula.iff (.at i α) (HyBBIFormula.at i α.neg).neg)
  /-- Axiom 3: $i \to (\alpha \to @_i \alpha)$. -/
  | axNomImp (i : N) (α : HyBBIFormula K N) :
      HyBBIExtDerives Ax ((HyBBIFormula.nom i).imp (α.imp (.at i α)))
  /-- Axiom 4: $@_i i$. -/
  | axAtSelf (i : N) : HyBBIExtDerives Ax (.at i (.nom i))
  /-- Axiom 5: $@_i k \to @_k i$. -/
  | axAtSymm (i k : N) :
      HyBBIExtDerives Ax ((HyBBIFormula.at i (.nom k)).imp (.at k (.nom i)))
  /-- Axiom 6: $(@_i k \land @_k \alpha) \to @_i \alpha$. -/
  | axAtTrans (i k : N) (α : HyBBIFormula K N) :
      HyBBIExtDerives Ax (((HyBBIFormula.at i (.nom k)).and (.at k α)).imp (.at i α))
  /-- Axiom 7: $@_i @_j \alpha \leftrightarrow @_j \alpha$. -/
  | axAtIdemp (i j : N) (α : HyBBIFormula K N) :
      HyBBIExtDerives Ax (HyBBIFormula.iff (.at i (.at j α)) (.at j α))
  /-- Axiom 8: $(@_i (k * k') \land @_k \alpha \land @_{k'} \beta) \to @_i(\alpha * \beta)$. -/
  | axPasteSep (i k k' : N) (α β : HyBBIFormula K N) :
      HyBBIExtDerives Ax
        ((((HyBBIFormula.at i ((HyBBIFormula.nom k).sepConj (.nom k'))).and
            (.at k α)).and (.at k' β)).imp
          (.at i (α.sepConj β)))
  /-- Axiom 9:
  $(@_i (k \mathrel{-\!\!\circledast} k') \land @_k \alpha \land @_{k'} \beta) \to
  @_i(\alpha \mathrel{-\!\!\circledast} \beta)$. -/
  | axPasteSept (i k k' : N) (α β : HyBBIFormula K N) :
      HyBBIExtDerives Ax
        ((((HyBBIFormula.at i ((HyBBIFormula.nom k).septraction (.nom k'))).and
            (.at k α)).and (.at k' β)).imp
          (.at i (α.septraction β)))
  /-- Modus ponens (R1). -/
  | mp {φ ψ : HyBBIFormula K N} :
      HyBBIExtDerives Ax (φ.imp ψ) → HyBBIExtDerives Ax φ → HyBBIExtDerives Ax ψ
  /-- Magic wand residuation forward. -/
  | wand1 {α β γ : HyBBIFormula K N} :
      HyBBIExtDerives Ax (α.imp (β.magicWand γ)) → HyBBIExtDerives Ax ((α.sepConj β).imp γ)
  /-- Magic wand residuation backward. -/
  | wand2 {α β γ : HyBBIFormula K N} :
      HyBBIExtDerives Ax ((α.sepConj β).imp γ) → HyBBIExtDerives Ax (α.imp (β.magicWand γ))
  /-- Monotonicity of separating conjunction. -/
  | sep_mono {α β γ δ : HyBBIFormula K N} :
      HyBBIExtDerives Ax (α.imp γ) → HyBBIExtDerives Ax (β.imp δ) →
        HyBBIExtDerives Ax ((α.sepConj β).imp (γ.sepConj δ))
  /-- Uniform nominal substitution (R2). -/
  | subst (σ : N → N) {α : HyBBIFormula K N} :
      HyBBIExtDerives Ax α → HyBBIExtDerives Ax (α.subst σ)
  /-- Satisfaction generalization $@_i \alpha$ (R4). -/
  | genAt (i : N) {α : HyBBIFormula K N} :
      HyBBIExtDerives Ax α → HyBBIExtDerives Ax (.at i α)
  /-- Name rule (R5). -/
  | name {i : N} {α : HyBBIFormula K N} :
      ¬ α.OccursNom i → HyBBIExtDerives Ax (.at i α) → HyBBIExtDerives Ax α
  /-- Substructural rule SR1 (`Paste *`): `k ≠ k'` and `k, k'` are fresh for `α, β, γ, i`. -/
  | sr1 {i k k' : N} {α β γ : HyBBIFormula K N} :
      k ≠ k' →
      ¬ α.OccursNom k → ¬ β.OccursNom k → ¬ γ.OccursNom k → k ≠ i →
      ¬ α.OccursNom k' → ¬ β.OccursNom k' → ¬ γ.OccursNom k' → k' ≠ i →
      HyBBIExtDerives Ax
        ((((HyBBIFormula.at i ((HyBBIFormula.nom k).sepConj (.nom k'))).and
            (.at k α)).and (.at k' β)).imp γ) →
      HyBBIExtDerives Ax ((HyBBIFormula.at i (α.sepConj β)).imp γ)
  /-- Substructural rule SR2 (`Paste -⊛`): `k ≠ k'` and `k, k'` are fresh for `α, β, γ, i`. -/
  | sr2 {i k k' : N} {α β γ : HyBBIFormula K N} :
      k ≠ k' →
      ¬ α.OccursNom k → ¬ β.OccursNom k → ¬ γ.OccursNom k → k ≠ i →
      ¬ α.OccursNom k' → ¬ β.OccursNom k' → ¬ γ.OccursNom k' → k' ≠ i →
      HyBBIExtDerives Ax
        ((((HyBBIFormula.at i ((HyBBIFormula.nom k).septraction (.nom k'))).and
            (.at k α)).and (.at k' β)).imp γ) →
      HyBBIExtDerives Ax ((HyBBIFormula.at i (α.septraction β)).imp γ)

/-- Base axiomatic Hybrid BBI ($\mathbf{HyBBI}$). -/
@[nolint defsWithUnderscore]
abbrev HyBBIDerives {K : Type u} {N : Type v} (φ : HyBBIFormula K N) : Prop :=
  HyBBIExtDerives (∅ : Set (HyBBIFormula K N)) φ

namespace HyBBIExtDerives

variable {K : Type u} {N : Type v} {Ax Ax₁ Ax₂ : Set (HyBBIFormula K N)}

/-- Monotonicity of `HyBBIExtDerives` under axiom-set inclusion. -/
theorem mono (hsub : Ax₁ ⊆ Ax₂) {φ : HyBBIFormula K N} (h : HyBBIExtDerives Ax₁ φ) :
    HyBBIExtDerives Ax₂ φ := by
  induction h with
  | cpc hc => exact .cpc hc
  | ax_mem hm => exact .ax_mem (hsub hm)
  | b1 a => exact .b1 a
  | b2 a => exact .b2 a
  | b3 a b => exact .b3 a b
  | b4 a b c => exact .b4 a b c
  | axAtK i a b => exact .axAtK i a b
  | axAtNeg i a => exact .axAtNeg i a
  | axNomImp i a => exact .axNomImp i a
  | axAtSelf i => exact .axAtSelf i
  | axAtSymm i k => exact .axAtSymm i k
  | axAtTrans i k a => exact .axAtTrans i k a
  | axAtIdemp i j a => exact .axAtIdemp i j a
  | axPasteSep i k k' a b => exact .axPasteSep i k k' a b
  | axPasteSept i k k' a b => exact .axPasteSept i k k' a b
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | wand1 _ ih => exact .wand1 ih
  | wand2 _ ih => exact .wand2 ih
  | sep_mono _ _ ih1 ih2 => exact .sep_mono ih1 ih2
  | subst σ _ ih => exact .subst σ ih
  | genAt i _ ih => exact .genAt i ih
  | name hn _ ih => exact .name hn ih
  | sr1 hne ha hb hc hi ha' hb' hc' hi' _ ih =>
    exact .sr1 hne ha hb hc hi ha' hb' hc' hi' ih
  | sr2 hne ha hb hc hi ha' hb' hc' hi' _ ih =>
    exact .sr2 hne ha hb hc hi ha' hb' hc' hi' ih

/-- Embedding of `CPCProof` derivations into `HyBBIExtDerives Ax`. -/
theorem of_cpc {φ : HyBBIFormula K N}
    (h : CPCProof .top .bot .neg .and .or φ) : HyBBIExtDerives Ax φ := by
  induction h with
  | ax ha => exact .cpc ha
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

/-- Structural embedding of a `HyBBIFormula` as a `PropForm (HyBBIFormula K N)`. -/
@[expose, nolint defsWithUnderscore]
def toPropForm : HyBBIFormula K N → PropForm (HyBBIFormula K N)
  | .top => .top
  | .bot => .bot
  | .neg φ => (toPropForm φ).neg
  | .and φ ψ => (toPropForm φ).and (toPropForm ψ)
  | .or φ ψ => (toPropForm φ).or (toPropForm ψ)
  | φ => .var φ

@[simp] lemma eval_toPropForm_top (v : HyBBIFormula K N → Bool) :
    (toPropForm (.top : HyBBIFormula K N)).eval v = true := rfl
@[simp] lemma eval_toPropForm_bot (v : HyBBIFormula K N → Bool) :
    (toPropForm (.bot : HyBBIFormula K N)).eval v = false := rfl
@[simp] lemma eval_toPropForm_neg (v : HyBBIFormula K N → Bool) (φ : HyBBIFormula K N) :
    (toPropForm φ.neg).eval v = !(toPropForm φ).eval v := by simp [toPropForm]
@[simp] lemma eval_toPropForm_and (v : HyBBIFormula K N → Bool) (φ ψ : HyBBIFormula K N) :
    (toPropForm (φ.and ψ)).eval v = ((toPropForm φ).eval v && (toPropForm ψ).eval v) := by
  simp [toPropForm]
@[simp] lemma eval_toPropForm_or (v : HyBBIFormula K N → Bool) (φ ψ : HyBBIFormula K N) :
    (toPropForm (φ.or ψ)).eval v = ((toPropForm φ).eval v || (toPropForm ψ).eval v) := by
  simp [toPropForm]
@[simp] lemma eval_toPropForm_imp (v : HyBBIFormula K N → Bool) (φ ψ : HyBBIFormula K N) :
    (toPropForm (φ.imp ψ)).eval v = (!(toPropForm φ).eval v || (toPropForm ψ).eval v) := by
  simp [toPropForm, HyBBIFormula.imp_def]
@[simp] lemma eval_toPropForm_iff (v : HyBBIFormula K N → Bool) (φ ψ : HyBBIFormula K N) :
    (toPropForm (φ.iff ψ)).eval v =
      ((!(toPropForm φ).eval v || (toPropForm ψ).eval v) &&
        (!(toPropForm ψ).eval v || (toPropForm φ).eval v)) := by
  simp [toPropForm, HyBBIFormula.iff_def, HyBBIFormula.imp_def]
@[simp] lemma eval_toPropForm_var (v : HyBBIFormula K N → Bool) (k : K) :
    (toPropForm (HyBBIFormula.var k)).eval v = v (.var k) := rfl
@[simp] lemma eval_toPropForm_nom (v : HyBBIFormula K N → Bool) (i : N) :
    (toPropForm (HyBBIFormula.nom i)).eval v = v (.nom i) := rfl
@[simp] lemma eval_toPropForm_unitI (v : HyBBIFormula K N → Bool) :
    (toPropForm (.unitI : HyBBIFormula K N)).eval v = v .unitI := rfl
@[simp] lemma eval_toPropForm_sepConj (v : HyBBIFormula K N → Bool) (φ ψ : HyBBIFormula K N) :
    (toPropForm (φ.sepConj ψ)).eval v = v (φ.sepConj ψ) := rfl
@[simp] lemma eval_toPropForm_magicWand (v : HyBBIFormula K N → Bool) (φ ψ : HyBBIFormula K N) :
    (toPropForm (φ.magicWand ψ)).eval v = v (φ.magicWand ψ) := rfl
@[simp] lemma eval_toPropForm_septraction (v : HyBBIFormula K N → Bool) (φ ψ : HyBBIFormula K N) :
    (toPropForm (φ.septraction ψ)).eval v = !(v (φ.magicWand ψ.neg)) := by
  simp [toPropForm, HyBBIFormula.septraction_def]
@[simp] lemma eval_toPropForm_at (v : HyBBIFormula K N → Bool) (i : N) (φ : HyBBIFormula K N) :
    (toPropForm (HyBBIFormula.at i φ)).eval v = v (.at i φ) := rfl

/-- Propositional equivalence between `φ` and its `toPropForm` embedding in `CPCProof`. -/
theorem equiv_embed_toPropForm (φ : HyBBIFormula K N) :
    CPCProof (.top : HyBBIFormula K N) .bot .neg .and .or
      (HyBBIFormula.and (HyBBIFormula.or (HyBBIFormula.neg φ)
          (CPCProof.embedPropForm .bot .neg .or (toPropForm φ)))
        (HyBBIFormula.or
          (HyBBIFormula.neg (CPCProof.embedPropForm .bot .neg .or (toPropForm φ))) φ)) := by
  induction φ with
  | var _ | nom _ | bot | unitI | sepConj _ _ | magicWand _ _ | «at» _ _ =>
    exact CPCProof.iff_refl _
  | top => exact CPCProof.top_equiv_propForm
  | neg φ ih =>
    have h1 := CPCProof.neg_cong ih
    have h2 : CPCProof (.top : HyBBIFormula K N) .bot .neg .and .or _ :=
      CPCProof.neg_equiv_propForm (CPCProof.embedPropForm .bot .neg .or (toPropForm φ))
    have heq : CPCProof.embedPropForm .bot .neg .or (toPropForm φ.neg) =
        CPCProof.embedPropForm .bot .neg .or
          (.neg (.var (CPCProof.embedPropForm .bot .neg .or (toPropForm φ)))) := by
      simp [toPropForm, PropForm.neg_def]
    rw [heq]
    exact CPCProof.iff_trans h1 h2
  | and φ ψ ihφ ihψ =>
    have h1 := CPCProof.and_cong ihφ ihψ
    have h2 : CPCProof (.top : HyBBIFormula K N) .bot .neg .and .or _ :=
      CPCProof.and_equiv_propForm
        (CPCProof.embedPropForm .bot .neg .or (toPropForm φ))
        (CPCProof.embedPropForm .bot .neg .or (toPropForm ψ))
    have heq : CPCProof.embedPropForm .bot .neg .or (toPropForm (φ.and ψ)) =
        CPCProof.embedPropForm .bot .neg .or
          ((PropForm.var (CPCProof.embedPropForm .bot .neg .or (toPropForm φ))).and
            (.var (CPCProof.embedPropForm .bot .neg .or (toPropForm ψ)))) := by
      simp [toPropForm, PropForm.and_def]
    rw [heq]
    exact CPCProof.iff_trans h1 h2
  | or φ ψ ihφ ihψ =>
    have h1 := CPCProof.or_cong ihφ ihψ
    have h2 : CPCProof (.top : HyBBIFormula K N) .bot .neg .and .or _ :=
      CPCProof.or_equiv_propForm
        (CPCProof.embedPropForm .bot .neg .or (toPropForm φ))
        (CPCProof.embedPropForm .bot .neg .or (toPropForm ψ))
    have heq : CPCProof.embedPropForm .bot .neg .or (toPropForm (φ.or ψ)) =
        CPCProof.embedPropForm .bot .neg .or
          ((PropForm.var (CPCProof.embedPropForm .bot .neg .or (toPropForm φ))).or
            (.var (CPCProof.embedPropForm .bot .neg .or (toPropForm ψ)))) := by
      simp [toPropForm, PropForm.or_def]
    rw [heq]
    exact CPCProof.iff_trans h1 h2

/-- Any hybrid BBI formula whose propositional skeleton `toPropForm φ` is a Boolean tautology is
derivable in `HyBBIExtDerives Ax`. -/
theorem of_propTaut {φ : HyBBIFormula K N}
    (hp : ∀ v : HyBBIFormula K N → Bool, (toPropForm φ).eval v = true) :
    HyBBIExtDerives Ax φ :=
  of_cpc (CPCProof.of_propForm_equiv (equiv_embed_toPropForm φ) (fun v _ ↦ hp v))

/-- Transitivity of implication in `HyBBIExtDerives Ax`. -/
theorem imp_trans {φ ψ χ : HyBBIFormula K N}
    (h1 : HyBBIExtDerives Ax (φ.imp ψ)) (h2 : HyBBIExtDerives Ax (ψ.imp χ)) :
    HyBBIExtDerives Ax (φ.imp χ) := by
  have step : HyBBIExtDerives Ax ((φ.imp ψ).imp ((ψ.imp χ).imp (φ.imp χ))) :=
    of_propTaut (fun v ↦ by
      simp only [eval_toPropForm_imp]
      cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;>
        cases (toPropForm χ).eval v <;> rfl)
  exact .mp (.mp step h1) h2

/-- Reflexivity of implication in `HyBBIExtDerives Ax`. -/
theorem id (φ : HyBBIFormula K N) : HyBBIExtDerives Ax (φ.imp φ) :=
  of_propTaut (fun v ↦ by simp only [eval_toPropForm_imp]; cases (toPropForm φ).eval v <;> rfl)

/-- Derivation of $\top$ in `HyBBIExtDerives Ax`. -/
theorem top_intro : HyBBIExtDerives Ax (.top : HyBBIFormula K N) :=
  .cpc .top_intro

/-- Introduction rule for `HyBBIFormula.iff` from both implications in `HyBBIExtDerives Ax`. -/
theorem iff_intro {φ ψ : HyBBIFormula K N}
    (h1 : HyBBIExtDerives Ax (φ.imp ψ)) (h2 : HyBBIExtDerives Ax (ψ.imp φ)) :
    HyBBIExtDerives Ax (φ.iff ψ) := by
  have step : HyBBIExtDerives Ax ((φ.imp ψ).imp ((ψ.imp φ).imp (φ.iff ψ))) :=
    of_propTaut (fun v ↦ by
      simp only [eval_toPropForm_imp, eval_toPropForm_iff]
      cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;> rfl)
  exact .mp (.mp step h1) h2

/-- Left implication extraction from `φ.iff ψ` in `HyBBIExtDerives Ax`. -/
theorem iff_left {φ ψ : HyBBIFormula K N} (h : HyBBIExtDerives Ax (φ.iff ψ)) :
    HyBBIExtDerives Ax (φ.imp ψ) :=
  .mp (.cpc (.and_left _ _)) h

/-- Right implication extraction from `φ.iff ψ` in `HyBBIExtDerives Ax`. -/
theorem iff_right {φ ψ : HyBBIFormula K N} (h : HyBBIExtDerives Ax (φ.iff ψ)) :
    HyBBIExtDerives Ax (ψ.imp φ) :=
  .mp (.cpc (.and_right _ _)) h

/-- Modus ponens from `φ.iff ψ` in `HyBBIExtDerives Ax`. -/
theorem iff_mp {φ ψ : HyBBIFormula K N}
    (h : HyBBIExtDerives Ax (φ.iff ψ)) (hφ : HyBBIExtDerives Ax φ) :
    HyBBIExtDerives Ax ψ :=
  .mp (iff_left h) hφ

/-- Reverse modus ponens from `φ.iff ψ` in `HyBBIExtDerives Ax`. -/
theorem iff_mpr {φ ψ : HyBBIFormula K N}
    (h : HyBBIExtDerives Ax (φ.iff ψ)) (hψ : HyBBIExtDerives Ax ψ) :
    HyBBIExtDerives Ax φ :=
  .mp (iff_right h) hψ

/-- Biconditional symmetry in `HyBBIExtDerives Ax`. -/
theorem iff_symm {φ ψ : HyBBIFormula K N}
    (h : HyBBIExtDerives Ax (φ.iff ψ)) : HyBBIExtDerives Ax (ψ.iff φ) := by
  have step : HyBBIExtDerives Ax ((φ.iff ψ).imp (ψ.iff φ)) :=
    of_propTaut (fun v ↦ by
      simp only [eval_toPropForm_imp, eval_toPropForm_iff]
      cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;> rfl)
  exact .mp step h

/-- Biconditional transitivity in `HyBBIExtDerives Ax`. -/
theorem iff_trans {φ ψ χ : HyBBIFormula K N}
    (h1 : HyBBIExtDerives Ax (φ.iff ψ)) (h2 : HyBBIExtDerives Ax (ψ.iff χ)) :
    HyBBIExtDerives Ax (φ.iff χ) := by
  have step : HyBBIExtDerives Ax ((φ.iff ψ).imp ((ψ.iff χ).imp (φ.iff χ))) :=
    of_propTaut (fun v ↦ by
      simp only [eval_toPropForm_imp, eval_toPropForm_iff]
      cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;>
        cases (toPropForm χ).eval v <;> rfl)
  exact .mp (.mp step h1) h2

/-- Derive `@_i φ → @_i ψ` from a derivation of `φ → ψ`. -/
theorem at_imp (i : N) {φ ψ : HyBBIFormula K N} (h : HyBBIExtDerives Ax (φ.imp ψ)) :
    HyBBIExtDerives Ax ((HyBBIFormula.at i φ).imp (.at i ψ)) :=
  .mp (.axAtK i φ ψ) (.genAt i h)

/-- Homomorphic interpretation of a `BBIFormula (HyBBIFormula K N)` into `HyBBIFormula K N`. -/
@[expose, nolint defsWithUnderscore]
def evalBBI : BBIFormula (HyBBIFormula K N) → HyBBIFormula K N
  | .var φ => φ
  | .top => .top
  | .bot => .bot
  | .and φ ψ => (evalBBI φ).and (evalBBI ψ)
  | .or φ ψ => (evalBBI φ).or (evalBBI ψ)
  | .neg φ => (evalBBI φ).neg
  | .unitI => .unitI
  | .sepConj φ ψ => (evalBBI φ).sepConj (evalBBI ψ)
  | .magicWand φ ψ => (evalBBI φ).magicWand (evalBBI ψ)

@[simp] lemma evalBBI_imp (φ ψ : BBIFormula (HyBBIFormula K N)) :
    evalBBI (φ.imp ψ) = (evalBBI φ).imp (evalBBI ψ) := rfl

@[simp] lemma evalBBI_septraction (φ ψ : BBIFormula (HyBBIFormula K N)) :
    evalBBI (φ.septraction ψ) = (evalBBI φ).septraction (evalBBI ψ) := rfl

private theorem of_classicalAxiom_evalBBI {φ : BBIFormula (HyBBIFormula K N)}
    (hc : ClassicalAxiom .top .bot .neg .and .or φ) : HyBBIExtDerives Ax (evalBBI φ) := by
  cases hc with
  | k _ _ => exact .cpc (.k _ _)
  | s _ _ _ => exact .cpc (.s _ _ _)
  | dne _ => exact .cpc (.dne _)
  | top_intro => exact .cpc .top_intro
  | bot_elim _ => exact .cpc (.bot_elim _)
  | and_intro _ _ => exact .cpc (.and_intro _ _)
  | and_left _ _ => exact .cpc (.and_left _ _)
  | and_right _ _ => exact .cpc (.and_right _ _)
  | or_left _ _ => exact .cpc (.or_left _ _)
  | or_right _ _ => exact .cpc (.or_right _ _)
  | or_elim _ _ _ => exact .cpc (.or_elim _ _ _)
  | neg_imp _ => exact .cpc (.neg_imp _)
  | imp_neg _ => exact .cpc (.imp_neg _)

/-- Lifting any base `BBIDerives` theorem over `HyBBIFormula K N`-atoms into
`HyBBIExtDerives Ax`. -/
theorem of_bbiFormula {φ : BBIFormula (HyBBIFormula K N)} (h : BBIDerives φ) :
    HyBBIExtDerives Ax (evalBBI φ) := by
  induction h with
  | cpc hc => exact of_classicalAxiom_evalBBI hc
  | ax_mem hm => exact False.elim hm
  | b1 a => exact .b1 (evalBBI a)
  | b2 a => exact .b2 (evalBBI a)
  | b3 a b => exact .b3 (evalBBI a) (evalBBI b)
  | b4 a b c => exact .b4 (evalBBI a) (evalBBI b) (evalBBI c)
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | wand1 _ ih => exact .wand1 ih
  | wand2 _ ih => exact .wand2 ih
  | sep_mono _ _ ih1 ih2 => exact .sep_mono ih1 ih2

/-- Semantic lifting from universal `ResourceFrame` validity of a `BBIFormula (HyBBIFormula K N)`
into `HyBBIExtDerives Ax`. -/
theorem of_bbiValid {φ : BBIFormula (HyBBIFormula K N)}
    (hvalid : ∀ (M : Type (max u v)) (F : ResourceFrame M)
      (v : HyBBIFormula K N → Set M), φ.ValidInModel F v) :
    HyBBIExtDerives Ax (evalBBI φ) :=
  of_bbiFormula (bbi_complete_of_validInModel hvalid)

private lemma forces_update_two {K : Type u} {N : Type v} {M : Type w} [DecidableEq N]
    (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (k k' : N) (r₁ r₂ r : M)
    {φ : HyBBIFormula K N} (hk : ¬ φ.OccursNom k) (hk' : ¬ φ.OccursNom k') :
    φ.Forces F v (Function.update (Function.update ρ k r₁) k' r₂) r ↔ φ.Forces F v ρ r :=
  HyBBIFormula.forces_congr_nom F v fun m hm ↦ by
    simp [Function.update, show m ≠ k' from fun hEq ↦ hk' (hEq ▸ hm),
      show m ≠ k from fun hEq ↦ hk (hEq ▸ hm)]

private lemma validInModel_sr1 {M : Type w} (F : ResourceFrame M) (v : K → Set M)
    {i k k' : N} {α β γ : HyBBIFormula K N} (hne : k ≠ k')
    (ha : ¬ α.OccursNom k) (hb : ¬ β.OccursNom k) (hc : ¬ γ.OccursNom k) (hi : k ≠ i)
    (ha' : ¬ α.OccursNom k') (hb' : ¬ β.OccursNom k') (hc' : ¬ γ.OccursNom k') (hi' : k' ≠ i)
    (ih : ∀ ρ : N → M,
      ((((HyBBIFormula.at i ((HyBBIFormula.nom k).sepConj (.nom k'))).and (.at k α)).and
        (.at k' β)).imp γ).ValidInModel F v ρ) :
    ∀ ρ : N → M, ((HyBBIFormula.at i (α.sepConj β)).imp γ).ValidInModel F v ρ := by
  classical
  intro ρ r
  simp only [HyBBIFormula.forces_imp, HyBBIFormula.forces_at, HyBBIFormula.forces_sepConj]
  rintro ⟨r₁, r₂, hrel, hα, hβ⟩
  let ρ' : N → M := Function.update (Function.update ρ k r₁) k' r₂
  have hρ'i : ρ' i = ρ i := by simp [ρ', hi.symm, hi'.symm]
  have hρ'k : ρ' k = r₁ := by simp [ρ', hne]
  have hρ'k' : ρ' k' = r₂ := by simp [ρ']
  have hα' : α.Forces F v ρ' r₁ := (forces_update_two F v ρ k k' r₁ r₂ r₁ ha ha').mpr hα
  have hβ' : β.Forces F v ρ' r₂ := (forces_update_two F v ρ k k' r₁ r₂ r₂ hb hb').mpr hβ
  have hsat := ih ρ' r
  simp only [HyBBIFormula.forces_imp, HyBBIFormula.forces_and, HyBBIFormula.forces_at,
    HyBBIFormula.forces_sepConj, HyBBIFormula.forces_nom] at hsat
  have hγ' : γ.Forces F v ρ' r := hsat ⟨⟨⟨r₁, r₂, by simpa [hρ'i] using hrel,
    hρ'k, hρ'k'⟩, by simpa [hρ'k] using hα'⟩, by simpa [hρ'k'] using hβ'⟩
  exact (forces_update_two F v ρ k k' r₁ r₂ r hc hc').mp hγ'

private lemma validInModel_sr2 {M : Type w} (F : ResourceFrame M) (v : K → Set M)
    {i k k' : N} {α β γ : HyBBIFormula K N} (hne : k ≠ k')
    (ha : ¬ α.OccursNom k) (hb : ¬ β.OccursNom k) (hc : ¬ γ.OccursNom k) (hi : k ≠ i)
    (ha' : ¬ α.OccursNom k') (hb' : ¬ β.OccursNom k') (hc' : ¬ γ.OccursNom k') (hi' : k' ≠ i)
    (ih : ∀ ρ : N → M,
      ((((HyBBIFormula.at i ((HyBBIFormula.nom k).septraction (.nom k'))).and (.at k α)).and
        (.at k' β)).imp γ).ValidInModel F v ρ) :
    ∀ ρ : N → M, ((HyBBIFormula.at i (α.septraction β)).imp γ).ValidInModel F v ρ := by
  classical
  intro ρ r
  simp only [HyBBIFormula.forces_imp, HyBBIFormula.forces_at, HyBBIFormula.forces_septraction]
  rintro ⟨r₁, r₂, hrel, hα, hβ⟩
  let ρ' : N → M := Function.update (Function.update ρ k r₁) k' r₂
  have hρ'i : ρ' i = ρ i := by simp [ρ', hi.symm, hi'.symm]
  have hρ'k : ρ' k = r₁ := by simp [ρ', hne]
  have hρ'k' : ρ' k' = r₂ := by simp [ρ']
  have hα' : α.Forces F v ρ' r₁ := (forces_update_two F v ρ k k' r₁ r₂ r₁ ha ha').mpr hα
  have hβ' : β.Forces F v ρ' r₂ := (forces_update_two F v ρ k k' r₁ r₂ r₂ hb hb').mpr hβ
  have hsat := ih ρ' r
  simp only [HyBBIFormula.forces_imp, HyBBIFormula.forces_and, HyBBIFormula.forces_at,
    HyBBIFormula.forces_septraction, HyBBIFormula.forces_nom] at hsat
  have hγ' : γ.Forces F v ρ' r := hsat ⟨⟨⟨r₁, r₂, by simpa [hρ'i] using hrel,
    hρ'k, hρ'k'⟩, by simpa [hρ'k] using hα'⟩, by simpa [hρ'k'] using hβ'⟩
  exact (forces_update_two F v ρ k k' r₁ r₂ r hc hc').mp hγ'

/-- Soundness of `HyBBIExtDerives Ax` with respect to hybrid resource models validating `Ax`
under every nominal assignment. -/
theorem validInModel {M : Type w} (F : ResourceFrame M) (v : K → Set M)
    (hAx : ∀ α ∈ Ax, ∀ ρ : N → M, α.ValidInModel F v ρ) {φ : HyBBIFormula K N}
    (h : HyBBIExtDerives Ax φ) : ∀ ρ : N → M, φ.ValidInModel F v ρ := by
  classical
  induction h with
  | cpc hc =>
    intro ρ r
    cases hc <;> simp <;> tauto
  | ax_mem hm => exact hAx _ hm
  | b1 φ =>
    intro ρ r
    simp only [HyBBIFormula.forces_imp, HyBBIFormula.forces_sepConj, HyBBIFormula.forces_unitI]
    exact fun hφ ↦ ⟨F.e, r, (F.identity r r).mpr rfl, rfl, hφ⟩
  | b2 φ =>
    intro ρ r
    simp only [HyBBIFormula.forces_imp, HyBBIFormula.forces_sepConj, HyBBIFormula.forces_unitI]
    rintro ⟨_, r₂, hrel, rfl, hφ⟩
    rwa [← (F.identity r₂ r).mp hrel]
  | b3 φ ψ =>
    intro ρ r
    simp only [HyBBIFormula.forces_imp, HyBBIFormula.forces_sepConj]
    rintro ⟨r₁, r₂, hrel, h1, h2⟩
    exact ⟨r₂, r₁, (F.commutativity r₁ r₂ r).mp hrel, h2, h1⟩
  | b4 φ ψ χ =>
    intro ρ r
    simp only [HyBBIFormula.forces_imp, HyBBIFormula.forces_sepConj]
    rintro ⟨r₁, r', h1, hφ, ⟨r₂, r₃, h23, hψ, hχ⟩⟩
    obtain ⟨r'', h₁₂, h''₃⟩ := F.associativity r₁ r₂ r₃ r ⟨r', h23, h1⟩
    exact ⟨r'', r₃, h''₃, ⟨r₁, r₂, h₁₂, hφ, hψ⟩, hχ⟩
  | axAtK i α β =>
    intro ρ r
    simp only [HyBBIFormula.forces_imp, HyBBIFormula.forces_at]
    exact fun h1 h2 ↦ h1 h2
  | axAtNeg i α =>
    intro ρ r
    simp only [HyBBIFormula.forces_iff, HyBBIFormula.forces_at,
      HyBBIFormula.forces_neg, Classical.not_not]
  | axNomImp i α =>
    intro ρ r
    simp only [HyBBIFormula.forces_imp, HyBBIFormula.forces_nom, HyBBIFormula.forces_at]
    rintro rfl hα
    exact hα
  | axAtSelf i =>
    intro ρ r
    simp only [HyBBIFormula.forces_at, HyBBIFormula.forces_nom]
  | axAtSymm i k =>
    intro ρ r
    simp only [HyBBIFormula.forces_imp, HyBBIFormula.forces_at, HyBBIFormula.forces_nom]
    exact Eq.symm
  | axAtTrans i k α =>
    intro ρ r
    simp only [HyBBIFormula.forces_imp, HyBBIFormula.forces_and, HyBBIFormula.forces_at,
      HyBBIFormula.forces_nom]
    rintro ⟨hk, hα⟩
    rwa [← hk]
  | axAtIdemp i j α =>
    intro ρ r
    simp only [HyBBIFormula.forces_iff, HyBBIFormula.forces_at]
  | axPasteSep i k k' α β =>
    intro ρ r
    simp only [HyBBIFormula.forces_imp, HyBBIFormula.forces_and, HyBBIFormula.forces_at,
      HyBBIFormula.forces_sepConj, HyBBIFormula.forces_nom]
    rintro ⟨⟨⟨r₁, r₂, hrel, rfl, rfl⟩, hα⟩, hβ⟩
    exact ⟨ρ k, ρ k', hrel, hα, hβ⟩
  | axPasteSept i k k' α β =>
    intro ρ r
    simp only [HyBBIFormula.forces_imp, HyBBIFormula.forces_and, HyBBIFormula.forces_at,
      HyBBIFormula.forces_septraction, HyBBIFormula.forces_nom]
    rintro ⟨⟨⟨r₁, r₂, hrel, rfl, rfl⟩, hα⟩, hβ⟩
    exact ⟨ρ k, ρ k', hrel, hα, hβ⟩
  | mp _ _ ih1 ih2 =>
    intro ρ r
    exact (HyBBIFormula.forces_imp ..).mp (ih1 ρ r) (ih2 ρ r)
  | wand1 _ ih =>
    intro ρ r
    simp only [HyBBIFormula.forces_imp, HyBBIFormula.forces_sepConj]
    rintro ⟨r₁, r₂, hrel, hα, hβ⟩
    exact (HyBBIFormula.forces_magicWand ..).mp
      ((HyBBIFormula.forces_imp ..).mp (ih ρ r₁) hα) r₂ r hrel hβ
  | wand2 _ ih =>
    intro ρ r
    simp only [HyBBIFormula.forces_imp, HyBBIFormula.forces_magicWand]
    intro hα r₂ r₃ hrel hβ
    exact (HyBBIFormula.forces_imp ..).mp (ih ρ r₃) ⟨r, r₂, hrel, hα, hβ⟩
  | sep_mono _ _ ih1 ih2 =>
    intro ρ r
    simp only [HyBBIFormula.forces_imp, HyBBIFormula.forces_sepConj]
    rintro ⟨r₁, r₂, hrel, hα, hβ⟩
    exact ⟨r₁, r₂, hrel, (HyBBIFormula.forces_imp ..).mp (ih1 ρ r₁) hα,
      (HyBBIFormula.forces_imp ..).mp (ih2 ρ r₂) hβ⟩
  | subst σ _ ih =>
    intro ρ r
    rw [HyBBIFormula.forces_subst]
    exact ih (ρ ∘ σ) r
  | genAt i _ ih =>
    intro ρ r
    exact ih ρ (ρ i)
  | @name i α hn _ ih =>
    intro ρ r
    have hfor := ih (Function.update ρ i r) r
    simp only [HyBBIFormula.forces_at, Function.update_self] at hfor
    exact (HyBBIFormula.forces_congr_nom F v fun j hj ↦ by
      simp [Function.update, show j ≠ i from fun hEq ↦ hn (hEq ▸ hj)]).mp hfor
  | sr1 hne ha hb hc hi ha' hb' hc' hi' _ ih =>
    exact validInModel_sr1 F v hne ha hb hc hi ha' hb' hc' hi' ih
  | sr2 hne ha hb hc hi ha' hb' hc' hi' _ ih =>
    exact validInModel_sr2 F v hne ha hb hc hi ha' hb' hc' hi' ih

/-- Soundness of base `HyBBIDerives` on every relational resource frame. -/
theorem validOnFrame {M : Type w} (F : ResourceFrame M) {φ : HyBBIFormula K N}
    (h : HyBBIDerives φ) : φ.ValidOnFrame F :=
  fun v ρ r ↦ validInModel F v (fun _ hm ↦ False.elim hm) h ρ r

end HyBBIExtDerives

end HybridBBICalculus

section RawHyBBISoundnessCounterexamples

/-- Unconstrained Hilbert rules for Hybrid BBI omitting the distinctness side condition $k \neq k'$
in `sr1` (`Paste *`) and `sr2` (`Paste -⊛`). -/
inductive HyBBIRawDerives {K : Type u} {N : Type v} (Ax : Set (HyBBIFormula K N)) :
    HyBBIFormula K N → Prop
  /-- Classical propositional axiom schema. -/
  | cpc {φ : HyBBIFormula K N} :
      ClassicalAxiom .top .bot .neg .and .or φ → HyBBIRawDerives Ax φ
  /-- Extra axiom membership. -/
  | ax_mem {φ : HyBBIFormula K N} : φ ∈ Ax → HyBBIRawDerives Ax φ
  /-- BBI identity left. -/
  | b1 (φ : HyBBIFormula K N) : HyBBIRawDerives Ax (φ.imp (.sepConj .unitI φ))
  /-- BBI identity right. -/
  | b2 (φ : HyBBIFormula K N) : HyBBIRawDerives Ax ((HyBBIFormula.sepConj .unitI φ).imp φ)
  /-- BBI commutativity. -/
  | b3 (φ ψ : HyBBIFormula K N) : HyBBIRawDerives Ax ((φ.sepConj ψ).imp (ψ.sepConj φ))
  /-- BBI associativity. -/
  | b4 (φ ψ χ : HyBBIFormula K N) :
      HyBBIRawDerives Ax ((φ.sepConj (ψ.sepConj χ)).imp ((φ.sepConj ψ).sepConj χ))
  /-- Axiom 1. -/
  | axAtK (i : N) (α β : HyBBIFormula K N) :
      HyBBIRawDerives Ax ((HyBBIFormula.at i (α.imp β)).imp
        ((HyBBIFormula.at i α).imp (.at i β)))
  /-- Axiom 2. -/
  | axAtNeg (i : N) (α : HyBBIFormula K N) :
      HyBBIRawDerives Ax (HyBBIFormula.iff (.at i α) (HyBBIFormula.at i α.neg).neg)
  /-- Axiom 3. -/
  | axNomImp (i : N) (α : HyBBIFormula K N) :
      HyBBIRawDerives Ax ((HyBBIFormula.nom i).imp (α.imp (.at i α)))
  /-- Axiom 4. -/
  | axAtSelf (i : N) : HyBBIRawDerives Ax (.at i (.nom i))
  /-- Axiom 5. -/
  | axAtSymm (i k : N) :
      HyBBIRawDerives Ax ((HyBBIFormula.at i (.nom k)).imp (.at k (.nom i)))
  /-- Axiom 6. -/
  | axAtTrans (i k : N) (α : HyBBIFormula K N) :
      HyBBIRawDerives Ax (((HyBBIFormula.at i (.nom k)).and (.at k α)).imp (.at i α))
  /-- Axiom 7. -/
  | axAtIdemp (i j : N) (α : HyBBIFormula K N) :
      HyBBIRawDerives Ax (HyBBIFormula.iff (.at i (.at j α)) (.at j α))
  /-- Axiom 8. -/
  | axPasteSep (i k k' : N) (α β : HyBBIFormula K N) :
      HyBBIRawDerives Ax
        ((((HyBBIFormula.at i ((HyBBIFormula.nom k).sepConj (.nom k'))).and
            (.at k α)).and (.at k' β)).imp
          (.at i (α.sepConj β)))
  /-- Axiom 9. -/
  | axPasteSept (i k k' : N) (α β : HyBBIFormula K N) :
      HyBBIRawDerives Ax
        ((((HyBBIFormula.at i ((HyBBIFormula.nom k).septraction (.nom k'))).and
            (.at k α)).and (.at k' β)).imp
          (.at i (α.septraction β)))
  /-- Modus ponens. -/
  | mp {φ ψ : HyBBIFormula K N} :
      HyBBIRawDerives Ax (φ.imp ψ) → HyBBIRawDerives Ax φ → HyBBIRawDerives Ax ψ
  /-- Magic wand residuation forward. -/
  | wand1 {α β γ : HyBBIFormula K N} :
      HyBBIRawDerives Ax (α.imp (β.magicWand γ)) → HyBBIRawDerives Ax ((α.sepConj β).imp γ)
  /-- Magic wand residuation backward. -/
  | wand2 {α β γ : HyBBIFormula K N} :
      HyBBIRawDerives Ax ((α.sepConj β).imp γ) → HyBBIRawDerives Ax (α.imp (β.magicWand γ))
  /-- Monotonicity of separating conjunction. -/
  | sep_mono {α β γ δ : HyBBIFormula K N} :
      HyBBIRawDerives Ax (α.imp γ) → HyBBIRawDerives Ax (β.imp δ) →
        HyBBIRawDerives Ax ((α.sepConj β).imp (γ.sepConj δ))
  /-- Uniform nominal substitution. -/
  | subst (σ : N → N) {α : HyBBIFormula K N} :
      HyBBIRawDerives Ax α → HyBBIRawDerives Ax (α.subst σ)
  /-- Satisfaction generalization. -/
  | genAt (i : N) {α : HyBBIFormula K N} :
      HyBBIRawDerives Ax α → HyBBIRawDerives Ax (.at i α)
  /-- Name rule. -/
  | name {i : N} {α : HyBBIFormula K N} :
      ¬ α.OccursNom i → HyBBIRawDerives Ax (.at i α) → HyBBIRawDerives Ax α
  /-- Verbatim SR1 (`Paste *`), omitting `k ≠ k'`. -/
  | sr1 {i k k' : N} {α β γ : HyBBIFormula K N} :
      ¬ α.OccursNom k → ¬ β.OccursNom k → ¬ γ.OccursNom k → k ≠ i →
      ¬ α.OccursNom k' → ¬ β.OccursNom k' → ¬ γ.OccursNom k' → k' ≠ i →
      HyBBIRawDerives Ax
        ((((HyBBIFormula.at i ((HyBBIFormula.nom k).sepConj (.nom k'))).and
            (.at k α)).and (.at k' β)).imp γ) →
      HyBBIRawDerives Ax ((HyBBIFormula.at i (α.sepConj β)).imp γ)
  /-- Verbatim SR2 (`Paste -⊛`), omitting `k ≠ k'`. -/
  | sr2 {i k k' : N} {α β γ : HyBBIFormula K N} :
      ¬ α.OccursNom k → ¬ β.OccursNom k → ¬ γ.OccursNom k → k ≠ i →
      ¬ α.OccursNom k' → ¬ β.OccursNom k' → ¬ γ.OccursNom k' → k' ≠ i →
      HyBBIRawDerives Ax
        ((((HyBBIFormula.at i ((HyBBIFormula.nom k).septraction (.nom k'))).and
            (.at k α)).and (.at k' β)).imp γ) →
      HyBBIRawDerives Ax ((HyBBIFormula.at i (α.septraction β)).imp γ)

namespace HyBBIRawDerives

private theorem of_cpc {K : Type u} {N : Type v} {Ax : Set (HyBBIFormula K N)}
    {φ : HyBBIFormula K N} (h : CPCProof .top .bot .neg .and .or φ) : HyBBIRawDerives Ax φ := by
  induction h with
  | ax ha => exact .cpc ha
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

private theorem of_propTaut {K : Type u} {N : Type v} {Ax : Set (HyBBIFormula K N)}
    {φ : HyBBIFormula K N}
    (hp : ∀ v : HyBBIFormula K N → Bool, (HyBBIExtDerives.toPropForm φ).eval v = true) :
    HyBBIRawDerives Ax φ :=
  of_cpc (CPCProof.of_propForm_equiv (HyBBIExtDerives.equiv_embed_toPropForm φ) (fun v _ ↦ hp v))

end HyBBIRawDerives

/-- Unsoundness witness for the unconstrained `SR1`/`SR2` rules without $k \neq k'$: empty
`HyBBIRawDerives` derives $\neg @_0(p_0 * \neg p_0)$ and
$\neg @_0(p_0 \mathrel{-\!\!\circledast} \neg p_0)$, while both formulas are falsified on
`twoElemXorFrame` and unprovable in `HyBBIDerives`. -/
theorem not_hyBBIRawDerives_sound :
    let φSep : HyBBIFormula ℕ ℕ :=
      (HyBBIFormula.at 0 ((HyBBIFormula.var 0).sepConj (HyBBIFormula.var 0).neg)).neg
    let φSept : HyBBIFormula ℕ ℕ :=
      (HyBBIFormula.at 0 ((HyBBIFormula.var 0).septraction (HyBBIFormula.var 0).neg)).neg
    HyBBIRawDerives (∅ : Set (HyBBIFormula ℕ ℕ)) φSep ∧
      HyBBIRawDerives (∅ : Set (HyBBIFormula ℕ ℕ)) φSept ∧
      ¬ φSep.ValidOnFrame twoElemXorFrame ∧
      ¬ φSept.ValidOnFrame twoElemXorFrame ∧
      ¬ HyBBIDerives φSep ∧
      ¬ HyBBIDerives φSept := by
  intro φSep φSept
  let A := (HyBBIFormula.at 1 (HyBBIFormula.var (N := ℕ) 0))
  let B := (HyBBIFormula.at 1 (HyBBIFormula.var (N := ℕ) 0).neg)
  have hAtNeg : HyBBIRawDerives (∅ : Set (HyBBIFormula ℕ ℕ)) (A.iff B.neg) :=
    .axAtNeg 1 (.var 0)
  have hSepPrem : HyBBIRawDerives (∅ : Set (HyBBIFormula ℕ ℕ))
      ((((HyBBIFormula.at 0 ((HyBBIFormula.nom 1).sepConj (.nom 1))).and A).and B).imp .bot) := by
    refine .mp (HyBBIRawDerives.of_propTaut fun v ↦ ?_) hAtNeg
    simp only [HyBBIExtDerives.eval_toPropForm_imp, HyBBIExtDerives.eval_toPropForm_iff,
      HyBBIExtDerives.eval_toPropForm_and, HyBBIExtDerives.eval_toPropForm_neg,
      HyBBIExtDerives.eval_toPropForm_bot]
    cases (HyBBIExtDerives.toPropForm A).eval v <;>
      cases (HyBBIExtDerives.toPropForm B).eval v <;>
      cases (HyBBIExtDerives.toPropForm
        (HyBBIFormula.at 0 ((HyBBIFormula.nom (K := ℕ) 1).sepConj (.nom 1)))).eval v <;> rfl
  have hSepImp : HyBBIRawDerives (∅ : Set (HyBBIFormula ℕ ℕ))
      ((HyBBIFormula.at 0 ((HyBBIFormula.var 0).sepConj (HyBBIFormula.var 0).neg)).imp .bot) :=
    .sr1 (i := 0) (k := 1) (k' := 1) id id id (by decide) id id id (by decide) hSepPrem
  have hSep : HyBBIRawDerives (∅ : Set (HyBBIFormula ℕ ℕ)) φSep := by
    refine .mp (HyBBIRawDerives.of_propTaut fun v ↦ ?_) hSepImp
    simp only [HyBBIExtDerives.eval_toPropForm_imp, HyBBIExtDerives.eval_toPropForm_neg,
      HyBBIExtDerives.eval_toPropForm_bot, φSep]
    cases (HyBBIExtDerives.toPropForm
      (HyBBIFormula.at 0 ((HyBBIFormula.var (N := ℕ) 0).sepConj
        (HyBBIFormula.var 0).neg))).eval v <;> rfl
  have hSeptPrem : HyBBIRawDerives (∅ : Set (HyBBIFormula ℕ ℕ))
      ((((HyBBIFormula.at 0 ((HyBBIFormula.nom 1).septraction (.nom 1))).and A).and
        B).imp .bot) := by
    refine .mp (HyBBIRawDerives.of_propTaut fun v ↦ ?_) hAtNeg
    simp only [HyBBIExtDerives.eval_toPropForm_imp, HyBBIExtDerives.eval_toPropForm_iff,
      HyBBIExtDerives.eval_toPropForm_and, HyBBIExtDerives.eval_toPropForm_neg,
      HyBBIExtDerives.eval_toPropForm_bot]
    cases (HyBBIExtDerives.toPropForm A).eval v <;>
      cases (HyBBIExtDerives.toPropForm B).eval v <;>
      cases (HyBBIExtDerives.toPropForm
        (HyBBIFormula.at 0 ((HyBBIFormula.nom (K := ℕ) 1).septraction (.nom 1)))).eval v <;> rfl
  have hSeptImp : HyBBIRawDerives (∅ : Set (HyBBIFormula ℕ ℕ))
      ((HyBBIFormula.at 0 ((HyBBIFormula.var 0).septraction (HyBBIFormula.var 0).neg)).imp .bot) :=
    .sr2 (i := 0) (k := 1) (k' := 1) id id id (by decide) id id id (by decide) hSeptPrem
  have hSept : HyBBIRawDerives (∅ : Set (HyBBIFormula ℕ ℕ)) φSept := by
    refine .mp (HyBBIRawDerives.of_propTaut fun v ↦ ?_) hSeptImp
    simp only [HyBBIExtDerives.eval_toPropForm_imp, HyBBIExtDerives.eval_toPropForm_neg,
      HyBBIExtDerives.eval_toPropForm_bot, φSept]
    cases (HyBBIExtDerives.toPropForm
      (HyBBIFormula.at 0 ((HyBBIFormula.var (N := ℕ) 0).septraction
        (HyBBIFormula.var 0).neg))).eval v <;> rfl
  let v0 : ℕ → Set Bool := fun _ ↦ {false}
  let ρ0 : ℕ → Bool := fun _ ↦ true
  have hRefSep : ¬ φSep.ValidOnFrame twoElemXorFrame := by
    intro hval
    have hf := hval v0 ρ0 false
    simp only [φSep, HyBBIFormula.forces_neg, HyBBIFormula.forces_at,
      HyBBIFormula.forces_sepConj] at hf
    exact hf ⟨false, true, rfl, Set.mem_singleton false, fun hmem ↦ Bool.noConfusion hmem⟩
  have hRefSept : ¬ φSept.ValidOnFrame twoElemXorFrame := by
    intro hval
    have hf := hval v0 ρ0 false
    simp only [φSept, HyBBIFormula.forces_neg, HyBBIFormula.forces_at,
      HyBBIFormula.forces_septraction] at hf
    exact hf ⟨false, true, rfl, Set.mem_singleton false, fun hmem ↦ Bool.noConfusion hmem⟩
  exact ⟨hSep, hSept, hRefSep, hRefSept,
    fun hd ↦ hRefSep (HyBBIExtDerives.validOnFrame twoElemXorFrame hd),
    fun hd ↦ hRefSept (HyBBIExtDerives.validOnFrame twoElemXorFrame hd)⟩

end RawHyBBISoundnessCounterexamples

end Papers.arxiv_2608_07203
