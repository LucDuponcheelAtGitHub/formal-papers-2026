module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Li, Jialiang Yan, "Logics of Filter
   Bubbles", arXiv:2609.21565 (v1), https://arxiv.org/abs/2609.21565. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.FinEnum
public import Papers.arxiv_2609_21565.StaticHilbert

/-!
# Grounding Translation, Completeness of $H_0$, and Decidability of $\mathcal{L}_0$

This module formalizes the grounding translation, frame-axiom encoding, soundness and strong
completeness of $H_0$, and computable truth-table decidability of $\mathcal{L}_0$ from
Section 2.4 of Li and Yan's *Logics of Filter Bubbles* (`arXiv:2609.21565v1`):

- **Grounding translation (Lemma 2.3)**: `GroundVar` (nominals $\Omega$ and ground formulas
  $\mathsf{GFm}$), `tauProp` ($\tau_i(\varphi)$), `rhoProp` ($\rho_\varphi$), computable derivation
  `groundingDerivWith`, semantic equivalence `satisfies_iff_tauProp_eval`, and syntactic
  equivalence `h0Provable_grounding` ($\vdash_{H_0} \varphi \leftrightarrow \rho_\varphi$).
- **Frame conjunction $C_{\mathrm{t}}$ and strong completeness (Theorem 2.4)**:
  `frameAxiomProp`, `h0Provable_frameAxiom` ($\vdash_{H_0} C_{\mathrm{t}}$), canonical countermodel
  `countermodelOfValuation`, and `h0Proves_iff_staticConsequence`
  ($\Gamma \vdash_{H_0} \varphi \iff \Gamma \models \varphi$).
- **Decidability of $\mathcal{L}_0$ (Corollary 2.5)**: computable truth-table decision functions
  `decideStaticSatisfiable` and `decideStaticValid` (valid even when $P$ is infinite), with
  soundness and completeness `decideStaticSatisfiable_eq_true_iff` and
  `decideStaticValid_eq_true_iff` and computable `DecidablePred` instances.

## Main declarations

- `Papers.arxiv_2609_21565.GroundVar`, `Papers.arxiv_2609_21565.tauProp`,
  `Papers.arxiv_2609_21565.rhoProp`, `Papers.arxiv_2609_21565.groundingDerivWith`,
  `Papers.arxiv_2609_21565.satisfies_iff_tauProp_eval`,
  `Papers.arxiv_2609_21565.h0Provable_grounding`
- `Papers.arxiv_2609_21565.frameAxiomProp`, `Papers.arxiv_2609_21565.h0Provable_frameAxiom`,
  `Papers.arxiv_2609_21565.h0Proves_iff_staticConsequence`
- `Papers.arxiv_2609_21565.decideStaticSatisfiable`,
  `Papers.arxiv_2609_21565.decideStaticValid`,
  `Papers.arxiv_2609_21565.decideStaticSatisfiable_eq_true_iff`,
  `Papers.arxiv_2609_21565.decideStaticValid_eq_true_iff`

## Source correspondence

- `main.tex`:
  - Section 2.4 (Lemma 2.3, $C_{\mathrm{t}}$, Theorem 2.4, Corollary 2.5)

## Formalization Notes

Computable translations and decision procedures (`tauProp`, `rhoProp`, `groundingDerivWith`,
`frameAxiomProp`, `decideStaticSatisfiable`, `decideStaticValid`) take `[FinEnum Ω]` to enumerate
the finite nominal set $\Omega$ computably.
-/

public section

namespace Papers.arxiv_2609_21565

open scoped ThresholdGrid

universe uP uO uA

/-! ### Grounding Translation $\tau_i, \rho_\varphi$ and Lemma 2.3 -/

section GroundingTranslation

/-- Ground variables: agent nominals $i \in \Omega$ together with members of
$\mathsf{GFm} = \{@_i p : i \in \Omega, p \in P\} \cup \{@_i \langle r \rangle j : i, j \in \Omega,
r \in G\}$. -/
inductive GroundVar (P : Type uP) (Ω : Type uO) (m : ℕ) : Type (max uP uO) where
  /-- Agent nominal $i \in \Omega$. -/
  | nom : Ω → GroundVar P Ω m
  /-- Ground attitude formula $@_i p$. -/
  | atAtom : Ω → P → GroundVar P Ω m
  /-- Ground threshold relation formula $@_i \langle r \rangle j$. -/
  | atRel : Ω → ThresholdGrid m → Ω → GroundVar P Ω m
  deriving DecidableEq

/-- Interpreting a ground variable back into $\mathcal{L}_0$. -/
@[expose] def GroundVar.toStatic {P : Type uP} {Ω : Type uO} {m : ℕ} :
    GroundVar P Ω m → StaticFormula P Ω m
  | .nom i => .nom i
  | .atAtom i p => .at i (.atom p)
  | .atRel i r j => .at i (.dia r (.nom j))

/-- Predicate checking that a `GroundVar` lies in $\mathsf{GFm}$ (i.e., is not a bare nominal). -/
@[expose] def GroundVar.isGFm {P : Type uP} {Ω : Type uO} {m : ℕ} : GroundVar P Ω m → Bool
  | .nom _ => false
  | .atAtom _ _ => true
  | .atRel _ _ _ => true

section GroundingDef

/-- Propositional biconditional $(A \to B) \land (B \to A)$ in `PropForm α`. -/
@[expose] def propIff {α : Type*} (A B : PropForm α) : PropForm α :=
  (A.imp B).and (B.imp A)

@[simp]
lemma eval_propIff {α : Type*} (v : α → Bool) (A B : PropForm α) :
    (propIff A B).eval v = (A.eval v == B.eval v) := by
  rw [propIff, PropForm.eval_and, PropForm.eval_imp, PropForm.eval_imp]
  cases A.eval v <;> cases B.eval v <;> rfl

/-- Finite list disjunction in `PropForm α`, defaulting to $\bot$ on `[]`. -/
@[expose] def propDisjList {α : Type*} : List (PropForm α) → PropForm α
  | [] => .bot
  | A :: tl => A.or (propDisjList tl)

@[simp]
lemma propDisjList_nil {α : Type*} :
    (propDisjList [] : PropForm α) = .bot := rfl

@[simp]
lemma propDisjList_cons {α : Type*} (A : PropForm α) (tl : List (PropForm α)) :
    propDisjList (A :: tl) = A.or (propDisjList tl) := rfl

lemma eval_propForm_disjList {α : Type*} (v : α → Bool) (L : List (PropForm α)) :
    (propDisjList L).eval v = true ↔ ∃ A ∈ L, A.eval v = true := by
  induction L with
  | nil => simp
  | cons A tl ih => simp [ih]

/-- Finite list conjunction in `PropForm α`, defaulting to $\top$ on `[]`. -/
@[expose] def propConjList {α : Type*} : List (PropForm α) → PropForm α
  | [] => .top
  | A :: tl => A.and (propConjList tl)

@[simp]
lemma propConjList_nil {α : Type*} :
    (propConjList [] : PropForm α) = .top := rfl

@[simp]
lemma propConjList_cons {α : Type*} (A : PropForm α) (tl : List (PropForm α)) :
    propConjList (A :: tl) = A.and (propConjList tl) := rfl

lemma eval_propForm_conjList {α : Type*} (v : α → Bool) (L : List (PropForm α)) :
    (propConjList L).eval v = true ↔ ∀ A ∈ L, A.eval v = true := by
  induction L with
  | nil => simp
  | cons A tl ih => simp [ih]

/-- Computable exhaustive list of all threshold grid points in `ThresholdGrid m`. -/
@[expose] def thresholdGridList (m : ℕ) [NeZero m] : List (ThresholdGrid m) :=
  (List.finRange (m + 1)).map (ThresholdGrid.equivFin m).symm

lemma mem_thresholdGridList (m : ℕ) [NeZero m] (r : ThresholdGrid m) :
    r ∈ thresholdGridList m :=
  List.mem_map.mpr
    ⟨ThresholdGrid.equivFin m r, List.mem_finRange _, (ThresholdGrid.equivFin m).symm_apply_apply r⟩

variable {P : Type uP} {Ω : Type uO} {m : ℕ} [FinEnum Ω]

/-- Recursive grounding translation $\tau_i(\varphi)$ over nominals and $\mathsf{GFm}$. -/
@[expose] def tauProp (i : Ω) : StaticFormula P Ω m → PropForm (GroundVar P Ω m)
  | .atom p => PropForm.var (GroundVar.atAtom i p)
  | .nom j => if i = j then .top else .bot
  | .neg φ => (tauProp i φ).neg
  | .and φ ψ => (tauProp i φ).and (tauProp i ψ)
  | .at j φ => tauProp j φ
  | .dia r φ =>
    propDisjList
      ((FinEnum.toList Ω).map fun j ↦ (PropForm.var (GroundVar.atRel i r j)).and (tauProp j φ))

/-- Every variable occurring in $\tau_i(\varphi)$ belongs to $\mathsf{GFm}$ (no bare nominals). -/
theorem tauProp_varSet_subset_isGFm (i : Ω) (φ : StaticFormula P Ω m) :
    ∀ v ∈ (tauProp i φ).varSet, GroundVar.isGFm v = true := by
  induction φ generalizing i with
  | atom p =>
    intro v hv
    simp only [tauProp, PropForm.varSet_var, Set.mem_singleton_iff] at hv
    subst hv; rfl
  | nom j =>
    intro v hv
    simp only [tauProp] at hv
    split_ifs at hv <;> simp at hv
  | neg ψ ih =>
    intro v hv
    rw [tauProp, PropForm.varSet_neg] at hv
    exact ih i v hv
  | and ψ χ ih₁ ih₂ =>
    intro v hv
    rw [tauProp, PropForm.varSet_and] at hv
    exact hv.elim (ih₁ i v) (ih₂ i v)
  | «at» j ψ ih =>
    exact ih j
  | dia r ψ ih =>
    intro v hv
    rw [tauProp] at hv
    have hdisj : ∀ (L : List (PropForm (GroundVar P Ω m))),
        (∀ A ∈ L, ∀ u ∈ A.varSet, GroundVar.isGFm u = true) →
        ∀ u ∈ (propDisjList L).varSet, GroundVar.isGFm u = true := by
      intro L
      induction L with
      | nil => intro _ u hu; simp at hu
      | cons A tl ihL =>
        intro hL u hu
        rw [propDisjList_cons, PropForm.varSet_or] at hu
        exact hu.elim (hL A List.mem_cons_self u)
          (ihL (fun B hB ↦ hL B (List.mem_cons_of_mem A hB)) u)
    refine hdisj _ (fun A hA u hu ↦ ?_) v hv
    rcases List.mem_map.mp hA with ⟨j, _, rfl⟩
    rw [PropForm.varSet_and, PropForm.varSet_var] at hu
    rcases hu with rfl | hu'
    · rfl
    · exact ih j u hu'

/-- Global grounding translation $\rho_\varphi := \bigvee_{i \in \Omega} (i \land \tau_i(\varphi))$
as a propositional formula over nominals and $\mathsf{GFm}$. -/
@[expose] def rhoProp (φ : StaticFormula P Ω m) : PropForm (GroundVar P Ω m) :=
  propDisjList
    ((FinEnum.toList Ω).map fun i ↦ (PropForm.var (GroundVar.nom i)).and (tauProp i φ))

/-- Static formula version of $\tau_i(\varphi)$ using `p₀ : P` for $\bot$. -/
@[expose] def tauWith (p₀ : P) (i : Ω) (φ : StaticFormula P Ω m) : StaticFormula P Ω m :=
  StaticFormula.ofPropFormWith p₀ GroundVar.toStatic (tauProp i φ)

/-- Static formula version of $\rho_\varphi$ using `p₀ : P` for $\bot$. -/
@[expose] def rhoWith (p₀ : P) (φ : StaticFormula P Ω m) : StaticFormula P Ω m :=
  StaticFormula.ofPropFormWith p₀ GroundVar.toStatic (rhoProp φ)

/-- Static formula version of $\tau_i(\varphi)$. -/
@[expose] noncomputable def groundTau [Nonempty P] (i : Ω) (φ : StaticFormula P Ω m) :
    StaticFormula P Ω m :=
  StaticFormula.ofPropForm GroundVar.toStatic (tauProp i φ)

/-- Static formula version of $\rho_\varphi$. -/
@[expose] noncomputable def groundRho [Nonempty P] (φ : StaticFormula P Ω m) :
    StaticFormula P Ω m :=
  StaticFormula.ofPropForm GroundVar.toStatic (rhoProp φ)

/-- Induced propositional valuation $v_M$ on nominals and $\mathsf{GFm}$ relative to evaluation
point `a : M.Agent`. -/
@[expose] noncomputable def groundValuationFor (M : StaticModel.{uP, uO, uA} P Ω m) (a : M.Agent) :
    GroundVar P Ω m → Bool
  | .nom i => @decide (a = M.denote i) (Classical.propDecidable _)
  | .atAtom i p => @decide (M.denote i ∈ M.valAtom p) (Classical.propDecidable _)
  | .atRel i r j => @decide ((M.denote i, M.denote j) ∈ M.rel r) (Classical.propDecidable _)

/-- **Lemma 2.3 (`lem:grounding`), semantic clause (Eq. (2.5))**:
for every static model $M$, evaluation point $a$, nominal $i \in \Omega$, and $\varphi \in
\mathcal{L}_0$, $M, a_i \models \varphi \iff v_M \models \tau_i(\varphi)$. -/
theorem satisfies_iff_tauProp_eval (M : StaticModel.{uP, uO, uA} P Ω m) (a : M.Agent)
    (i : Ω) (φ : StaticFormula P Ω m) :
    M.Satisfies (M.denote i) φ ↔ (tauProp i φ).eval (groundValuationFor M a) = true := by
  induction φ generalizing i with
  | atom p =>
    simp [tauProp, groundValuationFor]
  | nom j =>
    rw [StaticModel.satisfies_nom, tauProp]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, M.denote.injective.ne hij]
  | neg ψ ih =>
    rw [StaticModel.satisfies_neg, tauProp, PropForm.eval_neg, ih i]
    cases (tauProp i ψ).eval (groundValuationFor M a) <;> simp
  | and ψ χ ih₁ ih₂ =>
    rw [StaticModel.satisfies_and, tauProp, PropForm.eval_and, ih₁ i, ih₂ i]
    cases (tauProp i ψ).eval (groundValuationFor M a) <;>
      cases (tauProp i χ).eval (groundValuationFor M a) <;> simp
  | «at» j ψ ih =>
    rw [StaticModel.satisfies_at, tauProp, ih j]
  | dia r ψ ih =>
    rw [StaticModel.satisfies_dia, tauProp, eval_propForm_disjList]
    refine ⟨fun ⟨b, hab, hb⟩ ↦ ?_, fun ⟨A, hA, hAv⟩ ↦ ?_⟩
    · refine ⟨(PropForm.var (GroundVar.atRel i r (M.denote.symm b))).and
          (tauProp (M.denote.symm b) ψ),
        List.mem_map.mpr ⟨M.denote.symm b, FinEnum.mem_toList _, rfl⟩, ?_⟩
      rw [PropForm.eval_and, PropForm.eval_var, groundValuationFor, M.denote.apply_symm_apply,
        @decide_eq_true _ (Classical.propDecidable _) hab, Bool.true_and, ← ih (M.denote.symm b)]
      simpa using hb
    · rcases List.mem_map.mp hA with ⟨j, _, rfl⟩
      rw [PropForm.eval_and, PropForm.eval_var, groundValuationFor, Bool.and_eq_true,
        @decide_eq_true_iff _ (Classical.propDecidable _)] at hAv
      exact ⟨M.denote j, hAv.1, (ih j).mpr hAv.2⟩

/-- Global grounding semantic equivalence: $M, a \models \varphi \iff v_{M,a} \models \rho_\varphi$.
-/
theorem satisfies_iff_rhoProp_eval (M : StaticModel.{uP, uO, uA} P Ω m) (a : M.Agent)
    (φ : StaticFormula P Ω m) :
    M.Satisfies a φ ↔ (rhoProp φ).eval (groundValuationFor M a) = true := by
  rw [rhoProp, eval_propForm_disjList]
  refine ⟨fun h ↦ ?_, fun ⟨A, hA, hAv⟩ ↦ ?_⟩
  · refine ⟨(PropForm.var (GroundVar.nom (M.denote.symm a))).and
        (tauProp (M.denote.symm a) φ),
      List.mem_map.mpr ⟨M.denote.symm a, FinEnum.mem_toList _, rfl⟩, ?_⟩
    rw [PropForm.eval_and, PropForm.eval_var, groundValuationFor, M.denote.apply_symm_apply,
      @decide_eq_true _ (Classical.propDecidable _) rfl, Bool.true_and,
      ← satisfies_iff_tauProp_eval M a (M.denote.symm a) φ]
    simpa using h
  · rcases List.mem_map.mp hA with ⟨i, _, rfl⟩
    rw [PropForm.eval_and, PropForm.eval_var, groundValuationFor, Bool.and_eq_true,
      @decide_eq_true_iff _ (Classical.propDecidable _)] at hAv
    rw [hAv.1]
    exact (satisfies_iff_tauProp_eval M a i φ).mpr hAv.2

end GroundingDef

section GroundingProof

variable {P : Type uP} {Ω : Type uO} {m : ℕ} [Nonempty P] [Fintype Ω] [FinEnum Ω] [NeZero m]

/-- Negation homomorphism in $H_0$ for embedded `PropForm` formulas. -/
@[expose] def h0TreeOfPropFormNeg (p₀ : P) (σ : GroundVar P Ω m → StaticFormula P Ω m)
    (A : PropForm (GroundVar P Ω m)) :
    H0DerivTree ((StaticFormula.ofPropFormWith p₀ σ A.neg).iff
      (.neg (StaticFormula.ofPropFormWith p₀ σ A))) :=
  .taut fun w ↦ by
    simp only [StaticFormula.propEval_iff, StaticFormula.propEval_ofPropFormWith,
      PropForm.eval_neg, StaticFormula.propEval_neg]
    cases A.eval (fun x ↦ (σ x).propEval w) <;> rfl

/-- Conjunction homomorphism in $H_0$ for embedded `PropForm` formulas. -/
@[expose] def h0TreeOfPropFormAnd (p₀ : P) (σ : GroundVar P Ω m → StaticFormula P Ω m)
    (A B : PropForm (GroundVar P Ω m)) :
    H0DerivTree ((StaticFormula.ofPropFormWith p₀ σ (A.and B)).iff
      (.and (StaticFormula.ofPropFormWith p₀ σ A) (StaticFormula.ofPropFormWith p₀ σ B))) :=
  .taut fun w ↦ by
    simp only [StaticFormula.propEval_iff, StaticFormula.propEval_ofPropFormWith,
      PropForm.eval_and, StaticFormula.propEval_and]
    cases A.eval (fun x ↦ (σ x).propEval w) <;>
      cases B.eval (fun x ↦ (σ x).propEval w) <;> rfl

/-- Computable list disjunction homomorphism in $H_0$ for embedded `PropForm` formulas. -/
@[expose] def h0TreeOfPropFormDisjListWith (p₀ : P)
    (σ : GroundVar P Ω m → StaticFormula P Ω m) :
    (L : List (PropForm (GroundVar P Ω m))) →
    H0DerivTree ((StaticFormula.ofPropFormWith p₀ σ (propDisjList L)).iff
      (StaticFormula.disjListWith p₀ (L.map (StaticFormula.ofPropFormWith p₀ σ))))
  | [] => h0TreeIffRefl _
  | A :: tl =>
    let hOr : H0DerivTree ((StaticFormula.ofPropFormWith p₀ σ (A.or (propDisjList tl))).iff
        ((StaticFormula.ofPropFormWith p₀ σ A).or
          (StaticFormula.ofPropFormWith p₀ σ (propDisjList tl)))) :=
      .taut fun w ↦ by
        simp only [StaticFormula.propEval_iff, StaticFormula.propEval_ofPropFormWith,
          PropForm.eval_or, StaticFormula.propEval_or]
        cases A.eval (fun x ↦ (σ x).propEval w) <;>
          cases (propDisjList tl).eval (fun x ↦ (σ x).propEval w) <;> rfl
    h0TreeIffTrans hOr (h0TreeOrCongr (h0TreeIffRefl _) (h0TreeOfPropFormDisjListWith p₀ σ tl))

/-- Derivation tree for $\vdash_{H_0} @_i \varphi \leftrightarrow \tau_i(\varphi)$. -/
@[expose] def atGroundingDerivWith (p₀ : P) (i : Ω) :
    (φ : StaticFormula P Ω m) →
    H0DerivTree ((StaticFormula.at i φ).iff (tauWith p₀ i φ))
  | .atom p => h0TreeIffRefl (.at i (.atom p))
  | .nom j => by
    rw [tauWith, tauProp]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      refine .mp (.taut fun w ↦ ?_) (.axRefAt i)
      simp only [StaticFormula.propEval_imp, StaticFormula.propEval_iff,
        StaticFormula.propEval_ofPropFormWith, PropForm.eval_top, StaticFormula.propEval_at]
      cases w (.at i (.nom i)) <;> rfl
    · simp only [hij, ↓reduceIte]
      have hnotAt : H0DerivTree (.neg (.at i (.nom j))) :=
        .mp (h0TreeIffMpr (.axSelf i (.nom j))) (H0DerivTree.axDist (P := P) (m := m) hij)
      refine .mp (.taut fun w ↦ ?_) hnotAt
      simp only [StaticFormula.propEval_imp, StaticFormula.propEval_neg,
        StaticFormula.propEval_iff, StaticFormula.propEval_ofPropFormWith, PropForm.eval_bot,
        StaticFormula.propEval_at]
      cases w (.at i (.nom j)) <;> rfl
  | .neg ψ =>
    have h1 : H0DerivTree ((StaticFormula.at i (.neg ψ)).iff (.neg (.at i ψ))) :=
      h0TreeIffSymm (.axSelf i ψ)
    have h2 : H0DerivTree ((StaticFormula.neg (.at i ψ)).iff (.neg (tauWith p₀ i ψ))) :=
      h0TreeNegCongr (atGroundingDerivWith p₀ i ψ)
    have h3 : H0DerivTree ((StaticFormula.neg (tauWith p₀ i ψ)).iff (tauWith p₀ i (.neg ψ))) :=
      h0TreeIffSymm (h0TreeOfPropFormNeg p₀ GroundVar.toStatic (tauProp i ψ))
    h0TreeIffTrans h1 (h0TreeIffTrans h2 h3)
  | .and ψ χ =>
    have h1 : H0DerivTree ((StaticFormula.at i (.and ψ χ)).iff (.and (.at i ψ) (.at i χ))) :=
      .axConjAt i ψ χ
    have h2 : H0DerivTree ((StaticFormula.and (.at i ψ) (.at i χ)).iff
        (.and (tauWith p₀ i ψ) (tauWith p₀ i χ))) :=
      h0TreeAndCongr (atGroundingDerivWith p₀ i ψ) (atGroundingDerivWith p₀ i χ)
    have h3 : H0DerivTree ((StaticFormula.and (tauWith p₀ i ψ) (tauWith p₀ i χ)).iff
        (tauWith p₀ i (.and ψ χ))) :=
      h0TreeIffSymm (h0TreeOfPropFormAnd p₀ GroundVar.toStatic (tauProp i ψ) (tauProp i χ))
    h0TreeIffTrans h1 (h0TreeIffTrans h2 h3)
  | .at j ψ =>
    h0TreeIffTrans (.axAgree i j ψ) (atGroundingDerivWith p₀ j ψ)
  | .dia r ψ =>
    let hPaste : H0DerivTree ((StaticFormula.at i (.dia r ψ)).iff
        (StaticFormula.disjListWith p₀ ((FinEnum.toList Ω).map fun j ↦
          .and (.at i (.dia r (.nom j))) (.at j ψ)))) :=
      .axPasteWith p₀ (FinEnum.toList Ω) FinEnum.mem_toList r i ψ
    let L₁ : List (StaticFormula P Ω m) :=
      (FinEnum.toList Ω).map fun j ↦ .and (.at i (.dia r (.nom j))) (.at j ψ)
    let L₂ : List (StaticFormula P Ω m) :=
      ((FinEnum.toList Ω).map fun j ↦
        (PropForm.var (GroundVar.atRel i r j)).and (tauProp j ψ)).map
          (StaticFormula.ofPropFormWith p₀ GroundVar.toStatic)
    have hlen : L₁.length = L₂.length := by simp [L₁, L₂]
    let hcong : H0DerivTree
        ((StaticFormula.disjListWith p₀ L₁).iff (StaticFormula.disjListWith p₀ L₂)) := by
      refine h0TreeDisjListWithCongr p₀ hlen fun k hk₁ hk₂ ↦ ?_
      have hk : k < (FinEnum.toList Ω).length := by simpa [L₁] using hk₁
      let j := (FinEnum.toList Ω)[k]'hk
      have hmem1 : L₁[k]'hk₁ = .and (.at i (.dia r (.nom j))) (.at j ψ) := by
        simp [L₁, j]
      have hmem2 : L₂[k]'hk₂ = StaticFormula.ofPropFormWith p₀ GroundVar.toStatic
          ((PropForm.var (GroundVar.atRel i r j)).and (tauProp j ψ)) := by
        simp [L₂, j]
      rw [hmem1, hmem2]
      exact h0TreeIffTrans (h0TreeAndCongr (h0TreeIffRefl _) (atGroundingDerivWith p₀ j ψ))
        (h0TreeIffSymm (h0TreeOfPropFormAnd p₀ GroundVar.toStatic
          (PropForm.var (GroundVar.atRel i r j)) (tauProp j ψ)))
    let hDisj : H0DerivTree
        ((StaticFormula.disjListWith p₀ L₂).iff (tauWith p₀ i (.dia r ψ))) :=
      h0TreeIffSymm (h0TreeOfPropFormDisjListWith p₀ GroundVar.toStatic _)
    h0TreeIffTrans hPaste (h0TreeIffTrans hcong hDisj)

/-- Computable disjunction of `i ∧ ψ i` implies disjunction of nominals `i` in $H_0$. -/
@[expose] def h0TreeConjImpDisjWith (p₀ : P) (ψ : Ω → StaticFormula P Ω m) :
    ∀ L : List Ω,
      H0DerivTree ((StaticFormula.disjListWith p₀ (L.map fun j ↦ .and (.nom j) (ψ j))).imp
        (StaticFormula.disjListWith p₀ (L.map StaticFormula.nom)))
  | [] => .taut fun w ↦ by
      simp only [List.map_nil, StaticFormula.disjListWith_nil, StaticFormula.propEval_imp]
      cases (StaticFormula.botWith p₀ : StaticFormula P Ω m).propEval w <;> rfl
  | j :: tl =>
    .mp (.taut fun w ↦ by
      simp only [List.map_cons, StaticFormula.disjListWith_cons, StaticFormula.propEval_imp,
        StaticFormula.propEval_or, StaticFormula.propEval_and, StaticFormula.propEval_nom]
      cases w (.nom j) <;> cases (ψ j).propEval w <;>
        cases (StaticFormula.disjListWith p₀ (tl.map fun k ↦ .and (.nom k) (ψ k))).propEval w <;>
        cases (StaticFormula.disjListWith p₀ (tl.map StaticFormula.nom)).propEval w <;> rfl)
      (h0TreeConjImpDisjWith p₀ ψ tl)

/-- Computable covering equivalence helper: if each nominal $i$ implies
$\varphi \leftrightarrow \psi_i$, then $\bigvee_{i \in L} i$ implies
$\varphi \leftrightarrow \bigvee_{i \in L}(i \land \psi_i)$. -/
@[expose] def h0TreeImpCoveringEquivWith (p₀ : P) (φ : StaticFormula P Ω m)
    (ψ : Ω → StaticFormula P Ω m) :
    ∀ L : List Ω,
      (∀ i ∈ L, H0DerivTree ((StaticFormula.nom i).imp (φ.iff (ψ i)))) →
      H0DerivTree ((StaticFormula.disjListWith p₀ (L.map StaticFormula.nom)).imp
        (φ.iff (StaticFormula.disjListWith p₀ (L.map fun i ↦ .and (.nom i) (ψ i)))))
  | [], _ =>
    .taut fun w ↦ by
      simp only [List.map_nil, StaticFormula.disjListWith_nil, StaticFormula.propEval_imp,
        StaticFormula.propEval_botWith]
      rfl
  | i :: tl, hloc =>
    have hi := hloc i List.mem_cons_self
    have htl := h0TreeImpCoveringEquivWith p₀ φ ψ tl fun j hj ↦ hloc j (List.mem_cons_of_mem i hj)
    .mp (.mp (.mp (.taut fun w ↦ by
      simp only [List.map_cons, StaticFormula.disjListWith_cons, StaticFormula.propEval_imp,
        StaticFormula.propEval_or, StaticFormula.propEval_iff, StaticFormula.propEval_and,
        StaticFormula.propEval_nom]
      cases φ.propEval w <;> cases w (.nom i) <;> cases (ψ i).propEval w <;>
        cases (StaticFormula.disjListWith p₀ (tl.map StaticFormula.nom)).propEval w <;>
        cases (StaticFormula.disjListWith p₀
          (tl.map fun j ↦ .and (.nom j) (ψ j))).propEval w <;> rfl)
      hi) htl) (h0TreeConjImpDisjWith p₀ ψ tl)

/-- **Lemma 2.3 (`lem:grounding`), syntactic derivation**: given `p₀ : P` and
$\varphi \in \mathcal{L}_0$, computably constructs an $H_0$-derivation of
$\varphi \leftrightarrow \rho_\varphi$. -/
@[expose] def groundingDerivWith (p₀ : P) (φ : StaticFormula P Ω m) :
    H0DerivTree (φ.iff (rhoWith p₀ φ)) := by
  have hloc : ∀ i ∈ FinEnum.toList Ω,
      H0DerivTree ((StaticFormula.nom i).imp (φ.iff (tauWith p₀ i φ))) := fun i _ ↦
    .mp (.mp (.taut fun w ↦ by
      simp only [StaticFormula.propEval_imp, StaticFormula.propEval_iff,
        StaticFormula.propEval_nom, StaticFormula.propEval_at]
      cases w (.nom i) <;> cases φ.propEval w <;>
        cases w (.at i φ) <;> cases (tauWith p₀ i φ).propEval w <;> rfl)
      (.axLocality i φ)) (atGroundingDerivWith p₀ i φ)
  have hcov : H0DerivTree
      (StaticFormula.disjListWith p₀
        ((FinEnum.toList Ω).map (StaticFormula.nom : Ω → StaticFormula P Ω m))) :=
    .axNameWith p₀ (FinEnum.toList Ω) FinEnum.mem_toList
  have hdisj : H0DerivTree
      (φ.iff (StaticFormula.disjListWith p₀
        ((FinEnum.toList Ω).map fun i ↦ .and (.nom i) (tauWith p₀ i φ)))) :=
    .mp (h0TreeImpCoveringEquivWith p₀ φ (tauWith p₀ · φ) (FinEnum.toList Ω) hloc) hcov
  let L₁ : List (StaticFormula P Ω m) :=
    (FinEnum.toList Ω).map fun i ↦ .and (.nom i) (tauWith p₀ i φ)
  let L₂ : List (StaticFormula P Ω m) :=
    ((FinEnum.toList Ω).map fun i ↦ (PropForm.var (GroundVar.nom i)).and (tauProp i φ)).map
      (StaticFormula.ofPropFormWith p₀ GroundVar.toStatic)
  have hlen : L₁.length = L₂.length := by simp [L₁, L₂]
  have hcong : H0DerivTree
      ((StaticFormula.disjListWith p₀ L₁).iff (StaticFormula.disjListWith p₀ L₂)) := by
    refine h0TreeDisjListWithCongr p₀ hlen fun k hk₁ hk₂ ↦ ?_
    have hk : k < (FinEnum.toList Ω).length := by simpa [L₁] using hk₁
    let i := (FinEnum.toList Ω)[k]'hk
    have hmem1 : L₁[k]'hk₁ = .and (.nom i) (tauWith p₀ i φ) := by simp [L₁, i]
    have hmem2 : L₂[k]'hk₂ = StaticFormula.ofPropFormWith p₀ GroundVar.toStatic
        ((PropForm.var (GroundVar.nom i)).and (tauProp i φ)) := by simp [L₂, i]
    rw [hmem1, hmem2]
    exact h0TreeIffSymm
      (h0TreeOfPropFormAnd p₀ GroundVar.toStatic (PropForm.var (GroundVar.nom i)) (tauProp i φ))
  have hProp : H0DerivTree ((StaticFormula.disjListWith p₀ L₂).iff (rhoWith p₀ φ)) :=
    h0TreeIffSymm (h0TreeOfPropFormDisjListWith p₀ GroundVar.toStatic _)
  exact h0TreeIffTrans hdisj (h0TreeIffTrans hcong hProp)

/-- **Lemma 2.3 (`lem:grounding`), syntactic clause (Eq. (2.6))**:
$\vdash_{H_0} \varphi \leftrightarrow \rho_\varphi$ for every $\varphi \in \mathcal{L}_0$. -/
theorem h0Provable_grounding (φ : StaticFormula P Ω m) :
    H0Provable (φ.iff (groundRho φ)) :=
  ⟨groundingDerivWith (Classical.arbitrary P) φ⟩

end GroundingProof

end GroundingTranslation

/-! ### Frame Axiom Conjunction $C_{\mathrm{t}}$, Strong Completeness, and Decidability -/

section FrameAxiomAndCompleteness

section FrameAxiomDef

variable {P : Type uP} {Ω : Type uO} {m : ℕ} [FinEnum Ω] [NeZero m]

/-- Disjunctive naming conjunct $\bigvee_{i \in \Omega} i$ of $C_{\mathrm{t}}$. -/
@[expose] def ctName : PropForm (GroundVar P Ω m) :=
  propDisjList ((FinEnum.toList Ω).map fun i ↦ .var (.nom i))

/-- Distinctness conjuncts $\neg(i \land j)$ ($i \ne j$) of $C_{\mathrm{t}}$. -/
@[expose] def ctDistList : List (PropForm (GroundVar P Ω m)) :=
  (FinEnum.toList Ω).flatMap fun i ↦
    (FinEnum.toList Ω).flatMap fun j ↦
      if i ≠ j then [((PropForm.var (.nom i)).and (.var (.nom j))).neg] else []

/-- Reflexivity conjuncts $R^r_{ii}$ of $C_{\mathrm{t}}$. -/
@[expose] def ctReflList : List (PropForm (GroundVar P Ω m)) :=
  (FinEnum.toList Ω).flatMap fun i ↦
    (thresholdGridList m).map fun r ↦ .var (.atRel i r i)

/-- Symmetry conjuncts $R^r_{ij} \leftrightarrow R^r_{ji}$ of $C_{\mathrm{t}}$. -/
@[expose] def ctSymmList : List (PropForm (GroundVar P Ω m)) :=
  (FinEnum.toList Ω).flatMap fun i ↦
    (FinEnum.toList Ω).flatMap fun j ↦
      (thresholdGridList m).map fun r ↦
        propIff (.var (.atRel i r j)) (.var (.atRel j r i))

/-- Monotonicity conjuncts $R^r_{ij} \to R^s_{ij}$ ($r \le s$) of $C_{\mathrm{t}}$. -/
@[expose] def ctMonoList : List (PropForm (GroundVar P Ω m)) :=
  (FinEnum.toList Ω).flatMap fun i ↦
    (FinEnum.toList Ω).flatMap fun j ↦
      (thresholdGridList m).flatMap fun r ↦
        (thresholdGridList m).flatMap fun s ↦
          if r ≤ s then [(PropForm.var (.atRel i r j)).imp (.var (.atRel i s j))] else []

/-- Triangle closure conjuncts $(R^r_{ij} \land R^s_{jk}) \to R^{r \oplus s}_{ik}$ of
$C_{\mathrm{t}}$. -/
@[expose] def ctTriList : List (PropForm (GroundVar P Ω m)) :=
  (FinEnum.toList Ω).flatMap fun i ↦
    (FinEnum.toList Ω).flatMap fun j ↦
      (FinEnum.toList Ω).flatMap fun k ↦
        (thresholdGridList m).flatMap fun r ↦
          (thresholdGridList m).map fun s ↦
            ((PropForm.var (.atRel i r j)).and (.var (.atRel j s k))).imp
              (.var (.atRel i (r ⊕ s) k))

/-- Boundedness conjuncts $R^1_{ij}$ of $C_{\mathrm{t}}$. -/
@[expose] def ctBdList : List (PropForm (GroundVar P Ω m)) :=
  (FinEnum.toList Ω).flatMap fun i ↦
    (FinEnum.toList Ω).map fun j ↦ .var (.atRel i 1 j)

/-- Propositional frame axiom conjunction $C_{\mathrm{t}}$ over nominals and $\mathsf{GFm}$. -/
@[expose] def frameAxiomProp : PropForm (GroundVar P Ω m) :=
  (ctName : PropForm (GroundVar P Ω m)).and
    ((propConjList ctDistList).and
      ((propConjList ctReflList).and
        ((propConjList ctSymmList).and
          ((propConjList ctMonoList).and
            ((propConjList ctTriList).and (propConjList ctBdList))))))

omit [NeZero m] in
private theorem ctName_eval_iff (u : GroundVar P Ω m → Bool) :
    (ctName : PropForm (GroundVar P Ω m)).eval u = true ↔ ∃ k : Ω, u (.nom k) = true := by
  rw [ctName, eval_propForm_disjList]
  simp only [List.mem_map, FinEnum.mem_toList, true_and]
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨_, ⟨k, rfl⟩, hk⟩⟩
  rcases h with ⟨A, ⟨k, rfl⟩, hk⟩
  exact ⟨k, hk⟩

omit [NeZero m] in
private theorem ctDistList_eval_iff (u : GroundVar P Ω m → Bool) :
    (propConjList (ctDistList : List (PropForm (GroundVar P Ω m)))).eval u = true ↔
      ∀ i j : Ω, i ≠ j → ¬ (u (.nom i) = true ∧ u (.nom j) = true) := by
  rw [eval_propForm_conjList]
  simp only [ctDistList, List.mem_flatMap, FinEnum.mem_toList, true_and]
  refine ⟨fun h i j hij ⟨hi, hj⟩ ↦ ?_, fun h A ⟨i, j, hmem⟩ ↦ ?_⟩
  · let B : PropForm (GroundVar P Ω m) :=
      ((PropForm.var (GroundVar.nom i)).and (PropForm.var (GroundVar.nom j))).neg
    have hmem : B ∈ (if i ≠ j then [B] else []) := by simp [hij]
    have hev := h B ⟨i, j, hmem⟩
    simp [B, hi, hj] at hev
  · split_ifs at hmem with hij
    · rcases List.mem_singleton.mp hmem with rfl
      have hij' := h i j hij
      simp only [PropForm.eval_neg, PropForm.eval_and, PropForm.eval_var]
      cases hi : u (.nom i) <;> cases hj : u (.nom j) <;> simp_all
    · exact False.elim (List.not_mem_nil hmem)

private theorem ctReflList_eval_iff (u : GroundVar P Ω m → Bool) :
    (propConjList (ctReflList : List (PropForm (GroundVar P Ω m)))).eval u = true ↔
      ∀ i : Ω, ∀ r : ThresholdGrid m, u (.atRel i r i) = true := by
  rw [eval_propForm_conjList]
  simp only [ctReflList, List.mem_flatMap, List.mem_map, FinEnum.mem_toList, mem_thresholdGridList,
    true_and]
  refine ⟨fun h i r ↦ h _ ⟨i, r, rfl⟩, fun h A hA ↦ ?_⟩
  rcases hA with ⟨i, r, rfl⟩
  exact h i r

private theorem ctSymmList_eval_iff (u : GroundVar P Ω m → Bool) :
    (propConjList (ctSymmList : List (PropForm (GroundVar P Ω m)))).eval u = true ↔
      ∀ i j : Ω, ∀ r : ThresholdGrid m, (u (.atRel i r j) = true ↔ u (.atRel j r i) = true) := by
  rw [eval_propForm_conjList]
  simp only [ctSymmList, List.mem_flatMap, List.mem_map, FinEnum.mem_toList, mem_thresholdGridList,
    true_and]
  refine ⟨fun h i j r ↦ ?_, fun h A hA ↦ ?_⟩
  · have hev := h _ ⟨i, j, r, rfl⟩
    simp only [eval_propIff, PropForm.eval_var, beq_iff_eq] at hev
    rw [hev]
  · rcases hA with ⟨i, j, r, rfl⟩
    simp only [eval_propIff, PropForm.eval_var, beq_iff_eq]
    exact Bool.eq_iff_iff.mpr (h i j r)

private theorem ctMonoList_eval_iff (u : GroundVar P Ω m → Bool) :
    (propConjList (ctMonoList : List (PropForm (GroundVar P Ω m)))).eval u = true ↔
      ∀ i j : Ω, ∀ r s : ThresholdGrid m, r ≤ s →
        u (.atRel i r j) = true → u (.atRel i s j) = true := by
  rw [eval_propForm_conjList]
  simp only [ctMonoList, List.mem_flatMap, FinEnum.mem_toList, mem_thresholdGridList, true_and]
  refine ⟨fun h i j r s hrs hij ↦ ?_, fun h A ⟨i, j, r, s, hmem⟩ ↦ ?_⟩
  · let B : PropForm (GroundVar P Ω m) :=
      (PropForm.var (GroundVar.atRel i r j)).imp (PropForm.var (GroundVar.atRel i s j))
    have hmem : B ∈ (if r ≤ s then [B] else []) := by simp [hrs]
    have hev := h B ⟨i, j, r, s, hmem⟩
    rw [PropForm.eval_imp_eq_true_iff] at hev
    exact hev hij
  · split_ifs at hmem with hrs
    · rcases List.mem_singleton.mp hmem with rfl
      rw [PropForm.eval_imp_eq_true_iff]
      exact h i j r s hrs
    · exact False.elim (List.not_mem_nil hmem)

private theorem ctTriList_eval_iff (u : GroundVar P Ω m → Bool) :
    (propConjList (ctTriList : List (PropForm (GroundVar P Ω m)))).eval u = true ↔
      ∀ i j k : Ω, ∀ r s : ThresholdGrid m,
        u (.atRel i r j) = true → u (.atRel j s k) = true → u (.atRel i (r ⊕ s) k) = true := by
  rw [eval_propForm_conjList]
  simp only [ctTriList, List.mem_flatMap, List.mem_map, FinEnum.mem_toList, mem_thresholdGridList,
    true_and]
  refine ⟨fun h i j k r s hij hjk ↦ ?_, fun h A hA ↦ ?_⟩
  · have hev := h _ ⟨i, j, k, r, s, rfl⟩
    rw [PropForm.eval_imp_eq_true_iff, PropForm.eval_and, Bool.and_eq_true] at hev
    exact hev ⟨hij, hjk⟩
  · rcases hA with ⟨i, j, k, r, s, rfl⟩
    rw [PropForm.eval_imp_eq_true_iff, PropForm.eval_and, Bool.and_eq_true]
    exact fun ⟨hij, hjk⟩ ↦ h i j k r s hij hjk

private theorem ctBdList_eval_iff (u : GroundVar P Ω m → Bool) :
    (propConjList (ctBdList : List (PropForm (GroundVar P Ω m)))).eval u = true ↔
      ∀ i j : Ω, u (.atRel i 1 j) = true := by
  rw [eval_propForm_conjList]
  simp only [ctBdList, List.mem_flatMap, List.mem_map, FinEnum.mem_toList, true_and]
  refine ⟨fun h i j ↦ h _ ⟨i, j, rfl⟩, fun h A hA ↦ ?_⟩
  rcases hA with ⟨i, j, rfl⟩
  exact h i j

end FrameAxiomDef

section FrameAxiomProof

variable {P : Type uP} {Ω : Type uO} {m : ℕ} [Nonempty P] [Fintype Ω] [FinEnum Ω] [NeZero m]

omit [FinEnum Ω] in
private theorem h0Provable_ofPropForm_conjList (L : List (PropForm (GroundVar P Ω m)))
    (hL : ∀ A ∈ L, H0Provable (StaticFormula.ofPropForm GroundVar.toStatic A)) :
    H0Provable (StaticFormula.ofPropForm GroundVar.toStatic (propConjList L)) := by
  induction L with
  | nil =>
    exact ⟨.taut fun w ↦ by simp [StaticFormula.propEval_ofPropForm]⟩
  | cons A tl ih =>
    rcases hL A List.mem_cons_self with ⟨dA⟩
    rcases ih (fun B hB ↦ hL B (List.mem_cons_of_mem A hB)) with ⟨dtl⟩
    refine ⟨.mp (.mp (.taut fun w ↦ ?_) dA) dtl⟩
    simp only [StaticFormula.propEval_imp, StaticFormula.propEval_ofPropForm, propConjList_cons,
      PropForm.eval_and]
    cases A.eval (fun x ↦ (x.toStatic : StaticFormula P Ω m).propEval w) <;>
      cases (propConjList tl).eval
        (fun x ↦ (x.toStatic : StaticFormula P Ω m).propEval w) <;> rfl

omit [FinEnum Ω] in
private theorem h0Provable_relSymm (i j : Ω) (r : ThresholdGrid m) :
    H0Provable ((StaticFormula.at i (.dia r (.nom j)) : StaticFormula P Ω m).imp
      (.at j (.dia r (.nom i)))) := by
  have hB : H0DerivTree
      ((StaticFormula.nom i : StaticFormula P Ω m).imp (StaticFormula.box r (.dia r (.nom i)))) :=
    .axB r (.nom i)
  have hAtB : H0DerivTree (.at i (StaticFormula.box r (.dia r (.nom i)))) :=
    .mp (.mp (.axKAt i _ _) (h0DerivTreeGenAt i hB)) (.axRefAt i)
  have hNegAt : H0DerivTree (.neg (.at i (.dia r (.neg (.dia r (.nom i)))))) :=
    .mp (h0TreeIffMpr (.axSelf i (.dia r (.neg (.dia r (.nom i)))))) hAtB
  have hPaste : H0DerivTree ((StaticFormula.bigOr (Finset.univ : Finset Ω) fun k ↦
      .and (.at i (.dia r (.nom k))) (.at k (.neg (.dia r (.nom i))))).imp
      (.at i (.dia r (.neg (.dia r (.nom i)))))) :=
    h0TreeIffMpr (H0DerivTree.axPaste (P := P) r i _)
  let dj : StaticFormula P Ω m :=
    .and (.at i (.dia r (.nom j))) (.at j (.neg (.dia r (.nom i))))
  have hMem : dj ∈ Finset.univ.toList.map fun k ↦
      .and (.at i (.dia r (.nom k))) (.at k (.neg (.dia r (.nom i)))) :=
    List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), rfl⟩
  have hIntro : H0DerivTree (dj.imp (StaticFormula.bigOr (Finset.univ : Finset Ω) fun k ↦
      .and (.at i (.dia r (.nom k))) (.at k (.neg (.dia r (.nom i)))))) := by
    rw [StaticFormula.bigOr_def]
    exact h0TreeOrIntroList _ dj hMem
  have hNotDj : H0DerivTree (.neg dj) :=
    .mp (.mp (.mp (.taut fun w ↦ by
      simp only [StaticFormula.propEval_imp, StaticFormula.propEval_neg, StaticFormula.propEval_at]
      cases w (.at i (.dia r (.neg (.dia r (.nom i))))) <;>
        cases (StaticFormula.bigOr (P := P) Finset.univ fun k ↦
          .and (.at i (.dia r (.nom k))) (.at k (.neg (.dia r (.nom i))))).propEval w <;>
        cases dj.propEval w <;> rfl) hNegAt) hPaste) hIntro
  have hSelfJ : H0DerivTree
      ((StaticFormula.neg (.at j (.dia r (.nom i))) : StaticFormula P Ω m).iff
        (.at j (.neg (.dia r (.nom i))))) :=
    .axSelf j (.dia r (.nom i))
  refine ⟨.mp (.mp (.taut fun w ↦ ?_) hNotDj) hSelfJ⟩
  simp only [dj, StaticFormula.propEval_imp, StaticFormula.propEval_iff,
    StaticFormula.propEval_neg, StaticFormula.propEval_and, StaticFormula.propEval_at]
  cases w (.at i (.dia r (.nom j))) <;> cases w (.at j (.neg (.dia r (.nom i)))) <;>
    cases w (.at j (.dia r (.nom i))) <;> rfl

/-- Provability of the frame axiom conjunction: $\vdash_{H_0} C_{\mathrm{t}}$. -/
theorem h0Provable_frameAxiom :
    H0Provable (StaticFormula.ofPropForm GroundVar.toStatic
      (frameAxiomProp : PropForm (GroundVar P Ω m))) := by
  have hName : H0Provable (StaticFormula.ofPropForm GroundVar.toStatic
      (ctName : PropForm (GroundVar P Ω m))) := by
    let LName : List (PropForm (GroundVar P Ω m)) :=
      (FinEnum.toList Ω).map fun i ↦ .var (.nom i)
    refine ⟨.mp (h0TreeIffMpr (h0TreeOfPropFormDisjListWith (Classical.arbitrary P)
      GroundVar.toStatic LName)) ?_⟩
    have hEq : StaticFormula.disjListWith (Classical.arbitrary P) (LName.map
          (StaticFormula.ofPropFormWith (Classical.arbitrary P) GroundVar.toStatic)) =
        StaticFormula.disjListWith (Classical.arbitrary P)
          ((FinEnum.toList Ω).map (StaticFormula.nom : Ω → StaticFormula P Ω m)) := by
      rw [List.map_map]
      rfl
    rw [hEq]
    exact .axNameWith (Classical.arbitrary P) (FinEnum.toList Ω) FinEnum.mem_toList
  have hDist : H0Provable (StaticFormula.ofPropForm GroundVar.toStatic
      (propConjList (ctDistList : List (PropForm (GroundVar P Ω m))))) := by
    refine h0Provable_ofPropForm_conjList _ fun A hA ↦ ?_
    simp only [ctDistList, List.mem_flatMap, FinEnum.mem_toList, true_and] at hA
    rcases hA with ⟨i, j, hmem⟩
    split_ifs at hmem with hij
    · rcases List.mem_singleton.mp hmem with rfl
      refine ⟨.mp (.mp (.taut fun w ↦ ?_) (.axDist hij)) (.axLocality i (.neg (.nom j)))⟩
      simp only [StaticFormula.propEval_imp, StaticFormula.propEval_iff,
        StaticFormula.propEval_ofPropForm, PropForm.eval_neg, PropForm.eval_and,
        PropForm.eval_var, GroundVar.toStatic, StaticFormula.propEval_neg,
        StaticFormula.propEval_nom, StaticFormula.propEval_at]
      cases w (.nom i) <;> cases w (.nom j) <;> cases w (.at i (.neg (.nom j))) <;> rfl
    · exact False.elim (List.not_mem_nil hmem)
  have hRefl : H0Provable (StaticFormula.ofPropForm GroundVar.toStatic
      (propConjList (ctReflList : List (PropForm (GroundVar P Ω m))))) := by
    refine h0Provable_ofPropForm_conjList _ fun A hA ↦ ?_
    simp only [ctReflList, List.mem_flatMap, List.mem_map, FinEnum.mem_toList,
      mem_thresholdGridList, true_and] at hA
    rcases hA with ⟨i, r, rfl⟩
    have hDne : H0DerivTree
        ((StaticFormula.neg (.neg (.nom i)) : StaticFormula P Ω m).iff (.nom i)) :=
      .taut fun w ↦ by
        simp only [StaticFormula.propEval_iff, StaticFormula.propEval_neg,
          StaticFormula.propEval_nom]
        cases w (.nom i) <;> rfl
    have hBox : H0DerivTree
        ((StaticFormula.box r (.neg (.nom i)) : StaticFormula P Ω m).imp (.neg (.nom i))) :=
      .axT r (.neg (.nom i))
    have hImp : H0DerivTree ((StaticFormula.nom i).imp (.dia r (.nom i))) :=
      .mp (.mp (.taut fun w ↦ by
        simp only [StaticFormula.box_def, StaticContext.plug_neg, StaticContext.plug_dia,
          StaticContext.plug_hole, StaticFormula.propEval_imp, StaticFormula.propEval_iff,
          StaticFormula.propEval_neg, StaticFormula.propEval_dia, StaticFormula.propEval_nom]
        cases w (.dia r (.neg (.neg (.nom i)))) <;> cases w (.dia r (.nom i)) <;>
          cases w (.nom i) <;> rfl) hBox)
        (.repl (.neg (.dia r .hole)) hDne)
    exact ⟨.mp (.mp (.axKAt i _ _) (h0DerivTreeGenAt i hImp)) (.axRefAt i)⟩
  have hSymm : H0Provable (StaticFormula.ofPropForm GroundVar.toStatic
      (propConjList (ctSymmList : List (PropForm (GroundVar P Ω m))))) := by
    refine h0Provable_ofPropForm_conjList _ fun A hA ↦ ?_
    simp only [ctSymmList, List.mem_flatMap, List.mem_map, FinEnum.mem_toList,
      mem_thresholdGridList, true_and] at hA
    rcases hA with ⟨i, j, r, rfl⟩
    rcases h0Provable_relSymm (P := P) i j r with ⟨d1⟩
    rcases h0Provable_relSymm (P := P) j i r with ⟨d2⟩
    refine ⟨.mp (.mp (.taut fun w ↦ ?_) d1) d2⟩
    simp only [StaticFormula.propEval_imp, StaticFormula.propEval_ofPropForm, eval_propIff,
      PropForm.eval_var, GroundVar.toStatic, StaticFormula.propEval_at]
    cases w (.at i (.dia r (.nom j))) <;> cases w (.at j (.dia r (.nom i))) <;> rfl
  have hMono : H0Provable (StaticFormula.ofPropForm GroundVar.toStatic
      (propConjList (ctMonoList : List (PropForm (GroundVar P Ω m))))) := by
    refine h0Provable_ofPropForm_conjList _ fun A hA ↦ ?_
    simp only [ctMonoList, List.mem_flatMap, FinEnum.mem_toList, mem_thresholdGridList,
      true_and] at hA
    rcases hA with ⟨i, j, r, s, hmem⟩
    split_ifs at hmem with hrs
    · rcases List.mem_singleton.mp hmem with rfl
      have hDne : H0DerivTree
          ((StaticFormula.neg (.neg (.nom j)) : StaticFormula P Ω m).iff (.nom j)) :=
        .taut fun w ↦ by
          simp only [StaticFormula.propEval_iff, StaticFormula.propEval_neg,
            StaticFormula.propEval_nom]
          cases w (.nom j) <;> rfl
      have hImp : H0DerivTree ((StaticFormula.dia r (.nom j)).imp (.dia s (.nom j))) :=
        .mp (.mp (.mp (.taut fun w ↦ by
          simp only [StaticFormula.box_def, StaticContext.plug_neg, StaticContext.plug_dia,
            StaticContext.plug_hole, StaticFormula.propEval_imp, StaticFormula.propEval_iff,
            StaticFormula.propEval_neg, StaticFormula.propEval_dia]
          cases w (.dia s (.neg (.neg (.nom j)))) <;> cases w (.dia r (.neg (.neg (.nom j)))) <;>
            cases w (.dia r (.nom j)) <;> cases w (.dia s (.nom j)) <;> rfl)
          (.axMon hrs (.neg (.nom j)))) (.repl (.neg (.dia r .hole)) hDne))
          (.repl (.neg (.dia s .hole)) hDne)
      exact ⟨.mp (.axKAt i _ _) (h0DerivTreeGenAt i hImp)⟩
    · exact False.elim (List.not_mem_nil hmem)
  have hTri : H0Provable (StaticFormula.ofPropForm GroundVar.toStatic
      (propConjList (ctTriList : List (PropForm (GroundVar P Ω m))))) := by
    refine h0Provable_ofPropForm_conjList _ fun A hA ↦ ?_
    simp only [ctTriList, List.mem_flatMap, List.mem_map, FinEnum.mem_toList,
      mem_thresholdGridList, true_and] at hA
    rcases hA with ⟨i, j, k, r, s, rfl⟩
    have hDne : H0DerivTree
        ((StaticFormula.neg (.neg (.nom k)) : StaticFormula P Ω m).iff (.nom k)) :=
      .taut fun w ↦ by
        simp only [StaticFormula.propEval_iff, StaticFormula.propEval_neg,
          StaticFormula.propEval_nom]
        cases w (.nom k) <;> rfl
    have hDneInner : H0DerivTree
        ((StaticFormula.neg (.neg (.dia s (.neg (.neg (.nom k)))))).iff (.dia s (.nom k))) :=
      h0TreeIffTrans (.taut fun w ↦ by
        simp only [StaticContext.plug_dia, StaticContext.plug_hole, StaticFormula.propEval_iff,
          StaticFormula.propEval_neg, StaticFormula.propEval_dia]
        cases w (.dia s (.neg (.neg (.nom k)))) <;> rfl)
        (.repl (.dia s .hole) hDne)
    have hDiaTri : H0DerivTree
        ((StaticFormula.dia r (.dia s (.nom k))).imp (.dia (r ⊕ s) (.nom k))) :=
      .mp (.mp (.mp (.taut fun w ↦ by
        simp only [StaticFormula.box_def, StaticContext.plug_neg, StaticContext.plug_dia,
          StaticContext.plug_hole, StaticFormula.propEval_imp, StaticFormula.propEval_iff,
          StaticFormula.propEval_neg, StaticFormula.propEval_dia]
        cases w (.dia (r ⊕ s) (.neg (.neg (.nom k)))) <;>
          cases w (.dia r (.neg (.neg (.dia s (.neg (.neg (.nom k))))))) <;>
          cases w (.dia r (.dia s (.nom k))) <;>
          cases w (.dia (r ⊕ s) (.nom k)) <;> rfl)
        (.axTri r s (.neg (.nom k))))
        (.repl (.neg (.dia (r ⊕ s) .hole)) hDne))
        (.repl (.neg (.dia r .hole)) hDneInner)
    have hAtTri : H0DerivTree ((StaticFormula.at i (.dia r (.dia s (.nom k)))).imp
        (.at i (.dia (r ⊕ s) (.nom k)))) :=
      .mp (.axKAt i _ _) (h0DerivTreeGenAt i hDiaTri)
    let dj : StaticFormula P Ω m :=
      .and (.at i (.dia r (.nom j))) (.at j (.dia s (.nom k)))
    have hMem : dj ∈ Finset.univ.toList.map fun m' ↦
        .and (.at i (.dia r (.nom m'))) (.at m' (.dia s (.nom k))) :=
      List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), rfl⟩
    have hIntro : H0DerivTree (dj.imp (StaticFormula.bigOr (Finset.univ : Finset Ω) fun m' ↦
        .and (.at i (.dia r (.nom m'))) (.at m' (.dia s (.nom k))))) := by
      rw [StaticFormula.bigOr_def]
      exact h0TreeOrIntroList _ dj hMem
    have hPaste : H0DerivTree ((StaticFormula.bigOr (Finset.univ : Finset Ω) fun m' ↦
        .and (.at i (.dia r (.nom m'))) (.at m' (.dia s (.nom k)))).imp
        (.at i (.dia r (.dia s (.nom k))))) :=
      h0TreeIffMpr (H0DerivTree.axPaste (P := P) r i (.dia s (.nom k)))
    have hImpBig : H0DerivTree (dj.imp (.at i (.dia r (.dia s (.nom k))))) :=
      .mp (.mp (.taut fun w ↦ by
        simp only [StaticFormula.propEval_imp, StaticFormula.propEval_at]
        cases dj.propEval w <;>
          cases (StaticFormula.bigOr (P := P) Finset.univ fun m' ↦
            .and (.at i (.dia r (.nom m'))) (.at m' (.dia s (.nom k)))).propEval w <;>
          cases w (.at i (.dia r (.dia s (.nom k)))) <;> rfl) hIntro) hPaste
    have hAtAndImp : H0DerivTree ((StaticFormula.at i (.dia r (.nom j))).imp
        ((StaticFormula.at j (.dia s (.nom k))).imp (.at i (.dia (r ⊕ s) (.nom k))))) :=
      .mp (.mp (.taut fun w ↦ by
        simp only [dj, StaticFormula.propEval_imp, StaticFormula.propEval_and,
          StaticFormula.propEval_at]
        cases w (.at i (.dia r (.nom j))) <;> cases w (.at j (.dia s (.nom k))) <;>
          cases w (.at i (.dia r (.dia s (.nom k)))) <;>
          cases w (.at i (.dia (r ⊕ s) (.nom k))) <;> rfl) hImpBig) hAtTri
    refine ⟨.mp (.taut fun w ↦ ?_) hAtAndImp⟩
    simp only [StaticFormula.propEval_imp, StaticFormula.propEval_ofPropForm, PropForm.eval_imp,
      PropForm.eval_and, PropForm.eval_var, GroundVar.toStatic, StaticFormula.propEval_at]
    cases w (.at i (.dia r (.nom j))) <;> cases w (.at j (.dia s (.nom k))) <;>
      cases w (.at i (.dia (r ⊕ s) (.nom k))) <;> rfl
  have hBd : H0Provable (StaticFormula.ofPropForm GroundVar.toStatic
      (propConjList (ctBdList : List (PropForm (GroundVar P Ω m))))) := by
    refine h0Provable_ofPropForm_conjList _ fun A hA ↦ ?_
    simp only [ctBdList, List.mem_flatMap, List.mem_map, FinEnum.mem_toList, true_and] at hA
    rcases hA with ⟨i, j, rfl⟩
    exact ⟨.axBd i j⟩
  rcases hName with ⟨d1⟩
  rcases hDist with ⟨d2⟩
  rcases hRefl with ⟨d3⟩
  rcases hSymm with ⟨d4⟩
  rcases hMono with ⟨d5⟩
  rcases hTri with ⟨d6⟩
  rcases hBd with ⟨d7⟩
  refine ⟨.mp (.mp (.mp (.mp (.mp (.mp (.mp (.taut fun w ↦ ?_) d1) d2) d3) d4) d5) d6) d7⟩
  simp only [frameAxiomProp, StaticFormula.propEval_imp, StaticFormula.propEval_ofPropForm,
    PropForm.eval_and]
  cases (ctName : PropForm (GroundVar P Ω m)).eval
    (fun x ↦ (x.toStatic : StaticFormula P Ω m).propEval w) <;>
    cases (propConjList (ctDistList : List (PropForm (GroundVar P Ω m)))).eval
      (fun x ↦ (x.toStatic : StaticFormula P Ω m).propEval w) <;>
    cases (propConjList (ctReflList : List (PropForm (GroundVar P Ω m)))).eval
      (fun x ↦ (x.toStatic : StaticFormula P Ω m).propEval w) <;>
    cases (propConjList (ctSymmList : List (PropForm (GroundVar P Ω m)))).eval
      (fun x ↦ (x.toStatic : StaticFormula P Ω m).propEval w) <;>
    cases (propConjList (ctMonoList : List (PropForm (GroundVar P Ω m)))).eval
      (fun x ↦ (x.toStatic : StaticFormula P Ω m).propEval w) <;>
    cases (propConjList (ctTriList : List (PropForm (GroundVar P Ω m)))).eval
      (fun x ↦ (x.toStatic : StaticFormula P Ω m).propEval w) <;>
    cases (propConjList (ctBdList : List (PropForm (GroundVar P Ω m)))).eval
      (fun x ↦ (x.toStatic : StaticFormula P Ω m).propEval w) <;> rfl

end FrameAxiomProof

section CountermodelConstruction

section CountermodelHelpers

variable {P : Type uP} {Ω : Type uO} {m : ℕ} [FinEnum Ω] [NeZero m]

/-- Canonical static model built from a propositional truth assignment `u : GroundVar P Ω m → Bool`
by setting $A = \Omega$, $V(i) = \{i\}$, $i \in V(p) \iff u(@_i p) = \mathrm{true}$, and
$i \sim_r j \iff u(@_i \langle r \rangle j) = \mathrm{true}$. -/
@[expose] def countermodelOfValuation (u : GroundVar P Ω m → Bool) :
    StaticModel.{uP, uO, uO} P Ω m where
  Agent := Ω
  denote := Equiv.refl Ω
  valAtom p := {i : Ω | u (.atAtom i p) = true}
  rel r := {q : Ω × Ω | u (.atRel q.1 r q.2) = true}

private theorem existsUnique_nom_of_frameAxiom {u : GroundVar P Ω m → Bool}
    (hu : (frameAxiomProp : PropForm (GroundVar P Ω m)).eval u = true) :
    ∃! k : Ω, u (.nom k) = true := by
  simp only [frameAxiomProp, PropForm.eval_and, Bool.and_eq_true] at hu
  rcases (ctName_eval_iff u).mp hu.1 with ⟨k, hk⟩
  refine ⟨k, hk, fun i hi ↦ ?_⟩
  by_contra hik
  exact (ctDistList_eval_iff u).mp hu.2.1 i k hik ⟨hi, hk⟩

private theorem isStaticNetworkModel_countermodelOfValuation {u : GroundVar P Ω m → Bool}
    (hu : (frameAxiomProp : PropForm (GroundVar P Ω m)).eval u = true) :
    IsStaticNetworkModel (countermodelOfValuation u) := by
  rcases existsUnique_nom_of_frameAxiom hu with ⟨k, _, _⟩
  simp only [frameAxiomProp, PropForm.eval_and, Bool.and_eq_true] at hu
  refine
    { finiteAgent := Finite.of_fintype Ω
      nonemptyAgent := ⟨k⟩
      refl := fun r i ↦ (ctReflList_eval_iff u).mp hu.2.2.1 i r
      symm := fun r i j ↦ (ctSymmList_eval_iff u).mp hu.2.2.2.1 i j r
      bounded := fun i j ↦ (ctBdList_eval_iff u).mp hu.2.2.2.2.2.2 i j
      mono := fun hrs i j hij ↦ (ctMonoList_eval_iff u).mp hu.2.2.2.2.1 i j _ _ hrs hij
      triangle := fun r s i j l hij hjl ↦
        (ctTriList_eval_iff u).mp hu.2.2.2.2.2.1 i j l r s hij hjl }

private theorem groundValuationFor_countermodelOfValuation {u : GroundVar P Ω m → Bool}
    (hu : (frameAxiomProp : PropForm (GroundVar P Ω m)).eval u = true)
    {k : Ω} (hk : u (.nom k) = true) :
    groundValuationFor (countermodelOfValuation u) k = u := by
  ext x
  rcases existsUnique_nom_of_frameAxiom hu with ⟨k₀, hk₀, huniq⟩
  have hkk₀ : k = k₀ := huniq k hk
  subst hkk₀
  rcases x with i | ⟨i, p⟩ | ⟨i, r, j⟩
  · dsimp only [groundValuationFor, countermodelOfValuation]
    change @decide (k = i) (Classical.propDecidable _) = u (.nom i)
    by_cases hki : k = i
    · subst hki; simp [hk₀]
    · have hni : u (.nom i) = false := Bool.eq_false_iff.mpr fun hi ↦ hki (huniq i hi).symm
      simp [hki, hni]
  · dsimp only [groundValuationFor, countermodelOfValuation]
    change @decide (u (.atAtom i p) = true) (Classical.propDecidable _) = u (.atAtom i p)
    cases huip : u (.atAtom i p) <;> simp
  · dsimp only [groundValuationFor, countermodelOfValuation]
    change @decide (u (.atRel i r j) = true) (Classical.propDecidable _) = u (.atRel i r j)
    cases huirj : u (.atRel i r j) <;> simp

end CountermodelHelpers

/-- **Theorem 2.4 (`thm:static-completeness`): Soundness and strong completeness of $H_0$**:
for every $\Gamma \cup \{\varphi\} \subseteq \mathcal{L}_0$, $\Gamma \vdash_{H_0} \varphi$ if
and only if $\Gamma \models \varphi$ over static network models. -/
theorem h0Proves_iff_staticConsequence {P : Type uP} {Ω : Type uO} {m : ℕ}
    [Nonempty P] [Fintype Ω] [NeZero m]
    (Γ : Set (StaticFormula P Ω m)) (φ : StaticFormula P Ω m) :
    H0Proves Γ φ ↔ StaticFormula.StaticConsequence Γ φ := by
  let instFE : FinEnum Ω := FinEnum.ofEquiv (Fin (Fintype.card Ω)) (Fintype.equivFin Ω)
  refine ⟨h0Proves_sound, fun hsem ↦ ?_⟩
  by_contra hnot
  let Δ : Set (PropForm (GroundVar P Ω m)) :=
    insert (@frameAxiomProp P Ω m instFE _)
      (insert (@rhoProp P Ω m instFE φ).neg ((@rhoProp P Ω m instFE) '' Γ))
  have hcons : PropForm.IsConsistent Δ := by
    rintro ⟨d⟩
    have hbot0 : H0Proves (StaticFormula.ofPropForm GroundVar.toStatic '' Δ)
        (StaticFormula.bot : StaticFormula P Ω m) :=
      h0Proves_ofPropForm_of_hilbertProves GroundVar.toStatic
        (Δ := Δ) (Γ := StaticFormula.ofPropForm GroundVar.toStatic '' Δ) (A := .bot)
        (fun B hB ↦ H0Proves.hyp ⟨B, hB, rfl⟩) ⟨d⟩
    have hsub : ∀ χ ∈ StaticFormula.ofPropForm GroundVar.toStatic '' Δ,
        H0Proves (insert φ.neg Γ) χ := by
      rintro χ ⟨B, hB, rfl⟩
      rcases Set.mem_insert_iff.mp hB with rfl | hB1
      · exact .thm (@h0Provable_frameAxiom P Ω m _ ‹Fintype Ω› instFE _)
      · rcases Set.mem_insert_iff.mp hB1 with rfl | ⟨γ, hγ, rfl⟩
        · rcases @h0Provable_grounding P Ω m _ ‹Fintype Ω› instFE _ φ with ⟨dg⟩
          let dn := h0TreeOfPropFormNeg (Classical.arbitrary P) GroundVar.toStatic
            (@rhoProp P Ω m instFE φ)
          have himp : H0Provable (φ.neg.imp
              (StaticFormula.ofPropForm GroundVar.toStatic (@rhoProp P Ω m instFE φ).neg)) :=
            ⟨h0TreeIffMp (h0TreeIffTrans (h0TreeNegCongr dg) (h0TreeIffSymm dn))⟩
          exact .mp (.thm himp) (.hyp (Set.mem_insert φ.neg Γ))
        · rcases @h0Provable_grounding P Ω m _ ‹Fintype Ω› instFE _ γ with ⟨dg⟩
          exact .mp (.thm ⟨h0TreeIffMp dg⟩) (.hyp (Set.mem_insert_of_mem φ.neg hγ))
    have hbot1 : H0Proves (insert φ.neg Γ) (StaticFormula.bot : StaticFormula P Ω m) :=
      hbot0.cut_set hsub
    have himpBot : H0Proves Γ (φ.neg.imp StaticFormula.bot) :=
      (h0Proves_imp_iff Γ φ.neg StaticFormula.bot).mp hbot1
    exact hnot (.mp (.thm ⟨.taut fun w ↦ by simp⟩) himpBot)
  rcases (PropForm.isConsistent_iff_isSatisfiable Δ).mp hcons with ⟨u, hu⟩
  rw [PropForm.satisfiesTheory_iff] at hu
  have huFrame : (@frameAxiomProp P Ω m instFE _).eval u = true :=
    hu _ (Set.mem_insert _ _)
  have huPhiNeg : (@rhoProp P Ω m instFE φ).neg.eval u = true :=
    hu _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  rcases @existsUnique_nom_of_frameAxiom P Ω m instFE _ u huFrame with ⟨k, hk, _⟩
  let M := countermodelOfValuation u
  have instM : IsStaticNetworkModel M :=
    @isStaticNetworkModel_countermodelOfValuation P Ω m instFE _ u huFrame
  have hval : groundValuationFor M k = u :=
    @groundValuationFor_countermodelOfValuation P Ω m instFE _ u huFrame k hk
  have hMΓ : ∀ γ ∈ Γ, M.Satisfies k γ := by
    intro γ hγ
    have hkγ := @satisfies_iff_rhoProp_eval P Ω m instFE (countermodelOfValuation u) k γ
    rw [hkγ, hval]
    exact hu (@rhoProp P Ω m instFE γ)
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨γ, hγ, rfl⟩))
  have hMPhi : M.Satisfies k φ := @hsem M instM k hMΓ
  have hkφ := @satisfies_iff_rhoProp_eval P Ω m instFE (countermodelOfValuation u) k φ
  rw [hkφ, hval] at hMPhi
  rw [PropForm.eval_neg, hMPhi] at huPhiNeg
  exact Bool.noConfusion huPhiNeg

end CountermodelConstruction

/-! ### Computable Decision Procedures for $\mathcal{L}_0$ (Corollary 2.5) -/

section Decidability

variable {P : Type uP} {Ω : Type uO} {m : ℕ}

/-- Computable `Finset P` of propositional atoms occurring in a static formula $\varphi$. -/
@[expose] def StaticFormula.atoms [DecidableEq P] : StaticFormula P Ω m → Finset P
  | .atom p => {p}
  | .nom _ => ∅
  | .neg φ => φ.atoms
  | .and φ ψ => φ.atoms ∪ ψ.atoms
  | .dia _ φ => φ.atoms
  | .at _ φ => φ.atoms

/-- Computable deduplicated list of propositional atoms occurring in a static formula $\varphi$. -/
@[expose] def StaticFormula.atomsList [DecidableEq P] : StaticFormula P Ω m → List P
  | .atom p => [p]
  | .nom _ => []
  | .neg φ => φ.atomsList
  | .and φ ψ => (φ.atomsList ++ ψ.atomsList).dedup
  | .dia _ φ => φ.atomsList
  | .at _ φ => φ.atomsList

private theorem StaticFormula.mem_atomsList_iff [DecidableEq P] (φ : StaticFormula P Ω m) (p : P) :
    p ∈ φ.atomsList ↔ p ∈ φ.atoms := by
  induction φ with
  | atom q => simp [StaticFormula.atomsList, StaticFormula.atoms]
  | nom j => simp [StaticFormula.atomsList, StaticFormula.atoms]
  | neg ψ ih => exact ih
  | and ψ χ ih₁ ih₂ =>
    simp [StaticFormula.atomsList, StaticFormula.atoms, List.mem_dedup, ih₁, ih₂]
  | dia _ ψ ih => exact ih
  | «at» _ ψ ih => exact ih

private theorem mem_varSet_tauProp_atAtom [DecidableEq P] [FinEnum Ω]
    (i : Ω) (φ : StaticFormula P Ω m) (j : Ω) (p : P)
    (hp : GroundVar.atAtom j p ∈ (tauProp i φ).varSet) :
    p ∈ φ.atoms := by
  induction φ generalizing i with
  | atom q =>
    simp only [tauProp, PropForm.varSet_var, Set.mem_singleton_iff, GroundVar.atAtom.injEq] at hp
    simp [StaticFormula.atoms, hp.2]
  | nom k =>
    simp only [tauProp] at hp
    split_ifs at hp <;> simp at hp
  | neg ψ ih =>
    rw [tauProp, PropForm.varSet_neg] at hp
    exact ih i hp
  | and ψ χ ih₁ ih₂ =>
    rw [tauProp, PropForm.varSet_and, Set.mem_union] at hp
    exact hp.elim (fun h ↦ Finset.mem_union_left _ (ih₁ i h))
      (fun h ↦ Finset.mem_union_right _ (ih₂ i h))
  | «at» k ψ ih =>
    exact ih k hp
  | dia r ψ ih =>
    rw [tauProp] at hp
    have hmem : ∀ (L : List (PropForm (GroundVar P Ω m))),
        GroundVar.atAtom j p ∈ (propDisjList L).varSet →
        ∃ A ∈ L, GroundVar.atAtom j p ∈ A.varSet := by
      intro L
      induction L with
      | nil => intro hL; simp at hL
      | cons A tl ihL =>
        intro hL
        rw [propDisjList_cons, PropForm.varSet_or, Set.mem_union] at hL
        rcases hL with hA | htl
        · exact ⟨A, List.mem_cons_self, hA⟩
        · rcases ihL htl with ⟨B, hB, hBv⟩
          exact ⟨B, List.mem_cons_of_mem A hB, hBv⟩
    rcases hmem _ hp with ⟨A, hA, hAv⟩
    rcases List.mem_map.mp hA with ⟨k, _, rfl⟩
    rw [PropForm.varSet_and, PropForm.varSet_var, Set.mem_union, Set.mem_singleton_iff] at hAv
    rcases hAv with hEq | hψ
    · cases hEq
    · exact ih k hψ

private theorem mem_varSet_rhoProp_atAtom [DecidableEq P] [FinEnum Ω]
    (φ : StaticFormula P Ω m) (j : Ω) (p : P)
    (hp : GroundVar.atAtom j p ∈ (rhoProp φ).varSet) :
    p ∈ φ.atoms := by
  rw [rhoProp] at hp
  have hmem : ∀ (L : List (PropForm (GroundVar P Ω m))),
      GroundVar.atAtom j p ∈ (propDisjList L).varSet →
      ∃ A ∈ L, GroundVar.atAtom j p ∈ A.varSet := by
    intro L
    induction L with
    | nil => intro hL; simp at hL
    | cons A tl ihL =>
      intro hL
      rw [propDisjList_cons, PropForm.varSet_or, Set.mem_union] at hL
      rcases hL with hA | htl
      · exact ⟨A, List.mem_cons_self, hA⟩
      · rcases ihL htl with ⟨B, hB, hBv⟩
        exact ⟨B, List.mem_cons_of_mem A hB, hBv⟩
  rcases hmem _ hp with ⟨A, hA, hAv⟩
  rcases List.mem_map.mp hA with ⟨i, _, rfl⟩
  rw [PropForm.varSet_and, PropForm.varSet_var, Set.mem_union, Set.mem_singleton_iff] at hAv
  rcases hAv with hEq | hτ
  · cases hEq
  · exact mem_varSet_tauProp_atAtom i φ j p hτ

/-- Computable finite list of ground variables supporting `frameAxiomProp` and `rhoProp φ`
(even when $P$ is infinite). -/
@[expose] def groundSupportList [DecidableEq P] [FinEnum Ω] [NeZero m]
    (φ : StaticFormula P Ω m) : List (GroundVar P Ω m) :=
  ((FinEnum.toList Ω).map GroundVar.nom) ++
  ((FinEnum.toList Ω).flatMap fun i ↦ φ.atomsList.map fun p ↦ GroundVar.atAtom i p) ++
  ((FinEnum.toList Ω).flatMap fun i ↦
    (thresholdGridList m).flatMap fun r ↦
      (FinEnum.toList Ω).map fun j ↦ GroundVar.atRel i r j)

private theorem mem_groundSupportList [DecidableEq P] [FinEnum Ω] [NeZero m]
    (φ : StaticFormula P Ω m) (x : GroundVar P Ω m)
    (hx : x ∈ ((frameAxiomProp : PropForm (GroundVar P Ω m)).and (rhoProp φ)).varSet) :
    x ∈ groundSupportList φ := by
  rcases x with i | ⟨i, p⟩ | ⟨i, r, j⟩
  · simp [groundSupportList, FinEnum.mem_toList]
  · refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [List.mem_flatMap, List.mem_map, FinEnum.mem_toList, true_and,
      StaticFormula.mem_atomsList_iff]
    refine ⟨i, p, ?_, rfl⟩
    rw [PropForm.varSet_and, Set.mem_union] at hx
    rcases hx with hFrame | hRho
    · exfalso
      have hDisj : ∀ (L : List (PropForm (GroundVar P Ω m))),
          (∀ A ∈ L, GroundVar.atAtom i p ∉ A.varSet) →
          GroundVar.atAtom i p ∉ (propDisjList L).varSet := by
        intro L
        induction L with
        | nil => intro _ hmem; simp at hmem
        | cons A tl ih =>
          intro hL hmem
          rw [propDisjList_cons, PropForm.varSet_or, Set.mem_union] at hmem
          exact hmem.elim (hL A List.mem_cons_self)
            (ih (fun B hB ↦ hL B (List.mem_cons_of_mem A hB)))
      have hNoAt : ∀ A ∈
          (ctDistList ++ ctReflList ++ ctSymmList ++ ctMonoList ++ ctTriList ++ ctBdList :
            List (PropForm (GroundVar P Ω m))),
          GroundVar.atAtom i p ∉ A.varSet := by
        intro A hA
        simp only [List.mem_append, ctDistList, ctReflList, ctSymmList,
          ctMonoList, ctTriList, ctBdList, List.mem_flatMap, List.mem_map, FinEnum.mem_toList,
          mem_thresholdGridList, true_and] at hA
        rcases hA with (((((⟨a, b, hab⟩ | ⟨a, r', rfl⟩) | ⟨a, b, r', rfl⟩) |
            ⟨a, b, r', s', hrs⟩) | ⟨a, b, c, r', s', rfl⟩) | ⟨a, b, rfl⟩)
        · split_ifs at hab
          · rcases List.mem_singleton.mp hab with rfl; simp
          · exact False.elim (List.not_mem_nil hab)
        · simp
        · simp [propIff]
        · split_ifs at hrs
          · rcases List.mem_singleton.mp hrs with rfl; simp
          · exact False.elim (List.not_mem_nil hrs)
        · simp
        · simp
      have hConj : ∀ (L : List (PropForm (GroundVar P Ω m))),
          (∀ A ∈ L, GroundVar.atAtom i p ∉ A.varSet) →
          GroundVar.atAtom i p ∉ (propConjList L).varSet := by
        intro L
        induction L with
        | nil => intro _ hmem; simp at hmem
        | cons A tl ih =>
          intro hL hmem
          rw [propConjList_cons, PropForm.varSet_and, Set.mem_union] at hmem
          exact hmem.elim (hL A List.mem_cons_self)
            (ih (fun B hB ↦ hL B (List.mem_cons_of_mem A hB)))
      simp only [frameAxiomProp, PropForm.varSet_and, Set.mem_union] at hFrame
      rcases hFrame with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · refine hDisj _ (fun A hA ↦ ?_) h1
        rcases List.mem_map.mp hA with ⟨k, _, rfl⟩
        simp
      · exact hConj _ (fun A hA ↦ hNoAt A (by simp [hA])) h2
      · exact hConj _ (fun A hA ↦ hNoAt A (by simp [hA])) h3
      · exact hConj _ (fun A hA ↦ hNoAt A (by simp [hA])) h4
      · exact hConj _ (fun A hA ↦ hNoAt A (by simp [hA])) h5
      · exact hConj _ (fun A hA ↦ hNoAt A (by simp [hA])) h6
      · exact hConj _ (fun A hA ↦ hNoAt A (by simp [hA])) h7
    · exact mem_varSet_rhoProp_atAtom φ i p hRho
  · refine List.mem_append_right _ ?_
    simp only [List.mem_flatMap, List.mem_map, FinEnum.mem_toList, mem_thresholdGridList,
      true_and]
    exact ⟨i, r, j, rfl⟩

private theorem propForm_eval_eq_of_eq_on_varSet {α : Type*} (A : PropForm α) (u v : α → Bool)
    (h : ∀ x ∈ A.varSet, u x = v x) : A.eval u = A.eval v := by
  induction A with
  | var x => exact h x (Set.mem_singleton x)
  | bot => rfl
  | imp B C ihB ihC =>
    simp only [PropForm.eval_imp]
    rw [ihB (fun x hx ↦ h x (Set.mem_union_left _ hx)),
      ihC (fun x hx ↦ h x (Set.mem_union_right _ hx))]

/-- Boolean truth-table search over a finite variable list `L : List α`. -/
@[expose] def existsEvalList {α : Type*} [DecidableEq α] (f : (α → Bool) → Bool) : List α → Bool
  | [] => f (fun _ ↦ false)
  | x :: xs =>
    existsEvalList (fun v ↦ f (fun y ↦ if y = x then true else v y)) xs ||
    existsEvalList (fun v ↦ f (fun y ↦ if y = x then false else v y)) xs

private theorem existsEvalList_eq_true_iff {α : Type*} [DecidableEq α] (f : (α → Bool) → Bool)
    (L : List α) (hsupp : ∀ u v : α → Bool, (∀ x ∈ L, u x = v x) → f u = f v) :
    existsEvalList f L = true ↔ ∃ u : α → Bool, f u = true := by
  induction L generalizing f with
  | nil =>
    simp only [existsEvalList]
    refine ⟨fun h ↦ ⟨fun _ ↦ false, h⟩, fun ⟨u, hu⟩ ↦ ?_⟩
    rw [hsupp (fun _ ↦ false) u fun _ hx ↦ False.elim (List.not_mem_nil hx)]
    exact hu
  | cons x xs ih =>
    simp only [existsEvalList, Bool.or_eq_true]
    have hT : ∀ u v : α → Bool, (∀ z ∈ xs, u z = v z) →
        f (fun y ↦ if y = x then true else u y) = f (fun y ↦ if y = x then true else v y) := by
      intro u v huv
      refine hsupp _ _ fun y hy ↦ ?_
      rcases List.mem_cons.mp hy with rfl | hys
      · simp
      · split_ifs
        · rfl
        · exact huv y hys
    have hF : ∀ u v : α → Bool, (∀ z ∈ xs, u z = v z) →
        f (fun y ↦ if y = x then false else u y) = f (fun y ↦ if y = x then false else v y) := by
      intro u v huv
      refine hsupp _ _ fun y hy ↦ ?_
      rcases List.mem_cons.mp hy with rfl | hys
      · simp
      · split_ifs
        · rfl
        · exact huv y hys
    rw [ih _ hT, ih _ hF]
    refine ⟨?_, fun ⟨u, hu⟩ ↦ ?_⟩
    · rintro (⟨u, hu⟩ | ⟨u, hu⟩)
      · exact ⟨_, hu⟩
      · exact ⟨_, hu⟩
    · cases hux : u x
      · refine Or.inr ⟨u, ?_⟩
        convert hu using 2
        ext y
        split_ifs with hyx
        · exact hyx ▸ hux.symm
        · rfl
      · refine Or.inl ⟨u, ?_⟩
        convert hu using 2
        ext y
        split_ifs with hyx
        · exact hyx ▸ hux.symm
        · rfl

/-- Computable decision procedure for static satisfiability of $\varphi \in \mathcal{L}_0$
(works even when $P$ is infinite). -/
@[expose] def decideStaticSatisfiable [DecidableEq P] [FinEnum Ω] [NeZero m]
    (φ : StaticFormula P Ω m) : Bool :=
  existsEvalList
    (fun u ↦ ((frameAxiomProp : PropForm (GroundVar P Ω m)).and (rhoProp φ)).eval u)
    (groundSupportList φ)

/-- Computable decision procedure for static validity of $\varphi \in \mathcal{L}_0$
(works even when $P$ is infinite). -/
@[expose] def decideStaticValid [DecidableEq P] [FinEnum Ω] [NeZero m]
    (φ : StaticFormula P Ω m) : Bool :=
  !decideStaticSatisfiable (.neg φ)

/-- Reduction of static satisfiability to propositional satisfiability of
$C_{\mathrm{t}} \land \rho_\varphi$. -/
theorem staticSatisfiable_iff_exists_eval [Nonempty P] [FinEnum Ω] [NeZero m]
    (φ : StaticFormula P Ω m) :
    StaticFormula.StaticSatisfiable φ ↔
      ∃ u : GroundVar P Ω m → Bool,
        ((frameAxiomProp : PropForm (GroundVar P Ω m)).and (rhoProp φ)).eval u = true := by
  refine ⟨fun ⟨M, instM, a, ha⟩ ↦ ⟨groundValuationFor M a, ?_⟩, fun ⟨u, hu⟩ ↦ ?_⟩
  · rw [PropForm.eval_and, Bool.and_eq_true]
    refine ⟨?_, (satisfies_iff_rhoProp_eval M a φ).mp ha⟩
    rcases h0Provable_frameAxiom (P := P) (Ω := Ω) (m := m) with ⟨d⟩
    have hsat := h0DerivTree_sound d M a
    rw [StaticFormula.satisfies_iff_propEval, StaticFormula.propEval_ofPropForm] at hsat
    have hEq : (fun x : GroundVar P Ω m ↦
        (x.toStatic : StaticFormula P Ω m).propEval
          (fun ψ ↦ @decide (M.Satisfies a ψ) (Classical.propDecidable _))) =
        groundValuationFor M a := by
      ext x
      rcases x with i | ⟨i, p⟩ | ⟨i, r, j⟩ <;>
        simp [GroundVar.toStatic, groundValuationFor]
    rwa [hEq] at hsat
  · rw [PropForm.eval_and, Bool.and_eq_true] at hu
    rcases existsUnique_nom_of_frameAxiom hu.1 with ⟨k, hk, _⟩
    let M := countermodelOfValuation u
    have instM : IsStaticNetworkModel M := isStaticNetworkModel_countermodelOfValuation hu.1
    refine ⟨M, instM, k, ?_⟩
    have hkφ := satisfies_iff_rhoProp_eval (countermodelOfValuation u) k φ
    rw [hkφ, groundValuationFor_countermodelOfValuation hu.1 hk]
    exact hu.2

/-- **Corollary 2.5 (`cor:static-decidability`), satisfiability**:
`decideStaticSatisfiable φ = true` iff $\varphi$ is satisfiable over static network models. -/
theorem decideStaticSatisfiable_eq_true_iff [DecidableEq P] [Nonempty P] [FinEnum Ω] [NeZero m]
    (φ : StaticFormula P Ω m) :
    decideStaticSatisfiable φ = true ↔ StaticFormula.StaticSatisfiable φ := by
  rw [decideStaticSatisfiable, existsEvalList_eq_true_iff, ← staticSatisfiable_iff_exists_eval]
  intro u v huv
  exact propForm_eval_eq_of_eq_on_varSet _ u v
    fun x hx ↦ huv x (mem_groundSupportList φ x hx)

/-- **Corollary 2.5 (`cor:static-decidability`), validity**: `decideStaticValid φ = true` if and
only if $\varphi$ is valid over static network models. -/
theorem decideStaticValid_eq_true_iff [DecidableEq P] [Nonempty P] [FinEnum Ω] [NeZero m]
    (φ : StaticFormula P Ω m) :
    decideStaticValid φ = true ↔ StaticFormula.StaticValid φ := by
  rw [decideStaticValid, Bool.not_eq_true',
    StaticFormula.staticValid_iff_not_staticSatisfiable_neg,
    ← decideStaticSatisfiable_eq_true_iff (.neg φ)]
  cases decideStaticSatisfiable (.neg φ) <;> simp

/-- Computable `DecidablePred` instance for `StaticFormula.StaticSatisfiable` via truth-table
search. -/
instance decidableStaticSatisfiable [DecidableEq P] [Nonempty P] [FinEnum Ω] [NeZero m] :
    DecidablePred (StaticFormula.StaticSatisfiable (P := P) (Ω := Ω) (m := m)) :=
  fun φ ↦
    decidable_of_iff (decideStaticSatisfiable φ = true) (decideStaticSatisfiable_eq_true_iff φ)

/-- Computable `DecidablePred` instance for `StaticFormula.StaticValid` via truth-table
search. -/
instance decidableStaticValid [DecidableEq P] [Nonempty P] [FinEnum Ω] [NeZero m] :
    DecidablePred (StaticFormula.StaticValid (P := P) (Ω := Ω) (m := m)) :=
  fun φ ↦ decidable_of_iff (decideStaticValid φ = true) (decideStaticValid_eq_true_iff φ)

end Decidability

end FrameAxiomAndCompleteness

end Papers.arxiv_2609_21565
