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

public import Papers.arxiv_2608_07203.Defs
public import Papers.arxiv_2608_07203.S4Completeness
public import Papers.arxiv_2608_07203.BBICompleteness

/-!
# Gödel-Style Embedding of S4 into BBI

This module formalizes Section 3 of Daniele Sansoni and Ranald Clouston, "Embedding Modal Logics
into Logics of Bunched Implications" (`arXiv:2608.07203v1`), establishing soundness, reverse
translation soundness, a counterexample and sharp modal-erasure characterization for the
cancellation claim on `toModal ∘ toBBI`, and full faithfulness of `toBBI` for arbitrary axiomatic
extensions of S4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Syntactic helpers: `ModalDerives.top_intro`, `ModalDerives.id_imp`,
  `ModalDerives.iff_intro`, `modal_nec_iff_cong`, `modal_dia_iff_cong`, `BBIExtDerives.top_intro`,
  `BBIExtDerives.id_imp`, `BBIExtDerives.imp_trans`, `BBIExtDerives.iff_intro`, `bbi_sep_top_top`.
- Embedding soundness: `toBBI_sound_ext`, `toBBI_sound`.
- Reverse translation soundness: `toModal_sound_ext`, `toModal_sound`.
- Cancellation analysis and counterexamples: `stripModal`,
  `toModal_toBBI_iff_stripModal`, `s4_toModal_toBBI_iff_stripModal`,
  `not_s4_toModal_toBBI_iff`, `not_s4_box_or_self_iff_box`, `not_modal_toModal_toBBI_Ax_elim`.
- Faithfulness and equivalence: `toBBI_faithful_ext`, `toBBI_faithful`, `toBBI_iff_ext`,
  `toBBI_iff`.

## Source correspondence

- `main_archive_version.tex` (Section 3, Theorem 3.2, L315–321): `toBBI_sound_ext`, `toBBI_sound`
  (correcting the source typographical conclusion $\vdash_{\mathbf{S4}} t(\alpha)$ to
  $\vdash_{\mathbf{BBI}} t(\alpha)$).
- `main_archive_version.tex` (Section 3, Proposition 3.3, L329–332, proof L365–412):
  `toModal_sound_ext`, `toModal_sound`.
- `main_archive_version.tex` (Section 3, Proposition 3.4, L334–337, proof L414–436): formalizing
  both the valid modal-erasure equivalence `toModal_toBBI_iff_stripModal` and Lean counterexamples
  `not_s4_toModal_toBBI_iff` and `not_s4_box_or_self_iff_box` refuting the false claim
  $\vdash_{\mathbf{S4}} \Box\beta \lor \beta \leftrightarrow \Box\beta$ at L431.
- `main_archive_version.tex` (Section 3, Theorem 3.5, L341–346): `toBBI_faithful_ext`,
  `toBBI_faithful`, `toBBI_iff_ext`, `toBBI_iff`, proved unconditionally via S4 canonical-model
  completeness, rooted preorder resource frames, and BBI model soundness.

## Formalization Notes

Proposition 3.4 (`main_archive_version.tex` L334–337, proof L431) asserts
that $\vdash_{\mathbf{S4}} \alpha \leftrightarrow [t(\alpha)]'$ for every modal formula $\alpha$,
concluding at L431 from $\Box\beta \to \beta$ that $\vdash_{\mathbf{S4}} \Box\beta \lor \beta$
$\leftrightarrow \Box\beta$. In fact $\Box\beta \to \beta$ implies $\Box\beta \lor \beta$
$\leftrightarrow \beta$, so $[t(\alpha)]'$ is S4-equivalent to the modal-free erasure
`stripModal α` (`toModal_toBBI_iff_stripModal`) rather than $\alpha$, and
`not_s4_toModal_toBBI_iff` refutes Proposition 3.4 at $\alpha = \Box p_0$ on a 2-world S4 model.
Faithfulness (`toBBI_faithful_ext`, `toBBI_faithful`) nonetheless holds and is proved via S4
canonical-model completeness, rooted preorder resource frames (`ResourceFrame.ofRootedPreorder`),
and BBI model soundness (`BBIExtDerives.validInModel`).
-/

public section

namespace Papers.arxiv_2608_07203

universe u w

section SyntacticHelpers

namespace ModalDerives

variable {K : Type u} {Ax : Set (ModalFormula K)}

/-- Derivation of $\top$ in `ModalDerives Ax`. -/
theorem top_intro : ModalDerives Ax (.top : ModalFormula K) :=
  .cpc .top_intro

/-- Reflexivity of material implication $\varphi \to \varphi$ in `ModalDerives Ax`. -/
theorem id_imp (φ : ModalFormula K) : ModalDerives Ax (φ.imp φ) :=
  of_propTaut (fun _ ↦ by simp)

/-- Introduction rule for `modalIff` from both implications in `ModalDerives Ax`. -/
theorem iff_intro {φ ψ : ModalFormula K}
    (h1 : ModalDerives Ax (φ.imp ψ)) (h2 : ModalDerives Ax (ψ.imp φ)) :
    ModalDerives Ax (modalIff φ ψ) := by
  have step : ModalDerives Ax ((φ.imp ψ).imp ((ψ.imp φ).imp (modalIff φ ψ))) :=
    of_propTaut (fun v ↦ by
      simp only [eval_toPropForm_imp, eval_toPropForm_modalIff]
      cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;> rfl)
  exact .mp (.mp step h1) h2

/-- Left implication extraction from `modalIff φ ψ` in `ModalDerives Ax`. -/
theorem iff_left {φ ψ : ModalFormula K} (h : ModalDerives Ax (modalIff φ ψ)) :
    ModalDerives Ax (φ.imp ψ) :=
  .mp (.cpc (.and_left _ _)) h

/-- Right implication extraction from `modalIff φ ψ` in `ModalDerives Ax`. -/
theorem iff_right {φ ψ : ModalFormula K} (h : ModalDerives Ax (modalIff φ ψ)) :
    ModalDerives Ax (ψ.imp φ) :=
  .mp (.cpc (.and_right _ _)) h

end ModalDerives

/-- Biconditional congruence for necessity $\Box$ in `ModalDerives Ax`. -/
theorem modal_nec_iff_cong {K : Type u} {Ax : Set (ModalFormula K)} {α β : ModalFormula K}
    (h : ModalDerives Ax (modalIff α β)) : ModalDerives Ax (modalIff α.box β.box) :=
  ModalDerives.iff_intro
    (.mp (.axK α β) (.nec (ModalDerives.iff_left h)))
    (.mp (.axK β α) (.nec (ModalDerives.iff_right h)))

/-- Biconditional congruence for negation $\neg$ in `ModalDerives Ax`. -/
theorem modal_neg_iff_cong {K : Type u} {Ax : Set (ModalFormula K)} {α β : ModalFormula K}
    (h : ModalDerives Ax (modalIff α β)) : ModalDerives Ax (modalIff α.neg β.neg) := by
  have step : ModalDerives Ax ((modalIff α β).imp (modalIff α.neg β.neg)) :=
    ModalDerives.of_propTaut (fun v ↦ by
      simp only [ModalDerives.eval_toPropForm_imp, ModalDerives.eval_toPropForm_modalIff,
        ModalDerives.eval_toPropForm_neg]
      cases (ModalDerives.toPropForm α).eval v <;>
        cases (ModalDerives.toPropForm β).eval v <;> rfl)
  exact .mp step h

private lemma modal_binOp_iff_cong {K : Type u} {Ax : Set (ModalFormula K)}
    (op : ModalFormula K → ModalFormula K → ModalFormula K) (bop : Bool → Bool → Bool)
    (hop : ∀ (v : ModalFormula K → Bool) (a b : ModalFormula K),
      (ModalDerives.toPropForm (op a b)).eval v =
        bop ((ModalDerives.toPropForm a).eval v) ((ModalDerives.toPropForm b).eval v))
    {α₁ α₂ β₁ β₂ : ModalFormula K}
    (h1 : ModalDerives Ax (modalIff α₁ α₂)) (h2 : ModalDerives Ax (modalIff β₁ β₂)) :
    ModalDerives Ax (modalIff (op α₁ β₁) (op α₂ β₂)) := by
  have step :
      ModalDerives Ax ((modalIff α₁ α₂).imp ((modalIff β₁ β₂).imp
        (modalIff (op α₁ β₁) (op α₂ β₂)))) :=
    ModalDerives.of_propTaut (fun v ↦ by
      simp only [ModalDerives.eval_toPropForm_imp, ModalDerives.eval_toPropForm_modalIff, hop]
      cases (ModalDerives.toPropForm α₁).eval v <;>
        cases (ModalDerives.toPropForm α₂).eval v <;>
        cases (ModalDerives.toPropForm β₁).eval v <;>
        cases (ModalDerives.toPropForm β₂).eval v <;> simp)
  exact .mp (.mp step h1) h2

/-- Biconditional congruence for conjunction $\land$ in `ModalDerives Ax`. -/
theorem modal_and_iff_cong {K : Type u} {Ax : Set (ModalFormula K)}
    {α₁ α₂ β₁ β₂ : ModalFormula K}
    (h1 : ModalDerives Ax (modalIff α₁ α₂)) (h2 : ModalDerives Ax (modalIff β₁ β₂)) :
    ModalDerives Ax (modalIff (α₁.and β₁) (α₂.and β₂)) :=
  modal_binOp_iff_cong .and (· && ·) ModalDerives.eval_toPropForm_and h1 h2

/-- Biconditional congruence for disjunction $\lor$ in `ModalDerives Ax`. -/
theorem modal_or_iff_cong {K : Type u} {Ax : Set (ModalFormula K)}
    {α₁ α₂ β₁ β₂ : ModalFormula K}
    (h1 : ModalDerives Ax (modalIff α₁ α₂)) (h2 : ModalDerives Ax (modalIff β₁ β₂)) :
    ModalDerives Ax (modalIff (α₁.or β₁) (α₂.or β₂)) :=
  modal_binOp_iff_cong .or (· || ·) ModalDerives.eval_toPropForm_or h1 h2

/-- Biconditional congruence for implication $\to$ in `ModalDerives Ax`. -/
theorem modal_imp_iff_cong {K : Type u} {Ax : Set (ModalFormula K)}
    {α₁ α₂ β₁ β₂ : ModalFormula K}
    (h1 : ModalDerives Ax (modalIff α₁ α₂)) (h2 : ModalDerives Ax (modalIff β₁ β₂)) :
    ModalDerives Ax (modalIff (α₁.imp β₁) (α₂.imp β₂)) :=
  modal_binOp_iff_cong ModalFormula.imp (fun x y ↦ !x || y)
    ModalDerives.eval_toPropForm_imp h1 h2

/-- Biconditional congruence for possibility $\Diamond$ in `ModalDerives Ax`. -/
theorem modal_dia_iff_cong {K : Type u} {Ax : Set (ModalFormula K)} {α β : ModalFormula K}
    (h : ModalDerives Ax (modalIff α β)) : ModalDerives Ax (modalIff α.dia β.dia) := by
  have hdual : ModalDerives Ax (modalIff α.neg.box.neg β.neg.box.neg) :=
    modal_neg_iff_cong (modal_nec_iff_cong (modal_neg_iff_cong h))
  have hα : ModalDerives Ax (modalIff α.dia α.neg.box.neg) :=
    ModalDerives.iff_intro (.axDia_mp α) (.axDia_mpr α)
  have hβ : ModalDerives Ax (modalIff β.neg.box.neg β.dia) :=
    ModalDerives.iff_intro (.axDia_mpr β) (.axDia_mp β)
  exact ModalDerives.iff_trans hα (ModalDerives.iff_trans hdual hβ)

namespace BBIExtDerives

variable {K : Type u} {Ax : Set (BBIFormula K)}

/-- Derivation of $\top$ in `BBIExtDerives Ax`. -/
theorem top_intro : BBIExtDerives Ax (.top : BBIFormula K) :=
  .cpc .top_intro

/-- Reflexivity of material implication $\varphi \to \varphi$ in `BBIExtDerives Ax`. -/
theorem id_imp (φ : BBIFormula K) : BBIExtDerives Ax (φ.imp φ) :=
  of_propTaut (fun _ ↦ by simp)

/-- Transitivity of material implication in `BBIExtDerives Ax`. -/
theorem imp_trans {φ ψ χ : BBIFormula K}
    (h1 : BBIExtDerives Ax (φ.imp ψ)) (h2 : BBIExtDerives Ax (ψ.imp χ)) :
    BBIExtDerives Ax (φ.imp χ) := by
  have step : BBIExtDerives Ax ((φ.imp ψ).imp ((ψ.imp χ).imp (φ.imp χ))) :=
    of_propTaut (fun v ↦ by
      simp only [eval_toPropForm_imp]
      cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;>
        cases (toPropForm χ).eval v <;> rfl)
  exact .mp (.mp step h1) h2

/-- Introduction rule for `BBIFormula.iff` from both implications in `BBIExtDerives Ax`. -/
theorem iff_intro {φ ψ : BBIFormula K}
    (h1 : BBIExtDerives Ax (φ.imp ψ)) (h2 : BBIExtDerives Ax (ψ.imp φ)) :
    BBIExtDerives Ax (φ.iff ψ) := by
  have step : BBIExtDerives Ax ((φ.imp ψ).imp ((ψ.imp φ).imp (φ.iff ψ))) :=
    of_propTaut (fun v ↦ by
      simp only [eval_toPropForm_imp, eval_toPropForm_iff]
      cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;> rfl)
  exact .mp (.mp step h1) h2

/-- Left implication extraction from `φ.iff ψ` in `BBIExtDerives Ax`. -/
theorem iff_left {φ ψ : BBIFormula K} (h : BBIExtDerives Ax (φ.iff ψ)) :
    BBIExtDerives Ax (φ.imp ψ) :=
  .mp (.cpc (.and_left _ _)) h

/-- Right implication extraction from `φ.iff ψ` in `BBIExtDerives Ax`. -/
theorem iff_right {φ ψ : BBIFormula K} (h : BBIExtDerives Ax (φ.iff ψ)) :
    BBIExtDerives Ax (ψ.imp φ) :=
  .mp (.cpc (.and_right _ _)) h

/-- Reverse associativity $((\varphi * \psi) * \chi) \to (\varphi * (\psi * \chi))$ in
`BBIExtDerives Ax`. -/
theorem sep_assoc_rev (φ ψ χ : BBIFormula K) :
    BBIExtDerives Ax (((φ.sepConj ψ).sepConj χ).imp (φ.sepConj (ψ.sepConj χ))) :=
  imp_trans (.b3 _ χ)
    (imp_trans (.sep_mono (id_imp χ) (.b3 φ ψ))
      (imp_trans (.b4 χ ψ φ)
        (imp_trans (.b3 _ φ) (.sep_mono (id_imp φ) (.b3 χ ψ)))))

/-- Derivation of $(\top * \top) \to \top$ in `BBIExtDerives Ax`. -/
theorem sep_top_top_imp_top :
    BBIExtDerives Ax ((BBIFormula.sepConj .top .top).imp .top) :=
  of_propTaut (fun _ ↦ by simp)

/-- Derivation of $\top \to (\top * \top)$ in `BBIExtDerives Ax`. -/
theorem top_imp_sep_top_top :
    BBIExtDerives Ax ((.top : BBIFormula K).imp (.sepConj .top .top)) :=
  imp_trans (.b1 .top) (.sep_mono (of_propTaut (fun _ ↦ by simp)) (id_imp .top))

end BBIExtDerives

/-- Derivation of $(\top * \top) \leftrightarrow \top$ in `BBIExtDerives Ax`. -/
theorem bbi_sep_top_top {K : Type u} {Ax : Set (BBIFormula K)} :
    BBIExtDerives Ax ((BBIFormula.sepConj .top .top).iff .top) :=
  BBIExtDerives.iff_intro BBIExtDerives.sep_top_top_imp_top BBIExtDerives.top_imp_sep_top_top

end SyntacticHelpers

section TranslationSoundness

private lemma classicalAxiom_toBBI {K : Type u} {φ : ModalFormula K}
    (h : ClassicalAxiom .top .bot .neg .and .or φ) :
    ClassicalAxiom .top .bot .neg .and .or (toBBI φ) := by
  cases h with
  | k ψ χ => simpa only [toBBI_or, toBBI_neg] using .k (toBBI ψ) (toBBI χ)
  | s ψ χ δ => simpa only [toBBI_or, toBBI_neg] using .s (toBBI ψ) (toBBI χ) (toBBI δ)
  | dne ψ => simpa only [toBBI_or, toBBI_neg] using .dne (toBBI ψ)
  | top_intro => simpa only [toBBI_top] using .top_intro
  | bot_elim ψ => simpa only [toBBI_or, toBBI_neg, toBBI_bot] using .bot_elim (toBBI ψ)
  | and_intro ψ χ =>
    simpa only [toBBI_or, toBBI_neg, toBBI_and] using .and_intro (toBBI ψ) (toBBI χ)
  | and_left ψ χ =>
    simpa only [toBBI_or, toBBI_neg, toBBI_and] using .and_left (toBBI ψ) (toBBI χ)
  | and_right ψ χ =>
    simpa only [toBBI_or, toBBI_neg, toBBI_and] using .and_right (toBBI ψ) (toBBI χ)
  | or_left ψ χ => simpa only [toBBI_or, toBBI_neg] using .or_left (toBBI ψ) (toBBI χ)
  | or_right ψ χ => simpa only [toBBI_or, toBBI_neg] using .or_right (toBBI ψ) (toBBI χ)
  | or_elim ψ χ δ =>
    simpa only [toBBI_or, toBBI_neg] using .or_elim (toBBI ψ) (toBBI χ) (toBBI δ)
  | neg_imp ψ => simpa only [toBBI_or, toBBI_neg, toBBI_bot] using .neg_imp (toBBI ψ)
  | imp_neg ψ => simpa only [toBBI_or, toBBI_neg, toBBI_bot] using .imp_neg (toBBI ψ)

/-- Soundness of the translation `toBBI` for arbitrary axiomatic extensions of S4: if
`ModalDerives Ax φ`, then `BBIExtDerives (toBBI '' Ax) (toBBI φ)`. -/
theorem toBBI_sound_ext {K : Type u} {Ax : Set (ModalFormula K)} {φ : ModalFormula K}
    (h : ModalDerives Ax φ) : BBIExtDerives (toBBI '' Ax) (toBBI φ) := by
  induction h with
  | cpc hc => exact .cpc (classicalAxiom_toBBI hc)
  | ax_mem hm => exact .ax_mem (Set.mem_image_of_mem toBBI hm)
  | axK ψ χ =>
    simp only [toBBI_imp, toBBI_box]
    let A := toBBI ψ
    let B := toBBI χ
    let X := BBIFormula.magicWand .top (A.imp B)
    let Y := BBIFormula.magicWand .top A
    have hX : BBIExtDerives (toBBI '' Ax) ((X.sepConj .top).imp (A.imp B)) :=
      .wand1 (BBIExtDerives.id_imp X)
    have hY : BBIExtDerives (toBBI '' Ax) ((Y.sepConj .top).imp A) :=
      .wand1 (BBIExtDerives.id_imp Y)
    have hPX : BBIExtDerives (toBBI '' Ax) (((X.and Y).sepConj .top).imp (X.sepConj .top)) :=
      .sep_mono (.cpc (.and_left X Y)) (BBIExtDerives.id_imp .top)
    have hPY : BBIExtDerives (toBBI '' Ax) (((X.and Y).sepConj .top).imp (Y.sepConj .top)) :=
      .sep_mono (.cpc (.and_right X Y)) (BBIExtDerives.id_imp .top)
    have hP_imp : BBIExtDerives (toBBI '' Ax) (((X.and Y).sepConj .top).imp (A.imp B)) :=
      BBIExtDerives.imp_trans hPX hX
    have hP_A : BBIExtDerives (toBBI '' Ax) (((X.and Y).sepConj .top).imp A) :=
      BBIExtDerives.imp_trans hPY hY
    have hcomb : BBIExtDerives (toBBI '' Ax)
        ((((X.and Y).sepConj .top).imp (A.imp B)).imp
          ((((X.and Y).sepConj .top).imp A).imp (((X.and Y).sepConj .top).imp B))) :=
      BBIExtDerives.of_propTaut (fun v ↦ by
        simp only [BBIExtDerives.eval_toPropForm_imp]
        cases (BBIExtDerives.toPropForm ((X.and Y).sepConj .top)).eval v <;>
          cases (BBIExtDerives.toPropForm A).eval v <;>
          cases (BBIExtDerives.toPropForm B).eval v <;> rfl)
    have hP_B : BBIExtDerives (toBBI '' Ax) (((X.and Y).sepConj .top).imp B) :=
      .mp (.mp hcomb hP_imp) hP_A
    have hXY : BBIExtDerives (toBBI '' Ax) ((X.and Y).imp (.magicWand .top B)) := .wand2 hP_B
    have hexp : BBIExtDerives (toBBI '' Ax)
        (((X.and Y).imp (.magicWand .top B)).imp (X.imp (Y.imp (.magicWand .top B)))) :=
      BBIExtDerives.of_propTaut (fun v ↦ by
        simp only [BBIExtDerives.eval_toPropForm_imp, BBIExtDerives.eval_toPropForm_and]
        cases (BBIExtDerives.toPropForm X).eval v <;>
          cases (BBIExtDerives.toPropForm Y).eval v <;>
          cases (BBIExtDerives.toPropForm (.magicWand .top B)).eval v <;> rfl)
    exact .mp hexp hXY
  | axT ψ =>
    simp only [toBBI_imp, toBBI_box]
    let A := toBBI ψ
    let X := BBIFormula.magicWand .top A
    have h1 : BBIExtDerives (toBBI '' Ax) (X.imp (.sepConj .unitI X)) := .b1 X
    have h2 : BBIExtDerives (toBBI '' Ax) ((BBIFormula.sepConj .unitI X).imp (.sepConj .top X)) :=
      .sep_mono (BBIExtDerives.of_propTaut (fun _ ↦ by simp)) (BBIExtDerives.id_imp X)
    have h3 : BBIExtDerives (toBBI '' Ax) ((BBIFormula.sepConj .top X).imp (.sepConj X .top)) :=
      .b3 .top X
    have h4 : BBIExtDerives (toBBI '' Ax) ((X.sepConj .top).imp A) :=
      .wand1 (BBIExtDerives.id_imp X)
    exact BBIExtDerives.imp_trans h1
      (BBIExtDerives.imp_trans h2 (BBIExtDerives.imp_trans h3 h4))
  | ax4 ψ =>
    simp only [toBBI_imp, toBBI_box]
    let A := toBBI ψ
    let X := BBIFormula.magicWand .top A
    have h1 : BBIExtDerives (toBBI '' Ax)
        (((X.sepConj .top).sepConj .top).imp (.sepConj .top (X.sepConj .top))) :=
      .b3 (X.sepConj .top) .top
    have h2 : BBIExtDerives (toBBI '' Ax)
        ((BBIFormula.sepConj .top (X.sepConj .top)).imp (.sepConj .top (.sepConj .top X))) :=
      .sep_mono (BBIExtDerives.id_imp .top) (.b3 X .top)
    have h3 : BBIExtDerives (toBBI '' Ax)
        ((BBIFormula.sepConj .top (.sepConj .top X)).imp
          ((BBIFormula.sepConj .top .top).sepConj X)) :=
      .b4 .top .top X
    have h4 : BBIExtDerives (toBBI '' Ax)
        (((BBIFormula.sepConj .top .top).sepConj X).imp (.sepConj .top X)) :=
      .sep_mono BBIExtDerives.sep_top_top_imp_top (BBIExtDerives.id_imp X)
    have h5 : BBIExtDerives (toBBI '' Ax) ((BBIFormula.sepConj .top X).imp (X.sepConj .top)) :=
      .b3 .top X
    have h6 : BBIExtDerives (toBBI '' Ax) ((X.sepConj .top).imp A) :=
      .wand1 (BBIExtDerives.id_imp X)
    have hchain : BBIExtDerives (toBBI '' Ax) (((X.sepConj .top).sepConj .top).imp A) :=
      BBIExtDerives.imp_trans h1 (BBIExtDerives.imp_trans h2 (BBIExtDerives.imp_trans h3
        (BBIExtDerives.imp_trans h4 (BBIExtDerives.imp_trans h5 h6))))
    exact .wand2 (.wand2 hchain)
  | axDia_mp ψ =>
    simp only [toBBI_imp, toBBI_dia, toBBI_neg, toBBI_box, BBIFormula.septraction_def]
    exact BBIExtDerives.id_imp _
  | axDia_mpr ψ =>
    simp only [toBBI_imp, toBBI_dia, toBBI_neg, toBBI_box, BBIFormula.septraction_def]
    exact BBIExtDerives.id_imp _
  | mp _ _ ih1 ih2 =>
    simp only [toBBI_imp] at ih1
    exact .mp ih1 ih2
  | nec _ ih =>
    simp only [toBBI_box]
    exact .mp (.wand2 (.mp (.cpc (.k _ _)) ih)) BBIExtDerives.top_intro

/-- Soundness of the translation `toBBI` for base S4: if `S4Derives φ`, then
`BBIDerives (toBBI φ)`. -/
theorem toBBI_sound {K : Type u} {φ : ModalFormula K} (h : S4Derives φ) :
    BBIDerives (toBBI φ) := by
  have h' := toBBI_sound_ext h
  rwa [Set.image_empty] at h'

private lemma classicalAxiom_toModal {K : Type u} {φ : BBIFormula K}
    (h : ClassicalAxiom .top .bot .neg .and .or φ) :
    ClassicalAxiom .top .bot .neg .and .or (toModal φ) := by
  cases h with
  | k ψ χ => simpa only [toModal_or, toModal_neg] using .k (toModal ψ) (toModal χ)
  | s ψ χ δ => simpa only [toModal_or, toModal_neg] using .s (toModal ψ) (toModal χ) (toModal δ)
  | dne ψ => simpa only [toModal_or, toModal_neg] using .dne (toModal ψ)
  | top_intro => simpa only [toModal_top] using .top_intro
  | bot_elim ψ => simpa only [toModal_or, toModal_neg, toModal_bot] using .bot_elim (toModal ψ)
  | and_intro ψ χ =>
    simpa only [toModal_or, toModal_neg, toModal_and] using .and_intro (toModal ψ) (toModal χ)
  | and_left ψ χ =>
    simpa only [toModal_or, toModal_neg, toModal_and] using .and_left (toModal ψ) (toModal χ)
  | and_right ψ χ =>
    simpa only [toModal_or, toModal_neg, toModal_and] using .and_right (toModal ψ) (toModal χ)
  | or_left ψ χ => simpa only [toModal_or, toModal_neg] using .or_left (toModal ψ) (toModal χ)
  | or_right ψ χ => simpa only [toModal_or, toModal_neg] using .or_right (toModal ψ) (toModal χ)
  | or_elim ψ χ δ =>
    simpa only [toModal_or, toModal_neg] using .or_elim (toModal ψ) (toModal χ) (toModal δ)
  | neg_imp ψ => simpa only [toModal_or, toModal_neg, toModal_bot] using .neg_imp (toModal ψ)
  | imp_neg ψ => simpa only [toModal_or, toModal_neg, toModal_bot] using .imp_neg (toModal ψ)

/-- Soundness of the reverse translation `toModal` for arbitrary axiomatic extensions of BBI: if
`BBIExtDerives Ax φ`, then `ModalDerives (toModal '' Ax) (toModal φ)`. -/
theorem toModal_sound_ext {K : Type u} {Ax : Set (BBIFormula K)} {φ : BBIFormula K}
    (h : BBIExtDerives Ax φ) : ModalDerives (toModal '' Ax) (toModal φ) := by
  induction h with
  | cpc hc => exact .cpc (classicalAxiom_toModal hc)
  | ax_mem hm => exact .ax_mem (Set.mem_image_of_mem toModal hm)
  | b1 ψ =>
    simp only [toModal_imp, toModal_sepConj, toModal_unitI]
    exact ModalDerives.of_propTaut (fun _ ↦ by simp)
  | b2 ψ =>
    simp only [toModal_imp, toModal_sepConj, toModal_unitI]
    exact ModalDerives.of_propTaut (fun _ ↦ by simp)
  | b3 ψ χ =>
    simp only [toModal_imp, toModal_sepConj]
    exact ModalDerives.of_propTaut (fun v ↦ by
      simp only [ModalDerives.eval_toPropForm_imp, ModalDerives.eval_toPropForm_and]
      cases (ModalDerives.toPropForm (toModal ψ)).eval v <;>
        cases (ModalDerives.toPropForm (toModal χ)).eval v <;> rfl)
  | b4 ψ χ δ =>
    simp only [toModal_imp, toModal_sepConj]
    exact ModalDerives.of_propTaut (fun v ↦ by
      simp only [ModalDerives.eval_toPropForm_imp, ModalDerives.eval_toPropForm_and]
      cases (ModalDerives.toPropForm (toModal ψ)).eval v <;>
        cases (ModalDerives.toPropForm (toModal χ)).eval v <;>
        cases (ModalDerives.toPropForm (toModal δ)).eval v <;> rfl)
  | mp _ _ ih1 ih2 =>
    simp only [toModal_imp] at ih1
    exact .mp ih1 ih2
  | @wand1 α β γ _ ih =>
    simp only [toModal_imp, toModal_magicWand] at ih
    simp only [toModal_imp, toModal_sepConj]
    let A := toModal α
    let B := toModal β
    let C := toModal γ
    have step : ModalDerives (toModal '' Ax)
        ((A.imp (B.imp (C.box.or C))).imp ((C.box.imp C).imp ((A.and B).imp C))) :=
      ModalDerives.of_propTaut (fun v ↦ by
        simp only [ModalDerives.eval_toPropForm_imp, ModalDerives.eval_toPropForm_or,
          ModalDerives.eval_toPropForm_and]
        cases (ModalDerives.toPropForm A).eval v <;>
          cases (ModalDerives.toPropForm B).eval v <;>
          cases (ModalDerives.toPropForm C.box).eval v <;>
          cases (ModalDerives.toPropForm C).eval v <;> rfl)
    exact .mp (.mp step ih) (.axT C)
  | @wand2 α β γ _ ih =>
    simp only [toModal_imp, toModal_sepConj] at ih
    simp only [toModal_imp, toModal_magicWand]
    let A := toModal α
    let B := toModal β
    let C := toModal γ
    have step : ModalDerives (toModal '' Ax)
        (((A.and B).imp C).imp (A.imp (B.imp (C.box.or C)))) :=
      ModalDerives.of_propTaut (fun v ↦ by
        simp only [ModalDerives.eval_toPropForm_imp, ModalDerives.eval_toPropForm_and,
          ModalDerives.eval_toPropForm_or]
        cases (ModalDerives.toPropForm A).eval v <;>
          cases (ModalDerives.toPropForm B).eval v <;>
          cases (ModalDerives.toPropForm C.box).eval v <;>
          cases (ModalDerives.toPropForm C).eval v <;> rfl)
    exact .mp step ih
  | @sep_mono α β γ δ _ _ ih1 ih2 =>
    simp only [toModal_imp] at ih1 ih2
    simp only [toModal_imp, toModal_sepConj]
    let A := toModal α
    let B := toModal β
    let C := toModal γ
    let D := toModal δ
    have step : ModalDerives (toModal '' Ax)
        ((A.imp C).imp ((B.imp D).imp ((A.and B).imp (C.and D)))) :=
      ModalDerives.of_propTaut (fun v ↦ by
        simp only [ModalDerives.eval_toPropForm_imp, ModalDerives.eval_toPropForm_and]
        cases (ModalDerives.toPropForm A).eval v <;>
          cases (ModalDerives.toPropForm B).eval v <;>
          cases (ModalDerives.toPropForm C).eval v <;>
          cases (ModalDerives.toPropForm D).eval v <;> rfl)
    exact .mp (.mp step ih1) ih2

/-- Soundness of the reverse translation `toModal` for base BBI: if `BBIDerives φ`, then
`S4Derives (toModal φ)`. -/
theorem toModal_sound {K : Type u} {φ : BBIFormula K} (h : BBIDerives φ) :
    S4Derives (toModal φ) := by
  have h' := toModal_sound_ext h
  rwa [Set.image_empty] at h'

end TranslationSoundness

section SemanticsAndCancellationAnalysis

/-- Counterexample refuting the cancellation claim `S4Derives (modalIff φ (toModal (toBBI φ)))` at
`φ = (ModalFormula.var 0).box` on a 2-world S4 model. -/
theorem not_s4_toModal_toBBI_iff :
    ¬ S4Derives (modalIff (ModalFormula.var 0).box
      (toModal (toBBI (ModalFormula.var 0).box))) := by
  intro h
  let R : SetRel Bool Bool := Set.univ
  have : R.IsRefl := ⟨fun _ ↦ Set.mem_univ _⟩
  have : R.IsTrans := ⟨fun _ _ _ _ _ ↦ Set.mem_univ _⟩
  let V : ℕ → Set Bool := fun _ ↦ {false}
  have hval := S4Derives.validInModel R V h false
  simp only [satisfies_modalIff, toBBI_box, toModal_magicWand, toModal_top,
    ModalFormula.satisfies_box, ModalFormula.satisfies_imp, ModalFormula.satisfies_top,
    ModalFormula.satisfies_or, ModalFormula.satisfies_var] at hval
  exact Bool.noConfusion (hval.mpr (fun _ ↦ Or.inr rfl) true (Set.mem_univ _))

/-- Universe-polymorphic counterexample refuting `S4Derives (modalIff φ (toModal (toBBI φ)))`
for every nonempty variable carrier `K`. -/
theorem not_s4_toModal_toBBI_iff_of_nonempty {K : Type u} [Nonempty K] :
    ¬ S4Derives (modalIff (ModalFormula.var (Classical.arbitrary K)).box
      (toModal (toBBI (ModalFormula.var (Classical.arbitrary K)).box))) := by
  intro h
  let R : SetRel Bool Bool := Set.univ
  have : R.IsRefl := ⟨fun _ ↦ Set.mem_univ _⟩
  have : R.IsTrans := ⟨fun _ _ _ _ _ ↦ Set.mem_univ _⟩
  let V : K → Set Bool := fun _ ↦ {false}
  have hval := S4Derives.validInModel R V h false
  simp only [satisfies_modalIff, toBBI_box, toModal_magicWand, toModal_top,
    ModalFormula.satisfies_box, ModalFormula.satisfies_imp, ModalFormula.satisfies_top,
    ModalFormula.satisfies_or, ModalFormula.satisfies_var] at hval
  exact Bool.noConfusion (hval.mpr (fun _ ↦ Or.inr rfl) true (Set.mem_univ _))

/-- Counterexample refuting the invalid equivalence $\vdash_{\mathbf{S4}} (\Box p_0 \lor p_0)
\leftrightarrow \Box p_0$. -/
theorem not_s4_box_or_self_iff_box :
    ¬ S4Derives (modalIff ((ModalFormula.var 0).box.or (ModalFormula.var 0))
      (ModalFormula.var 0).box) := by
  intro h
  let R : SetRel Bool Bool := Set.univ
  have : R.IsRefl := ⟨fun _ ↦ Set.mem_univ _⟩
  have : R.IsTrans := ⟨fun _ _ _ _ _ ↦ Set.mem_univ _⟩
  let V : ℕ → Set Bool := fun _ ↦ {false}
  have hval := S4Derives.validInModel R V h false
  simp only [satisfies_modalIff, ModalFormula.satisfies_or, ModalFormula.satisfies_box,
    ModalFormula.satisfies_var] at hval
  exact Bool.noConfusion (hval.mp (Or.inr rfl) true (Set.mem_univ _))

/-- Counterexample showing `ModalDerives (toModal '' (toBBI '' Ax)) ψ` does not in general imply
`ModalDerives Ax ψ`. -/
theorem not_modal_toModal_toBBI_Ax_elim :
    ∃ (Ax : Set (ModalFormula ℕ)) (ψ : ModalFormula ℕ),
      ModalDerives (toModal '' (toBBI '' Ax)) ψ ∧ ¬ ModalDerives Ax ψ := by
  refine ⟨{(ModalFormula.var 0).box.neg}, (ModalFormula.var 0).neg, ?_, ?_⟩
  · have hmem : ModalDerives (toModal '' (toBBI '' {(ModalFormula.var 0).box.neg}))
        (toModal (toBBI (ModalFormula.var 0).box.neg)) :=
      .ax_mem ⟨toBBI (ModalFormula.var 0).box.neg, ⟨_, rfl, rfl⟩, rfl⟩
    simp only [toBBI_neg, toBBI_box, toModal_neg, toModal_magicWand, toModal_top] at hmem
    have step : ModalDerives (toModal '' (toBBI '' {(ModalFormula.var 0).box.neg}))
        (((ModalFormula.top.imp ((ModalFormula.var 0).box.or (.var 0))).neg).imp
          (ModalFormula.var 0).neg) :=
      ModalDerives.of_propTaut (fun v ↦ by
        simp only [ModalDerives.eval_toPropForm_imp, ModalDerives.eval_toPropForm_neg,
          ModalDerives.eval_toPropForm_top, ModalDerives.eval_toPropForm_or,
          ModalDerives.eval_toPropForm_box, ModalDerives.eval_toPropForm_var]
        cases v (ModalFormula.var 0).box <;> cases v (ModalFormula.var 0) <;> rfl)
    exact .mp step hmem
  · intro hder
    let R : SetRel Bool Bool := Set.univ
    have : R.IsRefl := ⟨fun _ ↦ Set.mem_univ _⟩
    have : R.IsTrans := ⟨fun _ _ _ _ _ ↦ Set.mem_univ _⟩
    let V : ℕ → Set Bool := fun _ ↦ {false}
    have hAx : ∀ α ∈ ({(ModalFormula.var 0).box.neg} : Set (ModalFormula ℕ)),
        α.ValidInModel R V := by
      rintro α rfl w
      simp only [ModalFormula.satisfies_neg, ModalFormula.satisfies_box,
        ModalFormula.satisfies_var]
      intro hw
      exact Bool.noConfusion (hw true (Set.mem_univ _))
    have hneg := ModalDerives.validInModel hAx hder false
    simp only [ModalFormula.satisfies_neg, ModalFormula.satisfies_var] at hneg
    exact hneg rfl

/-- Modal-operator erasure sending both $\Box\varphi$ and $\Diamond\varphi$ to the erasure of
$\varphi$. -/
@[expose, nolint defsWithUnderscore]
def stripModal {K : Type u} : ModalFormula K → ModalFormula K
  | .var k => .var k
  | .top => .top
  | .bot => .bot
  | .and φ ψ => (stripModal φ).and (stripModal ψ)
  | .or φ ψ => (stripModal φ).or (stripModal ψ)
  | .neg φ => (stripModal φ).neg
  | .box φ => stripModal φ
  | .dia φ => stripModal φ

/-- Definitional expansion of `stripModal`. -/
lemma stripModal_def {K : Type u} (φ : ModalFormula K) :
    stripModal φ = match φ with
      | .var k => .var k
      | .top => .top
      | .bot => .bot
      | .and ψ χ => (stripModal ψ).and (stripModal χ)
      | .or ψ χ => (stripModal ψ).or (stripModal χ)
      | .neg ψ => (stripModal ψ).neg
      | .box ψ => stripModal ψ
      | .dia ψ => stripModal ψ := by
  cases φ <;> rfl

/-- `stripModal` on propositional variables. -/
@[simp] lemma stripModal_var {K : Type u} (k : K) :
    stripModal (ModalFormula.var k) = .var k := rfl

/-- `stripModal` on $\top$. -/
@[simp] lemma stripModal_top {K : Type u} : stripModal (.top : ModalFormula K) = .top := rfl

/-- `stripModal` on $\bot$. -/
@[simp] lemma stripModal_bot {K : Type u} : stripModal (.bot : ModalFormula K) = .bot := rfl

/-- `stripModal` on conjunction. -/
@[simp] lemma stripModal_and {K : Type u} (φ ψ : ModalFormula K) :
    stripModal (φ.and ψ) = (stripModal φ).and (stripModal ψ) := rfl

/-- `stripModal` on disjunction. -/
@[simp] lemma stripModal_or {K : Type u} (φ ψ : ModalFormula K) :
    stripModal (φ.or ψ) = (stripModal φ).or (stripModal ψ) := rfl

/-- `stripModal` on negation. -/
@[simp] lemma stripModal_neg {K : Type u} (φ : ModalFormula K) :
    stripModal φ.neg = (stripModal φ).neg := rfl

/-- `stripModal` on necessity $\Box$. -/
@[simp] lemma stripModal_box {K : Type u} (φ : ModalFormula K) :
    stripModal φ.box = stripModal φ := rfl

/-- `stripModal` on possibility $\Diamond$. -/
@[simp] lemma stripModal_dia {K : Type u} (φ : ModalFormula K) :
    stripModal φ.dia = stripModal φ := rfl

/-- Sharp characterization of `toModal ∘ toBBI`: for every modal formula $\varphi$,
`ModalDerives Ax (modalIff (stripModal φ) (toModal (toBBI φ)))`. -/
theorem toModal_toBBI_iff_stripModal {K : Type u} (Ax : Set (ModalFormula K))
    (φ : ModalFormula K) : ModalDerives Ax (modalIff (stripModal φ) (toModal (toBBI φ))) := by
  induction φ with
  | var k => exact ModalDerives.iff_refl _
  | top => exact ModalDerives.iff_refl _
  | bot => exact ModalDerives.iff_refl _
  | and φ ψ ihφ ihψ =>
    simp only [stripModal_and, toBBI_and, toModal_and]
    exact modal_and_iff_cong ihφ ihψ
  | or φ ψ ihφ ihψ =>
    simp only [stripModal_or, toBBI_or, toModal_or]
    exact modal_or_iff_cong ihφ ihψ
  | neg φ ih =>
    simp only [stripModal_neg, toBBI_neg, toModal_neg]
    exact modal_neg_iff_cong ih
  | box φ ih =>
    simp only [stripModal_box, toBBI_box, toModal_magicWand, toModal_top]
    let ψ := toModal (toBBI φ)
    have step : ModalDerives Ax
        ((ψ.box.imp ψ).imp (modalIff ψ (ModalFormula.top.imp (ψ.box.or ψ)))) :=
      ModalDerives.of_propTaut (fun v ↦ by
        simp only [ModalDerives.eval_toPropForm_imp, ModalDerives.eval_toPropForm_modalIff,
          ModalDerives.eval_toPropForm_top, ModalDerives.eval_toPropForm_or]
        cases (ModalDerives.toPropForm ψ.box).eval v <;>
          cases (ModalDerives.toPropForm ψ).eval v <;> rfl)
    exact ModalDerives.iff_trans ih (.mp step (.axT ψ))
  | dia φ ih =>
    simp only [stripModal_dia, toBBI_dia, BBIFormula.septraction_def, toModal_neg,
      toModal_magicWand, toModal_top]
    let ψ := toModal (toBBI φ)
    have step : ModalDerives Ax
        ((ψ.neg.box.imp ψ.neg).imp
          (modalIff ψ (ModalFormula.top.imp (ψ.neg.box.or ψ.neg)).neg)) :=
      ModalDerives.of_propTaut (fun v ↦ by
        simp only [ModalDerives.eval_toPropForm_imp, ModalDerives.eval_toPropForm_modalIff,
          ModalDerives.eval_toPropForm_neg, ModalDerives.eval_toPropForm_top,
          ModalDerives.eval_toPropForm_or]
        cases (ModalDerives.toPropForm ψ.neg.box).eval v <;>
          cases (ModalDerives.toPropForm ψ).eval v <;> rfl)
    exact ModalDerives.iff_trans ih (.mp step (.axT ψ.neg))

/-- Base S4 specialization of `toModal_toBBI_iff_stripModal`. -/
theorem s4_toModal_toBBI_iff_stripModal {K : Type u} (φ : ModalFormula K) :
    S4Derives (modalIff (stripModal φ) (toModal (toBBI φ))) :=
  toModal_toBBI_iff_stripModal ∅ φ

/-- Under `toModal ∘ toBBI`, outer $\Box$ cancels to the inner translation up to
`ModalDerives Ax`-equivalence. -/
theorem toModal_toBBI_box_iff {K : Type u} (Ax : Set (ModalFormula K)) (φ : ModalFormula K) :
    ModalDerives Ax (modalIff (toModal (toBBI φ.box)) (toModal (toBBI φ))) :=
  ModalDerives.iff_trans (ModalDerives.iff_symm (toModal_toBBI_iff_stripModal Ax φ.box))
    (toModal_toBBI_iff_stripModal Ax φ)

/-- Under `toModal ∘ toBBI`, outer $\Diamond$ cancels to the inner translation up to
`ModalDerives Ax`-equivalence. -/
theorem toModal_toBBI_dia_iff {K : Type u} (Ax : Set (ModalFormula K)) (φ : ModalFormula K) :
    ModalDerives Ax (modalIff (toModal (toBBI φ.dia)) (toModal (toBBI φ))) :=
  ModalDerives.iff_trans (ModalDerives.iff_symm (toModal_toBBI_iff_stripModal Ax φ.dia))
    (toModal_toBBI_iff_stripModal Ax φ)

/-- Cancellation holds for all modal-free formulas (`stripModal φ = φ`). -/
theorem toModal_toBBI_iff_of_modalFree {K : Type u} (Ax : Set (ModalFormula K))
    {φ : ModalFormula K} (hfree : stripModal φ = φ) :
    ModalDerives Ax (modalIff φ (toModal (toBBI φ))) := by
  have h := toModal_toBBI_iff_stripModal Ax φ
  rwa [hfree] at h

end SemanticsAndCancellationAnalysis

section SemanticFaithfulness

/-- Semantic equivalence of `toBBI φ` in a resource model `(F, V)` and `φ` in the induced S4
preorder model `(F.inducedS4Rel, V)`. -/
theorem forces_toBBI_iff {K : Type u} {M : Type w} (F : ResourceFrame M) (V : K → Set M)
    (r : M) (φ : ModalFormula K) :
    (toBBI φ).Forces F V r ↔ φ.Satisfies F.inducedS4Rel V r := by
  induction φ generalizing r with
  | var k => rfl
  | top => simp
  | bot => simp
  | and ψ χ ihψ ihχ => simp [ihψ r, ihχ r]
  | or ψ χ ihψ ihχ => simp [ihψ r, ihχ r]
  | neg ψ ih => simp [ih r]
  | box ψ ih =>
    simp only [toBBI_box, BBIFormula.forces_magicWand, BBIFormula.forces_top,
      ModalFormula.satisfies_box, ResourceFrame.mem_inducedS4Rel_iff]
    refine ⟨fun h r₂ ⟨r₁, hrel⟩ ↦ ?_, fun h r₁ r₂ hrel _ ↦ ?_⟩
    · exact (ih r₂).mp (h r₁ r₂ ((F.commutativity r r₁ r₂).mpr hrel) trivial)
    · exact (ih r₂).mpr (h r₂ ⟨r₁, (F.commutativity r r₁ r₂).mp hrel⟩)
  | dia ψ ih =>
    simp only [toBBI_dia, BBIFormula.forces_septraction, BBIFormula.forces_top,
      ModalFormula.satisfies_dia, ResourceFrame.mem_inducedS4Rel_iff]
    refine ⟨fun ⟨r₁, r₂, hrel, _, hψ⟩ ↦ ?_, fun ⟨r₂, ⟨r₁, hrel⟩, hψ⟩ ↦ ?_⟩
    · exact ⟨r₂, ⟨r₁, (F.commutativity r r₁ r₂).mp hrel⟩, (ih r₂).mp hψ⟩
    · exact ⟨r₁, r₂, (F.commutativity r r₁ r₂).mpr hrel, trivial, (ih r₂).mpr hψ⟩

/-- Relational resource frame constructed on any rooted preorder `(W, R, r₀)` whose induced S4
relation recovers `R`. -/
@[expose, nolint defsWithUnderscore]
def ResourceFrame.ofRootedPreorder {W : Type w} (R : SetRel W W) [R.IsRefl]
    [R.IsTrans] (r₀ : W) (hroot : ∀ w : W, (r₀, w) ∈ R) : ResourceFrame W where
  e := r₀
  relSet a b :=
    { c | (a = r₀ ∧ b = c) ∨ (b = r₀ ∧ a = c) ∨
      (a ≠ r₀ ∧ b ≠ r₀ ∧ (a, c) ∈ R ∧ (b, c) ∈ R) }
  identity_mem r₁ r₂ := by
    refine ⟨?_, fun h ↦ Or.inl ⟨rfl, h⟩⟩
    rintro (⟨_, h⟩ | ⟨h1, h2⟩ | ⟨hne, _⟩)
    · exact h
    · exact h1.trans h2
    · exact False.elim (hne rfl)
  commutativity_mem r₁ r₂ r₃ := by
    refine ⟨?_, ?_⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩)
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨h2, h1, h4, h3⟩)
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩)
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨h2, h1, h4, h3⟩)
  associativity_mem r₁ r₂ r₃ r₄ := by
    rintro ⟨r', h23, h1⟩
    by_cases hr₁ : r₁ = r₀
    · rcases h1 with ⟨_, h1b⟩ | ⟨h1a, h1b⟩ | ⟨hne, _⟩
      · exact ⟨r₂, Or.inl ⟨hr₁, rfl⟩, h1b ▸ h23⟩
      · exact ⟨r₂, Or.inl ⟨hr₁, rfl⟩, (h1a.trans (hr₁.symm.trans h1b)) ▸ h23⟩
      · exact False.elim (hne hr₁)
    · by_cases hr₂ : r₂ = r₀
      · rcases h23 with ⟨_, h2b⟩ | ⟨h2a, h2b⟩ | ⟨hne, _⟩
        · exact ⟨r₁, Or.inr (Or.inl ⟨hr₂, rfl⟩), h2b.symm ▸ h1⟩
        · exact ⟨r₁, Or.inr (Or.inl ⟨hr₂, rfl⟩), (h2a.trans (hr₂.symm.trans h2b)).symm ▸ h1⟩
        · exact False.elim (hne hr₂)
      · by_cases hr₃ : r₃ = r₀
        · rcases h23 with ⟨h, _⟩ | ⟨_, h2b⟩ | ⟨_, hne, _⟩
          · exact False.elim (hr₂ h)
          · exact ⟨r₄, h2b.symm ▸ h1, Or.inr (Or.inl ⟨hr₃, rfl⟩)⟩
          · exact False.elim (hne hr₃)
        · rcases h23 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h2r', h3r'⟩
          · exact False.elim (hr₂ h)
          · exact False.elim (hr₃ h)
          · have h1r4 : (r₁, r₄) ∈ R := by
              rcases h1 with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨_, _, h14, _⟩
              · exact False.elim (hr₁ h)
              · exact R.refl r₁
              · exact h14
            have h2r4 : (r₂, r₄) ∈ R := by
              rcases h1 with ⟨h, _⟩ | ⟨hr', rfl⟩ | ⟨_, _, _, hr'4⟩
              · exact False.elim (hr₁ h)
              · exact R.trans h2r' (hr' ▸ hroot r₁)
              · exact R.trans h2r' hr'4
            have h3r4 : (r₃, r₄) ∈ R := by
              rcases h1 with ⟨h, _⟩ | ⟨hr', rfl⟩ | ⟨_, _, _, hr'4⟩
              · exact False.elim (hr₁ h)
              · exact R.trans h3r' (hr' ▸ hroot r₁)
              · exact R.trans h3r' hr'4
            by_cases hr₄ : r₄ = r₀
            · exact ⟨r₁, Or.inr (Or.inr ⟨hr₁, hr₂, R.refl r₁,
                R.trans (hr₄ ▸ h2r4) (hroot r₁)⟩),
                Or.inr (Or.inr ⟨hr₁, hr₃, h1r4, h3r4⟩)⟩
            · exact ⟨r₄, Or.inr (Or.inr ⟨hr₁, hr₂, h1r4, h2r4⟩),
                Or.inr (Or.inr ⟨hr₄, hr₃, R.refl r₄, h3r4⟩)⟩

/-- The induced S4 relation of `ResourceFrame.ofRootedPreorder R r₀ hroot` coincides with `R`. -/
@[simp] theorem inducedS4Rel_ofRootedPreorder {W : Type w} (R : SetRel W W) [R.IsRefl] [R.IsTrans]
    (r₀ : W) (hroot : ∀ w : W, (r₀, w) ∈ R) :
    (ResourceFrame.ofRootedPreorder R r₀ hroot).inducedS4Rel = R := by
  ext ⟨a, b⟩
  simp only [ResourceFrame.mem_inducedS4Rel_iff]
  refine ⟨?_, fun hab ↦ ?_⟩
  · rintro ⟨c, ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨_, _, _, hab⟩⟩
    · exact R.refl a
    · exact hroot b
    · exact hab
  · by_cases heq : a = b
    · subst heq
      exact ⟨r₀, Or.inl ⟨rfl, rfl⟩⟩
    · by_cases hb : b = r₀
      · have ha : a ≠ r₀ := fun h ↦ heq (h.trans hb.symm)
        exact ⟨a, Or.inr (Or.inr ⟨ha, ha, hab, hab⟩)⟩
      · by_cases ha : a = r₀
        · exact ⟨b, Or.inr (Or.inl ⟨ha, rfl⟩)⟩
        · exact ⟨b, Or.inr (Or.inr ⟨hb, ha, R.refl b, hab⟩)⟩

/-- Faithfulness of `toBBI` for arbitrary axiomatic extensions of S4: if
`BBIExtDerives (toBBI '' Ax) (toBBI φ)`, then `ModalDerives Ax φ`. -/
theorem toBBI_faithful_ext {K : Type u} {Ax : Set (ModalFormula K)} {φ : ModalFormula K}
    (h : BBIExtDerives (toBBI '' Ax) (toBBI φ)) : ModalDerives Ax φ := by
  apply modal_canon_complete Ax
  intro w₀
  let R := ModalDerives.canonicalRel Ax
  let V := ModalDerives.canonicalVal Ax
  let U : Set (ModalDerives.CanonicalWorld Ax) := {w | (w₀, w) ∈ R}
  have hU : R.IsUpwardClosed U := fun _ _ hw hvw ↦ R.trans hw hvw
  let R₀ := R.induce U
  have : R₀.IsRefl := ⟨fun u ↦ R.refl u.1⟩
  have : R₀.IsTrans := ⟨fun _ _ _ h1 h2 ↦ R.trans h1 h2⟩
  let r₀ : U := ⟨w₀, R.refl w₀⟩
  let V₀ := SetRel.restrictVal U V
  have hroot : ∀ w : U, (r₀, w) ∈ R₀ := fun w ↦ w.2
  let F : ResourceFrame U := ResourceFrame.ofRootedPreorder R₀ r₀ hroot
  have hAx_F : ∀ γ ∈ (toBBI '' Ax), γ.ValidInModel F V₀ := by
    rintro γ ⟨α, hα, rfl⟩ w
    rw [forces_toBBI_iff]
    dsimp only [F]
    rw [inducedS4Rel_ofRootedPreorder, hU.satisfies_induce_iff V w α]
    exact ModalDerives.canonicalModel_validInModel_ax Ax α hα w.1
  have hφ_r₀ : (toBBI φ).Forces F V₀ r₀ := BBIExtDerives.validInModel hAx_F h r₀
  rw [forces_toBBI_iff] at hφ_r₀
  dsimp only [F] at hφ_r₀
  rw [inducedS4Rel_ofRootedPreorder, hU.satisfies_induce_iff V r₀ φ] at hφ_r₀
  exact hφ_r₀

/-- Faithfulness of `toBBI` for base S4: if `BBIDerives (toBBI φ)`, then `S4Derives φ`. -/
theorem toBBI_faithful {K : Type u} {φ : ModalFormula K} (h : BBIDerives (toBBI φ)) :
    S4Derives φ := by
  apply toBBI_faithful_ext
  rwa [Set.image_empty]

/-- Soundness and faithfulness equivalence of `toBBI` for arbitrary axiomatic extensions of S4. -/
theorem toBBI_iff_ext {K : Type u} {Ax : Set (ModalFormula K)} {φ : ModalFormula K} :
    ModalDerives Ax φ ↔ BBIExtDerives (toBBI '' Ax) (toBBI φ) :=
  ⟨toBBI_sound_ext, toBBI_faithful_ext⟩

/-- Soundness and faithfulness equivalence of `toBBI` for base S4 and BBI. -/
theorem toBBI_iff {K : Type u} {φ : ModalFormula K} : S4Derives φ ↔ BBIDerives (toBBI φ) :=
  ⟨toBBI_sound, toBBI_faithful⟩

end SemanticFaithfulness

end Papers.arxiv_2608_07203
