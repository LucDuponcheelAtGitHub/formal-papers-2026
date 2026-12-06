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

public import Papers.arxiv_2608_07203.HybridBBI

import Mathlib.Data.Set.Finite.Basic

/-!
# Hybrid Translations, Purely Syntactic Soundness, and Cancellation Counterexamples

This module formalizes the forward embedding $t(-)$ and reverse translation $[-]'$ between
`HyModalFormula` ($\mathcal{H}(@)$) and `HyBBIFormula` (**HyBBI**) from Appendix A.2 of
Daniele Sansoni and Ranald Clouston, "Embedding Modal Logics into Logics of Bunched Implications"
(`arXiv:2608.07203v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `hyToBBI`, `hyToModal`, `hyStripModal`: the hybrid embedding $t(-)$, reverse translation
  $[-]'$, and modal-erasure operator.
- `forces_hyToBBI_iff_satisfies_inducedS4Rel`: exact semantic bridge on every `ResourceFrame M`.
- `HyS4ExtDerives.axT`, `hyS4_at_box_of_at`: syntactic derivation of S4 reflexivity $\Box\alpha
  \to \alpha$ and rigid satisfaction $@_i\alpha \to \Box@_i\alpha$ inside `HyS4ExtDerives`.
- `hyToBBI_sound_ext`, `hyToBBI_sound`: purely syntactic soundness of $t(-)$
  (Theorem A.8, under `[Infinite N]`).
- `hyToModal_sound_ext`, `hyToModal_sound`: purely syntactic soundness of $[-]'$
  (Lemma A.9, under `[Infinite N]`).
- `hyToModal_hyToBBI_iff_hyStripModal`, `not_hyS4_toModal_toBBI_iff_box`,
  `not_hyS4_toModal_toBBI_iff_dia`: sharp cancellation characterization and Lean counterexamples
  refuting Lemma A.10.

## Source correspondence

- `main_archive_version.tex` (Appendix A.2, Defs. A.6–A.7, L1387–1411): `hyToBBI`, `hyToModal`.
- `main_archive_version.tex` (Appendix A.2, Theorem A.8 and Lemmas A.9–A.10, L1415–1463):
  `hyToBBI_sound_ext`, `hyToModal_sound_ext`, `hyToModal_hyToBBI_iff_hyStripModal`,
  `not_hyS4_toModal_toBBI_iff_box`, `not_hyS4_toModal_toBBI_iff_dia`.

## Formalization Notes

Lemma A.10 (`main_archive_version.tex` L1457–1463) asserts
$\vdash_{\mathbf{S4}_{\mathcal{H}(@)}} \alpha \leftrightarrow [t(\alpha)]'$ for every hybrid
formula $\alpha$. Because $[t(\Box\alpha)]' = \top \to (\Box [t(\alpha)]' \lor [t(\alpha)]')$ and
$[t(\Diamond\alpha)]' \equiv [t(\alpha)]' \land \Diamond [t(\alpha)]'$, in $\mathbf{S4}$ every
modality collapses to the modal-free erasure `hyStripModal α`
(`hyToModal_hyToBBI_iff_hyStripModal`).
Both $\alpha = \Box p_0$ (`not_hyS4_toModal_toBBI_iff_box`) and $\alpha = \Diamond p_0$
(`not_hyS4_toModal_toBBI_iff_dia`) fail on a 2-world reflexive-transitive frame.
-/

public section

namespace Papers.arxiv_2608_07203

universe u v w

section FreshNominalsAndHelpers

private lemma exists_fresh_nom {N : Type v} [Infinite N] {s : Set N} (hs : s.Finite) :
    ∃ k : N, k ∉ s := by
  have hdiff : ((Set.univ : Set N) \ s).Infinite := Set.infinite_univ.sdiff hs
  obtain ⟨k, _, hk⟩ := hdiff.nonempty
  exact ⟨k, hk⟩

namespace HyBBIExtDerives

variable {K : Type u} {N : Type v} {Ax : Set (HyBBIFormula K N)}

/-- Uncurry `A → (B → C)` into `(A ∧ B) → C` in `HyBBIExtDerives Ax`. -/
theorem uncurry {A B C : HyBBIFormula K N}
    (h : HyBBIExtDerives Ax (A.imp (B.imp C))) : HyBBIExtDerives Ax ((A.and B).imp C) :=
  .mp (of_propTaut fun v ↦ by
    simp only [eval_toPropForm_imp, eval_toPropForm_and]
    cases (toPropForm A).eval v <;> cases (toPropForm B).eval v <;>
      cases (toPropForm C).eval v <;> rfl) h

/-- Curry `(A ∧ B) → C` into `A → (B → C)` in `HyBBIExtDerives Ax`. -/
theorem curry {A B C : HyBBIFormula K N}
    (h : HyBBIExtDerives Ax ((A.and B).imp C)) : HyBBIExtDerives Ax (A.imp (B.imp C)) :=
  .mp (of_propTaut fun v ↦ by
    simp only [eval_toPropForm_imp, eval_toPropForm_and]
    cases (toPropForm A).eval v <;> cases (toPropForm B).eval v <;>
      cases (toPropForm C).eval v <;> rfl) h

/-- Conjunction introduction under implication `(A → B) → (A → C) → (A → B ∧ C)`. -/
theorem imp_and {A B C : HyBBIFormula K N}
    (h1 : HyBBIExtDerives Ax (A.imp B)) (h2 : HyBBIExtDerives Ax (A.imp C)) :
    HyBBIExtDerives Ax (A.imp (B.and C)) := by
  have step : HyBBIExtDerives Ax ((A.imp B).imp ((A.imp C).imp (A.imp (B.and C)))) :=
    of_propTaut fun v ↦ by
      simp only [eval_toPropForm_imp, eval_toPropForm_and]
      cases (toPropForm A).eval v <;> cases (toPropForm B).eval v <;>
        cases (toPropForm C).eval v <;> rfl
  exact .mp (.mp step h1) h2

/-- Left projection `(A ∧ B) → A` in `HyBBIExtDerives Ax`. -/
theorem and_left_imp (A B : HyBBIFormula K N) : HyBBIExtDerives Ax ((A.and B).imp A) :=
  .cpc (.and_left A B)

/-- Right projection `(A ∧ B) → B` in `HyBBIExtDerives Ax`. -/
theorem and_right_imp (A B : HyBBIFormula K N) : HyBBIExtDerives Ax ((A.and B).imp B) :=
  .cpc (.and_right A B)

end HyBBIExtDerives

namespace HyS4ExtDerives

variable {K : Type u} {N : Type v} {Ax : Set (HyModalFormula K N)}

@[simp] lemma eval_toPropForm_var (v : HyModalFormula K N → Bool) (k : K) :
    (toPropForm (HyModalFormula.var k)).eval v = v (.var k) := rfl
@[simp] lemma eval_toPropForm_nom (v : HyModalFormula K N → Bool) (i : N) :
    (toPropForm (HyModalFormula.nom i)).eval v = v (.nom i) := rfl
@[simp] lemma eval_toPropForm_box (v : HyModalFormula K N → Bool) (φ : HyModalFormula K N) :
    (toPropForm φ.box).eval v = v φ.box := rfl
@[simp] lemma eval_toPropForm_dia (v : HyModalFormula K N → Bool) (φ : HyModalFormula K N) :
    (toPropForm φ.dia).eval v = v φ.dia := rfl
@[simp] lemma eval_toPropForm_at (v : HyModalFormula K N → Bool) (i : N)
    (φ : HyModalFormula K N) :
    (toPropForm (HyModalFormula.at i φ)).eval v = v (.at i φ) := rfl

/-- Derivation of $\top$ in `HyS4ExtDerives Ax`. -/
theorem top_intro : HyS4ExtDerives Ax (.top : HyModalFormula K N) :=
  .cpc .top_intro

/-- Reflexivity of implication $\varphi \to \varphi$ in `HyS4ExtDerives Ax`. -/
theorem id (φ : HyModalFormula K N) : HyS4ExtDerives Ax (φ.imp φ) :=
  of_propTaut (fun _ ↦ by simp)

/-- Transitivity of implication in `HyS4ExtDerives Ax`. -/
theorem imp_trans {φ ψ χ : HyModalFormula K N}
    (h1 : HyS4ExtDerives Ax (φ.imp ψ)) (h2 : HyS4ExtDerives Ax (ψ.imp χ)) :
    HyS4ExtDerives Ax (φ.imp χ) := by
  have step : HyS4ExtDerives Ax ((φ.imp ψ).imp ((ψ.imp χ).imp (φ.imp χ))) :=
    of_propTaut (fun v ↦ by
      simp only [eval_toPropForm_imp]
      cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;>
        cases (toPropForm χ).eval v <;> rfl)
  exact .mp (.mp step h1) h2

/-- Uncurry `A → (B → C)` into `(A ∧ B) → C` in `HyS4ExtDerives Ax`. -/
theorem uncurry {A B C : HyModalFormula K N}
    (h : HyS4ExtDerives Ax (A.imp (B.imp C))) : HyS4ExtDerives Ax ((A.and B).imp C) :=
  .mp (of_propTaut fun v ↦ by
    simp only [eval_toPropForm_imp, eval_toPropForm_and]
    cases (toPropForm A).eval v <;> cases (toPropForm B).eval v <;>
      cases (toPropForm C).eval v <;> rfl) h

/-- Curry `(A ∧ B) → C` into `A → (B → C)` in `HyS4ExtDerives Ax`. -/
theorem curry {A B C : HyModalFormula K N}
    (h : HyS4ExtDerives Ax ((A.and B).imp C)) : HyS4ExtDerives Ax (A.imp (B.imp C)) :=
  .mp (of_propTaut fun v ↦ by
    simp only [eval_toPropForm_imp, eval_toPropForm_and]
    cases (toPropForm A).eval v <;> cases (toPropForm B).eval v <;>
      cases (toPropForm C).eval v <;> rfl) h

/-- Conjunction introduction under implication `(A → B) → (A → C) → (A → B ∧ C)`. -/
theorem imp_and {A B C : HyModalFormula K N}
    (h1 : HyS4ExtDerives Ax (A.imp B)) (h2 : HyS4ExtDerives Ax (A.imp C)) :
    HyS4ExtDerives Ax (A.imp (B.and C)) := by
  have step : HyS4ExtDerives Ax ((A.imp B).imp ((A.imp C).imp (A.imp (B.and C)))) :=
    of_propTaut fun v ↦ by
      simp only [eval_toPropForm_imp, eval_toPropForm_and]
      cases (toPropForm A).eval v <;> cases (toPropForm B).eval v <;>
        cases (toPropForm C).eval v <;> rfl
  exact .mp (.mp step h1) h2

/-- Introduction rule for `HyModalFormula.iff` in `HyS4ExtDerives Ax`. -/
theorem iff_intro {φ ψ : HyModalFormula K N}
    (h1 : HyS4ExtDerives Ax (φ.imp ψ)) (h2 : HyS4ExtDerives Ax (ψ.imp φ)) :
    HyS4ExtDerives Ax (φ.iff ψ) := by
  have step : HyS4ExtDerives Ax ((φ.imp ψ).imp ((ψ.imp φ).imp (φ.iff ψ))) :=
    of_propTaut (fun v ↦ by
      simp only [eval_toPropForm_imp, eval_toPropForm_iff]
      cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;> rfl)
  exact .mp (.mp step h1) h2

/-- Left implication extraction from `φ.iff ψ` in `HyS4ExtDerives Ax`. -/
theorem iff_left {φ ψ : HyModalFormula K N} (h : HyS4ExtDerives Ax (φ.iff ψ)) :
    HyS4ExtDerives Ax (φ.imp ψ) :=
  .mp (.cpc (.and_left _ _)) h

/-- Right implication extraction from `φ.iff ψ` in `HyS4ExtDerives Ax`. -/
theorem iff_right {φ ψ : HyModalFormula K N} (h : HyS4ExtDerives Ax (φ.iff ψ)) :
    HyS4ExtDerives Ax (ψ.imp φ) :=
  .mp (.cpc (.and_right _ _)) h

/-- Reflexivity of `HyModalFormula.iff` in `HyS4ExtDerives Ax`. -/
theorem iff_refl (φ : HyModalFormula K N) : HyS4ExtDerives Ax (φ.iff φ) :=
  of_propTaut (fun _ ↦ by simp)

/-- Symmetry of `HyModalFormula.iff` in `HyS4ExtDerives Ax`. -/
theorem iff_symm {φ ψ : HyModalFormula K N}
    (h : HyS4ExtDerives Ax (φ.iff ψ)) : HyS4ExtDerives Ax (ψ.iff φ) :=
  iff_intro (iff_right h) (iff_left h)

/-- Transitivity of `HyModalFormula.iff` in `HyS4ExtDerives Ax`. -/
theorem iff_trans {φ ψ χ : HyModalFormula K N}
    (h1 : HyS4ExtDerives Ax (φ.iff ψ)) (h2 : HyS4ExtDerives Ax (ψ.iff χ)) :
    HyS4ExtDerives Ax (φ.iff χ) :=
  iff_intro (imp_trans (iff_left h1) (iff_left h2)) (imp_trans (iff_right h2) (iff_right h1))

/-- Derive `@_i φ → @_i ψ` from a derivation of `φ → ψ` in `HyS4ExtDerives Ax`. -/
theorem at_imp (i : N) {φ ψ : HyModalFormula K N} (h : HyS4ExtDerives Ax (φ.imp ψ)) :
    HyS4ExtDerives Ax ((HyModalFormula.at i φ).imp (.at i ψ)) :=
  .mp (.axAtK i φ ψ) (.genAt i h)

/-- Distribute conjunction into `@_i`: `(@_i A ∧ @_i B) → @_i (A ∧ B)`. -/
theorem at_and_intro (i : N) (A B : HyModalFormula K N) :
    HyS4ExtDerives Ax (((HyModalFormula.at i A).and (.at i B)).imp (.at i (A.and B))) := by
  have h0 : HyS4ExtDerives Ax (A.imp (B.imp (A.and B))) :=
    of_propTaut fun v ↦ by
      simp only [eval_toPropForm_imp, eval_toPropForm_and]
      cases (toPropForm A).eval v <;> cases (toPropForm B).eval v <;> rfl
  exact uncurry (imp_trans (at_imp i h0) (.axAtK i B (A.and B)))

/-- Convert `@_i φ → @_i ψ` into `@_i (φ → ψ)` inside `HyS4ExtDerives Ax`. -/
theorem at_imp_to_imp_at {i : N} {φ ψ : HyModalFormula K N}
    (h : HyS4ExtDerives Ax ((HyModalFormula.at i φ).imp (.at i ψ))) :
    HyS4ExtDerives Ax (.at i (φ.imp ψ)) := by
  have hAtNeg : HyS4ExtDerives Ax ((HyModalFormula.at i φ).neg.imp (.at i φ.neg)) := by
    have step : HyS4ExtDerives Ax
        (((HyModalFormula.at i φ).iff (HyModalFormula.at i φ.neg).neg).imp
          ((HyModalFormula.at i φ).neg.imp (.at i φ.neg))) :=
      of_propTaut fun v ↦ by
        simp only [eval_toPropForm_imp, eval_toPropForm_iff, eval_toPropForm_neg,
          eval_toPropForm_at]
        cases v (HyModalFormula.at i φ) <;> cases v (HyModalFormula.at i φ.neg) <;> rfl
    exact .mp step (.axAtNeg i φ)
  have h1 : HyS4ExtDerives Ax ((HyModalFormula.at i φ).neg.imp (.at i (φ.imp ψ))) :=
    imp_trans hAtNeg (at_imp i (of_propTaut fun v ↦ by
      simp only [eval_toPropForm_imp, eval_toPropForm_neg]
      cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;> rfl))
  have h2 : HyS4ExtDerives Ax ((HyModalFormula.at i φ).imp (.at i (φ.imp ψ))) :=
    imp_trans h (at_imp i (of_propTaut fun v ↦ by
      simp only [eval_toPropForm_imp]
      cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;> rfl))
  have step : HyS4ExtDerives Ax
      (((HyModalFormula.at i φ).neg.imp (.at i (φ.imp ψ))).imp
        (((HyModalFormula.at i φ).imp (.at i (φ.imp ψ))).imp (.at i (φ.imp ψ)))) :=
    of_propTaut fun v ↦ by
      simp only [eval_toPropForm_imp, eval_toPropForm_neg, eval_toPropForm_at]
      cases v (HyModalFormula.at i φ) <;> cases v (HyModalFormula.at i (φ.imp ψ)) <;> rfl
  exact .mp (.mp step h1) h2

/-- In `HyS4ExtDerives Ax`, `@_i φ` implies `□(@_i φ)`. -/
theorem at_box_of_at (i : N) (φ : HyModalFormula K N) :
    HyS4ExtDerives Ax ((HyModalFormula.at i φ).imp (HyModalFormula.at i φ).box) := by
  have h1 : HyS4ExtDerives Ax ((HyModalFormula.at i φ.neg).dia.imp (.at i φ.neg)) :=
    .axDiaAt i φ.neg
  have h2 :
      HyS4ExtDerives Ax ((HyModalFormula.at i φ).imp (HyModalFormula.at i φ.neg).dia.neg) := by
    have step : HyS4ExtDerives Ax
        (((HyModalFormula.at i φ.neg).dia.imp (.at i φ.neg)).imp
          (((HyModalFormula.at i φ).iff (HyModalFormula.at i φ.neg).neg).imp
            ((HyModalFormula.at i φ).imp (HyModalFormula.at i φ.neg).dia.neg))) :=
      of_propTaut fun v ↦ by
        simp only [eval_toPropForm_imp, eval_toPropForm_iff, eval_toPropForm_neg,
          eval_toPropForm_at, eval_toPropForm_dia]
        cases v (HyModalFormula.at i φ) <;> cases v (HyModalFormula.at i φ.neg) <;>
          cases v (HyModalFormula.at i φ.neg).dia <;> rfl
    exact .mp (.mp step h1) (.axAtNeg i φ)
  have h3 : HyS4ExtDerives Ax
      ((HyModalFormula.at i φ.neg).dia.neg.imp (HyModalFormula.at i φ.neg).neg.box) := by
    have step : HyS4ExtDerives Ax
        (((HyModalFormula.at i φ.neg).neg.box.neg.imp (HyModalFormula.at i φ.neg).dia).imp
          ((HyModalFormula.at i φ.neg).dia.neg.imp (HyModalFormula.at i φ.neg).neg.box)) :=
      of_propTaut fun v ↦ by
        simp only [eval_toPropForm_imp, eval_toPropForm_neg, eval_toPropForm_dia,
          eval_toPropForm_box]
        cases v (HyModalFormula.at i φ.neg).dia <;>
          cases v (HyModalFormula.at i φ.neg).neg.box <;> rfl
    exact .mp step (.axDia_mpr _)
  have h4 : HyS4ExtDerives Ax
      ((HyModalFormula.at i φ.neg).neg.box.imp (HyModalFormula.at i φ).box) :=
    .mp (.axK _ _) (.nec (iff_right (.axAtNeg i φ)))
  exact imp_trans h2 (imp_trans h3 h4)

/-- Symmetry `@_i k → @_k i` in `HyS4ExtDerives Ax`. -/
theorem at_symm (i k : N) :
    HyS4ExtDerives Ax ((HyModalFormula.at i (.nom k)).imp (.at k (.nom i))) := by
  have h0 : HyS4ExtDerives Ax
      ((HyModalFormula.nom k).imp ((HyModalFormula.nom i).imp (.at k (.nom i)))) := by
    have step : HyS4ExtDerives Ax
        (((HyModalFormula.nom k).imp ((HyModalFormula.nom i).iff (.at k (.nom i)))).imp
          ((HyModalFormula.nom k).imp ((HyModalFormula.nom i).imp (.at k (.nom i))))) :=
      of_propTaut fun v ↦ by
        simp only [eval_toPropForm_imp, eval_toPropForm_iff, eval_toPropForm_nom,
          eval_toPropForm_at]
        cases v (HyModalFormula.nom k) <;> cases v (HyModalFormula.nom i) <;>
          cases v (HyModalFormula.at k (.nom i)) <;> rfl
    exact .mp step (.axNomAgree k (.nom i))
  have h1 : HyS4ExtDerives Ax
      ((HyModalFormula.at i (.nom k)).imp
        ((HyModalFormula.at i (.nom i)).imp (.at i (.at k (.nom i))))) :=
    imp_trans (at_imp i h0) (.axAtK i (.nom i) (.at k (.nom i)))
  have h2 : HyS4ExtDerives Ax ((HyModalFormula.at i (.nom k)).imp (.at i (.at k (.nom i)))) := by
    have step : HyS4ExtDerives Ax
        (((HyModalFormula.at i (.nom k)).imp
          ((HyModalFormula.at i (.nom i)).imp (.at i (.at k (.nom i))))).imp
            ((HyModalFormula.at i (.nom i)).imp
              ((HyModalFormula.at i (.nom k)).imp (.at i (.at k (.nom i)))))) :=
      of_propTaut fun v ↦ by
        simp only [eval_toPropForm_imp, eval_toPropForm_at]
        cases v (HyModalFormula.at i (.nom k)) <;> cases v (HyModalFormula.at i (.nom i)) <;>
          cases v (HyModalFormula.at i (.at k (.nom i))) <;> rfl
    exact .mp (.mp step h1) (.axAtSelf i)
  exact imp_trans h2 (iff_left (.axAtIdemp i k (.nom i)))

/-- Transitivity `@_i k ∧ @_k α → @_i α` in `HyS4ExtDerives Ax`. -/
theorem at_trans (i k : N) (α : HyModalFormula K N) :
    HyS4ExtDerives Ax (((HyModalFormula.at i (.nom k)).and (.at k α)).imp (.at i α)) := by
  have h0 : HyS4ExtDerives Ax ((HyModalFormula.nom k).imp ((HyModalFormula.at k α).imp α)) := by
    have step : HyS4ExtDerives Ax
        (((HyModalFormula.nom k).imp (α.iff (.at k α))).imp
          ((HyModalFormula.nom k).imp ((HyModalFormula.at k α).imp α))) :=
      of_propTaut fun v ↦ by
        simp only [eval_toPropForm_imp, eval_toPropForm_iff, eval_toPropForm_nom,
          eval_toPropForm_at]
        cases v (HyModalFormula.nom k) <;> cases (toPropForm α).eval v <;>
          cases v (HyModalFormula.at k α) <;> rfl
    exact .mp step (.axNomAgree k α)
  have h1 : HyS4ExtDerives Ax
      ((HyModalFormula.at i (.nom k)).imp ((HyModalFormula.at i (.at k α)).imp (.at i α))) :=
    imp_trans (at_imp i h0) (.axAtK i (.at k α) α)
  have h2 : HyS4ExtDerives Ax ((HyModalFormula.at k α).imp (.at i (.at k α))) :=
    iff_right (.axAtIdemp i k α)
  have h3 : HyS4ExtDerives Ax
      ((HyModalFormula.at i (.nom k)).imp ((HyModalFormula.at k α).imp (.at i α))) := by
    have step : HyS4ExtDerives Ax
        (((HyModalFormula.at i (.nom k)).imp ((HyModalFormula.at i (.at k α)).imp (.at i α))).imp
          (((HyModalFormula.at k α).imp (.at i (.at k α))).imp
            ((HyModalFormula.at i (.nom k)).imp ((HyModalFormula.at k α).imp (.at i α))))) :=
      of_propTaut fun v ↦ by
        simp only [eval_toPropForm_imp, eval_toPropForm_at]
        cases v (HyModalFormula.at i (.nom k)) <;> cases v (HyModalFormula.at i (.at k α)) <;>
          cases v (HyModalFormula.at i α) <;> cases v (HyModalFormula.at k α) <;> rfl
    exact .mp (.mp step h1) h2
  exact uncurry h3

/-- Modal congruence `□φ → □ψ` from `φ → ψ` in `HyS4ExtDerives Ax`. -/
theorem box_imp {φ ψ : HyModalFormula K N} (h : HyS4ExtDerives Ax (φ.imp ψ)) :
    HyS4ExtDerives Ax (φ.box.imp ψ.box) :=
  .mp (.axK φ ψ) (.nec h)

/-- Possibility congruence `◇φ → ◇ψ` from `φ → ψ` in `HyS4ExtDerives Ax`. -/
theorem dia_imp {φ ψ : HyModalFormula K N} (h : HyS4ExtDerives Ax (φ.imp ψ)) :
    HyS4ExtDerives Ax (φ.dia.imp ψ.dia) := by
  have hneg : HyS4ExtDerives Ax (ψ.neg.imp φ.neg) := by
    have step : HyS4ExtDerives Ax ((φ.imp ψ).imp (ψ.neg.imp φ.neg)) :=
      of_propTaut fun v ↦ by
        simp only [eval_toPropForm_imp, eval_toPropForm_neg]
        cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;> rfl
    exact .mp step h
  have hbox : HyS4ExtDerives Ax (ψ.neg.box.imp φ.neg.box) := box_imp hneg
  have step : HyS4ExtDerives Ax
      ((ψ.neg.box.imp φ.neg.box).imp
        ((φ.dia.imp φ.neg.box.neg).imp
          ((ψ.neg.box.neg.imp ψ.dia).imp (φ.dia.imp ψ.dia)))) :=
    of_propTaut fun v ↦ by
      simp only [eval_toPropForm_imp, eval_toPropForm_neg, eval_toPropForm_box,
        eval_toPropForm_dia]
      cases v ψ.neg.box <;> cases v φ.neg.box <;> cases v φ.dia <;> cases v ψ.dia <;> rfl
  exact .mp (.mp (.mp step hbox) (.axDia_mp φ)) (.axDia_mpr ψ)

/-- Pure syntactic derivation of S4 reflexivity $\Box\varphi \to \varphi$ in `HyS4ExtDerives Ax`
under `[Infinite N]`. -/
theorem axT [Infinite N] (φ : HyModalFormula K N) :
    HyS4ExtDerives Ax (φ.box.imp φ) := by
  obtain ⟨j, hj⟩ := exists_fresh_nom φ.finite_occursNom
  have hAgree : HyS4ExtDerives Ax
      ((HyModalFormula.at j φ.neg).imp ((HyModalFormula.nom j).imp φ.neg)) := by
    have step : HyS4ExtDerives Ax
        (((HyModalFormula.nom j).imp (φ.neg.iff (.at j φ.neg))).imp
          ((HyModalFormula.at j φ.neg).imp ((HyModalFormula.nom j).imp φ.neg))) :=
      of_propTaut fun v ↦ by
        simp only [eval_toPropForm_imp, eval_toPropForm_iff, eval_toPropForm_neg,
          eval_toPropForm_nom, eval_toPropForm_at]
        cases v (HyModalFormula.nom j) <;> cases (toPropForm φ).eval v <;>
          cases v (HyModalFormula.at j φ.neg) <;> rfl
    exact .mp step (.axNomAgree j φ.neg)
  have hBoxImp : HyS4ExtDerives Ax
      ((HyModalFormula.at j φ.neg).box.imp ((HyModalFormula.nom j).imp φ.neg).box) :=
    box_imp hAgree
  have hContra : HyS4ExtDerives Ax
      (((HyModalFormula.nom j).imp φ.neg).imp (φ.imp (HyModalFormula.nom j).neg)) :=
    of_propTaut fun v ↦ by
      simp only [eval_toPropForm_imp, eval_toPropForm_neg, eval_toPropForm_nom]
      cases v (HyModalFormula.nom j) <;> cases (toPropForm φ).eval v <;> rfl
  have hBoxSwap : HyS4ExtDerives Ax
      (((HyModalFormula.nom j).imp φ.neg).box.imp (φ.box.imp (HyModalFormula.nom j).neg.box)) :=
    imp_trans (box_imp hContra) (.axK φ (HyModalFormula.nom j).neg)
  have hMain : HyS4ExtDerives Ax
      ((HyModalFormula.at j φ.neg).imp (φ.box.imp (HyModalFormula.nom j).neg.box)) :=
    imp_trans (at_box_of_at j φ.neg) (imp_trans hBoxImp hBoxSwap)
  have hDia : HyS4ExtDerives Ax ((HyModalFormula.nom j).dia.imp (φ.box.imp (.at j φ))) := by
    have step : HyS4ExtDerives Ax
        (((HyModalFormula.at j φ.neg).imp (φ.box.imp (HyModalFormula.nom j).neg.box)).imp
          ((((HyModalFormula.nom j).dia).imp (HyModalFormula.nom j).neg.box.neg).imp
            (((HyModalFormula.at j φ).iff (HyModalFormula.at j φ.neg).neg).imp
              ((HyModalFormula.nom j).dia.imp (φ.box.imp (.at j φ)))))) :=
      of_propTaut fun v ↦ by
        simp only [eval_toPropForm_imp, eval_toPropForm_iff, eval_toPropForm_neg,
          eval_toPropForm_at, eval_toPropForm_box, eval_toPropForm_dia]
        cases v (HyModalFormula.at j φ.neg) <;> cases v φ.box <;>
          cases v (HyModalFormula.nom j).neg.box <;>
          cases v (HyModalFormula.nom j).dia <;> cases v (HyModalFormula.at j φ) <;> rfl
    exact .mp (.mp (.mp step hMain) (.axDia_mp (.nom j))) (.axAtNeg j φ)
  have hAtImp : HyS4ExtDerives Ax ((HyModalFormula.at j φ.box).imp (.at j (.at j φ))) :=
    .mp (HyS4ExtDerives.axAtK (Ax := Ax) j φ.box (.at j φ))
      (.mp (at_imp j hDia) (.axReflNom j))
  have hAtBox : HyS4ExtDerives Ax ((HyModalFormula.at j φ.box).imp (.at j φ)) :=
    imp_trans hAtImp (iff_left (.axAtIdemp j j φ))
  exact .name (by simpa [HyModalFormula.occursNom_imp] using hj) (at_imp_to_imp_at hAtBox)

/-- Modal biconditional congruence `□α ↔ □β` in `HyS4ExtDerives Ax`. -/
theorem box_iff_cong {α β : HyModalFormula K N} (h : HyS4ExtDerives Ax (α.iff β)) :
    HyS4ExtDerives Ax (α.box.iff β.box) :=
  iff_intro (box_imp (iff_left h)) (box_imp (iff_right h))

/-- Possibility biconditional congruence `◇α ↔ ◇β` in `HyS4ExtDerives Ax`. -/
theorem dia_iff_cong {α β : HyModalFormula K N} (h : HyS4ExtDerives Ax (α.iff β)) :
    HyS4ExtDerives Ax (α.dia.iff β.dia) :=
  iff_intro (dia_imp (iff_left h)) (dia_imp (iff_right h))

/-- Satisfaction operator biconditional congruence `@_i α ↔ @_i β` in `HyS4ExtDerives Ax`. -/
theorem at_iff_cong (i : N) {α β : HyModalFormula K N} (h : HyS4ExtDerives Ax (α.iff β)) :
    HyS4ExtDerives Ax ((HyModalFormula.at i α).iff (.at i β)) :=
  iff_intro (at_imp i (iff_left h)) (at_imp i (iff_right h))

/-- Negation biconditional congruence `¬α ↔ ¬β` in `HyS4ExtDerives Ax`. -/
theorem neg_iff_cong {α β : HyModalFormula K N} (h : HyS4ExtDerives Ax (α.iff β)) :
    HyS4ExtDerives Ax (α.neg.iff β.neg) := by
  have step : HyS4ExtDerives Ax ((α.iff β).imp (α.neg.iff β.neg)) :=
    of_propTaut fun v ↦ by
      simp only [eval_toPropForm_imp, eval_toPropForm_iff, eval_toPropForm_neg]
      cases (toPropForm α).eval v <;> cases (toPropForm β).eval v <;> rfl
  exact .mp step h

/-- Conjunction biconditional congruence `(α₁ ∧ β₁) ↔ (α₂ ∧ β₂)` in `HyS4ExtDerives Ax`. -/
theorem and_iff_cong {α₁ α₂ β₁ β₂ : HyModalFormula K N}
    (h1 : HyS4ExtDerives Ax (α₁.iff α₂)) (h2 : HyS4ExtDerives Ax (β₁.iff β₂)) :
    HyS4ExtDerives Ax ((α₁.and β₁).iff (α₂.and β₂)) := by
  have step : HyS4ExtDerives Ax
      ((α₁.iff α₂).imp ((β₁.iff β₂).imp ((α₁.and β₁).iff (α₂.and β₂)))) :=
    of_propTaut fun v ↦ by
      simp only [eval_toPropForm_imp, eval_toPropForm_iff, eval_toPropForm_and]
      cases (toPropForm α₁).eval v <;> cases (toPropForm α₂).eval v <;>
        cases (toPropForm β₁).eval v <;> cases (toPropForm β₂).eval v <;> rfl
  exact .mp (.mp step h1) h2

/-- Disjunction biconditional congruence `(α₁ ∨ β₁) ↔ (α₂ ∨ β₂)` in `HyS4ExtDerives Ax`. -/
theorem or_iff_cong {α₁ α₂ β₁ β₂ : HyModalFormula K N}
    (h1 : HyS4ExtDerives Ax (α₁.iff α₂)) (h2 : HyS4ExtDerives Ax (β₁.iff β₂)) :
    HyS4ExtDerives Ax ((α₁.or β₁).iff (α₂.or β₂)) := by
  have step : HyS4ExtDerives Ax
      ((α₁.iff α₂).imp ((β₁.iff β₂).imp ((α₁.or β₁).iff (α₂.or β₂)))) :=
    of_propTaut fun v ↦ by
      simp only [eval_toPropForm_imp, eval_toPropForm_iff, eval_toPropForm_or]
      cases (toPropForm α₁).eval v <;> cases (toPropForm α₂).eval v <;>
        cases (toPropForm β₁).eval v <;> cases (toPropForm β₂).eval v <;> rfl
  exact .mp (.mp step h1) h2

end HyS4ExtDerives

end FreshNominalsAndHelpers

section HybridTranslationDefs

variable {K : Type u} {N : Type v}

/-- Hybrid embedding $t(-) : \mathcal{L}_{\mathbf{S4}_{\mathcal{H}(@)}} \to
\mathcal{L}_{\mathbf{HyBBI}}$. -/
@[expose, nolint defsWithUnderscore]
def hyToBBI : HyModalFormula K N → HyBBIFormula K N
  | .var k => .var k
  | .nom i => .nom i
  | .top => .top
  | .bot => .bot
  | .and φ ψ => (hyToBBI φ).and (hyToBBI ψ)
  | .or φ ψ => (hyToBBI φ).or (hyToBBI ψ)
  | .neg φ => (hyToBBI φ).neg
  | .box φ => HyBBIFormula.magicWand .top (hyToBBI φ)
  | .dia φ => HyBBIFormula.septraction .top (hyToBBI φ)
  | .at i φ => HyBBIFormula.at i (hyToBBI φ)

@[simp] lemma hyToBBI_var (k : K) :
    hyToBBI (HyModalFormula.var k : HyModalFormula K N) = .var k := rfl
@[simp] lemma hyToBBI_nom (i : N) :
    hyToBBI (HyModalFormula.nom i : HyModalFormula K N) = .nom i := rfl
@[simp] lemma hyToBBI_top : hyToBBI (.top : HyModalFormula K N) = .top := rfl
@[simp] lemma hyToBBI_bot : hyToBBI (.bot : HyModalFormula K N) = .bot := rfl
@[simp] lemma hyToBBI_and (φ ψ : HyModalFormula K N) :
    hyToBBI (φ.and ψ) = (hyToBBI φ).and (hyToBBI ψ) := rfl
@[simp] lemma hyToBBI_or (φ ψ : HyModalFormula K N) :
    hyToBBI (φ.or ψ) = (hyToBBI φ).or (hyToBBI ψ) := rfl
@[simp] lemma hyToBBI_neg (φ : HyModalFormula K N) :
    hyToBBI φ.neg = (hyToBBI φ).neg := rfl
@[simp] lemma hyToBBI_box (φ : HyModalFormula K N) :
    hyToBBI φ.box = HyBBIFormula.magicWand .top (hyToBBI φ) := rfl
@[simp] lemma hyToBBI_dia (φ : HyModalFormula K N) :
    hyToBBI φ.dia = HyBBIFormula.septraction .top (hyToBBI φ) := rfl
@[simp] lemma hyToBBI_at (i : N) (φ : HyModalFormula K N) :
    hyToBBI (.at i φ) = .at i (hyToBBI φ) := rfl
@[simp] lemma hyToBBI_imp (φ ψ : HyModalFormula K N) :
    hyToBBI (φ.imp ψ) = (hyToBBI φ).imp (hyToBBI ψ) := rfl
@[simp] lemma hyToBBI_iff (φ ψ : HyModalFormula K N) :
    hyToBBI (φ.iff ψ) = (hyToBBI φ).iff (hyToBBI ψ) := rfl

/-- `hyToBBI` preserves nominal occurrence exactly. -/
@[simp] theorem hyToBBI_occursNom_iff (j : N) (φ : HyModalFormula K N) :
    (hyToBBI φ).OccursNom j ↔ φ.OccursNom j := by
  induction φ with
  | var _ | nom _ | top | bot => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [ih1, ih2]
  | neg _ ih | box _ ih | dia _ ih => simp [ih]
  | «at» _ _ ih => simp [ih]

/-- `hyToBBI` commutes with uniform nominal substitution. -/
@[simp] theorem hyToBBI_subst (σ : N → N) (φ : HyModalFormula K N) :
    (hyToBBI φ).subst σ = hyToBBI (φ.subst σ) := by
  induction φ with
  | var _ | nom _ | top | bot => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [ih1, ih2]
  | neg _ ih | box _ ih | dia _ ih => simp [ih]
  | «at» _ _ ih => simp [ih]

/-- Reverse translation $[-]' : \mathcal{L}_{\mathbf{HyBBI}} \to
\mathcal{L}_{\mathbf{S4}_{\mathcal{H}(@)}}$. -/
@[expose, nolint defsWithUnderscore]
def hyToModal : HyBBIFormula K N → HyModalFormula K N
  | .var k => .var k
  | .nom i => .nom i
  | .top => .top
  | .bot => .bot
  | .and φ ψ => (hyToModal φ).and (hyToModal ψ)
  | .or φ ψ => (hyToModal φ).or (hyToModal ψ)
  | .neg φ => (hyToModal φ).neg
  | .unitI => .top
  | .sepConj φ ψ => (hyToModal φ).and (hyToModal ψ)
  | .magicWand φ ψ => (hyToModal φ).imp (((hyToModal ψ).box).or (hyToModal ψ))
  | .at i φ => HyModalFormula.at i (hyToModal φ)

@[simp] lemma hyToModal_var (k : K) :
    hyToModal (HyBBIFormula.var k : HyBBIFormula K N) = .var k := rfl
@[simp] lemma hyToModal_nom (i : N) :
    hyToModal (HyBBIFormula.nom i : HyBBIFormula K N) = .nom i := rfl
@[simp] lemma hyToModal_top : hyToModal (.top : HyBBIFormula K N) = .top := rfl
@[simp] lemma hyToModal_bot : hyToModal (.bot : HyBBIFormula K N) = .bot := rfl
@[simp] lemma hyToModal_unitI : hyToModal (.unitI : HyBBIFormula K N) = .top := rfl
@[simp] lemma hyToModal_and (φ ψ : HyBBIFormula K N) :
    hyToModal (φ.and ψ) = (hyToModal φ).and (hyToModal ψ) := rfl
@[simp] lemma hyToModal_or (φ ψ : HyBBIFormula K N) :
    hyToModal (φ.or ψ) = (hyToModal φ).or (hyToModal ψ) := rfl
@[simp] lemma hyToModal_neg (φ : HyBBIFormula K N) :
    hyToModal φ.neg = (hyToModal φ).neg := rfl
@[simp] lemma hyToModal_sepConj (φ ψ : HyBBIFormula K N) :
    hyToModal (φ.sepConj ψ) = (hyToModal φ).and (hyToModal ψ) := rfl
@[simp] lemma hyToModal_magicWand (φ ψ : HyBBIFormula K N) :
    hyToModal (φ.magicWand ψ) = (hyToModal φ).imp (((hyToModal ψ).box).or (hyToModal ψ)) := rfl
@[simp] lemma hyToModal_at (i : N) (φ : HyBBIFormula K N) :
    hyToModal (.at i φ) = .at i (hyToModal φ) := rfl
@[simp] lemma hyToModal_imp (φ ψ : HyBBIFormula K N) :
    hyToModal (φ.imp ψ) = (hyToModal φ).imp (hyToModal ψ) := rfl
@[simp] lemma hyToModal_iff (φ ψ : HyBBIFormula K N) :
    hyToModal (φ.iff ψ) = (hyToModal φ).iff (hyToModal ψ) := rfl

/-- `hyToModal` preserves nominal occurrence exactly. -/
@[simp] theorem hyToModal_occursNom_iff (j : N) (φ : HyBBIFormula K N) :
    (hyToModal φ).OccursNom j ↔ φ.OccursNom j := by
  induction φ with
  | var _ | nom _ | top | bot | unitI => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | sepConj _ _ ih1 ih2 | magicWand _ _ ih1 ih2 =>
    simp [ih1, ih2]
  | neg _ ih => simp [ih]
  | «at» _ _ ih => simp [ih]

/-- `hyToModal` commutes with uniform nominal substitution. -/
@[simp] theorem hyToModal_subst (σ : N → N) (φ : HyBBIFormula K N) :
    (hyToModal φ).subst σ = hyToModal (φ.subst σ) := by
  induction φ with
  | var _ | nom _ | top | bot | unitI => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | sepConj _ _ ih1 ih2 | magicWand _ _ ih1 ih2 =>
    simp [ih1, ih2]
  | neg _ ih => simp [ih]
  | «at» _ _ ih => simp [ih]

/-- Modal erasure operator on `HyModalFormula K N`: deletes $\Box$ and $\Diamond$ while
preserving propositional structure, nominals, and $@_i$. -/
@[expose, nolint defsWithUnderscore]
def hyStripModal : HyModalFormula K N → HyModalFormula K N
  | .var k => .var k
  | .nom i => .nom i
  | .top => .top
  | .bot => .bot
  | .and φ ψ => (hyStripModal φ).and (hyStripModal ψ)
  | .or φ ψ => (hyStripModal φ).or (hyStripModal ψ)
  | .neg φ => (hyStripModal φ).neg
  | .box φ => hyStripModal φ
  | .dia φ => hyStripModal φ
  | .at i φ => HyModalFormula.at i (hyStripModal φ)

/-- Definitional expansion of `hyStripModal`. -/
lemma hyStripModal_def (φ : HyModalFormula K N) :
    hyStripModal φ = match φ with
      | .var k => .var k | .nom i => .nom i | .top => .top | .bot => .bot
      | .and ψ χ => (hyStripModal ψ).and (hyStripModal χ)
      | .or ψ χ => (hyStripModal ψ).or (hyStripModal χ)
      | .neg ψ => (hyStripModal ψ).neg | .box ψ => hyStripModal ψ
      | .dia ψ => hyStripModal ψ
      | .at i ψ => HyModalFormula.at i (hyStripModal ψ) := by
  cases φ <;> rfl

@[simp] lemma hyStripModal_var (k : K) :
    hyStripModal (HyModalFormula.var k : HyModalFormula K N) = .var k := rfl
@[simp] lemma hyStripModal_nom (i : N) :
    hyStripModal (HyModalFormula.nom i : HyModalFormula K N) = .nom i := rfl
@[simp] lemma hyStripModal_top : hyStripModal (.top : HyModalFormula K N) = .top := rfl
@[simp] lemma hyStripModal_bot : hyStripModal (.bot : HyModalFormula K N) = .bot := rfl
@[simp] lemma hyStripModal_and (φ ψ : HyModalFormula K N) :
    hyStripModal (φ.and ψ) = (hyStripModal φ).and (hyStripModal ψ) := rfl
@[simp] lemma hyStripModal_or (φ ψ : HyModalFormula K N) :
    hyStripModal (φ.or ψ) = (hyStripModal φ).or (hyStripModal ψ) := rfl
@[simp] lemma hyStripModal_neg (φ : HyModalFormula K N) :
    hyStripModal φ.neg = (hyStripModal φ).neg := rfl
@[simp] lemma hyStripModal_box (φ : HyModalFormula K N) :
    hyStripModal φ.box = hyStripModal φ := rfl
@[simp] lemma hyStripModal_dia (φ : HyModalFormula K N) :
    hyStripModal φ.dia = hyStripModal φ := rfl
@[simp] lemma hyStripModal_at (i : N) (φ : HyModalFormula K N) :
    hyStripModal (.at i φ) = .at i (hyStripModal φ) := rfl
@[simp] lemma hyStripModal_imp (φ ψ : HyModalFormula K N) :
    hyStripModal (φ.imp ψ) = (hyStripModal φ).imp (hyStripModal ψ) := rfl
@[simp] lemma hyStripModal_iff (φ ψ : HyModalFormula K N) :
    hyStripModal (φ.iff ψ) = (hyStripModal φ).iff (hyStripModal ψ) := rfl

/-- Semantic correspondence on any `ResourceFrame M`: forcing of `hyToBBI φ` matches hybrid
modal satisfaction on the induced S4 preorder `F.inducedS4Rel`. -/
theorem forces_hyToBBI_iff_satisfies_inducedS4Rel {M : Type w} (F : ResourceFrame M)
    (v : K → Set M) (ρ : N → M) (r : M) (φ : HyModalFormula K N) :
    (hyToBBI φ).Forces F v ρ r ↔ φ.Satisfies F.inducedS4Rel v ρ r := by
  induction φ generalizing r with
  | var _ | nom _ | top | bot => rfl
  | and _ _ ih1 ih2 => simp [ih1, ih2]
  | or _ _ ih1 ih2 => simp [ih1, ih2]
  | neg _ ih => simp [ih]
  | box φ ih =>
    simp only [hyToBBI_box, HyBBIFormula.forces_magicWand, HyBBIFormula.forces_top,
      HyModalFormula.satisfies_box, ResourceFrame.mem_inducedS4Rel_iff]
    exact ⟨fun h v ⟨r', hr'⟩ ↦ (ih v).mp (h r' v ((F.commutativity r' r v).mp hr') trivial),
      fun h r₁ r₂ hr₁ _ ↦ (ih r₂).mpr (h r₂ ⟨r₁, (F.commutativity r r₁ r₂).mp hr₁⟩)⟩
  | dia φ ih =>
    simp only [hyToBBI_dia, HyBBIFormula.forces_septraction, HyBBIFormula.forces_top,
      HyModalFormula.satisfies_dia, ResourceFrame.mem_inducedS4Rel_iff]
    exact ⟨fun ⟨r₁, r₂, hr, _, hφ⟩ ↦ ⟨r₂, ⟨r₁, (F.commutativity r r₁ r₂).mp hr⟩, (ih r₂).mp hφ⟩,
      fun ⟨v, ⟨r₁, hr₁⟩, hφ⟩ ↦ ⟨r₁, v, (F.commutativity r₁ r v).mp hr₁, trivial, (ih v).mpr hφ⟩⟩
  | «at» i _ ih =>
    simp only [hyToBBI_at, HyBBIFormula.forces_at, HyModalFormula.satisfies_at]
    exact ih (ρ i)

end HybridTranslationDefs

section SyntacticForwardSoundness

variable {K : Type u} {N : Type v}

private theorem hyToBBI_of_classicalAxiom {Ax : Set (HyBBIFormula K N)}
    {φ : HyModalFormula K N} (hc : ClassicalAxiom .top .bot .neg .and .or φ) :
    HyBBIExtDerives Ax (hyToBBI φ) := by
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

private theorem hyBBI_at_imp_to_imp_at {Ax : Set (HyBBIFormula K N)} {i : N}
    {φ ψ : HyBBIFormula K N}
    (h : HyBBIExtDerives Ax ((HyBBIFormula.at i φ).imp (.at i ψ))) :
    HyBBIExtDerives Ax (.at i (φ.imp ψ)) := by
  have hAtNeg : HyBBIExtDerives Ax ((HyBBIFormula.at i φ).neg.imp (.at i φ.neg)) := by
    have step : HyBBIExtDerives Ax
        (((HyBBIFormula.at i φ).iff (HyBBIFormula.at i φ.neg).neg).imp
          ((HyBBIFormula.at i φ).neg.imp (.at i φ.neg))) :=
      HyBBIExtDerives.of_propTaut fun v ↦ by
        simp only [HyBBIExtDerives.eval_toPropForm_imp, HyBBIExtDerives.eval_toPropForm_iff,
          HyBBIExtDerives.eval_toPropForm_neg, HyBBIExtDerives.eval_toPropForm_at]
        cases v (HyBBIFormula.at i φ) <;> cases v (HyBBIFormula.at i φ.neg) <;> rfl
    exact .mp step (.axAtNeg i φ)
  have h1 : HyBBIExtDerives Ax ((HyBBIFormula.at i φ).neg.imp (.at i (φ.imp ψ))) :=
    HyBBIExtDerives.imp_trans hAtNeg (HyBBIExtDerives.at_imp i
      (HyBBIExtDerives.of_propTaut fun v ↦ by
        simp only [HyBBIExtDerives.eval_toPropForm_imp, HyBBIExtDerives.eval_toPropForm_neg]
        cases (HyBBIExtDerives.toPropForm φ).eval v <;>
          cases (HyBBIExtDerives.toPropForm ψ).eval v <;> rfl))
  have h2 : HyBBIExtDerives Ax ((HyBBIFormula.at i φ).imp (.at i (φ.imp ψ))) :=
    HyBBIExtDerives.imp_trans h (HyBBIExtDerives.at_imp i
      (HyBBIExtDerives.of_propTaut fun v ↦ by
        simp only [HyBBIExtDerives.eval_toPropForm_imp]
        cases (HyBBIExtDerives.toPropForm φ).eval v <;>
          cases (HyBBIExtDerives.toPropForm ψ).eval v <;> rfl))
  have step : HyBBIExtDerives Ax
      (((HyBBIFormula.at i φ).neg.imp (.at i (φ.imp ψ))).imp
        (((HyBBIFormula.at i φ).imp (.at i (φ.imp ψ))).imp (.at i (φ.imp ψ)))) :=
    HyBBIExtDerives.of_propTaut fun v ↦ by
      simp only [HyBBIExtDerives.eval_toPropForm_imp, HyBBIExtDerives.eval_toPropForm_neg,
        HyBBIExtDerives.eval_toPropForm_at]
      cases v (HyBBIFormula.at i φ) <;> cases v (HyBBIFormula.at i (φ.imp ψ)) <;> rfl
  exact .mp (.mp step h1) h2

private theorem hyToBBI_sound_axDiaAt [Infinite N] (Ax : Set (HyBBIFormula K N))
    (i : N) (α : HyModalFormula K N) :
    HyBBIExtDerives Ax (hyToBBI ((HyModalFormula.at i α).dia.imp (.at i α))) := by
  let α' := hyToBBI α
  obtain ⟨k, hk⟩ := exists_fresh_nom ((Set.finite_singleton i).union α'.finite_occursNom)
  obtain ⟨k', hk'⟩ := exists_fresh_nom
    ((Set.finite_singleton i).union ((Set.finite_singleton k).union α'.finite_occursNom))
  obtain ⟨j, hj⟩ := exists_fresh_nom
    ((Set.finite_singleton i).union
      ((Set.finite_singleton k).union ((Set.finite_singleton k').union α'.finite_occursNom)))
  have hne : k ≠ k' := fun hEq ↦ hk' (Or.inr (Or.inl hEq.symm))
  have hk_i : k ≠ i := fun hEq ↦ hk (Or.inl hEq)
  have hk_α : ¬ α'.OccursNom k := fun hmem ↦ hk (Or.inr hmem)
  have hk'_i : k' ≠ i := fun hEq ↦ hk' (Or.inl hEq)
  have hk'_α : ¬ α'.OccursNom k' := fun hmem ↦ hk' (Or.inr (Or.inr hmem))
  have hj_i : j ≠ i := fun hEq ↦ hj (Or.inl hEq)
  have hj_α : ¬ α'.OccursNom j := fun hmem ↦ hj (Or.inr (Or.inr (Or.inr hmem)))
  let P : HyBBIFormula K N :=
    (HyBBIFormula.at j ((HyBBIFormula.nom k).septraction (.nom k'))).and (.at k .top)
  have hPrem : HyBBIExtDerives Ax ((P.and (.at k' (.at i α'))).imp (.at i α')) :=
    HyBBIExtDerives.imp_trans (HyBBIExtDerives.and_right_imp P (.at k' (.at i α')))
      (HyBBIExtDerives.iff_left (.axAtIdemp k' i α'))
  have hSR2 : HyBBIExtDerives Ax
      ((HyBBIFormula.at j (HyBBIFormula.top.septraction (.at i α'))).imp (.at i α')) :=
    .sr2 hne (by simp) (by simp [hk_i, hk_α]) (by simp [hk_i, hk_α])
      (fun hEq ↦ hj (Or.inr (Or.inl hEq.symm)))
      (by simp) (by simp [hk'_i, hk'_α]) (by simp [hk'_i, hk'_α])
      (fun hEq ↦ hj (Or.inr (Or.inr (Or.inl hEq.symm)))) hPrem
  have hJ : HyBBIExtDerives Ax
      ((HyBBIFormula.at j (HyBBIFormula.top.septraction (.at i α'))).imp
        (.at j (.at i α'))) :=
    HyBBIExtDerives.imp_trans hSR2 (HyBBIExtDerives.iff_right (.axAtIdemp j i α'))
  have hj_α_mod : ¬ α.OccursNom j := mt (hyToBBI_occursNom_iff j α).mpr hj_α
  exact .name (by simp [hj_i, hj_α_mod]) (hyBBI_at_imp_to_imp_at hJ)

private theorem hyToBBI_sound_axTransNom [Infinite N] (Ax : Set (HyBBIFormula K N))
    (i j k : N) :
    HyBBIExtDerives Ax
      (hyToBBI (((HyModalFormula.at i (.dia (.nom j))).and (.at j (.dia (.nom k)))).imp
        (.at i (.dia (.nom k))))) := by
  obtain ⟨m₁, hm₁⟩ := exists_fresh_nom
    ((Set.finite_singleton i).union ((Set.finite_singleton j).union (Set.finite_singleton k)))
  obtain ⟨m₂, hm₂⟩ := exists_fresh_nom
    ((Set.finite_singleton i).union ((Set.finite_singleton j).union
      ((Set.finite_singleton k).union (Set.finite_singleton m₁))))
  have hne : m₁ ≠ m₂ := fun hEq ↦ hm₂ (Or.inr (Or.inr (Or.inr hEq.symm)))
  have hm₁_i : m₁ ≠ i := fun hEq ↦ hm₁ (Or.inl hEq)
  have hm₁_j : m₁ ≠ j := fun hEq ↦ hm₁ (Or.inr (Or.inl hEq))
  have hm₁_k : m₁ ≠ k := fun hEq ↦ hm₁ (Or.inr (Or.inr hEq))
  have hm₂_i : m₂ ≠ i := fun hEq ↦ hm₂ (Or.inl hEq)
  have hm₂_j : m₂ ≠ j := fun hEq ↦ hm₂ (Or.inr (Or.inl hEq))
  have hm₂_k : m₂ ≠ k := fun hEq ↦ hm₂ (Or.inr (Or.inr (Or.inl hEq)))
  let P : HyBBIFormula K N :=
    (HyBBIFormula.at i ((HyBBIFormula.nom m₁).septraction (.nom m₂))).and (.at m₁ .top)
  let J : HyBBIFormula K N := HyBBIFormula.at j (HyBBIFormula.septraction .top (.nom k))
  let T : HyBBIFormula K N :=
    HyBBIFormula.at i (HyBBIFormula.septraction .top (HyBBIFormula.septraction .top (.nom k)))
  have hPrem1 : HyBBIExtDerives Ax (((P.and (.at m₂ (.nom j))).and J).imp P) :=
    HyBBIExtDerives.imp_trans (HyBBIExtDerives.and_left_imp _ _)
      (HyBBIExtDerives.and_left_imp _ _)
  have hPrem2 : HyBBIExtDerives Ax
      (((P.and (.at m₂ (.nom j))).and J).imp (.at m₂ (HyBBIFormula.septraction .top (.nom k)))) :=
    HyBBIExtDerives.imp_trans
      (HyBBIExtDerives.imp_and
        (HyBBIExtDerives.imp_trans (HyBBIExtDerives.and_left_imp _ _)
          (HyBBIExtDerives.and_right_imp _ _))
        (HyBBIExtDerives.and_right_imp _ _))
      (.axAtTrans m₂ j (HyBBIFormula.septraction .top (.nom k)))
  have hPrem : HyBBIExtDerives Ax ((P.and (.at m₂ (.nom j))).imp (J.imp T)) :=
    HyBBIExtDerives.curry (HyBBIExtDerives.imp_trans (HyBBIExtDerives.imp_and hPrem1 hPrem2)
      (.axPasteSept i m₁ m₂ .top (HyBBIFormula.septraction .top (.nom k))))
  have hSR2 : HyBBIExtDerives Ax
      ((HyBBIFormula.at i (HyBBIFormula.septraction .top (.nom j))).imp (J.imp T)) :=
    .sr2 hne (by simp) (by simp [hm₁_j]) (by simp [J, T, hm₁_i, hm₁_j, hm₁_k]) hm₁_i
      (by simp) (by simp [hm₂_j]) (by simp [J, T, hm₂_i, hm₂_j, hm₂_k]) hm₂_i hPrem
  have hAssoc : HyBBIExtDerives Ax
      ((HyBBIFormula.septraction .top (HyBBIFormula.septraction .top (.nom k))).imp
        (HyBBIFormula.septraction .top (.nom k))) :=
    HyBBIExtDerives.of_bbiValid
      (φ := (BBIFormula.septraction .top
          (BBIFormula.septraction .top (.var (HyBBIFormula.nom k)))).imp
        (BBIFormula.septraction .top (.var (.nom k)))) (fun _ F v r ↦ by
          simp only [BBIFormula.forces_imp, BBIFormula.forces_septraction, BBIFormula.forces_top,
            BBIFormula.forces_var]
          rintro ⟨r₁, r', hr₁, _, ⟨r₂, r₃, hr₂, _, hk'⟩⟩
          obtain ⟨r'', _, hrel⟩ := F.associativity r₂ r₁ r r₃
            ⟨r', (F.commutativity r r₁ r').mp hr₁, (F.commutativity r' r₂ r₃).mp hr₂⟩
          exact ⟨r'', r₃, (F.commutativity r'' r r₃).mp hrel, trivial, hk'⟩)
  exact HyBBIExtDerives.imp_trans (HyBBIExtDerives.uncurry hSR2) (HyBBIExtDerives.at_imp i hAssoc)

private theorem hyToBBI_sound_boundedGen [Infinite N] {Ax : Set (HyBBIFormula K N)}
    {i j : N} {α : HyModalFormula K N} (hne : j ≠ i) (hn : ¬ α.OccursNom j)
    (ih : HyBBIExtDerives Ax (hyToBBI ((HyModalFormula.at i (.dia (.nom j))).imp (.at j α)))) :
    HyBBIExtDerives Ax (hyToBBI (.at i α.box)) := by
  classical
  let α' := hyToBBI α
  have hn' : ¬ α'.OccursNom j := mt (hyToBBI_occursNom_iff j α).mp hn
  obtain ⟨k₁, hk₁⟩ := exists_fresh_nom
    ((Set.finite_singleton i).union ((Set.finite_singleton j).union α'.finite_occursNom))
  obtain ⟨k₂, hk₂⟩ := exists_fresh_nom
    ((Set.finite_singleton i).union ((Set.finite_singleton j).union
      ((Set.finite_singleton k₁).union α'.finite_occursNom)))
  have hne₁₂ : k₁ ≠ k₂ := fun hEq ↦ hk₂ (Or.inr (Or.inr (Or.inl hEq.symm)))
  have hk₁_i : k₁ ≠ i := fun hEq ↦ hk₁ (Or.inl hEq)
  have hk₁_α : ¬ α'.OccursNom k₁ := fun hmem ↦ hk₁ (Or.inr (Or.inr hmem))
  have hk₂_i : k₂ ≠ i := fun hEq ↦ hk₂ (Or.inl hEq)
  have hk₂_α : ¬ α'.OccursNom k₂ := fun hmem ↦ hk₂ (Or.inr (Or.inr (Or.inr hmem)))
  let σ : N → N := fun x ↦ if x = j then k₂ else x
  have hσi : σ i = i := ite_eq_right_iff.mpr fun hEq ↦ False.elim (hne.symm hEq)
  have hσj : σ j = k₂ := ite_eq_left_iff.mpr fun hEq ↦ False.elim (hEq rfl)
  have hσα' : α'.subst σ = α' := HyBBIFormula.subst_eq_self_of_occursNom fun m hm ↦ by
    have hmne : m ≠ j := fun hEq ↦ hn' (hEq ▸ hm)
    exact ite_eq_right_iff.mpr fun hEq ↦ False.elim (hmne hEq)
  have hSub : HyBBIExtDerives Ax
      ((HyBBIFormula.at i (HyBBIFormula.septraction .top (.nom k₂))).imp (.at k₂ α')) := by
    have hs := HyBBIExtDerives.subst σ ih
    simpa [hyToBBI_imp, hyToBBI_at, hyToBBI_dia, hyToBBI_nom, α', hσi, hσj, hσα'] using hs
  let P : HyBBIFormula K N :=
    (HyBBIFormula.at i ((HyBBIFormula.nom k₁).septraction (.nom k₂))).and (.at k₁ .top)
  have hToSept : HyBBIExtDerives Ax
      ((P.and (.at k₂ α'.neg)).imp (.at i (HyBBIFormula.septraction .top (.nom k₂)))) :=
    HyBBIExtDerives.imp_trans
      (HyBBIExtDerives.imp_and (HyBBIExtDerives.and_left_imp _ _)
        (.mp (.cpc (.k (HyBBIFormula.at k₂ (.nom k₂)) (P.and (.at k₂ α'.neg)))) (.axAtSelf k₂)))
      (.axPasteSept i k₁ k₂ .top (.nom k₂))
  have hAtα' : HyBBIExtDerives Ax ((P.and (.at k₂ α'.neg)).imp (.at k₂ α')) :=
    HyBBIExtDerives.imp_trans hToSept hSub
  have hPremBot : HyBBIExtDerives Ax ((P.and (.at k₂ α'.neg)).imp .bot) := by
    have hNeg := HyBBIExtDerives.axAtNeg (Ax := Ax) k₂ α'
    have step : HyBBIExtDerives Ax
        (((HyBBIFormula.at k₂ α').iff (HyBBIFormula.at k₂ α'.neg).neg).imp
          (((P.and (.at k₂ α'.neg)).imp (.at k₂ α')).imp
            (((P.and (.at k₂ α'.neg)).imp (.at k₂ α'.neg)).imp
              ((P.and (.at k₂ α'.neg)).imp .bot)))) :=
      HyBBIExtDerives.of_propTaut fun v ↦ by
        simp only [HyBBIExtDerives.eval_toPropForm_imp, HyBBIExtDerives.eval_toPropForm_iff,
          HyBBIExtDerives.eval_toPropForm_neg, HyBBIExtDerives.eval_toPropForm_bot,
          HyBBIExtDerives.eval_toPropForm_at]
        cases v (HyBBIFormula.at k₂ α') <;> cases v (HyBBIFormula.at k₂ α'.neg) <;>
          cases (HyBBIExtDerives.toPropForm (P.and (.at k₂ α'.neg))).eval v <;> rfl
    exact .mp (.mp (.mp step hNeg) hAtα') (HyBBIExtDerives.and_right_imp _ _)
  let S : HyBBIFormula K N := HyBBIFormula.septraction .top α'.neg
  have hSR2 : HyBBIExtDerives Ax ((HyBBIFormula.at i S).imp .bot) :=
    .sr2 hne₁₂ (by simp) (by simp [hk₁_α]) (by simp) hk₁_i
      (by simp) (by simp [hk₂_α]) (by simp) hk₂_i hPremBot
  have hDneBox : HyBBIExtDerives Ax
      ((HyBBIFormula.magicWand .top α'.neg.neg).imp (.magicWand .top α')) :=
    HyBBIExtDerives.of_bbiValid
      (φ := (BBIFormula.magicWand .top (BBIFormula.var α').neg.neg).imp
        (BBIFormula.magicWand .top (.var α'))) (fun _ F v r ↦ by
          simp only [BBIFormula.forces_imp, BBIFormula.forces_magicWand, BBIFormula.forces_top,
            BBIFormula.forces_neg, BBIFormula.forces_var]
          intro h1 r₁ r₂ hrel htop
          exact not_not.mp (h1 r₁ r₂ hrel htop))
  have hFlip : HyBBIExtDerives Ax
      ((HyBBIFormula.at i S.neg).imp (.at i (.magicWand .top α'.neg.neg))) :=
    HyBBIExtDerives.at_imp i (HyBBIExtDerives.of_propTaut fun v ↦ by
      simp only [S, HyBBIExtDerives.eval_toPropForm_imp, HyBBIExtDerives.eval_toPropForm_neg,
        HyBBIExtDerives.eval_toPropForm_septraction, HyBBIExtDerives.eval_toPropForm_magicWand]
      cases v (HyBBIFormula.magicWand .top α'.neg.neg) <;> rfl)
  have hToBox : HyBBIExtDerives Ax
      ((HyBBIFormula.at i S).neg.imp (.at i (.magicWand .top α'))) := by
    have hNeg := HyBBIExtDerives.axAtNeg (Ax := Ax) i S
    have hNegToPos : HyBBIExtDerives Ax ((HyBBIFormula.at i S).neg.imp (.at i S.neg)) := by
      have step : HyBBIExtDerives Ax
          (((HyBBIFormula.at i S).iff (HyBBIFormula.at i S.neg).neg).imp
            ((HyBBIFormula.at i S).neg.imp (.at i S.neg))) :=
        HyBBIExtDerives.of_propTaut fun v ↦ by
          simp only [HyBBIExtDerives.eval_toPropForm_imp, HyBBIExtDerives.eval_toPropForm_iff,
            HyBBIExtDerives.eval_toPropForm_neg, HyBBIExtDerives.eval_toPropForm_at]
          cases v (HyBBIFormula.at i S) <;> cases v (HyBBIFormula.at i S.neg) <;> rfl
      exact .mp step hNeg
    exact HyBBIExtDerives.imp_trans hNegToPos
      (HyBBIExtDerives.imp_trans hFlip (HyBBIExtDerives.at_imp i hDneBox))
  have hNot : HyBBIExtDerives Ax (HyBBIFormula.at i S).neg := by
    have step :
        HyBBIExtDerives Ax (((HyBBIFormula.at i S).imp .bot).imp (HyBBIFormula.at i S).neg) :=
      HyBBIExtDerives.of_propTaut fun v ↦ by
        simp only [HyBBIExtDerives.eval_toPropForm_imp, HyBBIExtDerives.eval_toPropForm_neg,
          HyBBIExtDerives.eval_toPropForm_bot, HyBBIExtDerives.eval_toPropForm_at]
        cases v (HyBBIFormula.at i S) <;> rfl
    exact .mp step hSR2
  exact .mp hToBox hNot

/-- Purely syntactic soundness of `hyToBBI` for arbitrary extensions `HyS4ExtDerives Ax` when the
nominal type `N` is infinite. -/
theorem hyToBBI_sound_ext [Infinite N] {Ax : Set (HyModalFormula K N)} {φ : HyModalFormula K N}
    (h : HyS4ExtDerives Ax φ) : HyBBIExtDerives (hyToBBI '' Ax) (hyToBBI φ) := by
  induction h with
  | cpc hc => exact hyToBBI_of_classicalAxiom hc
  | ax_mem hm => exact .ax_mem (Set.mem_image_of_mem _ hm)
  | axK α β =>
    refine HyBBIExtDerives.of_bbiValid
      (φ := (BBIFormula.magicWand .top ((BBIFormula.var (hyToBBI α)).imp (.var (hyToBBI β)))).imp
        ((BBIFormula.magicWand .top (.var (hyToBBI α))).imp
          (BBIFormula.magicWand .top (.var (hyToBBI β))))) (fun _ F v r ↦ ?_)
    simp only [BBIFormula.forces_imp, BBIFormula.forces_magicWand, BBIFormula.forces_top,
      BBIFormula.forces_var]
    exact fun h1 h2 r₁ r₂ hrel _ ↦ h1 r₁ r₂ hrel trivial (h2 r₁ r₂ hrel trivial)
  | axDia_mp α =>
    exact HyBBIExtDerives.of_propTaut fun v ↦ by
      simp only [hyToBBI_imp, hyToBBI_dia, hyToBBI_neg, hyToBBI_box,
        HyBBIExtDerives.eval_toPropForm_imp, HyBBIExtDerives.eval_toPropForm_septraction,
        HyBBIExtDerives.eval_toPropForm_neg, HyBBIExtDerives.eval_toPropForm_magicWand]
      cases v (HyBBIFormula.magicWand .top (hyToBBI α).neg) <;> rfl
  | axDia_mpr α =>
    exact HyBBIExtDerives.of_propTaut fun v ↦ by
      simp only [hyToBBI_imp, hyToBBI_dia, hyToBBI_neg, hyToBBI_box,
        HyBBIExtDerives.eval_toPropForm_imp, HyBBIExtDerives.eval_toPropForm_septraction,
        HyBBIExtDerives.eval_toPropForm_neg, HyBBIExtDerives.eval_toPropForm_magicWand]
      cases v (HyBBIFormula.magicWand .top (hyToBBI α).neg) <;> rfl
  | axAtK i α β => exact .axAtK i (hyToBBI α) (hyToBBI β)
  | axAtNeg i α => exact .axAtNeg i (hyToBBI α)
  | axAtSelf i => exact .axAtSelf i
  | axAtIdemp i j α => exact .axAtIdemp i j (hyToBBI α)
  | axNomAgree i α =>
    have hfw : HyBBIExtDerives (hyToBBI '' Ax)
        ((HyBBIFormula.nom i).imp ((hyToBBI α).imp (.at i (hyToBBI α)))) :=
      .axNomImp i (hyToBBI α)
    have hneg : HyBBIExtDerives (hyToBBI '' Ax)
        ((HyBBIFormula.nom i).imp ((hyToBBI α).neg.imp (.at i (hyToBBI α).neg))) :=
      .axNomImp i (hyToBBI α).neg
    have hAt : HyBBIExtDerives (hyToBBI '' Ax)
        ((HyBBIFormula.at i (hyToBBI α)).iff (HyBBIFormula.at i (hyToBBI α).neg).neg) :=
      .axAtNeg i (hyToBBI α)
    have step : HyBBIExtDerives (hyToBBI '' Ax)
        (((HyBBIFormula.nom i).imp ((hyToBBI α).imp (.at i (hyToBBI α)))).imp
          (((HyBBIFormula.nom i).imp ((hyToBBI α).neg.imp (.at i (hyToBBI α).neg))).imp
            (((HyBBIFormula.at i (hyToBBI α)).iff (HyBBIFormula.at i (hyToBBI α).neg).neg).imp
              (hyToBBI ((HyModalFormula.nom i).imp (α.iff (.at i α))))))) :=
      HyBBIExtDerives.of_propTaut fun v ↦ by
        simp only [hyToBBI_imp, hyToBBI_iff, hyToBBI_nom, hyToBBI_at,
          HyBBIExtDerives.eval_toPropForm_imp, HyBBIExtDerives.eval_toPropForm_iff,
          HyBBIExtDerives.eval_toPropForm_neg, HyBBIExtDerives.eval_toPropForm_nom,
          HyBBIExtDerives.eval_toPropForm_at]
        cases v (HyBBIFormula.nom i) <;> cases (HyBBIExtDerives.toPropForm (hyToBBI α)).eval v <;>
          cases v (HyBBIFormula.at i (hyToBBI α)) <;>
          cases v (HyBBIFormula.at i (hyToBBI α).neg) <;> rfl
    exact .mp (.mp (.mp step hfw) hneg) hAt
  | axDiaAt i α => exact hyToBBI_sound_axDiaAt (hyToBBI '' Ax) i α
  | axReflNom i =>
    have hBBI : HyBBIExtDerives (hyToBBI '' Ax)
        ((HyBBIFormula.nom i).imp (HyBBIFormula.septraction .top (.nom i))) :=
      HyBBIExtDerives.of_bbiValid
        (φ := (BBIFormula.var (HyBBIFormula.nom i)).imp
          (BBIFormula.septraction .top (.var (.nom i)))) (fun _ F v r ↦ by
            simp only [BBIFormula.forces_imp, BBIFormula.forces_septraction, BBIFormula.forces_top,
              BBIFormula.forces_var]
            intro hr
            exact ⟨F.e, r, (F.identity_right r r).mpr rfl, trivial, hr⟩)
    exact .mp (HyBBIExtDerives.at_imp i hBBI) (.axAtSelf i)
  | axTransNom i j k => exact hyToBBI_sound_axTransNom (hyToBBI '' Ax) i j k
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | subst σ _ ih =>
    rw [← hyToBBI_subst]
    exact .subst σ ih
  | nec _ ih =>
    have hweak : HyBBIExtDerives (hyToBBI '' Ax)
        ((HyBBIFormula.top.sepConj .top).imp (hyToBBI _)) :=
      .mp (HyBBIExtDerives.of_propTaut fun v ↦ by
        simp only [HyBBIExtDerives.eval_toPropForm_imp, HyBBIExtDerives.eval_toPropForm_sepConj]
        cases (HyBBIExtDerives.toPropForm (hyToBBI _)).eval v <;>
          cases v (HyBBIFormula.sepConj .top .top) <;> rfl) ih
    exact .mp (.wand2 hweak) HyBBIExtDerives.top_intro
  | genAt i _ ih => exact .genAt i ih
  | name hn _ ih => exact .name (mt (hyToBBI_occursNom_iff _ _).mp hn) ih
  | boundedGen hne hn _ ih => exact hyToBBI_sound_boundedGen hne hn ih

/-- Base embedding soundness: `HyS4Derives φ → HyBBIDerives (hyToBBI φ)` under `[Infinite N]`. -/
theorem hyToBBI_sound [Infinite N] {φ : HyModalFormula K N} (h : HyS4Derives φ) :
    HyBBIDerives (hyToBBI φ) := by
  simpa only [Set.image_empty] using hyToBBI_sound_ext (Ax := ∅) h

end SyntacticForwardSoundness

section SyntacticReverseSoundness

variable {K : Type u} {N : Type v}

private theorem hyToModal_of_classicalAxiom {Ax : Set (HyModalFormula K N)}
    {φ : HyBBIFormula K N} (hc : ClassicalAxiom .top .bot .neg .and .or φ) :
    HyS4ExtDerives Ax (hyToModal φ) := by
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

private theorem hyToModal_septraction_iff {Ax : Set (HyModalFormula K N)}
    (α β : HyBBIFormula K N) :
    HyS4ExtDerives Ax
      ((hyToModal (α.septraction β)).iff
        (((hyToModal α).and (hyToModal β)).and (hyToModal β).dia)) := by
  let A := hyToModal α
  let B := hyToModal β
  have hDia : HyS4ExtDerives Ax (B.dia.iff B.neg.box.neg) :=
    HyS4ExtDerives.iff_intro (.axDia_mp B) (.axDia_mpr B)
  have step : HyS4ExtDerives Ax
      ((B.dia.iff B.neg.box.neg).imp
        ((hyToModal (α.septraction β)).iff ((A.and B).and B.dia))) :=
    HyS4ExtDerives.of_propTaut fun v ↦ by
      simp only [HyBBIFormula.septraction_def, hyToModal_neg, hyToModal_magicWand,
        HyS4ExtDerives.eval_toPropForm_iff, HyS4ExtDerives.eval_toPropForm_neg,
        HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_or,
        HyS4ExtDerives.eval_toPropForm_and, HyS4ExtDerives.eval_toPropForm_box,
        HyS4ExtDerives.eval_toPropForm_dia]
      cases (HyS4ExtDerives.toPropForm A).eval v <;>
        cases (HyS4ExtDerives.toPropForm B).eval v <;>
        cases v B.dia <;> cases v B.neg.box <;> rfl
  exact .mp step hDia

/-- Nominal-reachability lift: $(@_k \beta \land @_i \Diamond k) \to @_i \Diamond \beta$. -/
theorem hyS4_at_dia_of_at_nom_dia {Ax : Set (HyModalFormula K N)}
    (i k : N) (β : HyModalFormula K N) :
    HyS4ExtDerives Ax
      (((HyModalFormula.at k β).and (.at i (.dia (.nom k)))).imp (.at i β.dia)) := by
  have hAgree : HyS4ExtDerives Ax ((HyModalFormula.at k β).imp ((HyModalFormula.nom k).imp β)) := by
    have step : HyS4ExtDerives Ax
        (((HyModalFormula.nom k).imp (β.iff (.at k β))).imp
          ((HyModalFormula.at k β).imp ((HyModalFormula.nom k).imp β))) :=
      HyS4ExtDerives.of_propTaut fun v ↦ by
        simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_iff,
          HyS4ExtDerives.eval_toPropForm_nom, HyS4ExtDerives.eval_toPropForm_at]
        cases v (HyModalFormula.nom k) <;> cases (HyS4ExtDerives.toPropForm β).eval v <;>
          cases v (HyModalFormula.at k β) <;> rfl
    exact .mp step (.axNomAgree k β)
  have hBoxImp : HyS4ExtDerives Ax
      ((HyModalFormula.at k β).box.imp ((HyModalFormula.nom k).imp β).box) :=
    HyS4ExtDerives.box_imp hAgree
  have hNecContra : HyS4ExtDerives Ax
      (((HyModalFormula.nom k).imp β).box.imp (β.neg.imp (HyModalFormula.nom k).neg).box) :=
    HyS4ExtDerives.box_imp (HyS4ExtDerives.of_propTaut fun v ↦ by
      simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_neg,
        HyS4ExtDerives.eval_toPropForm_nom]
      cases v (HyModalFormula.nom k) <;> cases (HyS4ExtDerives.toPropForm β).eval v <;> rfl)
  have hDiaImp : HyS4ExtDerives Ax
      ((HyModalFormula.at k β).imp ((HyModalFormula.nom k).dia.imp β.dia)) := by
    have hbox := HyS4ExtDerives.imp_trans (HyS4ExtDerives.at_box_of_at k β)
      (HyS4ExtDerives.imp_trans hBoxImp
        (HyS4ExtDerives.imp_trans hNecContra (.axK β.neg (HyModalFormula.nom k).neg)))
    have step : HyS4ExtDerives Ax
        (((HyModalFormula.at k β).imp (β.neg.box.imp (HyModalFormula.nom k).neg.box)).imp
          ((((HyModalFormula.nom k).dia).imp (HyModalFormula.nom k).neg.box.neg).imp
            ((β.neg.box.neg.imp β.dia).imp
              ((HyModalFormula.at k β).imp ((HyModalFormula.nom k).dia.imp β.dia))))) :=
      HyS4ExtDerives.of_propTaut fun v ↦ by
        simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_neg,
          HyS4ExtDerives.eval_toPropForm_at, HyS4ExtDerives.eval_toPropForm_box,
          HyS4ExtDerives.eval_toPropForm_dia]
        cases v (HyModalFormula.at k β) <;> cases v β.neg.box <;>
          cases v (HyModalFormula.nom k).neg.box <;>
          cases v (HyModalFormula.nom k).dia <;> cases v β.dia <;> rfl
    exact .mp (.mp (.mp step hbox) (.axDia_mp (.nom k))) (.axDia_mpr β)
  have hAt := HyS4ExtDerives.imp_trans (HyS4ExtDerives.at_imp i hDiaImp)
    (.axAtK i (.dia (.nom k)) β.dia)
  have hIdemp := HyS4ExtDerives.iff_right (HyS4ExtDerives.axAtIdemp (Ax := Ax) i k β)
  exact HyS4ExtDerives.uncurry (HyS4ExtDerives.imp_trans hIdemp hAt)

private theorem hyToModal_sound_axPasteSep (Ax : Set (HyModalFormula K N))
    (i k k' : N) (α β : HyBBIFormula K N) :
    HyS4ExtDerives Ax
      (hyToModal ((((HyBBIFormula.at i ((HyBBIFormula.nom k).sepConj (.nom k'))).and
        (.at k α)).and (.at k' β)).imp (.at i (α.sepConj β)))) := by
  let P := ((HyModalFormula.at i ((HyModalFormula.nom k).and (.nom k'))).and
    (.at k (hyToModal α))).and (.at k' (hyToModal β))
  have hP_kk' : HyS4ExtDerives Ax (P.imp (.at i ((HyModalFormula.nom k).and (.nom k')))) :=
    HyS4ExtDerives.imp_trans (.cpc (.and_left _ _)) (.cpc (.and_left _ _))
  have hP_k : HyS4ExtDerives Ax (P.imp (.at i (.nom k))) :=
    HyS4ExtDerives.imp_trans hP_kk' (HyS4ExtDerives.at_imp i (.cpc (.and_left _ _)))
  have hP_k' : HyS4ExtDerives Ax (P.imp (.at i (.nom k'))) :=
    HyS4ExtDerives.imp_trans hP_kk' (HyS4ExtDerives.at_imp i (.cpc (.and_right _ _)))
  have hP_α : HyS4ExtDerives Ax (P.imp (.at i (hyToModal α))) :=
    HyS4ExtDerives.imp_trans
      (HyS4ExtDerives.imp_and hP_k
        (HyS4ExtDerives.imp_trans (.cpc (.and_left _ _)) (.cpc (.and_right _ _))))
      (HyS4ExtDerives.at_trans i k (hyToModal α))
  have hP_β : HyS4ExtDerives Ax (P.imp (.at i (hyToModal β))) :=
    HyS4ExtDerives.imp_trans (HyS4ExtDerives.imp_and hP_k' (.cpc (.and_right _ _)))
      (HyS4ExtDerives.at_trans i k' (hyToModal β))
  exact HyS4ExtDerives.imp_trans (HyS4ExtDerives.imp_and hP_α hP_β)
    (HyS4ExtDerives.at_and_intro i (hyToModal α) (hyToModal β))

private theorem hyToModal_sound_axPasteSept (Ax : Set (HyModalFormula K N))
    (i k k' : N) (α β : HyBBIFormula K N) :
    HyS4ExtDerives Ax
      (hyToModal ((((HyBBIFormula.at i ((HyBBIFormula.nom k).septraction (.nom k'))).and
        (.at k α)).and (.at k' β)).imp (.at i (α.septraction β)))) := by
  let P := ((HyModalFormula.at i (hyToModal ((HyBBIFormula.nom k).septraction (.nom k')))).and
    (.at k (hyToModal α))).and (.at k' (hyToModal β))
  have hP_kk' : HyS4ExtDerives Ax
      (P.imp (.at i (((HyModalFormula.nom k).and (.nom k')).and (.dia (.nom k'))))) :=
    HyS4ExtDerives.imp_trans
      (HyS4ExtDerives.imp_trans (.cpc (.and_left _ _)) (.cpc (.and_left _ _)))
      (HyS4ExtDerives.at_imp i
        (HyS4ExtDerives.iff_left (hyToModal_septraction_iff (.nom k) (.nom k'))))
  have hP_k : HyS4ExtDerives Ax (P.imp (.at i (.nom k))) :=
    HyS4ExtDerives.imp_trans hP_kk'
      (HyS4ExtDerives.at_imp i
        (HyS4ExtDerives.imp_trans (.cpc (.and_left _ _)) (.cpc (.and_left _ _))))
  have hP_k' : HyS4ExtDerives Ax (P.imp (.at i (.nom k'))) :=
    HyS4ExtDerives.imp_trans hP_kk'
      (HyS4ExtDerives.at_imp i
        (HyS4ExtDerives.imp_trans (.cpc (.and_left _ _)) (.cpc (.and_right _ _))))
  have hP_diak' : HyS4ExtDerives Ax (P.imp (.at i (.dia (.nom k')))) :=
    HyS4ExtDerives.imp_trans hP_kk' (HyS4ExtDerives.at_imp i (.cpc (.and_right _ _)))
  have hP_α : HyS4ExtDerives Ax (P.imp (.at i (hyToModal α))) :=
    HyS4ExtDerives.imp_trans
      (HyS4ExtDerives.imp_and hP_k
        (HyS4ExtDerives.imp_trans (.cpc (.and_left _ _)) (.cpc (.and_right _ _))))
      (HyS4ExtDerives.at_trans i k (hyToModal α))
  have hP_β : HyS4ExtDerives Ax (P.imp (.at i (hyToModal β))) :=
    HyS4ExtDerives.imp_trans (HyS4ExtDerives.imp_and hP_k' (.cpc (.and_right _ _)))
      (HyS4ExtDerives.at_trans i k' (hyToModal β))
  have hP_diaβ : HyS4ExtDerives Ax (P.imp (.at i (hyToModal β).dia)) :=
    HyS4ExtDerives.imp_trans (HyS4ExtDerives.imp_and (.cpc (.and_right _ _)) hP_diak')
      (hyS4_at_dia_of_at_nom_dia i k' (hyToModal β))
  have hConj := HyS4ExtDerives.imp_trans
    (HyS4ExtDerives.imp_and
      (HyS4ExtDerives.imp_trans (HyS4ExtDerives.imp_and hP_α hP_β)
        (HyS4ExtDerives.at_and_intro i (hyToModal α) (hyToModal β)))
      hP_diaβ)
    (HyS4ExtDerives.at_and_intro i ((hyToModal α).and (hyToModal β)) (hyToModal β).dia)
  exact HyS4ExtDerives.imp_trans hConj
    (HyS4ExtDerives.at_imp i (HyS4ExtDerives.iff_right (hyToModal_septraction_iff α β)))

private theorem hyToModal_sound_sr1 {Ax : Set (HyModalFormula K N)}
    {i k k' : N} {α β γ : HyBBIFormula K N}
    (ha : ¬ α.OccursNom k) (hb : ¬ β.OccursNom k) (hc : ¬ γ.OccursNom k) (hk_i : k ≠ i)
    (ha' : ¬ α.OccursNom k') (hb' : ¬ β.OccursNom k') (hc' : ¬ γ.OccursNom k') (hk'_i : k' ≠ i)
    (ih : HyS4ExtDerives Ax (hyToModal
      ((((HyBBIFormula.at i ((HyBBIFormula.nom k).sepConj (.nom k'))).and (.at k α)).and
        (.at k' β)).imp γ))) :
    HyS4ExtDerives Ax (hyToModal ((HyBBIFormula.at i (α.sepConj β)).imp γ)) := by
  classical
  let σ : N → N := fun x ↦ if x = k ∨ x = k' then i else x
  have hσi : σ i = i := ite_eq_right_iff.mpr fun hor ↦ False.elim (hor.elim hk_i.symm hk'_i.symm)
  have hσk : σ k = i := ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (Or.inl rfl))
  have hσk' : σ k' = i := ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (Or.inr rfl))
  have hfix : ∀ (φ : HyModalFormula K N), ¬ φ.OccursNom k → ¬ φ.OccursNom k' →
      φ.subst σ = φ := fun φ hk hk' ↦
    HyModalFormula.subst_eq_self_of_occursNom fun m hm ↦
      ite_eq_right_iff.mpr fun hor ↦
        False.elim (hor.elim (fun he ↦ hk (he ▸ hm)) (fun he ↦ hk' (he ▸ hm)))
  have hα' := hfix (hyToModal α) (mt (hyToModal_occursNom_iff _ _).mp ha)
    (mt (hyToModal_occursNom_iff _ _).mp ha')
  have hβ' := hfix (hyToModal β) (mt (hyToModal_occursNom_iff _ _).mp hb)
    (mt (hyToModal_occursNom_iff _ _).mp hb')
  have hγ' := hfix (hyToModal γ) (mt (hyToModal_occursNom_iff _ _).mp hc)
    (mt (hyToModal_occursNom_iff _ _).mp hc')
  have hSub : HyS4ExtDerives Ax
      ((((HyModalFormula.at i ((HyModalFormula.nom i).and (.nom i))).and
          (.at i (hyToModal α))).and (.at i (hyToModal β))).imp (hyToModal γ)) := by
    have hs := HyS4ExtDerives.subst σ ih
    simpa [hyToModal_imp, hyToModal_and, hyToModal_at, hyToModal_sepConj, hyToModal_nom,
      hσi, hσk, hσk', hα', hβ', hγ'] using hs
  let Q := HyModalFormula.at i ((hyToModal α).and (hyToModal β))
  have hTaut : HyS4ExtDerives Ax (.at i ((HyModalFormula.nom i).and (.nom i))) :=
    .mp (HyS4ExtDerives.at_and_intro i (.nom i) (.nom i))
      (.mp (.mp (.cpc (.and_intro _ _)) (.axAtSelf i)) (.axAtSelf i))
  have hSelf : HyS4ExtDerives Ax (Q.imp (.at i ((HyModalFormula.nom i).and (.nom i)))) :=
    .mp (HyS4ExtDerives.of_propTaut fun v ↦ by
      simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_at]
      cases v (HyModalFormula.at i ((HyModalFormula.nom i).and (.nom i))) <;>
        cases (HyS4ExtDerives.toPropForm Q).eval v <;> rfl) hTaut
  have hL : HyS4ExtDerives Ax (Q.imp (.at i (hyToModal α))) :=
    HyS4ExtDerives.at_imp i (.cpc (.and_left _ _))
  have hR : HyS4ExtDerives Ax (Q.imp (.at i (hyToModal β))) :=
    HyS4ExtDerives.at_imp i (.cpc (.and_right _ _))
  exact HyS4ExtDerives.imp_trans (HyS4ExtDerives.imp_and (HyS4ExtDerives.imp_and hSelf hL) hR) hSub

private theorem hyToModal_sound_sr2 {Ax : Set (HyModalFormula K N)}
    {i k k' : N} {α β γ : HyBBIFormula K N}
    (ha : ¬ α.OccursNom k) (hb : ¬ β.OccursNom k) (hc : ¬ γ.OccursNom k) (hk_i : k ≠ i)
    (ha' : ¬ α.OccursNom k') (hb' : ¬ β.OccursNom k') (hc' : ¬ γ.OccursNom k') (hk'_i : k' ≠ i)
    (ih : HyS4ExtDerives Ax (hyToModal
      ((((HyBBIFormula.at i ((HyBBIFormula.nom k).septraction (.nom k'))).and (.at k α)).and
        (.at k' β)).imp γ))) :
    HyS4ExtDerives Ax (hyToModal ((HyBBIFormula.at i (α.septraction β)).imp γ)) := by
  classical
  let σ : N → N := fun x ↦ if x = k ∨ x = k' then i else x
  have hσi : σ i = i := ite_eq_right_iff.mpr fun hor ↦ False.elim (hor.elim hk_i.symm hk'_i.symm)
  have hσk : σ k = i := ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (Or.inl rfl))
  have hσk' : σ k' = i := ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (Or.inr rfl))
  have hfix : ∀ (φ : HyModalFormula K N), ¬ φ.OccursNom k → ¬ φ.OccursNom k' →
      φ.subst σ = φ := fun φ hk hk' ↦
    HyModalFormula.subst_eq_self_of_occursNom fun m hm ↦
      ite_eq_right_iff.mpr fun hor ↦
        False.elim (hor.elim (fun he ↦ hk (he ▸ hm)) (fun he ↦ hk' (he ▸ hm)))
  have hα' := hfix (hyToModal α) (mt (hyToModal_occursNom_iff _ _).mp ha)
    (mt (hyToModal_occursNom_iff _ _).mp ha')
  have hβ' := hfix (hyToModal β) (mt (hyToModal_occursNom_iff _ _).mp hb)
    (mt (hyToModal_occursNom_iff _ _).mp hb')
  have hγ' := hfix (hyToModal γ) (mt (hyToModal_occursNom_iff _ _).mp hc)
    (mt (hyToModal_occursNom_iff _ _).mp hc')
  have hSub : HyS4ExtDerives Ax
      ((((HyModalFormula.at i (hyToModal ((HyBBIFormula.nom i).septraction (.nom i)))).and
          (.at i (hyToModal α))).and (.at i (hyToModal β))).imp (hyToModal γ)) := by
    have hs := HyS4ExtDerives.subst σ ih
    simpa [hyToModal_imp, hyToModal_and, hyToModal_at, hyToModal_nom,
      HyBBIFormula.septraction_def, hyToModal_neg, hyToModal_magicWand,
      hσi, hσk, hσk', hα', hβ', hγ'] using hs
  let Q := HyModalFormula.at i (hyToModal (α.septraction β))
  have hSelf : HyS4ExtDerives Ax
      (Q.imp (.at i (hyToModal ((HyBBIFormula.nom i).septraction (.nom i))))) := by
    have h1 := HyS4ExtDerives.at_and_intro (Ax := Ax) i (.nom i) (.nom i)
    have h2 := HyS4ExtDerives.at_and_intro (Ax := Ax) i
      ((HyModalFormula.nom i).and (.nom i)) (.dia (.nom i))
    have hBack := HyS4ExtDerives.at_imp i
      (HyS4ExtDerives.iff_right (hyToModal_septraction_iff (Ax := Ax) (.nom i) (.nom i)))
    have hAnd := HyS4ExtDerives.mp h1
      (.mp (.mp (.cpc (.and_intro _ _)) (.axAtSelf i)) (.axAtSelf i))
    have hTaut : HyS4ExtDerives Ax
        (.at i (hyToModal ((HyBBIFormula.nom i).septraction (.nom i)))) :=
      .mp hBack (.mp h2 (.mp (.mp (.cpc (.and_intro _ _)) hAnd) (.axReflNom i)))
    exact .mp (HyS4ExtDerives.of_propTaut fun v ↦ by
      simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_at]
      cases v (HyModalFormula.at i (hyToModal ((HyBBIFormula.nom i).septraction (.nom i)))) <;>
        cases (HyS4ExtDerives.toPropForm Q).eval v <;> rfl) hTaut
  have hUnpack := HyS4ExtDerives.at_imp i
    (HyS4ExtDerives.iff_left (hyToModal_septraction_iff (Ax := Ax) α β))
  have hL : HyS4ExtDerives Ax (Q.imp (.at i (hyToModal α))) :=
    HyS4ExtDerives.imp_trans hUnpack
      (HyS4ExtDerives.at_imp i (HyS4ExtDerives.imp_trans (.cpc (.and_left _ _))
        (.cpc (.and_left _ _))))
  have hR : HyS4ExtDerives Ax (Q.imp (.at i (hyToModal β))) :=
    HyS4ExtDerives.imp_trans hUnpack
      (HyS4ExtDerives.at_imp i (HyS4ExtDerives.imp_trans (.cpc (.and_left _ _))
        (.cpc (.and_right _ _))))
  exact HyS4ExtDerives.imp_trans (HyS4ExtDerives.imp_and (HyS4ExtDerives.imp_and hSelf hL) hR) hSub

/-- Purely syntactic soundness of the reverse translation `hyToModal` (`[-]'`) for arbitrary
axiomatic extensions `HyBBIExtDerives Ax` when `N` is infinite. -/
theorem hyToModal_sound_ext [Infinite N] {Ax : Set (HyBBIFormula K N)} {φ : HyBBIFormula K N}
    (h : HyBBIExtDerives Ax φ) : HyS4ExtDerives (hyToModal '' Ax) (hyToModal φ) := by
  induction h with
  | cpc hc => exact hyToModal_of_classicalAxiom hc
  | ax_mem hm => exact .ax_mem (Set.mem_image_of_mem _ hm)
  | b1 α =>
    exact HyS4ExtDerives.of_propTaut fun v ↦ by
      simp only [hyToModal_imp, hyToModal_sepConj, hyToModal_unitI,
        HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_and,
        HyS4ExtDerives.eval_toPropForm_top]
      cases (HyS4ExtDerives.toPropForm (hyToModal α)).eval v <;> rfl
  | b2 α =>
    exact HyS4ExtDerives.of_propTaut fun v ↦ by
      simp only [hyToModal_imp, hyToModal_sepConj, hyToModal_unitI,
        HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_and,
        HyS4ExtDerives.eval_toPropForm_top]
      cases (HyS4ExtDerives.toPropForm (hyToModal α)).eval v <;> rfl
  | b3 α β =>
    exact HyS4ExtDerives.of_propTaut fun v ↦ by
      simp only [hyToModal_imp, hyToModal_sepConj,
        HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_and]
      cases (HyS4ExtDerives.toPropForm (hyToModal α)).eval v <;>
        cases (HyS4ExtDerives.toPropForm (hyToModal β)).eval v <;> rfl
  | b4 α β γ =>
    exact HyS4ExtDerives.of_propTaut fun v ↦ by
      simp only [hyToModal_imp, hyToModal_sepConj,
        HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_and]
      cases (HyS4ExtDerives.toPropForm (hyToModal α)).eval v <;>
        cases (HyS4ExtDerives.toPropForm (hyToModal β)).eval v <;>
        cases (HyS4ExtDerives.toPropForm (hyToModal γ)).eval v <;> rfl
  | axAtK i α β => exact .axAtK i (hyToModal α) (hyToModal β)
  | axAtNeg i α => exact .axAtNeg i (hyToModal α)
  | axNomImp i α =>
    have step : HyS4ExtDerives (hyToModal '' Ax)
        (((HyModalFormula.nom i).imp ((hyToModal α).iff (.at i (hyToModal α)))).imp
          (hyToModal ((HyBBIFormula.nom i).imp (α.imp (.at i α))))) :=
      HyS4ExtDerives.of_propTaut fun v ↦ by
        simp only [hyToModal_imp, hyToModal_nom, hyToModal_at,
          HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_iff,
          HyS4ExtDerives.eval_toPropForm_nom, HyS4ExtDerives.eval_toPropForm_at]
        cases v (HyModalFormula.nom i) <;>
          cases (HyS4ExtDerives.toPropForm (hyToModal α)).eval v <;>
          cases v (HyModalFormula.at i (hyToModal α)) <;> rfl
    exact .mp step (.axNomAgree i (hyToModal α))
  | axAtSelf i => exact .axAtSelf i
  | axAtSymm i k => exact HyS4ExtDerives.at_symm i k
  | axAtTrans i k α => exact HyS4ExtDerives.at_trans i k (hyToModal α)
  | axAtIdemp i j α => exact .axAtIdemp i j (hyToModal α)
  | axPasteSep i k k' α β => exact hyToModal_sound_axPasteSep (hyToModal '' Ax) i k k' α β
  | axPasteSept i k k' α β => exact hyToModal_sound_axPasteSept (hyToModal '' Ax) i k k' α β
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | @wand1 α β γ _ ih =>
    have hT : HyS4ExtDerives (hyToModal '' Ax) ((hyToModal γ).box.imp (hyToModal γ)) :=
      HyS4ExtDerives.axT (hyToModal γ)
    have hUn := HyS4ExtDerives.uncurry ih
    have hEnd : HyS4ExtDerives (hyToModal '' Ax)
        (((hyToModal γ).box.or (hyToModal γ)).imp (hyToModal γ)) := by
      have step : HyS4ExtDerives (hyToModal '' Ax)
          (((hyToModal γ).box.imp (hyToModal γ)).imp
            (((hyToModal γ).box.or (hyToModal γ)).imp (hyToModal γ))) :=
        HyS4ExtDerives.of_propTaut fun v ↦ by
          simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_or,
            HyS4ExtDerives.eval_toPropForm_box]
          cases v (hyToModal γ).box <;>
            cases (HyS4ExtDerives.toPropForm (hyToModal γ)).eval v <;> rfl
      exact .mp step hT
    exact HyS4ExtDerives.imp_trans hUn hEnd
  | @wand2 α β γ _ ih =>
    have hC := HyS4ExtDerives.curry ih
    have hOut : HyS4ExtDerives (hyToModal '' Ax)
        ((hyToModal γ).imp ((hyToModal γ).box.or (hyToModal γ))) := .cpc (.or_right _ _)
    have step : HyS4ExtDerives (hyToModal '' Ax)
        (((hyToModal α).imp ((hyToModal β).imp (hyToModal γ))).imp
          (((hyToModal γ).imp ((hyToModal γ).box.or (hyToModal γ))).imp
            ((hyToModal α).imp ((hyToModal β).imp ((hyToModal γ).box.or (hyToModal γ)))))) :=
      HyS4ExtDerives.of_propTaut fun v ↦ by
        simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_or,
          HyS4ExtDerives.eval_toPropForm_box]
        cases (HyS4ExtDerives.toPropForm (hyToModal α)).eval v <;>
          cases (HyS4ExtDerives.toPropForm (hyToModal β)).eval v <;>
          cases (HyS4ExtDerives.toPropForm (hyToModal γ)).eval v <;>
          cases v (hyToModal γ).box <;> rfl
    exact .mp (.mp step hC) hOut
  | @sep_mono α β γ δ _ _ ih1 ih2 =>
    exact HyS4ExtDerives.imp_and
      (HyS4ExtDerives.imp_trans (.cpc (.and_left _ _)) ih1)
      (HyS4ExtDerives.imp_trans (.cpc (.and_right _ _)) ih2)
  | subst σ _ ih =>
    rw [← hyToModal_subst]
    exact .subst σ ih
  | genAt i _ ih => exact .genAt i ih
  | name hn _ ih => exact .name (mt (hyToModal_occursNom_iff _ _).mp hn) ih
  | sr1 _ ha hb hc hk_i ha' hb' hc' hk'_i _ ih =>
    exact hyToModal_sound_sr1 ha hb hc hk_i ha' hb' hc' hk'_i ih
  | sr2 _ ha hb hc hk_i ha' hb' hc' hk'_i _ ih =>
    exact hyToModal_sound_sr2 ha hb hc hk_i ha' hb' hc' hk'_i ih

/-- Base reverse-translation soundness: `HyBBIDerives φ → HyS4Derives (hyToModal φ)` under
`[Infinite N]`. -/
theorem hyToModal_sound [Infinite N] {φ : HyBBIFormula K N} (h : HyBBIDerives φ) :
    HyS4Derives (hyToModal φ) := by
  simpa only [Set.image_empty] using hyToModal_sound_ext (Ax := ∅) h

end SyntacticReverseSoundness

section CancellationAndCounterexamples

variable {K : Type u} {N : Type v}

/-- Sharp characterization of `hyToModal ∘ hyToBBI` in `HyS4Derives`: under `[Infinite N]`,
every hybrid formula $\varphi$ satisfies $\vdash_{\mathbf{S4}_{\mathcal{H}(@)}}
[t(\varphi)]' \leftrightarrow \mathrm{hyStripModal}(\varphi)$ (deleting all modalities). -/
theorem hyToModal_hyToBBI_iff_hyStripModal [Infinite N] (φ : HyModalFormula K N) :
    HyS4Derives ((hyToModal (hyToBBI φ)).iff (hyStripModal φ)) := by
  induction φ with
  | var _ | nom _ | top | bot => exact HyS4ExtDerives.iff_refl _
  | and _ _ ih1 ih2 => exact HyS4ExtDerives.and_iff_cong ih1 ih2
  | or _ _ ih1 ih2 => exact HyS4ExtDerives.or_iff_cong ih1 ih2
  | neg _ ih => exact HyS4ExtDerives.neg_iff_cong ih
  | «at» i _ ih => exact HyS4ExtDerives.at_iff_cong i ih
  | box φ ih =>
    let X := hyToModal (hyToBBI φ)
    have hT : HyS4Derives (X.box.imp X) := HyS4ExtDerives.axT X
    have hBox : HyS4Derives ((hyToModal (hyToBBI φ.box)).iff X) := by
      have step : HyS4Derives ((X.box.imp X).imp ((hyToModal (hyToBBI φ.box)).iff X)) :=
        HyS4ExtDerives.of_propTaut fun v ↦ by
          simp only [hyToBBI_box, hyToModal_magicWand, hyToModal_top,
            HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_iff,
            HyS4ExtDerives.eval_toPropForm_or, HyS4ExtDerives.eval_toPropForm_top,
            HyS4ExtDerives.eval_toPropForm_box]
          cases (HyS4ExtDerives.toPropForm X).eval v <;> cases v X.box <;> rfl
      exact .mp step hT
    exact HyS4ExtDerives.iff_trans hBox ih
  | dia φ ih =>
    let X := hyToModal (hyToBBI φ)
    have hTneg : HyS4Derives (X.neg.box.imp X.neg) := HyS4ExtDerives.axT X.neg
    have hDual : HyS4Derives (X.imp X.dia) := by
      have step : HyS4Derives
          ((X.neg.box.imp X.neg).imp ((X.neg.box.neg.imp X.dia).imp (X.imp X.dia))) :=
        HyS4ExtDerives.of_propTaut fun v ↦ by
          simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_neg,
            HyS4ExtDerives.eval_toPropForm_box, HyS4ExtDerives.eval_toPropForm_dia]
          cases (HyS4ExtDerives.toPropForm X).eval v <;>
            cases v X.neg.box <;> cases v X.dia <;> rfl
      exact .mp (.mp step hTneg) (.axDia_mpr X)
    have hSeptr := hyToModal_septraction_iff (Ax := (∅ : Set (HyModalFormula K N)))
      .top (hyToBBI φ)
    have hDia : HyS4Derives ((hyToModal (hyToBBI φ.dia)).iff X) := by
      have step : HyS4Derives
          (((hyToModal (HyBBIFormula.top.septraction (hyToBBI φ))).iff
              ((HyModalFormula.top.and X).and X.dia)).imp
            ((X.imp X.dia).imp
              ((hyToModal (HyBBIFormula.top.septraction (hyToBBI φ))).iff X))) :=
        HyS4ExtDerives.of_propTaut fun v ↦ by
          simp only [hyToModal_top, HyBBIFormula.septraction_def,
            hyToModal_neg, hyToModal_magicWand,
            HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_iff,
            HyS4ExtDerives.eval_toPropForm_and, HyS4ExtDerives.eval_toPropForm_top,
            HyS4ExtDerives.eval_toPropForm_neg, HyS4ExtDerives.eval_toPropForm_or,
            HyS4ExtDerives.eval_toPropForm_box, HyS4ExtDerives.eval_toPropForm_dia]
          cases (HyS4ExtDerives.toPropForm X).eval v <;>
            cases v X.neg.box <;> cases v X.dia <;> rfl
      exact .mp (.mp step hSeptr) hDual
    exact HyS4ExtDerives.iff_trans hDia ih

/-- Counterexample on $\alpha = \Box p_0$: on the 2-world universal reflexive-transitive frame
`Bool` with $V(p_0) = \{\mathrm{false}\}$, $\Box p_0 \leftrightarrow [t(\Box p_0)]'$ fails at
`false`, so it is not `HyS4Derives`-provable. -/
theorem not_hyS4_toModal_toBBI_iff_box :
    let α : HyModalFormula ℕ ℕ := (HyModalFormula.var 0).box
    ∃ (R : SetRel Bool Bool), R.IsRefl ∧ R.IsTrans ∧
      ¬ (α.iff (hyToModal (hyToBBI α))).ValidOnFrame R ∧
      ¬ HyS4Derives (α.iff (hyToModal (hyToBBI α))) := by
  intro α
  let R : SetRel Bool Bool := Set.univ
  have hRefl : R.IsRefl := ⟨fun _ ↦ trivial⟩
  have hTrans : R.IsTrans := ⟨fun _ _ _ _ _ ↦ trivial⟩
  have hNotVal : ¬ (α.iff (hyToModal (hyToBBI α))).ValidOnFrame R := by
    intro hval
    have h0 := hval (fun _ ↦ {false}) (fun _ ↦ false) false
    simp only [α, hyToBBI_box, hyToModal_magicWand, hyToModal_top,
      HyModalFormula.satisfies_iff, HyModalFormula.satisfies_box, HyModalFormula.satisfies_imp,
      HyModalFormula.satisfies_top, HyModalFormula.satisfies_or, HyModalFormula.satisfies_var,
      true_implies] at h0
    have hRHS : (∀ v : Bool, (false, v) ∈ R → v ∈ ({false} : Set Bool)) ∨
        (false ∈ ({false} : Set Bool)) := Or.inr rfl
    exact Bool.noConfusion ((h0.mpr hRHS) true trivial)
  exact ⟨R, hRefl, hTrans, hNotVal,
    fun hd ↦ hNotVal (HyS4ExtDerives.validOnFrame R hd)⟩

/-- Counterexample on $\alpha = \Diamond p_0$: on the 2-world universal reflexive-transitive frame
`Bool` with $V(p_0) = \{\mathrm{true}\}$, $\Diamond p_0 \leftrightarrow [t(\Diamond p_0)]'$ fails at
`false`, so it is not `HyS4Derives`-provable. -/
theorem not_hyS4_toModal_toBBI_iff_dia :
    let α : HyModalFormula ℕ ℕ := (HyModalFormula.var 0).dia
    ∃ (R : SetRel Bool Bool), R.IsRefl ∧ R.IsTrans ∧
      ¬ (α.iff (hyToModal (hyToBBI α))).ValidOnFrame R ∧
      ¬ HyS4Derives (α.iff (hyToModal (hyToBBI α))) := by
  intro α
  let R : SetRel Bool Bool := Set.univ
  have hRefl : R.IsRefl := ⟨fun _ ↦ trivial⟩
  have hTrans : R.IsTrans := ⟨fun _ _ _ _ _ ↦ trivial⟩
  have hNotVal : ¬ (α.iff (hyToModal (hyToBBI α))).ValidOnFrame R := by
    intro hval
    have h0 := hval (fun _ ↦ {true}) (fun _ ↦ false) false
    simp only [α, hyToBBI_dia, HyBBIFormula.septraction_def, hyToModal_neg, hyToModal_magicWand,
      hyToModal_top, HyModalFormula.satisfies_iff, HyModalFormula.satisfies_dia,
      HyModalFormula.satisfies_neg, HyModalFormula.satisfies_imp, HyModalFormula.satisfies_top,
      HyModalFormula.satisfies_or, HyModalFormula.satisfies_box, HyModalFormula.satisfies_var,
      true_implies] at h0
    have hLHS : ∃ v : Bool, (false, v) ∈ R ∧ v ∈ ({true} : Set Bool) :=
      ⟨true, trivial, rfl⟩
    exact h0.mp hLHS (Or.inr fun hmem ↦ Bool.noConfusion hmem)
  exact ⟨R, hRefl, hTrans, hNotVal,
    fun hd ↦ hNotVal (HyS4ExtDerives.validOnFrame R hd)⟩

end CancellationAndCounterexamples

end Papers.arxiv_2608_07203
