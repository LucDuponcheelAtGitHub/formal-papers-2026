module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Bezhanishvili, Jim de Groot, Lawrence
   S. Moss, "Modal Measurable Logics via a Modal Loomis-Sikorski Representation Theorem",
   arXiv:2606.31862, https://arxiv.org/abs/2606.31862, DOI: https://doi.org/10.4204/EPTCS.447.9.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31862.Prerequisites.Logic.Modal.SigmaModalAlgebra.Basic
public import Papers.arxiv_2606_31862.Syntax

/-!
# Algebraic Semantics and Algebraic Completeness for $\mathsf{K}_\sigma$ and $\mathsf{MLS}$

This module formalizes the algebraic semantics of the modal measurable language $\mathcal{L}_\sigma$
in $\sigma$-modal algebras and measurable $\sigma$-modal algebras, constructs the Lindenbaum–Tarski
algebras of $\mathsf{K}_\sigma \oplus \mathrm{Ax}$ and $\mathsf{MLS} \oplus \mathrm{Ax}$, and
proves soundness and completeness for both logics.

## Main declarations

- `Formula.eval`: interpretation of $\mathcal{L}_\sigma$-formulas in a `SigmaModalAlgebra` under a
  valuation `v : ℕ → α`.
- `AlgValid`, `AlgSetValid`, `SigmaMAValid`, `MMAValid`: algebraic validity in a single
  $\sigma$-modal algebra, in all $\sigma$-modal algebras validating $\mathrm{Ax}$, and in all
  measurable $\sigma$-modal algebras validating $\mathrm{Ax}$.
- `LindenbaumAlgebra`: the Lindenbaum–Tarski quotient algebra of $\mathcal{L}_\sigma$ modulo
  provable bi-implication in $\mathsf{K}_\sigma \oplus \mathrm{Ax}$ (`hasIDC = false`) or
  $\mathsf{MLS} \oplus \mathrm{Ax}$ (`hasIDC = true`), equipped with `SigmaModalAlgebra` and
  (when `hasIDC = true`) `MeasurableSigmaModalAlgebra` instances.
- `ksigma_sound_and_complete`: soundness and completeness of $\mathsf{K}_\sigma \oplus \mathrm{Ax}$
  with respect to $\sigma$-modal algebras validating $\mathrm{Ax}$.
- `mls_sound_and_complete`: soundness and completeness of $\mathsf{MLS} \oplus \mathrm{Ax}$
  with respect to measurable $\sigma$-modal algebras validating $\mathrm{Ax}$.

## Source correspondence

- `aiml.tex` (Section 4):
  - Definition 4.1 (`aiml.tex:418-456`): `SigmaModalAlgebra`, `MeasurableSigmaModalAlgebra`
    (from `PaperLib.Logic.SigmaModalAlgebra.Basic`), `Formula.eval`, `AlgValid`,
    `SigmaMAValid`, `MMAValid`.
  - Definition 4.3, Lemma 4.4 (`lem:msa-quotient`), Proposition 4.5 (`prop:msa-quotient`,
    `aiml.tex:482-535`): `ModalSigmaIdeal`, `ModalSigmaIdeal.symmDiff_diamond_le`,
    `ModalSigmaIdeal.instSigmaModalAlgebraBooleanQuotient` (from
    `PaperLib.Logic.SigmaModalAlgebra.Basic`).
  - Theorem 4.6 (`thm:alg-comp`, `aiml.tex:541-569`): `ksigma_sound_and_complete` (part 1) and
    `mls_sound_and_complete` (part 2).

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2606_31862

/-! ### Algebraic interpretation and validity -/

section AlgebraicEvaluation

variable {α : Type*} [SigmaModalAlgebra α]

/-- Evaluation of an $\mathcal{L}_\sigma$-formula in a $\sigma$-modal algebra `α` under an
assignment `v : ℕ → α` to the propositional variables. -/
def Formula.eval (v : ℕ → α) : Formula → α
  | .var p => v p
  | .neg φ => (φ.eval v)ᶜ
  | .bigOr φ => SigmaBooleanAlgebra.csup fun n ↦ (φ n).eval v
  | .diamond φ => ModalAlgebra.diamond (φ.eval v)

@[simp]
lemma Formula.eval_var (v : ℕ → α) (p : ℕ) : (Formula.var p).eval v = v p := rfl

@[simp]
lemma Formula.eval_neg (v : ℕ → α) (φ : Formula) : (Formula.neg φ).eval v = (φ.eval v)ᶜ := rfl

@[simp]
lemma Formula.eval_bigOr (v : ℕ → α) (φ : ℕ → Formula) :
    (Formula.bigOr φ).eval v = SigmaBooleanAlgebra.csup fun n ↦ (φ n).eval v := rfl

@[simp]
lemma Formula.eval_diamond (v : ℕ → α) (φ : Formula) :
    (Formula.diamond φ).eval v = ModalAlgebra.diamond (φ.eval v) := rfl

@[simp]
lemma Formula.eval_or (v : ℕ → α) (φ ψ : Formula) :
    (φ.or ψ).eval v = φ.eval v ⊔ ψ.eval v := by
  have hfn : (fun n : ℕ ↦ (if n = 0 then φ else ψ).eval v) =
      fun n : ℕ ↦ if n = 0 then φ.eval v else ψ.eval v :=
    funext fun n ↦ by split_ifs <;> rfl
  rw [Formula.or_def, Formula.eval_bigOr, hfn, SigmaBooleanAlgebra.csup_pair]

@[simp]
lemma Formula.eval_top (v : ℕ → α) : Formula.top.eval v = ⊤ := by
  simp [Formula.top_def]

@[simp]
lemma Formula.eval_bot (v : ℕ → α) : Formula.bot.eval v = ⊥ := by
  simp [Formula.bot_def]

@[simp]
lemma Formula.eval_and (v : ℕ → α) (φ ψ : Formula) :
    (φ.and ψ).eval v = φ.eval v ⊓ ψ.eval v := by
  simp [Formula.and_def, compl_sup]

@[simp]
lemma Formula.eval_imp (v : ℕ → α) (φ ψ : Formula) :
    (φ.imp ψ).eval v = (φ.eval v)ᶜ ⊔ ψ.eval v := by
  simp [Formula.imp_def]

@[simp]
lemma Formula.eval_iff (v : ℕ → α) (φ ψ : Formula) :
    (φ.iff ψ).eval v = ((φ.eval v)ᶜ ⊔ ψ.eval v) ⊓ ((ψ.eval v)ᶜ ⊔ φ.eval v) := by
  simp [Formula.iff_def]

@[simp]
lemma Formula.eval_bigAnd (v : ℕ → α) (φ : ℕ → Formula) :
    (Formula.bigAnd φ).eval v = SigmaBooleanAlgebra.cinf fun n ↦ (φ n).eval v := by
  rw [Formula.bigAnd_def, SigmaBooleanAlgebra.cinf_def, Formula.eval_neg, Formula.eval_bigOr]
  simp only [Formula.eval_neg]

@[simp]
lemma Formula.eval_box (v : ℕ → α) (φ : Formula) :
    (Formula.box φ).eval v = ModalAlgebra.box (φ.eval v) := by
  rw [Formula.box_def, Formula.eval_neg, Formula.eval_diamond, Formula.eval_neg,
    ModalAlgebra.diamond_def, compl_compl, compl_compl]

/-- Substitution lemma for algebraic evaluation:
$\llbracket \varphi[\sigma] \rrbracket_v =
\llbracket \varphi \rrbracket_{p \mapsto \llbracket \sigma(p) \rrbracket_v}$. -/
theorem Formula.eval_subst (v : ℕ → α) (σ : ℕ → Formula) (φ : Formula) :
    (φ.subst σ).eval v = φ.eval fun p ↦ (σ p).eval v := by
  induction φ with
  | var p => rfl
  | neg ψ ih => simp [ih]
  | bigOr ψ ih =>
    simp only [Formula.subst_bigOr, Formula.eval_bigOr]
    exact SigmaBooleanAlgebra.csup_congr ih
  | diamond ψ ih => simp [ih]

end AlgebraicEvaluation

/-- Validity of a formula $\varphi$ in a $\sigma$-modal algebra `α`:
$\llbracket \varphi \rrbracket_v = \top$ for every assignment $v : \mathbb{N} \to \alpha$. -/
def AlgValid (α : Type*) [SigmaModalAlgebra α] (φ : Formula) : Prop :=
  ∀ v : ℕ → α, φ.eval v = ⊤

/-- Validity of a set of axioms $\mathrm{Ax}$ in a $\sigma$-modal algebra `α`. -/
def AlgSetValid (α : Type*) [SigmaModalAlgebra α] (Ax : Set Formula) : Prop :=
  ∀ φ ∈ Ax, AlgValid α φ

/-- Validity of $\varphi$ across all $\sigma$-modal algebras validating $\mathrm{Ax}$. -/
def SigmaMAValid (Ax : Set Formula) (φ : Formula) : Prop :=
  ∀ (α : Type) [SigmaModalAlgebra α], AlgSetValid α Ax → AlgValid α φ

/-- Validity of $\varphi$ across all measurable $\sigma$-modal algebras validating
$\mathrm{Ax}$. -/
def MMAValid (Ax : Set Formula) (φ : Formula) : Prop :=
  ∀ (α : Type) [MeasurableSigmaModalAlgebra α], AlgSetValid α Ax → AlgValid α φ

/-! ### Algebraic soundness -/

private lemma compl_sup_eq_top_iff_le {α : Type*} [BooleanAlgebra α] {a b : α} :
    aᶜ ⊔ b = ⊤ ↔ a ≤ b := by
  rw [sup_comm, ← himp_eq, himp_eq_top_iff]

private lemma provable_sound {hasIDC : Bool} {Ax : Set Formula} {α : Type}
    [instSMA : SigmaModalAlgebra α]
    (hidc : hasIDC = true →
      ∃ m : MeasurableSigmaModalAlgebra α, m.toSigmaModalAlgebra = instSMA)
    (hAx : AlgSetValid α Ax) {φ : Formula} (h : Provable hasIDC Ax φ) :
    AlgValid α φ := by
  intro v
  induction h with
  | ax_mem hφ σ =>
    rw [Formula.eval_subst]
    exact hAx _ hφ _
  | ax_k ψ χ =>
    simp only [Formula.eval_imp, compl_sup_eq_top_iff_le]
    rw [sup_comm, ← himp_eq]
    exact le_himp (α := α)
  | ax_s ψ χ θ =>
    simp only [Formula.eval_imp, compl_sup_eq_top_iff_le]
    rw [sup_comm, ← himp_eq, sup_comm, ← himp_eq, sup_comm, ← himp_eq, sup_comm, ← himp_eq,
      sup_comm, ← himp_eq, le_himp_iff, le_himp_iff]
    have h1 : (((Formula.eval v ψ ⇨ Formula.eval v χ ⇨ Formula.eval v θ) ⊓
          (Formula.eval v ψ ⇨ Formula.eval v χ)) ⊓ Formula.eval v ψ) ≤
        (Formula.eval v χ ⇨ Formula.eval v θ) :=
      le_trans (inf_le_inf_right _ inf_le_left) himp_inf_le
    have h2 : (((Formula.eval v ψ ⇨ Formula.eval v χ ⇨ Formula.eval v θ) ⊓
          (Formula.eval v ψ ⇨ Formula.eval v χ)) ⊓ Formula.eval v ψ) ≤
        Formula.eval v χ :=
      le_trans (inf_le_inf_right _ inf_le_right) himp_inf_le
    exact le_trans (le_inf h1 h2) himp_inf_le
  | ax_contra ψ χ =>
    simp only [Formula.eval_imp, Formula.eval_neg, compl_sup_eq_top_iff_le]
    rw [sup_comm, ← himp_eq, sup_comm, ← himp_eq, le_himp_iff, himp_eq, compl_compl,
      inf_sup_right, compl_inf_eq_bot, bot_sup_eq]
    exact inf_le_left
  | ax_or_left ψ χ =>
    simp only [Formula.eval_imp, Formula.eval_or, compl_sup_eq_top_iff_le]
    exact le_sup_left
  | ax_or_right ψ χ =>
    simp only [Formula.eval_imp, Formula.eval_or, compl_sup_eq_top_iff_le]
    exact le_sup_right
  | ax_or_elim ψ χ θ =>
    simp only [Formula.eval_imp, Formula.eval_or, compl_sup_eq_top_iff_le]
    rw [sup_comm (Formula.eval v ψ)ᶜ _, ← himp_eq,
      sup_comm (Formula.eval v χ)ᶜ _, ← himp_eq,
      sup_comm (Formula.eval v χ ⇨ Formula.eval v θ)ᶜ _, ← himp_eq,
      sup_comm (Formula.eval v ψ ⊔ Formula.eval v χ)ᶜ _, ← himp_eq,
      le_himp_iff, le_himp_iff]
    calc ((Formula.eval v ψ ⇨ Formula.eval v θ) ⊓ (Formula.eval v χ ⇨ Formula.eval v θ)) ⊓
          (Formula.eval v ψ ⊔ Formula.eval v χ)
        = (((Formula.eval v ψ ⇨ Formula.eval v θ) ⊓ (Formula.eval v χ ⇨ Formula.eval v θ)) ⊓
            Formula.eval v ψ) ⊔
          (((Formula.eval v ψ ⇨ Formula.eval v θ) ⊓ (Formula.eval v χ ⇨ Formula.eval v θ)) ⊓
            Formula.eval v χ) := inf_sup_left _ _ _
      _ ≤ ((Formula.eval v ψ ⇨ Formula.eval v θ) ⊓ Formula.eval v ψ) ⊔
          ((Formula.eval v χ ⇨ Formula.eval v θ) ⊓ Formula.eval v χ) :=
          sup_le_sup (inf_le_inf_right _ inf_le_left) (inf_le_inf_right _ inf_le_right)
      _ ≤ Formula.eval v θ := sup_le himp_inf_le himp_inf_le
  | ax_bigOr_intro ψ k =>
    simp only [Formula.eval_imp, Formula.eval_bigOr, compl_sup_eq_top_iff_le]
    exact SigmaBooleanAlgebra.le_csup (fun n ↦ Formula.eval v (ψ n)) k
  | ax_diamond_bigOr ψ =>
    simp only [Formula.eval_iff, Formula.eval_diamond, Formula.eval_bigOr,
      SigmaModalAlgebra.diamond_csup_eq, compl_sup_eq_top, inf_idem]
  | mp _ _ ih1 ih2 =>
    simp only [Formula.eval_imp, compl_sup_eq_top_iff_le] at ih1
    exact top_le_iff.mp (ih2 ▸ ih1)
  | rule_bigOr _ ih =>
    simp only [Formula.eval_imp, Formula.eval_bigOr, compl_sup_eq_top_iff_le] at ih ⊢
    exact SigmaBooleanAlgebra.csup_le ih
  | rule_diamond_neg _ ih =>
    simp only [Formula.eval_neg, compl_eq_top] at ih
    simp [ih]
  | rule_diamond_mono _ ih =>
    simp only [Formula.eval_imp, compl_sup_eq_top_iff_le] at ih ⊢
    exact ModalAlgebra.diamond_mono ih
  | rule_idc hidc_eq _ _ ih_bot ih_anti =>
    obtain ⟨m, rfl⟩ := hidc hidc_eq
    simp only [Formula.eval_neg, Formula.eval_bigAnd, compl_eq_top] at ih_bot ⊢
    simp only [Formula.eval_imp, compl_sup_eq_top_iff_le] at ih_anti
    exact m.cinf_diamond_eq_bot_of_antitone _ (antitone_nat_of_succ_le ih_anti) ih_bot

/-- Soundness of $\mathsf{K}_\sigma \oplus \mathrm{Ax}$ with respect to $\sigma$-modal algebras
validating $\mathrm{Ax}$. -/
theorem ksigma_sound {Ax : Set Formula} {φ : Formula}
    (h : KSigmaProvable Ax φ) : SigmaMAValid Ax φ := by
  intro α _ hAx
  exact provable_sound (fun hfalse ↦ by cases hfalse) hAx h

/-- Soundness of $\mathsf{MLS} \oplus \mathrm{Ax}$ with respect to measurable $\sigma$-modal
algebras validating $\mathrm{Ax}$. -/
theorem mls_sound {Ax : Set Formula} {φ : Formula}
    (h : MLSProvable Ax φ) : MMAValid Ax φ := by
  intro α instMMA hAx
  exact provable_sound (fun _ ↦ ⟨instMMA, rfl⟩) hAx h

/-! ### Lindenbaum–Tarski construction -/

/-- Setoid of provable bi-implication on `Formula`. -/
def provEquivSetoid (hasIDC : Bool) (Ax : Set Formula) : Setoid Formula where
  r := ProvEquiv hasIDC Ax
  iseqv := provEquiv_equivalence hasIDC Ax

/-- The Lindenbaum–Tarski algebra of $\mathcal{L}_\sigma$ modulo provable equivalence in
$\mathsf{K}_\sigma \oplus \mathrm{Ax}$ (`hasIDC = false`) or $\mathsf{MLS} \oplus \mathrm{Ax}$
(`hasIDC = true`). -/
abbrev LindenbaumAlgebra (hasIDC : Bool) (Ax : Set Formula) : Type :=
  Quotient (provEquivSetoid hasIDC Ax)

namespace LindenbaumAlgebra

variable {hasIDC : Bool} {Ax : Set Formula}

/-- Canonical quotient map from formulas into the Lindenbaum–Tarski algebra. -/
abbrev mk (hasIDC : Bool) (Ax : Set Formula) (φ : Formula) : LindenbaumAlgebra hasIDC Ax :=
  Quotient.mk (provEquivSetoid hasIDC Ax) φ

lemma sound {φ ψ : Formula} (h : Provable hasIDC Ax (φ.iff ψ)) :
    mk hasIDC Ax φ = mk hasIDC Ax ψ :=
  @Quotient.sound Formula (provEquivSetoid hasIDC Ax) φ ψ h

@[simp]
lemma mk_eq_mk_iff {φ ψ : Formula} :
    mk hasIDC Ax φ = mk hasIDC Ax ψ ↔ Provable hasIDC Ax (φ.iff ψ) :=
  Quotient.eq (r := provEquivSetoid hasIDC Ax)

lemma imp_resp {φ₁ φ₂ ψ₁ ψ₂ : Formula}
    (h1 : ProvEquiv hasIDC Ax φ₁ φ₂) (h2 : ProvEquiv hasIDC Ax ψ₁ ψ₂) :
    Provable hasIDC Ax (φ₁.imp ψ₁) ↔ Provable hasIDC Ax (φ₂.imp ψ₂) :=
  ⟨fun hp ↦ prov_imp_trans (prov_iff_mpr h1) (prov_imp_trans hp (prov_iff_mp h2)),
   fun hp ↦ prov_imp_trans (prov_iff_mp h1) (prov_imp_trans hp (prov_iff_mpr h2))⟩

private lemma prov_distrib_or_and_rev (φ ψ χ : Formula) :
    Provable hasIDC Ax (((φ.or ψ).and (φ.or χ)).imp (φ.or (ψ.and χ))) := by
  let goal := φ.or (ψ.and χ)
  have h1 : Provable hasIDC Ax
      (((φ.or ψ).and (φ.or χ)).imp (((φ.or ψ).and φ).or ((φ.or ψ).and χ))) :=
    prov_distrib_and_or (φ.or ψ) φ χ
  have hleft : Provable hasIDC Ax (((φ.or ψ).and φ).imp goal) :=
    prov_imp_trans (prov_and_elim_right (φ.or ψ) φ) (.ax_or_left φ (ψ.and χ))
  have hright1 : Provable hasIDC Ax (((φ.or ψ).and χ).imp (χ.and (φ.or ψ))) :=
    prov_and_intro (prov_and_elim_right (φ.or ψ) χ) (prov_and_elim_left (φ.or ψ) χ)
  have hright2 : Provable hasIDC Ax ((χ.and (φ.or ψ)).imp ((χ.and φ).or (χ.and ψ))) :=
    prov_distrib_and_or χ φ ψ
  have hright3 : Provable hasIDC Ax (((χ.and φ).or (χ.and ψ)).imp goal) :=
    prov_or_elim
      (prov_imp_trans (prov_and_elim_right χ φ) (.ax_or_left φ (ψ.and χ)))
      (prov_imp_trans
        (prov_and_intro (prov_and_elim_right χ ψ) (prov_and_elim_left χ ψ))
        (.ax_or_right φ (ψ.and χ)))
  exact prov_imp_trans h1 (prov_or_elim hleft
    (prov_imp_trans hright1 (prov_imp_trans hright2 hright3)))

/-- Computable `BooleanAlgebra` structure on `LindenbaumAlgebra hasIDC Ax`. -/
instance instBooleanAlgebra : BooleanAlgebra (LindenbaumAlgebra hasIDC Ax) where
  le := Quotient.lift₂ (fun φ ψ ↦ Provable hasIDC Ax (φ.imp ψ))
    fun _ _ _ _ h1 h2 ↦ propext (imp_resp h1 h2)
  le_refl a := by
    induction a using Quotient.ind with | _ φ =>
    exact prov_imp_refl φ
  le_trans a b c := by
    induction a using Quotient.ind with | _ φ =>
    induction b using Quotient.ind with | _ ψ =>
    induction c using Quotient.ind with | _ χ =>
    exact prov_imp_trans
  le_antisymm a b := by
    induction a using Quotient.ind with | _ φ =>
    induction b using Quotient.ind with | _ ψ =>
    intro h1 h2
    exact sound (prov_iff_intro h1 h2)
  sup := Quotient.map₂ Formula.or fun _ _ h1 _ _ h2 ↦ provEquiv_or h1 h2
  inf := Quotient.map₂ Formula.and fun _ _ h1 _ _ h2 ↦
    provEquiv_neg (provEquiv_or (provEquiv_neg h1) (provEquiv_neg h2))
  compl := Quotient.map Formula.neg fun _ _ h ↦ provEquiv_neg h
  sdiff a b := Quotient.map₂ (fun φ ψ ↦ φ.and (Formula.neg ψ))
    (fun _ _ h1 _ _ h2 ↦
      provEquiv_neg (provEquiv_or (provEquiv_neg h1) (provEquiv_neg (provEquiv_neg h2)))) a b
  himp a b := Quotient.map₂ Formula.imp
    (fun _ _ h1 _ _ h2 ↦ provEquiv_or (provEquiv_neg h1) h2) a b
  top := mk hasIDC Ax Formula.top
  bot := mk hasIDC Ax Formula.bot
  le_sup_left a b := by
    induction a using Quotient.ind with | _ φ =>
    induction b using Quotient.ind with | _ ψ =>
    exact .ax_or_left φ ψ
  le_sup_right a b := by
    induction a using Quotient.ind with | _ φ =>
    induction b using Quotient.ind with | _ ψ =>
    exact .ax_or_right φ ψ
  sup_le a b c := by
    induction a using Quotient.ind with | _ φ =>
    induction b using Quotient.ind with | _ ψ =>
    induction c using Quotient.ind with | _ χ =>
    exact prov_or_elim
  inf_le_left a b := by
    induction a using Quotient.ind with | _ φ =>
    induction b using Quotient.ind with | _ ψ =>
    exact prov_and_elim_left φ ψ
  inf_le_right a b := by
    induction a using Quotient.ind with | _ φ =>
    induction b using Quotient.ind with | _ ψ =>
    exact prov_and_elim_right φ ψ
  le_inf a b c := by
    induction a using Quotient.ind with | _ φ =>
    induction b using Quotient.ind with | _ ψ =>
    induction c using Quotient.ind with | _ χ =>
    exact prov_and_intro
  le_sup_inf a b c := by
    induction a using Quotient.ind with | _ φ =>
    induction b using Quotient.ind with | _ ψ =>
    induction c using Quotient.ind with | _ χ =>
    exact prov_distrib_or_and_rev φ ψ χ
  inf_compl_le_bot a := by
    induction a using Quotient.ind with | _ φ =>
    exact prov_not_and_self φ
  top_le_sup_compl a := by
    induction a using Quotient.ind with | _ φ =>
    exact .mp (.ax_k (φ.or (Formula.neg φ)) Formula.top) (prov_lem φ)
  le_top a := by
    induction a using Quotient.ind with | _ φ =>
    exact prov_imp_top φ
  bot_le a := by
    induction a using Quotient.ind with | _ φ =>
    exact prov_bot_imp φ
  sdiff_eq a b := by
    induction a using Quotient.ind with | _ φ =>
    induction b using Quotient.ind with | _ ψ =>
    rfl
  himp_eq a b := by
    induction a using Quotient.ind with | _ φ =>
    induction b using Quotient.ind with | _ ψ =>
    exact sound (prov_iff_intro
      (prov_or_comm (Formula.neg φ) ψ) (prov_or_comm ψ (Formula.neg φ)))

/-- Computable `ModalAlgebra` structure on `LindenbaumAlgebra hasIDC Ax`. -/
instance instModalAlgebra : ModalAlgebra (LindenbaumAlgebra hasIDC Ax) where
  box := Quotient.map Formula.box fun _ _ h ↦ provEquiv_box h
  box_top := sound
    (prov_iff_intro (prov_imp_top Formula.top.box)
      (.mp (.ax_k Formula.top.box Formula.top) (prov_necessitation prov_top)))
  box_inf a b := by
    induction a using Quotient.ind with | _ φ =>
    induction b using Quotient.ind with | _ ψ =>
    apply sound
    refine prov_iff_intro ?_ ?_
    · exact prov_and_intro (prov_box_mono (prov_and_elim_left φ ψ))
        (prov_box_mono (prov_and_elim_right φ ψ))
    · let seq : ℕ → Formula := fun n ↦ if n = 0 then Formula.neg φ else Formula.neg ψ
      have h1 : Provable hasIDC Ax
          ((Formula.neg (φ.and ψ).box).imp
            (Formula.bigOr fun n ↦ Formula.diamond (seq n))) :=
        prov_imp_trans (prov_dne (Formula.diamond (Formula.neg (φ.and ψ))))
          (prov_imp_trans (.rule_diamond_mono (prov_dne ((Formula.neg φ).or (Formula.neg ψ))))
            (prov_iff_mp (.ax_diamond_bigOr seq)))
      have h2 : Provable hasIDC Ax
          ((Formula.bigOr fun n ↦ Formula.diamond (seq n)).imp
            (Formula.neg (φ.box.and ψ.box))) :=
        prov_imp_trans
          (.rule_bigOr fun n ↦ by
            dsimp only [seq]
            by_cases hn : n = 0
            · simp only [hn, ↓reduceIte]
              exact prov_imp_trans (prov_dni (Formula.diamond (Formula.neg φ)))
                (.ax_bigOr_intro
                  (fun k ↦ if k = 0 then Formula.neg φ.box else Formula.neg ψ.box) 0)
            · simp only [hn, ↓reduceIte]
              exact prov_imp_trans (prov_dni (Formula.diamond (Formula.neg ψ)))
                (.ax_bigOr_intro
                  (fun k ↦ if k = 0 then Formula.neg φ.box else Formula.neg ψ.box) 1))
          (prov_dni ((Formula.neg φ.box).or (Formula.neg ψ.box)))
      exact .mp (.ax_contra (φ.and ψ).box (φ.box.and ψ.box)) (prov_imp_trans h1 h2)

@[simp]
lemma mk_neg (φ : Formula) :
    (mk hasIDC Ax φ)ᶜ = mk hasIDC Ax (Formula.neg φ) := rfl

@[simp]
lemma mk_diamond (φ : Formula) :
    ModalAlgebra.diamond (mk hasIDC Ax φ) = mk hasIDC Ax φ.diamond := by
  apply sound
  exact prov_iff_intro
    (prov_imp_trans (prov_dne (Formula.diamond (Formula.neg (Formula.neg φ))))
      (.rule_diamond_mono (prov_dne φ)))
    (prov_imp_trans (.rule_diamond_mono (prov_dni φ))
      (prov_dni (Formula.diamond (Formula.neg (Formula.neg φ)))))

/-- Canonical `SigmaModalAlgebra` instance on `LindenbaumAlgebra hasIDC Ax`. -/
noncomputable instance instSigmaModalAlgebra :
    SigmaModalAlgebra (LindenbaumAlgebra hasIDC Ax) where
  toModalAlgebra := instModalAlgebra
  csup f := mk hasIDC Ax (Formula.bigOr fun n ↦ Quotient.out (f n))
  le_csup f k := by
    have hk : f k = mk hasIDC Ax (Quotient.out (f k)) := (Quotient.out_eq (f k)).symm
    rw [hk]
    exact Provable.ax_bigOr_intro (fun n ↦ Quotient.out (f n)) k
  csup_le {f u} hu := by
    induction u using Quotient.ind with | _ ψ =>
    refine Provable.rule_bigOr fun n ↦ ?_
    have hn : mk hasIDC Ax (Quotient.out (f n)) ≤ mk hasIDC Ax ψ := by
      have hq : mk hasIDC Ax (Quotient.out (f n)) = f n := Quotient.out_eq (f n)
      rw [hq]
      exact hu n
    exact hn
  diamond_csup f := by
    apply sound
    let outF : ℕ → Formula := fun n ↦ Quotient.out (f n)
    have h1 : ModalAlgebra.diamond (mk hasIDC Ax (Formula.bigOr outF)) =
        mk hasIDC Ax (Formula.bigOr outF).diamond := mk_diamond (Formula.bigOr outF)
    have h2 : ∀ n : ℕ,
        ProvEquiv hasIDC Ax (Quotient.out (ModalAlgebra.diamond (f n))) (outF n).diamond :=
      fun n ↦ by
        have hq : mk hasIDC Ax (Quotient.out (ModalAlgebra.diamond (f n))) =
            mk hasIDC Ax (outF n).diamond := by
          calc mk hasIDC Ax (Quotient.out (ModalAlgebra.diamond (f n)))
              = ModalAlgebra.diamond (f n) := Quotient.out_eq (ModalAlgebra.diamond (f n))
            _ = ModalAlgebra.diamond (mk hasIDC Ax (outF n)) := by
                rw [← Quotient.out_eq (f n)]
            _ = mk hasIDC Ax (outF n).diamond := mk_diamond (outF n)
        exact Quotient.exact hq
    exact prov_iff_trans (Quotient.exact h1)
      (prov_iff_trans (.ax_diamond_bigOr outF) (provEquiv_bigOr fun n ↦ prov_iff_symm (h2 n)))

@[simp]
lemma mk_bigOr (φ : ℕ → Formula) :
    SigmaBooleanAlgebra.csup (fun n ↦ mk hasIDC Ax (φ n)) =
      mk hasIDC Ax (Formula.bigOr φ) := by
  apply sound
  refine provEquiv_bigOr fun n ↦ ?_
  exact Quotient.exact (Quotient.out_eq (mk hasIDC Ax (φ n)))

@[simp]
lemma mk_bigAnd (φ : ℕ → Formula) :
    SigmaBooleanAlgebra.cinf (fun n ↦ mk hasIDC Ax (φ n)) =
      mk hasIDC Ax (Formula.bigAnd φ) := by
  rw [SigmaBooleanAlgebra.cinf_def]
  simp only [mk_neg, mk_bigOr]
  rfl

/-- Canonical `MeasurableSigmaModalAlgebra` instance on `LindenbaumAlgebra true Ax`. -/
noncomputable instance instMeasurableSigmaModalAlgebra (Ax : Set Formula) :
    MeasurableSigmaModalAlgebra (LindenbaumAlgebra true Ax) where
  toSigmaModalAlgebra := instSigmaModalAlgebra
  cinf_diamond_eq_bot_of_antitone b hant hbot := by
    let φ : ℕ → Formula := fun n ↦ Quotient.out (b n)
    have hb : ∀ n : ℕ, b n = mk true Ax (φ n) := fun n ↦ (Quotient.out_eq (b n)).symm
    have hanti_φ : ∀ n : ℕ, Provable true Ax ((φ (n + 1)).imp (φ n)) := fun n ↦ by
      have hle : mk true Ax (φ (n + 1)) ≤ mk true Ax (φ n) := by
        rw [← hb (n + 1), ← hb n]
        exact hant (Nat.le_succ n)
      exact hle
    have hbot_φ : Provable true Ax (Formula.neg (Formula.bigAnd φ)) := by
      have heq : mk true Ax (Formula.bigAnd φ) = mk true Ax Formula.bot := by
        rw [← mk_bigAnd]
        have hcongr : (fun n ↦ mk true Ax (φ n)) = b := funext fun n ↦ (hb n).symm
        rw [hcongr]
        exact hbot
      have hiff : Provable true Ax ((Formula.bigAnd φ).iff Formula.bot) :=
        mk_eq_mk_iff.mp heq
      exact .mp (prov_contrapos (prov_iff_mp hiff))
        (.mp (prov_dni Formula.top) prov_top)
    have hidc : Provable true Ax (Formula.neg (Formula.bigAnd fun n ↦ (φ n).diamond)) :=
      .rule_idc rfl hbot_φ hanti_φ
    have hcongr2 : (fun n ↦ ModalAlgebra.diamond (b n)) =
        (fun n ↦ mk true Ax (φ n).diamond) := funext fun n ↦ by
      rw [hb n, mk_diamond]
    rw [hcongr2, mk_bigAnd]
    apply sound
    refine prov_iff_intro ?_ (prov_bot_imp _)
    exact .mp (prov_ex_falso (Formula.bigAnd fun n ↦ (φ n).diamond) Formula.bot) hidc

/-- Canonical valuation $p \mapsto [p]$ into `LindenbaumAlgebra hasIDC Ax`. -/
def canonicalValuation (hasIDC : Bool) (Ax : Set Formula) (p : ℕ) :
    LindenbaumAlgebra hasIDC Ax :=
  mk hasIDC Ax (.var p)

/-- Truth lemma for the Lindenbaum–Tarski algebra:
$\llbracket \varphi \rrbracket_{v_0} = [\varphi]$. -/
theorem eval_canonicalValuation (hasIDC : Bool) (Ax : Set Formula) (φ : Formula) :
    φ.eval (canonicalValuation hasIDC Ax) = mk hasIDC Ax φ := by
  induction φ with
  | var p => rfl
  | neg ψ ih => simp [ih]
  | bigOr ψ ih => simp [ih]
  | diamond ψ ih => simp [ih]

/-- The Lindenbaum–Tarski algebra validates every axiom in $\mathrm{Ax}$. -/
theorem algSetValid_lindenbaumAlgebra (hasIDC : Bool) (Ax : Set Formula) :
    AlgSetValid (LindenbaumAlgebra hasIDC Ax) Ax := by
  intro φ hφ v
  let σ : ℕ → Formula := fun p ↦ Quotient.out (v p)
  have hv : v = fun p ↦ (σ p).eval (canonicalValuation hasIDC Ax) := funext fun p ↦ by
    rw [eval_canonicalValuation]
    exact (Quotient.out_eq (v p)).symm
  rw [hv, ← Formula.eval_subst, eval_canonicalValuation]
  apply sound
  exact prov_iff_intro (prov_imp_top _)
    (.mp (.ax_k (φ.subst σ) Formula.top) (.ax_mem hφ σ))

end LindenbaumAlgebra

/-! ### Algebraic completeness theorems (`thm:alg-comp`) -/

/-- Completeness of $\mathsf{K}_\sigma \oplus \mathrm{Ax}$ with respect to $\sigma$-modal algebras
validating $\mathrm{Ax}$. -/
theorem ksigma_complete {Ax : Set Formula} {φ : Formula}
    (h : SigmaMAValid Ax φ) : KSigmaProvable Ax φ := by
  have hval := h (LindenbaumAlgebra false Ax)
    (LindenbaumAlgebra.algSetValid_lindenbaumAlgebra false Ax)
    (LindenbaumAlgebra.canonicalValuation false Ax)
  rw [LindenbaumAlgebra.eval_canonicalValuation] at hval
  have hiff : Provable false Ax (φ.iff Formula.top) :=
    LindenbaumAlgebra.mk_eq_mk_iff.mp hval
  exact .mp (prov_iff_mpr hiff) prov_top

/-- **Theorem 4.6(1) (`thm:alg-comp`)**: $\mathsf{K}_\sigma \oplus \mathrm{Ax}$ is sound and
complete with respect to the class of $\sigma$-modal algebras validating $\mathrm{Ax}$. -/
theorem ksigma_sound_and_complete (Ax : Set Formula) (φ : Formula) :
    KSigmaProvable Ax φ ↔ SigmaMAValid Ax φ :=
  ⟨ksigma_sound, ksigma_complete⟩

/-- Completeness of $\mathsf{MLS} \oplus \mathrm{Ax}$ with respect to measurable $\sigma$-modal
algebras validating $\mathrm{Ax}$. -/
theorem mls_complete {Ax : Set Formula} {φ : Formula}
    (h : MMAValid Ax φ) : MLSProvable Ax φ := by
  have hval := h (LindenbaumAlgebra true Ax)
    (LindenbaumAlgebra.algSetValid_lindenbaumAlgebra true Ax)
    (LindenbaumAlgebra.canonicalValuation true Ax)
  rw [LindenbaumAlgebra.eval_canonicalValuation] at hval
  have hiff : Provable true Ax (φ.iff Formula.top) :=
    LindenbaumAlgebra.mk_eq_mk_iff.mp hval
  exact .mp (prov_iff_mpr hiff) prov_top

/-- **Theorem 4.6(2) (`thm:alg-comp`)**: $\mathsf{MLS} \oplus \mathrm{Ax}$ is sound and
complete with respect to the class of measurable $\sigma$-modal algebras validating
$\mathrm{Ax}$. -/
theorem mls_sound_and_complete (Ax : Set Formula) (φ : Formula) :
    MLSProvable Ax φ ↔ MMAValid Ax φ :=
  ⟨mls_sound, mls_complete⟩

end Papers.arxiv_2606_31862
