module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Benzmueller, Daniel Kirchner,
   "Monadic Second-Order Logic in HOL: Deep and Shallow with Automated Faithfulness (Extended
   Preprint)", arXiv:2609.07345 (v3), https://arxiv.org/abs/2609.07345. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07345.SubstitutionSO

/-!
# Automated Faithfulness of Deep and Shallow MSO Embeddings

This module formalizes the translations between the deep, maximal-shallow, and minimal-shallow
embeddings of monadic second-order logic and their mutual faithfulness theorems, following
`arXiv:2609.07345v3` (`MSOinHOL_faithfulness_locale.thy`, `MSOinHOL_faithfulness.thy`, and the
translation simplification lemmas from `MSOinHOL_shallow_minimal_elementary.thy`).

## Main declarations

- `Papers.arxiv_2609_07345.dpToShS`: deep-to-maximal-shallow translation
  $\llbracket\varphi\rrbracket$ (`DpToShS`).
- `Papers.arxiv_2609_07345.dpToShM`: deep-to-minimal-shallow translation
  $(\!\lvert\varphi\rvert\!)$ (`DpToShM`), bridging both named-variable binders to native HOL
  binders via `renSubst` and `renSubst2`.
- `Papers.arxiv_2609_07345.faithfulSDlem`, `Papers.arxiv_2609_07345.faithfulSD`,
  `Papers.arxiv_2609_07345.faithfulSD'`: pointwise and validity-level faithfulness between the
  deep and maximal-shallow embeddings (`FaithfulSDlem`, `FaithfulSD`).
- `Papers.arxiv_2609_07345.faithfulMDlem`, `Papers.arxiv_2609_07345.faithfulMSlem`,
  `Papers.arxiv_2609_07345.faithfulMD`, `Papers.arxiv_2609_07345.faithfulMS`: pointwise and
  locale-level faithfulness between the minimal-shallow, deep, and maximal-shallow embeddings
  (`FaithfulMDlem`, `FaithfulMSlem`, `FaithfulMD`, `FaithfulMS`).
- `Papers.arxiv_2609_07345.faithfulMS_all`: all-interpretations faithfulness theorem
  `FaithfulMS_all` equating universal minimal-shallow validity with range-relative deep validity.
- `Papers.arxiv_2609_07345.deep_to_MinS`, `Papers.arxiv_2609_07345.minS_to_Deep`: directional
  validity transfer theorems (`Deep_to_MinS`, `MinS_to_Deep`).

## Source correspondence

- `sec:faithful`, `fig:MSOinHOL_faithfulness_locale.thy` (`MSOinHOL_paper.tex:487-557`):
  translations `DpToShS` and `DpToShM`, `FaithfulSDlem`, `FaithfulSD`, `FaithfulMDlem`,
  `FaithfulMSlem`, `FaithfulMD`, `FaithfulMS`, `FaithfulMS_all`, `Deep_to_MinS`.
- `fig:MSOinHOL_faithfulness.thy` (`MSOinHOL_paper.tex:1036-1039`): global-interpretation
  faithfulness theorems.
- `fig:MSOinHOL_experiments_locale.thy` (`MSOinHOL_paper.tex:852-859, 1081-1085`): directional
  reading `MinS_to_Deep`.
- `fig:MSOinHOL_shallow_minimal_elementary.thy` (`MSOinHOL_paper.tex:1141-1146`): translation
  simplification lemmas for derived connectives and quantifiers (`dpToShM_allD`, `dpToShM_allD2`,
  `dpToShM_iffD`, `dpToShM_impD`, `dpToShM_orD`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_07345

universe u

variable {D : Type u}

/-! ## 1. Deep-to-maximal-shallow translation $\llbracket\cdot\rrbracket$ (`DpToShS`) -/

/-- Deep-to-maximal-shallow formula translation $\llbracket\varphi\rrbracket$ (`DpToShS`),
recursing transparently through every primitive constructor. -/
def dpToShS : Formula → ShallowForm D
  | .atmD r x y => atmS r x y
  | .prdD X x => prdS X x
  | .negD φ => negS (dpToShS φ)
  | .andD φ ψ => andS (dpToShS φ) (dpToShS ψ)
  | .exD x φ => exS x (dpToShS φ)
  | .exD2 X φ => exS2 X (dpToShS φ)

@[simp, grind =]
theorem dpToShS_atmD (r : RelSym) (x y : FoVar) :
    (dpToShS (.atmD r x y) : ShallowForm D) = atmS r x y := rfl

@[simp, grind =]
theorem dpToShS_prdD (X : SoVar) (x : FoVar) :
    (dpToShS (.prdD X x) : ShallowForm D) = prdS X x := rfl

@[simp, grind =]
theorem dpToShS_negD (φ : Formula) :
    (dpToShS (.negD φ) : ShallowForm D) = negS (dpToShS φ) := rfl

@[simp, grind =]
theorem dpToShS_andD (φ ψ : Formula) :
    (dpToShS (.andD φ ψ) : ShallowForm D) = andS (dpToShS φ) (dpToShS ψ) := rfl

@[simp, grind =]
theorem dpToShS_exD (x : FoVar) (φ : Formula) :
    (dpToShS (.exD x φ) : ShallowForm D) = exS x (dpToShS φ) := rfl

@[simp, grind =]
theorem dpToShS_exD2 (X : SoVar) (φ : Formula) :
    (dpToShS (.exD2 X φ) : ShallowForm D) = exS2 X (dpToShS φ) := rfl

@[simp, grind =]
theorem dpToShS_orD (φ ψ : Formula) :
    (dpToShS (Formula.orD φ ψ) : ShallowForm D) = orS (dpToShS φ) (dpToShS ψ) := rfl

@[simp, grind =]
theorem dpToShS_impD (φ ψ : Formula) :
    (dpToShS (Formula.impD φ ψ) : ShallowForm D) = impS (dpToShS φ) (dpToShS ψ) := rfl

@[simp, grind =]
theorem dpToShS_iffD (φ ψ : Formula) :
    (dpToShS (Formula.iffD φ ψ) : ShallowForm D) = iffS (dpToShS φ) (dpToShS ψ) := rfl

@[simp, grind =]
theorem dpToShS_allD (x : FoVar) (φ : Formula) :
    (dpToShS (Formula.allD x φ) : ShallowForm D) = allS x (dpToShS φ) := rfl

@[simp, grind =]
theorem dpToShS_allD2 (X : SoVar) (φ : Formula) :
    (dpToShS (Formula.allD2 X φ) : ShallowForm D) = allS2 X (dpToShS φ) := rfl

/-- Pointwise faithfulness `FaithfulSDlem` between the maximal-shallow and deep embeddings:
evaluating $\llbracket\varphi\rrbracket$ at $(I, D_{\mathrm{dom}}, E_{\mathrm{dom}}, g, G)$
coincides with deep relative truth $\langle I, D_{\mathrm{dom}}, E_{\mathrm{dom}} \rangle, g, G
\models^d \varphi$. -/
theorem faithfulSDlem (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (φ : Formula) :
    RelativeTruthS I domD domE g G (dpToShS φ) ↔ RelativeTruthD I domD domE g G φ := by
  induction φ generalizing g G with
  | atmD r x y => rfl
  | prdD X x => rfl
  | negD φ ih =>
    simp only [dpToShS_negD, relativeTruthS_iff, negS_apply, relativeTruthD_negD]
    exact not_congr (ih g G)
  | andD φ ψ ih₁ ih₂ =>
    simp only [dpToShS_andD, relativeTruthS_iff, andS_apply, relativeTruthD_andD]
    exact and_congr (ih₁ g G) (ih₂ g G)
  | exD x φ ih =>
    simp only [dpToShS_exD, relativeTruthS_iff, exS_apply, relativeTruthD_exD]
    exact exists_congr (fun d ↦ and_congr_right (fun _ ↦ ih (foUpdate g x d) G))
  | exD2 X φ ih =>
    simp only [dpToShS_exD2, relativeTruthS_iff, exS2_apply, relativeTruthD_exD2]
    exact exists_congr (fun S ↦ and_congr_right (fun _ ↦ ih g (soUpdate G X S)))

/-- Validity-level faithfulness `FaithfulSD` between the maximal-shallow and deep embeddings for
general (Henkin-style) validity: $\models^s \llbracket\varphi\rrbracket \leftrightarrow \models^d
\varphi$. -/
theorem faithfulSD (φ : Formula) :
    ValS D (dpToShS φ) ↔ ValD D φ := by
  simp only [valS_def, valD_def, faithfulSDlem]

/-- Validity-level faithfulness between the maximal-shallow and deep embeddings for standard
(full-domain) validity: $\models^{s'} \llbracket\varphi\rrbracket \leftrightarrow \models^{d'}
\varphi$. -/
theorem faithfulSD' (φ : Formula) :
    ValS' D (dpToShS φ) ↔ ValD' D φ := by
  simp only [valS'_def, valD'_def, faithfulSDlem]

/-! ## 2. Deep-to-minimal-shallow translation $(\!\lvert\cdot\rvert\!)$ (`DpToShM`) -/

/-- Deep-to-minimal-shallow formula translation $(\!\lvert\varphi\rvert\!)$ (`DpToShM`) inside the
locale `MinS` $(II, gg, GG)$, bridging the first- and second-order named-variable binders of the
deep embedding to HOL binders over `FoVar` and `SoVar` via safe substitutions `renSubst` and
`renSubst2`. -/
def dpToShM (II : Interp D) (gg : FoAssign D) (GG : SoAssign D) : Formula → Prop
  | .atmD r x y => atmM II gg r x y
  | .prdD X x => prdM gg GG X x
  | .negD φ => negM (dpToShM II gg GG φ)
  | .andD φ ψ => andM (dpToShM II gg GG φ) (dpToShM II gg GG ψ)
  | .exD v φ => exM (fun d : FoVar ↦ dpToShM II gg GG (renSubst φ v d))
  | .exD2 V φ => exM2 (fun D_var : SoVar ↦ dpToShM II gg GG (renSubst2 φ V D_var))
termination_by φ => φ.size
decreasing_by
  all_goals
    simp only [Formula.size_negD, Formula.size_andD, Formula.size_exD, Formula.size_exD2,
      size_renSubst, size_renSubst2]
    omega

@[simp, grind =]
theorem dpToShM_atmD (II : Interp D) (gg : FoAssign D) (GG : SoAssign D)
    (r : RelSym) (x y : FoVar) :
    dpToShM II gg GG (.atmD r x y) = atmM II gg r x y := by
  rw [dpToShM]

@[simp, grind =]
theorem dpToShM_prdD (II : Interp D) (gg : FoAssign D) (GG : SoAssign D)
    (X : SoVar) (x : FoVar) :
    dpToShM II gg GG (.prdD X x) = prdM gg GG X x := by
  rw [dpToShM]

@[simp, grind =]
theorem dpToShM_negD (II : Interp D) (gg : FoAssign D) (GG : SoAssign D) (φ : Formula) :
    dpToShM II gg GG (.negD φ) = negM (dpToShM II gg GG φ) := by
  rw [dpToShM]

@[simp, grind =]
theorem dpToShM_andD (II : Interp D) (gg : FoAssign D) (GG : SoAssign D) (φ ψ : Formula) :
    dpToShM II gg GG (.andD φ ψ) = andM (dpToShM II gg GG φ) (dpToShM II gg GG ψ) := by
  rw [dpToShM]

@[simp, grind =]
theorem dpToShM_exD (II : Interp D) (gg : FoAssign D) (GG : SoAssign D)
    (v : FoVar) (φ : Formula) :
    dpToShM II gg GG (.exD v φ) = exM (fun d : FoVar ↦ dpToShM II gg GG (renSubst φ v d)) := by
  rw [dpToShM]

@[simp, grind =]
theorem dpToShM_exD2 (II : Interp D) (gg : FoAssign D) (GG : SoAssign D)
    (V : SoVar) (φ : Formula) :
    dpToShM II gg GG (.exD2 V φ) =
      exM2 (fun D_var : SoVar ↦ dpToShM II gg GG (renSubst2 φ V D_var)) := by
  rw [dpToShM]

/-- Simplification rule for $(\!\lvert \varphi \vee^d \psi \rvert\!)$. -/
@[simp, grind =]
theorem dpToShM_orD (II : Interp D) (gg : FoAssign D) (GG : SoAssign D) (φ ψ : Formula) :
    dpToShM II gg GG (Formula.orD φ ψ) = orM (dpToShM II gg GG φ) (dpToShM II gg GG ψ) := by
  simp only [Formula.orD_def, orM_def, dpToShM_negD, dpToShM_andD]

/-- Simplification rule `DpToShS_Imp` (`MSOinHOL_shallow_minimal_elementary.thy`) for
$(\!\lvert \varphi \supset^d \psi \rvert\!)$. -/
@[simp, grind =]
theorem dpToShM_impD (II : Interp D) (gg : FoAssign D) (GG : SoAssign D) (φ ψ : Formula) :
    dpToShM II gg GG (Formula.impD φ ψ) = impM (dpToShM II gg GG φ) (dpToShM II gg GG ψ) := by
  simp only [Formula.impD_def, impM_def, dpToShM_orD, dpToShM_negD]

/-- Simplification rule `DpToShS_Equiv` (`MSOinHOL_shallow_minimal_elementary.thy`) for
$(\!\lvert \varphi \leftrightarrow^d \psi \rvert\!)$. -/
@[simp, grind =]
theorem dpToShM_iffD (II : Interp D) (gg : FoAssign D) (GG : SoAssign D) (φ ψ : Formula) :
    dpToShM II gg GG (Formula.iffD φ ψ) = iffM (dpToShM II gg GG φ) (dpToShM II gg GG ψ) := by
  simp only [Formula.iffD_def, iffM_def, dpToShM_andD, dpToShM_impD]

/-- Simplification rule `DpToShS_All` (`MSOinHOL_shallow_minimal_elementary.thy`) for
$(\!\lvert \forall^d x.\,\varphi \rvert\!)$. -/
@[simp, grind =]
theorem dpToShM_allD (II : Interp D) (gg : FoAssign D) (GG : SoAssign D)
    (v : FoVar) (φ : Formula) :
    dpToShM II gg GG (Formula.allD v φ) =
      allM (fun d : FoVar ↦ dpToShM II gg GG (renSubst φ v d)) := by
  apply propext
  simp only [Formula.allD_def, allM_iff, dpToShM_negD, dpToShM_exD, negM_iff, exM_iff,
    renSubst_negD, not_exists, not_not]

/-- Simplification rule `DpToShS_All2` (`MSOinHOL_shallow_minimal_elementary.thy`) for
$(\!\lvert \forall^d_2 X.\,\varphi \rvert\!)$. -/
@[simp, grind =]
theorem dpToShM_allD2 (II : Interp D) (gg : FoAssign D) (GG : SoAssign D)
    (V : SoVar) (φ : Formula) :
    dpToShM II gg GG (Formula.allD2 V φ) =
      allM2 (fun D_var : SoVar ↦ dpToShM II gg GG (renSubst2 φ V D_var)) := by
  apply propext
  simp only [Formula.allD2_def, allM2_iff, dpToShM_negD, dpToShM_exD2, negM_iff, exM2_iff,
    renSubst2_negD, not_exists, not_not]

/-! ## 3. Minimal-shallow $\leftrightarrow$ deep and maximal-shallow faithfulness -/

/-- Pointwise faithfulness `FaithfulMDlem` between the minimal-shallow and deep embeddings,
proved by `Formula.qInduct` using the safe-substitution evaluation lemmas `renSubst_eval` (`L27`)
and `renSubst2_eval` (`N27`). -/
theorem faithfulMDlem (II : Interp D) (gg : FoAssign D) (GG : SoAssign D) (φ : Formula) :
    dpToShM II gg GG φ ↔ RelativeTruthD II (RangePred gg) (RangePred GG) gg GG φ := by
  refine Formula.qInduct
    (P := fun φ ↦ dpToShM II gg GG φ ↔ RelativeTruthD II (RangePred gg) (RangePred GG) gg GG φ)
    (fun r x y ↦ by simp)
    (fun X x ↦ by simp)
    (fun ψ ih ↦ by simp [ih])
    (fun ψ₁ ψ₂ ih₁ ih₂ ↦ by simp [ih₁, ih₂])
    (fun v ψ ih ↦ ?_)
    (fun V ψ ih ↦ ?_)
    φ
  · rw [dpToShM_exD, exM_iff, exD_range_iff]
    exact exists_congr (fun d ↦ ih (renSubst ψ v d) (size_renSubst ψ v d).le)
  · rw [dpToShM_exD2, exM2_iff, exD2_range_iff]
    exact exists_congr (fun D_var ↦ ih (renSubst2 ψ V D_var) (size_renSubst2 ψ V D_var).le)

/-- Pointwise faithfulness `FaithfulMSlem` (`MSOinHOL_faithfulness_locale.thy`) between the
minimal-shallow and maximal-shallow embeddings over the assignment-range model. -/
theorem faithfulMSlem (II : Interp D) (gg : FoAssign D) (GG : SoAssign D) (φ : Formula) :
    dpToShM II gg GG φ ↔
      RelativeTruthS II (RangePred gg) (RangePred GG) gg GG (dpToShS φ) := by
  rw [faithfulMDlem, faithfulSDlem]

/-- Locale-level faithfulness `FaithfulMD` between minimal-shallow validity $\models^m
(\!\lvert\varphi\rvert\!)$ and deep satisfaction over the assignment-range model
$\langle II, \mathrm{Range}\,gg, \mathrm{Range}\,GG \rangle$. -/
theorem faithfulMD (II : Interp D) (gg : FoAssign D) (GG : SoAssign D) (φ : Formula) :
    ValM (dpToShM II gg GG φ) ↔ RelativeTruthD II (RangePred gg) (RangePred GG) gg GG φ :=
  faithfulMDlem II gg GG φ

/-- Locale-level faithfulness `FaithfulMS` between the minimal-shallow and maximal-shallow
embeddings over the assignment-range model. -/
theorem faithfulMS (II : Interp D) (gg : FoAssign D) (GG : SoAssign D) (φ : Formula) :
    ValM (dpToShM II gg GG φ) ↔
      RelativeTruthS II (RangePred gg) (RangePred GG) gg GG (dpToShS φ) :=
  faithfulMSlem II gg GG φ

/-- All-interpretations faithfulness theorem `FaithfulMS_all`: a formula holds in the
minimal-shallow embedding under every locale interpretation $(II, gg, GG)$ of `MinS` if and only if
it holds in the deep embedding in every model whose first- and second-order domains are the ranges
of the assignments. -/
theorem faithfulMS_all (φ : Formula) :
    (∀ (II : Interp D) (gg : FoAssign D) (GG : SoAssign D), ValM (dpToShM II gg GG φ)) ↔
      (∀ (I : Interp D) (g : FoAssign D) (G : SoAssign D),
        RelativeTruthD I (RangePred g) (RangePred G) g G φ) := by
  simp only [faithfulMD]

/-- Forward bridge `Deep_to_MinS`: every formula valid in the general (Henkin-style) deep embedding
transfers to every minimal-shallow interpretation $(II, gg, GG)$. -/
theorem deep_to_MinS {φ : Formula} (h : ValD D φ)
    (II : Interp D) (gg : FoAssign D) (GG : SoAssign D) :
    ValM (dpToShM II gg GG φ) := by
  rw [faithfulMD]
  exact h II (RangePred gg) (RangePred GG) gg GG (intoPred_rangePred gg) (intoPred_rangePred GG)

/-- Directional transfer `MinS_to_Deep` (`MSOinHOL_experiments_locale.thy`): a formula proved valid
in the minimal-shallow embedding across all locale interpretations transfers directly to
range-relative deep validity. -/
theorem minS_to_Deep {φ : Formula}
    (h : ∀ (II : Interp D) (gg : FoAssign D) (GG : SoAssign D), ValM (dpToShM II gg GG φ))
    (I : Interp D) (g : FoAssign D) (G : SoAssign D) :
    RelativeTruthD I (RangePred g) (RangePred G) g G φ :=
  (faithfulMS_all φ).mp h I g G

end Papers.arxiv_2609_07345
end
