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

public import Papers.arxiv_2609_07345.LowenheimSkolem

/-!
# Experimental Validities, Locale Transfer, and Countermodels

This module formalizes Section 8.1 (`sec:exp`) and the theory files `MSOinHOL_experiments.thy`
and `MSOinHOL_experiments_locale.thy` of `arXiv:2609.07345v3`:
1. Propositional tautologies ($\varphi \supset \varphi$, $\neg\neg\varphi \supset \varphi$,
   $\varphi \vee \neg\varphi$), the first-order tautology $(\forall x.\,P(x, x)) \supset
   (\exists x.\,P(x, x))$, and the predication tautology $\forall x.\,(X(x) \supset X(x))$ in all
   three embeddings (`d`, `s`, `m`).
2. Shallow and elementary minimal-shallow instances of the monadic comprehension schema
   (`comprehension_schema_s`, `comprehension_schema_m_es`, `comprehension_s`,
   `comprehension_true`, `comprehension_true_s`).
3. Locale-based validity transfer from `MinS` to range-relative deep validity via `minS_to_Deep`
   (`mem_MinS`, `mem_rangeValid`, `pred_taut_m`, `pred_taut_rangeValid`).
4. Countermodel disproofs of invalid MSO schemata under $\models^{d'}$
   (`not_valD'_all_pred_nonempty`, `not_valD'_self_contradictory`, `not_valD'_symm`).
5. An explicit non-degenerate witness `boolMinSESUniv : MinS_ES_Univ Bool` demonstrating
   non-vacuity of the elementary minimal-shallow locale `MinS_ES_Univ`.

## Main declarations

- `Papers.arxiv_2609_07345.comprehension_schema_s`,
  `Papers.arxiv_2609_07345.comprehension_schema_m_es`,
  `Papers.arxiv_2609_07345.comprehension_s`, `Papers.arxiv_2609_07345.comprehension_true`,
  `Papers.arxiv_2609_07345.comprehension_true_s`: comprehension across embeddings.
- `Papers.arxiv_2609_07345.taut_imp_refl_d`, `Papers.arxiv_2609_07345.taut_dne_d`,
  `Papers.arxiv_2609_07345.fo_all_imp_ex_d`, `Papers.arxiv_2609_07345.pred_taut_d`:
  deep, maximal-shallow, and minimal-shallow tautologies.
- `Papers.arxiv_2609_07345.mem_MinS`, `Papers.arxiv_2609_07345.mem_rangeValid`,
  `Papers.arxiv_2609_07345.pred_taut_m`, `Papers.arxiv_2609_07345.pred_taut_rangeValid`:
  locale-based validity transfer via `minS_to_Deep`.
- `Papers.arxiv_2609_07345.not_valD'_all_pred_nonempty`,
  `Papers.arxiv_2609_07345.not_valD'_self_contradictory`,
  `Papers.arxiv_2609_07345.not_valD'_symm`: countermodel disproofs under $\models^{d'}$.
- `Papers.arxiv_2609_07345.boolMinSESUniv`: explicit nontrivial `MinS_ES_Univ Bool` witness.

## Source correspondence

- `sec:exp`, `fig:MSOinHOL_experiments.thy` (`MSOinHOL_paper.tex:730-776, 1072-1075`):
  tautologies, comprehension instances, and countermodel disproofs.
- `fig:MSOinHOL_experiments_locale.thy` (`MSOinHOL_paper.tex:852-859, 1081-1085`):
  `Mem_MinS`, `minS_to_Deep` locale transfer.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_07345

universe u

variable {D : Type u}

/-! ## 1. Comprehension across embeddings (`MSOinHOL_experiments.thy`) -/

/-- Maximal-shallow monadic comprehension schema over the full second-order domain
$\models^{s'}$. -/
theorem comprehension_schema_s (X : SoVar) (x : FoVar) {φ : Formula} (hX : ¬ isFree2 X φ) :
    ValS' D (dpToShS (.exD2 X (Formula.allD x (Formula.iffD (.prdD X x) φ)))) :=
  (faithfulSD' _).mpr (comprehension_schema X x hX)

/-- Minimal-shallow monadic comprehension schema on any elementary interpretation of the full
model. -/
theorem comprehension_schema_m_es {II : Interp D} {gg : FoAssign D} {GG : SoAssign D}
    (hes : ElementarySubstructure II (RangePred gg) (RangePred GG) II UnivPred UnivPred)
    (X : SoVar) (x : FoVar) {φ : Formula} (hX : ¬ isFree2 X φ) :
    ValM (dpToShM II gg GG (.exD2 X (Formula.allD x (Formula.iffD (.prdD X x) φ)))) :=
  validM_if_validD' hes (comprehension_schema X x hX)

/-- Maximal-shallow diagonal comprehension instance $\models^{s'} \exists X.\,\forall x.\,(X(x)
\leftrightarrow P(x, x))$ (`comprehension_s` in `MSOinHOL_experiments.thy`). -/
theorem comprehension_s (P : RelSym := 0) (X : SoVar := 0) (x : FoVar := 0) :
    ValS' D (dpToShS (diagCompForm P X x)) :=
  (faithfulSD' _).mpr (comprehension_atom P X x)

/-- Universal-predicate comprehension instance $\models^{d'} \exists X.\,\forall x.\,X(x)$
(`MSOinHOL_experiments.thy`). -/
theorem comprehension_true (X : SoVar := 0) (x : FoVar := 0) :
    ValD' D (.exD2 X (Formula.allD x (.prdD X x))) := by
  intro I g G
  simp only [relativeTruthD_exD2, relativeTruthD_allD, relativeTruthD_prdD, univPred_apply,
    true_and, forall_const]
  exact ⟨fun _ ↦ True, fun _ ↦ by simp⟩

/-- Maximal-shallow universal-predicate validity $\models^{s'} \exists X.\,\forall x.\,X(x)$. -/
theorem comprehension_true_s (X : SoVar := 0) (x : FoVar := 0) :
    ValS' D (dpToShS (.exD2 X (Formula.allD x (.prdD X x)))) :=
  (faithfulSD' _).mpr (comprehension_true X x)

/-! ## 2. Propositional, first-order, and predication tautologies (`MSOinHOL_experiments.thy`) -/

/-- Deep propositional identity tautology $\models^d \varphi \supset \varphi$. -/
theorem taut_imp_refl_d (φ : Formula) :
    ValD D (Formula.impD φ φ) := by
  intro I domD domE g G _ _
  simp

/-- Maximal-shallow propositional identity tautology $\models^s \varphi \supset \varphi$. -/
theorem taut_imp_refl_s (φ : ShallowForm D) :
    ValS D (impS φ φ) := by
  intro I domD domE g G _ _
  simp

/-- Minimal-shallow propositional identity tautology $\models^m P \supset P$. -/
theorem taut_imp_refl_m (P : Prop) :
    ValM (impM P P) := by
  simp

/-- Deep double-negation elimination $\models^d \neg\neg\varphi \supset \varphi$
(`MSOinHOL_experiments.thy`). -/
theorem taut_dne_d (φ : Formula) :
    ValD D (Formula.impD (.negD (.negD φ)) φ) := by
  intro I domD domE g G _ _
  simp

/-- Maximal-shallow double-negation elimination $\models^s \neg\neg\varphi \supset \varphi$
(`MSOinHOL_experiments.thy`). -/
theorem taut_dne_s (φ : ShallowForm D) :
    ValS D (impS (negS (negS φ)) φ) := by
  intro I domD domE g G _ _
  simp

/-- Minimal-shallow double-negation elimination $\models^m \neg\neg P \supset P$
(`MSOinHOL_experiments.thy`). -/
theorem taut_dne_m (P : Prop) :
    ValM (impM (negM (negM P)) P) := by
  simp

/-- Deep law of excluded middle $\models^d \varphi \vee \neg \varphi$. -/
theorem taut_em_d (φ : Formula) :
    ValD D (Formula.orD φ (.negD φ)) := by
  intro I domD domE g G _ _
  simpa using Classical.em (RelativeTruthD I domD domE g G φ)

/-- Deep first-order tautology $\models^d (\forall x.\,P(x, x)) \supset (\exists x.\,P(x, x))$
(`MSOinHOL_experiments.thy`). -/
theorem fo_all_imp_ex_d (P : RelSym := 0) (x : FoVar := 0) :
    ValD D (Formula.impD (Formula.allD x (.atmD P x x)) (.exD x (.atmD P x x))) := by
  intro I domD domE g G hg _
  simp only [relativeTruthD_impD, relativeTruthD_allD, relativeTruthD_atmD, relativeTruthD_exD,
    foUpdate_same]
  intro hall
  exact ⟨g x, hg x, hall (g x) (hg x)⟩

/-- Maximal-shallow first-order tautology
$\models^s (\forall x.\,P(x, x)) \supset (\exists x.\,P(x, x))$. -/
theorem fo_all_imp_ex_s (P : RelSym := 0) (x : FoVar := 0) :
    ValS D (dpToShS (Formula.impD (Formula.allD x (.atmD P x x)) (.exD x (.atmD P x x)))) :=
  (faithfulSD _).mpr (fo_all_imp_ex_d P x)

/-- Minimal-shallow first-order tautology
$\models^m (\forall x.\,P(x, x)) \supset (\exists x.\,P(x, x))$ via `deep_to_MinS`. -/
theorem fo_all_imp_ex_m (II : Interp D) (gg : FoAssign D) (GG : SoAssign D)
    (P : RelSym := 0) (x : FoVar := 0) :
    ValM (dpToShM II gg GG
      (Formula.impD (Formula.allD x (.atmD P x x)) (.exD x (.atmD P x x)))) :=
  deep_to_MinS (fo_all_imp_ex_d P x) II gg GG

/-- Native minimal-shallow first-order tautology
$\models^m (\forall^m x.\,P(x, x)) \supset^m (\exists^m x.\,P(x, x))$
(`MSOinHOL_experiments.thy`). -/
theorem fo_all_imp_ex_m_native (II : Interp D) (gg : FoAssign D) (P : RelSym := 0) :
    ValM (impM (allM (fun x ↦ atmM II gg P x x)) (exM (fun x ↦ atmM II gg P x x))) := by
  simp only [valM_iff, impM_iff, allM_iff, exM_iff]
  intro h
  exact ⟨0, h 0⟩

/-! ## 3. Locale transfer (`MSOinHOL_experiments_locale.thy`) -/

/-- Minimal-shallow atomic identity `Mem_MinS` (`MSOinHOL_experiments_locale.thy`):
$\models^m (\!\lvert P(x, x) \supset P(x, x) \rvert\!)$. -/
theorem mem_MinS (II : Interp D) (gg : FoAssign D) (GG : SoAssign D)
    (P : RelSym := 0) (x : FoVar := 0) :
    ValM (dpToShM II gg GG (Formula.impD (.atmD P x x) (.atmD P x x))) := by
  simp

/-- Locale-based transfer of `mem_MinS` to range-relative deep validity via `minS_to_Deep`
(`MSOinHOL_experiments_locale.thy`). -/
theorem mem_rangeValid (P : RelSym := 0) (x : FoVar := 0) :
    RangeValid D (Formula.impD (.atmD P x x) (.atmD P x x)) :=
  fun I g G ↦ minS_to_Deep (fun II gg GG ↦ mem_MinS II gg GG P x) I g G

/-- Native minimal-shallow predication tautology $\models^m \forall^m x.\,(X(x) \supset^m X(x))$.
-/
theorem pred_taut_m_native (gg : FoAssign D) (GG : SoAssign D) (X : SoVar := 0) :
    ValM (allM (fun x ↦ impM (prdM gg GG X x) (prdM gg GG X x))) := by
  simp

/-- Minimal-shallow predication tautology $\models^m (\!\lvert \forall x.\,(X(x) \supset X(x))
\rvert\!)$ proved directly inside `MinS` (`MSOinHOL_experiments.thy` and
`MSOinHOL_experiments_locale.thy`). -/
theorem pred_taut_m (II : Interp D) (gg : FoAssign D) (GG : SoAssign D)
    (X : SoVar := 0) (x : FoVar := 0) :
    ValM (dpToShM II gg GG (Formula.allD x (Formula.impD (.prdD X x) (.prdD X x)))) := by
  simp

/-- Locale-based transfer `pred_taut_rangeValid` (`MSOinHOL_experiments_locale.thy`): transferring
the minimal-shallow predication tautology to range-relative deep validity in one step via
`minS_to_Deep`. -/
theorem pred_taut_rangeValid (X : SoVar := 0) (x : FoVar := 0) :
    RangeValid D (Formula.allD x (Formula.impD (.prdD X x) (.prdD X x))) :=
  fun I g G ↦ minS_to_Deep (fun II gg GG ↦ pred_taut_m II gg GG X x) I g G

/-- Deep predication tautology $\models^d \forall x.\,(X(x) \supset X(x))$. -/
theorem pred_taut_d (X : SoVar := 0) (x : FoVar := 0) :
    ValD D (Formula.allD x (Formula.impD (.prdD X x) (.prdD X x))) :=
  rangeValid_imp_valD (pred_taut_rangeValid X x)

/-- Maximal-shallow predication tautology $\models^s \forall x.\,(X(x) \supset X(x))$. -/
theorem pred_taut_s (X : SoVar := 0) (x : FoVar := 0) :
    ValS D (dpToShS (Formula.allD x (Formula.impD (.prdD X x) (.prdD X x)))) :=
  (faithfulSD _).mpr (pred_taut_d X x)

/-! ## 4. Countermodel disproofs under $\models^{d'}$ (`MSOinHOL_experiments.thy`) -/

/-- Disproof of ``every monadic predicate holds somewhere'' $\forall X.\,\exists x.\,X(x)$ under the
full-domain standard reading $\models^{d'}$, witnessed by the empty predicate
(`MSOinHOL_experiments.thy`). -/
theorem not_valD'_all_pred_nonempty [Nonempty D] (X : SoVar := 0) (x : FoVar := 0) :
    ¬ ValD' D (Formula.allD2 X (.exD x (.prdD X x))) := by
  intro h
  let d₀ : D := Classical.arbitrary D
  let I : Interp D := fun _ _ _ ↦ False
  let g : FoAssign D := fun _ ↦ d₀
  let G : SoAssign D := fun _ _ ↦ False
  have hsat := h I g G
  simp only [relativeTruthD_allD2, relativeTruthD_exD, relativeTruthD_prdD, univPred_apply,
    true_and, forall_const] at hsat
  rcases hsat (fun _ ↦ False) with ⟨d, hd⟩
  simp at hd

/-- Disproof of the self-contradictory comprehension instance
$\exists X.\,\forall x.\,(X(x) \wedge \neg X(x))$ under $\models^{d'}$ over any nonempty domain $D$
(`MSOinHOL_experiments.thy`). -/
theorem not_valD'_self_contradictory [Nonempty D] (X : SoVar := 0) (x : FoVar := 0) :
    ¬ ValD' D (.exD2 X (Formula.allD x (.andD (.prdD X x) (.negD (.prdD X x))))) := by
  intro h
  let d₀ : D := Classical.arbitrary D
  let I : Interp D := fun _ _ _ ↦ False
  let g : FoAssign D := fun _ ↦ d₀
  let G : SoAssign D := fun _ _ ↦ False
  have hsat := h I g G
  simp only [relativeTruthD_exD2, relativeTruthD_allD, relativeTruthD_andD, relativeTruthD_negD,
    relativeTruthD_prdD, univPred_apply, true_and, forall_const] at hsat
  rcases hsat with ⟨S, hS⟩
  have hd₀ := hS d₀
  exact hd₀.2 hd₀.1

/-- Disproof of symmetry of $P$, $\forall x\,\forall y.\,(P(x, y) \supset P(y, x))$, under
$\models^{d'}$ over any two-element (nontrivial) domain $D$ (`MSOinHOL_experiments.thy`). -/
theorem not_valD'_symm [Nontrivial D] (P : RelSym := 0) {x y : FoVar} (hxy : x ≠ y) :
    ¬ ValD' D (Formula.allD x (Formula.allD y (Formula.impD (.atmD P x y) (.atmD P y x)))) := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne D
  let I : Interp D := fun _ u v ↦ u = a ∧ v = b
  let g : FoAssign D := fun _ ↦ a
  let G : SoAssign D := fun _ _ ↦ False
  have hsat := h I g G
  simp only [relativeTruthD_allD, relativeTruthD_impD, relativeTruthD_atmD, univPred_apply,
    forall_const] at hsat
  have hba := hsat a b
  simp [foUpdate_of_ne _ _ hxy, I, hab.symm] at hba

/-! ## 5. Non-vacuity witness for `MinS_ES_Univ` on a nontrivial carrier (`Bool`) -/

/-- Explicit non-degenerate witness showing that `MinS_ES_Univ Bool` is inhabited: surjective
first- and second-order assignments onto `Bool` and `Bool → Prop` yield an elementary substructure
of the full two-element standard model. -/
def boolMinSESUniv : MinS_ES_Univ Bool where
  II _ a b := a = b
  gg n := n % 2 == 0
  GG n := match n % 4 with
    | 0 => fun _ ↦ False
    | 1 => fun b ↦ b = false
    | 2 => fun b ↦ b = true
    | _ => fun _ ↦ True
  isElementaryUniv := by
    have hrg : RangePred (fun n : ℕ ↦ (n % 2 == 0)) = UnivPred := by
      apply subpred_antisymm (fun _ _ ↦ trivial)
      intro b _
      cases b
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
    have hrG : RangePred (fun n : SoVar ↦ match n % 4 with
        | 0 => fun _ : Bool ↦ False
        | 1 => fun b ↦ b = false
        | 2 => fun b ↦ b = true
        | _ => fun _ ↦ True) = UnivPred := by
      apply subpred_antisymm (fun _ _ ↦ trivial)
      intro S _
      by_cases hf : S false <;> by_cases ht : S true
      · refine ⟨3, funext fun b ↦ propext ?_⟩
        cases b <;> simp [hf, ht]
      · refine ⟨1, funext fun b ↦ propext ?_⟩
        cases b <;> simp [hf, ht]
      · refine ⟨2, funext fun b ↦ propext ?_⟩
        cases b <;> simp [hf, ht]
      · refine ⟨0, funext fun b ↦ propext ?_⟩
        cases b <;> simp [hf, ht]
    rw [hrg, hrG]
    exact ⟨subpred_refl _, subpred_refl _, fun _ _ _ _ _ ↦ Iff.rfl⟩

end Papers.arxiv_2609_07345
end
