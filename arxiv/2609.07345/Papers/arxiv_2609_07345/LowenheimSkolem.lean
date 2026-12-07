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

public import Papers.arxiv_2609_07345.LowenheimSkolemLemmas

/-!
# Two-Sorted Downward Löwenheim–Skolem Theorem and the Surjectivity Dichotomy

This module formalizes Section 7 and Appendix A of `arXiv:2609.07345v3`
(`MSOinHOL_lowenheim_skolem.thy`, `MSOinHOL_comprehension.thy`, and
`MSOinHOL_shallow_minimal_elementary.thy`):
1. Two-sorted elementary substructures (`ElementarySubstructure`), the elementary minimal-shallow
   locales (`MinS_ES`, `MinS_ES_Univ`, `MinS_ES.n_valid_ES`, `MinS_ES_Univ.n_valid_ES_Univ`),
   Tarski–Vaught closure (`IsTarskiVaughtClosed`), and truth preservation (`truth_pres`).
2. The countable Skolem hull theorem (`skolem_hull`), the first-class two-sorted downward
   Löwenheim–Skolem theorem (`downwardLowenheimSkolem`), and assignment-range reduction
   (`ls_hull`, `range_reduction`).
3. Theorem 1 (`rangeValid_iff_valD` / `thm:rangehenkin`) equating range-relative and
   minimal-shallow validity with general (Henkin-style) MSO validity (`faithful_to_Henkin`).
4. The exact characterization of standard (full-domain) MSO validity via elementary
   minimal-shallow interpretations (`deep'_to_MinS`, `faithful_to_Standard`, `exists_minS_ES_Univ`,
   `faithfulMD_ES`, `validM_if_validD'`).
5. The monadic comprehension schema (`comprehension_schema`), diagonal comprehension instance
   (`comprehension_atom`), and strict separation $\models^d \subsetneq \models^{d'}$
   (`standard_strictly_stronger`).

## Main declarations

- `Papers.arxiv_2609_07345.ElementarySubstructure`, `Papers.arxiv_2609_07345.MinS_ES`,
  `Papers.arxiv_2609_07345.MinS_ES_Univ`: two-sorted elementary substructure relation and
  elementary minimal-shallow locales.
- `Papers.arxiv_2609_07345.IsTarskiVaughtClosed`, `Papers.arxiv_2609_07345.truth_pres`,
  `Papers.arxiv_2609_07345.skolem_hull`, `Papers.arxiv_2609_07345.downwardLowenheimSkolem`,
  `Papers.arxiv_2609_07345.ls_hull`, `Papers.arxiv_2609_07345.range_reduction`: Tarski–Vaught
  criterion, Skolem hull, and two-sorted downward Löwenheim–Skolem theorem.
- `Papers.arxiv_2609_07345.RangeValid`, `Papers.arxiv_2609_07345.rangeValid_imp_valD`,
  `Papers.arxiv_2609_07345.rangeValid_iff_valD`, `Papers.arxiv_2609_07345.faithful_to_Henkin`:
  Theorem 1 (`thm:rangehenkin`).
- `Papers.arxiv_2609_07345.deep'_to_MinS`, `Papers.arxiv_2609_07345.faithful_to_Standard`,
  `Papers.arxiv_2609_07345.exists_minS_ES_Univ`, `Papers.arxiv_2609_07345.faithfulMD_ES`,
  `Papers.arxiv_2609_07345.validM_if_validD'`: elementary-substructure recovery of standard
  validity.
- `Papers.arxiv_2609_07345.comprehension_schema`, `Papers.arxiv_2609_07345.diagCompForm`,
  `Papers.arxiv_2609_07345.comprehension_atom`,
  `Papers.arxiv_2609_07345.standard_strictly_stronger`: monadic comprehension and strict
  separation $\models^d \subsetneq \models^{d'}$.

## Source correspondence

- `sec:surj`, `thm:rangehenkin` (`MSOinHOL_paper.tex:559-728`): surjectivity problem, Theorem 1,
  strictness of standard validity, and elementary-substructure recovery `Deep'_to_MinS`.
- `fig:MSOinHOL_comprehension.thy` (`MSOinHOL_paper.tex:1067-1070`): `comprehension_schema`.
- `fig:MSOinHOL_lowenheim_skolem.thy.1`--`2` (`MSOinHOL_paper.tex:1122-1139`):
  `ElementarySubstructure`, `MinS_ES`, `MinS_ES_Univ`, `RangeValid`, `truth_pres`, `skolem_hull`,
  `DownwardLowenheimSkolem`, `Deep'_to_MinS`, `Faithful_to_Standard`, `ls_hull`,
  `Range_reduction`, `RangeValid_imp_ValD`, `RangeValid_iff_ValD`, `Faithful_to_Henkin`,
  `comprehension_atom`, `Standard_strictly_stronger`.
- `fig:MSOinHOL_shallow_minimal_elementary.thy` (`MSOinHOL_paper.tex:1141-1153`):
  `ES_Univ`, `FaithfulMD_ES`, `ValidM_if_ValidD'`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_07345

universe u

variable {D : Type u}

/-! ## 1. Elementary substructures and Tarski–Vaught closure -/

/-- Two-sorted elementary substructure relation
$\langle I', D', E' \rangle \subseteq_E \langle I, D, E \rangle$ (`ElementarySubstructure` in
`MSOinHOL_lowenheim_skolem.thy`): $D' \sqsubseteq D$, $E' \sqsubseteq E$, and the two models
satisfy the same MSO formulas under every pair of assignments into $(D', E')$. -/
def ElementarySubstructure (I' : Interp D) (domD' : FoDom D) (domE' : SoDom D)
    (I : Interp D) (domD : FoDom D) (domE : SoDom D) : Prop :=
  Subpred domD' domD ∧ Subpred domE' domE ∧
    ∀ (φ : Formula) (g : FoAssign D) (G : SoAssign D),
      IntoPred g domD' → IntoPred G domE' →
        (RelativeTruthD I' domD' domE' g G φ ↔ RelativeTruthD I domD domE g G φ)

/-- The locale `MinS_ES` (`MSOinHOL_lowenheim_skolem.thy`): a minimal-shallow interpretation
$(II, gg, GG)$ whose assignment-range model is an elementary substructure of an ambient model
$\langle II, D_{\mathrm{dom}}, E_{\mathrm{dom}} \rangle$. -/
structure MinS_ES (D : Type u) extends MinS D where
  /-- Ambient first-order domain predicate. -/
  domD : FoDom D
  /-- Ambient second-order domain predicate. -/
  domE : SoDom D
  /-- The range model is an elementary substructure of the ambient model. -/
  isElementary : ElementarySubstructure II (RangePred gg) (RangePred GG) II domD domE

/-- Locale theorem `N_valid_ES` (`MSOinHOL_lowenheim_skolem.thy`): pointwise truth in the ambient
model $\langle II, D_{\mathrm{dom}}, E_{\mathrm{dom}} \rangle$ of a `MinS_ES` interpretation
coincides with pointwise truth in its range-determined model. -/
theorem MinS_ES.n_valid_ES (M : MinS_ES D) (φ : Formula) :
    RelativeTruthD M.II M.domD M.domE M.gg M.GG φ ↔
      RelativeTruthD M.II (RangePred M.gg) (RangePred M.GG) M.gg M.GG φ :=
  (M.isElementary.2.2 φ M.gg M.GG (intoPred_rangePred M.gg) (intoPred_rangePred M.GG)).symm

/-- The locale `MinS_ES_Univ` (`MSOinHOL_lowenheim_skolem.thy`): a minimal-shallow interpretation
$(II, gg, GG)$ whose assignment-range model is an elementary substructure of the full model
$\langle II, \mathrm{Univ}, \mathrm{Univ} \rangle$. -/
structure MinS_ES_Univ (D : Type u) extends MinS D where
  /-- The range model is an elementary substructure of the full standard model. -/
  isElementaryUniv : ElementarySubstructure II (RangePred gg) (RangePred GG) II UnivPred UnivPred

/-- Locale theorem `N_valid_ES_Univ` (`MSOinHOL_lowenheim_skolem.thy`): pointwise truth in the
full standard model $\langle II, \mathrm{Univ}, \mathrm{Univ} \rangle$ of a `MinS_ES_Univ`
interpretation coincides with pointwise truth in its range-determined model. -/
theorem MinS_ES_Univ.n_valid_ES_Univ (M : MinS_ES_Univ D) (φ : Formula) :
    RelativeTruthD M.II UnivPred UnivPred M.gg M.GG φ ↔
      RelativeTruthD M.II (RangePred M.gg) (RangePred M.GG) M.gg M.GG φ :=
  (M.isElementaryUniv.2.2 φ M.gg M.GG (intoPred_rangePred M.gg) (intoPred_rangePred M.GG)).symm

/-- Two-sorted Tarski–Vaught witness-reflection criterion for a sub-domain pair
$(\mathrm{domD}_0, \mathrm{domE}_0)$ inside $(\mathrm{domD}, \mathrm{domE})$ under interpretation
$I$. -/
structure IsTarskiVaughtClosed (I : Interp D)
    (domD₀ : FoDom D) (domE₀ : SoDom D) (domD : FoDom D) (domE : SoDom D) : Prop where
  /-- First-order sub-domain inclusion $\mathrm{domD}_0 \sqsubseteq \mathrm{domD}$. -/
  subD : Subpred domD₀ domD
  /-- Second-order sub-domain inclusion $\mathrm{domE}_0 \sqsubseteq \mathrm{domE}$. -/
  subE : Subpred domE₀ domE
  /-- First-order Tarski–Vaught witness reflection. -/
  tv_fo : ∀ (x : FoVar) (φ : Formula) (g : FoAssign D) (G : SoAssign D),
    IntoPred g domD₀ → IntoPred G domE₀ →
      (∃ d, domD d ∧ RelativeTruthD I domD domE (foUpdate g x d) G φ) →
      (∃ d₀, domD₀ d₀ ∧ RelativeTruthD I domD domE (foUpdate g x d₀) G φ)
  /-- Second-order Tarski–Vaught witness reflection. -/
  tv_so : ∀ (X : SoVar) (φ : Formula) (g : FoAssign D) (G : SoAssign D),
    IntoPred g domD₀ → IntoPred G domE₀ →
      (∃ S, domE S ∧ RelativeTruthD I domD domE g (soUpdate G X S) φ) →
      (∃ S₀, domE₀ S₀ ∧ RelativeTruthD I domD domE g (soUpdate G X S₀) φ)

/-- Truth preservation lemma `truth_pres` (`MSOinHOL_lowenheim_skolem.thy`): any Tarski–Vaught
closed sub-domain pair $(\mathrm{domD}_0, \mathrm{domE}_0)$ satisfies the exact same MSO formulas
as $(\mathrm{domD}, \mathrm{domE})$ under all assignments landing in $(\mathrm{domD}_0,
\mathrm{domE}_0)$. -/
theorem truth_pres {I : Interp D} {domD₀ : FoDom D} {domE₀ : SoDom D}
    {domD : FoDom D} {domE : SoDom D}
    (htv : IsTarskiVaughtClosed I domD₀ domE₀ domD domE)
    (φ : Formula) {g : FoAssign D} {G : SoAssign D}
    (hg : IntoPred g domD₀) (hG : IntoPred G domE₀) :
    RelativeTruthD I domD₀ domE₀ g G φ ↔ RelativeTruthD I domD domE g G φ := by
  induction φ generalizing g G with
  | atmD | prdD => rfl
  | negD φ ih => exact not_congr (ih hg hG)
  | andD φ ψ ih₁ ih₂ => exact and_congr (ih₁ hg hG) (ih₂ hg hG)
  | exD x φ ih =>
    simp only [relativeTruthD_exD]
    constructor
    · rintro ⟨d₀, hd₀, hφ⟩
      exact ⟨d₀, htv.subD d₀ hd₀, (ih (hg.foUpdate x hd₀) hG).mp hφ⟩
    · intro hex
      obtain ⟨d₀, hd₀, hφ⟩ := htv.tv_fo x φ g G hg hG hex
      exact ⟨d₀, hd₀, (ih (hg.foUpdate x hd₀) hG).mpr hφ⟩
  | exD2 X φ ih =>
    simp only [relativeTruthD_exD2]
    constructor
    · rintro ⟨S₀, hS₀, hφ⟩
      exact ⟨S₀, htv.subE S₀ hS₀, (ih hg (hG.soUpdate X hS₀)).mp hφ⟩
    · intro hex
      obtain ⟨S₀, hS₀, hφ⟩ := htv.tv_so X φ g G hg hG hex
      exact ⟨S₀, hS₀, (ih hg (hG.soUpdate X hS₀)).mpr hφ⟩

theorem elementarySubstructure_of_isTarskiVaughtClosed {I : Interp D}
    {domD₀ : FoDom D} {domE₀ : SoDom D} {domD : FoDom D} {domE : SoDom D}
    (htv : IsTarskiVaughtClosed I domD₀ domE₀ domD domE) :
    ElementarySubstructure I domD₀ domE₀ I domD domE :=
  ⟨htv.subD, htv.subE, fun φ _ _ hg hG ↦ truth_pres htv φ hg hG⟩

/-! ## 2. Skolem hull and two-sorted downward Löwenheim–Skolem theorem -/

/-- Assignment-seeded Skolem hull helper constructing a countable nonempty Tarski–Vaught closed
sub-domain pair containing $\mathrm{Range}\,g$ and $\mathrm{Range}\,G$. -/
private theorem skolem_hull_assign (I : Interp D) {domD : FoDom D} {domE : SoDom D}
    {g : FoAssign D} {G : SoAssign D}
    (hg : IntoPred g domD) (hG : IntoPred G domE) :
    ∃ (domD₀ : FoDom D) (domE₀ : SoDom D),
      Subpred (RangePred g) domD₀ ∧ Subpred (RangePred G) domE₀ ∧
        (Set.ofPred domD₀).Countable ∧ (Set.ofPred domD₀).Nonempty ∧
        (Set.ofPred domE₀).Countable ∧ (Set.ofPred domE₀).Nonempty ∧
        IsTarskiVaughtClosed I domD₀ domE₀ domD domE := by
  let domD₀ := omegaFoDom I domD domE g G
  let domE₀ := omegaSoDom I domD domE g G
  have hcnt := stage_omega_countable I domD domE g G
  refine ⟨domD₀, domE₀, fun _ hd ↦ ⟨0, hd⟩, fun _ hS ↦ ⟨0, hS⟩,
    hcnt.1, ⟨g 0, 0, ⟨0, rfl⟩⟩, hcnt.2, ⟨G 0, 0, ⟨0, rfl⟩⟩, ?_⟩
  exact
    { subD := fun d ⟨n, hn⟩ ↦ fst_stage_subD I domD domE hg G n d hn
      subE := fun S ⟨n, hn⟩ ↦ snd_stage_subE I domD domE g hG n S hn
      tv_fo := fun x ψ a b ha hb hex ↦ stage_TV_FO I domD domE g G ha hb x ψ hex
      tv_so := fun X ψ a b ha hb hex ↦ stage_TV_SO I domD domE g G ha hb X ψ hex }

/-- Countable Skolem hull theorem `skolem_hull` (`MSOinHOL_lowenheim_skolem.thy`): every countable
nonempty seed sub-pair $(\mathrm{seedD}, \mathrm{seedE}) \sqsubseteq (\mathrm{domD},
\mathrm{domE})$ extends to a countable nonempty Tarski–Vaught closed sub-domain pair
$(\mathrm{domD}_0, \mathrm{domE}_0)$. -/
theorem skolem_hull (I : Interp D) {domD : FoDom D} {domE : SoDom D}
    {seedD : FoDom D} {seedE : SoDom D}
    (hsubD : Subpred seedD domD) (hsubE : Subpred seedE domE)
    (hcntD : (Set.ofPred seedD).Countable) (hneD : (Set.ofPred seedD).Nonempty)
    (hcntE : (Set.ofPred seedE).Countable) (hneE : (Set.ofPred seedE).Nonempty) :
    ∃ (domD₀ : FoDom D) (domE₀ : SoDom D),
      Subpred seedD domD₀ ∧ Subpred seedE domE₀ ∧
        (Set.ofPred domD₀).Countable ∧ (Set.ofPred domD₀).Nonempty ∧
        (Set.ofPred domE₀).Countable ∧ (Set.ofPred domE₀).Nonempty ∧
        IsTarskiVaughtClosed I domD₀ domE₀ domD domE := by
  have : Countable (Subtype seedD) := hcntD.to_subtype
  have : Nonempty (Subtype seedD) := hneD.to_subtype
  have : Countable (Subtype seedE) := hcntE.to_subtype
  have : Nonempty (Subtype seedE) := hneE.to_subtype
  obtain ⟨eD, heD⟩ := exists_surjective_nat (Subtype seedD)
  obtain ⟨eE, heE⟩ := exists_surjective_nat (Subtype seedE)
  let g : FoAssign D := fun n ↦ (eD n).1
  let G : SoAssign D := fun n ↦ (eE n).1
  have hrg : RangePred g = seedD := by
    apply subpred_antisymm
    · rintro _ ⟨n, rfl⟩; exact (eD n).2
    · intro d hd; obtain ⟨n, hn⟩ := heD ⟨d, hd⟩; exact ⟨n, congrArg Subtype.val hn⟩
  have hrG : RangePred G = seedE := by
    apply subpred_antisymm
    · rintro _ ⟨n, rfl⟩; exact (eE n).2
    · intro S hS; obtain ⟨n, hn⟩ := heE ⟨S, hS⟩; exact ⟨n, congrArg Subtype.val hn⟩
  have hg : IntoPred g domD := intoPred_iff_subpred_rangePred.mpr (hrg ▸ hsubD)
  have hG : IntoPred G domE := intoPred_iff_subpred_rangePred.mpr (hrG ▸ hsubE)
  obtain ⟨domD₀, domE₀, hD, hE, hcntD₀, hneD₀, hcntE₀, hneE₀, htv⟩ := skolem_hull_assign I hg hG
  exact ⟨domD₀, domE₀, hrg ▸ hD, hrG ▸ hE, hcntD₀, hneD₀, hcntE₀, hneE₀, htv⟩

/-- First-class two-sorted downward Löwenheim–Skolem theorem `DownwardLowenheimSkolem`
(`MSOinHOL_lowenheim_skolem.thy`): every countable nonempty seed sub-pair
$(\mathrm{seedD}, \mathrm{seedE})$ of a model $\langle I, \mathrm{domD}, \mathrm{domE} \rangle$
extends to a countable nonempty elementary substructure
$\langle I, \mathrm{domD}_0, \mathrm{domE}_0 \rangle \subseteq_E
\langle I, \mathrm{domD}, \mathrm{domE} \rangle$. -/
theorem downwardLowenheimSkolem (I : Interp D) {domD : FoDom D} {domE : SoDom D}
    {seedD : FoDom D} {seedE : SoDom D}
    (hsubD : Subpred seedD domD) (hsubE : Subpred seedE domE)
    (hcntD : (Set.ofPred seedD).Countable) (hneD : (Set.ofPred seedD).Nonempty)
    (hcntE : (Set.ofPred seedE).Countable) (hneE : (Set.ofPred seedE).Nonempty) :
    ∃ (domD₀ : FoDom D) (domE₀ : SoDom D),
      Subpred seedD domD₀ ∧ Subpred seedE domE₀ ∧
        (Set.ofPred domD₀).Countable ∧ (Set.ofPred domD₀).Nonempty ∧
        (Set.ofPred domE₀).Countable ∧ (Set.ofPred domE₀).Nonempty ∧
        ElementarySubstructure I domD₀ domE₀ I domD domE := by
  obtain ⟨domD₀, domE₀, hD, hE, hcntD₀, hneD₀, hcntE₀, hneE₀, htv⟩ :=
    skolem_hull I hsubD hsubE hcntD hneD hcntE hneE
  exact ⟨domD₀, domE₀, hD, hE, hcntD₀, hneD₀, hcntE₀, hneE₀,
    elementarySubstructure_of_isTarskiVaughtClosed htv⟩

/-- Assembled elementary-substructure hull `ls_hull` containing the ranges of $g$ and $G$
(`MSOinHOL_lowenheim_skolem.thy`). -/
theorem ls_hull (I : Interp D) {domD : FoDom D} {domE : SoDom D}
    {g : FoAssign D} {G : SoAssign D}
    (hg : IntoPred g domD) (hG : IntoPred G domE) :
    ∃ (domD₀ : FoDom D) (domE₀ : SoDom D),
      IntoPred g domD₀ ∧ IntoPred G domE₀ ∧
        (Set.ofPred domD₀).Countable ∧ (Set.ofPred domD₀).Nonempty ∧
        (Set.ofPred domE₀).Countable ∧ (Set.ofPred domE₀).Nonempty ∧
        ElementarySubstructure I domD₀ domE₀ I domD domE := by
  obtain ⟨domD₀, domE₀, hD, hE, hcntD₀, hneD₀, hcntE₀, hneE₀, htv⟩ := skolem_hull_assign I hg hG
  exact ⟨domD₀, domE₀, intoPred_iff_subpred_rangePred.mpr hD,
    intoPred_iff_subpred_rangePred.mpr hE, hcntD₀, hneD₀, hcntE₀, hneE₀,
    elementarySubstructure_of_isTarskiVaughtClosed htv⟩

/-- Range reduction lemma `Range_reduction` (`MSOinHOL_lowenheim_skolem.thy`): any model and
domain-respecting assignment pair $(g, G)$ has a reindexed assignment pair $(g', G')$ whose
range-determined model gives $\varphi$ the same truth value. -/
theorem range_reduction (I : Interp D) {domD : FoDom D} {domE : SoDom D}
    {g : FoAssign D} {G : SoAssign D} (φ : Formula)
    (hg : IntoPred g domD) (hG : IntoPred G domE) :
    ∃ (g' : FoAssign D) (G' : SoAssign D),
      RelativeTruthD I (RangePred g') (RangePred G') g' G' φ ↔
        RelativeTruthD I domD domE g G φ := by
  obtain ⟨domD₀, domE₀, hg₀, hG₀, hcntD₀, _, hcntE₀, _, hes⟩ := ls_hull I hg hG
  obtain ⟨g', G', _, _, hiff⟩ := reindex_coincide I φ hcntD₀ hcntE₀ hg₀ hG₀
  exact ⟨g', G', hiff.trans (hes.2.2 φ g G hg₀ hG₀)⟩

/-! ## 3. Range-relative validity and Theorem 1 (`thm:rangehenkin`) -/

/-- Range-relative deep validity $\models^d_r \varphi$ (`RangeValid` in
`MSOinHOL_lowenheim_skolem.thy`): $\varphi$ holds in every model whose first- and second-order
domains are the assignment ranges $\mathrm{Range}(g)$ and $\mathrm{Range}(G)$. -/
def RangeValid (D : Type u) (φ : Formula) : Prop :=
  ∀ (I : Interp D) (g : FoAssign D) (G : SoAssign D),
    RelativeTruthD I (RangePred g) (RangePred G) g G φ

theorem rangeValid_def (D : Type u) (φ : Formula) :
    RangeValid D φ =
      (∀ (I : Interp D) (g : FoAssign D) (G : SoAssign D),
        RelativeTruthD I (RangePred g) (RangePred G) g G φ) := rfl

/-- Forward direction `ValD_imp_RangeValid`: general deep validity implies range-relative deep
validity. -/
theorem valD_imp_rangeValid {φ : Formula} (h : ValD D φ) : RangeValid D φ :=
  fun I g G ↦ h I (RangePred g) (RangePred G) g G (intoPred_rangePred g) (intoPred_rangePred G)

/-- Converse direction `RangeValid_imp_ValD` (`MSOinHOL_lowenheim_skolem.thy`): range-relative
deep validity implies general (Henkin-style) deep validity. -/
theorem rangeValid_imp_valD {φ : Formula} (h : RangeValid D φ) : ValD D φ := by
  intro I domD domE g G hg hG
  obtain ⟨g', G', hiff⟩ := range_reduction I φ hg hG
  exact hiff.mp (h I g' G')

/-- **Theorem 1** (`thm:rangehenkin`, `RangeValid_iff_ValD` in `MSOinHOL_lowenheim_skolem.thy`):
for every MSO formula $\varphi$, range-relative deep validity coincides with general (Henkin-style)
deep validity:
\[
  \bigl(\forall I\,g\,G.\ \langle I, \mathrm{Range}\,g, \mathrm{Range}\,G \rangle, g, G \models^d
  \varphi\bigr) \;\Longleftrightarrow\; \models^d \varphi.
\] -/
theorem rangeValid_iff_valD (φ : Formula) :
    RangeValid D φ ↔ ValD D φ :=
  ⟨rangeValid_imp_valD, valD_imp_rangeValid⟩

/-- Corollary `Faithful_to_Henkin` (`thm:rangehenkin`, `MSOinHOL_lowenheim_skolem.thy`): the
minimal-shallow embedding quantified over all locale interpretations $(II, gg, GG)$ is faithful
exactly to general (Henkin-style) MSO validity $\models^d \varphi$. -/
theorem faithful_to_Henkin (φ : Formula) :
    (∀ (II : Interp D) (gg : FoAssign D) (GG : SoAssign D), ValM (dpToShM II gg GG φ)) ↔
      ValD D φ :=
  (faithfulMS_all φ).trans (rangeValid_iff_valD φ)

/-! ## 4. Standard reading characterized by elementary interpretations (`Deep'_to_MinS`) -/

/-- Exact characterization of standard (full-domain) MSO validity via elementary
minimal-shallow interpretations (`Deep'_to_MinS` in `MSOinHOL_lowenheim_skolem.thy`):
\[
  \models^{d'} \varphi \;\Longleftrightarrow\;
  \forall II\,gg\,GG.\ \langle II, \mathrm{Range}\,gg, \mathrm{Range}\,GG \rangle \subseteq_E
  \langle II, \mathrm{Univ}, \mathrm{Univ} \rangle \longrightarrow
  \models^m (\!\lvert\varphi\rvert\!).
\] -/
theorem deep'_to_MinS (φ : Formula) :
    ValD' D φ ↔
      ∀ (II : Interp D) (gg : FoAssign D) (GG : SoAssign D),
        ElementarySubstructure II (RangePred gg) (RangePred GG) II UnivPred UnivPred →
          ValM (dpToShM II gg GG φ) := by
  constructor
  · intro h II gg GG hes
    rw [faithfulMD]
    exact (hes.2.2 φ gg GG (intoPred_rangePred gg) (intoPred_rangePred GG)).mpr (h II gg GG)
  · intro h I g G
    obtain ⟨domD₀, domE₀, hg₀, hG₀, hcntD₀, _, hcntE₀, _, hes⟩ :=
      ls_hull I (intoPred_univPred g) (intoPred_univPred G)
    obtain ⟨gg, GG, hgr, hGr, hiff⟩ := reindex_coincide I φ hcntD₀ hcntE₀ hg₀ hG₀
    have hes_range :
        ElementarySubstructure I (RangePred gg) (RangePred GG) I UnivPred UnivPred := by
      simpa only [hgr, hGr] using hes
    have hm : ValM (dpToShM I gg GG φ) := h I gg GG hes_range
    rw [faithfulMD] at hm
    exact (hes.2.2 φ g G hg₀ hG₀).mp (hiff.mp hm)

/-- Corollary `Faithful_to_Standard` (`MSOinHOL_lowenheim_skolem.thy`): standard MSO validity
$\models^{d'} \varphi$ is equivalent to minimal-shallow validity across all `MinS_ES_Univ`
interpretations. -/
theorem faithful_to_Standard (φ : Formula) :
    ValD' D φ ↔ ∀ M : MinS_ES_Univ D, ValM (dpToShM M.II M.gg M.GG φ) := by
  rw [deep'_to_MinS]
  exact ⟨fun h M ↦ h M.II M.gg M.GG M.isElementaryUniv,
    fun h II gg GG hes ↦ h ⟨⟨II, gg, GG⟩, hes⟩⟩

/-- Existence of a global elementary minimal interpretation `ES_Univ`
(`MSOinHOL_shallow_minimal_elementary.thy`): for every nonempty individual carrier $D$ and
interpretation $II$, there exist assignments $gg, GG$ whose range model is an elementary
substructure of the full model $\langle II, \mathrm{Univ}, \mathrm{Univ} \rangle$. -/
theorem exists_minS_ES_Univ [Nonempty D] (II : Interp D) :
    ∃ (gg : FoAssign D) (GG : SoAssign D),
      ElementarySubstructure II (RangePred gg) (RangePred GG) II UnivPred UnivPred := by
  let g₀ : FoAssign D := fun _ ↦ Classical.arbitrary D
  let G₀ : SoAssign D := fun _ _ ↦ True
  obtain ⟨domD₀, domE₀, hg₀, hG₀, hcntD₀, hneD₀, hcntE₀, hneE₀, hes⟩ :=
    ls_hull II (intoPred_univPred g₀) (intoPred_univPred G₀)
  obtain ⟨gg, hgr, _⟩ := reindex_one (fun _ ↦ False) 0 (fun _ h ↦ h.elim) hcntD₀ hneD₀ hg₀
  obtain ⟨GG, hGr, _⟩ := reindex_one (fun _ ↦ False) 0 (fun _ h ↦ h.elim) hcntE₀ hneE₀ hG₀
  refine ⟨gg, GG, ?_⟩
  simpa only [hgr, hGr] using hes

/-- Pointwise faithfulness under elementary universal carriers `FaithfulMD_ES`
(`MSOinHOL_shallow_minimal_elementary.thy`). -/
theorem faithfulMD_ES {II : Interp D} {gg : FoAssign D} {GG : SoAssign D}
    (hes : ElementarySubstructure II (RangePred gg) (RangePred GG) II UnivPred UnivPred)
    (φ : Formula) :
    ValM (dpToShM II gg GG φ) ↔ RelativeTruthD II UnivPred UnivPred gg GG φ := by
  rw [faithfulMD]
  exact hes.2.2 φ gg GG (intoPred_rangePred gg) (intoPred_rangePred GG)

/-- Standard deep validity lifts to minimal-shallow validity on any elementary interpretation
`ValidM_if_ValidD'` (`MSOinHOL_shallow_minimal_elementary.thy`). -/
theorem validM_if_validD' {II : Interp D} {gg : FoAssign D} {GG : SoAssign D}
    (hes : ElementarySubstructure II (RangePred gg) (RangePred GG) II UnivPred UnivPred)
    {φ : Formula} (h : ValD' D φ) :
    ValM (dpToShM II gg GG φ) :=
  (deep'_to_MinS φ).mp h II gg GG hes

/-! ## 5. Monadic comprehension and strict separation (`Standard_strictly_stronger`) -/

/-- General monadic comprehension schema `comprehension_schema` (`MSOinHOL_comprehension.thy`):
for any deep MSO formula $\varphi$ in which the second-order variable $X$ does not occur free,
\[
  \models^{d'} \exists^d_2 X.\,\forall^d x.\,(X^d(x) \leftrightarrow^d \varphi).
\] -/
theorem comprehension_schema (X : SoVar) (x : FoVar) {φ : Formula} (hX : ¬ isFree2 X φ) :
    ValD' D (.exD2 X (Formula.allD x (Formula.iffD (.prdD X x) φ))) := by
  intro I g G
  simp only [relativeTruthD_exD2, relativeTruthD_allD, relativeTruthD_iffD, relativeTruthD_prdD,
    univPred_apply, true_and, forall_const]
  refine ⟨fun d ↦ RelativeTruthD I UnivPred UnivPred (foUpdate g x d) G φ, fun d ↦ ?_⟩
  rw [soUpdate_same, foUpdate_same]
  exact (so_irrelevance I UnivPred UnivPred (foUpdate g x d) G _ hX).symm

/-- The diagonal comprehension formula $\exists^d_2 X.\,\forall^d x.\,(X^d(x) \leftrightarrow^d
P^d(x, x))$ separating the standard reading $\models^{d'}$ from the general reading $\models^d$. -/
def diagCompForm (P : RelSym := 0) (X : SoVar := 0) (x : FoVar := 0) : Formula :=
  .exD2 X (Formula.allD x (Formula.iffD (.prdD X x) (.atmD P x x)))

/-- The diagonal comprehension instance $\exists X.\,\forall x.\,(X(x) \leftrightarrow P(x, x))$
is valid in the standard (full-domain) reading $\models^{d'}$ (`comprehension_atom`). -/
theorem comprehension_atom (P : RelSym := 0) (X : SoVar := 0) (x : FoVar := 0) :
    ValD' D (diagCompForm P X x) :=
  comprehension_schema X x (by simp)

/-- The diagonal comprehension instance is not valid in the general (Henkin-style) reading
$\models^d$ over any nonempty domain $D$: the countermodel with $I(r, a, b) \equiv (a = b)$ and
admissible family $E = \{S : \exists d.\,\neg S(d)\}$ omits the full diagonal predicate
$\lambda d.\,\top$. -/
theorem not_valD_diagCompForm [Nonempty D] (P : RelSym := 0) (X : SoVar := 0) (x : FoVar := 0) :
    ¬ ValD D (diagCompForm P X x) := by
  intro h
  let d₀ : D := Classical.arbitrary D
  let I : Interp D := fun _ a b ↦ a = b
  let domD : FoDom D := UnivPred
  let domE : SoDom D := fun S ↦ ∃ d, ¬ S d
  let g : FoAssign D := fun _ ↦ d₀
  let G : SoAssign D := fun _ _ ↦ False
  have hg : IntoPred g domD := intoPred_univPred g
  have hG : IntoPred G domE := fun _ ↦ ⟨d₀, not_false⟩
  have hsat := h I domD domE g G hg hG
  simp only [diagCompForm, relativeTruthD_exD2, relativeTruthD_allD, relativeTruthD_iffD,
    relativeTruthD_prdD, relativeTruthD_atmD, domD, univPred_apply, forall_const] at hsat
  rcases hsat with ⟨S, ⟨d, hd⟩, hS⟩
  have hSd := hS d
  rw [soUpdate_same, foUpdate_same] at hSd
  exact hd (hSd.mpr rfl)

/-- **Strict separation theorem** `Standard_strictly_stronger` (`MSOinHOL_lowenheim_skolem.thy`):
general (Henkin-style) validity $\models^d$ implies standard validity $\models^{d'}$, and over any
nonempty individual domain $D$ the inclusion $\models^d \subsetneq \models^{d'}$ is strict,
witnessed by the diagonal comprehension formula `diagCompForm`. -/
theorem standard_strictly_stronger [Nonempty D] :
    (∀ φ : Formula, ValD D φ → ValD' D φ) ∧
      ∃ φ : Formula, ValD' D φ ∧ ¬ ValD D φ :=
  ⟨fun _ ↦ valD_imp_valD', diagCompForm, comprehension_atom, not_valD_diagCompForm⟩

end Papers.arxiv_2609_07345
end
