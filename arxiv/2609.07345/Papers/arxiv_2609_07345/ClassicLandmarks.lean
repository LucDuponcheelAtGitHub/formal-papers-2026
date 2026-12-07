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

public import Papers.arxiv_2609_07345.Experiments

/-!
# Classical MSO Landmarks Across All Five Semantic Readings (Table 1)

This module formalizes Section 8.2 (`sec:exp-classic`, Table 1 `tab:classic`) and the theory files
`MSOinHOL_experiments_classic.thy` and `MSOinHOL_experiments_classic_elementary.thy` of
`arXiv:2609.07345v3`:
1. Congruence helpers for minimal-shallow universal quantification (`all_m_eqI`, `dpToSh_alleqI`).
2. All six **closed** Boolean-closure and monadic graph-operation schemata (**Complement**,
   **Intersection**, **Union**, **Separation**, **$P$-image**, **$P$-preimage**), plus the open
   intersection form (`intersectionFormOpen`, `inters_m_DpToSh'`):
   - Valid under the standard full-domain readings $\models^{d'}$ and $\models^{s'}$.
   - Linked to their native minimal-shallow formulations via `*_m_DpToSh` and valid on every
     elementary minimal-shallow interpretation (`MinS_ES_Univ`) via `validM_if_validD'`.
   - Refuted under the general readings $\models^d$, $\models^s$, and native $\models^m$.
3. **Reachability** $x \rightsquigarrow y$ (in the paper's curried implication form) and
   **$2$-colorability**: linked to their native minimal-shallow formulations and refuted across all
   five readings $\models^d$, $\models^{d'}$, $\models^s$, $\models^{s'}$, and native $\models^m$.
4. **Reflexive reachability** $x \rightsquigarrow x$: proved valid across all five readings
   $\models^d$, $\models^{d'}$, $\models^s$, $\models^{s'}$, and native $\models^m$.

## Main declarations

- `Papers.arxiv_2609_07345.all_m_eqI`, `Papers.arxiv_2609_07345.dpToSh_alleqI`:
  minimal-shallow universal congruence helpers (`MSOinHOL_experiments_classic_elementary.thy`).
- `Papers.arxiv_2609_07345.complementForm`, `Papers.arxiv_2609_07345.complementMinS`,
  `Papers.arxiv_2609_07345.compl_m_DpToSh`, `Papers.arxiv_2609_07345.complement_d'`,
  `Papers.arxiv_2609_07345.compl_m_valid`, `Papers.arxiv_2609_07345.complement_m_not_valid`:
  closed Boolean complement across all five readings and elementary interpretations.
- `Papers.arxiv_2609_07345.intersectionForm`, `Papers.arxiv_2609_07345.intersectionMinS`,
  `Papers.arxiv_2609_07345.intersect_m_DpToSh`, `Papers.arxiv_2609_07345.intersection_d'`,
  `Papers.arxiv_2609_07345.intersection_m_valid`,
  `Papers.arxiv_2609_07345.intersection_m_not_valid`: closed Boolean intersection across all
  five readings and elementary interpretations (plus open `inters_m_DpToSh'`).
- `Papers.arxiv_2609_07345.unionForm`, `Papers.arxiv_2609_07345.separationForm`,
  `Papers.arxiv_2609_07345.imageForm`, `Papers.arxiv_2609_07345.preimageForm` and their native
  minimal-shallow counterparts, `*_m_DpToSh` bridges, `*_d'`/`*_s'`/`*_m_valid` proofs, and
  `*_m_not_valid`/`*_not_valD`/`*_not_valS` disproofs.
- `Papers.arxiv_2609_07345.reachabilityForm`, `Papers.arxiv_2609_07345.reachabilityMinS`,
  `Papers.arxiv_2609_07345.reachability_not_valid_d'`,
  `Papers.arxiv_2609_07345.reachability_not_valid_m`,
  `Papers.arxiv_2609_07345.reachability_reflexive_d`,
  `Papers.arxiv_2609_07345.reachability_reflexive_m`: reachability and reflexive reachability
  across all five readings.
- `Papers.arxiv_2609_07345.twoColorabilityForm`, `Papers.arxiv_2609_07345.twoColorabilityMinS`,
  `Papers.arxiv_2609_07345.two_colorability_not_valid_d'`,
  `Papers.arxiv_2609_07345.two_colorability_not_valid_m`: $2$-colorability across all five
  readings.

## Source correspondence

- `sec:exp-classic`, `tab:classic`, `fig:MSOinHOL_experiments_classic.thy`,
  `fig:MSOinHOL_experiments_classic_elementary.thy.1`--`2`
  (`MSOinHOL_paper.tex:778-859, 1076-1079, 1155-1180`): all 9 classical MSO landmarks across all
  five semantic readings plus elementary minimal-shallow normal forms.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_07345

universe u

variable {D : Type u}

/-! ## 1. Minimal-shallow quantifier congruence helpers
(`MSOinHOL_experiments_classic_elementary.thy`) -/

/-- Extensional congruence rule `all_m_eqI` (`MSOinHOL_experiments_classic_elementary.thy`) for
second-order minimal-shallow universal quantification. -/
theorem all_m_eqI {Φ Ψ : SoVar → Prop} (h : ∀ X, Φ X = Ψ X) :
    allM2 Φ = allM2 Ψ := by
  congr 1
  exact funext h

/-- Translation-to-minimal-shallow universal congruence rule `dpToSh_alleqI`
(`MSOinHOL_experiments_classic_elementary.thy`). -/
theorem dpToSh_alleqI (II : Interp D) (gg : FoAssign D) (GG : SoAssign D)
    (V : SoVar) (φ : Formula) (Ψ : SoVar → Prop)
    (h : ∀ X, dpToShM II gg GG (renSubst2 φ V X) = Ψ X) :
    dpToShM II gg GG (Formula.allD2 V φ) = allM2 Ψ := by
  rw [dpToShM_allD2]
  exact all_m_eqI h

/-! ## 2. Boolean closure: Complement, Intersection, Union (Table 1 rows 1--3) -/

/-- Closed deep MSO formula for monadic **complement** (`MSOinHOL_experiments_classic.thy`):
$\forall^d_2 X.\,\exists^d_2 Z.\,\forall^d x.\,(Z^d(x) \leftrightarrow^d \neg^d X^d(x))$. -/
def complementForm (X : SoVar := 0) (Z : SoVar := 1) (x : FoVar := 0) : Formula :=
  Formula.allD2 X (.exD2 Z (Formula.allD x (Formula.iffD (.prdD Z x) (.negD (.prdD X x)))))

/-- Native minimal-shallow formula for monadic **complement**:
$\forall^m_2 X.\,\exists^m_2 Z.\,\forall^m x.\,(Z(x) \leftrightarrow^m \neg^m X(x))$. -/
def complementMinS (gg : FoAssign D) (GG : SoAssign D) : Prop :=
  allM2 (fun X ↦ exM2 (fun Z ↦ allM (fun x ↦ iffM (prdM gg GG Z x) (negM (prdM gg GG X x)))))

/-- Normal-form translation identity `compl_m_DpToSh`
(`MSOinHOL_experiments_classic_elementary.thy`). -/
theorem compl_m_DpToSh (II : Interp D) (gg : FoAssign D) (GG : SoAssign D)
    {X Z : SoVar} (x : FoVar) (hXZ : X ≠ Z) :
    dpToShM II gg GG (complementForm X Z x) = complementMinS gg GG := by
  apply propext
  rw [faithfulMDlem]
  simp only [complementForm, complementMinS, relativeTruthD_allD2, relativeTruthD_exD2,
    relativeTruthD_allD, relativeTruthD_iffD, relativeTruthD_prdD, relativeTruthD_negD,
    allM2_iff, exM2_iff, allM_iff, iffM_iff, prdM_iff, negM_iff, rangePred_apply]
  constructor
  · intro h X'
    rcases h (GG X') ⟨X', rfl⟩ with ⟨T, ⟨Z', rfl⟩, hT⟩
    refine ⟨Z', fun x' ↦ ?_⟩
    have hx' := hT (gg x') ⟨x', rfl⟩
    simpa [soUpdate_of_ne _ _ hXZ, foUpdate_same] using hx'
  · rintro h _ ⟨X', rfl⟩
    rcases h X' with ⟨Z', hZ'⟩
    refine ⟨GG Z', ⟨Z', rfl⟩, ?_⟩
    rintro _ ⟨x', rfl⟩
    simpa [soUpdate_of_ne _ _ hXZ, foUpdate_same] using hZ' x'

/-- **Complement** holds under the full-domain deep reading $\models^{d'}$ (`complement_d` in
`MSOinHOL_experiments_classic.thy`). -/
theorem complement_d' {X Z : SoVar} (x : FoVar) (hXZ : X ≠ Z) :
    ValD' D (complementForm X Z x) := by
  intro I g G
  simp only [complementForm, relativeTruthD_allD2, univPred_apply, forall_const]
  intro S
  exact comprehension_schema Z x (by simp [hXZ.symm]) I g (soUpdate G X S)

/-- **Complement** holds under the full-domain maximal-shallow reading $\models^{s'}$. -/
theorem complement_s' {X Z : SoVar} (x : FoVar) (hXZ : X ≠ Z) :
    ValS' D (dpToShS (complementForm X Z x)) :=
  (faithfulSD' _).mpr (complement_d' x hXZ)

/-- **Complement** holds in the native minimal-shallow embedding on every elementary interpretation
`compl_m_valid` (`MSOinHOL_experiments_classic_elementary.thy`). -/
theorem compl_m_valid {II : Interp D} {gg : FoAssign D} {GG : SoAssign D}
    (hes : ElementarySubstructure II (RangePred gg) (RangePred GG) II UnivPred UnivPred) :
    ValM (complementMinS gg GG) := by
  rw [← compl_m_DpToSh II gg GG 0 (by decide : (0 : SoVar) ≠ 1)]
  exact validM_if_validD' hes (complement_d' 0 (by decide : (0 : SoVar) ≠ 1))

/-- **Complement** fails in the native minimal-shallow embedding $\models^m$ over any nonempty
domain $D$ (`complement_m_not_valid` in `MSOinHOL_experiments_classic.thy`, `tab:classic`
row 1). -/
theorem complement_m_not_valid [Nonempty D] :
    ¬ (∀ (gg : FoAssign D) (GG : SoAssign D), ValM (complementMinS gg GG)) := by
  intro h
  let d₀ : D := Classical.arbitrary D
  have hsat := h (fun _ ↦ d₀) (fun _ _ ↦ False)
  simp only [valM_iff, complementMinS, allM2_iff, exM2_iff, allM_iff, iffM_iff, prdM_iff,
    negM_iff] at hsat
  rcases hsat 0 with ⟨Z, hZ⟩
  exact (hZ 0).mpr not_false

/-- **Complement** fails under the general deep reading $\models^d$ (`tab:classic`, row 1). -/
theorem complement_not_valD [Nonempty D] {X Z : SoVar} (x : FoVar) (hXZ : X ≠ Z) :
    ¬ ValD D (complementForm X Z x) := by
  intro h
  apply complement_m_not_valid (D := D)
  intro gg GG
  have hm := (faithful_to_Henkin (complementForm X Z x)).mpr h (fun _ _ _ ↦ False) gg GG
  rwa [compl_m_DpToSh _ gg GG x hXZ] at hm

/-- **Complement** fails under the general maximal-shallow reading $\models^s$ (`tab:classic`,
row 1). -/
theorem complement_not_valS [Nonempty D] {X Z : SoVar} (x : FoVar) (hXZ : X ≠ Z) :
    ¬ ValS D (dpToShS (complementForm X Z x)) :=
  fun h ↦ complement_not_valD x hXZ ((faithfulSD _).mp h)

/-- Open deep MSO formula for monadic **intersection** (`intersection_d'` in
`MSOinHOL_experiments_classic_elementary.thy`):
$\exists^d_2 Z.\,\forall^d x.\,(Z^d(x) \leftrightarrow^d (X^d(x) \wedge^d Y^d(x)))$. -/
def intersectionFormOpen (X : SoVar := 0) (Y : SoVar := 1) (Z : SoVar := 2) (x : FoVar := 0) :
    Formula :=
  .exD2 Z (Formula.allD x (Formula.iffD (.prdD Z x) (.andD (.prdD X x) (.prdD Y x))))

/-- Closed deep MSO formula for monadic **intersection** (`MSOinHOL_experiments_classic.thy`):
$\forall^d_2 X.\,\forall^d_2 Y.\,\exists^d_2 Z.\,\forall^d x.\,(Z^d(x) \leftrightarrow^d
(X^d(x) \wedge^d Y^d(x)))$. -/
def intersectionForm (X : SoVar := 0) (Y : SoVar := 1) (Z : SoVar := 2) (x : FoVar := 0) :
    Formula :=
  Formula.allD2 X (Formula.allD2 Y (intersectionFormOpen X Y Z x))

/-- Native minimal-shallow open **intersection** formula for fixed predicate variables $X, Y$. -/
def intersectionMinSOpen (gg : FoAssign D) (GG : SoAssign D) (X Y : SoVar) : Prop :=
  exM2 (fun Z ↦ allM (fun x ↦
    iffM (prdM gg GG Z x) (andM (prdM gg GG X x) (prdM gg GG Y x))))

/-- Native minimal-shallow closed **intersection** formula:
$\forall^m_2 X.\,\forall^m_2 Y.\,\exists^m_2 Z.\,\forall^m x.\,(Z(x) \leftrightarrow^m
(X(x) \wedge^m Y(x)))$. -/
def intersectionMinS (gg : FoAssign D) (GG : SoAssign D) : Prop :=
  allM2 (fun X ↦ allM2 (fun Y ↦ intersectionMinSOpen gg GG X Y))

/-- Open intersection normal-form identity `inters_m_DpToSh'`
(`MSOinHOL_experiments_classic_elementary.thy`). -/
theorem inters_m_DpToSh' (II : Interp D) (gg : FoAssign D) (GG : SoAssign D)
    {X Y Z : SoVar} (x : FoVar) (hZX : Z ≠ X) (hZY : Z ≠ Y) :
    dpToShM II gg GG (intersectionFormOpen X Y Z x) = intersectionMinSOpen gg GG X Y := by
  apply propext
  rw [faithfulMDlem]
  simp only [intersectionFormOpen, intersectionMinSOpen, relativeTruthD_exD2, relativeTruthD_allD,
    relativeTruthD_iffD, relativeTruthD_prdD, relativeTruthD_andD, exM2_iff, allM_iff, iffM_iff,
    prdM_iff, andM_iff, rangePred_apply]
  constructor
  · rintro ⟨T, ⟨Z', rfl⟩, hT⟩
    refine ⟨Z', fun x' ↦ ?_⟩
    have hx' := hT (gg x') ⟨x', rfl⟩
    simpa [soUpdate_of_ne _ _ hZX.symm, soUpdate_of_ne _ _ hZY.symm, foUpdate_same] using hx'
  · rintro ⟨Z', hZ'⟩
    refine ⟨GG Z', ⟨Z', rfl⟩, ?_⟩
    rintro _ ⟨x', rfl⟩
    simpa [soUpdate_of_ne _ _ hZX.symm, soUpdate_of_ne _ _ hZY.symm, foUpdate_same] using hZ' x'

/-- Closed intersection normal-form identity `intersect_m_DpToSh`
(`MSOinHOL_experiments_classic_elementary.thy`). -/
theorem intersect_m_DpToSh (II : Interp D) (gg : FoAssign D) (GG : SoAssign D)
    {X Y Z : SoVar} (x : FoVar) (hXY : X ≠ Y) (hZX : Z ≠ X) (hZY : Z ≠ Y) :
    dpToShM II gg GG (intersectionForm X Y Z x) = intersectionMinS gg GG := by
  apply propext
  rw [faithfulMDlem]
  simp only [intersectionForm, intersectionFormOpen, intersectionMinS, intersectionMinSOpen,
    relativeTruthD_allD2, relativeTruthD_exD2, relativeTruthD_allD, relativeTruthD_iffD,
    relativeTruthD_prdD, relativeTruthD_andD, allM2_iff, exM2_iff, allM_iff, iffM_iff, prdM_iff,
    andM_iff, rangePred_apply]
  constructor
  · intro h X' Y'
    rcases h (GG X') ⟨X', rfl⟩ (GG Y') ⟨Y', rfl⟩ with ⟨T, ⟨Z', rfl⟩, hT⟩
    refine ⟨Z', fun x' ↦ ?_⟩
    have hx' := hT (gg x') ⟨x', rfl⟩
    simpa [soUpdate_of_ne _ _ hXY, soUpdate_of_ne _ _ hZX.symm, soUpdate_of_ne _ _ hZY.symm,
      foUpdate_same] using hx'
  · rintro h _ ⟨X', rfl⟩ _ ⟨Y', rfl⟩
    rcases h X' Y' with ⟨Z', hZ'⟩
    refine ⟨GG Z', ⟨Z', rfl⟩, ?_⟩
    rintro _ ⟨x', rfl⟩
    simpa [soUpdate_of_ne _ _ hXY, soUpdate_of_ne _ _ hZX.symm, soUpdate_of_ne _ _ hZY.symm,
      foUpdate_same] using hZ' x'

/-- Open **intersection** holds under $\models^{d'}$ (`intersection_d'` in
`MSOinHOL_experiments_classic_elementary.thy`). -/
theorem intersection_d'_open {X Y Z : SoVar} (x : FoVar) (hZX : Z ≠ X) (hZY : Z ≠ Y) :
    ValD' D (intersectionFormOpen X Y Z x) :=
  comprehension_schema Z x (by simp [hZX, hZY])

/-- Closed **intersection** holds under the full-domain deep reading $\models^{d'}$
(`intersection_d` in `MSOinHOL_experiments_classic.thy`). -/
theorem intersection_d' {X Y Z : SoVar} (x : FoVar) (hZX : Z ≠ X) (hZY : Z ≠ Y) :
    ValD' D (intersectionForm X Y Z x) := by
  intro I g G
  simp only [intersectionForm, relativeTruthD_allD2, univPred_apply, forall_const]
  intro S₁ S₂
  exact intersection_d'_open x hZX hZY I g (soUpdate (soUpdate G X S₁) Y S₂)

/-- Closed **intersection** holds under the full-domain maximal-shallow reading $\models^{s'}$. -/
theorem intersection_s' {X Y Z : SoVar} (x : FoVar) (hZX : Z ≠ X) (hZY : Z ≠ Y) :
    ValS' D (dpToShS (intersectionForm X Y Z x)) :=
  (faithfulSD' _).mpr (intersection_d' x hZX hZY)

/-- **Intersection** holds in the native minimal-shallow embedding on every elementary
interpretation `intersection_m_valid` (`MSOinHOL_experiments_classic_elementary.thy`). -/
theorem intersection_m_valid {II : Interp D} {gg : FoAssign D} {GG : SoAssign D}
    (hes : ElementarySubstructure II (RangePred gg) (RangePred GG) II UnivPred UnivPred) :
    ValM (intersectionMinS gg GG) := by
  rw [← intersect_m_DpToSh II gg GG 0
    (by decide : (0 : SoVar) ≠ 1) (by decide : (2 : SoVar) ≠ 0) (by decide : (2 : SoVar) ≠ 1)]
  exact validM_if_validD' hes
    (intersection_d' 0 (by decide : (2 : SoVar) ≠ 0) (by decide : (2 : SoVar) ≠ 1))

/-- **Intersection** fails in the native minimal-shallow embedding $\models^m$ over any nontrivial
domain $D$ (`intersection_m_not_valid` in `MSOinHOL_experiments_classic.thy`, `tab:classic`
row 2). -/
theorem intersection_m_not_valid [Nontrivial D] :
    ¬ (∀ (gg : FoAssign D) (GG : SoAssign D), ValM (intersectionMinS gg GG)) := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne D
  let gg : FoAssign D := fun n ↦ if n = 0 then a else b
  let GG : SoAssign D := fun Y d ↦ if Y = 0 then d = a else d = b
  have hsat := h gg GG
  simp only [valM_iff, intersectionMinS, intersectionMinSOpen, allM2_iff, exM2_iff, allM_iff,
    iffM_iff, prdM_iff, andM_iff] at hsat
  rcases hsat 0 1 with ⟨Z, hZ⟩
  by_cases hZ0 : Z = 0
  · have ha := hZ 0
    simp [gg, GG, hZ0, hab] at ha
  · have hb := hZ 1
    simp [gg, GG, hZ0, hab.symm] at hb

/-- **Intersection** fails under the general deep reading $\models^d$ (`tab:classic`, row 2). -/
theorem intersection_not_valD [Nontrivial D] {X Y Z : SoVar} (x : FoVar)
    (hXY : X ≠ Y) (hZX : Z ≠ X) (hZY : Z ≠ Y) :
    ¬ ValD D (intersectionForm X Y Z x) := by
  intro h
  apply intersection_m_not_valid (D := D)
  intro gg GG
  have hm := (faithful_to_Henkin (intersectionForm X Y Z x)).mpr h (fun _ _ _ ↦ False) gg GG
  rwa [intersect_m_DpToSh _ gg GG x hXY hZX hZY] at hm

/-- **Intersection** fails under the general maximal-shallow reading $\models^s$ (`tab:classic`,
row 2). -/
theorem intersection_not_valS [Nontrivial D] {X Y Z : SoVar} (x : FoVar)
    (hXY : X ≠ Y) (hZX : Z ≠ X) (hZY : Z ≠ Y) :
    ¬ ValS D (dpToShS (intersectionForm X Y Z x)) :=
  fun h ↦ intersection_not_valD x hXY hZX hZY ((faithfulSD _).mp h)

/-- Closed deep MSO formula for monadic **union** (`MSOinHOL_experiments_classic.thy`):
$\forall^d_2 X.\,\forall^d_2 Y.\,\exists^d_2 Z.\,\forall^d x.\,(Z^d(x) \leftrightarrow^d
(X^d(x) \vee^d Y^d(x)))$. -/
def unionForm (X : SoVar := 0) (Y : SoVar := 1) (Z : SoVar := 2) (x : FoVar := 0) : Formula :=
  Formula.allD2 X (Formula.allD2 Y
    (.exD2 Z (Formula.allD x (Formula.iffD (.prdD Z x) (Formula.orD (.prdD X x) (.prdD Y x))))))

/-- Native minimal-shallow closed **union** formula. -/
def unionMinS (gg : FoAssign D) (GG : SoAssign D) : Prop :=
  allM2 (fun X ↦ allM2 (fun Y ↦ exM2 (fun Z ↦ allM (fun x ↦
    iffM (prdM gg GG Z x) (orM (prdM gg GG X x) (prdM gg GG Y x))))))

/-- Normal-form translation identity for **union**. -/
theorem union_m_DpToSh (II : Interp D) (gg : FoAssign D) (GG : SoAssign D)
    {X Y Z : SoVar} (x : FoVar) (hXY : X ≠ Y) (hZX : Z ≠ X) (hZY : Z ≠ Y) :
    dpToShM II gg GG (unionForm X Y Z x) = unionMinS gg GG := by
  apply propext
  rw [faithfulMDlem]
  simp only [unionForm, unionMinS, relativeTruthD_allD2, relativeTruthD_exD2, relativeTruthD_allD,
    relativeTruthD_iffD, relativeTruthD_prdD, relativeTruthD_orD, allM2_iff, exM2_iff, allM_iff,
    iffM_iff, prdM_iff, orM_iff, rangePred_apply]
  constructor
  · intro h X' Y'
    rcases h (GG X') ⟨X', rfl⟩ (GG Y') ⟨Y', rfl⟩ with ⟨T, ⟨Z', rfl⟩, hT⟩
    refine ⟨Z', fun x' ↦ ?_⟩
    have hx' := hT (gg x') ⟨x', rfl⟩
    simpa [soUpdate_of_ne _ _ hXY, soUpdate_of_ne _ _ hZX.symm, soUpdate_of_ne _ _ hZY.symm,
      foUpdate_same] using hx'
  · rintro h _ ⟨X', rfl⟩ _ ⟨Y', rfl⟩
    rcases h X' Y' with ⟨Z', hZ'⟩
    refine ⟨GG Z', ⟨Z', rfl⟩, ?_⟩
    rintro _ ⟨x', rfl⟩
    simpa [soUpdate_of_ne _ _ hXY, soUpdate_of_ne _ _ hZX.symm, soUpdate_of_ne _ _ hZY.symm,
      foUpdate_same] using hZ' x'

/-- Closed **union** holds under $\models^{d'}$ (`union_d` in `MSOinHOL_experiments_classic.thy`).
-/
theorem union_d' {X Y Z : SoVar} (x : FoVar) (hZX : Z ≠ X) (hZY : Z ≠ Y) :
    ValD' D (unionForm X Y Z x) := by
  intro I g G
  simp only [unionForm, relativeTruthD_allD2, univPred_apply, forall_const]
  intro S₁ S₂
  exact comprehension_schema Z x (by simp [hZX, hZY]) I g (soUpdate (soUpdate G X S₁) Y S₂)

/-- Closed **union** holds under $\models^{s'}$. -/
theorem union_s' {X Y Z : SoVar} (x : FoVar) (hZX : Z ≠ X) (hZY : Z ≠ Y) :
    ValS' D (dpToShS (unionForm X Y Z x)) :=
  (faithfulSD' _).mpr (union_d' x hZX hZY)

/-- **Union** holds in the native minimal-shallow embedding on every elementary interpretation. -/
theorem union_m_valid {II : Interp D} {gg : FoAssign D} {GG : SoAssign D}
    (hes : ElementarySubstructure II (RangePred gg) (RangePred GG) II UnivPred UnivPred) :
    ValM (unionMinS gg GG) := by
  rw [← union_m_DpToSh II gg GG 0
    (by decide : (0 : SoVar) ≠ 1) (by decide : (2 : SoVar) ≠ 0) (by decide : (2 : SoVar) ≠ 1)]
  exact validM_if_validD' hes
    (union_d' 0 (by decide : (2 : SoVar) ≠ 0) (by decide : (2 : SoVar) ≠ 1))

/-- **Union** fails in the native minimal-shallow embedding $\models^m$ over any nontrivial domain
$D$ (`tab:classic`, row 3). -/
theorem union_m_not_valid [Nontrivial D] :
    ¬ (∀ (gg : FoAssign D) (GG : SoAssign D), ValM (unionMinS gg GG)) := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne D
  let gg : FoAssign D := fun n ↦ if n = 0 then a else b
  let GG : SoAssign D := fun Y d ↦ if Y = 0 then d = a else d = b
  have hsat := h gg GG
  simp only [valM_iff, unionMinS, allM2_iff, exM2_iff, allM_iff, iffM_iff, prdM_iff,
    orM_iff] at hsat
  rcases hsat 0 1 with ⟨Z, hZ⟩
  by_cases hZ0 : Z = 0
  · have hb := hZ 1
    simp [gg, GG, hZ0, hab.symm] at hb
  · have ha := hZ 0
    simp [gg, GG, hZ0, hab] at ha

/-- **Union** fails under $\models^d$ (`tab:classic`, row 3). -/
theorem union_not_valD [Nontrivial D] {X Y Z : SoVar} (x : FoVar)
    (hXY : X ≠ Y) (hZX : Z ≠ X) (hZY : Z ≠ Y) :
    ¬ ValD D (unionForm X Y Z x) := by
  intro h
  apply union_m_not_valid (D := D)
  intro gg GG
  have hm := (faithful_to_Henkin (unionForm X Y Z x)).mpr h (fun _ _ _ ↦ False) gg GG
  rwa [union_m_DpToSh _ gg GG x hXY hZX hZY] at hm

/-- **Union** fails under $\models^s$ (`tab:classic`, row 3). -/
theorem union_not_valS [Nontrivial D] {X Y Z : SoVar} (x : FoVar)
    (hXY : X ≠ Y) (hZX : Z ≠ X) (hZY : Z ≠ Y) :
    ¬ ValS D (dpToShS (unionForm X Y Z x)) :=
  fun h ↦ union_not_valD x hXY hZX hZY ((faithfulSD _).mp h)

/-! ## 3. Monadic graph operations: Separation, $P$-image, $P$-preimage (Table 1 rows 4--6) -/

/-- Closed deep MSO formula for monadic **separation** (`MSOinHOL_experiments_classic.thy`):
$\forall^d_2 X.\,\exists^d_2 Z.\,\forall^d x.\,(Z^d(x) \leftrightarrow^d (X^d(x) \wedge^d
P^d(x, x)))$. -/
def separationForm (P : RelSym := 0) (X : SoVar := 0) (Z : SoVar := 1) (x : FoVar := 0) :
    Formula :=
  Formula.allD2 X (.exD2 Z (Formula.allD x
    (Formula.iffD (.prdD Z x) (.andD (.prdD X x) (.atmD P x x)))))

/-- Native minimal-shallow closed **separation** formula. -/
def separationMinS (II : Interp D) (gg : FoAssign D) (GG : SoAssign D) (P : RelSym := 0) : Prop :=
  allM2 (fun X ↦ exM2 (fun Z ↦ allM (fun x ↦
    iffM (prdM gg GG Z x) (andM (prdM gg GG X x) (atmM II gg P x x)))))

/-- Normal-form translation identity for **separation**. -/
theorem separation_m_DpToSh (II : Interp D) (gg : FoAssign D) (GG : SoAssign D)
    (P : RelSym) {X Z : SoVar} (x : FoVar) (hXZ : X ≠ Z) :
    dpToShM II gg GG (separationForm P X Z x) = separationMinS II gg GG P := by
  apply propext
  rw [faithfulMDlem]
  simp only [separationForm, separationMinS, relativeTruthD_allD2, relativeTruthD_exD2,
    relativeTruthD_allD, relativeTruthD_iffD, relativeTruthD_prdD, relativeTruthD_andD,
    relativeTruthD_atmD, allM2_iff, exM2_iff, allM_iff, iffM_iff, prdM_iff, andM_iff, atmM_iff,
    rangePred_apply]
  constructor
  · intro h X'
    rcases h (GG X') ⟨X', rfl⟩ with ⟨T, ⟨Z', rfl⟩, hT⟩
    refine ⟨Z', fun x' ↦ ?_⟩
    have hx' := hT (gg x') ⟨x', rfl⟩
    simpa [soUpdate_of_ne _ _ hXZ, foUpdate_same] using hx'
  · rintro h _ ⟨X', rfl⟩
    rcases h X' with ⟨Z', hZ'⟩
    refine ⟨GG Z', ⟨Z', rfl⟩, ?_⟩
    rintro _ ⟨x', rfl⟩
    simpa [soUpdate_of_ne _ _ hXZ, foUpdate_same] using hZ' x'

/-- Closed **separation** holds under $\models^{d'}$ (`separation_d` in
`MSOinHOL_experiments_classic.thy`). -/
theorem separation_d' (P : RelSym) {X Z : SoVar} (x : FoVar) (hXZ : X ≠ Z) :
    ValD' D (separationForm P X Z x) := by
  intro I g G
  simp only [separationForm, relativeTruthD_allD2, univPred_apply, forall_const]
  intro S
  exact comprehension_schema Z x (by simp [hXZ.symm]) I g (soUpdate G X S)

/-- Closed **separation** holds under $\models^{s'}$. -/
theorem separation_s' (P : RelSym) {X Z : SoVar} (x : FoVar) (hXZ : X ≠ Z) :
    ValS' D (dpToShS (separationForm P X Z x)) :=
  (faithfulSD' _).mpr (separation_d' P x hXZ)

/-- **Separation** holds in the native minimal-shallow embedding on every elementary
interpretation. -/
theorem separation_m_valid {II : Interp D} {gg : FoAssign D} {GG : SoAssign D}
    (hes : ElementarySubstructure II (RangePred gg) (RangePred GG) II UnivPred UnivPred)
    (P : RelSym := 0) :
    ValM (separationMinS II gg GG P) := by
  rw [← separation_m_DpToSh II gg GG P 0 (by decide : (0 : SoVar) ≠ 1)]
  exact validM_if_validD' hes (separation_d' P 0 (by decide : (0 : SoVar) ≠ 1))

/-- **Separation** fails in the native minimal-shallow embedding $\models^m$ over any nonempty
domain $D$ (`tab:classic`, row 4). -/
theorem separation_m_not_valid [Nonempty D] (P : RelSym := 0) :
    ¬ (∀ (II : Interp D) (gg : FoAssign D) (GG : SoAssign D),
        ValM (separationMinS II gg GG P)) := by
  intro h
  let d₀ : D := Classical.arbitrary D
  have hsat := h (fun _ _ _ ↦ False) (fun _ ↦ d₀) (fun _ _ ↦ True)
  simp only [valM_iff, separationMinS, allM2_iff, exM2_iff, allM_iff, iffM_iff, prdM_iff,
    andM_iff, atmM_iff] at hsat
  rcases hsat 0 with ⟨Z, hZ⟩
  exact ((hZ 0).mp trivial).2

/-- **Separation** fails under $\models^d$ (`tab:classic`, row 4). -/
theorem separation_not_valD [Nonempty D] (P : RelSym) {X Z : SoVar} (x : FoVar) (hXZ : X ≠ Z) :
    ¬ ValD D (separationForm P X Z x) := by
  intro h
  apply separation_m_not_valid (D := D) P
  intro II gg GG
  have hm := (faithful_to_Henkin (separationForm P X Z x)).mpr h II gg GG
  rwa [separation_m_DpToSh II gg GG P x hXZ] at hm

/-- **Separation** fails under $\models^s$ (`tab:classic`, row 4). -/
theorem separation_not_valS [Nonempty D] (P : RelSym) {X Z : SoVar} (x : FoVar) (hXZ : X ≠ Z) :
    ¬ ValS D (dpToShS (separationForm P X Z x)) :=
  fun h ↦ separation_not_valD P x hXZ ((faithfulSD _).mp h)

/-- Closed deep MSO formula for monadic **$P$-image** (`MSOinHOL_experiments_classic.thy`):
$\forall^d_2 X.\,\exists^d_2 Y.\,\forall^d x.\,(Y^d(x) \leftrightarrow^d \exists^d y.\,(X^d(y)
\wedge^d P^d(y, x)))$. -/
def imageForm (P : RelSym := 0) (X : SoVar := 0) (Y : SoVar := 1)
    (x : FoVar := 0) (y : FoVar := 1) : Formula :=
  Formula.allD2 X (.exD2 Y (Formula.allD x
    (Formula.iffD (.prdD Y x) (.exD y (.andD (.prdD X y) (.atmD P y x))))))

/-- Native minimal-shallow closed **$P$-image** formula. -/
def imageMinS (II : Interp D) (gg : FoAssign D) (GG : SoAssign D) (P : RelSym := 0) : Prop :=
  allM2 (fun X ↦ exM2 (fun Y ↦ allM (fun x ↦
    iffM (prdM gg GG Y x) (exM (fun y ↦ andM (prdM gg GG X y) (atmM II gg P y x))))))

/-- Normal-form translation identity for **$P$-image**. -/
theorem image_m_DpToSh (II : Interp D) (gg : FoAssign D) (GG : SoAssign D)
    (P : RelSym) {X Y : SoVar} {x y : FoVar} (hXY : X ≠ Y) (hxy : x ≠ y) :
    dpToShM II gg GG (imageForm P X Y x y) = imageMinS II gg GG P := by
  apply propext
  rw [faithfulMDlem]
  simp only [imageForm, imageMinS, relativeTruthD_allD2, relativeTruthD_exD2, relativeTruthD_allD,
    relativeTruthD_iffD, relativeTruthD_prdD, relativeTruthD_exD, relativeTruthD_andD,
    relativeTruthD_atmD, allM2_iff, exM2_iff, allM_iff, iffM_iff, prdM_iff, exM_iff, andM_iff,
    atmM_iff, rangePred_apply]
  constructor
  · intro h X'
    rcases h (GG X') ⟨X', rfl⟩ with ⟨T, ⟨Y', rfl⟩, hT⟩
    refine ⟨Y', fun x' ↦ ?_⟩
    have hx' := hT (gg x') ⟨x', rfl⟩
    simp only [soUpdate_same, soUpdate_of_ne _ _ hXY, foUpdate_same,
      foUpdate_of_ne _ _ hxy] at hx'
    rw [hx']
    exact ⟨fun ⟨_, ⟨y', rfl⟩, hp⟩ ↦ ⟨y', hp⟩, fun ⟨y', hp⟩ ↦ ⟨gg y', ⟨y', rfl⟩, hp⟩⟩
  · rintro h _ ⟨X', rfl⟩
    rcases h X' with ⟨Y', hY'⟩
    refine ⟨GG Y', ⟨Y', rfl⟩, ?_⟩
    rintro _ ⟨x', rfl⟩
    simp only [soUpdate_same, soUpdate_of_ne _ _ hXY, foUpdate_same, foUpdate_of_ne _ _ hxy]
    rw [hY' x']
    exact ⟨fun ⟨y', hp⟩ ↦ ⟨gg y', ⟨y', rfl⟩, hp⟩, fun ⟨_, ⟨y', rfl⟩, hp⟩ ↦ ⟨y', hp⟩⟩

/-- Closed **$P$-image** holds under $\models^{d'}$ (`image_d` in
`MSOinHOL_experiments_classic.thy`). -/
theorem image_d' (P : RelSym) {X Y : SoVar} (x y : FoVar) (hXY : X ≠ Y) :
    ValD' D (imageForm P X Y x y) := by
  intro I g G
  simp only [imageForm, relativeTruthD_allD2, univPred_apply, forall_const]
  intro S
  exact comprehension_schema Y x (by simp [hXY.symm]) I g (soUpdate G X S)

/-- Closed **$P$-image** holds under $\models^{s'}$. -/
theorem image_s' (P : RelSym) {X Y : SoVar} (x y : FoVar) (hXY : X ≠ Y) :
    ValS' D (dpToShS (imageForm P X Y x y)) :=
  (faithfulSD' _).mpr (image_d' P x y hXY)

/-- **$P$-image** holds in the native minimal-shallow embedding on every elementary
interpretation. -/
theorem image_m_valid {II : Interp D} {gg : FoAssign D} {GG : SoAssign D}
    (hes : ElementarySubstructure II (RangePred gg) (RangePred GG) II UnivPred UnivPred)
    (P : RelSym := 0) :
    ValM (imageMinS II gg GG P) := by
  rw [← image_m_DpToSh II gg GG P (by decide : (0 : SoVar) ≠ 1) (by decide : (0 : FoVar) ≠ 1)]
  exact validM_if_validD' hes (image_d' P 0 1 (by decide : (0 : SoVar) ≠ 1))

/-- **$P$-image** fails in the native minimal-shallow embedding $\models^m$ over any nonempty
domain $D$ (`tab:classic`, row 5). -/
theorem image_m_not_valid [Nonempty D] (P : RelSym := 0) :
    ¬ (∀ (II : Interp D) (gg : FoAssign D) (GG : SoAssign D),
        ValM (imageMinS II gg GG P)) := by
  intro h
  let d₀ : D := Classical.arbitrary D
  have hsat := h (fun _ _ _ ↦ False) (fun _ ↦ d₀) (fun _ _ ↦ True)
  simp only [valM_iff, imageMinS, allM2_iff, exM2_iff, allM_iff, iffM_iff, prdM_iff, exM_iff,
    andM_iff, atmM_iff] at hsat
  rcases hsat 0 with ⟨Y, hY⟩
  rcases (hY 0).mp trivial with ⟨_, _, hfalse⟩
  exact hfalse

/-- **$P$-image** fails under $\models^d$ (`tab:classic`, row 5). -/
theorem image_not_valD [Nonempty D] (P : RelSym) {X Y : SoVar} {x y : FoVar}
    (hXY : X ≠ Y) (hxy : x ≠ y) :
    ¬ ValD D (imageForm P X Y x y) := by
  intro h
  apply image_m_not_valid (D := D) P
  intro II gg GG
  have hm := (faithful_to_Henkin (imageForm P X Y x y)).mpr h II gg GG
  rwa [image_m_DpToSh II gg GG P hXY hxy] at hm

/-- **$P$-image** fails under $\models^s$ (`tab:classic`, row 5). -/
theorem image_not_valS [Nonempty D] (P : RelSym) {X Y : SoVar} {x y : FoVar}
    (hXY : X ≠ Y) (hxy : x ≠ y) :
    ¬ ValS D (dpToShS (imageForm P X Y x y)) :=
  fun h ↦ image_not_valD P hXY hxy ((faithfulSD _).mp h)

/-- Closed deep MSO formula for monadic **$P$-preimage** (`MSOinHOL_experiments_classic.thy`):
$\forall^d_2 X.\,\exists^d_2 Y.\,\forall^d x.\,(Y^d(x) \leftrightarrow^d \exists^d y.\,(P^d(x, y)
\wedge^d X^d(y)))$. -/
def preimageForm (P : RelSym := 0) (X : SoVar := 0) (Y : SoVar := 1)
    (x : FoVar := 0) (y : FoVar := 1) : Formula :=
  Formula.allD2 X (.exD2 Y (Formula.allD x
    (Formula.iffD (.prdD Y x) (.exD y (.andD (.atmD P x y) (.prdD X y))))))

/-- Native minimal-shallow closed **$P$-preimage** formula. -/
def preimageMinS (II : Interp D) (gg : FoAssign D) (GG : SoAssign D) (P : RelSym := 0) : Prop :=
  allM2 (fun X ↦ exM2 (fun Y ↦ allM (fun x ↦
    iffM (prdM gg GG Y x) (exM (fun y ↦ andM (atmM II gg P x y) (prdM gg GG X y))))))

/-- Normal-form translation identity for **$P$-preimage**. -/
theorem preimage_m_DpToSh (II : Interp D) (gg : FoAssign D) (GG : SoAssign D)
    (P : RelSym) {X Y : SoVar} {x y : FoVar} (hXY : X ≠ Y) (hxy : x ≠ y) :
    dpToShM II gg GG (preimageForm P X Y x y) = preimageMinS II gg GG P := by
  apply propext
  rw [faithfulMDlem]
  simp only [preimageForm, preimageMinS, relativeTruthD_allD2, relativeTruthD_exD2,
    relativeTruthD_allD, relativeTruthD_iffD, relativeTruthD_prdD, relativeTruthD_exD,
    relativeTruthD_andD, relativeTruthD_atmD, allM2_iff, exM2_iff, allM_iff, iffM_iff, prdM_iff,
    exM_iff, andM_iff, atmM_iff, rangePred_apply]
  constructor
  · intro h X'
    rcases h (GG X') ⟨X', rfl⟩ with ⟨T, ⟨Y', rfl⟩, hT⟩
    refine ⟨Y', fun x' ↦ ?_⟩
    have hx' := hT (gg x') ⟨x', rfl⟩
    simp only [soUpdate_same, soUpdate_of_ne _ _ hXY, foUpdate_same,
      foUpdate_of_ne _ _ hxy] at hx'
    rw [hx']
    exact ⟨fun ⟨_, ⟨y', rfl⟩, hp⟩ ↦ ⟨y', hp⟩, fun ⟨y', hp⟩ ↦ ⟨gg y', ⟨y', rfl⟩, hp⟩⟩
  · rintro h _ ⟨X', rfl⟩
    rcases h X' with ⟨Y', hY'⟩
    refine ⟨GG Y', ⟨Y', rfl⟩, ?_⟩
    rintro _ ⟨x', rfl⟩
    simp only [soUpdate_same, soUpdate_of_ne _ _ hXY, foUpdate_same, foUpdate_of_ne _ _ hxy]
    rw [hY' x']
    exact ⟨fun ⟨y', hp⟩ ↦ ⟨gg y', ⟨y', rfl⟩, hp⟩, fun ⟨_, ⟨y', rfl⟩, hp⟩ ↦ ⟨y', hp⟩⟩

/-- Closed **$P$-preimage** holds under $\models^{d'}$ (`preimage_d` in
`MSOinHOL_experiments_classic.thy`). -/
theorem preimage_d' (P : RelSym) {X Y : SoVar} (x y : FoVar) (hXY : X ≠ Y) :
    ValD' D (preimageForm P X Y x y) := by
  intro I g G
  simp only [preimageForm, relativeTruthD_allD2, univPred_apply, forall_const]
  intro S
  exact comprehension_schema Y x (by simp [hXY.symm]) I g (soUpdate G X S)

/-- Closed **$P$-preimage** holds under $\models^{s'}$. -/
theorem preimage_s' (P : RelSym) {X Y : SoVar} (x y : FoVar) (hXY : X ≠ Y) :
    ValS' D (dpToShS (preimageForm P X Y x y)) :=
  (faithfulSD' _).mpr (preimage_d' P x y hXY)

/-- **$P$-preimage** holds in the native minimal-shallow embedding on every elementary
interpretation. -/
theorem preimage_m_valid {II : Interp D} {gg : FoAssign D} {GG : SoAssign D}
    (hes : ElementarySubstructure II (RangePred gg) (RangePred GG) II UnivPred UnivPred)
    (P : RelSym := 0) :
    ValM (preimageMinS II gg GG P) := by
  rw [← preimage_m_DpToSh II gg GG P (by decide : (0 : SoVar) ≠ 1) (by decide : (0 : FoVar) ≠ 1)]
  exact validM_if_validD' hes (preimage_d' P 0 1 (by decide : (0 : SoVar) ≠ 1))

/-- **$P$-preimage** fails in the native minimal-shallow embedding $\models^m$ over any nonempty
domain $D$ (`tab:classic`, row 6). -/
theorem preimage_m_not_valid [Nonempty D] (P : RelSym := 0) :
    ¬ (∀ (II : Interp D) (gg : FoAssign D) (GG : SoAssign D),
        ValM (preimageMinS II gg GG P)) := by
  intro h
  let d₀ : D := Classical.arbitrary D
  have hsat := h (fun _ _ _ ↦ False) (fun _ ↦ d₀) (fun _ _ ↦ True)
  simp only [valM_iff, preimageMinS, allM2_iff, exM2_iff, allM_iff, iffM_iff, prdM_iff, exM_iff,
    andM_iff, atmM_iff] at hsat
  rcases hsat 0 with ⟨Y, hY⟩
  rcases (hY 0).mp trivial with ⟨_, hfalse, _⟩
  exact hfalse

/-- **$P$-preimage** fails under $\models^d$ (`tab:classic`, row 6). -/
theorem preimage_not_valD [Nonempty D] (P : RelSym) {X Y : SoVar} {x y : FoVar}
    (hXY : X ≠ Y) (hxy : x ≠ y) :
    ¬ ValD D (preimageForm P X Y x y) := by
  intro h
  apply preimage_m_not_valid (D := D) P
  intro II gg GG
  have hm := (faithful_to_Henkin (preimageForm P X Y x y)).mpr h II gg GG
  rwa [preimage_m_DpToSh II gg GG P hXY hxy] at hm

/-- **$P$-preimage** fails under $\models^s$ (`tab:classic`, row 6). -/
theorem preimage_not_valS [Nonempty D] (P : RelSym) {X Y : SoVar} {x y : FoVar}
    (hXY : X ≠ Y) (hxy : x ≠ y) :
    ¬ ValS D (dpToShS (preimageForm P X Y x y)) :=
  fun h ↦ preimage_not_valD P hXY hxy ((faithfulSD _).mp h)

/-! ## 4. Reachability, reflexive reachability, and $2$-colorability (Table 1 rows 7--9) -/

/-- Deep MSO formula for **reachability** $x \rightsquigarrow y$ in the curried implication form
of `MSOinHOL_experiments_classic.thy`:
\[
  \forall^d_2 Z.\,\bigl((Z^d(x) \wedge^d \forall^d u.\,(Z^d(u) \supset^d
  \forall^d v.\,(P^d(u, v) \supset^d Z^d(v)))) \supset^d Z^d(y)\bigr).
\] -/
def reachabilityForm (P : RelSym := 0) (Z : SoVar := 0)
    (x : FoVar := 0) (y : FoVar := 1) (u : FoVar := 2) (v : FoVar := 3) : Formula :=
  Formula.allD2 Z
    (Formula.impD
      (.andD (.prdD Z x)
        (Formula.allD u (Formula.impD (.prdD Z u)
          (Formula.allD v (Formula.impD (.atmD P u v) (.prdD Z v))))))
      (.prdD Z y))

/-- Native minimal-shallow formula for **reachability** $x \rightsquigarrow y$
(`MSOinHOL_experiments_classic.thy`). -/
def reachabilityMinS (II : Interp D) (gg : FoAssign D) (GG : SoAssign D)
    (P : RelSym := 0) (x : FoVar := 0) (y : FoVar := 1) : Prop :=
  allM2 (fun Z ↦
    impM
      (andM (prdM gg GG Z x)
        (allM (fun u ↦ impM (prdM gg GG Z u)
          (allM (fun v ↦ impM (atmM II gg P u v) (prdM gg GG Z v))))))
      (prdM gg GG Z y))

/-- Normal-form translation identity for **reachability**. -/
theorem reachability_m_DpToSh (II : Interp D) (gg : FoAssign D) (GG : SoAssign D)
    (P : RelSym) (Z : SoVar) (x y : FoVar) {u v : FoVar} (huv : u ≠ v) :
    dpToShM II gg GG (reachabilityForm P Z x y u v) = reachabilityMinS II gg GG P x y := by
  apply propext
  rw [faithfulMDlem]
  simp only [reachabilityForm, reachabilityMinS, relativeTruthD_allD2, relativeTruthD_impD,
    relativeTruthD_andD, relativeTruthD_prdD, relativeTruthD_allD, relativeTruthD_atmD, allM2_iff,
    impM_iff, andM_iff, prdM_iff, allM_iff, atmM_iff, rangePred_apply, soUpdate_same,
    foUpdate_same, foUpdate_of_ne _ _ huv]
  constructor
  · intro h Z' ⟨hx, hstep⟩
    refine h (GG Z') ⟨Z', rfl⟩ ⟨hx, ?_⟩
    rintro _ ⟨u', rfl⟩ hu _ ⟨v', rfl⟩ huv_rel
    exact hstep u' hu v' huv_rel
  · rintro h _ ⟨Z', rfl⟩ ⟨hx, hstep⟩
    refine h Z' ⟨hx, fun u' hu v' huv_rel ↦ ?_⟩
    exact hstep (gg u') ⟨u', rfl⟩ hu (gg v') ⟨v', rfl⟩ huv_rel

/-- **Reachability** $x \rightsquigarrow y$ is invalid under $\models^{d'}$
(`reachability_not_valid_d` in `MSOinHOL_experiments_classic.thy`, `tab:classic` row 7). -/
theorem reachability_not_valid_d' [Nontrivial D] (P : RelSym) (Z : SoVar)
    {x y : FoVar} (u v : FoVar) (hxy : x ≠ y) :
    ¬ ValD' D (reachabilityForm P Z x y u v) := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne D
  let I : Interp D := fun _ _ _ ↦ False
  let g : FoAssign D := fun w ↦ if w = x then a else b
  let G : SoAssign D := fun _ _ ↦ False
  have hsat := h I g G
  simp only [reachabilityForm, relativeTruthD_allD2, relativeTruthD_impD, relativeTruthD_andD,
    relativeTruthD_prdD, relativeTruthD_allD, relativeTruthD_atmD, univPred_apply,
    forall_const] at hsat
  have hZ := hsat (fun d ↦ d = a)
  simp [g, I, hxy.symm, hab.symm] at hZ

/-- **Reachability** $x \rightsquigarrow y$ is invalid under $\models^d$ (`tab:classic`, row 7). -/
theorem reachability_not_valid_d [Nontrivial D] (P : RelSym) (Z : SoVar)
    {x y : FoVar} (u v : FoVar) (hxy : x ≠ y) :
    ¬ ValD D (reachabilityForm P Z x y u v) :=
  fun h ↦ reachability_not_valid_d' P Z u v hxy (valD_imp_valD' h)

/-- **Reachability** $x \rightsquigarrow y$ is invalid under $\models^{s'}$ (`tab:classic`, row 7).
-/
theorem reachability_not_valid_s' [Nontrivial D] (P : RelSym) (Z : SoVar)
    {x y : FoVar} (u v : FoVar) (hxy : x ≠ y) :
    ¬ ValS' D (dpToShS (reachabilityForm P Z x y u v)) :=
  fun h ↦ reachability_not_valid_d' P Z u v hxy ((faithfulSD' _).mp h)

/-- **Reachability** $x \rightsquigarrow y$ is invalid under $\models^s$ (`tab:classic`, row 7). -/
theorem reachability_not_valid_s [Nontrivial D] (P : RelSym) (Z : SoVar)
    {x y : FoVar} (u v : FoVar) (hxy : x ≠ y) :
    ¬ ValS D (dpToShS (reachabilityForm P Z x y u v)) :=
  fun h ↦ reachability_not_valid_d P Z u v hxy ((faithfulSD _).mp h)

/-- **Reachability** $x \rightsquigarrow y$ is invalid in the native minimal-shallow embedding
$\models^m$ (`reachability_not_valid_m` in `MSOinHOL_experiments_classic.thy`, `tab:classic`
row 7). -/
theorem reachability_not_valid_m [Nontrivial D] (P : RelSym := 0)
    {x y : FoVar} (hxy : x ≠ y) :
    ¬ (∀ (II : Interp D) (gg : FoAssign D) (GG : SoAssign D),
        ValM (reachabilityMinS II gg GG P x y)) := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne D
  let II : Interp D := fun _ _ _ ↦ False
  let gg : FoAssign D := fun w ↦ if w = x then a else b
  let GG : SoAssign D := fun _ d ↦ d = a
  have hsat := h II gg GG
  simp only [valM_iff, reachabilityMinS, allM2_iff, impM_iff, andM_iff, prdM_iff, allM_iff,
    atmM_iff] at hsat
  have hZ := hsat 0
  simp [II, gg, GG, hxy.symm, hab.symm] at hZ

/-- **Reflexive reachability** $x \rightsquigarrow x$ holds under $\models^d$
(`reachability_reflexive_d` in `MSOinHOL_experiments_classic.thy`, `tab:classic` row 8). -/
theorem reachability_reflexive_d (P : RelSym) (Z : SoVar) (x u v : FoVar) :
    ValD D (reachabilityForm P Z x x u v) := by
  intro I domD domE g G _ _
  simp only [reachabilityForm, relativeTruthD_allD2, relativeTruthD_impD, relativeTruthD_andD,
    relativeTruthD_prdD]
  intro _ _ h
  exact h.1

/-- **Reflexive reachability** $x \rightsquigarrow x$ holds under $\models^{d'}$ (`tab:classic`,
row 8). -/
theorem reachability_reflexive_d' (P : RelSym) (Z : SoVar) (x u v : FoVar) :
    ValD' D (reachabilityForm P Z x x u v) :=
  valD_imp_valD' (reachability_reflexive_d P Z x u v)

/-- **Reflexive reachability** $x \rightsquigarrow x$ holds under $\models^s$ (`tab:classic`,
row 8). -/
theorem reachability_reflexive_s (P : RelSym) (Z : SoVar) (x u v : FoVar) :
    ValS D (dpToShS (reachabilityForm P Z x x u v)) :=
  (faithfulSD _).mpr (reachability_reflexive_d P Z x u v)

/-- **Reflexive reachability** $x \rightsquigarrow x$ holds under $\models^{s'}$ (`tab:classic`,
row 8). -/
theorem reachability_reflexive_s' (P : RelSym) (Z : SoVar) (x u v : FoVar) :
    ValS' D (dpToShS (reachabilityForm P Z x x u v)) :=
  (faithfulSD' _).mpr (reachability_reflexive_d' P Z x u v)

/-- **Reflexive reachability** $x \rightsquigarrow x$ holds in the native minimal-shallow embedding
$\models^m$ (`reachability_reflexive_m` in `MSOinHOL_experiments_classic.thy`, `tab:classic`
row 8). -/
theorem reachability_reflexive_m (II : Interp D) (gg : FoAssign D) (GG : SoAssign D)
    (P : RelSym := 0) (x : FoVar := 0) :
    ValM (reachabilityMinS II gg GG P x x) := by
  simp only [valM_iff, reachabilityMinS, allM2_iff, impM_iff, andM_iff, prdM_iff]
  intro _ h
  exact h.1

/-- Deep MSO formula for **$2$-colorability** (`MSOinHOL_experiments_classic.thy`):
\[
  \exists^d_2 Z.\,\forall^d x\,\forall^d y.\,\bigl(P^d(x, y) \supset^d
  (Z^d(x) \leftrightarrow^d \neg^d Z^d(y))\bigr).
\] -/
def twoColorabilityForm (P : RelSym := 0) (Z : SoVar := 0)
    (x : FoVar := 0) (y : FoVar := 1) : Formula :=
  .exD2 Z (Formula.allD x (Formula.allD y
    (Formula.impD (.atmD P x y) (Formula.iffD (.prdD Z x) (.negD (.prdD Z y))))))

/-- Native minimal-shallow formula for **$2$-colorability** (`MSOinHOL_experiments_classic.thy`).
-/
def twoColorabilityMinS (II : Interp D) (gg : FoAssign D) (GG : SoAssign D) (P : RelSym := 0) :
    Prop :=
  exM2 (fun Z ↦ allM (fun x ↦ allM (fun y ↦
    impM (atmM II gg P x y) (iffM (prdM gg GG Z x) (negM (prdM gg GG Z y))))))

/-- Normal-form translation identity for **$2$-colorability**. -/
theorem twoColorability_m_DpToSh (II : Interp D) (gg : FoAssign D) (GG : SoAssign D)
    (P : RelSym) (Z : SoVar) {x y : FoVar} (hxy : x ≠ y) :
    dpToShM II gg GG (twoColorabilityForm P Z x y) = twoColorabilityMinS II gg GG P := by
  apply propext
  rw [faithfulMDlem]
  simp only [twoColorabilityForm, twoColorabilityMinS, relativeTruthD_exD2, relativeTruthD_allD,
    relativeTruthD_impD, relativeTruthD_atmD, relativeTruthD_iffD, relativeTruthD_prdD,
    relativeTruthD_negD, exM2_iff, allM_iff, impM_iff, atmM_iff, iffM_iff, prdM_iff, negM_iff,
    rangePred_apply, soUpdate_same, foUpdate_same, foUpdate_of_ne _ _ hxy]
  constructor
  · rintro ⟨T, ⟨Z', rfl⟩, hT⟩
    exact ⟨Z', fun x' y' hp ↦ hT (gg x') ⟨x', rfl⟩ (gg y') ⟨y', rfl⟩ hp⟩
  · rintro ⟨Z', hZ'⟩
    refine ⟨GG Z', ⟨Z', rfl⟩, ?_⟩
    rintro _ ⟨x', rfl⟩ _ ⟨y', rfl⟩ hp
    exact hZ' x' y' hp

/-- **$2$-colorability** is invalid under $\models^{d'}$ over any nonempty domain $D$
(`two_colorability_not_valid_d` in `MSOinHOL_experiments_classic.thy`, `tab:classic` row 9). -/
theorem two_colorability_not_valid_d' [Nonempty D] (P : RelSym) (Z : SoVar)
    {x y : FoVar} (hxy : x ≠ y) :
    ¬ ValD' D (twoColorabilityForm P Z x y) := by
  intro h
  let d₀ : D := Classical.arbitrary D
  let I : Interp D := fun _ _ _ ↦ True
  let g : FoAssign D := fun _ ↦ d₀
  let G : SoAssign D := fun _ _ ↦ False
  have hsat := h I g G
  simp only [twoColorabilityForm, relativeTruthD_exD2, relativeTruthD_allD, relativeTruthD_impD,
    relativeTruthD_atmD, relativeTruthD_iffD, relativeTruthD_prdD, relativeTruthD_negD,
    univPred_apply, true_and, forall_const] at hsat
  rcases hsat with ⟨S, hS⟩
  have hd₀ := hS d₀ d₀
  simp [foUpdate_of_ne _ _ hxy] at hd₀

/-- **$2$-colorability** is invalid under $\models^d$ (`tab:classic`, row 9). -/
theorem two_colorability_not_valid_d [Nonempty D] (P : RelSym) (Z : SoVar)
    {x y : FoVar} (hxy : x ≠ y) :
    ¬ ValD D (twoColorabilityForm P Z x y) :=
  fun h ↦ two_colorability_not_valid_d' P Z hxy (valD_imp_valD' h)

/-- **$2$-colorability** is invalid under $\models^{s'}$ (`tab:classic`, row 9). -/
theorem two_colorability_not_valid_s' [Nonempty D] (P : RelSym) (Z : SoVar)
    {x y : FoVar} (hxy : x ≠ y) :
    ¬ ValS' D (dpToShS (twoColorabilityForm P Z x y)) :=
  fun h ↦ two_colorability_not_valid_d' P Z hxy ((faithfulSD' _).mp h)

/-- **$2$-colorability** is invalid under $\models^s$ (`tab:classic`, row 9). -/
theorem two_colorability_not_valid_s [Nonempty D] (P : RelSym) (Z : SoVar)
    {x y : FoVar} (hxy : x ≠ y) :
    ¬ ValS D (dpToShS (twoColorabilityForm P Z x y)) :=
  fun h ↦ two_colorability_not_valid_d P Z hxy ((faithfulSD _).mp h)

/-- **$2$-colorability** is invalid in the native minimal-shallow embedding $\models^m$ over any
nonempty domain $D$ (`two_colorability_not_valid_m` in `MSOinHOL_experiments_classic.thy`,
`tab:classic` row 9). -/
theorem two_colorability_not_valid_m [Nonempty D] (P : RelSym := 0) :
    ¬ (∀ (II : Interp D) (gg : FoAssign D) (GG : SoAssign D),
        ValM (twoColorabilityMinS II gg GG P)) := by
  intro h
  let d₀ : D := Classical.arbitrary D
  have hsat := h (fun _ _ _ ↦ True) (fun _ ↦ d₀) (fun _ _ ↦ False)
  simp only [valM_iff, twoColorabilityMinS, exM2_iff, allM_iff, impM_iff, atmM_iff, iffM_iff,
    prdM_iff, negM_iff] at hsat
  rcases hsat with ⟨Z, hZ⟩
  exact (hZ 0 0 trivial).mpr not_false

end Papers.arxiv_2609_07345
end
