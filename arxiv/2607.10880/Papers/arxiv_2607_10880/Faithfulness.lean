module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Benzmüller, Daniel Kirchner,
   "First-Order Modal Logic in HOL: Deep and Shallow Embeddings with Automated Faithfulness
   (Extended Preprint)", arXiv:2607.10880 (v2), https://arxiv.org/abs/2607.10880. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10880.Shallow
public import Papers.arxiv_2607_10880.SubstructureTransfer

/-!
# Automated Faithfulness Between Deep and Shallow Embeddings of FML

Formalizes the syntactic translations and faithfulness theorems relating the deep, maximal-shallow,
and minimal-shallow embeddings (`MinFMLinHOL_faithfulness_locale.thy` and
`MinFMLinHOL_faithfulness.thy`, `arXiv:2607.10880v2`, §9):

- `dpToShS` ($\llbracket\cdot\rrbracket$) and `dpToShM` ($\llparenthesis\cdot\rrparenthesis$);
- deep ↔ maximal-shallow faithfulness (`faithfulSDlem`, `faithfulSD`);
- parametric deep ↔ minimal-shallow faithfulness (`faithfulMDlem`, `faithfulMD`, `faithfulMSlem`,
  `faithfulMS`) and elementary-substructure lifted versions (`faithfulMDlem_ES`, `faithfulMD_ES`,
  `faithfulMSlem_ES`, `faithfulMS_ES`);
- global faithfulness across all minimal-shallow interpretations (`faithfulMS_all`,
  `faithfulMS_all_ES`, `faithfulMS_all'`);
- universal-domain fixed-parameter elementary-substructure witnesses
  (`exists_univ_elementarySubstructure_surj`, `dd0Witness`, `ww0Witness`, `ww0Witness_nonempty`,
  `ddWitness`, `wwWitness`, `ddWitness_nonempty`, `wwWitness_nonempty`, `ddWitness_countable`,
  `wwWitness_countable`, `ggWitness`) and constants-level faithfulness theorems
  (`faithfulMD_univ_witness`, `faithfulMSlem_univ_witness`, `faithfulMS_univ_witness`).

## Source correspondence

- `MinFMLinHOL_faithfulness_locale.thy` (lines 4–68, Figure `fig:MinFMLinHOL_faithfulness_locale`):
  `dpToShS`, `dpToShM`, `faithfulSDlem`, `faithfulSD`, `faithfulMDlem`, `faithfulMD`,
  `faithfulMSlem`, `faithfulMS`, `faithfulMDlem_ES`, `faithfulMD_ES`, `faithfulMSlem_ES`,
  `faithfulMS_ES`, `faithfulMS_all`, `faithfulMS_all_ES`, `faithfulMS_all'`.
- `MinFMLinHOL_faithfulness.thy` (lines 5–46, Figure `fig:MinFMLinHOL_faithfulness`):
  `exists_univ_elementarySubstructure_surj`, `dd0Witness`, `ww0Witness`, `ddWitness`,
  `wwWitness`, `ggWitness`, `faithfulMD_univ_witness`, `faithfulMSlem_univ_witness`,
  `faithfulMS_univ_witness`.
-/

public section

namespace Papers.arxiv_2607_10880

universe u v r

open Formula MinS

section Translations

/-- Translation $\llbracket \varphi \rrbracket$ from deep FML formulas to maximal-shallow
formulas (`DpToShS`). -/
def dpToShS {Sig : Type r} {w : Type u} {D : Type v} : Formula Sig → MaxShallow Sig w D
  | .atm rel x y => atmS rel x y
  | .neg φ => negS (dpToShS φ)
  | .and φ ψ => andS (dpToShS φ) (dpToShS ψ)
  | .ex x φ => exS x (dpToShS φ)
  | .dia φ => diaS (dpToShS φ)

/-- Translation clause for atoms under `dpToShS`. -/
@[simp] theorem dpToShS_atm {Sig : Type r} {w : Type u} {D : Type v} (rel : Sig) (x y : ℕ) :
    (dpToShS (Formula.atm rel x y) : MaxShallow Sig w D) = atmS rel x y := by
  conv_lhs => unfold dpToShS

/-- Translation clause for negation under `dpToShS`. -/
@[simp] theorem dpToShS_neg {Sig : Type r} {w : Type u} {D : Type v} (φ : Formula Sig) :
    (dpToShS φ.neg : MaxShallow Sig w D) = negS (dpToShS φ) := by
  conv_lhs => unfold dpToShS

/-- Translation clause for conjunction under `dpToShS`. -/
@[simp] theorem dpToShS_and {Sig : Type r} {w : Type u} {D : Type v} (φ ψ : Formula Sig) :
    (dpToShS (φ.and ψ) : MaxShallow Sig w D) = andS (dpToShS φ) (dpToShS ψ) := by
  conv_lhs => unfold dpToShS

/-- Translation clause for existential quantification under `dpToShS`. -/
@[simp] theorem dpToShS_ex {Sig : Type r} {w : Type u} {D : Type v} (x : ℕ) (φ : Formula Sig) :
    (dpToShS (φ.ex x) : MaxShallow Sig w D) = exS x (dpToShS φ) := by
  conv_lhs => unfold dpToShS

/-- Translation clause for modal diamond under `dpToShS`. -/
@[simp] theorem dpToShS_dia {Sig : Type r} {w : Type u} {D : Type v} (φ : Formula Sig) :
    (dpToShS φ.dia : MaxShallow Sig w D) = diaS (dpToShS φ) := by
  conv_lhs => unfold dpToShS

/-- Translation $\llparenthesis \varphi \rrparenthesis$ from deep FML formulas to minimal-shallow
world predicates, bridging named existentials via safe substitution `renSubst` (`DpToShM`). -/
noncomputable def dpToShM {Sig : Type r} {w : Type u} {D : Type v} (RR : SetRel w w)
    (II : Sig → w → SetRel D D) (gg : ℕ → D) (WW : Set w) (φ : Formula Sig) : w → Prop :=
  match φ with
  | .atm rel x y => atmM II gg rel x y
  | .neg ψ => negM (dpToShM RR II gg WW ψ)
  | .and ψ χ => andM (dpToShM RR II gg WW ψ) (dpToShM RR II gg WW χ)
  | .ex x ψ => exM fun d ↦ dpToShM RR II gg WW (ψ.renSubst x d)
  | .dia ψ => diaM RR WW (dpToShM RR II gg WW ψ)
termination_by φ.size
decreasing_by
  all_goals simp [size_renSubst]
  all_goals omega

/-- Translation clause for atoms under `dpToShM`. -/
@[simp] theorem dpToShM_atm {Sig : Type r} {w : Type u} {D : Type v} (RR : SetRel w w)
    (II : Sig → w → SetRel D D) (gg : ℕ → D) (WW : Set w) (rel : Sig) (x y : ℕ) :
    dpToShM RR II gg WW (Formula.atm rel x y) = atmM II gg rel x y := by
  rw [dpToShM]

/-- Translation clause for negation under `dpToShM`. -/
@[simp] theorem dpToShM_neg {Sig : Type r} {w : Type u} {D : Type v} (RR : SetRel w w)
    (II : Sig → w → SetRel D D) (gg : ℕ → D) (WW : Set w) (φ : Formula Sig) :
    dpToShM RR II gg WW φ.neg = negM (dpToShM RR II gg WW φ) := by
  rw [dpToShM]

/-- Translation clause for conjunction under `dpToShM`. -/
@[simp] theorem dpToShM_and {Sig : Type r} {w : Type u} {D : Type v} (RR : SetRel w w)
    (II : Sig → w → SetRel D D) (gg : ℕ → D) (WW : Set w) (φ ψ : Formula Sig) :
    dpToShM RR II gg WW (φ.and ψ) =
      andM (dpToShM RR II gg WW φ) (dpToShM RR II gg WW ψ) := by
  rw [dpToShM]

/-- Translation clause for existential quantification under `dpToShM`. -/
@[simp] theorem dpToShM_ex {Sig : Type r} {w : Type u} {D : Type v} (RR : SetRel w w)
    (II : Sig → w → SetRel D D) (gg : ℕ → D) (WW : Set w) (x : ℕ) (φ : Formula Sig) :
    dpToShM RR II gg WW (φ.ex x) =
      exM fun d ↦ dpToShM RR II gg WW (φ.renSubst x d) := by
  rw [dpToShM]

/-- Translation clause for modal diamond under `dpToShM`. -/
@[simp] theorem dpToShM_dia {Sig : Type r} {w : Type u} {D : Type v} (RR : SetRel w w)
    (II : Sig → w → SetRel D D) (gg : ℕ → D) (WW : Set w) (φ : Formula Sig) :
    dpToShM RR II gg WW φ.dia = diaM RR WW (dpToShM RR II gg WW φ) := by
  rw [dpToShM]

end Translations

section DeepMaxShallow

/-- Pointwise faithfulness between deep and maximal-shallow relative truth (`FaithfulSDlem`). -/
theorem faithfulSDlem {Sig : Type r} {w : Type u} {D : Type v} (W : Set w) (R : SetRel w w)
    (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) (φ : Formula Sig) :
    relTruthS W R I D₀ g u (dpToShS φ) ↔ φ.RelativeTruthD W R I D₀ g u := by
  rw [relTruthS_iff]
  induction φ generalizing g u with
  | atm rel x y => simp
  | neg φ ih => simp [ih]
  | and φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | ex x φ ih =>
    simp only [dpToShS_ex, exS_apply, relativeTruthD_ex]
    exact exists_congr fun d ↦ and_congr_right fun _ ↦ ih (Function.update g x d) u
  | dia φ ih =>
    simp only [dpToShS_dia, diaS_apply, relativeTruthD_dia]
    exact exists_congr fun v ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ih g v

/-- Global validity faithfulness between deep and maximal-shallow embeddings (`FaithfulSD`). -/
theorem faithfulSD {Sig : Type r} (w : Type u) (D : Type v) (φ : Formula Sig) :
    valS w D (dpToShS φ) ↔ φ.ValD w D := by
  simp only [valS_iff, valD_iff, faithfulSDlem]

end DeepMaxShallow

section DeepMinShallow

/-- Pointwise faithfulness between minimal-shallow relative truth and deep relative truth over
the domain `Set.range gg` (`FaithfulMDlem`). -/
theorem faithfulMDlem {Sig : Type r} {w : Type u} {D : Type v} (WW : Set w) (RR : SetRel w w)
    (II : Sig → w → SetRel D D) (gg : ℕ → D) (u : w) (φ : Formula Sig) :
    relTruthM u (dpToShM RR II gg WW φ) ↔
      φ.RelativeTruthD WW RR II (Set.range gg) gg u := by
  rw [relTruthM_iff]
  induction φ using qInduct generalizing u with
  | h_atm rel x y => simp
  | h_neg φ ih => simp [ih u]
  | h_and φ ψ ihφ ihψ => simp [ihφ u, ihψ u]
  | h_ex x φ ih =>
    simp only [dpToShM_ex, exM_apply, relativeTruthD_ex, Set.mem_range]
    constructor
    · rintro ⟨d, hd⟩
      have hsub := (ih (φ.renSubst x d) (by simp) u).mp hd
      exact ⟨gg d, ⟨d, rfl⟩, (relativeTruthD_renSubst WW RR II (Set.range gg) gg u x d φ).mp hsub⟩
    · rintro ⟨_, ⟨d, rfl⟩, hφ⟩
      refine ⟨d, (ih (φ.renSubst x d) (by simp) u).mpr ?_⟩
      exact (relativeTruthD_renSubst WW RR II (Set.range gg) gg u x d φ).mpr hφ
  | h_dia φ ih =>
    simp only [dpToShM_dia, diaM_apply, relativeTruthD_dia]
    exact exists_congr fun v ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ih v

/-- Validity faithfulness between minimal-shallow validity and deep truth on `Set.range gg`
(`FaithfulMD`). -/
theorem faithfulMD {Sig : Type r} {w : Type u} {D : Type v} (WW : Set w) (RR : SetRel w w)
    (II : Sig → w → SetRel D D) (gg : ℕ → D) (φ : Formula Sig) :
    valM WW (dpToShM RR II gg WW φ) ↔
      ∀ u ∈ WW, φ.RelativeTruthD WW RR II (Set.range gg) gg u := by
  simp only [valM_iff, faithfulMDlem]

/-- Pointwise faithfulness between minimal-shallow and maximal-shallow relative truth over
`Set.range gg` (`FaithfulMSlem`). -/
theorem faithfulMSlem {Sig : Type r} {w : Type u} {D : Type v} (WW : Set w) (RR : SetRel w w)
    (II : Sig → w → SetRel D D) (gg : ℕ → D) (u : w) (φ : Formula Sig) :
    relTruthM u (dpToShM RR II gg WW φ) ↔
      relTruthS WW RR II (Set.range gg) gg u (dpToShS φ) := by
  rw [faithfulMDlem, faithfulSDlem]

/-- Validity faithfulness between minimal-shallow and maximal-shallow embeddings over
`Set.range gg` (`FaithfulMS`). -/
theorem faithfulMS {Sig : Type r} {w : Type u} {D : Type v} (WW : Set w) (RR : SetRel w w)
    (II : Sig → w → SetRel D D) (gg : ℕ → D) (φ : Formula Sig) :
    valM WW (dpToShM RR II gg WW φ) ↔
      ∀ u ∈ WW, relTruthS WW RR II (Set.range gg) gg u (dpToShS φ) := by
  simp only [valM_iff, faithfulMSlem]

/-- Pointwise elementary-substructure faithfulness between minimal-shallow truth and deep truth in
the ambient model `(WW', RR, II, DD)` (`FaithfulMDlem_ES`). -/
theorem faithfulMDlem_ES {Sig : Type r} {w : Type u} {D : Type v} {WW WW' : Set w}
    {RR : SetRel w w} {II : Sig → w → SetRel D D} {gg : ℕ → D} {DD : Set D} {u : w}
    {φ : Formula Sig} (hES : MinS_ES WW RR II gg WW' DD) (hu : u ∈ WW) :
    relTruthM u (dpToShM RR II gg WW φ) ↔ φ.RelativeTruthD WW' RR II DD gg u := by
  rw [faithfulMDlem, nValid_ES hES hu]

/-- Validity elementary-substructure faithfulness between minimal-shallow validity and ambient deep
truth on `(WW', RR, II, DD)` (`FaithfulMD_ES`). -/
theorem faithfulMD_ES {Sig : Type r} {w : Type u} {D : Type v} {WW WW' : Set w}
    {RR : SetRel w w} {II : Sig → w → SetRel D D} {gg : ℕ → D} {DD : Set D}
    (φ : Formula Sig) (hES : MinS_ES WW RR II gg WW' DD) :
    valM WW (dpToShM RR II gg WW φ) ↔ ∀ u ∈ WW, φ.RelativeTruthD WW' RR II DD gg u := by
  simp only [valM_iff]
  exact forall₂_congr fun u hu ↦ faithfulMDlem_ES hES hu

/-- Pointwise elementary-substructure faithfulness between minimal-shallow and maximal-shallow
relative truth (`FaithfulMSlem_ES`). -/
theorem faithfulMSlem_ES {Sig : Type r} {w : Type u} {D : Type v} {WW WW' : Set w}
    {RR : SetRel w w} {II : Sig → w → SetRel D D} {gg : ℕ → D} {DD : Set D} {u : w}
    {φ : Formula Sig} (hES : MinS_ES WW RR II gg WW' DD) (hu : u ∈ WW) :
    relTruthM u (dpToShM RR II gg WW φ) ↔ relTruthS WW' RR II DD gg u (dpToShS φ) := by
  rw [faithfulMDlem_ES hES hu, faithfulSDlem]

/-- Validity elementary-substructure faithfulness between minimal-shallow and maximal-shallow
embeddings (`FaithfulMS_ES`). -/
theorem faithfulMS_ES {Sig : Type r} {w : Type u} {D : Type v} {WW WW' : Set w}
    {RR : SetRel w w} {II : Sig → w → SetRel D D} {gg : ℕ → D} {DD : Set D}
    (φ : Formula Sig) (hES : MinS_ES WW RR II gg WW' DD) :
    valM WW (dpToShM RR II gg WW φ) ↔ ∀ u ∈ WW, relTruthS WW' RR II DD gg u (dpToShS φ) := by
  simp only [valM_iff]
  exact forall₂_congr fun u hu ↦ faithfulMSlem_ES hES hu

end DeepMinShallow

section GlobalFaithfulness

/-- Global faithfulness (`FaithfulMS_all`): quantifying over all minimal-shallow interpretations
`(WW, RR, II, gg)` recovers exactly deep validity `φ.ValD w D`. -/
theorem faithfulMS_all {Sig : Type r} [Countable Sig] (w : Type u) (D : Type v)
    (φ : Formula Sig) :
    (∀ (WW : Set w) (RR : SetRel w w) (II : Sig → w → SetRel D D) (gg : ℕ → D),
      valM WW (dpToShM RR II gg WW φ)) ↔ φ.ValD w D := by
  rw [valD_iff]
  constructor
  · intro h W R I D₀ g hg u hu
    have hm := (faithfulMD _ _ _ _ φ).mp (h (specificWorlds R I W D₀ g φ u)
      (specificRel W R φ u) I (specificAssign R I W D₀ g φ u))
    exact (valid_specific hg hu).mp (hm u mem_specificWorlds)
  · intro h WW RR II gg
    exact (faithfulMD WW RR II gg φ).mpr fun u hu ↦
      h WW RR II (Set.range gg) gg (fun x ↦ ⟨x, rfl⟩) u hu

/-- Global elementary-substructure faithfulness (`FaithfulMS_all_ES`): quantifying over all
minimal-shallow models forming an elementary substructure of `(Set.univ, RR, II, Set.univ)`
recovers exactly full-domain deep validity `φ.ValD' w D`. -/
theorem faithfulMS_all_ES {Sig : Type r} [Countable Sig] (w : Type u) (D : Type v)
    (φ : Formula Sig) :
    (∀ (WW : Set w) (RR : SetRel w w) (II : Sig → w → SetRel D D) (gg : ℕ → D),
      ElementarySubstructure WW RR II (Set.range gg) Set.univ RR II Set.univ →
        valM WW (dpToShM RR II gg WW φ)) ↔ φ.ValD' w D := by
  rw [valD'_iff]
  constructor
  · intro h R I g u
    have hES := (minS_ES_iff _ _ _ _ _ _).mp
      (specific_es' (R₀ := R) (I₀ := I) (W₀ := Set.univ) (D₀ := Set.univ) (g₀ := g) (φ := φ)
        (u := u) (fun _ ↦ Set.mem_univ _) (Set.mem_univ u))
    have hm := (faithfulMD _ _ _ _ φ).mp (h (specificWorlds R I Set.univ Set.univ g φ u)
      (specificRel Set.univ R φ u) I (specificAssign R I Set.univ Set.univ g φ u) hES)
    exact (valid_specific (fun _ ↦ Set.mem_univ _) (Set.mem_univ u)).mp (hm u mem_specificWorlds)
  · intro h WW RR II gg hES
    have hES' : MinS_ES WW RR II gg Set.univ Set.univ := (minS_ES_iff _ _ _ _ _ _).mpr hES
    exact (faithfulMD_ES φ hES').mpr fun u _ ↦ h RR II gg u

/-- Global faithfulness over `MinS_ES_Univ` (`FaithfulMS_all'`): quantifying over all
interpretations satisfying `MinS_ES_Univ RR II gg WW` recovers `φ.ValD' w D`. -/
theorem faithfulMS_all' {Sig : Type r} [Countable Sig] (w : Type u) (D : Type v)
    (φ : Formula Sig) :
    (∀ (WW : Set w) (RR : SetRel w w) (II : Sig → w → SetRel D D) (gg : ℕ → D),
      MinS_ES_Univ RR II gg WW → valM WW (dpToShM RR II gg WW φ)) ↔ φ.ValD' w D := by
  simpa only [minS_ES_Univ_iff, minS_ES_iff] using faithfulMS_all_ES w D φ

end GlobalFaithfulness

section GlobalWitnessParameters

/-- Existence of a countable elementary substructure `(WW, RR, II, DD)` of the universal model
`(Set.univ, RR, II, Set.univ)` extending given countable seeds `DD₀` (nonempty) and `WW₀` with a
surjective assignment `gg : ℕ → D` (`elementary_substructure_spec`). -/
theorem exists_univ_elementarySubstructure_surj {Sig : Type r} {w : Type u} {D : Type v}
    [Countable Sig] {DD₀ : Set D} {WW₀ : Set w} (RR : SetRel w w) (II : Sig → w → SetRel D D)
    (hneD : DD₀.Nonempty) (hcD : DD₀.Countable) (hcW : WW₀.Countable) :
    ∃ (DD : Set D) (WW : Set w) (gg : ℕ → D),
      Set.range gg = DD ∧ DD₀ ⊆ DD ∧ DD.Countable ∧ WW₀ ⊆ WW ∧ WW.Countable ∧
        ElementarySubstructure WW RR II DD Set.univ RR II Set.univ := by
  have _ : Nonempty D := ⟨hneD.some⟩
  obtain ⟨N, W', hDD₀, hND, hcN, hWW₀, hW'W, hcW', htr⟩ :=
    downwardLowenheimSkolem (W₀ := WW₀) (W := Set.univ) (D₀ := DD₀) (D' := Set.univ)
      RR II (Set.subset_univ DD₀) (Set.subset_univ WW₀) hcD hcW
  obtain ⟨gg, hgg⟩ :=
    exists_surj_nLimit (W₀ := WW₀) (W := Set.univ) (D₀ := DD₀) (D' := Set.univ) RR II
      hneD hcD hcW
  refine ⟨nLimit DD₀ WW₀ Set.univ RR II Set.univ,
    wLimit DD₀ WW₀ Set.univ RR II Set.univ, gg, hgg,
    base_subset_nLimit _ _ _ _ _ _, countable_nLimit hcD hcW _ _ _ _,
    base_subset_wLimit _ _ _ _ _ _, countable_wLimit hcD hcW _ _ _ _,
    elementarySubstructure_wLimit_nLimit (Set.subset_univ DD₀) (Set.subset_univ WW₀)⟩

/-- Default nonempty countable seed domain `DD₀` used for the global constants-level faithfulness
instantiation (`MinFMLinHOL_faithfulness.DD₀`). -/
noncomputable def dd0Witness (D : Type v) [Nonempty D] : Set D := {Classical.arbitrary D}

/-- `dd0Witness D` is nonempty. -/
theorem dd0Witness_nonempty (D : Type v) [Nonempty D] : (dd0Witness D).Nonempty := by
  unfold dd0Witness
  exact ⟨Classical.arbitrary D, Set.mem_singleton _⟩

/-- `dd0Witness D` is countable. -/
theorem dd0Witness_countable (D : Type v) [Nonempty D] : (dd0Witness D).Countable := by
  unfold dd0Witness
  exact Set.countable_singleton _

/-- Default nonempty countable seed world set `WW₀` used for the global constants-level
faithfulness instantiation (`MinFMLinHOL_faithfulness.WW₀`). -/
noncomputable def ww0Witness (w : Type u) [Nonempty w] : Set w := {Classical.arbitrary w}

/-- `ww0Witness w` is nonempty. -/
theorem ww0Witness_nonempty (w : Type u) [Nonempty w] : (ww0Witness w).Nonempty := by
  unfold ww0Witness
  exact ⟨Classical.arbitrary w, Set.mem_singleton _⟩

/-- `ww0Witness w` is countable. -/
theorem ww0Witness_countable (w : Type u) [Nonempty w] : (ww0Witness w).Countable := by
  unfold ww0Witness
  exact Set.countable_singleton _

private theorem exists_witness_triple {Sig : Type r} {w : Type u} {D : Type v}
    [Countable Sig] [Nonempty w] [Nonempty D] (RR : SetRel w w) (II : Sig → w → SetRel D D) :
    ∃ (DD : Set D) (WW : Set w) (gg : ℕ → D),
      Set.range gg = DD ∧ dd0Witness D ⊆ DD ∧ DD.Countable ∧ ww0Witness w ⊆ WW ∧ WW.Countable ∧
        ElementarySubstructure WW RR II DD Set.univ RR II Set.univ :=
  exists_univ_elementarySubstructure_surj RR II
    (dd0Witness_nonempty D) (dd0Witness_countable D) (ww0Witness_countable w)

/-- Fixed countable elementary sub-domain `DD` inside the universal domain for `(RR, II)`
(`MinFMLinHOL_faithfulness.DD`). -/
noncomputable def ddWitness {Sig : Type r} {w : Type u} {D : Type v}
    [Countable Sig] [Nonempty w] [Nonempty D] (RR : SetRel w w)
    (II : Sig → w → SetRel D D) : Set D :=
  (exists_witness_triple RR II).choose

/-- Fixed countable elementary world set `WW` inside the universal world set for `(RR, II)`
(`MinFMLinHOL_faithfulness.WW`). -/
noncomputable def wwWitness {Sig : Type r} {w : Type u} {D : Type v}
    [Countable Sig] [Nonempty w] [Nonempty D] (RR : SetRel w w)
    (II : Sig → w → SetRel D D) : Set w :=
  (exists_witness_triple RR II).choose_spec.choose

/-- Surjective assignment `gg : ℕ → D` onto `ddWitness RR II` (`MinFMLinHOL_faithfulness.gg`). -/
noncomputable def ggWitness {Sig : Type r} {w : Type u} {D : Type v}
    [Countable Sig] [Nonempty w] [Nonempty D] (RR : SetRel w w)
    (II : Sig → w → SetRel D D) : ℕ → D :=
  (exists_witness_triple RR II).choose_spec.choose_spec.choose

/-- `Set.range (ggWitness RR II) = ddWitness RR II` (`gg_surj_spec`). -/
theorem range_ggWitness {Sig : Type r} {w : Type u} {D : Type v}
    [Countable Sig] [Nonempty w] [Nonempty D] (RR : SetRel w w) (II : Sig → w → SetRel D D) :
    Set.range (ggWitness RR II) = ddWitness RR II :=
  (exists_witness_triple RR II).choose_spec.choose_spec.choose_spec.1

/-- `dd0Witness D ⊆ ddWitness RR II` (`DD₀_in_DD_spec`). -/
theorem dd0Witness_subset_ddWitness {Sig : Type r} {w : Type u} {D : Type v}
    [Countable Sig] [Nonempty w] [Nonempty D] (RR : SetRel w w) (II : Sig → w → SetRel D D) :
    dd0Witness D ⊆ ddWitness RR II :=
  (exists_witness_triple RR II).choose_spec.choose_spec.choose_spec.2.1

/-- `ddWitness RR II` is nonempty. -/
theorem ddWitness_nonempty {Sig : Type r} {w : Type u} {D : Type v}
    [Countable Sig] [Nonempty w] [Nonempty D] (RR : SetRel w w) (II : Sig → w → SetRel D D) :
    (ddWitness RR II).Nonempty :=
  (dd0Witness_nonempty D).mono (dd0Witness_subset_ddWitness RR II)

/-- `ddWitness RR II` is countable. -/
theorem ddWitness_countable {Sig : Type r} {w : Type u} {D : Type v}
    [Countable Sig] [Nonempty w] [Nonempty D] (RR : SetRel w w) (II : Sig → w → SetRel D D) :
    (ddWitness RR II).Countable :=
  (exists_witness_triple RR II).choose_spec.choose_spec.choose_spec.2.2.1

/-- `ww0Witness w ⊆ wwWitness RR II` (`WW₀_in_WW_spec`). -/
theorem ww0Witness_subset_wwWitness {Sig : Type r} {w : Type u} {D : Type v}
    [Countable Sig] [Nonempty w] [Nonempty D] (RR : SetRel w w) (II : Sig → w → SetRel D D) :
    ww0Witness w ⊆ wwWitness RR II :=
  (exists_witness_triple RR II).choose_spec.choose_spec.choose_spec.2.2.2.1

/-- `wwWitness RR II` is nonempty. -/
theorem wwWitness_nonempty {Sig : Type r} {w : Type u} {D : Type v}
    [Countable Sig] [Nonempty w] [Nonempty D] (RR : SetRel w w) (II : Sig → w → SetRel D D) :
    (wwWitness RR II).Nonempty :=
  (ww0Witness_nonempty w).mono (ww0Witness_subset_wwWitness RR II)

/-- `wwWitness RR II` is countable. -/
theorem wwWitness_countable {Sig : Type r} {w : Type u} {D : Type v}
    [Countable Sig] [Nonempty w] [Nonempty D] (RR : SetRel w w) (II : Sig → w → SetRel D D) :
    (wwWitness RR II).Countable :=
  (exists_witness_triple RR II).choose_spec.choose_spec.choose_spec.2.2.2.2.1

/-- `(wwWitness, RR, II, ddWitness)` is an elementary substructure of the universal model
`(Set.univ, RR, II, Set.univ)` (`elementary_substructure_spec`). -/
theorem elementarySubstructure_witness {Sig : Type r} {w : Type u} {D : Type v}
    [Countable Sig] [Nonempty w] [Nonempty D] (RR : SetRel w w) (II : Sig → w → SetRel D D) :
    ElementarySubstructure (wwWitness RR II) RR II (ddWitness RR II) Set.univ RR II Set.univ :=
  (exists_witness_triple RR II).choose_spec.choose_spec.choose_spec.2.2.2.2.2

/-- Elementary-substructure certificate `MinS_ES` for the fixed witness triple
`(wwWitness, RR, II, ggWitness)`. -/
theorem minS_ES_witness {Sig : Type r} {w : Type u} {D : Type v}
    [Countable Sig] [Nonempty w] [Nonempty D] (RR : SetRel w w) (II : Sig → w → SetRel D D) :
    MinS_ES (wwWitness RR II) RR II (ggWitness RR II) Set.univ Set.univ := by
  rw [minS_ES_iff, range_ggWitness]
  exact elementarySubstructure_witness RR II

/-- Constants-level faithfulness against the universal domain of individuals for the fixed witness
triple (`MinFMLinHOL_faithfulness.thy`, line 41). -/
theorem faithfulMD_univ_witness {Sig : Type r} {w : Type u} {D : Type v}
    [Countable Sig] [Nonempty w] [Nonempty D] (RR : SetRel w w) (II : Sig → w → SetRel D D)
    (φ : Formula Sig) :
    valM (wwWitness RR II) (dpToShM RR II (ggWitness RR II) (wwWitness RR II) φ) ↔
      ∀ u ∈ wwWitness RR II, φ.RelativeTruthD Set.univ RR II Set.univ (ggWitness RR II) u :=
  faithfulMD_ES φ (minS_ES_witness RR II)

/-- Constants-level pointwise faithfulness between minimal-shallow and universal-domain
maximal-shallow truth (`MinFMLinHOL_faithfulness.thy`, line 43). -/
theorem faithfulMSlem_univ_witness {Sig : Type r} {w : Type u} {D : Type v}
    [Countable Sig] [Nonempty w] [Nonempty D] (RR : SetRel w w) (II : Sig → w → SetRel D D)
    {u : w} (φ : Formula Sig) (hu : u ∈ wwWitness RR II) :
    relTruthM u (dpToShM RR II (ggWitness RR II) (wwWitness RR II) φ) ↔
      relTruthS Set.univ RR II Set.univ (ggWitness RR II) u (dpToShS φ) :=
  faithfulMSlem_ES (minS_ES_witness RR II) hu

/-- Constants-level validity faithfulness between minimal-shallow and universal-domain
maximal-shallow truth (`MinFMLinHOL_faithfulness.thy`, line 45). -/
theorem faithfulMS_univ_witness {Sig : Type r} {w : Type u} {D : Type v}
    [Countable Sig] [Nonempty w] [Nonempty D] (RR : SetRel w w) (II : Sig → w → SetRel D D)
    (φ : Formula Sig) :
    valM (wwWitness RR II) (dpToShM RR II (ggWitness RR II) (wwWitness RR II) φ) ↔
      ∀ u ∈ wwWitness RR II, relTruthS Set.univ RR II Set.univ (ggWitness RR II) u (dpToShS φ) :=
  faithfulMS_ES φ (minS_ES_witness RR II)

end GlobalWitnessParameters

end Papers.arxiv_2607_10880
