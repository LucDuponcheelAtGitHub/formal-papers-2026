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

public import Papers.arxiv_2607_10880.Faithfulness

/-!
# Modal and First-Order Validities, Countermodels, Locale Transfer, and Frame Correspondences

Mechanizes all experiments, countermodel disproofs, minimal-to-deep transfer demonstrations, and
modal frame correspondences from `arXiv:2607.10880v2` (§§1, 3, 10, and Appendix):

- Propositional tautologies, K distribution axiom, and necessitation rule across the deep (`d`),
  maximal-shallow (`s`), and minimal-shallow (`m`) embeddings;
- First-order quantifier tautologies, Barcan formula (`BF`), converse Barcan formula (`CBF`), and
  $\Diamond/\exists$ interchange principles across all three embeddings;
- Explicit finite-model countermodel refutations (`nitpick` analogs) for atomic symmetry, modal
  collapse, and the unreflexive T-axiom in both `ValD'` and `MinS.valM`;
- Locale-based minimal-to-deep transfer rule `minS_to_deep`, derived connectives under `dpToShM`,
  and the one-step transfer proof `k_deep_via_minS`;
- Frame correspondence equivalences relating `SetRel.IsRefl`, `SetRel.IsTrans`, and `SetRel.IsSymm`
  with the modal schemata T, 4, and B.

## Source correspondence

- `MinFMLinHOL_experiments.thy` (lines 7–52, Figure `fig:MinFMLinHOL_experiments`): `propId_*`,
  `dne_*`, `k_*`, `nec_*`, `ex_of_all_*`, `bf_*`, `cbf_*`, `barcanDia_*`, `barcanDiaConv_*`, and
  the finite countermodel disproofs `not_symm_atom_*`, `not_modalCollapse_*`, `not_axiomT_*`.
- `MinFMLinHOL_experiments_locale.thy` (lines 6–14, Figure `fig:MinFMLinHOL_experiments_locale`):
  `minS_to_deep` (`MinS_to_Deep`), `dpToShM_or` (`OrM_simp`), `dpToShM_imp` (`ImpM_simp`),
  `dpToShM_box` (`BoxM_simp`), `k_minS` (`K_MinS`), and `k_deep_via_minS`.
- `MinFMLinHOL_paper_with_appendix.tex` (§1, §3): `axiomT_of_isRefl`, `axiomFour_of_isTrans`,
  `axiomB_of_isSymm`, `isRefl_iff_axiomT`, `isTrans_iff_axiomFour`, `isSymm_iff_axiomB`.
-/

public section

namespace Papers.arxiv_2607_10880

universe u v r

open Formula MinS

section ValiditiesAcrossEmbeddings

/-- Deep validity of `P(x, x) ⊃ P(x, x)` (`MinFMLinHOL_experiments.thy`, line 7). -/
theorem propId_d {Sig : Type r} (w : Type u) (D : Type v) (P : Sig) :
    ((Formula.atm P 1 1).imp (.atm P 1 1)).ValD w D := by
  rw [valD_iff]
  intro W R I D₀ g _ u _
  simp

/-- Maximal-shallow validity of `P(x, x) ⊃ P(x, x)` (`MinFMLinHOL_experiments.thy`, line 8). -/
theorem propId_s {Sig : Type r} (w : Type u) (D : Type v) (P : Sig) :
    valS w D (impS (atmS P 1 1) (atmS P 1 1)) := by
  rw [valS_iff]
  intro W R I D₀ g _ u _
  simp

/-- Minimal-shallow validity of `P(x, x) ⊃ P(x, x)` (`MinFMLinHOL_experiments.thy`, line 9). -/
theorem propId_m {Sig : Type r} {w : Type u} {D : Type v} (WW : Set w)
    (II : Sig → w → SetRel D D) (gg : ℕ → D) (P : Sig) :
    valM WW (impM (atmM II gg P 1 1) (atmM II gg P 1 1)) := by
  rw [valM_iff]
  intro u _
  simp

/-- Deep validity of double negation elimination `¬¬P(x, y) ⊃ P(x, y)`
(`MinFMLinHOL_experiments.thy`, line 10). -/
theorem dne_d {Sig : Type r} (w : Type u) (D : Type v) (P : Sig) :
    (((Formula.atm P 1 2).neg.neg).imp (.atm P 1 2)).ValD w D := by
  rw [valD_iff]
  intro W R I D₀ g _ u _
  simp

/-- Maximal-shallow validity of double negation elimination
(`MinFMLinHOL_experiments.thy`, line 11). -/
theorem dne_s {Sig : Type r} (w : Type u) (D : Type v) (P : Sig) :
    valS w D (impS (negS (negS (atmS P 1 2))) (atmS P 1 2)) := by
  rw [valS_iff]
  intro W R I D₀ g _ u _
  simp

/-- Minimal-shallow validity of double negation elimination
(`MinFMLinHOL_experiments.thy`, line 12). -/
theorem dne_m {Sig : Type r} {w : Type u} {D : Type v} (WW : Set w)
    (II : Sig → w → SetRel D D) (gg : ℕ → D) (P : Sig) :
    valM WW (impM (negM (negM (atmM II gg P 1 2))) (atmM II gg P 1 2)) := by
  rw [valM_iff]
  intro u _
  simp

/-- Deep validity of the general K-distribution schema `□(φ ⊃ ψ) ⊃ (□φ ⊃ □ψ)`. -/
theorem k_schema_d {Sig : Type r} (w : Type u) (D : Type v) (φ ψ : Formula Sig) :
    (((φ.imp ψ).box).imp (φ.box.imp ψ.box)).ValD w D := by
  rw [valD_iff]
  intro W R I D₀ g _ u _
  simp only [relativeTruthD_imp, relativeTruthD_box]
  intro h1 h2 v hv huv
  exact h1 v hv huv (h2 v hv huv)

/-- Deep validity of the K-axiom instance (`MinFMLinHOL_experiments.thy`, line 14). -/
theorem k_d {Sig : Type r} (w : Type u) (D : Type v) (P : Sig) :
    ((((Formula.atm P 1 2).imp (.atm P 2 1)).box).imp
      ((Formula.atm P 1 2).box.imp (Formula.atm P 2 1).box)).ValD w D :=
  k_schema_d w D (.atm P 1 2) (.atm P 2 1)

/-- Maximal-shallow validity of the K-axiom instance (`MinFMLinHOL_experiments.thy`, line 15). -/
theorem k_s {Sig : Type r} (w : Type u) (D : Type v) (P : Sig) :
    valS w D (impS (boxS (impS (atmS P 1 2) (atmS P 2 1)))
      (impS (boxS (atmS P 1 2)) (boxS (atmS P 2 1)))) := by
  rw [valS_iff]
  intro W R I D₀ g _ u _
  simp only [relTruthS_iff, impS_apply, boxS_apply, atmS_apply]
  intro h1 h2 v hv huv
  exact h1 v hv huv (h2 v hv huv)

/-- Minimal-shallow validity of the K-axiom instance (`MinFMLinHOL_experiments.thy`, line 16). -/
theorem k_m {Sig : Type r} {w : Type u} {D : Type v} (WW : Set w) (RR : SetRel w w)
    (II : Sig → w → SetRel D D) (gg : ℕ → D) (P : Sig) :
    valM WW (impM (boxM RR WW (impM (atmM II gg P 1 2) (atmM II gg P 2 1)))
      (impM (boxM RR WW (atmM II gg P 1 2)) (boxM RR WW (atmM II gg P 2 1)))) := by
  rw [valM_iff]
  intro u _
  simp only [relTruthM_iff, impM_apply, boxM_apply, atmM_apply]
  intro h1 h2 v hv huv
  exact h1 v hv huv (h2 v hv huv)

/-- Deep necessitation rule (`Nec_d`, `MinFMLinHOL_experiments.thy`, line 18). -/
theorem nec_d {Sig : Type r} {w : Type u} {D : Type v} {φ : Formula Sig} (h : φ.ValD w D) :
    φ.box.ValD w D := by
  rw [valD_iff] at h ⊢
  intro W R I D₀ g hg u _
  simp only [relativeTruthD_box]
  intro v hv _
  exact h W R I D₀ g hg v hv

/-- Maximal-shallow necessitation rule (`Nec_s`, `MinFMLinHOL_experiments.thy`, line 19). -/
theorem nec_s {Sig : Type r} {w : Type u} {D : Type v} {φ : MaxShallow Sig w D}
    (h : valS w D φ) : valS w D (boxS φ) := by
  rw [valS_iff] at h ⊢
  intro W R I D₀ g hg u _
  simp only [relTruthS_iff, boxS_apply]
  intro v hv _
  exact (relTruthS_iff W R I D₀ g v φ).mp (h W R I D₀ g hg v hv)

/-- Minimal-shallow necessitation rule (`Nec_m`, `MinFMLinHOL_experiments.thy`, line 20). -/
theorem nec_m {w : Type u} (WW : Set w) (RR : SetRel w w) {φ : w → Prop}
    (h : valM WW φ) : valM WW (boxM RR WW φ) := by
  rw [valM_iff] at h ⊢
  intro u _
  simp only [relTruthM_iff, boxM_apply]
  intro v hv _
  exact (relTruthM_iff v φ).mp (h v hv)

/-- Deep validity of `(∀ x. P(x, x)) ⊃ (∃ x. P(x, x))` (`MinFMLinHOL_experiments.thy`, line 22).
-/
theorem ex_of_all_d {Sig : Type r} (w : Type u) (D : Type v) (P : Sig) :
    (((Formula.atm P 1 1).all 1).imp ((Formula.atm P 1 1).ex 1)).ValD w D := by
  rw [valD_iff]
  intro W R I D₀ g hg u _
  simp only [relativeTruthD_imp, relativeTruthD_all, relativeTruthD_ex]
  intro hall
  exact ⟨g 0, hg 0, hall (g 0) (hg 0)⟩

/-- Maximal-shallow validity of `(∀ x. P(x, x)) ⊃ (∃ x. P(x, x))`
(`MinFMLinHOL_experiments.thy`, line 23). -/
theorem ex_of_all_s {Sig : Type r} (w : Type u) (D : Type v) (P : Sig) :
    valS w D (impS (allS 1 (atmS P 1 1)) (exS 1 (atmS P 1 1))) := by
  rw [valS_iff]
  intro W R I D₀ g hg u _
  simp only [relTruthS_iff, impS_apply, allS_apply, exS_apply]
  intro hall
  exact ⟨g 0, hg 0, hall (g 0) (hg 0)⟩

/-- Minimal-shallow validity of `(∀ x. P(x, x)) ⊃ (∃ x. P(x, x))`
(`MinFMLinHOL_experiments.thy`, line 24). -/
theorem ex_of_all_m {Sig : Type r} {w : Type u} {D : Type v} (WW : Set w)
    (II : Sig → w → SetRel D D) (gg : ℕ → D) (P : Sig) :
    valM WW (impM (allM fun x ↦ atmM II (Function.update gg 1 (gg x)) P 1 1)
      (exM fun x ↦ atmM II (Function.update gg 1 (gg x)) P 1 1)) := by
  rw [valM_iff]
  intro u _
  simp only [relTruthM_iff, impM_apply, allM_apply, exM_apply]
  intro hall
  exact ⟨0, hall 0⟩

/-- Deep validity of the general Barcan formula schema `(∀ x. □ φ) ⊃ □(∀ x. φ)`. -/
theorem bf_schema_d {Sig : Type r} (w : Type u) (D : Type v) (x : ℕ) (φ : Formula Sig) :
    ((φ.box.all x).imp ((φ.all x).box)).ValD w D := by
  rw [valD_iff]
  intro W R I D₀ g _ u _
  simp only [relativeTruthD_imp, relativeTruthD_all, relativeTruthD_box]
  intro h v hv huv d hd
  exact h d hd v hv huv

/-- Deep validity of the Barcan formula (`BF_d`, `MinFMLinHOL_experiments.thy`, line 26). -/
theorem bf_d {Sig : Type r} (w : Type u) (D : Type v) (P : Sig) :
    ((((Formula.atm P 1 1).box).all 1).imp (((Formula.atm P 1 1).all 1).box)).ValD w D :=
  bf_schema_d w D 1 (.atm P 1 1)

/-- Maximal-shallow validity of the Barcan formula (`BF_s`, `MinFMLinHOL_experiments.thy`, line 27).
-/
theorem bf_s {Sig : Type r} (w : Type u) (D : Type v) (P : Sig) :
    valS w D (impS (allS 1 (boxS (atmS P 1 1))) (boxS (allS 1 (atmS P 1 1)))) := by
  rw [valS_iff]
  intro W R I D₀ g _ u _
  simp only [relTruthS_iff, impS_apply, allS_apply, boxS_apply]
  intro h v hv huv d hd
  exact h d hd v hv huv

/-- Minimal-shallow validity of the Barcan formula (`BF_m`, `MinFMLinHOL_experiments.thy`, line 28).
-/
theorem bf_m {Sig : Type r} {w : Type u} {D : Type v} (WW : Set w) (RR : SetRel w w)
    (II : Sig → w → SetRel D D) (gg : ℕ → D) (P : Sig) :
    valM WW (impM (allM fun x ↦ boxM RR WW (atmM II (Function.update gg 1 (gg x)) P 1 1))
      (boxM RR WW (allM fun x ↦ atmM II (Function.update gg 1 (gg x)) P 1 1))) := by
  rw [valM_iff]
  intro u _
  simp only [relTruthM_iff, impM_apply, allM_apply, boxM_apply]
  intro h v hv huv d
  exact h d v hv huv

/-- Deep validity of the general converse Barcan schema `□(∀ x. φ) ⊃ (∀ x. □ φ)`. -/
theorem cbf_schema_d {Sig : Type r} (w : Type u) (D : Type v) (x : ℕ) (φ : Formula Sig) :
    (((φ.all x).box).imp (φ.box.all x)).ValD w D := by
  rw [valD_iff]
  intro W R I D₀ g _ u _
  simp only [relativeTruthD_imp, relativeTruthD_all, relativeTruthD_box]
  intro h d hd v hv huv
  exact h v hv huv d hd

/-- Deep validity of the converse Barcan formula (`CBF_d`, `MinFMLinHOL_experiments.thy`, line 29).
-/
theorem cbf_d {Sig : Type r} (w : Type u) (D : Type v) (P : Sig) :
    ((((Formula.atm P 1 1).all 1).box).imp ((Formula.atm P 1 1).box.all 1)).ValD w D :=
  cbf_schema_d w D 1 (.atm P 1 1)

/-- Maximal-shallow validity of the converse Barcan formula (`CBF_s`,
`MinFMLinHOL_experiments.thy`, line 30). -/
theorem cbf_s {Sig : Type r} (w : Type u) (D : Type v) (P : Sig) :
    valS w D (impS (boxS (allS 1 (atmS P 1 1))) (allS 1 (boxS (atmS P 1 1)))) := by
  rw [valS_iff]
  intro W R I D₀ g _ u _
  simp only [relTruthS_iff, impS_apply, allS_apply, boxS_apply]
  intro h d hd v hv huv
  exact h v hv huv d hd

/-- Minimal-shallow validity of the converse Barcan formula (`CBF_m`,
`MinFMLinHOL_experiments.thy`, line 31). -/
theorem cbf_m {Sig : Type r} {w : Type u} {D : Type v} (WW : Set w) (RR : SetRel w w)
    (II : Sig → w → SetRel D D) (gg : ℕ → D) (P : Sig) :
    valM WW (impM (boxM RR WW (allM fun x ↦ atmM II (Function.update gg 1 (gg x)) P 1 1))
      (allM fun x ↦ boxM RR WW (atmM II (Function.update gg 1 (gg x)) P 1 1))) := by
  rw [valM_iff]
  intro u _
  simp only [relTruthM_iff, impM_apply, allM_apply, boxM_apply]
  intro h d v hv huv
  exact h v hv huv d

/-- Deep validity of `◇(∃ x. P(x, x)) ⊃ (∃ x. ◇ P(x, x))` (`Barcan_Dia_d`,
`MinFMLinHOL_experiments.thy`, line 33). -/
theorem barcanDia_d {Sig : Type r} (w : Type u) (D : Type v) (P : Sig) :
    ((((Formula.atm P 1 1).ex 1).dia).imp (((Formula.atm P 1 1).dia).ex 1)).ValD w D := by
  rw [valD_iff]
  intro W R I D₀ g _ u _
  simp only [relativeTruthD_imp, relativeTruthD_dia, relativeTruthD_ex]
  rintro ⟨v, hv, huv, d, hd, hsat⟩
  exact ⟨d, hd, v, hv, huv, hsat⟩

/-- Maximal-shallow validity of `◇(∃ x. P(x, x)) ⊃ (∃ x. ◇ P(x, x))` (`Barcan_Dia_s`,
`MinFMLinHOL_experiments.thy`, line 34). -/
theorem barcanDia_s {Sig : Type r} (w : Type u) (D : Type v) (P : Sig) :
    valS w D (impS (diaS (exS 1 (atmS P 1 1))) (exS 1 (diaS (atmS P 1 1)))) := by
  rw [valS_iff]
  intro W R I D₀ g _ u _
  simp only [relTruthS_iff, impS_apply, diaS_apply, exS_apply]
  rintro ⟨v, hv, huv, d, hd, hsat⟩
  exact ⟨d, hd, v, hv, huv, hsat⟩

/-- Minimal-shallow validity of `◇(∃ x. P(x, x)) ⊃ (∃ x. ◇ P(x, x))` (`Barcan_Dia_m`,
`MinFMLinHOL_experiments.thy`, line 35). -/
theorem barcanDia_m {Sig : Type r} {w : Type u} {D : Type v} (WW : Set w) (RR : SetRel w w)
    (II : Sig → w → SetRel D D) (gg : ℕ → D) (P : Sig) :
    valM WW (impM (diaM RR WW (exM fun x ↦ atmM II (Function.update gg 1 (gg x)) P 1 1))
      (exM fun x ↦ diaM RR WW (atmM II (Function.update gg 1 (gg x)) P 1 1))) := by
  rw [valM_iff]
  intro u _
  simp only [relTruthM_iff, impM_apply, diaM_apply, exM_apply]
  rintro ⟨v, hv, huv, d, hsat⟩
  exact ⟨d, v, hv, huv, hsat⟩

/-- Deep validity of `(∃ x. ◇ P(x, x)) ⊃ ◇(∃ x. P(x, x))` (`Barcan_Dia_d_conv`,
`MinFMLinHOL_experiments.thy`, line 36). -/
theorem barcanDiaConv_d {Sig : Type r} (w : Type u) (D : Type v) (P : Sig) :
    ((((Formula.atm P 1 1).dia).ex 1).imp (((Formula.atm P 1 1).ex 1).dia)).ValD w D := by
  rw [valD_iff]
  intro W R I D₀ g _ u _
  simp only [relativeTruthD_imp, relativeTruthD_dia, relativeTruthD_ex]
  rintro ⟨d, hd, v, hv, huv, hsat⟩
  exact ⟨v, hv, huv, d, hd, hsat⟩

/-- Maximal-shallow validity of `(∃ x. ◇ P(x, x)) ⊃ ◇(∃ x. P(x, x))` (`Barcan_Dia_s_conv`,
`MinFMLinHOL_experiments.thy`, line 37). -/
theorem barcanDiaConv_s {Sig : Type r} (w : Type u) (D : Type v) (P : Sig) :
    valS w D (impS (exS 1 (diaS (atmS P 1 1))) (diaS (exS 1 (atmS P 1 1)))) := by
  rw [valS_iff]
  intro W R I D₀ g _ u _
  simp only [relTruthS_iff, impS_apply, diaS_apply, exS_apply]
  rintro ⟨d, hd, v, hv, huv, hsat⟩
  exact ⟨v, hv, huv, d, hd, hsat⟩

/-- Minimal-shallow validity of `(∃ x. ◇ P(x, x)) ⊃ ◇(∃ x. P(x, x))` (`Barcan_Dia_m_conv`,
`MinFMLinHOL_experiments.thy`, line 38). -/
theorem barcanDiaConv_m {Sig : Type r} {w : Type u} {D : Type v} (WW : Set w) (RR : SetRel w w)
    (II : Sig → w → SetRel D D) (gg : ℕ → D) (P : Sig) :
    valM WW (impM (exM fun x ↦ diaM RR WW (atmM II (Function.update gg 1 (gg x)) P 1 1))
      (diaM RR WW (exM fun x ↦ atmM II (Function.update gg 1 (gg x)) P 1 1))) := by
  rw [valM_iff]
  intro u _
  simp only [relTruthM_iff, impM_apply, diaM_apply, exM_apply]
  rintro ⟨d, v, hv, huv, hsat⟩
  exact ⟨v, hv, huv, d, hsat⟩

end ValiditiesAcrossEmbeddings

section Countermodels

/-- Countermodel refutation (`MinFMLinHOL_experiments.thy`, line 41): symmetry of an arbitrary
binary predicate `∀ x y. P(x, y) ⊃ P(y, x)` is not universally valid (`ValD'`). -/
theorem not_symm_atom_valD' {Sig : Type r} (P : Sig) :
    ¬ ((((Formula.atm P 1 2).imp (.atm P 2 1)).all 2).all 1).ValD' Bool Bool := by
  rw [valD'_iff]
  intro h
  have h0 := h ∅ (fun _ _ ↦ {(false, true)}) (fun _ ↦ false) false
  simp only [relativeTruthD_all, relativeTruthD_imp, relativeTruthD_atm, Set.mem_univ,
    forall_true_left] at h0
  have himp := h0 false true
  simp [Function.update_self] at himp

/-- Countermodel refutation (`MinFMLinHOL_experiments.thy`, line 42, closed form via `dpToShM`):
minimal-shallow validity across all models refutes atomic symmetry. -/
theorem not_symm_atom_valM_closed {Sig : Type r} (P : Sig) :
    ¬ ∀ (WW : Set Bool) (RR : SetRel Bool Bool) (II : Sig → Bool → SetRel Bool Bool)
        (gg : ℕ → Bool),
      valM WW (dpToShM RR II gg WW ((((Formula.atm P 1 2).imp (.atm P 2 1)).all 2).all 1)) := by
  intro h
  have h0 := (valM_iff _ _).mp
    (h Set.univ ∅ (fun _ _ ↦ {(false, true)}) (fun k ↦ if k = 0 then false else true))
    false (Set.mem_univ false)
  rw [faithfulMDlem] at h0
  simp only [relativeTruthD_all, relativeTruthD_imp, relativeTruthD_atm, Set.mem_range] at h0
  have himp := h0 false ⟨0, by simp⟩ true ⟨1, by simp⟩
  simp [Function.update_self] at himp

/-- Countermodel refutation (`MinFMLinHOL_experiments.thy`, line 42, literal schema with `allM`
around free variables `1` and `2`). -/
theorem not_symm_atom_valM_free {Sig : Type r} (P : Sig) :
    ¬ ∀ (WW : Set Bool) (II : Sig → Bool → SetRel Bool Bool) (gg : ℕ → Bool),
      valM WW (allM fun _ ↦ allM fun _ ↦
        impM (atmM II gg P 1 2) (atmM II gg P 2 1)) := by
  intro h
  have h0 := h Set.univ (fun _ _ ↦ {(false, true)})
    (fun k ↦ if k = 1 then false else true)
  simp only [valM_iff, relTruthM_iff, allM_apply, impM_apply, atmM_apply, Set.mem_univ,
    forall_true_left] at h0
  have himp := h0 false 0 0
  simp at himp

/-- Countermodel refutation (`MinFMLinHOL_experiments.thy`, line 44): modal collapse
`P(x, x) ⊃ □ P(x, x)` fails on a 2-world model in `ValD'`. -/
theorem not_modalCollapse_valD' {Sig : Type r} (P : Sig) :
    ¬ ((Formula.atm P 1 1).imp (Formula.atm P 1 1).box).ValD' Bool Bool := by
  rw [valD'_iff]
  intro h
  have h0 := h {(false, true)}
    (fun _ w ↦ if w = false then {(false, false)} else ∅) (fun _ ↦ false) false
  simp only [relativeTruthD_imp, relativeTruthD_box, relativeTruthD_atm, Set.mem_univ,
    forall_true_left] at h0
  have hbad := h0 (by simp) true (by simp)
  simp at hbad

/-- Countermodel refutation (`MinFMLinHOL_experiments.thy`, line 45): modal collapse fails in
the minimal-shallow embedding. -/
theorem not_modalCollapse_valM {Sig : Type r} (P : Sig) :
    ¬ ∀ (WW : Set Bool) (RR : SetRel Bool Bool) (II : Sig → Bool → SetRel Bool Bool)
        (gg : ℕ → Bool),
      valM WW (impM (atmM II gg P 1 1) (boxM RR WW (atmM II gg P 1 1))) := by
  intro h
  have h0 := h Set.univ {(false, true)}
    (fun _ w ↦ if w = false then {(false, false)} else ∅) (fun _ ↦ false)
  simp only [valM_iff, relTruthM_iff, impM_apply, boxM_apply, atmM_apply, Set.mem_univ,
    forall_true_left] at h0
  have hbad := h0 false (by simp) true (by simp)
  simp at hbad

/-- Countermodel refutation (`MinFMLinHOL_experiments.thy`, line 47): the T-axiom
`□ P(x, x) ⊃ P(x, x)` fails in `ValD'` without reflexivity. -/
theorem not_axiomT_valD' {Sig : Type r} (P : Sig) :
    ¬ (((Formula.atm P 1 1).box).imp (.atm P 1 1)).ValD' Unit Unit := by
  rw [valD'_iff]
  intro h
  have h0 := h ∅ (fun _ _ ↦ ∅) (fun _ ↦ ()) ()
  simp only [relativeTruthD_imp, relativeTruthD_box, relativeTruthD_atm, Set.mem_univ,
    forall_true_left] at h0
  exact h0 (fun _ hmem ↦ False.elim hmem)

/-- Countermodel refutation (`MinFMLinHOL_experiments.thy`, line 48): the T-axiom fails in the
minimal-shallow embedding without reflexivity. -/
theorem not_axiomT_valM {Sig : Type r} (P : Sig) :
    ¬ ∀ (WW : Set Unit) (RR : SetRel Unit Unit) (II : Sig → Unit → SetRel Unit Unit)
        (gg : ℕ → Unit),
      valM WW (impM (boxM RR WW (atmM II gg P 1 1)) (atmM II gg P 1 1)) := by
  intro h
  have h0 := h Set.univ ∅ (fun _ _ ↦ ∅) (fun _ ↦ ())
  simp only [valM_iff, relTruthM_iff, impM_apply, boxM_apply, atmM_apply, Set.mem_univ,
    forall_true_left] at h0
  exact h0 () (fun _ hmem ↦ False.elim hmem)

/-- General deep validity `ValD` also refutes atomic symmetry via `valD_imp_valD'`. -/
theorem not_symm_atom_valD {Sig : Type r} (P : Sig) :
    ¬ ((((Formula.atm P 1 2).imp (.atm P 2 1)).all 2).all 1).ValD Bool Bool :=
  fun h ↦ not_symm_atom_valD' P (valD_imp_valD' h)

/-- General deep validity `ValD` also refutes modal collapse via `valD_imp_valD'`. -/
theorem not_modalCollapse_valD {Sig : Type r} (P : Sig) :
    ¬ ((Formula.atm P 1 1).imp (Formula.atm P 1 1).box).ValD Bool Bool :=
  fun h ↦ not_modalCollapse_valD' P (valD_imp_valD' h)

/-- General deep validity `ValD` also refutes the unreflexive T-axiom via `valD_imp_valD'`. -/
theorem not_axiomT_valD {Sig : Type r} (P : Sig) :
    ¬ (((Formula.atm P 1 1).box).imp (.atm P 1 1)).ValD Unit Unit :=
  fun h ↦ not_axiomT_valD' P (valD_imp_valD' h)

end Countermodels

section LocaleTransfer

/-- Directional transfer rule `MinS_to_Deep` (`MinFMLinHOL_experiments_locale.thy`, line 6):
validity of `dpToShM RR II gg WW φ` across every minimal-shallow interpretation implies deep
validity `φ.ValD w D`. -/
theorem minS_to_deep {Sig : Type r} [Countable Sig] {w : Type u} {D : Type v} {φ : Formula Sig}
    (h : ∀ (WW : Set w) (RR : SetRel w w) (II : Sig → w → SetRel D D) (gg : ℕ → D),
      valM WW (dpToShM RR II gg WW φ)) :
    φ.ValD w D :=
  (faithfulMS_all w D φ).mp h

/-- Minimal-shallow translation commutes with derived disjunction (`OrM_simp`). -/
@[simp] theorem dpToShM_or {Sig : Type r} {w : Type u} {D : Type v} (RR : SetRel w w)
    (II : Sig → w → SetRel D D) (gg : ℕ → D) (WW : Set w) (φ ψ : Formula Sig) :
    dpToShM RR II gg WW (φ.or ψ) =
      orM (dpToShM RR II gg WW φ) (dpToShM RR II gg WW ψ) := by
  rw [or_def, orM_def]
  simp

/-- Minimal-shallow translation commutes with derived implication (`ImpM_simp`). -/
@[simp] theorem dpToShM_imp {Sig : Type r} {w : Type u} {D : Type v} (RR : SetRel w w)
    (II : Sig → w → SetRel D D) (gg : ℕ → D) (WW : Set w) (φ ψ : Formula Sig) :
    dpToShM RR II gg WW (φ.imp ψ) =
      impM (dpToShM RR II gg WW φ) (dpToShM RR II gg WW ψ) := by
  rw [imp_def, impM_def]
  simp

/-- Minimal-shallow translation commutes with derived necessity (`BoxM_simp`). -/
@[simp] theorem dpToShM_box {Sig : Type r} {w : Type u} {D : Type v} (RR : SetRel w w)
    (II : Sig → w → SetRel D D) (gg : ℕ → D) (WW : Set w) (φ : Formula Sig) :
    dpToShM RR II gg WW φ.box = boxM RR WW (dpToShM RR II gg WW φ) := by
  rw [box_def, boxM_def]
  simp

/-- K-axiom proved inside the minimal-shallow setting (`K_MinS`,
`MinFMLinHOL_experiments_locale.thy`, line 12). -/
theorem k_minS {Sig : Type r} {w : Type u} {D : Type v} (WW : Set w) (RR : SetRel w w)
    (II : Sig → w → SetRel D D) (gg : ℕ → D) (P : Sig) :
    valM WW (dpToShM RR II gg WW ((((Formula.atm P 1 2).imp (.atm P 2 1)).box).imp
      ((Formula.atm P 1 2).box.imp (Formula.atm P 2 1).box))) := by
  simp only [dpToShM_imp, dpToShM_box, dpToShM_atm]
  exact k_m WW RR II gg P

/-- Deep validity of the K-axiom obtained in one line from `k_minS` via `minS_to_deep`
(`MinFMLinHOL_experiments_locale.thy`, line 14). -/
theorem k_deep_via_minS {Sig : Type r} [Countable Sig] (w : Type u) (D : Type v) (P : Sig) :
    ((((Formula.atm P 1 2).imp (.atm P 2 1)).box).imp
      ((Formula.atm P 1 2).box.imp (Formula.atm P 2 1).box)).ValD w D :=
  minS_to_deep fun WW RR II gg ↦ k_minS WW RR II gg P

end LocaleTransfer

section FrameCorrespondences

/-- Soundness of the T-axiom schema `□φ ⊃ φ` on reflexive frames (`SetRel.IsRefl`). -/
theorem axiomT_of_isRefl {Sig : Type r} {w : Type u} {D : Type v} {W : Set w} {R : SetRel w w}
    [R.IsRefl] (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) {u : w} (hu : u ∈ W)
    (φ : Formula Sig) :
    ((φ.box).imp φ).RelativeTruthD W R I D₀ g u := by
  simp only [relativeTruthD_imp, relativeTruthD_box]
  intro h
  exact h u hu R.rfl

/-- Soundness of the 4-axiom schema `□φ ⊃ □□φ` on transitive frames (`SetRel.IsTrans`). -/
theorem axiomFour_of_isTrans {Sig : Type r} {w : Type u} {D : Type v} {W : Set w} {R : SetRel w w}
    [R.IsTrans] (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w)
    (φ : Formula Sig) :
    ((φ.box).imp φ.box.box).RelativeTruthD W R I D₀ g u := by
  simp only [relativeTruthD_imp, relativeTruthD_box]
  intro h v _ huv z hz hvz
  exact h z hz (R.trans huv hvz)

/-- Soundness of the B-axiom schema `φ ⊃ □◇φ` on symmetric frames (`SetRel.IsSymm`). -/
theorem axiomB_of_isSymm {Sig : Type r} {w : Type u} {D : Type v} {W : Set w} {R : SetRel w w}
    [R.IsSymm] (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) {u : w} (hu : u ∈ W)
    (φ : Formula Sig) :
    (φ.imp φ.dia.box).RelativeTruthD W R I D₀ g u := by
  simp only [relativeTruthD_imp, relativeTruthD_box, relativeTruthD_dia]
  intro h v _ huv
  exact ⟨u, hu, R.symm huv, h⟩

/-- Modal frame correspondence for T (`SetRel.IsRefl ↔ □φ ⊃ φ` valid on `(Set.univ, R)`). -/
theorem isRefl_iff_axiomT (Sig : Type r) [Nonempty Sig] {w : Type u} (R : SetRel w w) :
    R.IsRefl ↔
      ∀ (D : Type v) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w)
        (φ : Formula Sig),
        (∀ x : ℕ, g x ∈ D₀) → ((φ.box).imp φ).RelativeTruthD Set.univ R I D₀ g u := by
  constructor
  · intro hR D I D₀ g u φ _
    exact @axiomT_of_isRefl Sig w D Set.univ R hR I D₀ g u (Set.mem_univ u) φ
  · intro h
    refine ⟨fun u ↦ ?_⟩
    have hT := h PUnit.{v + 1} (fun _ v ↦ {p | (u, v) ∈ R}) Set.univ (fun _ ↦ PUnit.unit) u
      (.atm (Classical.arbitrary Sig) 0 0) (fun _ ↦ Set.mem_univ _)
    simp only [relativeTruthD_imp, relativeTruthD_box, relativeTruthD_atm, Set.mem_univ,
      Set.mem_ofPred_eq] at hT
    exact hT fun _ _ huv ↦ huv

/-- Modal frame correspondence for 4 (`SetRel.IsTrans ↔ □φ ⊃ □□φ` valid on `(Set.univ, R)`). -/
theorem isTrans_iff_axiomFour (Sig : Type r) [Nonempty Sig] {w : Type u} (R : SetRel w w) :
    R.IsTrans ↔
      ∀ (D : Type v) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w)
        (φ : Formula Sig),
        (∀ x : ℕ, g x ∈ D₀) → ((φ.box).imp φ.box.box).RelativeTruthD Set.univ R I D₀ g u := by
  constructor
  · intro hR D I D₀ g u φ _
    exact @axiomFour_of_isTrans Sig w D Set.univ R hR I D₀ g u φ
  · intro h
    refine ⟨fun u v z huv hvz ↦ ?_⟩
    have h4 := h PUnit.{v + 1} (fun _ x ↦ {p | (u, x) ∈ R}) Set.univ (fun _ ↦ PUnit.unit) u
      (.atm (Classical.arbitrary Sig) 0 0) (fun _ ↦ Set.mem_univ _)
    simp only [relativeTruthD_imp, relativeTruthD_box, relativeTruthD_atm, Set.mem_univ,
      Set.mem_ofPred_eq] at h4
    exact h4 (fun _ _ hux ↦ hux) v trivial huv z trivial hvz

/-- Modal frame correspondence for B (`SetRel.IsSymm ↔ φ ⊃ □◇φ` valid on `(Set.univ, R)`). -/
theorem isSymm_iff_axiomB (Sig : Type r) [Nonempty Sig] {w : Type u} (R : SetRel w w) :
    R.IsSymm ↔
      ∀ (D : Type v) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w)
        (φ : Formula Sig),
        (∀ x : ℕ, g x ∈ D₀) → (φ.imp φ.dia.box).RelativeTruthD Set.univ R I D₀ g u := by
  constructor
  · intro hR D I D₀ g u φ _
    exact @axiomB_of_isSymm Sig w D Set.univ R hR I D₀ g u (Set.mem_univ u) φ
  · intro h
    refine ⟨fun u v huv ↦ ?_⟩
    have hB := h PUnit.{v + 1} (fun _ x ↦ {p | x = u}) Set.univ (fun _ ↦ PUnit.unit) u
      (.atm (Classical.arbitrary Sig) 0 0) (fun _ ↦ Set.mem_univ _)
    simp only [relativeTruthD_imp, relativeTruthD_box, relativeTruthD_dia, relativeTruthD_atm,
      Set.mem_univ, true_and, Set.mem_ofPred_eq] at hB
    rcases hB trivial v trivial huv with ⟨z, hvz, rfl⟩
    exact hvz

end FrameCorrespondences

end Papers.arxiv_2607_10880
