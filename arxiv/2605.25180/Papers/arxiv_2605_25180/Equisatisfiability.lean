module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyi Cui, Shrey Tiwari, Rohan Padhye,
   "DateSAT: A Framework for Solving Date and Period Constraints", arXiv:2605.25180v1,
   https://arxiv.org/abs/2605.25180. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25180.Equivalence

/-!
# Direct Equisatisfiability, Interpretability in `𝒯_LIA`, and v2 Witnesses

This module packages direct semantic equisatisfiability and `𝒯_LIA` interpretability results
alongside `Papers.arxiv_2605_25180.Equivalence` (covering the PLDI 2026 / v2 theorems and
examples):

* **Direct `DateSAT#` equisatisfiability**: `equisat_naive` (`thm:equisat-naive`),
  `equisat_epoch_sem` (`thm:equisat-epoch`), `equisat_hybrid_ymd` (`thm:equisat-hybrid-ymd`),
  `equisat_hybrid_epoch` (`thm:equisat-hybrid-epoch`), and `equisat_alphaBeta_sem`
  (`thm:equisat-ab`).
* **Lemma (Interpretability)**: `sharp_interpretability` and `dateSAT_interpretability`, reducing
  `DateSAT#` and full `DateSAT` satisfiability directly to `LIASatisfiable (encode ε ...)`.
* **Witnesses**: `running_example_hybridInitEpoch_witness` and `legal_irc338g_9month_sat`
  (using `Period(0, 9, 0)` per 26 U.S.C. §338(g) and the v2/PLDI revision).
-/

public section

namespace Papers.arxiv_2605_25180

/-! ## Direct Semantic Equisatisfiability of All Encoding Strategies -/

/-- Any encoding strategy `ε` is equisatisfiable with direct Figure 3 `DateSAT#` semantics. -/
theorem equisat_by_strategy {α : Type*} (ε : EncodingStrategy) (C : SharpConstraint α) :
    C.Satisfiable ↔ SatBy ε C :=
  ⟨fun ⟨E, hE, h⟩ ↦ ⟨E, hE, (eval_eq_sem C E ε hE).trans h⟩,
   fun ⟨E, hE, h⟩ ↦ ⟨E, hE, (eval_eq_sem C E ε hE).symm.trans h⟩⟩

/-- Standalone `thm:equisat-naive`: a `DateSAT#` constraint `C` is semantically satisfiable iff it
is satisfiable under the Naive encoding. -/
theorem equisat_naive {α : Type*} (C : SharpConstraint α) :
    C.Satisfiable ↔ SatBy .naive C :=
  equisat_by_strategy .naive C

/-- Standalone `thm:equisat-epoch`: a `DateSAT#` constraint `C` is semantically satisfiable iff it
is satisfiable under the Epoch-based encoding. -/
theorem equisat_epoch_sem {α : Type*} (C : SharpConstraint α) :
    C.Satisfiable ↔ SatBy .epoch C :=
  equisat_by_strategy .epoch C

/-- Standalone `thm:equisat-hybrid-ymd`: a `DateSAT#` constraint `C` is semantically satisfiable
iff it is satisfiable under the `Hybrid_init_ymd` encoding. -/
theorem equisat_hybrid_ymd {α : Type*} (C : SharpConstraint α) :
    C.Satisfiable ↔ SatBy .hybrid C :=
  equisat_by_strategy .hybrid C

/-- Standalone `thm:equisat-hybrid-epoch`: a `DateSAT#` constraint `C` is semantically satisfiable
iff it is satisfiable under the `Hybrid_init_epoch` encoding. -/
theorem equisat_hybrid_epoch {α : Type*} (C : SharpConstraint α) :
    C.Satisfiable ↔ SatBy .hybridInitEpoch C :=
  equisat_by_strategy .hybridInitEpoch C

/-- Standalone `thm:equisat-ab`: a `DateSAT#` constraint `C` is semantically satisfiable iff it is
satisfiable under the Alpha-Beta encoding. -/
theorem equisat_alphaBeta_sem {α : Type*} (C : SharpConstraint α) :
    C.Satisfiable ↔ SatBy .alphaBeta C :=
  equisat_by_strategy .alphaBeta C

/-! ## Lemma (Interpretability in `𝒯_LIA`) -/

/-- **Interpretability (`DateSAT#` in `𝒯_LIA`)**: a well-formed `DateSAT#` constraint `C` is
semantically satisfiable iff `C` is sort-consistent and `encode ε C` is `𝒯_LIA`-satisfiable. -/
theorem sharp_interpretability_iff {α : Type*} (ε : EncodingStrategy) (C : SharpConstraint α)
    (hC : C.WellFormed) :
    C.Satisfiable ↔ C.SortConsistent ∧ LIASatisfiable (encode ε C) :=
  (equisat_by_strategy ε C).trans (satBy_iff_sortConsistent_and_lia ε C hC)

/-- **Interpretability (sort-consistent `DateSAT#`)**: for any well-formed sort-consistent
`DateSAT#` constraint `C` and encoding strategy `ε`, `C` is semantically satisfiable iff
`encode ε C` is `𝒯_LIA`-satisfiable. -/
theorem sharp_interpretability {α : Type*} (ε : EncodingStrategy) (C : SharpConstraint α)
    (hC : C.WellFormed) (hsort : C.SortConsistent) :
    C.Satisfiable ↔ LIASatisfiable (encode ε C) :=
  (sharp_interpretability_iff ε C hC).trans ⟨fun h ↦ h.2, fun h ↦ ⟨hsort, h⟩⟩

/-- Direct `𝒯_LIA` equisatisfiability of Naive encoding against `DateSAT#` semantics. -/
theorem lia_equisat_naive {α : Type*} (C : SharpConstraint α)
    (hC : C.WellFormed) (hsort : C.SortConsistent) :
    C.Satisfiable ↔ LIASatisfiable (encodeNaive C) :=
  sharp_interpretability .naive C hC hsort

/-- Direct `𝒯_LIA` equisatisfiability of Epoch-based encoding against `DateSAT#` semantics. -/
theorem lia_equisat_epoch_sem {α : Type*} (C : SharpConstraint α)
    (hC : C.WellFormed) (hsort : C.SortConsistent) :
    C.Satisfiable ↔ LIASatisfiable (encodeEpoch C) :=
  sharp_interpretability .epoch C hC hsort

/-- Direct `𝒯_LIA` equisatisfiability of `Hybrid_init_ymd` against `DateSAT#` semantics. -/
theorem lia_equisat_hybrid_ymd_sem {α : Type*} (C : SharpConstraint α)
    (hC : C.WellFormed) (hsort : C.SortConsistent) :
    C.Satisfiable ↔ LIASatisfiable (encodeHybrid C) :=
  sharp_interpretability .hybrid C hC hsort

/-- Direct `𝒯_LIA` equisatisfiability of `Hybrid_init_epoch` against `DateSAT#` semantics. -/
theorem lia_equisat_hybrid_epoch_sem {α : Type*} (C : SharpConstraint α)
    (hC : C.WellFormed) (hsort : C.SortConsistent) :
    C.Satisfiable ↔ LIASatisfiable (encodeHybridInitEpoch C) :=
  sharp_interpretability .hybridInitEpoch C hC hsort

/-- Direct `𝒯_LIA` equisatisfiability of Alpha-Beta encoding against `DateSAT#` semantics. -/
theorem lia_equisat_alphaBeta_sem {α : Type*} (C : SharpConstraint α)
    (hC : C.WellFormed) (hsort : C.SortConsistent) :
    C.Satisfiable ↔ LIASatisfiable (encodeAlphaBeta C) :=
  sharp_interpretability .alphaBeta C hC hsort

/-- **Lemma (Interpretability of full `DateSAT` in `𝒯_LIA`)**:
A full `DateSAT` constraint `C` is satisfiable iff its desugaring `desugarConstraint C` is
sort-consistent and `encode ε (desugarConstraint C)` is `𝒯_LIA`-satisfiable. -/
theorem dateSAT_interpretability {α : Type*} (ε : EncodingStrategy) (C : Constraint α) :
    DateSAT.Satisfiable C ↔
      (desugarConstraint C).SortConsistent ∧
        LIASatisfiable (encode ε (desugarConstraint C)) := by
  have hwf : (desugarConstraint C).WellFormed := desugarConstraint_wellFormed C
  exact (desugarConstraint_equisat C).trans
    (sharp_interpretability_iff ε (desugarConstraint C) hwf)

/-- **Lemma (Interpretability for sort-consistent `DateSAT` constraints)**:
Every sort-consistent `DateSAT` constraint `C` is equisatisfiable with the `𝒯_LIA` formula
`encode ε (desugarConstraint C)` for every strategy `ε`. -/
theorem dateSAT_interpretability_of_sortConsistent {α : Type*} (ε : EncodingStrategy)
    (C : Constraint α) (hsort : C.SortConsistent) :
    DateSAT.Satisfiable C ↔ LIASatisfiable (encode ε (desugarConstraint C)) :=
  (dateSAT_interpretability ε C).trans
    ⟨fun h ↦ h.2, fun h ↦ ⟨desugarConstraint_sortConsistent C hsort, h⟩⟩

/-! ## Additional Non-Vacuity Witnesses (`Hybrid_init_epoch` and IRC §338(g) `Period(0, 9, 0)`) -/

/-- Joint non-vacuity witness for `Hybrid_init_epoch` and direct `DateSAT#` interpretability on
the running example `a + Period(1, 2, 15) < b` (`main.tex:565`). -/
theorem running_example_hybridInitEpoch_witness :
    let C : SharpConstraint String :=
      .cmpDate .lt (.addPeriod (.var "a") (.lit 1 2 15)) (.var "b")
    let E : Env String := fun s ↦
      if s = "a" then some (.date ⟨2020, 1, 31⟩)
      else if s = "b" then some (.date ⟨2021, 5, 1⟩)
      else none
    C.WellFormed ∧ C.SortConsistent ∧ C.Closed E ∧
      eval C E .hybridInitEpoch = true ∧ C.Satisfiable ∧
      LIASatisfiable (encodeHybridInitEpoch C) := by
  dsimp only
  have hrun := running_example_all_encodings_witness
  set C : SharpConstraint String :=
    .cmpDate .lt (.addPeriod (.var "a") (.lit 1 2 15)) (.var "b")
  set E : Env String := fun s ↦
    if s = "a" then some (.date ⟨2020, 1, 31⟩)
    else if s = "b" then some (.date ⟨2021, 5, 1⟩)
    else none
  have hwf : C.WellFormed := hrun.1
  have hcl : C.Closed E := hrun.2.1
  have hsort : C.SortConsistent := hcl.sortConsistent
  have heval_naive : eval C E .naive = true := hrun.2.2.1
  have heval_ie : eval C E .hybridInitEpoch = true := by
    rw [eq_hybridInitEpoch C E hcl, heval_naive]
  have hsat : C.Satisfiable :=
    (equisat_hybrid_epoch C).mpr ⟨E, hcl, heval_ie⟩
  have hlia : LIASatisfiable (encodeHybridInitEpoch C) :=
    (lia_equisat_hybrid_epoch_sem C hwf hsort).mp hsat
  exact ⟨hwf, hsort, hcl, heval_ie, hsat, hlia⟩

/-- The U.S. Code Title 26 §338(g) legal constraint using `Period(0, 9, 0)` (9th month after the
acquisition month, matching the statute text at `main.tex:326` and the v2/PLDI revision),
witnessed by `first_buy = |2024, 1, 12|`, `acq_date = |2024, 12, 21|`,
`elec_ddl = |2025, 9, 15|`, and `elec_date = |2025, 5, 26|`. -/
theorem legal_irc338g_9month_sat :
    let statute : Constraint String :=
      .and (.cmpDate .ge (.var "acq_date") (.var "first_buy"))
        (.and (.cmpDate .lt (.var "acq_date") (.addPeriod (.var "first_buy") (.lit 0 12 0)))
          (.and (.cmpInt .eq (.field (.var "elec_ddl") .day) (.lit 15))
            (.and (.cmpInt .eq (.field (.var "elec_ddl") .year)
                (.field (.addPeriod (.var "acq_date") (.lit 0 9 0)) .year))
              (.and (.cmpInt .eq (.field (.var "elec_ddl") .month)
                  (.field (.addPeriod (.var "acq_date") (.lit 0 9 0)) .month))
                (.and (.cmpDate .le (.var "elec_date") (.var "elec_ddl"))
                  (.cmpDate .eq (.var "elec_date")
                    (.addPeriod (.var "first_buy") (.lit 0 0 500))))))))
    statute.SortConsistent ∧ DateSAT.Satisfiable statute ∧
      LIASatisfiable (encode .hybridInitEpoch (desugarConstraint statute)) := by
  dsimp only
  set statute : Constraint String :=
    .and (.cmpDate .ge (.var "acq_date") (.var "first_buy"))
      (.and (.cmpDate .lt (.var "acq_date") (.addPeriod (.var "first_buy") (.lit 0 12 0)))
        (.and (.cmpInt .eq (.field (.var "elec_ddl") .day) (.lit 15))
          (.and (.cmpInt .eq (.field (.var "elec_ddl") .year)
              (.field (.addPeriod (.var "acq_date") (.lit 0 9 0)) .year))
            (.and (.cmpInt .eq (.field (.var "elec_ddl") .month)
                (.field (.addPeriod (.var "acq_date") (.lit 0 9 0)) .month))
              (.and (.cmpDate .le (.var "elec_date") (.var "elec_ddl"))
                (.cmpDate .eq (.var "elec_date")
                  (.addPeriod (.var "first_buy") (.lit 0 0 500))))))))
  have hsort : statute.SortConsistent := by decide
  let E : Env String := fun s ↦
    if s = "first_buy" then some (.date ⟨2024, 1, 12⟩)
    else if s = "acq_date" then some (.date ⟨2024, 12, 21⟩)
    else if s = "elec_ddl" then some (.date ⟨2025, 9, 15⟩)
    else if s = "elec_date" then some (.date ⟨2025, 5, 26⟩)
    else none
  have h12 : addPeriod ⟨⟨2024, 1, 12⟩, by decide⟩ ⟨0, 12, 0⟩ = ⟨⟨2025, 1, 12⟩, by decide⟩ :=
    addPeriod_eq_of_epoch _ _ _ (by decide)
  have h9 : addPeriod ⟨⟨2024, 12, 21⟩, by decide⟩ ⟨0, 9, 0⟩ = ⟨⟨2025, 9, 21⟩, by decide⟩ :=
    addPeriod_eq_of_epoch _ _ _ (by decide)
  have h500 : addPeriod ⟨⟨2024, 1, 12⟩, by decide⟩ ⟨0, 0, 500⟩ = ⟨⟨2025, 5, 26⟩, by decide⟩ :=
    addPeriod_eq_of_epoch _ _ _ (by decide)
  have hE1 : E "first_buy" = some (.date ⟨2024, 1, 12⟩) := rfl
  have hE2 : E "acq_date" = some (.date ⟨2024, 12, 21⟩) := rfl
  have hE3 : E "elec_ddl" = some (.date ⟨2025, 9, 15⟩) := rfl
  have hE4 : E "elec_date" = some (.date ⟨2025, 5, 26⟩) := rfl
  have hsat : DateSAT.Satisfiable statute := by
    refine ⟨E, ?_⟩
    simp only [statute, evalConstraintOpt_and, evalConstraintOpt_cmpDate, evalConstraintOpt_cmpInt,
      evalDateExprOpt_addPeriod, evalDateExprOpt_var, evalIntExprOpt_field, evalIntExprOpt_lit,
      evalPeriodExpr_lit, hE1, hE2, hE3, hE4, bind, Option.bind, Option.map,
      dite_eq_left (by decide : ValidDate ⟨2024, 1, 12⟩),
      dite_eq_left (by decide : ValidDate ⟨2024, 12, 21⟩),
      dite_eq_left (by decide : ValidDate ⟨2025, 9, 15⟩),
      dite_eq_left (by decide : ValidDate ⟨2025, 5, 26⟩), h12, h9, h500,
      CmpOp.eval_lt, CmpOp.eval_le, CmpOp.eval_ge, CmpOp.eval_eq]
    decide
  have hlia : LIASatisfiable (encode .hybridInitEpoch (desugarConstraint statute)) :=
    (dateSAT_interpretability_of_sortConsistent .hybridInitEpoch statute hsort).mp hsat
  exact ⟨hsort, hsat, hlia⟩

end Papers.arxiv_2605_25180
