module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franziskus Wiesnet, "On the Limits of
   Recursive Characterizations in the Refined $A$-Translation", arXiv:2605.20452,
   https://arxiv.org/abs/2605.20452. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Halting.Completeness
public import PaperLib.Computability.Primrec.NormalForm
public import PaperLib.Computability.TMComputable.ComputableEval
public import PaperLib.Computability.TMComputable.UnaryComputable
public import Mathlib.Computability.Reduce
public import Papers.arxiv_2605_20452.DerivationCoding
public import Papers.arxiv_2605_20452.DisjunctionProperty
public import Papers.arxiv_2605_20452.SystemTRepresentability
public import Papers.arxiv_2605_20452.Translations

/-!
# Halting Representability and Undecidability in $\mathsf{PA}^\omega$, $\mathsf{HA}^\omega$,
  and $\mathsf{NA}^\omega$

Kleene normal-form halting formulas `haltingFormulaHA` and `haltingFormulaNA`, well-typed
`Primcodable` formula subtypes (`WellTypedClosedNAForm`, `WellTypedMAForm`,
`WellTypedClosedMAForm`, `WellTypedClosedHAForm`), finitary Turing machine halting representability
(`tmHaltingHA`, `tmHaltingNA`), and undecidability of provability in $\mathsf{PA}^\omega$,
$\mathsf{HA}^\omega$, and $\mathsf{NA}^\omega$ (Smith Theorems 40.1 and 43.4, cited in
`ATrans.tex` Propositions 3.3 and 3.7).

## Main declarations

- `Papers.arxiv_2605_20452.haltingFormulaHA`, `Papers.arxiv_2605_20452.haltingFormulaNA`,
  `Papers.arxiv_2605_20452.haltingFormulaNAWellTyped`,
  `Papers.arxiv_2605_20452.primrec_haltingFormulaHA`,
  `Papers.arxiv_2605_20452.primrec_haltingFormulaNA`,
  `Papers.arxiv_2605_20452.primrec_haltingFormulaNA_wellTyped`, `haltingFormulaNA_bwt`,
  `haltingFormulaNA_nl0`, `haltingFormulaNA_wt`: primitive recursive family of closed
  well-typed $\mathsf{NA}^\omega$-formulas representing `Nat.Partrec.diagonalHaltingSet`.
- `Papers.arxiv_2605_20452.WellTypedClosedNAForm`, `WellTypedMAForm`,
  `WellTypedClosedMAForm`, `WellTypedClosedHAForm`: well-typed `Primcodable` formula subtypes.
- `Papers.arxiv_2605_20452.mem_diagonalHaltingSet_iff_provable_HA`,
  `Papers.arxiv_2605_20452.mem_diagonalHaltingSet_iff_provable_PA`,
  `Papers.arxiv_2605_20452.mem_diagonalHaltingSet_iff_provable_NA`: diagonal halting
  equivalences $\mathsf{PA}^\omega \vdash \tilde{A}_e \iff \mathsf{NA}^\omega \vdash A_e \iff
  e \in K$.
- `Papers.arxiv_2605_20452.tmHaltingHA`, `Papers.arxiv_2605_20452.tmHaltingNA`,
  `Papers.arxiv_2605_20452.tm_halts_iff_provable_PA`,
  `Papers.arxiv_2605_20452.tm_halts_iff_provable_NA`: faithful Turing-machine halting
  reduction from `FinitaryTM.Halts (unaryTape x)` to `Provable .PA` and `Provable .NA`.
- `Papers.arxiv_2605_20452.not_computablePred_provable_wellTypedClosedNAForm_NA`,
  `Papers.arxiv_2605_20452.not_computablePred_provable_wellTypedClosedNAForm_HA`,
  `Papers.arxiv_2605_20452.not_computablePred_provable_wellTypedClosedHAForm_PA`,
  `Papers.arxiv_2605_20452.not_computablePred_provable_wellTypedClosedHAForm_HA`,
  `Papers.arxiv_2605_20452.not_computablePred_provable_PA`,
  `Papers.arxiv_2605_20452.not_computablePred_provable_NA`,
  `Papers.arxiv_2605_20452.not_computablePred_provable_HA`: undecidability of provability in
  $\mathsf{PA}^\omega$, $\mathsf{HA}^\omega$, and $\mathsf{NA}^\omega$.

## Source correspondence

- `ATrans.tex` (`arXiv:2605.20452v3`, Section 3.1, Proposition 3.3,
  lines 697--704; Section 3.2, Proposition 3.7, lines 891--900).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_20452

/-! ### Boolean Reflection and Parametric $\Sigma^0_1$ Formulas -/

private lemma primrecBool_to_term {p : ℕ → Bool} (hp : Primrec p) :
    ∃ t : Term, t.isClosed = true ∧ t.bvarWellTyped = true ∧
      t.typeOf = some (.arrow .nat .bool) ∧
      ∀ n : ℕ, ValidBetaIotaConv (.app t (.numeral n)) (if p n = true then .tt else .ff) := by
  have hnat : Nat.Primrec fun n ↦ if p n = true then 1 else 0 :=
    Primrec.nat_iff.mp (Primrec.ite (Primrec.eq.comp hp (Primrec.const true))
      (Primrec.const 1) (Primrec.const 0))
  obtain ⟨fnT, hfn_cl, hfn_bwt, hfn_ty, hfn_conv⟩ := primrec_representable hnat
  let t : Term := .lam .nat (.app (.app eqNatBoolT (.app fnT (.bvar 0 .nat))) (.numeral 1))
  have hcl : t.isClosed = true := by
    rw [Term.isClosed_def, Term.isClosedAt_lam]
    simp [Term.isClosedAt_mono (Nat.zero_le 1) _ (Term.isClosed_def _ ▸ eqNatBoolT_cl),
      Term.isClosedAt_mono (Nat.zero_le 1) _ (Term.isClosed_def _ ▸ hfn_cl)]
  have hbwt : t.bvarWellTyped = true := by
    simp [t, eqNatBoolT_bwt, hfn_bwt, Term.isClosed_imp_bvarHasType eqNatBoolT_cl,
      Term.isClosed_imp_bvarHasType hfn_cl]
  refine ⟨t, hcl, hbwt, by simp [t, eqNatBoolT_ty, hfn_ty], fun n ↦ ?_⟩
  have h1 := validConv_lam_app_closed (Term.isClosed_numeral n) (Term.typeOf_numeral n) hbwt hcl
  simp only [Term.openTerm_app,
    Term.openTerm_of_noLooseBVar (Term.isClosed_imp_noLooseBVar eqNatBoolT_cl),
    Term.openTerm_of_noLooseBVar (Term.isClosed_imp_noLooseBVar hfn_cl),
    Term.openTerm_of_noLooseBVar (Term.isClosed_imp_noLooseBVar (Term.isClosed_numeral 1)),
    Term.openTerm_bvar, ↓reduceIte] at h1
  have h2 : ValidBetaIotaConv
      (.app (.app eqNatBoolT (.app fnT (.numeral n))) (.numeral 1))
      (.app (.app eqNatBoolT (.numeral (if p n = true then 1 else 0))) (.numeral 1)) :=
    ValidBetaIotaConv.app_left (ValidBetaIotaConv.app_right (hfn_conv n))
  have h3 := eqNatBoolT_conv (if p n = true then 1 else 0) 1
  have heq : (if (if p n = true then 1 else 0) = 1 then Term.tt else .ff) =
      if p n = true then .tt else .ff := by cases p n <;> rfl
  rw [heq] at h3
  exact h1.trans (h2.trans h3)

private lemma formula_bvarWellTyped_gg {A : Formula} (hA : A.bvarWellTyped = true) :
    A.gg.bvarWellTyped = true := by
  induction A with
  | bot => simp
  | atom t =>
    by_cases ht : t = .ff
    · subst ht; simp [Formula.falsehood_def]
    · rw [Formula.gg_atom_of_ne_ff ht]; simpa [Formula.neg_def, Formula.falsehood_def] using hA
  | imp _ _ ihA ihB | and _ _ ihA ihB =>
    simp only [Formula.bvarWellTyped_imp, Formula.bvarWellTyped_and, Bool.and_eq_true] at hA
    simp [ihA hA.1, ihB hA.2]
  | all _ _ ih => simp only [Formula.bvarWellTyped_all] at hA; simp [ih hA]
  | or _ _ ihA ihB =>
    simp only [Formula.bvarWellTyped_or, Bool.and_eq_true] at hA
    simp [Formula.weakOr_def, Formula.neg_def, Formula.falsehood_def, ihA hA.1, ihB hA.2]
  | ex _ _ ih =>
    simp only [Formula.bvarWellTyped_ex] at hA
    simp [Formula.weakEx_def, Formula.neg_def, Formula.falsehood_def, ih hA]

private lemma provable_HA_atom_of_conv_tt {t : Term} (hty : t.typeOf = some .bool)
    (hnl : t.noLooseBVar 0 = true) (hconv : ValidBetaIotaConv t .tt) :
    Provable .HA (.atom t) :=
  (provable_iff _ _).mpr (.conv hty hnl hconv.symm (Formula.top_def ▸ .truth))

private def sigmaBodyTerm (predTerm : Term) (x : ℕ) : Term :=
  .app predTerm (.app (.app pairT (.numeral x)) (.bvar 0 .nat))

/-- Predicate-parameterized $\Sigma^0_1$ formula in $\mathsf{HA}^\omega$:
given a closed term `predTerm : ℕ → 𝔹`, returns `∃_w predTerm(pair x w)`. -/
private def sigmaFormulaHA (predTerm : Term) (x : ℕ) : Formula :=
  .ex .nat (.atom (sigmaBodyTerm predTerm x))

private lemma sigmaFormulaHA_body_spec {predTerm : Term} (hp_cl : predTerm.isClosed = true)
    (hp_bwt : predTerm.bvarWellTyped = true)
    (hp_ty : predTerm.typeOf = some (.arrow .nat .bool)) (x : ℕ) :
    (sigmaBodyTerm predTerm x).isClosedAt 1 = true ∧
      (sigmaBodyTerm predTerm x).bvarWellTyped = true ∧
      (sigmaBodyTerm predTerm x).bvarHasType 0 .nat = true ∧
      (sigmaBodyTerm predTerm x).typeOf = some .bool ∧
      ∀ w : ℕ, ValidBetaIotaConv ((sigmaBodyTerm predTerm x).openTerm 0 (.numeral w))
        (.app predTerm (.numeral (Nat.pair x w))) := by
  have hpt_cl1 : predTerm.isClosedAt 1 = true := Term.isClosedAt_mono (Nat.zero_le 1) _
    (by rwa [← Term.isClosed_def] : predTerm.isClosedAt 0 = true)
  have hp_cl1 : pairT.isClosedAt 1 = true := Term.isClosedAt_mono (Nat.zero_le 1) _
    (Term.isClosed_def _ ▸ pairT_cl)
  refine ⟨?_, ?_, ?_, ?_, fun w ↦ ?_⟩
  · simp [sigmaBodyTerm, hpt_cl1, hp_cl1, Term.isClosedAt_numeral]
  · simp [sigmaBodyTerm, hp_bwt, pairT_bwt]
  · simp [sigmaBodyTerm, Term.isClosed_imp_bvarHasType hp_cl 0 .nat,
      Term.isClosed_imp_bvarHasType pairT_cl 0 .nat,
      Term.isClosed_imp_bvarHasType (Term.isClosed_numeral x) 0 .nat]
  · simp [sigmaBodyTerm, hp_ty, pairT_ty]
  · simp only [sigmaBodyTerm, Term.openTerm_app,
      Term.openTerm_of_noLooseBVar (Term.isClosed_imp_noLooseBVar hp_cl),
      Term.openTerm_of_noLooseBVar (Term.isClosed_imp_noLooseBVar pairT_cl),
      Term.openTerm_of_noLooseBVar (Term.isClosed_imp_noLooseBVar (Term.isClosed_numeral x)),
      Term.openTerm_bvar, ↓reduceIte]
    exact ValidBetaIotaConv.app_right (pairT_conv x w)

private lemma sigmaFormulaHA_spec {predTerm : Term} (hp_cl : predTerm.isClosed = true)
    (hp_bwt : predTerm.bvarWellTyped = true)
    (hp_ty : predTerm.typeOf = some (.arrow .nat .bool)) (x : ℕ) :
    (sigmaFormulaHA predTerm x).isHAForm = true ∧
      (sigmaFormulaHA predTerm x).isClosed = true ∧
      (sigmaFormulaHA predTerm x).bvarWellTyped = true ∧
      (sigmaFormulaHA predTerm x).noLooseBVar 0 = true ∧
      (sigmaFormulaHA predTerm x).WellTyped = true := by
  obtain ⟨hcl1, hbwt, hbv, hty, _⟩ := sigmaFormulaHA_body_spec hp_cl hp_bwt hp_ty x
  refine ⟨by simp [sigmaFormulaHA, hty], ?_, ?_, ?_, ?_⟩
  · rw [Formula.isClosed_def]; simpa [sigmaFormulaHA] using hcl1
  · simp [sigmaFormulaHA, hbwt]
  · simp [sigmaFormulaHA, Term.isClosedAt_imp_noLooseBVar hcl1]
  · simp [sigmaFormulaHA, hbv]

private lemma sigmaFormulaHA_iff_exists {p : ℕ → Bool} {predTerm : Term}
    (hp_cl : predTerm.isClosed = true) (hp_bwt : predTerm.bvarWellTyped = true)
    (hp_ty : predTerm.typeOf = some (.arrow .nat .bool))
    (hp_rep : ∀ k : ℕ, ValidBetaIotaConv (.app predTerm (.numeral k))
      (if p k = true then .tt else .ff)) (x : ℕ) :
    Provable .PA (sigmaFormulaHA predTerm x) ↔ ∃ w : ℕ, p (Nat.pair x w) = true := by
  obtain ⟨hcl1, _, hbv, hty, hconv_w⟩ := sigmaFormulaHA_body_spec hp_cl hp_bwt hp_ty x
  have hnl1 : (sigmaBodyTerm predTerm x).noLooseBVar 1 = true :=
    Term.isClosedAt_imp_noLooseBVar hcl1
  constructor
  · intro hpa
    exact exists_of_provable_PA_ex_nat_atom hbv hnl1 hty
      (fun w ↦ (hconv_w w).trans (hp_rep (Nat.pair x w))) hpa
  · rintro ⟨w, hw⟩
    have hconv : ValidBetaIotaConv ((sigmaBodyTerm predTerm x).openTerm 0 (.numeral w)) .tt := by
      have hr := (hconv_w w).trans (hp_rep (Nat.pair x w))
      simpa [hw] using hr
    have hop_ty : ((sigmaBodyTerm predTerm x).openTerm 0 (.numeral w)).typeOf = some .bool := by
      rw [Term.typeOf_openTerm (Term.typeOf_numeral w) hbv, hty]
    have hop_nl : ((sigmaBodyTerm predTerm x).openTerm 0 (.numeral w)).noLooseBVar 0 = true :=
      Term.noLooseBVar_openTerm (Term.isClosed_imp_noLooseBVar (Term.isClosed_numeral w)) hnl1
    have ha := (provable_iff _ _).mp (provable_HA_atom_of_conv_tt hop_ty hop_nl hconv)
    exact (provable_iff _ _).mpr (Derives.toPA (.existsIntro (Or.inl rfl) (Term.typeOf_numeral w)
      (Term.isClosed_imp_noLooseBVar (Term.isClosed_numeral w)) (by simp [hty])
      (by simpa using hbv) (by simpa using hnl1) (by simp) (by simpa using ha)))

private lemma sigmaFormulaHA_iff_exists_HA {p : ℕ → Bool} {predTerm : Term}
    (hp_cl : predTerm.isClosed = true) (hp_bwt : predTerm.bvarWellTyped = true)
    (hp_ty : predTerm.typeOf = some (.arrow .nat .bool))
    (hp_rep : ∀ k : ℕ, ValidBetaIotaConv (.app predTerm (.numeral k))
      (if p k = true then .tt else .ff)) (x : ℕ) :
    Provable .HA (sigmaFormulaHA predTerm x) ↔ ∃ w : ℕ, p (Nat.pair x w) = true := by
  constructor
  · intro h
    exact (sigmaFormulaHA_iff_exists hp_cl hp_bwt hp_ty hp_rep x).mp
      ((provable_iff _ _).mpr (Derives.toPA ((provable_iff _ _).mp h)))
  · rintro ⟨w, hw⟩
    obtain ⟨hcl1, _, hbv, hty, hconv_w⟩ := sigmaFormulaHA_body_spec hp_cl hp_bwt hp_ty x
    have hnl1 : (sigmaBodyTerm predTerm x).noLooseBVar 1 = true :=
      Term.isClosedAt_imp_noLooseBVar hcl1
    have hconv : ValidBetaIotaConv ((sigmaBodyTerm predTerm x).openTerm 0 (.numeral w)) .tt := by
      have hr := (hconv_w w).trans (hp_rep (Nat.pair x w))
      simpa [hw] using hr
    have hop_ty : ((sigmaBodyTerm predTerm x).openTerm 0 (.numeral w)).typeOf = some .bool := by
      rw [Term.typeOf_openTerm (Term.typeOf_numeral w) hbv, hty]
    have hop_nl : ((sigmaBodyTerm predTerm x).openTerm 0 (.numeral w)).noLooseBVar 0 = true :=
      Term.noLooseBVar_openTerm (Term.isClosed_imp_noLooseBVar (Term.isClosed_numeral w)) hnl1
    have ha := (provable_iff _ _).mp (provable_HA_atom_of_conv_tt hop_ty hop_nl hconv)
    exact (provable_iff _ _).mpr (.existsIntro (Or.inl rfl) (Term.typeOf_numeral w)
      (Term.isClosed_imp_noLooseBVar (Term.isClosed_numeral w)) (by simp [hty])
      (by simpa using hbv) (by simpa using hnl1) (by simp) (by simpa using ha))

/-! ### Kleene Diagonal Halting Formulas and Halting Equivalence -/

private def kleeneDiagBool (k : ℕ) : Bool :=
  decide (Nat.KleeneT k.unpair.1 k.unpair.1 k.unpair.2)

private lemma primrec_kleeneDiagBool : Primrec kleeneDiagBool := by
  have hp : PrimrecPred fun k : ℕ ↦ Nat.KleeneT k.unpair.1 k.unpair.1 k.unpair.2 :=
    Primrec.nat_kleeneT.comp ((Primrec.fst.comp Primrec.unpair).pair
      ((Primrec.fst.comp Primrec.unpair).pair (Primrec.snd.comp Primrec.unpair)))
  exact hp.decide

private noncomputable def kleenePredTerm : Term :=
  Classical.choose (primrecBool_to_term primrec_kleeneDiagBool)

private lemma kleenePredTerm_spec :
    kleenePredTerm.isClosed = true ∧ kleenePredTerm.bvarWellTyped = true ∧
      kleenePredTerm.typeOf = some (.arrow .nat .bool) ∧
      ∀ k : ℕ, ValidBetaIotaConv (.app kleenePredTerm (.numeral k))
        (if kleeneDiagBool k = true then .tt else .ff) :=
  Classical.choose_spec (primrecBool_to_term primrec_kleeneDiagBool)

/-- $\mathsf{HA}^\omega$/$\mathsf{PA}^\omega$ diagonal halting sentence $\tilde{A}_e$ representing
`e ∈ Nat.Partrec.diagonalHaltingSet`. -/
noncomputable def haltingFormulaHA (e : ℕ) : Formula :=
  sigmaFormulaHA kleenePredTerm e

private lemma haltingFormulaHA_spec (e : ℕ) :
    (haltingFormulaHA e).isHAForm = true ∧ (haltingFormulaHA e).isClosed = true ∧
      (haltingFormulaHA e).bvarWellTyped = true ∧ (haltingFormulaHA e).noLooseBVar 0 = true ∧
      (haltingFormulaHA e).WellTyped = true :=
  sigmaFormulaHA_spec kleenePredTerm_spec.1 kleenePredTerm_spec.2.1 kleenePredTerm_spec.2.2.1 e

/-- Closed $\mathsf{NA}^\omega$ diagonal halting sentence $A_e := (\tilde{A}_e)^{\neg\neg}$
representing `e ∈ Nat.Partrec.diagonalHaltingSet`. -/
noncomputable def haltingFormulaNA (e : ℕ) : ClosedNAForm :=
  ⟨(haltingFormulaHA e).gg,
    Formula.isNAForm_gg (haltingFormulaHA_spec e).1,
    Formula.isClosed_def _ ▸ Formula.isClosedAt_gg
      (Formula.isClosed_def _ ▸ (haltingFormulaHA_spec e).2.1)⟩

/-- Every `haltingFormulaNA e` has $\lambda$-well-typed bound variables. -/
lemma haltingFormulaNA_bwt (e : ℕ) : (haltingFormulaNA e).1.bvarWellTyped = true :=
  formula_bvarWellTyped_gg (haltingFormulaHA_spec e).2.2.1

/-- Every `haltingFormulaNA e` has no loose de Bruijn indices. -/
lemma haltingFormulaNA_nl0 (e : ℕ) : (haltingFormulaNA e).1.noLooseBVar 0 = true :=
  Formula.isClosed_imp_noLooseBVar (haltingFormulaNA e).2.2

private lemma formula_wellTyped_gg {A : Formula} (hA : A.WellTyped = true) :
    A.gg.WellTyped = true := by
  induction A with
  | bot => simp
  | atom t =>
    by_cases ht : t = .ff
    · subst ht; rw [← Formula.falsehood_def, Formula.gg_falsehood]
      exact Formula.wellTyped_falsehood
    · rw [Formula.gg_atom_of_ne_ff ht]; simp
  | imp _ _ ihA ihB =>
    simp only [Formula.wellTyped_imp, Bool.and_eq_true] at hA; simp [ihA hA.1, ihB hA.2]
  | and _ _ ihA ihB =>
    simp only [Formula.wellTyped_and, Bool.and_eq_true] at hA; simp [ihA hA.1, ihB hA.2]
  | all _ _ ih =>
    simp only [Formula.wellTyped_all, Bool.and_eq_true] at hA
    simp [Formula.bvarHasType_gg hA.1, ih hA.2]
  | or _ _ ihA ihB =>
    simp only [Formula.wellTyped_or, Bool.and_eq_true] at hA
    simp [Formula.weakOr_def, Formula.neg_def, Formula.falsehood_def, ihA hA.1, ihB hA.2]
  | ex _ _ ih =>
    simp only [Formula.wellTyped_ex, Bool.and_eq_true] at hA
    simp [Formula.weakEx_def, Formula.neg_def, Formula.falsehood_def,
      Formula.bvarHasType_gg hA.1, ih hA.2]

/-- Every `haltingFormulaNA e` has well-typed quantifier binders. -/
lemma haltingFormulaNA_wt (e : ℕ) : (haltingFormulaNA e).1.WellTyped = true :=
  formula_wellTyped_gg (haltingFormulaHA_spec e).2.2.2.2

/-- Every `sigmaFormulaHA predTerm` family is primitive recursive in the index `x : ℕ`. -/
private lemma primrec_sigmaFormulaHA (predTerm : Term) : Primrec (sigmaFormulaHA predTerm) :=
  primrec_formula_ex.comp (Primrec.const Ty.nat) (primrec_formula_atom.comp
    (primrec_term_app.comp (Primrec.const predTerm) (primrec_term_app.comp
      (primrec_term_app.comp (Primrec.const pairT) primrec_term_numeral)
      (Primrec.const (Term.bvar 0 .nat)))))

/-- The halting formula family `haltingFormulaHA : ℕ → Formula` is primitive recursive. -/
theorem primrec_haltingFormulaHA : Primrec haltingFormulaHA :=
  primrec_sigmaFormulaHA kleenePredTerm

/-- The closed negative halting formula family `haltingFormulaNA : ℕ → ClosedNAForm` is primitive
recursive. -/
theorem primrec_haltingFormulaNA : Primrec haltingFormulaNA :=
  primrec_closedNAForm_mk (primrec_formula_gg.comp primrec_haltingFormulaHA)
    fun e ↦ (haltingFormulaNA e).2

/-- Diagonal halting equivalence in $\mathsf{PA}^\omega$:
$e \in K \iff \mathsf{PA}^\omega \vdash \tilde{A}_e$. -/
theorem mem_diagonalHaltingSet_iff_provable_PA (e : ℕ) :
    e ∈ Nat.Partrec.diagonalHaltingSet ↔ Provable .PA (haltingFormulaHA e) := by
  rw [Nat.Partrec.mem_diagonalHaltingSet, Nat.dom_eval_ofNat_iff_exists_kleeneT]
  refine (exists_congr fun w ↦ ?_).trans (sigmaFormulaHA_iff_exists kleenePredTerm_spec.1
    kleenePredTerm_spec.2.1 kleenePredTerm_spec.2.2.1 kleenePredTerm_spec.2.2.2 e).symm
  simp [kleeneDiagBool]

/-- Diagonal halting equivalence in $\mathsf{HA}^\omega$:
$e \in K \iff \mathsf{HA}^\omega \vdash \tilde{A}_e$. -/
theorem mem_diagonalHaltingSet_iff_provable_HA (e : ℕ) :
    e ∈ Nat.Partrec.diagonalHaltingSet ↔ Provable .HA (haltingFormulaHA e) := by
  rw [Nat.Partrec.mem_diagonalHaltingSet, Nat.dom_eval_ofNat_iff_exists_kleeneT]
  refine (exists_congr fun w ↦ ?_).trans (sigmaFormulaHA_iff_exists_HA kleenePredTerm_spec.1
    kleenePredTerm_spec.2.1 kleenePredTerm_spec.2.2.1 kleenePredTerm_spec.2.2.2 e).symm
  simp [kleeneDiagBool]

/-- Diagonal halting equivalence in $\mathsf{NA}^\omega$:
$e \in K \iff \mathsf{NA}^\omega \vdash A_e$. -/
theorem mem_diagonalHaltingSet_iff_provable_NA (e : ℕ) :
    e ∈ Nat.Partrec.diagonalHaltingSet ↔ Provable .NA (haltingFormulaNA e).1 := by
  have hs := haltingFormulaHA_spec e
  exact (mem_diagonalHaltingSet_iff_provable_PA e).trans (goedel_gentzen hs.1 hs.2.2.2.1 hs.2.2.2.2)

/-- Diagonal halting equivalence in $\mathsf{HA}^\omega$ for the negative halting formula $A_e$:
$e \in K \iff \mathsf{HA}^\omega \vdash A_e$. -/
theorem mem_diagonalHaltingSet_iff_provable_HA_of_NA (e : ℕ) :
    e ∈ Nat.Partrec.diagonalHaltingSet ↔ Provable .HA (haltingFormulaNA e).1 := by
  refine (mem_diagonalHaltingSet_iff_provable_NA e).trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (provable_iff _ _).mpr (Derives.toHA ((provable_iff _ _).mp h))
  · exact theorem_NA_of_theorem_HA (haltingFormulaNA e).2.1 h

/-! ### Finitary Turing Machine Halting Representability (Cited in Section 3.1) -/

private def tmHaltsInStepsBool (k : ℕ) : Bool :=
  FinitaryTM.haltsInStepsNat k.unpair.1.unpair.1 k.unpair.1.unpair.2 k.unpair.2

private lemma primrec_tmHaltsInStepsBool : Primrec tmHaltsInStepsBool :=
  FinitaryTM.primrec_haltsInStepsNat.comp
    ((Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).pair
      ((Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).pair
        (Primrec.snd.comp Primrec.unpair)))

private noncomputable def tmPredTerm : Term :=
  Classical.choose (primrecBool_to_term primrec_tmHaltsInStepsBool)

private lemma tmPredTerm_spec :
    tmPredTerm.isClosed = true ∧ tmPredTerm.bvarWellTyped = true ∧
      tmPredTerm.typeOf = some (.arrow .nat .bool) ∧
      ∀ k : ℕ, ValidBetaIotaConv (.app tmPredTerm (.numeral k))
        (if tmHaltsInStepsBool k = true then .tt else .ff) :=
  Classical.choose_spec (primrecBool_to_term primrec_tmHaltsInStepsBool)

/-- $\mathsf{HA}^\omega$/$\mathsf{PA}^\omega$ halting sentence $\tilde{A}_{M,x}$ representing
`M.Halts (unaryTape x)` for a finitary 1-tape Turing machine `M` on unary input `x`. -/
noncomputable def tmHaltingHA {m : ℕ} (M : FinitaryTM m) (x : ℕ) : Formula :=
  sigmaFormulaHA tmPredTerm (Nat.pair (2 * x + m) (encodeFinitaryTM (prependUnaryInputTM M x)))

private lemma tmHaltingHA_spec {m : ℕ} (M : FinitaryTM m) (x : ℕ) :
    (tmHaltingHA M x).isHAForm = true ∧ (tmHaltingHA M x).isClosed = true ∧
      (tmHaltingHA M x).bvarWellTyped = true ∧ (tmHaltingHA M x).noLooseBVar 0 = true ∧
      (tmHaltingHA M x).WellTyped = true :=
  sigmaFormulaHA_spec tmPredTerm_spec.1 tmPredTerm_spec.2.1 tmPredTerm_spec.2.2.1 _

/-- Closed $\mathsf{NA}^\omega$ halting sentence $A_{M,x} := (\tilde{A}_{M,x})^{\neg\neg}$
representing `M.Halts (unaryTape x)`. -/
noncomputable def tmHaltingNA {m : ℕ} (M : FinitaryTM m) (x : ℕ) : ClosedNAForm :=
  ⟨(tmHaltingHA M x).gg,
    Formula.isNAForm_gg (tmHaltingHA_spec M x).1,
    Formula.isClosed_def _ ▸ Formula.isClosedAt_gg
      (Formula.isClosed_def _ ▸ (tmHaltingHA_spec M x).2.1)⟩

/-- Every `tmHaltingNA M x` has $\lambda$-well-typed bound variables. -/
lemma tmHaltingNA_bwt {m : ℕ} (M : FinitaryTM m) (x : ℕ) :
    (tmHaltingNA M x).1.bvarWellTyped = true :=
  formula_bvarWellTyped_gg (tmHaltingHA_spec M x).2.2.1

/-- Every `tmHaltingNA M x` has well-typed quantifier binders. -/
lemma tmHaltingNA_wt {m : ℕ} (M : FinitaryTM m) (x : ℕ) :
    (tmHaltingNA M x).1.WellTyped = true :=
  formula_wellTyped_gg (tmHaltingHA_spec M x).2.2.2.2

/-- Finitary Turing machine halting representability in $\mathsf{PA}^\omega$ (`ATrans.tex:697`):
$M$ halts on unary input $x$ iff $\mathsf{PA}^\omega \vdash \tilde{A}_{M,x}$. -/
theorem tm_halts_iff_provable_PA {m : ℕ} (M : FinitaryTM m) (x : ℕ) :
    M.Halts (unaryTape x) ↔ Provable .PA (tmHaltingHA M x) := by
  rw [← prependUnaryInputTM_halts_iff, ← (prependUnaryInputTM M x).haltsOnBlank_iff_halts,
    FinitaryTM.haltsOnBlank_iff]
  refine (exists_congr fun t ↦ ?_).trans (sigmaFormulaHA_iff_exists tmPredTerm_spec.1
    tmPredTerm_spec.2.1 tmPredTerm_spec.2.2.1 tmPredTerm_spec.2.2.2 _).symm
  rw [tmHaltsInStepsBool, Nat.unpair_pair, Nat.unpair_pair,
    FinitaryTM.haltsInStepsNat_eq_true_iff, decodeFinitaryTM_encodeFinitaryTM]

/-- Finitary Turing machine halting representability in $\mathsf{NA}^\omega$ (`ATrans.tex:699`):
$M$ halts on unary input $x$ iff $\mathsf{NA}^\omega \vdash A_{M,x}$. -/
theorem tm_halts_iff_provable_NA {m : ℕ} (M : FinitaryTM m) (x : ℕ) :
    M.Halts (unaryTape x) ↔ Provable .NA (tmHaltingNA M x).1 := by
  have hs := tmHaltingHA_spec M x
  exact (tm_halts_iff_provable_PA M x).trans (goedel_gentzen hs.1 hs.2.2.2.1 hs.2.2.2.2)

/-! ### Well-Typed `Primcodable` Formula Subtypes and Provability Undecidability -/

/-- Closed well-typed formulas of $\mathsf{NA}^\omega$ (`ATrans.tex` Definitions 2.3 and 2.5). -/
abbrev WellTypedClosedNAForm : Type :=
  {A : Formula //
    A.isNAForm = true ∧ A.isClosed = true ∧ A.WellTyped = true ∧ A.bvarWellTyped = true}

/-- Locally closed well-typed formulas of $\mathsf{MA}^\omega$. -/
abbrev WellTypedMAForm : Type :=
  {A : Formula //
    A.isMAForm = true ∧ A.noLooseBVar 0 = true ∧ A.WellTyped = true ∧ A.bvarWellTyped = true}

/-- Closed well-typed formulas of $\mathsf{MA}^\omega$. -/
abbrev WellTypedClosedMAForm : Type :=
  {A : Formula //
    A.isMAForm = true ∧ A.isClosed = true ∧ A.WellTyped = true ∧ A.bvarWellTyped = true}

/-- Closed well-typed formulas of $\mathsf{HA}^\omega$ / $\mathsf{PA}^\omega$. -/
abbrev WellTypedClosedHAForm : Type :=
  {A : Formula //
    A.isHAForm = true ∧ A.isClosed = true ∧ A.WellTyped = true ∧ A.bvarWellTyped = true}

/-- Effective `Primcodable` instance on `WellTypedClosedNAForm`. -/
instance instPrimcodableWellTypedClosedNAForm : Primcodable WellTypedClosedNAForm :=
  Primcodable.subtype (PrimrecPred.and
    (Primrec.eq.comp primrec_formula_isNAForm (Primrec.const true))
    (PrimrecPred.and
      (Primrec.eq.comp primrec_formula_isClosed (Primrec.const true))
      (PrimrecPred.and
        (Primrec.eq.comp primrec_formula_wellTyped (Primrec.const true))
        (Primrec.eq.comp primrec_formula_bvarWellTyped (Primrec.const true)))))

/-- Effective `Primcodable` instance on `WellTypedMAForm`. -/
instance instPrimcodableWellTypedMAForm : Primcodable WellTypedMAForm :=
  Primcodable.subtype (PrimrecPred.and
    (Primrec.eq.comp primrec_formula_isMAForm (Primrec.const true))
    (PrimrecPred.and
      ((Primrec.eq.comp (primrec_formula_noLooseBVar.comp (Primrec.const 0) Primrec.id)
        (Primrec.const true)))
      (PrimrecPred.and
        (Primrec.eq.comp primrec_formula_wellTyped (Primrec.const true))
        (Primrec.eq.comp primrec_formula_bvarWellTyped (Primrec.const true)))))

/-- Effective `Primcodable` instance on `WellTypedClosedMAForm`. -/
instance instPrimcodableWellTypedClosedMAForm : Primcodable WellTypedClosedMAForm :=
  Primcodable.subtype (PrimrecPred.and
    (Primrec.eq.comp primrec_formula_isMAForm (Primrec.const true))
    (PrimrecPred.and
      (Primrec.eq.comp primrec_formula_isClosed (Primrec.const true))
      (PrimrecPred.and
        (Primrec.eq.comp primrec_formula_wellTyped (Primrec.const true))
        (Primrec.eq.comp primrec_formula_bvarWellTyped (Primrec.const true)))))

/-- Effective `Primcodable` instance on `WellTypedClosedHAForm`. -/
instance instPrimcodableWellTypedClosedHAForm : Primcodable WellTypedClosedHAForm :=
  Primcodable.subtype (PrimrecPred.and
    (Primrec.eq.comp primrec_formula_isHAForm (Primrec.const true))
    (PrimrecPred.and
      (Primrec.eq.comp primrec_formula_isClosed (Primrec.const true))
      (PrimrecPred.and
        (Primrec.eq.comp primrec_formula_wellTyped (Primrec.const true))
        (Primrec.eq.comp primrec_formula_bvarWellTyped (Primrec.const true)))))

/-- Coercion from `WellTypedClosedNAForm` to `Formula` is primitive recursive. -/
theorem primrec_wellTypedClosedNAForm_val :
    Primrec (Subtype.val : WellTypedClosedNAForm → Formula) := Primrec.subtype_val

/-- Coercion from `WellTypedMAForm` to `Formula` is primitive recursive. -/
theorem primrec_wellTypedMAForm_val :
    Primrec (Subtype.val : WellTypedMAForm → Formula) := Primrec.subtype_val

/-- Coercion from `WellTypedClosedMAForm` to `Formula` is primitive recursive. -/
theorem primrec_wellTypedClosedMAForm_val :
    Primrec (Subtype.val : WellTypedClosedMAForm → Formula) := Primrec.subtype_val

/-- Coercion from `WellTypedClosedHAForm` to `Formula` is primitive recursive. -/
theorem primrec_wellTypedClosedHAForm_val :
    Primrec (Subtype.val : WellTypedClosedHAForm → Formula) := Primrec.subtype_val

/-- Constructing a `WellTypedClosedNAForm` from primitive recursive data is primitive recursive. -/
theorem primrec_wellTypedClosedNAForm_mk {α : Type*} [Primcodable α] {f : α → Formula}
    (hf : Primrec f) (h : ∀ a, (f a).isNAForm = true ∧ (f a).isClosed = true ∧
      (f a).WellTyped = true ∧ (f a).bvarWellTyped = true) :
    Primrec fun a ↦ (⟨f a, h a⟩ : WellTypedClosedNAForm) :=
  Primrec.encode_iff.1 ((Primrec.encode.comp hf).of_eq fun _ ↦ rfl)

/-- Constructing a `WellTypedMAForm` from primitive recursive data is primitive recursive. -/
theorem primrec_wellTypedMAForm_mk {α : Type*} [Primcodable α] {f : α → Formula} (hf : Primrec f)
    (h : ∀ a, (f a).isMAForm = true ∧ (f a).noLooseBVar 0 = true ∧
      (f a).WellTyped = true ∧ (f a).bvarWellTyped = true) :
    Primrec fun a ↦ (⟨f a, h a⟩ : WellTypedMAForm) :=
  Primrec.encode_iff.1 ((Primrec.encode.comp hf).of_eq fun _ ↦ rfl)

/-- Constructing a `WellTypedClosedMAForm` from primitive recursive data is primitive recursive. -/
theorem primrec_wellTypedClosedMAForm_mk {α : Type*} [Primcodable α] {f : α → Formula}
    (hf : Primrec f) (h : ∀ a, (f a).isMAForm = true ∧ (f a).isClosed = true ∧
      (f a).WellTyped = true ∧ (f a).bvarWellTyped = true) :
    Primrec fun a ↦ (⟨f a, h a⟩ : WellTypedClosedMAForm) :=
  Primrec.encode_iff.1 ((Primrec.encode.comp hf).of_eq fun _ ↦ rfl)

/-- Constructing a `WellTypedClosedHAForm` from primitive recursive data is primitive recursive. -/
theorem primrec_wellTypedClosedHAForm_mk {α : Type*} [Primcodable α] {f : α → Formula}
    (hf : Primrec f) (h : ∀ a, (f a).isHAForm = true ∧ (f a).isClosed = true ∧
      (f a).WellTyped = true ∧ (f a).bvarWellTyped = true) :
    Primrec fun a ↦ (⟨f a, h a⟩ : WellTypedClosedHAForm) :=
  Primrec.encode_iff.1 ((Primrec.encode.comp hf).of_eq fun _ ↦ rfl)

/-- Closed well-typed $\mathsf{NA}^\omega$ diagonal halting sentence `haltingFormulaNA e`. -/
noncomputable def haltingFormulaNAWellTyped (e : ℕ) : WellTypedClosedNAForm :=
  ⟨(haltingFormulaNA e).1, (haltingFormulaNA e).2.1, (haltingFormulaNA e).2.2,
    haltingFormulaNA_wt e, haltingFormulaNA_bwt e⟩

/-- The well-typed diagonal halting family `haltingFormulaNAWellTyped` is primitive recursive. -/
theorem primrec_haltingFormulaNA_wellTyped : Primrec haltingFormulaNAWellTyped :=
  primrec_wellTypedClosedNAForm_mk (primrec_closedNAForm_val.comp primrec_haltingFormulaNA)
    fun e ↦ (haltingFormulaNAWellTyped e).2

/-- Closed well-typed $\mathsf{HA}^\omega$/$\mathsf{PA}^\omega$ diagonal halting sentence. -/
noncomputable def haltingFormulaHAWellTyped (e : ℕ) : WellTypedClosedHAForm :=
  ⟨haltingFormulaHA e, (haltingFormulaHA_spec e).1, (haltingFormulaHA_spec e).2.1,
    (haltingFormulaHA_spec e).2.2.2.2, (haltingFormulaHA_spec e).2.2.1⟩

/-- The well-typed diagonal halting family `haltingFormulaHAWellTyped` is primitive recursive. -/
theorem primrec_haltingFormulaHA_wellTyped : Primrec haltingFormulaHAWellTyped :=
  primrec_wellTypedClosedHAForm_mk primrec_haltingFormulaHA fun e ↦ (haltingFormulaHAWellTyped e).2

private lemma not_computablePred_of_halting_reduction {α : Type*} [Primcodable α]
    {q : α → Prop} {f : ℕ → α} (hf : Primrec f)
    (hiff : ∀ e : ℕ, e ∈ Nat.Partrec.diagonalHaltingSet ↔ q (f e)) : ¬ ComputablePred q :=
  fun hq ↦ Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_computablePred
    ((ComputablePred.computable_of_manyOneReducible (ManyOneReducible.mk q hf.to_comp) hq).of_eq
      fun e ↦ (hiff e).symm)

/-- Theorem 40.1 (Smith) for $\mathsf{PA}^\omega$ on `WellTypedClosedHAForm`: provability in
$\mathsf{PA}^\omega$ is undecidable on closed well-typed $\mathsf{PA}^\omega$-formulas. -/
theorem not_computablePred_provable_wellTypedClosedHAForm_PA :
    ¬ ComputablePred fun A : WellTypedClosedHAForm ↦ Provable .PA A.1 :=
  not_computablePred_of_halting_reduction primrec_haltingFormulaHA_wellTyped
    mem_diagonalHaltingSet_iff_provable_PA

/-- Theorem 40.1 (Smith) for $\mathsf{PA}^\omega$: provability in $\mathsf{PA}^\omega$ is
undecidable. -/
theorem not_computablePred_provable_PA : ¬ ComputablePred (Provable .PA) :=
  fun h ↦ not_computablePred_provable_wellTypedClosedHAForm_PA
    (ComputablePred.computable_of_manyOneReducible
      (ManyOneReducible.mk (Provable .PA) primrec_wellTypedClosedHAForm_val.to_comp) h)

/-- Provability in $\mathsf{NA}^\omega$ restricted to `WellTypedClosedNAForm` is undecidable. -/
theorem not_computablePred_provable_wellTypedClosedNAForm_NA :
    ¬ ComputablePred fun A : WellTypedClosedNAForm ↦ Provable .NA A.1 :=
  not_computablePred_of_halting_reduction primrec_haltingFormulaNA_wellTyped
    mem_diagonalHaltingSet_iff_provable_NA

/-- Provability in $\mathsf{NA}^\omega$ restricted to `ClosedNAForm` is undecidable. -/
theorem not_computablePred_provable_closedNAForm_NA :
    ¬ ComputablePred fun A : ClosedNAForm ↦ Provable .NA A.1 :=
  fun h ↦ not_computablePred_provable_wellTypedClosedNAForm_NA
    (ComputablePred.computable_of_manyOneReducible
      (ManyOneReducible.mk (fun A : ClosedNAForm ↦ Provable .NA A.1)
        (primrec_closedNAForm_mk primrec_wellTypedClosedNAForm_val
          fun A ↦ ⟨A.2.1, A.2.2.1⟩).to_comp) h)

/-- Theorem 40.1 (Smith) for $\mathsf{NA}^\omega$: provability in $\mathsf{NA}^\omega$ is
undecidable. -/
theorem not_computablePred_provable_NA : ¬ ComputablePred (Provable .NA) :=
  fun h ↦ not_computablePred_provable_wellTypedClosedNAForm_NA
    (ComputablePred.computable_of_manyOneReducible
      (ManyOneReducible.mk (Provable .NA) primrec_wellTypedClosedNAForm_val.to_comp) h)

/-- Provability in $\mathsf{HA}^\omega$ restricted to `WellTypedClosedNAForm` is undecidable. -/
theorem not_computablePred_provable_wellTypedClosedNAForm_HA :
    ¬ ComputablePred fun A : WellTypedClosedNAForm ↦ Provable .HA A.1 :=
  not_computablePred_of_halting_reduction primrec_haltingFormulaNA_wellTyped
    mem_diagonalHaltingSet_iff_provable_HA_of_NA

/-- Provability in $\mathsf{HA}^\omega$ restricted to `ClosedNAForm` is undecidable. -/
theorem not_computablePred_provable_closedNAForm_HA :
    ¬ ComputablePred fun A : ClosedNAForm ↦ Provable .HA A.1 :=
  fun h ↦ not_computablePred_provable_wellTypedClosedNAForm_HA
    (ComputablePred.computable_of_manyOneReducible
      (ManyOneReducible.mk (fun A : ClosedNAForm ↦ Provable .HA A.1)
        (primrec_closedNAForm_mk primrec_wellTypedClosedNAForm_val
          fun A ↦ ⟨A.2.1, A.2.2.1⟩).to_comp) h)

/-- Provability in $\mathsf{HA}^\omega$ restricted to `WellTypedClosedHAForm` is undecidable. -/
theorem not_computablePred_provable_wellTypedClosedHAForm_HA :
    ¬ ComputablePred fun A : WellTypedClosedHAForm ↦ Provable .HA A.1 :=
  not_computablePred_of_halting_reduction primrec_haltingFormulaHA_wellTyped
    mem_diagonalHaltingSet_iff_provable_HA

/-- Provability in $\mathsf{HA}^\omega$ is undecidable. -/
theorem not_computablePred_provable_HA : ¬ ComputablePred (Provable .HA) :=
  fun h ↦ not_computablePred_provable_wellTypedClosedHAForm_HA
    (ComputablePred.computable_of_manyOneReducible
      (ManyOneReducible.mk (Provable .HA) primrec_wellTypedClosedHAForm_val.to_comp) h)

end Papers.arxiv_2605_20452
