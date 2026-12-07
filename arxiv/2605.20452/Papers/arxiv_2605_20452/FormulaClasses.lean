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

public import Papers.arxiv_2605_20452.Translations

/-!
# Case Distinction, Refined Formula Classes, and Proof-Theoretic Properties

Prime formulas $\mathcal{P}$, case-distinction class $\mathcal{Q}$ (Def. 3.1), case-distinction
derivability (`lem:Qprop`), refined classes $\mathcal{Q}_{\mathbf{F}}, \mathcal{D}, \mathcal{G},
\mathcal{R}, \mathcal{I}$ (`defi:DGRI`), their $\mathsf{MA}^\omega$-properties (`lem:set_props`),
and Remark 3.6 (`Remark:AddST`).

## Main declarations

- `Formula.isPrimePos`, `Formula.isQClass`, `Formula.isQClass_imp_isNAForm`: Definition 3.1.
- `derives_Qprop`, `lemma_Qprop`: case-distinction lemma (`lem:Qprop`, Lemma 3.2).
- `Formula.isQFClass`, `DGRIKind`, `Formula.inDGRI`, `Formula.isDefinite`, `Formula.isGoal`,
  `Formula.isRelevant`, `Formula.isIrrelevant`, `Formula.isRelevant_imp_isDefinite`,
  `Formula.isIrrelevant_imp_isGoal`: Definition 3.4 and inclusions.
- `{derives,provable}_{definite,goal,relevant,irrelevant}_prop`: Lemma 3.5 (`lem:set_props`).
- `counterexampleS`, `counterexampleT`, `remark_addST_not_definite`, `derives_remark_addST`,
  `remark_addST_provable`, `remark_addST_definite_of_top`, `remark_addST_definite_of_bool`,
  `remark_addST_witness`: Remark 3.6 (`Remark:AddST`).

## Source correspondence

- `ATrans.tex` (`arXiv:2605.20452v3`, Sections 3.1--3.2).

## Formalization Notes

- In `ATrans.tex` (`arXiv:2605.20452v3`, Remark 3.6, lines 865--870), $S \to T \notin \mathcal{D}$
  is stated for any prime $A \neq \bot, \mathbf{F}$. Under Defs. 3.1 and 3.4, $S \to T \in
  \mathcal{D}$ whenever $A = \mathbf{T}$ ($\mathbf{T} \in \mathcal{R}$) or $x : \mathbb{B}$
  ($\forall_x A \in \mathcal{D} \cap \mathcal{Q}_{\mathbf{F}}$); requiring $\tau \neq \mathbb{B}$
  and $t \neq \mathsf{tt}$ yields the sharp iff characterization (`remark_addST_not_definite_iff`,
  `remark_addST_not_definite`, `remark_addST_provable`) with boundary lemmas
  `remark_addST_definite_of_{top,bool}`.
-/

public section

namespace Papers.arxiv_2605_20452

/-! ### Depth and Locally-Nameless Helpers -/

private def formulaDepth : Formula → ℕ
  | .bot | .atom _ => 0 | .all _ A | .ex _ A => formulaDepth A + 1
  | .imp A B | .and A B | .or A B => max (formulaDepth A) (formulaDepth B) + 1
private lemma formulaDepth_openFormula (k : ℕ) (u : Term) (A : Formula) :
    formulaDepth (A.openFormula k u) = formulaDepth A := by
  induction A generalizing k <;> simp_all [formulaDepth]
@[elab_as_elim]
private theorem formula_depth_rec {P : Formula → Prop}
    (h : ∀ A, (∀ B, formulaDepth B < formulaDepth A → P B) → P A) (A : Formula) : P A :=
  let rec go : ∀ n B, formulaDepth B ≤ n → P B
    | 0, B, _ => h B fun _ hC ↦ absurd hC (by omega)
    | n + 1, B, _ => h B fun C hC ↦ go n C (by omega)
  go (formulaDepth A) A (Nat.le_refl _)
private lemma noLooseBVar_substBot {k : ℕ} {S A : Formula}
    (hS : S.noLooseBVar 0 = true) (hA : A.noLooseBVar k = true) :
    (A.substBot S).noLooseBVar k = true := by
  induction A generalizing k with
  | bot => simp only [Formula.substBot_bot]; exact Formula.noLooseBVar_mono (Nat.zero_le k) S hS
  | _ => simp_all
private lemma wellTyped_substBot {S A : Formula}
    (hSnl : S.noLooseBVar 0 = true) (hSwt : S.WellTyped = true) (hA : A.WellTyped = true) :
    (A.substBot S).WellTyped = true := by
  induction A with
  | bot => simp [hSwt]
  | all _ _ ih | ex _ _ ih =>
    simp only [Formula.wellTyped_all, Formula.wellTyped_ex, Bool.and_eq_true] at hA
    simp [Formula.bvarHasType_substBot
      (fun _ ↦ formula_bvarHasType_of_noLooseBVar (Nat.zero_le _) hSnl) hA.1, ih hA.2]
  | _ => simp_all
private lemma isNAForm_openFormula_iff {k : ℕ} {u : Term} {τ : Ty} (hu : u.typeOf = some τ)
    {A : Formula} (hbv : A.bvarHasType k τ = true) : (A.openFormula k u).isNAForm = A.isNAForm :=
  by induction A generalizing k <;> simp_all [Term.typeOf_openTerm]
private lemma isMAForm_openFormula_iff {k : ℕ} {u : Term} {τ : Ty} (hu : u.typeOf = some τ)
    {A : Formula} (hbv : A.bvarHasType k τ = true) : (A.openFormula k u).isMAForm = A.isMAForm :=
  by induction A generalizing k <;> simp_all [Term.typeOf_openTerm]
private lemma bvarHasType_openFormula_of_ne {k m : ℕ} {u : Term} {σ : Ty} (hne : m ≠ k)
    (hu : u.noLooseBVar 0 = true) {A : Formula} :
    (A.openFormula m u).bvarHasType k σ = A.bvarHasType k σ := by
  have ht : ∀ {k m} (t : Term), m ≠ k →
      (t.openTerm m u).bvarHasType k σ = t.bvarHasType k σ := by
    intro k m t hne; induction t generalizing k m with
    | bvar i _ =>
      by_cases h : i = m; · subst h; simp [hne, bvarHasType_of_noLooseBVar (Nat.zero_le k) hu]
      · simp [h]
    | lam _ _ ih => simpa using ih (Nat.succ_ne_succ_iff.mpr hne)
    | _ => simp_all
  induction A generalizing k m with
  | atom t => simpa using ht t hne
  | all _ _ ih | ex _ _ ih => simpa using ih (Nat.succ_ne_succ_iff.mpr hne)
  | _ => simp_all
private lemma openFormula_comm_of_ne {k m : ℕ} {u v : Term} (hne : k ≠ m)
    (hu : u.noLooseBVar 0 = true) (hv : v.noLooseBVar 0 = true) (A : Formula) :
    (A.openFormula k u).openFormula m v = (A.openFormula m v).openFormula k u := by
  have ho {w : Term} (hw : w.noLooseBVar 0 = true) (j r) : w.openTerm j r = w :=
    Term.openTerm_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le j) w hw)
  have ht : ∀ {k m} (t : Term), k ≠ m →
      (t.openTerm k u).openTerm m v = (t.openTerm m v).openTerm k u := by
    intro k m t hne; induction t generalizing k m with
    | bvar i _ =>
      by_cases hk : i = k; · subst hk; simp [hne, ho hu]
      · by_cases hm : i = m
        · subst hm; simp [hne.symm, ho hv]
        · simp [hk, hm]
    | lam _ _ ih => simpa using ih (Nat.succ_ne_succ_iff.mpr hne)
    | _ => simp_all
  induction A generalizing k m with
  | atom t => simpa using ht t hne
  | all _ _ ih | ex _ _ ih => simpa using ih (Nat.succ_ne_succ_iff.mpr hne)
  | _ => simp_all
private lemma openTerm_fvar_eq_tt_iff {k x : ℕ} {τ : Ty} (t : Term) :
    t.openTerm k (.fvar x τ) = .tt ↔ t = .tt := by
  cases t <;> simp [Term.openTerm_bvar]; split <;> simp
private lemma bvarHasType_substBot_falsehood {k : ℕ} {τ : Ty} (A : Formula) :
    (A.substBot .falsehood).bvarHasType k τ = A.bvarHasType k τ := by
  induction A generalizing k <;> simp_all [Formula.falsehood_def]

/-! ### Prime Formulas $\mathcal{P}$ and Case-Distinction Class $\mathcal{Q}$ (Definition 3.1) -/

namespace Formula

/-- Checks whether `A` belongs to $\mathcal{P}$ ($\mathsf{at}(t)$ with $t : \mathbb{B}$). -/
def isPrimePos : Formula → Bool | atom t => decide (t.typeOf = some .bool) | _ => false
@[simp] lemma isPrimePos_bot : bot.isPrimePos = false := by simp [isPrimePos]
@[simp] lemma isPrimePos_atom (t) :
    (atom t).isPrimePos = decide (t.typeOf = some .bool) := by simp [isPrimePos]
@[simp] lemma isPrimePos_imp (A B) : (imp A B).isPrimePos = false := by simp [isPrimePos]
@[simp] lemma isPrimePos_and (A B) : (and A B).isPrimePos = false := by simp [isPrimePos]
@[simp] lemma isPrimePos_all (τ A) : (all τ A).isPrimePos = false := by simp [isPrimePos]
@[simp] lemma isPrimePos_or (A B) : (or A B).isPrimePos = false := by simp [isPrimePos]
@[simp] lemma isPrimePos_ex (τ A) : (ex τ A).isPrimePos = false := by simp [isPrimePos]
@[simp] lemma isPrimePos_top : top.isPrimePos = true := by simp [top_def]
@[simp] lemma isPrimePos_falsehood : falsehood.isPrimePos = true := by simp [falsehood_def]

/-- Checks whether `A` belongs to $\mathcal{Q}$: $\mathcal{P}$ closed under $\to$, $\wedge$, and
Boolean $\forall_b A(b)$ (with `bvar 0 : .bool`). -/
def isQClass : Formula → Bool
  | bot | or _ _ | ex _ _ => false | atom t => decide (t.typeOf = some .bool)
  | imp A B | and A B => A.isQClass && B.isQClass
  | all τ A => decide (τ = .bool) && A.bvarHasType 0 .bool &&
      (A.openFormula 0 .tt).isQClass && (A.openFormula 0 .ff).isQClass
termination_by A => formulaDepth A
decreasing_by
  all_goals solve
    | (rw [formulaDepth_openFormula]; simp [formulaDepth])
    | simp [formulaDepth]
    | (simp [formulaDepth]; omega)
@[simp] lemma isQClass_bot : bot.isQClass = false := by rw [isQClass]
@[simp] lemma isQClass_atom (t) :
    (atom t).isQClass = decide (t.typeOf = some .bool) := by rw [isQClass]
@[simp] lemma isQClass_imp (A B) :
    (imp A B).isQClass = (A.isQClass && B.isQClass) := by rw [isQClass]
@[simp] lemma isQClass_and (A B) :
    (and A B).isQClass = (A.isQClass && B.isQClass) := by rw [isQClass]
@[simp] lemma isQClass_all (τ A) : (all τ A).isQClass = (decide (τ = .bool) &&
    A.bvarHasType 0 .bool && (A.openFormula 0 .tt).isQClass &&
    (A.openFormula 0 .ff).isQClass) := by rw [isQClass]
@[simp] lemma isQClass_or (A B) : (or A B).isQClass = false := by rw [isQClass]
@[simp] lemma isQClass_ex (τ A) : (ex τ A).isQClass = false := by rw [isQClass]
@[simp] lemma isQClass_top : top.isQClass = true := by simp [top_def]
@[simp] lemma isQClass_falsehood : falsehood.isQClass = true := by simp [falsehood_def]

/-- Every formula in $\mathcal{Q}$ belongs to $\mathsf{Form}_{\mathsf{NA}^\omega}$. -/
theorem isQClass_imp_isNAForm {A : Formula} (hA : A.isQClass = true) : A.isNAForm = true := by
  induction A using formula_depth_rec with | h A ih => cases A with
  | atom _ => simpa using hA
  | imp B C =>
    simp only [isQClass_imp, isNAForm_imp, Bool.and_eq_true] at hA ⊢
    exact ⟨ih B (by simp [formulaDepth]; omega) hA.1, ih C (by simp [formulaDepth]; omega) hA.2⟩
  | and B C =>
    simp only [isQClass_and, isNAForm_and, Bool.and_eq_true] at hA ⊢
    exact ⟨ih B (by simp [formulaDepth]; omega) hA.1, ih C (by simp [formulaDepth]; omega) hA.2⟩
  | all τ B =>
    simp only [isQClass_all, Bool.and_eq_true, decide_eq_true_eq] at hA
    have hna := ih (B.openFormula 0 .tt)
      (by simp [formulaDepth_openFormula, formulaDepth]) hA.1.2
    rwa [isNAForm_openFormula_iff (u := .tt) (τ := .bool) (by simp) hA.1.1.2,
      ← isNAForm_all] at hna
  | _ => simp at hA

end Formula

private lemma hasFormula_of_isNAForm (sys : System) {A : Formula} (hA : A.isNAForm = true) :
    sys.HasFormula A = true := by
  cases sys with
  | NA => simpa using hA
  | MA => simpa using Formula.isNAForm_imp_isMAForm hA
  | HA | PA => simpa using Formula.isNAForm_imp_isHAForm hA

/-! ### Case Distinction for $\mathcal{Q}$ (Lemma 3.2) -/

private lemma ValidSys.allI_fresh {sys : System} {Γ : List Formula} {τ : Ty} {A : Formula}
    (vAll : ValidSys sys (.all τ A))
    (h : ∀ x : ℕ, x = freshVar (A :: Γ) → Derives sys Γ (A.openFormula 0 (.fvar x τ))) :
    Derives sys Γ (.all τ A) :=
  vAll.allI (freshVar_spec List.mem_cons_self τ)
    (fun _ hD ↦ freshVar_spec (List.mem_cons_of_mem _ hD) τ) (h (freshVar (A :: Γ)) rfl)
private lemma ValidSys.neg_impIntro {sys : System} {Γ : List Formula} {P : Formula}
    (vP : ValidSys sys P) (h : Derives sys (P :: Γ) .falsehood) : Derives sys Γ (.neg P) :=
  Formula.neg_def P ▸ vP.impIntro h
private lemma ValidSys.neg_elim {sys : System} {Γ : List Formula} {P : Formula}
    (h1 : Derives sys Γ (.neg P)) (h2 : Derives sys Γ P) : Derives sys Γ .falsehood :=
  .impElim (Formula.neg_def P ▸ h1) h2
private lemma ValidSys.of_open0 {sys : System} {u : Term} {τ : Ty} {A : Formula}
    (hu : u.typeOf = some τ) (hunl : u.noLooseBVar 0 = true) (hbv : A.bvarHasType 0 τ = true)
    (hA : sys.HasFormula A = true) (hnl : A.noLooseBVar 1 = true) (hwt : A.WellTyped = true) :
    ValidSys sys (A.openFormula 0 u) :=
  ⟨System.hasFormula_openFormula hu hbv hA, noLooseBVar_openFormula hunl hnl,
    wellTyped_openFormula hunl hwt⟩
private lemma validSys_boolAtom (sys : System) {t : Term} (ht : t.typeOf = some .bool)
    (hnl : t.noLooseBVar 0 = true) : ValidSys sys (.atom t) :=
  ⟨by cases sys <;> simp [ht], by simpa using hnl, by simp⟩
private lemma validQ (sys : System) {A : Formula} (hA : A.isQClass = true)
    (hnl : A.noLooseBVar 0 = true) (hwt : A.WellTyped = true) : ValidSys sys A :=
  ⟨hasFormula_of_isNAForm sys (Formula.isQClass_imp_isNAForm hA), hnl, hwt⟩
private lemma qprop_iff_congr {sys : System} {Γ : List Formula} {P Q S : Formula}
    (hiff : Derives sys Γ (.iff P Q))
    (hq : Derives sys Γ (.imp (.imp Q S) (.imp (.imp (.neg Q) S) S))) :
    Derives sys Γ (.imp (.imp P S) (.imp (.imp (.neg P) S) S)) := by
  obtain ⟨vP, vQ⟩ := Derives.valid_iff_iff.mp (Derives.valid_of_derives hiff)
  have vS := (valid_imp_iff.mp (valid_imp_iff.mp (Derives.valid_of_derives hq)).1).2
  exact (vP.imp vS).impIntro ((vP.neg.imp vS).impIntro (.impElim (.impElim (Derives.dWeak hq)
    (vQ.impIntro (.impElim (vP.imp vS).assume (.impElim (Derives.dWeak (Derives.iff_mpr hiff))
      vQ.assume)))) (vQ.neg.impIntro (.impElim (vP.neg.imp vS).assume (vP.neg_impIntro
        (ValidSys.neg_elim vQ.neg.assume
          (.impElim (Derives.dWeak (Derives.iff_mp hiff)) vP.assume)))))))
private lemma qprop_and_step {sys : System} {Γ : List Formula} {B C S : Formula}
    (ihB : Derives sys Γ (.imp (.imp B (.imp C S)) (.imp (.imp (.neg B) (.imp C S)) (.imp C S))))
    (ihC : Derives sys Γ (.imp (.imp C S) (.imp (.imp (.neg C) S) S))) :
    Derives sys Γ (.imp (.imp (.and B C) S) (.imp (.imp (.neg (.and B C)) S) S)) := by
  obtain ⟨vB, vCS⟩ := valid_imp_iff.mp (valid_imp_iff.mp (Derives.valid_of_derives ihB)).1
  obtain ⟨vC, vS⟩ := valid_imp_iff.mp vCS
  exact ((vB.and vC).imp vS).impIntro (((vB.and vC).neg.imp vS).impIntro
    (.impElim (.impElim (Derives.dWeak ihC) (.impElim (.impElim (Derives.dWeak ihB)
      (vB.impIntro (vC.impIntro (.impElim ((vB.and vC).imp vS).assume
        (.andIntro vB.assume vC.assume)))))
      (vB.neg.impIntro (vC.impIntro (.impElim ((vB.and vC).neg.imp vS).assume
        ((vB.and vC).neg_impIntro
          (ValidSys.neg_elim vB.neg.assume (.andElim0 (vB.and vC).assume))))))))
    (vC.neg.impIntro (.impElim ((vB.and vC).neg.imp vS).assume ((vB.and vC).neg_impIntro
      (ValidSys.neg_elim vC.neg.assume (.andElim1 (vB.and vC).assume)))))))
private lemma bool_all_iff_and {sys : System} {Γ : List Formula} {B : Formula}
    (hB : sys.HasFormula B = true) (hbv : B.bvarHasType 0 .bool = true)
    (hnl : B.noLooseBVar 1 = true) (hwt : B.WellTyped = true) :
    Derives sys Γ (.iff (.all .bool B) (.and (B.openFormula 0 .tt) (B.openFormula 0 .ff))) := by
  have vAll := ValidSys.all hB hbv hnl hwt
  have vTt := ValidSys.of_open0 (u := .tt) (τ := .bool) (by simp) (by simp) hbv hB hnl hwt
  have vFf := ValidSys.of_open0 (u := .ff) (τ := .bool) (by simp) (by simp) hbv hB hnl hwt
  refine Derives.iff_intro
    (vAll.impIntro (.andIntro (dAllE (t := .tt) vAll.assume) (dAllE (t := .ff) vAll.assume)))
    ((vTt.and vFf).impIntro (vAll.allI_fresh fun x _ ↦ .impElim (.impElim ?_
      (.andElim0 (vTt.and vFf).assume)) (.andElim1 (vTt.and vFf).assume)))
  simpa [Formula.openFormula_of_noLooseBVar vTt.nl, Formula.openFormula_of_noLooseBVar vFf.nl]
    using dAllE (t := .fvar x .bool)
      (Derives.boolCases (sys := sys) hB hbv hnl hwt) (by simp) (by simp)

/-- Context-general case-distinction lemma (`lem:Qprop`): for any arithmetic system `sys`,
locally closed well-typed $A \in \mathcal{Q}$, and valid formula $S$,
$\Gamma \vdash_{\mathsf{XA}^\omega} (A \to S) \to (\neg A \to S) \to S$. -/
theorem derives_Qprop {sys : System} {Γ : List Formula} {A S : Formula}
    (hA : A.isQClass = true) (hAnl : A.noLooseBVar 0 = true) (hAwt : A.WellTyped = true)
    (hS : sys.HasFormula S = true) (hSnl : S.noLooseBVar 0 = true) (hSwt : S.WellTyped = true) :
    Derives sys Γ (.imp (.imp A S) (.imp (.imp (.neg A) S) S)) := by
  induction A using formula_depth_rec generalizing Γ S with | h A ih =>
  have vS : ValidSys sys S := ⟨hS, hSnl, hSwt⟩; cases A with
  | atom t =>
    have ht : t.typeOf = some .bool := by simpa using hA
    let ab : Formula := .atom (.bvar 0 .bool)
    let P : Formula := .imp (.imp ab S) (.imp (.imp (.neg ab) S) S)
    have hbf : sys.HasFormula ab = true := by cases sys <;> simp [ab]
    have hbc := dAllE (t := t) (Derives.boolCases (sys := sys) (Γ := Γ) (A := P)
      (by simp only [P, Formula.neg_def, hasFormula_imp_iff]
          exact ⟨⟨hbf, hS⟩, ⟨⟨⟨hbf, ValidSys.ff.has⟩, hS⟩, hS⟩⟩)
      (by simp [P, ab, Formula.neg_def, Formula.falsehood_def,
        formula_bvarHasType_of_noLooseBVar (Nat.le_refl 0) hSnl])
      (by simp [P, ab, Formula.neg_def, Formula.falsehood_def,
        Formula.noLooseBVar_mono (Nat.zero_le 1) S hSnl]) (by simp [P, ab, hSwt]))
      ht (by simpa using hAnl)
    have v0 := validSys_boolAtom sys (t := .tt) (by simp) (by simp)
    have v1 := validSys_boolAtom sys (t := .ff) (by simp) (by simp)
    simp only [P, ab, Formula.openFormula_imp, Formula.openFormula_neg, Formula.openFormula_atom,
      Term.openTerm_tt, Term.openTerm_ff, Term.openTerm_bvar, ↓reduceIte,
      Formula.openFormula_of_noLooseBVar hSnl] at hbc ⊢
    exact .impElim (.impElim hbc ((v0.imp vS).impIntro ((v0.neg.imp vS).impIntro
      (.impElim (v0.imp vS).assume (Formula.top_def ▸ .truth)))))
      ((v1.imp vS).impIntro ((v1.neg.imp vS).impIntro (.impElim (v1.neg.imp vS).assume
        (v1.neg_impIntro (ValidSys.ff.assume (hmem := by simp [Formula.falsehood_def]))))))
  | imp B C =>
    simp only [Formula.isQClass_imp, Formula.noLooseBVar_imp, Formula.wellTyped_imp,
      Bool.and_eq_true] at hA hAnl hAwt
    have vB := validQ sys hA.1 hAnl.1 hAwt.1; have vC := validQ sys hA.2 hAnl.2 hAwt.2
    have h1 := ih C (Γ := Γ) (by simp [formulaDepth]; omega) hA.2 hAnl.2 hAwt.2 hS hSnl hSwt
    have h2 := ih B (Γ := Γ) (by simp [formulaDepth]; omega) hA.1 hAnl.1 hAwt.1
      (vC.neg.imp vS).has (vC.neg.imp vS).nl (vC.neg.imp vS).wt
    exact ((vB.imp vC).imp vS).impIntro (((vB.imp vC).neg.imp vS).impIntro (.impElim
      (.impElim (Derives.dWeak h1)
        (vC.impIntro (.impElim ((vB.imp vC).imp vS).assume (vB.impIntro vC.assume))))
      (.impElim (.impElim (Derives.dWeak h2) (vB.impIntro (vC.neg.impIntro
        (.impElim ((vB.imp vC).neg.imp vS).assume ((vB.imp vC).neg_impIntro
          (ValidSys.neg_elim vC.neg.assume (.impElim (vB.imp vC).assume vB.assume)))))))
        (vB.neg.impIntro (vC.neg.impIntro (.impElim ((vB.imp vC).imp vS).assume
          (vB.impIntro (.impElim (Derives.efq vC.has vC.nl vC.wt)
            (ValidSys.neg_elim vB.neg.assume vB.assume)))))))))
  | and B C =>
    simp only [Formula.isQClass_and, Formula.noLooseBVar_and, Formula.wellTyped_and,
      Bool.and_eq_true] at hA hAnl hAwt
    have vC := validQ sys hA.2 hAnl.2 hAwt.2
    exact qprop_and_step (ih B (by simp [formulaDepth]; omega) hA.1 hAnl.1 hAwt.1
      (vC.imp vS).has (vC.imp vS).nl (vC.imp vS).wt)
      (ih C (by simp [formulaDepth]; omega) hA.2 hAnl.2 hAwt.2 hS hSnl hSwt)
  | all τ B =>
    simp only [Formula.isQClass_all, Formula.noLooseBVar_all, Formula.wellTyped_all,
      Bool.and_eq_true, decide_eq_true_eq] at hA hAnl hAwt
    rcases hA with ⟨⟨⟨rfl, hbv⟩, hqtt⟩, hqff⟩
    have hBna := Formula.isQClass_imp_isNAForm hqtt
    rw [isNAForm_openFormula_iff (u := .tt) (τ := .bool) (by simp) hbv] at hBna
    have hB := hasFormula_of_isNAForm sys hBna
    have vFf := ValidSys.of_open0 (u := .ff) (τ := .bool) (by simp) (by simp) hbv hB hAnl hAwt.2
    exact qprop_iff_congr (bool_all_iff_and hB hbv hAnl hAwt.2) (qprop_and_step
      (ih (B.openFormula 0 .tt) (by simp [formulaDepth_openFormula, formulaDepth]) hqtt
        (noLooseBVar_openFormula (by simp) hAnl) (wellTyped_openFormula (by simp) hAwt.2)
        (vFf.imp vS).has (vFf.imp vS).nl (vFf.imp vS).wt)
      (ih (B.openFormula 0 .ff) (by simp [formulaDepth_openFormula, formulaDepth]) hqff
        (noLooseBVar_openFormula (by simp) hAnl) (wellTyped_openFormula (by simp) hAwt.2)
        hS hSnl hSwt))
  | _ => simp at hA

/-- Closed **Lemma 3.2 (`lem:Qprop`)**:
$\mathsf{XA}^\omega \vdash (A \to S) \to (\neg A \to S) \to S$ for $A \in \mathcal{Q}$. -/
theorem lemma_Qprop {sys : System} {A S : Formula}
    (hA : A.isQClass = true) (hAnl : A.noLooseBVar 0 = true) (hAwt : A.WellTyped = true)
    (hS : sys.HasFormula S = true) (hSnl : S.noLooseBVar 0 = true) (hSwt : S.WellTyped = true) :
    Provable sys (.imp (.imp A S) (.imp (.imp (.neg A) S) S)) :=
  (provable_iff _ _).mpr (derives_Qprop hA hAnl hAwt hS hSnl hSwt)

/-! ### Definite, Goal, Relevant, and Irrelevant Formulas (Definition 3.4) -/

/-- Classification tag for Definition 3.4 ($\mathcal{D}$, $\mathcal{G}$, $\mathcal{R}$,
$\mathcal{I}$). -/
inductive DGRIKind : Type | definite | goal | relevant | irrelevant deriving DecidableEq, Repr

namespace Formula

/-- Checks whether `A` belongs to $\mathcal{Q}_{\mathbf{F}} := \{A \in
\mathsf{Form}_{\mathsf{MA}^\omega} \mid A^{\mathbf{F}} \in \mathcal{Q}\}$. -/
def isQFClass (A : Formula) : Bool := A.isMAForm && (A.substBot .falsehood).isQClass
lemma isQFClass_def (A : Formula) :
    A.isQFClass = (A.isMAForm && (A.substBot .falsehood).isQClass) := by simp [isQFClass]
/-- Every formula in $\mathcal{Q}_{\mathbf{F}}$ belongs to $\mathsf{Form}_{\mathsf{MA}^\omega}$. -/
theorem isQFClass_imp_isMAForm {A : Formula} (hA : A.isQFClass = true) : A.isMAForm = true :=
  (Bool.and_eq_true _ _ |>.mp (isQFClass_def A ▸ hA)).1
@[simp] lemma isQFClass_bot : bot.isQFClass = true := by simp [isQFClass, falsehood_def]
@[simp] lemma isQFClass_atom (t) :
    (atom t).isQFClass = decide (t.typeOf = some .bool) := by simp [isQFClass]
@[simp] lemma isQFClass_imp (A B) : (imp A B).isQFClass = (A.isQFClass && B.isQFClass) := by
  simp [isQFClass, Bool.and_left_comm, Bool.and_assoc]
@[simp] lemma isQFClass_and (A B) : (and A B).isQFClass = (A.isQFClass && B.isQFClass) := by
  simp [isQFClass, Bool.and_left_comm, Bool.and_assoc]
@[simp] lemma isQFClass_or (A B) : (or A B).isQFClass = false := by simp [isQFClass]
@[simp] lemma isQFClass_ex (τ A) : (ex τ A).isQFClass = false := by simp [isQFClass]
@[simp] lemma isQFClass_top : top.isQFClass = true := by simp [top_def]
@[simp] lemma isQFClass_falsehood : falsehood.isQFClass = true := by simp [falsehood_def]
@[simp] lemma isQFClass_all (τ A) : (all τ A).isQFClass = (decide (τ = .bool) &&
    A.bvarHasType 0 .bool && (A.openFormula 0 .tt).isQFClass &&
    (A.openFormula 0 .ff).isQFClass) := by
  simp only [isQFClass, isMAForm_all, substBot_all, isQClass_all,
    bvarHasType_substBot_falsehood, ← openFormula_substBot (by simp [falsehood_def] :
      falsehood.isClosedAt 0 = true)]
  by_cases hbv : A.bvarHasType 0 .bool = true
  · by_cases hτ : τ = .bool <;> by_cases hm : A.isMAForm = true <;> simp [hbv, hτ, hm,
      isMAForm_openFormula_iff (u := .tt) (τ := .bool) (by simp) hbv,
      isMAForm_openFormula_iff (u := .ff) (τ := .bool) (by simp) hbv]
  · simp [hbv]

/-- Simultaneous recursive membership predicate for $\mathcal{D}$, $\mathcal{G}$, $\mathcal{R}$,
and $\mathcal{I}$ (Definition 3.4). -/
def inDGRI (k : DGRIKind) (A : Formula) : Bool :=
  match k, A with
  | .definite, .bot | .goal, .bot | .relevant, .bot => true
  | .irrelevant, .bot | _, .or _ _ | _, .ex _ _ => false
  | .definite, .atom t | .goal, .atom t | .irrelevant, .atom t => decide (t.typeOf = some .bool)
  | .relevant, .atom t => decide (t = .tt)
  | .definite, .imp A B =>
    (inDGRI .irrelevant A && inDGRI .definite B) || (inDGRI .goal A && inDGRI .relevant B)
  | .goal, .imp A B =>
    ((inDGRI .relevant A || (inDGRI .definite A && A.isQFClass)) && inDGRI .goal B) ||
      (inDGRI .definite A && inDGRI .irrelevant B)
  | .relevant, .imp A B => inDGRI .goal A && inDGRI .relevant B
  | .irrelevant, .imp A B => inDGRI .definite A && inDGRI .irrelevant B
  | k, .and A B => inDGRI k A && inDGRI k B
  | .definite, .all _ A => inDGRI .definite A || inDGRI .relevant A
  | .goal, .all τ A => inDGRI .irrelevant A || (decide (τ = .bool) && A.bvarHasType 0 .bool &&
      inDGRI .goal (A.openFormula 0 .tt) && inDGRI .goal (A.openFormula 0 .ff))
  | .relevant, .all _ A => inDGRI .relevant A | .irrelevant, .all _ A => inDGRI .irrelevant A
termination_by formulaDepth A
decreasing_by
  all_goals solve
    | (rw [formulaDepth_openFormula]; simp [formulaDepth])
    | simp [formulaDepth]
    | (simp [formulaDepth]; omega)

/-- Checks whether `A` is definite ($A \in \mathcal{D}$). -/
def isDefinite (A : Formula) : Bool := A.inDGRI .definite
/-- Checks whether `A` is goal ($A \in \mathcal{G}$). -/
def isGoal (A : Formula) : Bool := A.inDGRI .goal
/-- Checks whether `A` is relevant ($A \in \mathcal{R}$). -/
def isRelevant (A : Formula) : Bool := A.inDGRI .relevant
/-- Checks whether `A` is irrelevant ($A \in \mathcal{I}$). -/
def isIrrelevant (A : Formula) : Bool := A.inDGRI .irrelevant
lemma isDefinite_def (A : Formula) : A.isDefinite = A.inDGRI .definite := by simp [isDefinite]
lemma isGoal_def (A : Formula) : A.isGoal = A.inDGRI .goal := by simp [isGoal]
lemma isRelevant_def (A : Formula) : A.isRelevant = A.inDGRI .relevant := by simp [isRelevant]
lemma isIrrelevant_def (A : Formula) :
    A.isIrrelevant = A.inDGRI .irrelevant := by simp [isIrrelevant]
@[simp] lemma inDGRI_definite (A : Formula) :
    A.inDGRI .definite = A.isDefinite := (isDefinite_def A).symm
@[simp] lemma inDGRI_goal (A : Formula) : A.inDGRI .goal = A.isGoal := (isGoal_def A).symm
@[simp] lemma inDGRI_relevant (A : Formula) :
    A.inDGRI .relevant = A.isRelevant := (isRelevant_def A).symm
@[simp] lemma inDGRI_irrelevant (A : Formula) :
    A.inDGRI .irrelevant = A.isIrrelevant := (isIrrelevant_def A).symm
lemma inDGRI_and (k) (A B : Formula) : (and A B).inDGRI k = (A.inDGRI k && B.inDGRI k) := by
  cases k <;> rw [inDGRI]
lemma inDGRI_or (k) (A B : Formula) : (or A B).inDGRI k = false := by cases k <;> rw [inDGRI]
lemma inDGRI_ex (k) (τ : Ty) (A : Formula) : (ex τ A).inDGRI k = false := by cases k <;> rw [inDGRI]
@[simp] lemma isDefinite_bot : bot.isDefinite = true := by rw [isDefinite, inDGRI]
@[simp] lemma isDefinite_atom (t) :
    (atom t).isDefinite = decide (t.typeOf = some .bool) := by rw [isDefinite, inDGRI]
@[simp] lemma isDefinite_imp (A B) : (imp A B).isDefinite =
    ((A.isIrrelevant && B.isDefinite) || (A.isGoal && B.isRelevant)) := by
  rw [isDefinite, inDGRI]; rfl
@[simp] lemma isDefinite_and (A B) :
    (and A B).isDefinite = (A.isDefinite && B.isDefinite) := inDGRI_and .definite A B
@[simp] lemma isDefinite_all (τ A) :
    (all τ A).isDefinite = (A.isDefinite || A.isRelevant) := by rw [isDefinite]; unfold inDGRI; rfl
@[simp] lemma isDefinite_or (A B) : (or A B).isDefinite = false := inDGRI_or .definite A B
@[simp] lemma isDefinite_ex (τ A) : (ex τ A).isDefinite = false := inDGRI_ex .definite τ A
@[simp] lemma isDefinite_top : top.isDefinite = true := by simp [top_def]
@[simp] lemma isDefinite_falsehood : falsehood.isDefinite = true := by simp [falsehood_def]
@[simp] lemma isGoal_bot : bot.isGoal = true := by rw [isGoal, inDGRI]
@[simp] lemma isGoal_atom (t) :
    (atom t).isGoal = decide (t.typeOf = some .bool) := by rw [isGoal, inDGRI]
@[simp] lemma isGoal_imp (A B) : (imp A B).isGoal = (((A.isRelevant || (A.isDefinite &&
    A.isQFClass)) && B.isGoal) || (A.isDefinite && B.isIrrelevant)) := by rw [isGoal, inDGRI]; rfl
@[simp] lemma isGoal_and (A B) : (and A B).isGoal = (A.isGoal && B.isGoal) := inDGRI_and .goal A B
@[simp] lemma isGoal_all (τ A) : (all τ A).isGoal = (A.isIrrelevant || (decide (τ = .bool) &&
    A.bvarHasType 0 .bool && (A.openFormula 0 .tt).isGoal && (A.openFormula 0 .ff).isGoal)) := by
  rw [isGoal]; unfold inDGRI; rfl
@[simp] lemma isGoal_or (A B) : (or A B).isGoal = false := inDGRI_or .goal A B
@[simp] lemma isGoal_ex (τ A) : (ex τ A).isGoal = false := inDGRI_ex .goal τ A
@[simp] lemma isGoal_top : top.isGoal = true := by simp [top_def]
@[simp] lemma isGoal_falsehood : falsehood.isGoal = true := by simp [falsehood_def]
@[simp] lemma isRelevant_bot : bot.isRelevant = true := by rw [isRelevant, inDGRI]
@[simp] lemma isRelevant_atom (t) :
    (atom t).isRelevant = decide (t = .tt) := by rw [isRelevant, inDGRI]
@[simp] lemma isRelevant_imp (A B) :
    (imp A B).isRelevant = (A.isGoal && B.isRelevant) := by rw [isRelevant, inDGRI]; rfl
@[simp] lemma isRelevant_and (A B) :
    (and A B).isRelevant = (A.isRelevant && B.isRelevant) := inDGRI_and .relevant A B
@[simp] lemma isRelevant_all (τ A) :
    (all τ A).isRelevant = A.isRelevant := by rw [isRelevant]; unfold inDGRI; rfl
@[simp] lemma isRelevant_or (A B) : (or A B).isRelevant = false := inDGRI_or .relevant A B
@[simp] lemma isRelevant_ex (τ A) : (ex τ A).isRelevant = false := inDGRI_ex .relevant τ A
@[simp] lemma isRelevant_top : top.isRelevant = true := by simp [top_def]
@[simp] lemma isRelevant_falsehood : falsehood.isRelevant = false := by simp [falsehood_def]
@[simp] lemma isIrrelevant_bot : bot.isIrrelevant = false := by rw [isIrrelevant, inDGRI]
@[simp] lemma isIrrelevant_atom (t) :
    (atom t).isIrrelevant = decide (t.typeOf = some .bool) := by rw [isIrrelevant, inDGRI]
@[simp] lemma isIrrelevant_imp (A B) :
    (imp A B).isIrrelevant = (A.isDefinite && B.isIrrelevant) := by rw [isIrrelevant, inDGRI]; rfl
@[simp] lemma isIrrelevant_and (A B) :
    (and A B).isIrrelevant = (A.isIrrelevant && B.isIrrelevant) := inDGRI_and .irrelevant A B
@[simp] lemma isIrrelevant_all (τ A) :
    (all τ A).isIrrelevant = A.isIrrelevant := by rw [isIrrelevant]; unfold inDGRI; rfl
@[simp] lemma isIrrelevant_or (A B) : (or A B).isIrrelevant = false := inDGRI_or .irrelevant A B
@[simp] lemma isIrrelevant_ex (τ A) : (ex τ A).isIrrelevant = false := inDGRI_ex .irrelevant τ A
@[simp] lemma isIrrelevant_top : top.isIrrelevant = true := by simp [top_def]
@[simp] lemma isIrrelevant_falsehood : falsehood.isIrrelevant = true := by simp [falsehood_def]

private theorem rel_def_and_irrel_goal (A : Formula) :
    (A.isRelevant = true → A.isDefinite = true) ∧ (A.isIrrelevant = true → A.isGoal = true) := by
  induction A using formula_depth_rec with | h A ih => cases A with
  | and B C =>
    have := ih B (by simp [formulaDepth]; omega); have := ih C (by simp [formulaDepth]; omega)
    simp_all
  | _ => simp_all

/-- Inclusion $\mathcal{R} \subseteq \mathcal{D}$: every relevant formula is definite. -/
theorem isRelevant_imp_isDefinite {A : Formula} (hA : A.isRelevant = true) :
    A.isDefinite = true := (rel_def_and_irrel_goal A).1 hA
/-- Inclusion $\mathcal{I} \subseteq \mathcal{G}$: every irrelevant formula is a goal formula. -/
theorem isIrrelevant_imp_isGoal {A : Formula} (hA : A.isIrrelevant = true) :
    A.isGoal = true := (rel_def_and_irrel_goal A).2 hA

/-- Every formula in $\mathcal{D} \cup \mathcal{G} \cup \mathcal{R} \cup \mathcal{I}$ belongs to
$\mathsf{Form}_{\mathsf{MA}^\omega}$. -/
theorem inDGRI_imp_isMAForm {k : DGRIKind} {A : Formula} (hA : A.inDGRI k = true) :
    A.isMAForm = true := by
  induction A using formula_depth_rec generalizing k with | h A ih => cases A with
  | bot => simp | atom t => cases k <;> simp_all
  | imp B C =>
    have ihB {d} := ih B (by simp [formulaDepth]; omega) (k := d)
    have ihC {d} := ih C (by simp [formulaDepth]; omega) (k := d)
    cases k <;> simp only [inDGRI_definite, inDGRI_goal, inDGRI_relevant, inDGRI_irrelevant,
      isDefinite_imp, isGoal_imp, isRelevant_imp, isIrrelevant_imp, isMAForm_imp,
      Bool.or_eq_true, Bool.and_eq_true] at hA ⊢
    · rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨ihB h1, ihC h2⟩
    · rcases hA with ⟨h1 | ⟨h1, _⟩, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨ihB h1, ihC h2⟩
    · exact ⟨ihB hA.1, ihC hA.2⟩
    · exact ⟨ihB hA.1, ihC hA.2⟩
  | and B C =>
    rw [inDGRI_and, Bool.and_eq_true] at hA; simp only [isMAForm_and, Bool.and_eq_true]
    exact ⟨ih B (by simp [formulaDepth]; omega) hA.1, ih C (by simp [formulaDepth]; omega) hA.2⟩
  | all τ B =>
    have ihB {d} := ih B (by simp [formulaDepth]) (k := d)
    cases k <;> simp only [inDGRI_definite, inDGRI_goal, inDGRI_relevant, inDGRI_irrelevant,
      isDefinite_all, isGoal_all, isRelevant_all, isIrrelevant_all, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, isMAForm_all] at hA ⊢
    · rcases hA with h | h <;> exact ihB h
    · rcases hA with h | ⟨⟨⟨_, hbv⟩, htt⟩, _⟩
      · exact ihB h
      · have hm := ih (B.openFormula 0 .tt) (by simp [formulaDepth_openFormula, formulaDepth]) htt
        rwa [isMAForm_openFormula_iff (u := .tt) (τ := .bool) (by simp) hbv] at hm
    · exact ihB hA
    · exact ihB hA
  | or _ _ => simp [inDGRI_or] at hA
  | ex _ _ => simp [inDGRI_ex] at hA

/-- Every definite formula belongs to $\mathsf{Form}_{\mathsf{MA}^\omega}$. -/
theorem isDefinite_imp_isMAForm {A : Formula} (hA : A.isDefinite = true) : A.isMAForm = true :=
  inDGRI_imp_isMAForm (k := .definite) hA
/-- Every goal formula belongs to $\mathsf{Form}_{\mathsf{MA}^\omega}$. -/
theorem isGoal_imp_isMAForm {A : Formula} (hA : A.isGoal = true) : A.isMAForm = true :=
  inDGRI_imp_isMAForm (k := .goal) hA
/-- Every relevant formula belongs to $\mathsf{Form}_{\mathsf{MA}^\omega}$. -/
theorem isRelevant_imp_isMAForm {A : Formula} (hA : A.isRelevant = true) : A.isMAForm = true :=
  inDGRI_imp_isMAForm (k := .relevant) hA
/-- Every irrelevant formula belongs to $\mathsf{Form}_{\mathsf{MA}^\omega}$. -/
theorem isIrrelevant_imp_isMAForm {A : Formula} (hA : A.isIrrelevant = true) : A.isMAForm = true :=
  inDGRI_imp_isMAForm (k := .irrelevant) hA

/-- Opening a well-typed de Bruijn index with a fresh variable preserves $\mathcal{Q}$. -/
theorem isQClass_openFormula_fvar {k x : ℕ} {τ : Ty} {A : Formula}
    (hbv : A.bvarHasType k τ = true) : (A.openFormula k (.fvar x τ)).isQClass = A.isQClass := by
  induction A using formula_depth_rec generalizing k with | h A ih => cases A with
  | atom t =>
    simp [Term.typeOf_openTerm (u := .fvar x τ) (τu := τ) (by simp) (by simpa using hbv)]
  | imp B C | and B C =>
    simp only [bvarHasType_imp, bvarHasType_and, Bool.and_eq_true] at hbv
    simp [ih B (by simp [formulaDepth]; omega) hbv.1, ih C (by simp [formulaDepth]; omega) hbv.2]
  | all σ B =>
    simp only [bvarHasType_all] at hbv; simp only [openFormula_all, isQClass_all]
    have hsub (u : Term) (hu : u.noLooseBVar 0 = true) :=
      ih (B.openFormula 0 u) (by simp [formulaDepth_openFormula, formulaDepth]) (k := k + 1)
        (by rwa [bvarHasType_openFormula_of_ne (Nat.succ_ne_zero k).symm hu])
    rw [bvarHasType_openFormula_of_ne (Nat.succ_ne_zero k) (by simp),
      openFormula_comm_of_ne (Nat.succ_ne_zero k) (by simp) (by simp) B,
      openFormula_comm_of_ne (Nat.succ_ne_zero k) (by simp) (by simp) B,
      hsub .tt (by simp), hsub .ff (by simp)]
  | _ => simp

/-- Opening a well-typed de Bruijn index with a fresh variable preserves
$\mathcal{Q}_{\mathbf{F}}$. -/
theorem isQFClass_openFormula_fvar {k x : ℕ} {τ : Ty} {A : Formula}
    (hbv : A.bvarHasType k τ = true) : (A.openFormula k (.fvar x τ)).isQFClass = A.isQFClass := by
  rw [isQFClass_def, isQFClass_def,
    isMAForm_openFormula_iff (u := .fvar x τ) (τ := τ) (by simp) hbv,
    openFormula_substBot (by simp [falsehood_def] : falsehood.isClosedAt k = true) A,
    isQClass_openFormula_fvar (by rwa [bvarHasType_substBot_falsehood])]

/-- Opening a well-typed de Bruijn index with a fresh variable preserves each class in
$\{\mathcal{D}, \mathcal{G}, \mathcal{R}, \mathcal{I}\}$. -/
theorem inDGRI_openFormula_fvar (d : DGRIKind) {k x : ℕ} {τ : Ty} {A : Formula}
    (hbv : A.bvarHasType k τ = true) : (A.openFormula k (.fvar x τ)).inDGRI d = A.inDGRI d := by
  induction A using formula_depth_rec generalizing d k with | h A ih => cases A with
  | bot => cases d <;> simp
  | atom t =>
    cases d <;> simp [Term.typeOf_openTerm (u := .fvar x τ) (τu := τ) (by simp)
      (by simpa using hbv), openTerm_fvar_eq_tt_iff]
  | imp B C =>
    simp only [bvarHasType_imp, Bool.and_eq_true] at hbv
    have hB (d') := ih B (by simp [formulaDepth]; omega) d' hbv.1
    have hC (d') := ih C (by simp [formulaDepth]; omega) d' hbv.2
    cases d <;> (simp [isQFClass_openFormula_fvar hbv.1]; simp only [← inDGRI_definite,
      ← inDGRI_goal, ← inDGRI_relevant, ← inDGRI_irrelevant]; simp [hB _, hC _])
  | and B C =>
    simp only [bvarHasType_and, Bool.and_eq_true] at hbv; simp only [openFormula_and, inDGRI_and]
    rw [ih B (by simp [formulaDepth]; omega) d hbv.1, ih C (by simp [formulaDepth]; omega) d hbv.2]
  | all σ B =>
    have dB : formulaDepth B < formulaDepth (all σ B) := by simp [formulaDepth]
    simp only [bvarHasType_all] at hbv
    cases d <;> simp only [openFormula_all, inDGRI_definite, inDGRI_goal, inDGRI_relevant,
      inDGRI_irrelevant, isDefinite_all, isGoal_all, isRelevant_all, isIrrelevant_all]
    · simp only [← inDGRI_definite, ← inDGRI_relevant]
      rw [ih B dB .definite (k := k + 1) hbv, ih B dB .relevant (k := k + 1) hbv]
    · have hg (u : Term) (hu : u.noLooseBVar 0 = true) := ih (B.openFormula 0 u)
        (by simp [formulaDepth_openFormula, formulaDepth]) .goal (k := k + 1)
        (by rwa [bvarHasType_openFormula_of_ne (Nat.succ_ne_zero k).symm hu])
      have hc (v : Term) (hv : v.noLooseBVar 0 = true) :=
        openFormula_comm_of_ne (u := .fvar x τ) (v := v) (Nat.succ_ne_zero k) (by simp) hv B
      rw [← inDGRI_irrelevant, ← inDGRI_irrelevant, ih B dB .irrelevant (k := k + 1) hbv,
        bvarHasType_openFormula_of_ne (Nat.succ_ne_zero k) (by simp), hc .tt (by simp),
        hc .ff (by simp), ← inDGRI_goal, ← inDGRI_goal, ← inDGRI_goal, ← inDGRI_goal,
        hg .tt (by simp), hg .ff (by simp)]
    · exact ih B dB .relevant (k := k + 1) hbv
    · exact ih B dB .irrelevant (k := k + 1) hbv
  | or _ _ => simp [inDGRI_or]
  | ex _ _ => simp [inDGRI_ex]

end Formula

/-! ### Characteristic $\mathsf{MA}^\omega$-Properties (Lemma 3.5) -/

private def dgriProp : DGRIKind → Formula → Formula
  | .definite, D => .imp (D.substBot .falsehood) D
  | .goal, G => .imp G (.imp (.imp (G.substBot .falsehood) .bot) .bot)
  | .relevant, R => .imp (.imp (.neg (R.substBot .falsehood)) .bot) R
  | .irrelevant, I => .imp I (I.substBot .falsehood)
private lemma validMA_pair {A : Formula} (hMA : A.isMAForm = true)
    (hnl : A.noLooseBVar 0 = true) (hwt : A.WellTyped = true) :
    ValidSys .MA A ∧ ValidSys .MA (A.substBot .falsehood) :=
  ⟨⟨by simpa using hMA, hnl, hwt⟩,
    ⟨System.hasFormula_substBot (sys := .MA) ValidSys.ff.has hMA,
      noLooseBVar_substBot (ValidSys.ff (sys := .MA)).nl hnl,
      wellTyped_substBot (ValidSys.ff (sys := .MA)).nl (ValidSys.ff (sys := .MA)).wt hwt⟩⟩
private lemma validMA_bot : ValidSys .MA .bot := ⟨by simp, by simp, by simp⟩
private lemma neg_bot_mono {Γ : List Formula} {P Q : Formula} (vP : ValidSys .MA P)
    (vQ : ValidSys .MA Q) (hQP : Derives .MA (Q :: P.neg :: Γ) P)
    (hnb : Derives .MA Γ (.imp (.neg Q) .bot)) : Derives .MA Γ (.imp (.neg P) .bot) :=
  vP.neg.impIntro (.impElim (Derives.dWeak hnb) (vQ.neg_impIntro
    (ValidSys.neg_elim (vP.neg.assume (hmem := List.mem_cons_of_mem _ List.mem_cons_self)) hQP)))

private lemma dgri_imp_step {Γ : List Formula} {B C : Formula} (k : DGRIKind)
    (hk : (Formula.imp B C).inDGRI k = true) (vB : ValidSys .MA B)
    (vBF : ValidSys .MA (B.substBot .falsehood)) (vC : ValidSys .MA C)
    (vCF : ValidSys .MA (C.substBot .falsehood))
    (ihB : ∀ d Δ, B.inDGRI d = true → Derives .MA Δ (dgriProp d B))
    (ihC : ∀ d Δ, C.inDGRI d = true → Derives .MA Δ (dgriProp d C)) :
    Derives .MA Γ (dgriProp k (.imp B C)) := by
  cases k <;> simp only [dgriProp, Formula.substBot_imp]
  · simp only [Formula.inDGRI_definite, Formula.isDefinite_imp, Bool.or_eq_true,
      Bool.and_eq_true] at hk
    rcases hk with ⟨hBi, hCd⟩ | ⟨hBg, hCr⟩
    · exact (vBF.imp vCF).impIntro (vB.impIntro (.impElim (ihC .definite _ hCd)
        (.impElim (vBF.imp vCF).assume (.impElim (ihB .irrelevant _ hBi) vB.assume))))
    · exact (vBF.imp vCF).impIntro (vB.impIntro (.impElim (ihC .relevant _ hCr)
        (vCF.neg.impIntro (.impElim (.impElim (ihB .goal _ hBg) vB.assume)
          (vBF.impIntro (.impElim (.botPlus rfl) (ValidSys.neg_elim vCF.neg.assume
            (.impElim (vBF.imp vCF).assume vBF.assume))))))))
  · simp only [Formula.inDGRI_goal, Formula.isGoal_imp, Bool.or_eq_true, Bool.and_eq_true] at hk
    have hCb {Δ} (hm : ((B.substBot .falsehood).imp (C.substBot .falsehood)).imp .bot ∈ Δ) :=
      vCF.impIntro (.impElim (((vBF.imp vCF).imp validMA_bot).assume
        (hmem := List.mem_cons_of_mem _ hm)) (vBF.impIntro vCF.assume))
    have hBnb {Δ} (hm : ((B.substBot .falsehood).imp (C.substBot .falsehood)).imp .bot ∈ Δ) :=
      vBF.neg.impIntro (.impElim (((vBF.imp vCF).imp validMA_bot).assume
        (hmem := List.mem_cons_of_mem _ hm)) (vBF.impIntro (.impElim
          (Derives.efq vCF.has vCF.nl vCF.wt) (ValidSys.neg_elim vBF.neg.assume vBF.assume))))
    refine (vB.imp vC).impIntro (((vBF.imp vCF).imp validMA_bot).impIntro ?_)
    rcases hk with ⟨hBr | ⟨hBd, hBqf⟩, hCg⟩ | ⟨hBd, hCi⟩
    · exact .impElim (.impElim (ihC .goal _ hCg) (.impElim (vB.imp vC).assume
        (.impElim (ihB .relevant _ hBr) (hBnb List.mem_cons_self)))) (hCb List.mem_cons_self)
    · have hBq : (B.substBot .falsehood).isQClass = true := by
        rw [Formula.isQFClass_def, Bool.and_eq_true] at hBqf; exact hBqf.2
      exact .impElim (.impElim (derives_Qprop (sys := .MA) hBq vBF.nl vBF.wt
        validMA_bot.has validMA_bot.nl validMA_bot.wt)
        (vBF.impIntro (.impElim (.impElim (ihC .goal _ hCg)
          (.impElim (vB.imp vC).assume (.impElim (ihB .definite _ hBd) vBF.assume)))
          (hCb (List.mem_cons_of_mem _ List.mem_cons_self))))) (hBnb List.mem_cons_self)
    · exact .impElim ((vBF.imp vCF).imp validMA_bot).assume (vBF.impIntro (.impElim
        (ihC .irrelevant _ hCi) (.impElim (vB.imp vC).assume (.impElim (ihB .definite _ hBd)
          vBF.assume))))
  · simp only [Formula.inDGRI_relevant, Formula.isRelevant_imp, Bool.and_eq_true] at hk
    exact ((vBF.imp vCF).neg.imp validMA_bot).impIntro (vB.impIntro (.impElim
      (ihC .relevant _ hk.2) (vCF.neg.impIntro (.impElim (.impElim (ihB .goal _ hk.1) vB.assume)
        (vBF.impIntro (.impElim ((vBF.imp vCF).neg.imp validMA_bot).assume
          ((vBF.imp vCF).neg_impIntro (ValidSys.neg_elim vCF.neg.assume
            (.impElim (vBF.imp vCF).assume vBF.assume)))))))))
  · simp only [Formula.inDGRI_irrelevant, Formula.isIrrelevant_imp, Bool.and_eq_true] at hk
    exact (vB.imp vC).impIntro (vBF.impIntro (.impElim (ihC .irrelevant _ hk.2)
      (.impElim (vB.imp vC).assume (.impElim (ihB .definite _ hk.1) vBF.assume))))

private lemma dgri_and_step {Γ : List Formula} {B C : Formula} (k : DGRIKind)
    (hk : (Formula.and B C).inDGRI k = true) (vB : ValidSys .MA B)
    (vBF : ValidSys .MA (B.substBot .falsehood)) (vC : ValidSys .MA C)
    (vCF : ValidSys .MA (C.substBot .falsehood))
    (ihB : ∀ d Δ, B.inDGRI d = true → Derives .MA Δ (dgriProp d B))
    (ihC : ∀ d Δ, C.inDGRI d = true → Derives .MA Δ (dgriProp d C)) :
    Derives .MA Γ (dgriProp k (.and B C)) := by
  rw [Formula.inDGRI_and, Bool.and_eq_true] at hk
  cases k <;> simp only [dgriProp, Formula.substBot_and]
  · exact (vBF.and vCF).impIntro (.andIntro
      (.impElim (ihB .definite _ hk.1) (.andElim0 (vBF.and vCF).assume))
      (.impElim (ihC .definite _ hk.2) (.andElim1 (vBF.and vCF).assume)))
  · exact (vB.and vC).impIntro (((vBF.and vCF).imp validMA_bot).impIntro (.impElim (.impElim
      (ihB .goal _ hk.1) (.andElim0 (vB.and vC).assume)) (vBF.impIntro (.impElim (.impElim
        (ihC .goal _ hk.2) (.andElim1 (vB.and vC).assume)) (vCF.impIntro (.impElim
          ((vBF.and vCF).imp validMA_bot).assume (.andIntro vBF.assume vCF.assume)))))))
  · exact ((vBF.and vCF).neg.imp validMA_bot).impIntro (.andIntro
      (.impElim (ihB .relevant _ hk.1) (neg_bot_mono vBF (vBF.and vCF)
        (.andElim0 (vBF.and vCF).assume) ((vBF.and vCF).neg.imp validMA_bot).assume))
      (.impElim (ihC .relevant _ hk.2) (neg_bot_mono vCF (vBF.and vCF)
        (.andElim1 (vBF.and vCF).assume) ((vBF.and vCF).neg.imp validMA_bot).assume)))
  · exact (vB.and vC).impIntro (.andIntro
      (.impElim (ihB .irrelevant _ hk.1) (.andElim0 (vB.and vC).assume))
      (.impElim (ihC .irrelevant _ hk.2) (.andElim1 (vB.and vC).assume)))

private lemma dgri_all_step {Γ : List Formula} {τ : Ty} {B : Formula} (k : DGRIKind)
    (hk : (Formula.all τ B).inDGRI k = true) (hMA : B.isMAForm = true)
    (hbv : B.bvarHasType 0 τ = true) (hnl : B.noLooseBVar 1 = true) (hwt : B.WellTyped = true)
    (ihB : ∀ d u Δ, u.noLooseBVar 0 = true → (B.openFormula 0 u).inDGRI d = true →
      Derives .MA Δ (dgriProp d (B.openFormula 0 u))) :
    Derives .MA Γ (dgriProp k (.all τ B)) := by
  have hBma : System.MA.HasFormula B = true := by simpa using hMA
  have hBFma := System.hasFormula_substBot (sys := .MA) ValidSys.ff.has hMA
  have hBFbv : (B.substBot .falsehood).bvarHasType 0 τ = true := by
    simpa [bvarHasType_substBot_falsehood] using hbv
  have hBFnl := noLooseBVar_substBot (ValidSys.ff (sys := .MA)).nl hnl
  have hBFwt := wellTyped_substBot (ValidSys.ff (sys := .MA)).nl (ValidSys.ff (sys := .MA)).wt hwt
  have vAll := ValidSys.all hBma hbv hnl hwt; have vAllF := ValidSys.all hBFma hBFbv hBFnl hBFwt
  have mkI (u : Term) : (B.openFormula 0 u).substBot .falsehood =
      (B.substBot .falsehood).openFormula 0 u :=
    Formula.openFormula_substBot (by simp [Formula.falsehood_def] :
      Formula.falsehood.isClosedAt 0 = true) B
  have mkV (u : Term) (hu : u.typeOf = some τ) (hunl : u.noLooseBVar 0 = true) :=
    ValidSys.of_open0 hu hunl hBFbv hBFma hBFnl hBFwt
  have ihFv (d : DGRIKind) (x : ℕ) Δ (hd : B.inDGRI d = true) :=
    ihB d (.fvar x τ) Δ (by simp) (by simpa [Formula.inDGRI_openFormula_fvar d hbv] using hd)
  cases k <;> simp only [dgriProp, Formula.substBot_all]
  · simp only [Formula.inDGRI_definite, Formula.isDefinite_all, Bool.or_eq_true] at hk
    refine vAllF.impIntro (vAll.allI_fresh fun x _ ↦ ?_)
    have hbx : Derives .MA (Formula.all τ (B.substBot .falsehood) :: Γ)
        ((B.openFormula 0 (.fvar x τ)).substBot .falsehood) := by
      rw [mkI (.fvar x τ)]
      exact dAllE (t := .fvar x τ) (vAllF.assume (hmem := List.mem_cons_self))
    rcases hk with hBd | hBr
    · exact .impElim (ihFv .definite x _ hBd) hbx
    · have vBxF := mkV (.fvar x τ) (by simp) (by simp); rw [← mkI (.fvar x τ)] at vBxF
      exact .impElim (ihFv .relevant x _ hBr) (vBxF.neg.impIntro (.impElim (.botPlus rfl)
        (ValidSys.neg_elim vBxF.neg.assume
          (Derives.weakening hbx (fun _ ↦ List.mem_cons_of_mem _)))))
  · simp only [Formula.inDGRI_goal, Formula.isGoal_all, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hk
    refine vAll.impIntro ((vAllF.imp validMA_bot).impIntro ?_)
    rcases hk with hBi | ⟨⟨⟨rfl, _⟩, hBtt⟩, hBff⟩
    · exact .impElim (vAllF.imp validMA_bot).assume (vAllF.allI_fresh fun x _ ↦ by
        rw [← mkI (.fvar x τ)]
        exact .impElim (ihFv .irrelevant x _ hBi) (dAllE (t := .fvar x τ) vAll.assume))
    · have vTtF := mkV .tt (by simp) (by simp); rw [← mkI .tt] at vTtF
      have vFfF := mkV .ff (by simp) (by simp); rw [← mkI .ff] at vFfF
      refine .impElim (.impElim (ihB .goal .tt _ (by simp) hBtt)
        (dAllE (t := .tt) vAll.assume)) (vTtF.impIntro (.impElim (.impElim
          (ihB .goal .ff _ (by simp) hBff) (dAllE (t := .ff) vAll.assume)) (vFfF.impIntro
          (.impElim (vAllF.imp validMA_bot).assume (vAllF.allI_fresh fun x _ ↦
            .impElim (.impElim ?_ vTtF.assume) vFfF.assume)))))
      simpa [← mkI .tt, ← mkI .ff, Formula.openFormula_of_noLooseBVar vTtF.nl,
        Formula.openFormula_of_noLooseBVar vFfF.nl] using dAllE (t := .fvar x .bool)
          (Derives.boolCases (sys := .MA) hBFma hBFbv hBFnl hBFwt) (by simp) (by simp)
  · simp only [Formula.inDGRI_relevant, Formula.isRelevant_all] at hk
    refine (vAllF.neg.imp validMA_bot).impIntro (vAll.allI_fresh fun x _ ↦ ?_)
    have vBxF := mkV (.fvar x τ) (by simp) (by simp); rw [← mkI (.fvar x τ)] at vBxF
    exact .impElim (ihFv .relevant x _ hk) (neg_bot_mono vBxF vAllF
      (by rw [mkI (.fvar x τ)]; exact dAllE (t := .fvar x τ) vAllF.assume)
      (vAllF.neg.imp validMA_bot).assume)
  · simp only [Formula.inDGRI_irrelevant, Formula.isIrrelevant_all] at hk
    refine vAll.impIntro (vAllF.allI_fresh fun x _ ↦ ?_); rw [← mkI (.fvar x τ)]
    exact .impElim (ihFv .irrelevant x _ hk) (dAllE (t := .fvar x τ) vAll.assume)

private lemma derives_dgriProp (k : DGRIKind) {Γ : List Formula} {A : Formula}
    (hk : A.inDGRI k = true) (hnl : A.noLooseBVar 0 = true) (hwt : A.WellTyped = true) :
    Derives .MA Γ (dgriProp k A) := by
  induction A using formula_depth_rec generalizing k Γ with | h A ih => cases A with
  | bot =>
    cases k <;> simp only [dgriProp, Formula.substBot_bot]
    · exact .botPlus rfl
    · exact validMA_bot.impIntro ((ValidSys.ff.imp validMA_bot).impIntro validMA_bot.assume)
    · exact (ValidSys.ff.neg.imp validMA_bot).impIntro (.impElim
        (ValidSys.ff.neg.imp validMA_bot).assume (ValidSys.ff.neg_impIntro ValidSys.ff.assume))
    · simp at hk
  | atom t =>
    have vAt : ValidSys .MA (.atom t) :=
      ⟨by simpa using Formula.inDGRI_imp_isMAForm hk, hnl, by simp⟩
    cases k <;> simp only [dgriProp, Formula.substBot_atom]
    · exact vAt.impIntro vAt.assume
    · exact vAt.impIntro ((vAt.imp validMA_bot).impIntro
        (.impElim (vAt.imp validMA_bot).assume vAt.assume))
    · simp only [Formula.inDGRI_relevant, Formula.isRelevant_atom, decide_eq_true_eq] at hk
      subst hk; exact (vAt.neg.imp validMA_bot).impIntro (Formula.top_def ▸ .truth)
    · exact vAt.impIntro vAt.assume
  | imp B C =>
    simp only [Formula.noLooseBVar_imp, Formula.wellTyped_imp, Bool.and_eq_true] at hnl hwt
    have hMA : B.isMAForm = true ∧ C.isMAForm = true := by
      simpa using Formula.inDGRI_imp_isMAForm hk
    obtain ⟨vB, vBF⟩ := validMA_pair hMA.1 hnl.1 hwt.1
    obtain ⟨vC, vCF⟩ := validMA_pair hMA.2 hnl.2 hwt.2
    exact dgri_imp_step k hk vB vBF vC vCF
      (fun d _ hd ↦ ih B (by simp [formulaDepth]; omega) d hd hnl.1 hwt.1)
      (fun d _ hd ↦ ih C (by simp [formulaDepth]; omega) d hd hnl.2 hwt.2)
  | and B C =>
    simp only [Formula.noLooseBVar_and, Formula.wellTyped_and, Bool.and_eq_true] at hnl hwt
    have hMA : B.isMAForm = true ∧ C.isMAForm = true := by
      simpa using Formula.inDGRI_imp_isMAForm hk
    obtain ⟨vB, vBF⟩ := validMA_pair hMA.1 hnl.1 hwt.1
    obtain ⟨vC, vCF⟩ := validMA_pair hMA.2 hnl.2 hwt.2
    exact dgri_and_step k hk vB vBF vC vCF
      (fun d _ hd ↦ ih B (by simp [formulaDepth]; omega) d hd hnl.1 hwt.1)
      (fun d _ hd ↦ ih C (by simp [formulaDepth]; omega) d hd hnl.2 hwt.2)
  | all τ B =>
    simp only [Formula.noLooseBVar_all] at hnl
    simp only [Formula.wellTyped_all, Bool.and_eq_true] at hwt
    have hMA : B.isMAForm = true := by
      simpa only [Formula.isMAForm_all] using Formula.inDGRI_imp_isMAForm hk
    exact dgri_all_step k hk hMA hwt.1 hnl hwt.2 fun d u _ hunl hd ↦
      ih (B.openFormula 0 u) (by simp [formulaDepth_openFormula, formulaDepth]) d hd
        (noLooseBVar_openFormula hunl hnl) (wellTyped_openFormula hunl hwt.2)
  | or _ _ => rw [Formula.inDGRI_or] at hk; cases hk
  | ex _ _ => rw [Formula.inDGRI_ex] at hk; cases hk

/-- **Lemma 3.5 (`lem:set_props`) (1)**:
$\Gamma \vdash_{\mathsf{MA}^\omega} D^{\mathbf{F}} \to D$. -/
theorem derives_definite_prop {Γ : List Formula} {D : Formula} (hD : D.isDefinite = true)
    (hnl : D.noLooseBVar 0 = true) (hwt : D.WellTyped = true) :
    Derives .MA Γ (.imp (D.substBot .falsehood) D) := derives_dgriProp .definite hD hnl hwt
/-- **Lemma 3.5 (`lem:set_props`) (1)**: $\mathsf{MA}^\omega \vdash D^{\mathbf{F}} \to D$. -/
theorem provable_definite_prop {D : Formula} (hD : D.isDefinite = true)
    (hnl : D.noLooseBVar 0 = true) (hwt : D.WellTyped = true) :
    Provable .MA (.imp (D.substBot .falsehood) D) :=
  (provable_iff _ _).mpr (derives_definite_prop hD hnl hwt)
/-- **Lemma 3.5 (`lem:set_props`) (2)**:
$\Gamma \vdash_{\mathsf{MA}^\omega} G \to (G^{\mathbf{F}} \to \bot) \to \bot$. -/
theorem derives_goal_prop {Γ : List Formula} {G : Formula} (hG : G.isGoal = true)
    (hnl : G.noLooseBVar 0 = true) (hwt : G.WellTyped = true) :
    Derives .MA Γ (.imp G (.imp (.imp (G.substBot .falsehood) .bot) .bot)) :=
  derives_dgriProp .goal hG hnl hwt
/-- **Lemma 3.5 (`lem:set_props`) (2)**:
$\mathsf{MA}^\omega \vdash G \to (G^{\mathbf{F}} \to \bot) \to \bot$. -/
theorem provable_goal_prop {G : Formula} (hG : G.isGoal = true)
    (hnl : G.noLooseBVar 0 = true) (hwt : G.WellTyped = true) :
    Provable .MA (.imp G (.imp (.imp (G.substBot .falsehood) .bot) .bot)) :=
  (provable_iff _ _).mpr (derives_goal_prop hG hnl hwt)
/-- **Lemma 3.5 (`lem:set_props`) (3)**:
$\Gamma \vdash_{\mathsf{MA}^\omega} (\neg R^{\mathbf{F}} \to \bot) \to R$. -/
theorem derives_relevant_prop {Γ : List Formula} {R : Formula} (hR : R.isRelevant = true)
    (hnl : R.noLooseBVar 0 = true) (hwt : R.WellTyped = true) :
    Derives .MA Γ (.imp (.imp (.neg (R.substBot .falsehood)) .bot) R) :=
  derives_dgriProp .relevant hR hnl hwt
/-- **Lemma 3.5 (`lem:set_props`) (3)**:
$\mathsf{MA}^\omega \vdash (\neg R^{\mathbf{F}} \to \bot) \to R$. -/
theorem provable_relevant_prop {R : Formula} (hR : R.isRelevant = true)
    (hnl : R.noLooseBVar 0 = true) (hwt : R.WellTyped = true) :
    Provable .MA (.imp (.imp (.neg (R.substBot .falsehood)) .bot) R) :=
  (provable_iff _ _).mpr (derives_relevant_prop hR hnl hwt)
/-- **Lemma 3.5 (`lem:set_props`) (4)**:
$\Gamma \vdash_{\mathsf{MA}^\omega} I \to I^{\mathbf{F}}$. -/
theorem derives_irrelevant_prop {Γ : List Formula} {I : Formula} (hI : I.isIrrelevant = true)
    (hnl : I.noLooseBVar 0 = true) (hwt : I.WellTyped = true) :
    Derives .MA Γ (.imp I (I.substBot .falsehood)) := derives_dgriProp .irrelevant hI hnl hwt
/-- **Lemma 3.5 (`lem:set_props`) (4)**: $\mathsf{MA}^\omega \vdash I \to I^{\mathbf{F}}$. -/
theorem provable_irrelevant_prop {I : Formula} (hI : I.isIrrelevant = true)
    (hnl : I.noLooseBVar 0 = true) (hwt : I.WellTyped = true) :
    Provable .MA (.imp I (I.substBot .falsehood)) :=
  (provable_iff _ _).mpr (derives_irrelevant_prop hI hnl hwt)

/-! ### The Counterexample $S \to T$ Outside $\mathcal{D}$ (Remark 3.6) -/

/-- Formula $S := \forall_x (\neg\neg A \to A)$ from Remark 3.6 (`Remark:AddST`). -/
def counterexampleS (τ : Ty) (A : Formula) : Formula := .all τ (.imp (.neg (.neg A)) A)
/-- Formula $T := (\forall_x A \to \bot) \to \bot$ from Remark 3.6 (`Remark:AddST`). -/
def counterexampleT (τ : Ty) (A : Formula) : Formula := .imp (.imp (.all τ A) .bot) .bot
lemma counterexampleS_def (τ : Ty) (A : Formula) :
    counterexampleS τ A = .all τ (.imp (.neg (.neg A)) A) := by simp [counterexampleS]
lemma counterexampleT_def (τ : Ty) (A : Formula) :
    counterexampleT τ A = .imp (.imp (.all τ A) .bot) .bot := by simp [counterexampleT]

/-- Sharp membership negation for **Remark 3.6 (`Remark:AddST`)**: for $\tau \neq \mathbb{B}$
and a prime formula $\mathsf{at}(t)$ with $t \neq \mathsf{tt}$, $S \to T \notin \mathcal{D}$. -/
theorem remark_addST_not_definite {τ : Ty} {t : Term} (hτ : τ ≠ .bool) (ht : t ≠ .tt) :
    ((counterexampleS τ (.atom t)).imp (counterexampleT τ (.atom t))).isDefinite = false := by
  simp [counterexampleS_def, counterexampleT_def, hτ, ht]

/-- Context-general derivability for **Remark 3.6 (`Remark:AddST`)**:
$\Gamma \vdash_{\mathsf{MA}^\omega} (S \to T)^{\mathbf{F}} \to S \to T$. -/
theorem derives_remark_addST {Γ : List Formula} {τ : Ty} {t : Term}
    (ht : t.typeOf = some .bool) (hbv : t.bvarHasType 0 τ = true) (hnl : t.noLooseBVar 1 = true) :
    Derives .MA Γ (.imp (((counterexampleS τ (.atom t)).imp
      (counterexampleT τ (.atom t))).substBot .falsehood)
      ((counterexampleS τ (.atom t)).imp (counterexampleT τ (.atom t)))) := by
  let A : Formula := .atom t
  have hA : System.MA.HasFormula A = true := by simpa [A] using ht
  have hAbv : A.bvarHasType 0 τ = true := by simpa [A] using hbv
  have hAnl : A.noLooseBVar 1 = true := by simpa [A] using hnl
  have vAllA := ValidSys.all hA hAbv hAnl (by simp [A])
  have vS : ValidSys .MA (counterexampleS τ A) := ValidSys.all
    (by simpa [counterexampleS_def, Formula.neg_def, Formula.falsehood_def] using hA)
    (by simp [Formula.neg_def, Formula.falsehood_def, hAbv])
    (by simp [Formula.neg_def, Formula.falsehood_def, hAnl]) (by simp [A])
  rw [Formula.substBot_imp, show (counterexampleS τ A).substBot .falsehood = counterexampleS τ A
      by simp [counterexampleS_def, A, Formula.substBot_neg],
    show (counterexampleT τ A).substBot .falsehood = (Formula.all τ A).neg.neg
      by simp [counterexampleT_def, A, Formula.neg_def, Formula.falsehood_def], counterexampleT_def]
  refine (vS.imp vAllA.neg.neg).impIntro (vS.impIntro ((vAllA.imp validMA_bot).impIntro (.impElim
    ((vAllA.imp validMA_bot).assume) (vAllA.allI_fresh fun x _ ↦ ?_))))
  have vAx := ValidSys.of_open0 (sys := .MA) (u := .fvar x τ) (by simp) (by simp)
    hAbv hA hAnl (by simp [A])
  have hSx := dAllE (t := .fvar x τ) (by
    rw [← counterexampleS_def]
    exact vS.assume (Γ := Formula.imp (Formula.all τ A) .bot :: counterexampleS τ A ::
      Formula.imp (counterexampleS τ A) (Formula.all τ A).neg.neg :: Γ) (hmem := by simp))
  simp only [Formula.openFormula_imp, Formula.openFormula_neg] at hSx
  exact .impElim hSx (vAx.neg.neg_impIntro (ValidSys.neg_elim
    (.impElim ((vS.imp vAllA.neg.neg).assume) (vS.assume)) (vAllA.neg_impIntro
      (ValidSys.neg_elim vAx.neg.assume (dAllE (t := .fvar x τ) vAllA.assume)))))

/-- Closed **Remark 3.6 (`Remark:AddST`)**:
$\mathsf{MA}^\omega \vdash (S \to T)^{\mathbf{F}} \to S \to T$. -/
theorem remark_addST_provable {τ : Ty} {t : Term} (ht : t.typeOf = some .bool)
    (hbv : t.bvarHasType 0 τ = true) (hnl : t.noLooseBVar 1 = true) :
    Provable .MA (.imp (((counterexampleS τ (.atom t)).imp
      (counterexampleT τ (.atom t))).substBot .falsehood)
      ((counterexampleS τ (.atom t)).imp (counterexampleT τ (.atom t)))) :=
  (provable_iff _ _).mpr (derives_remark_addST ht hbv hnl)

/-- Boundary case 1 of Remark 3.6: when $A = \mathbf{T}$, $S \to T \in \mathcal{D}$ for every
$\tau$ because $\mathbf{T} \in \mathcal{R}$. -/
theorem remark_addST_definite_of_top (τ : Ty) :
    ((counterexampleS τ .top).imp (counterexampleT τ .top)).isDefinite = true := by
  simp [counterexampleS_def, counterexampleT_def, Formula.top_def,
    Formula.neg_def, Formula.falsehood_def]

/-- Boundary case 2 of Remark 3.6: when $\tau = \mathbb{B}$, $S \to T \in \mathcal{D}$ for every
well-typed prime $\mathsf{at}(t)$ since $\forall_x \mathsf{at}(t) \in \mathcal{D} \cap
\mathcal{Q}_{\mathbf{F}}$. -/
theorem remark_addST_definite_of_bool {t : Term} (ht : t.typeOf = some .bool)
    (hbv : t.bvarHasType 0 .bool = true) :
    ((counterexampleS .bool (.atom t)).imp
      (counterexampleT .bool (.atom t))).isDefinite = true := by
  have ht' : (t.openTerm 0 .tt).typeOf = some .bool := by
    rw [Term.typeOf_openTerm (by simp) hbv, ht]
  have hf' : (t.openTerm 0 .ff).typeOf = some .bool := by
    rw [Term.typeOf_openTerm (by simp) hbv, ht]
  simp [counterexampleS_def, counterexampleT_def, Formula.neg_def, Formula.falsehood_def,
    ht, hbv, ht', hf']

/-- Sharp equivalence for Remark 3.6 (`Remark:AddST`): for any well-typed prime formula
$\mathsf{at}(t)$ with bound variable $0 : \tau$, $S \to T \notin \mathcal{D}$ holds if and only if
$\tau \neq \mathbb{B}$ and $t \neq \mathsf{tt}$ (i.e., $A \neq \mathbf{T}$). -/
theorem remark_addST_not_definite_iff {τ : Ty} {t : Term}
    (ht : t.typeOf = some .bool) (hbv : t.bvarHasType 0 τ = true) :
    ((counterexampleS τ (.atom t)).imp (counterexampleT τ (.atom t))).isDefinite = false ↔
      τ ≠ .bool ∧ t ≠ .tt := by
  constructor
  · intro h
    refine ⟨fun hτ ↦ ?_, fun htt ↦ ?_⟩
    · subst hτ; simp [remark_addST_definite_of_bool ht hbv] at h
    · subst htt; simp [Formula.top_def ▸ remark_addST_definite_of_top τ] at h
  · rintro ⟨hτ, htt⟩
    exact remark_addST_not_definite hτ htt

/-- Closed witness for Remark 3.6: $\tau = \mathbb{N}$ and $A = \mathsf{at}(\mathrm{even}(x))$
give a closed well-typed $\mathsf{MA}^\omega$-formula $S \to T \notin \mathcal{D}$ with
$A \neq \bot, \mathbf{F}, \mathbf{T}$ and $\mathsf{MA}^\omega \vdash (S \to T)^{\mathbf{F}} \to
S \to T$. -/
theorem remark_addST_witness :
    ∃ A : Formula, A.isPrimePos = true ∧ A ≠ .bot ∧ A ≠ .falsehood ∧ A ≠ .top ∧
      let S := counterexampleS .nat A; let T := counterexampleT .nat A
      (S.imp T).isClosed = true ∧ (S.imp T).isMAForm = true ∧ (S.imp T).WellTyped = true ∧
        (S.imp T).isDefinite = false ∧
        Provable .MA (.imp ((S.imp T).substBot .falsehood) (S.imp T)) := by
  let evenTerm : Term :=
    .app (.app (.app (.recNat .bool) (.bvar 0 .nat)) .tt)
      (.lam .nat (.lam .bool (.app (.app (.app (.cases .bool) (.bvar 0 .bool)) .ff) .tt)))
  let A : Formula := .atom evenTerm
  have ht : evenTerm.typeOf = some .bool := by simp [evenTerm]
  have hbv : evenTerm.bvarHasType 0 .nat = true := by simp [evenTerm]
  have hnl : evenTerm.noLooseBVar 1 = true := by simp [evenTerm]
  have hcl : evenTerm.isClosedAt 1 = true := by simp [evenTerm]
  refine ⟨A, by simp [A, ht], by simp [A], by simp [A, Formula.falsehood_def, evenTerm],
    by simp [A, Formula.top_def, evenTerm], ?_, ?_, ?_,
    remark_addST_not_definite (by simp) (by simp [evenTerm]), remark_addST_provable ht hbv hnl⟩
  · simp [counterexampleS_def, counterexampleT_def, A, Formula.isClosed_def, Formula.neg_def,
      Formula.falsehood_def, hcl]
  · simp [counterexampleS_def, counterexampleT_def, A, Formula.neg_def, Formula.falsehood_def, ht]
  · simp [counterexampleS_def, counterexampleT_def, A, Formula.neg_def, Formula.falsehood_def, hbv]

end Papers.arxiv_2605_20452
