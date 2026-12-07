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

public import Papers.arxiv_2605_20452.LocallyNameless

/-!
# Gentzen Natural Deduction Calculus and Structural Rules

Natural deduction calculi for $\mathsf{NA}^\omega$, $\mathsf{MA}^\omega$, $\mathsf{HA}^\omega$,
and $\mathsf{PA}^\omega$, closed derivability, consistency, well-formedness invariants, structural
rules (weakening, capture-avoiding substitution, cut), congruence rules under bi-implication, and
embeddings between the four systems.

## Main declarations

- `Papers.arxiv_2605_20452.Derives`, `Provable`, `System.IsConsistent`: natural deduction
  derivability $\Gamma \vdash_{\mathsf{XA}^\omega} A$, closed derivability
  $\mathsf{XA}^\omega \vdash A$, and consistency $\mathsf{XA}^\omega \nvdash \mathbf{F}$.
- `Papers.arxiv_2605_20452.ValidSys`: bundled well-formedness predicate for a formula in
  system `sys`.
- `Papers.arxiv_2605_20452.Derives.weakening`, `Derives.substFormula`, `Derives.cut`,
  `Derives.all_cong`, `Derives.imp_cong`, `Derives.and_cong`, `Derives.or_cong`,
  `Derives.ex_cong`: structural and congruence rules.
- `Papers.arxiv_2605_20452.Derives.toHA`, `Derives.toPA`, `Derives.na_to_pa`: syntactic
  embeddings between $\mathsf{NA}^\omega$, $\mathsf{HA}^\omega$, and $\mathsf{PA}^\omega$.

## Source correspondence

- `ATrans.tex` (`arXiv:2605.20452v3`, Section 2.1, Remark 2.4,
  Definition 2.7).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_20452

/-! ### Gentzen Natural Deduction Calculus (Definition 2.7 & Remark 2.4) -/

/-- Natural deduction derivability $\Gamma \vdash_{\mathsf{XA}^\omega} A$ for
$\mathsf{XA}^\omega \in \{\mathsf{NA}^\omega, \mathsf{MA}^\omega, \mathsf{HA}^\omega,
\mathsf{PA}^\omega\}$ (Definition 2.7 and Remark 2.4). -/
inductive Derives (sys : System) : List Formula → Formula → Prop
  | assume {Γ : List Formula} {A : Formula} (hA : sys.HasFormula A = true)
      (hnl : A.noLooseBVar 0 = true) (hwt : A.WellTyped = true) (hmem : A ∈ Γ) : Derives sys Γ A
  | truth {Γ : List Formula} : Derives sys Γ .top
  | conv {Γ : List Formula} {t s : Term} (hs : s.typeOf = some .bool)
      (hsnl : s.noLooseBVar 0 = true) (hconv : ValidBetaIotaConv t s) :
      Derives sys Γ (.atom t) → Derives sys Γ (.atom s)
  | boolCases {Γ : List Formula} {A : Formula} (hA : sys.HasFormula A = true)
      (hbv : A.bvarHasType 0 .bool = true) (hnl : A.noLooseBVar 1 = true)
      (hwt : A.WellTyped = true) :
      Derives sys Γ (.all .bool (.imp (A.openFormula 0 .tt) (.imp (A.openFormula 0 .ff) A)))
  | natInd {Γ : List Formula} {A : Formula} (hA : sys.HasFormula A = true)
      (hbv : A.bvarHasType 0 .nat = true) (hnl : A.noLooseBVar 1 = true)
      (hwt : A.WellTyped = true) :
      Derives sys Γ (.all .nat (.imp (A.openFormula 0 .zero)
        (.imp (.all .nat (.imp A (A.substBVar 0 (.app .succ (.bvar 0 .nat))))) A)))
  | listInd {Γ : List Formula} (ρ : Ty) {A : Formula} (hA : sys.HasFormula A = true)
      (hbv : A.bvarHasType 0 (.list ρ) = true) (hnl : A.noLooseBVar 1 = true)
      (hwt : A.WellTyped = true) :
      Derives sys Γ (.all (.list ρ) (.imp (A.openFormula 0 (.nil ρ))
        (.imp (.all ρ (.all (.list ρ) (.imp A
          (A.substBVar 0 (.app (.app (.cons ρ) (.bvar 1 ρ)) (.bvar 0 (.list ρ))))))) A)))
  | andIntro {Γ : List Formula} {A B : Formula} :
      Derives sys Γ A → Derives sys Γ B → Derives sys Γ (.and A B)
  | andElim0 {Γ : List Formula} {A B : Formula} : Derives sys Γ (.and A B) → Derives sys Γ A
  | andElim1 {Γ : List Formula} {A B : Formula} : Derives sys Γ (.and A B) → Derives sys Γ B
  | impIntro {Γ : List Formula} {A B : Formula} (hA : sys.HasFormula A = true)
      (hnl : A.noLooseBVar 0 = true) (hwt : A.WellTyped = true) :
      Derives sys (A :: Γ) B → Derives sys Γ (.imp A B)
  | impElim {Γ : List Formula} {A B : Formula} :
      Derives sys Γ (.imp A B) → Derives sys Γ A → Derives sys Γ B
  | allIntro {Γ : List Formula} {τ : Ty} {x : ℕ} {A : Formula}
      (hA : sys.HasFormula A = true) (hbv : A.bvarHasType 0 τ = true)
      (hnl : A.noLooseBVar 1 = true) (hwt : A.WellTyped = true)
      (hxA : A.hasFVar x τ = false) (hxΓ : ∀ B ∈ Γ, B.hasFVar x τ = false) :
      Derives sys Γ (A.openFormula 0 (.fvar x τ)) → Derives sys Γ (.all τ A)
  | allElim {Γ : List Formula} {τ : Ty} {t : Term} {A : Formula}
      (ht : t.typeOf = some τ) (htnl : t.noLooseBVar 0 = true)
      (hAt : sys.HasFormula (A.openFormula 0 t) = true) :
      Derives sys Γ (.all τ A) → Derives sys Γ (A.openFormula 0 t)
  | botPlus {Γ : List Formula} (hsys : sys = .MA) : Derives sys Γ (.imp .falsehood .bot)
  | orIntro0 {Γ : List Formula} {A B : Formula}
      (hsys : sys = .HA ∨ sys = .PA) (hB : sys.HasFormula B = true)
      (hBnl : B.noLooseBVar 0 = true) (hBwt : B.WellTyped = true) :
      Derives sys Γ A → Derives sys Γ (.or A B)
  | orIntro1 {Γ : List Formula} {A B : Formula}
      (hsys : sys = .HA ∨ sys = .PA) (hA : sys.HasFormula A = true)
      (hAnl : A.noLooseBVar 0 = true) (hAwt : A.WellTyped = true) :
      Derives sys Γ B → Derives sys Γ (.or A B)
  | orElim {Γ : List Formula} {A B C : Formula} (hsys : sys = .HA ∨ sys = .PA) :
      Derives sys Γ (.or A B) → Derives sys Γ (.imp A C) → Derives sys Γ (.imp B C) →
      Derives sys Γ C
  | existsIntro {Γ : List Formula} {τ : Ty} {t : Term} {A : Formula}
      (hsys : sys = .HA ∨ sys = .PA) (ht : t.typeOf = some τ) (htnl : t.noLooseBVar 0 = true)
      (hA : sys.HasFormula A = true) (hbv : A.bvarHasType 0 τ = true)
      (hnl : A.noLooseBVar 1 = true) (hwt : A.WellTyped = true) :
      Derives sys Γ (A.openFormula 0 t) → Derives sys Γ (.ex τ A)
  | existsElim {Γ : List Formula} {τ : Ty} {x : ℕ} {A C : Formula}
      (hsys : sys = .HA ∨ sys = .PA) (hxA : A.hasFVar x τ = false)
      (hxC : C.hasFVar x τ = false) (hxΓ : ∀ B ∈ Γ, B.hasFVar x τ = false) :
      Derives sys Γ (.ex τ A) → Derives sys (A.openFormula 0 (.fvar x τ) :: Γ) C →
      Derives sys Γ C
  | lem {Γ : List Formula} {A : Formula} (hsys : sys = .PA) (hA : sys.HasFormula A = true)
      (hnl : A.noLooseBVar 0 = true) (hwt : A.WellTyped = true) :
      Derives sys Γ (.or A (.neg A))

/-- Closed derivability $\mathsf{XA}^\omega \vdash A$ (derivation with no open assumptions). -/
def Provable (sys : System) (A : Formula) : Prop := Derives sys [] A

lemma provable_def (sys : System) (A : Formula) : Provable sys A = Derives sys [] A := by
  simp [Provable]

@[simp] lemma provable_iff (sys : System) (A : Formula) : Provable sys A ↔ Derives sys [] A := by
  simp [Provable]

/-- Consistency of system `sys`: $\mathbf{F}$ is not derivable in `sys`. -/
def System.IsConsistent (sys : System) : Prop := ¬ Provable sys .falsehood

lemma System.isConsistent_def (sys : System) : sys.IsConsistent = ¬ Provable sys .falsehood := by
  simp [System.IsConsistent]

lemma System.isConsistent_iff (sys : System) : sys.IsConsistent ↔ ¬ Provable sys .falsehood := by
  simp [System.IsConsistent]

/-- Bundled well-formedness predicate for a formula in system `sys`. -/
structure ValidSys (sys : System) (A : Formula) : Prop where
  has : sys.HasFormula A = true
  nl : A.noLooseBVar 0 = true
  wt : A.WellTyped = true

lemma ValidSys.ff {sys : System} : ValidSys sys .falsehood :=
  ⟨by cases sys <;> simp, by simp [Formula.falsehood_def], by simp⟩
lemma ValidSys.imp {sys : System} {A B : Formula} (hA : ValidSys sys A)
    (hB : ValidSys sys B) : ValidSys sys (.imp A B) :=
  ⟨hasFormula_imp_iff.mpr ⟨hA.has, hB.has⟩, by simp [hA.nl, hB.nl], by simp [hA.wt, hB.wt]⟩
lemma ValidSys.and {sys : System} {A B : Formula} (hA : ValidSys sys A)
    (hB : ValidSys sys B) : ValidSys sys (.and A B) :=
  ⟨hasFormula_and_iff.mpr ⟨hA.has, hB.has⟩, by simp [hA.nl, hB.nl], by simp [hA.wt, hB.wt]⟩
lemma ValidSys.neg {sys : System} {A : Formula} (hA : ValidSys sys A) :
    ValidSys sys (.neg A) := by rw [Formula.neg_def]; exact hA.imp .ff
lemma ValidSys.or {sys : System} {A B : Formula} (hsys : sys = .HA ∨ sys = .PA)
    (hA : ValidSys sys A) (hB : ValidSys sys B) : ValidSys sys (.or A B) := by
  have ha := hA.has; have hb := hB.has
  refine ⟨?_, by simp [hA.nl, hB.nl], by simp [hA.wt, hB.wt]⟩
  rcases hsys with rfl | rfl <;>
    simp only [System.hasFormula_HA, System.hasFormula_PA, Formula.isHAForm_or,
      Bool.and_eq_true] at ha hb ⊢ <;> exact ⟨ha, hb⟩
lemma ValidSys.all {sys : System} {τ : Ty} {A : Formula} (hA : sys.HasFormula A = true)
    (hbv : A.bvarHasType 0 τ = true) (hnl : A.noLooseBVar 1 = true) (hwt : A.WellTyped = true) :
    ValidSys sys (.all τ A) :=
  ⟨hasFormula_all_iff.mpr hA, by simp [hnl], by simp [hbv, hwt]⟩
lemma ValidSys.ex {sys : System} {τ : Ty} {A : Formula} (hsys : sys = .HA ∨ sys = .PA)
    (hA : sys.HasFormula A = true) (hbv : A.bvarHasType 0 τ = true) (hnl : A.noLooseBVar 1 = true)
    (hwt : A.WellTyped = true) : ValidSys sys (.ex τ A) :=
  ⟨by rcases hsys with rfl | rfl <;> simp_all, by simp [hnl], by simp [hbv, hwt]⟩
lemma valid_imp_iff {sys : System} {A B : Formula} :
    ValidSys sys (.imp A B) ↔ ValidSys sys A ∧ ValidSys sys B where
  mp h := by
    have hnl := h.nl; have hwt := h.wt
    simp only [Formula.noLooseBVar_imp, Formula.wellTyped_imp, Bool.and_eq_true] at hnl hwt
    exact ⟨⟨(hasFormula_imp_iff.mp h.has).1, hnl.1, hwt.1⟩,
      ⟨(hasFormula_imp_iff.mp h.has).2, hnl.2, hwt.2⟩⟩
  mpr h := h.1.imp h.2
lemma valid_and_iff {sys : System} {A B : Formula} :
    ValidSys sys (.and A B) ↔ ValidSys sys A ∧ ValidSys sys B where
  mp h := by
    have hnl := h.nl; have hwt := h.wt
    simp only [Formula.noLooseBVar_and, Formula.wellTyped_and, Bool.and_eq_true] at hnl hwt
    exact ⟨⟨(hasFormula_and_iff.mp h.has).1, hnl.1, hwt.1⟩,
      ⟨(hasFormula_and_iff.mp h.has).2, hnl.2, hwt.2⟩⟩
  mpr h := h.1.and h.2
lemma ValidSys.indSchema {sys : System} {τ : Ty} {B0 Step A : Formula}
    (vB0 : ValidSys sys B0) (vStep : ValidSys sys Step) (hA : sys.HasFormula A = true)
    (hbv : A.bvarHasType 0 τ = true) (hnl : A.noLooseBVar 1 = true) (hwt : A.WellTyped = true) :
    ValidSys sys (.all τ (.imp B0 (.imp Step A))) :=
  ValidSys.all (hasFormula_imp_iff.mpr ⟨vB0.has, hasFormula_imp_iff.mpr ⟨vStep.has, hA⟩⟩)
    (by simp [formula_bvarHasType_of_noLooseBVar (Nat.le_refl _) vB0.nl,
          formula_bvarHasType_of_noLooseBVar (Nat.le_refl _) vStep.nl, hbv])
    (by simp [Formula.noLooseBVar_mono (Nat.zero_le 1) _ vB0.nl,
          Formula.noLooseBVar_mono (Nat.zero_le 1) _ vStep.nl, hnl])
    (by simp [vB0.wt, vStep.wt, hwt])

private lemma Derives.valid_aux {sys : System} {Γ : List Formula} {A : Formula}
    (h : Derives sys Γ A) : ValidSys sys A := by
  induction h with
  | assume hA hnl hwt _ => exact ⟨hA, hnl, hwt⟩
  | truth => exact ⟨by cases sys <;> simp, by simp [Formula.top_def], by simp⟩
  | botPlus hsys => subst hsys; exact ValidSys.ff.imp ⟨by simp, by simp, by simp⟩
  | conv hs hsnl _ _ => exact ⟨by cases sys <;> simp [hs], by simpa using hsnl, by simp⟩
  | @boolCases _ A hA hbv hnl hwt =>
    have v0 : ValidSys sys (A.openFormula 0 .tt) :=
      ⟨System.hasFormula_openFormula (u := .tt) (by simp) hbv hA,
        noLooseBVar_openFormula (u := .tt) (by simp) hnl,
        wellTyped_openFormula (u := .tt) (by simp) hwt⟩
    have v1 : ValidSys sys (A.openFormula 0 .ff) :=
      ⟨System.hasFormula_openFormula (u := .ff) (by simp) hbv hA,
        noLooseBVar_openFormula (u := .ff) (by simp) hnl,
        wellTyped_openFormula (u := .ff) (by simp) hwt⟩
    exact ValidSys.indSchema v0 v1 hA hbv hnl hwt
  | @natInd _ A hA hbv hnl hwt =>
    have hsu : (A.substBVar 0 (.app .succ (.bvar 0 .nat))).noLooseBVar 1 = true := by
      simpa using noLooseBVar_substBVar (k := 0) (m := 1) (u := .app .succ (.bvar 0 .nat))
        (by simp) hnl
    have hsbv : (A.substBVar 0 (.app .succ (.bvar 0 .nat))).bvarHasType 0 .nat = true :=
      bvarHasType_substBVar0 (u := .app .succ (.bvar 0 .nat)) (by simp) hbv
    have vStep := ValidSys.all (hasFormula_imp_iff.mpr
      ⟨hA, System.hasFormula_substBVar (u := .app .succ (.bvar 0 .nat)) (by simp) hbv hA⟩)
      (by simp only [Formula.bvarHasType_imp, Bool.and_eq_true]; exact ⟨hbv, hsbv⟩)
      (by simp [hnl, hsu]) (by simp [hwt, wellTyped_substBVar0 hwt])
    exact ValidSys.indSchema ⟨System.hasFormula_openFormula (u := .zero) (by simp) hbv hA,
      noLooseBVar_openFormula (u := .zero) (by simp) hnl,
      wellTyped_openFormula (u := .zero) (by simp) hwt⟩ vStep hA hbv hnl hwt
  | @listInd _ ρ A hA hbv hnl hwt =>
    let uC : Term := .app (.app (.cons ρ) (.bvar 1 ρ)) (.bvar 0 (.list ρ))
    have hsu : (A.substBVar 0 uC).noLooseBVar 2 = true := by
      simpa using noLooseBVar_substBVar (k := 0) (m := 2) (u := uC) (by simp [uC]) hnl
    have hbvr := formula_bvarHasType_of_noLooseBVar (σ := ρ) (Nat.le_refl 1) hnl
    have hsbvr := bvarHasType_substBVar0_of_noLooseBVar1 (u := uC) (m := 1) (σ := ρ)
      (by simp [uC]) hnl
    have hsbvl := bvarHasType_substBVar0 (u := uC) (σ := .list ρ) (by simp [uC]) hbv
    have vStep := ValidSys.all (hasFormula_all_iff.mpr (hasFormula_imp_iff.mpr
      ⟨hA, System.hasFormula_substBVar (u := uC) (by simp [uC]) hbv hA⟩))
      (by simp only [Formula.bvarHasType_all, Formula.bvarHasType_imp, Bool.and_eq_true]
          exact ⟨hbvr, hsbvr⟩)
      (by simp [Formula.noLooseBVar_mono (by omega : 1 ≤ 2) _ hnl, hsu])
      (by simp only [Formula.wellTyped_all, Formula.wellTyped_imp, Formula.bvarHasType_imp,
            Bool.and_eq_true]
          exact ⟨⟨hbv, hsbvl⟩, hwt, wellTyped_substBVar0 hwt⟩)
    exact ValidSys.indSchema ⟨System.hasFormula_openFormula (u := .nil ρ) (by simp) hbv hA,
      noLooseBVar_openFormula (u := .nil ρ) (by simp) hnl,
      wellTyped_openFormula (u := .nil ρ) (by simp) hwt⟩ vStep hA hbv hnl hwt
  | andIntro _ _ ihA ihB => exact ihA.and ihB
  | andElim0 _ ih => exact (valid_and_iff.mp ih).1 | andElim1 _ ih => exact (valid_and_iff.mp ih).2
  | impIntro hA hnl hwt _ ihB => exact (⟨hA, hnl, hwt⟩ : ValidSys sys _).imp ihB
  | impElim _ _ ih _ | orElim _ _ _ _ _ ih _ => exact (valid_imp_iff.mp ih).2
  | allIntro hA hbv hnl hwt _ _ _ _ => exact ValidSys.all hA hbv hnl hwt
  | allElim _ htnl hAt _ ih =>
    have hwt := ih.wt; simp only [Formula.wellTyped_all, Bool.and_eq_true] at hwt
    exact ⟨hAt, noLooseBVar_openFormula htnl (by simpa using ih.nl),
      wellTyped_openFormula htnl hwt.2⟩
  | orIntro0 hsys hB hBnl hBwt _ ihA => exact ihA.or hsys ⟨hB, hBnl, hBwt⟩
  | orIntro1 hsys hA hAnl hAwt _ ihB => exact (⟨hA, hAnl, hAwt⟩ : ValidSys sys _).or hsys ihB
  | existsIntro hsys _ _ hA hbv hnl hwt _ _ => exact ValidSys.ex hsys hA hbv hnl hwt
  | existsElim _ _ _ _ _ _ _ ihC => exact ihC
  | lem hsys hA hnl hwt =>
    have vA : ValidSys sys _ := ⟨hA, hnl, hwt⟩; exact vA.or (Or.inr hsys) vA.neg

/-- Every derivable formula belongs to the formula language of `sys`. -/
theorem Derives.hasFormula {sys : System} {Γ : List Formula} {A : Formula}
    (h : Derives sys Γ A) : sys.HasFormula A = true := (valid_aux h).has
/-- Every derivable formula has no loose de Bruijn indices. -/
theorem Derives.noLooseBVar {sys : System} {Γ : List Formula} {A : Formula}
    (h : Derives sys Γ A) : A.noLooseBVar 0 = true := (valid_aux h).nl
/-- Every derivable formula has well-typed bound variables at every quantifier. -/
theorem Derives.wellTyped {sys : System} {Γ : List Formula} {A : Formula}
    (h : Derives sys Γ A) : A.WellTyped = true := (valid_aux h).wt

lemma ValidSys.assume {sys : System} {Γ : List Formula} {A : Formula}
    (hA : ValidSys sys A) (hmem : A ∈ Γ := by simp) : Derives sys Γ A :=
  .assume hA.has hA.nl hA.wt hmem
lemma ValidSys.impIntro {sys : System} {Γ : List Formula} {A B : Formula}
    (hA : ValidSys sys A) (h : Derives sys (A :: Γ) B) : Derives sys Γ (.imp A B) :=
  .impIntro hA.has hA.nl hA.wt h
lemma ValidSys.iff_refl {sys : System} {Γ : List Formula} {A : Formula}
    (hA : ValidSys sys A) : Derives sys Γ (.iff A A) := by
  rw [Formula.iff_def]; exact .andIntro (hA.impIntro hA.assume) (hA.impIntro hA.assume)
lemma dAllE {sys : System} {Γ : List Formula} {τ : Ty} {t : Term} {A : Formula}
    (h : Derives sys Γ (.all τ A)) (ht : t.typeOf = some τ := by simp)
    (htnl : t.noLooseBVar 0 = true := by simp) : Derives sys Γ (A.openFormula 0 t) := by
  have hw := h.wellTyped; simp only [Formula.wellTyped_all, Bool.and_eq_true] at hw
  exact .allElim ht htnl
    (System.hasFormula_openFormula ht hw.1 (hasFormula_all_iff.mp h.hasFormula)) h
lemma ValidSys.allI {sys : System} {Γ : List Formula} {τ : Ty} {x : ℕ} {A : Formula}
    (vAll : ValidSys sys (.all τ A)) (hxA : A.hasFVar x τ = false)
    (hxΓ : ∀ B ∈ Γ, B.hasFVar x τ = false)
    (h : Derives sys Γ (A.openFormula 0 (.fvar x τ))) : Derives sys Γ (.all τ A) := by
  have hw := vAll.wt; simp only [Formula.wellTyped_all, Bool.and_eq_true] at hw
  exact .allIntro (hasFormula_all_iff.mp vAll.has) hw.1 (by simpa using vAll.nl) hw.2 hxA hxΓ h
lemma ValidSys.exI {sys : System} {Γ : List Formula} {τ : Ty} {t : Term} {A : Formula}
    (hsys : sys = .HA ∨ sys = .PA) (vEx : ValidSys sys (.ex τ A))
    (ht : t.typeOf = some τ := by simp) (htnl : t.noLooseBVar 0 = true := by simp)
    (h : Derives sys Γ (A.openFormula 0 t)) : Derives sys Γ (.ex τ A) := by
  have hw := vEx.wt; simp only [Formula.wellTyped_ex, Bool.and_eq_true] at hw
  have hA : sys.HasFormula A = true := by
    have hh := vEx.has; rcases hsys with rfl | rfl <;> simpa using hh
  exact .existsIntro hsys ht htnl hA hw.1 (by simpa using vEx.nl) hw.2 h
lemma ValidSys.orI0 {sys : System} {Γ : List Formula} {A B : Formula}
    (hsys : sys = .HA ∨ sys = .PA) (vB : ValidSys sys B) (h : Derives sys Γ A) :
    Derives sys Γ (.or A B) := .orIntro0 hsys vB.has vB.nl vB.wt h
lemma ValidSys.orI1 {sys : System} {Γ : List Formula} {A B : Formula}
    (hsys : sys = .HA ∨ sys = .PA) (vA : ValidSys sys A) (h : Derives sys Γ B) :
    Derives sys Γ (.or A B) := .orIntro1 hsys vA.has vA.nl vA.wt h

/-! ### Structural, Congruence, Embedding, and Substitution Lemmas -/

namespace Derives

lemma valid_of_derives {sys : System} {Γ : List Formula} {A : Formula}
    (h : Derives sys Γ A) : ValidSys sys A := valid_aux h
lemma valid_iff_iff {sys : System} {A B : Formula} :
    ValidSys sys (.iff A B) ↔ ValidSys sys A ∧ ValidSys sys B where
  mp h := by
    rw [Formula.iff_def] at h; exact valid_imp_iff.mp (valid_and_iff.mp h).1
  mpr h := by
    rw [Formula.iff_def]; exact (h.1.imp h.2).and (h.2.imp h.1)
lemma noLooseBVar_substEnv_formula {k : ℕ} {env : ℕ → Ty → Term} {A : Formula}
    (hnl : ∀ x τ, (env x τ).noLooseBVar 0 = true) (hA : A.noLooseBVar k = true) :
    (A.substEnv env).noLooseBVar k = true := by
  induction A generalizing k with
  | atom _ =>
    simp only [Formula.substEnv_atom, Formula.noLooseBVar_atom] at hA ⊢
    exact Term.noLooseBVar_substEnv hnl hA
  | _ => simp_all
lemma wellTyped_substEnv_formula {env : ℕ → Ty → Term} {A : Formula}
    (hnl : ∀ x τ, (env x τ).noLooseBVar 0 = true) (hA : A.WellTyped = true) :
    (A.substEnv env).WellTyped = true := by
  induction A with
  | all _ _ ih =>
    simp only [Formula.wellTyped_all, Bool.and_eq_true] at hA
    simp [bvarHasType_substEnv_formula hnl hA.1, ih hA.2]
  | ex _ _ ih =>
    simp only [Formula.wellTyped_ex, Bool.and_eq_true] at hA
    simp [bvarHasType_substEnv_formula hnl hA.1, ih hA.2]
  | _ => simp_all

private def substEnvExtend (z : ℕ) (σ : Ty) (y : ℕ) (env : ℕ → Ty → Term) : ℕ → Ty → Term :=
  fun x τ ↦ if x = z ∧ τ = σ then .fvar y σ else env x τ

private lemma substEnvExtend_eq {z : ℕ} {σ : Ty} {y : ℕ} {env : ℕ → Ty → Term} {B : Formula}
    (hz : B.hasFVar z σ = false) : B.substEnv (substEnvExtend z σ y env) = B.substEnv env :=
  Formula.substEnv_congr fun x τ hx ↦ by
    have hne : ¬ (x = z ∧ τ = σ) := by rintro ⟨rfl, rfl⟩; rw [hz] at hx; cases hx
    simp [substEnvExtend, hne]

private lemma substEnv_weakening {sys : System} {Γ : List Formula} {A : Formula}
    (h : Derives sys Γ A) : ∀ {env : ℕ → Ty → Term} {Δ : List Formula},
      (∀ x τ, (env x τ).typeOf = some τ) → (∀ x τ, (env x τ).noLooseBVar 0 = true) →
      (∀ B ∈ Γ, B.substEnv env ∈ Δ) → Derives sys Δ (A.substEnv env) := by
  have mkV : ∀ {env : ℕ → Ty → Term} {B : Formula}, (∀ x τ, (env x τ).typeOf = some τ) →
      (∀ x τ, (env x τ).noLooseBVar 0 = true) → sys.HasFormula B = true →
      B.noLooseBVar 0 = true → B.WellTyped = true → ValidSys sys (B.substEnv env) :=
    fun hty hnl hB hBnl hBwt ↦ ⟨System.hasFormula_substEnv hty hB,
      noLooseBVar_substEnv_formula hnl hBnl, wellTyped_substEnv_formula hnl hBwt⟩
  induction h with
  | assume hA hnl hwt hmem => exact fun hty hnl_e hΔ ↦ (mkV hty hnl_e hA hnl hwt).assume (hΔ _ hmem)
  | truth =>
    exact fun _ _ _ ↦ by
      simp only [Formula.top_def, Formula.substEnv_atom, Term.substEnv_tt]
      exact Formula.top_def ▸ .truth
  | conv hs hsnl hconv _ ih =>
    exact fun hty hnl hΔ ↦ by
      simp only [Formula.substEnv_atom]
      exact .conv (by rw [Term.typeOf_substEnv hty, hs]) (Term.noLooseBVar_substEnv hnl hsnl)
        (hconv.substEnv _ hty hnl) (by simpa using ih hty hnl hΔ)
  | boolCases hA hbv hnl hwt | natInd hA hbv hnl hwt | listInd _ hA hbv hnl hwt =>
    intro env Δ hty hnl_e _
    simp only [Formula.substEnv_all, Formula.substEnv_imp, Formula.substEnv_openFormula hnl_e,
      Formula.substEnv_substBVar hnl_e, Term.substEnv_tt, Term.substEnv_ff, Term.substEnv_zero,
      Term.substEnv_app, Term.substEnv_succ, Term.substEnv_bvar, Term.substEnv_nil,
      Term.substEnv_cons]
    have h1 := System.hasFormula_substEnv hty hA; have h2 := bvarHasType_substEnv_formula hnl_e hbv
    have h3 := noLooseBVar_substEnv_formula hnl_e hnl
    have h4 := wellTyped_substEnv_formula hnl_e hwt
    first | exact .boolCases h1 h2 h3 h4 | exact .natInd h1 h2 h3 h4 | exact .listInd _ h1 h2 h3 h4
  | andIntro _ _ ihA ihB =>
    exact fun hty hnl hΔ ↦ by
      simp only [Formula.substEnv_and]; exact .andIntro (ihA hty hnl hΔ) (ihB hty hnl hΔ)
  | andElim0 _ ih => exact fun hty hnl hΔ ↦ .andElim0 (by simpa using ih hty hnl hΔ)
  | andElim1 _ ih => exact fun hty hnl hΔ ↦ .andElim1 (by simpa using ih hty hnl hΔ)
  | impIntro hA hnl hwt _ ihB =>
    intro env Δ hty hnl_e hΔ; simp only [Formula.substEnv_imp]
    refine (mkV hty hnl_e hA hnl hwt).impIntro (ihB hty hnl_e fun C hC ↦ ?_)
    rcases List.mem_cons.mp hC with rfl | hmem
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hΔ C hmem)
  | impElim _ _ ihAB ihA =>
    exact fun hty hnl hΔ ↦ .impElim (by simpa using ihAB hty hnl hΔ) (ihA hty hnl hΔ)
  | @allIntro _ σ z A' hA hbv hnl hwt hzA hzΓ _ ih =>
    intro env Δ hty hnl_e hΔ; let y := freshVar ((A'.substEnv env) :: Δ)
    have hsub := ih (env := substEnvExtend z σ y env) (Δ := Δ)
      (fun x τ ↦ by by_cases h : x = z ∧ τ = σ <;> simp [substEnvExtend, h, hty])
      (fun x τ ↦ by by_cases h : x = z ∧ τ = σ <;> simp [substEnvExtend, h, hnl_e])
      fun B hB ↦ by rw [substEnvExtend_eq (hzΓ B hB)]; exact hΔ B hB
    have hfn : substEnvExtend z σ y env = fun x τ ↦ if x = z ∧ τ = σ then .fvar y σ else env x τ :=
      funext fun x ↦ funext fun τ ↦ by simp [substEnvExtend, eq_comm]
    rw [hfn, Formula.substEnv_openFormula_fvar hnl_e hzA] at hsub
    simp only [Formula.substEnv_all]
    exact .allIntro (System.hasFormula_substEnv hty hA) (bvarHasType_substEnv_formula hnl_e hbv)
      (noLooseBVar_substEnv_formula hnl_e hnl) (wellTyped_substEnv_formula hnl_e hwt)
      (freshVar_spec List.mem_cons_self σ)
      (fun B hB ↦ freshVar_spec (List.mem_cons_of_mem _ hB) σ) hsub
  | @allElim _ τ t A ht htnl _ _ ih =>
    intro env Δ hty hnl hΔ; have hsub := ih hty hnl hΔ; simp only [Formula.substEnv_all] at hsub
    rw [Formula.substEnv_openFormula hnl]
    exact dAllE hsub (by rw [Term.typeOf_substEnv hty, ht]) (Term.noLooseBVar_substEnv hnl htnl)
  | botPlus hsys =>
    exact fun _ _ _ ↦ by
      simp only [Formula.falsehood_def, Formula.substEnv_imp, Formula.substEnv_atom,
        Formula.substEnv_bot, Term.substEnv_ff]
      exact Formula.falsehood_def ▸ .botPlus hsys
  | orIntro0 hsys hB hBnl hBwt _ ihA =>
    exact fun hty hnl hΔ ↦ by
      simp only [Formula.substEnv_or]
      exact (mkV hty hnl hB hBnl hBwt).orI0 hsys (ihA hty hnl hΔ)
  | orIntro1 hsys hA hAnl hAwt _ ihB =>
    exact fun hty hnl hΔ ↦ by
      simp only [Formula.substEnv_or]
      exact (mkV hty hnl hA hAnl hAwt).orI1 hsys (ihB hty hnl hΔ)
  | orElim hsys _ _ _ ih1 ih2 ih3 =>
    exact fun hty hnl hΔ ↦ .orElim hsys (by simpa using ih1 hty hnl hΔ)
      (by simpa using ih2 hty hnl hΔ) (by simpa using ih3 hty hnl hΔ)
  | @existsIntro _ τ t A hsys ht htnl hA hbv hnl hwt _ ih =>
    intro env Δ hty hnl_e hΔ; have hsub := ih hty hnl_e hΔ
    rw [Formula.substEnv_openFormula hnl_e] at hsub; simp only [Formula.substEnv_ex]
    exact .existsIntro hsys (by rw [Term.typeOf_substEnv hty, ht])
      (Term.noLooseBVar_substEnv hnl_e htnl) (System.hasFormula_substEnv hty hA)
      (bvarHasType_substEnv_formula hnl_e hbv) (noLooseBVar_substEnv_formula hnl_e hnl)
      (wellTyped_substEnv_formula hnl_e hwt) hsub
  | @existsElim _ σ z A' C' hsys hzA hzC hzΓ _ _ ih1 ih2 =>
    intro env Δ hty hnl_e hΔ; let y := freshVar ((A'.substEnv env) :: (C'.substEnv env) :: Δ)
    have hfn : substEnvExtend z σ y env = fun x τ ↦ if x = z ∧ τ = σ then .fvar y σ else env x τ :=
      funext fun x ↦ funext fun τ ↦ by simp [substEnvExtend, eq_comm]
    have hsub2 := ih2 (env := substEnvExtend z σ y env)
      (Δ := (A'.substEnv env).openFormula 0 (.fvar y σ) :: Δ)
      (fun x τ ↦ by by_cases h : x = z ∧ τ = σ <;> simp [substEnvExtend, h, hty])
      (fun x τ ↦ by by_cases h : x = z ∧ τ = σ <;> simp [substEnvExtend, h, hnl_e])
      fun B hB ↦ by
        rcases List.mem_cons.mp hB with rfl | hmem
        · rw [hfn, Formula.substEnv_openFormula_fvar hnl_e hzA]; exact List.mem_cons_self
        · rw [substEnvExtend_eq (hzΓ B hmem)]; exact List.mem_cons_of_mem _ (hΔ B hmem)
    rw [substEnvExtend_eq hzC] at hsub2
    exact .existsElim hsys (freshVar_spec List.mem_cons_self σ)
      (freshVar_spec (List.mem_cons_of_mem _ List.mem_cons_self) σ)
      (fun B hB ↦ freshVar_spec (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB)) σ)
      (by simpa using ih1 hty hnl_e hΔ) hsub2
  | lem hsys hA hnl hwt =>
    intro env Δ hty hnl_e _
    let v := mkV hty hnl_e hA hnl hwt
    have hlem := Derives.lem (Γ := Δ) hsys v.has v.nl v.wt
    simpa only [Formula.substEnv_or, Formula.neg_def, Formula.falsehood_def,
      Formula.substEnv_imp, Formula.substEnv_atom, Term.substEnv_ff] using hlem

/-- Context weakening: if `Γ ⊆ Δ`, then `Derives sys Γ A → Derives sys Δ A`. -/
theorem weakening {sys : System} {Γ Δ : List Formula} {A : Formula}
    (h : Derives sys Γ A) (hsub : ∀ B ∈ Γ, B ∈ Δ) : Derives sys Δ A := by
  have h1 := substEnv_weakening h (env := Term.fvar) (Δ := Δ) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp) fun B hB ↦ by rw [Formula.substEnv_fvar_eq]; exact hsub B hB
  rwa [Formula.substEnv_fvar_eq] at h1
lemma dWeak {sys : System} {Γ Δ : List Formula} {A : Formula}
    (h : Derives sys Γ A) (hsub : ∀ B ∈ Γ, B ∈ Δ := by intro _ hB; simp_all) :
    Derives sys Δ A := weakening h hsub

/-- Capture-free substitution of a free variable `(x, τ)` by a locally closed term `u` of type `τ`
across a derivation. -/
theorem substFormula {sys : System} {x : ℕ} {τ : Ty} {u : Term}
    (hu : u.typeOf = some τ) (hunl : u.noLooseBVar 0 = true)
    {Γ : List Formula} {A : Formula} (h : Derives sys Γ A) :
    Derives sys (Γ.map (·.substFormula x τ u)) (A.substFormula x τ u) := by
  let env : ℕ → Ty → Term := fun y σ ↦ if x = y ∧ τ = σ then u else .fvar y σ
  have h1 := substEnv_weakening h (env := env) (Δ := Γ.map (·.substFormula x τ u))
    (fun y σ ↦ by by_cases h : x = y ∧ τ = σ <;> simp [env, h, hu])
    (fun y σ ↦ by by_cases h : x = y ∧ τ = σ <;> simp [env, h, hunl])
    (fun B hB ↦ by rw [Formula.substEnv_single]; exact List.mem_map_of_mem hB)
  rwa [Formula.substEnv_single] at h1

/-- Cut rule: if `Γ ⊢ A` and `A :: Γ ⊢ B`, then `Γ ⊢ B`. -/
theorem cut {sys : System} {Γ : List Formula} {A B : Formula}
    (hA : Derives sys Γ A) (hB : Derives sys (A :: Γ) B) : Derives sys Γ B :=
  .impElim (.impIntro hA.hasFormula hA.noLooseBVar hA.wellTyped hB) hA
/-- Implication elimination in closed-derivability form. -/
theorem mp {sys : System} {A B : Formula} (hAB : Provable sys (.imp A B)) (hA : Provable sys A) :
    Provable sys B := .impElim hAB hA
/-- Transitivity of implication in context `Γ`. -/
theorem imp_trans {sys : System} {Γ : List Formula} {A B C : Formula}
    (hAB : Derives sys Γ (.imp A B)) (hBC : Derives sys Γ (.imp B C)) :
    Derives sys Γ (.imp A C) := by
  obtain ⟨vA, _⟩ := valid_imp_iff.mp (valid_of_derives hAB)
  exact vA.impIntro (.impElim (dWeak hBC) (.impElim (dWeak hAB) vA.assume))
/-- Introduces `A ↔ B` from `A → B` and `B → A`. -/
theorem iff_intro {sys : System} {Γ : List Formula} {A B : Formula}
    (hAB : Derives sys Γ (.imp A B)) (hBA : Derives sys Γ (.imp B A)) :
    Derives sys Γ (.iff A B) := by rw [Formula.iff_def]; exact .andIntro hAB hBA
/-- Projects `A → B` from `A ↔ B`. -/
theorem iff_mp {sys : System} {Γ : List Formula} {A B : Formula}
    (h : Derives sys Γ (.iff A B)) : Derives sys Γ (.imp A B) := by
  rw [Formula.iff_def] at h; exact .andElim0 h
/-- Projects `B → A` from `A ↔ B`. -/
theorem iff_mpr {sys : System} {Γ : List Formula} {A B : Formula}
    (h : Derives sys Γ (.iff A B)) : Derives sys Γ (.imp B A) := by
  rw [Formula.iff_def] at h; exact .andElim1 h
/-- Reflexivity of bi-implication. -/
theorem iff_refl {sys : System} {Γ : List Formula} {A : Formula}
    (hA : sys.HasFormula A = true) (hnl : A.noLooseBVar 0 = true) (hwt : A.WellTyped = true) :
    Derives sys Γ (.iff A A) := (⟨hA, hnl, hwt⟩ : ValidSys sys A).iff_refl
/-- Symmetry of bi-implication. -/
theorem iff_symm {sys : System} {Γ : List Formula} {A B : Formula}
    (h : Derives sys Γ (.iff A B)) : Derives sys Γ (.iff B A) := iff_intro (iff_mpr h) (iff_mp h)
/-- Transitivity of bi-implication. -/
theorem iff_trans {sys : System} {Γ : List Formula} {A B C : Formula}
    (hAB : Derives sys Γ (.iff A B)) (hBC : Derives sys Γ (.iff B C)) :
    Derives sys Γ (.iff A C) :=
  iff_intro (imp_trans (iff_mp hAB) (iff_mp hBC)) (imp_trans (iff_mpr hBC) (iff_mpr hAB))

/-- Congruence of universal quantification under bi-implication. -/
theorem all_cong {sys : System} {Γ : List Formula} {τ : Ty} {x : ℕ} {A B : Formula}
    (hA : sys.HasFormula A = true) (hB : sys.HasFormula B = true)
    (hbvA : A.bvarHasType 0 τ = true) (hbvB : B.bvarHasType 0 τ = true)
    (hnlA : A.noLooseBVar 1 = true) (hnlB : B.noLooseBVar 1 = true)
    (hwtA : A.WellTyped = true) (hwtB : B.WellTyped = true)
    (hxA : A.hasFVar x τ = false) (hxB : B.hasFVar x τ = false)
    (hxΓ : ∀ C ∈ Γ, C.hasFVar x τ = false)
    (h : Derives sys Γ (.iff (A.openFormula 0 (.fvar x τ)) (B.openFormula 0 (.fvar x τ)))) :
    Derives sys Γ (.iff (.all τ A) (.all τ B)) := by
  have step : ∀ {P Q}, sys.HasFormula P = true → sys.HasFormula Q = true →
      P.bvarHasType 0 τ = true → Q.bvarHasType 0 τ = true →
      P.noLooseBVar 1 = true → Q.noLooseBVar 1 = true →
      P.WellTyped = true → Q.WellTyped = true →
      P.hasFVar x τ = false → Q.hasFVar x τ = false →
      Derives sys Γ (.imp (P.openFormula 0 (.fvar x τ)) (Q.openFormula 0 (.fvar x τ))) →
      Derives sys Γ (.imp (.all τ P) (.all τ Q)) :=
    fun hP hQ hbvP hbvQ hnlP hnlQ hwtP hwtQ hxP hxQ hpq ↦
      (ValidSys.all hP hbvP hnlP hwtP).impIntro (.allIntro hQ hbvQ hnlQ hwtQ hxQ
        (fun C hC ↦ by
          rcases List.mem_cons.mp hC with rfl | hC
          · simpa using hxP
          · exact hxΓ C hC)
        (.impElim (dWeak hpq) (dAllE (t := .fvar x τ) (ValidSys.all hP hbvP hnlP hwtP).assume)))
  exact iff_intro (step hA hB hbvA hbvB hnlA hnlB hwtA hwtB hxA hxB (iff_mp h))
    (step hB hA hbvB hbvA hnlB hnlA hwtB hwtA hxB hxA (iff_mpr h))
lemma all_cong_fresh {sys : System} {Γ : List Formula} {τ : Ty} {A B : Formula}
    (hA : sys.HasFormula A = true) (hB : sys.HasFormula B = true)
    (hbvA : A.bvarHasType 0 τ = true) (hbvB : B.bvarHasType 0 τ = true)
    (hnlA : A.noLooseBVar 1 = true) (hnlB : B.noLooseBVar 1 = true)
    (hwtA : A.WellTyped = true) (hwtB : B.WellTyped = true)
    (h : ∀ x : ℕ,
      Derives sys Γ (.iff (A.openFormula 0 (.fvar x τ)) (B.openFormula 0 (.fvar x τ)))) :
    Derives sys Γ (.iff (.all τ A) (.all τ B)) :=
  let x := freshVar (A :: B :: Γ)
  all_cong hA hB hbvA hbvB hnlA hnlB hwtA hwtB (freshVar_spec List.mem_cons_self τ)
    (freshVar_spec (List.mem_cons_of_mem _ List.mem_cons_self) τ)
    (fun _ hC ↦ freshVar_spec (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC)) τ) (h x)

/-- Congruence of implication under bi-implication. -/
theorem imp_cong {sys : System} {Γ : List Formula} {A₁ A₂ B₁ B₂ : Formula}
    (hA : Derives sys Γ (.iff A₁ A₂)) (hB : Derives sys Γ (.iff B₁ B₂)) :
    Derives sys Γ (.iff (.imp A₁ B₁) (.imp A₂ B₂)) := by
  have step : ∀ {P₁ P₂ Q₁ Q₂}, Derives sys Γ (.iff P₁ P₂) → Derives sys Γ (.iff Q₁ Q₂) →
      Derives sys Γ (.imp (.imp P₁ Q₁) (.imp P₂ Q₂)) := fun hP hQ ↦ by
    obtain ⟨vP₁, vP₂⟩ := valid_iff_iff.mp (valid_of_derives hP)
    obtain ⟨vQ₁, _⟩ := valid_iff_iff.mp (valid_of_derives hQ)
    exact (vP₁.imp vQ₁).impIntro (vP₂.impIntro (.impElim (dWeak (iff_mp hQ))
      (.impElim (vP₁.imp vQ₁).assume (.impElim (dWeak (iff_mpr hP)) vP₂.assume))))
  exact iff_intro (step hA hB) (step (iff_symm hA) (iff_symm hB))

/-- Congruence of conjunction under bi-implication. -/
theorem and_cong {sys : System} {Γ : List Formula} {A₁ A₂ B₁ B₂ : Formula}
    (hA : Derives sys Γ (.iff A₁ A₂)) (hB : Derives sys Γ (.iff B₁ B₂)) :
    Derives sys Γ (.iff (.and A₁ B₁) (.and A₂ B₂)) := by
  have step : ∀ {P₁ P₂ Q₁ Q₂}, Derives sys Γ (.iff P₁ P₂) → Derives sys Γ (.iff Q₁ Q₂) →
      Derives sys Γ (.imp (.and P₁ Q₁) (.and P₂ Q₂)) := fun hP hQ ↦ by
    obtain ⟨vP₁, _⟩ := valid_iff_iff.mp (valid_of_derives hP)
    obtain ⟨vQ₁, _⟩ := valid_iff_iff.mp (valid_of_derives hQ)
    exact (vP₁.and vQ₁).impIntro (.andIntro
      (.impElim (dWeak (iff_mp hP)) (.andElim0 (vP₁.and vQ₁).assume))
      (.impElim (dWeak (iff_mp hQ)) (.andElim1 (vP₁.and vQ₁).assume)))
  exact iff_intro (step hA hB) (step (iff_symm hA) (iff_symm hB))

/-- Congruence of disjunction under bi-implication in $\mathsf{HA}^\omega$ and
$\mathsf{PA}^\omega$. -/
theorem or_cong {sys : System} {Γ : List Formula} {A₁ A₂ B₁ B₂ : Formula}
    (hsys : sys = .HA ∨ sys = .PA) (hA : Derives sys Γ (.iff A₁ A₂))
    (hB : Derives sys Γ (.iff B₁ B₂)) : Derives sys Γ (.iff (.or A₁ B₁) (.or A₂ B₂)) := by
  have step : ∀ {P₁ P₂ Q₁ Q₂}, Derives sys Γ (.iff P₁ P₂) → Derives sys Γ (.iff Q₁ Q₂) →
      Derives sys Γ (.imp (.or P₁ Q₁) (.or P₂ Q₂)) := fun hP hQ ↦ by
    obtain ⟨vP₁, vP₂⟩ := valid_iff_iff.mp (valid_of_derives hP)
    obtain ⟨vQ₁, vQ₂⟩ := valid_iff_iff.mp (valid_of_derives hQ)
    exact (vP₁.or hsys vQ₁).impIntro (.orElim hsys (vP₁.or hsys vQ₁).assume
      (vP₁.impIntro (vQ₂.orI0 hsys (.impElim (dWeak (iff_mp hP)) vP₁.assume)))
      (vQ₁.impIntro (vP₂.orI1 hsys (.impElim (dWeak (iff_mp hQ)) vQ₁.assume))))
  exact iff_intro (step hA hB) (step (iff_symm hA) (iff_symm hB))

/-- Congruence of existential quantification under bi-implication in $\mathsf{HA}^\omega$ and
$\mathsf{PA}^\omega$. -/
theorem ex_cong {sys : System} {Γ : List Formula} {τ : Ty} {x : ℕ} {A B : Formula}
    (hsys : sys = .HA ∨ sys = .PA)
    (hA : sys.HasFormula A = true) (hB : sys.HasFormula B = true)
    (hbvA : A.bvarHasType 0 τ = true) (hbvB : B.bvarHasType 0 τ = true)
    (hnlA : A.noLooseBVar 1 = true) (hnlB : B.noLooseBVar 1 = true)
    (hwtA : A.WellTyped = true) (hwtB : B.WellTyped = true)
    (hxA : A.hasFVar x τ = false) (hxB : B.hasFVar x τ = false)
    (hxΓ : ∀ C ∈ Γ, C.hasFVar x τ = false)
    (h : Derives sys Γ (.iff (A.openFormula 0 (.fvar x τ)) (B.openFormula 0 (.fvar x τ)))) :
    Derives sys Γ (.iff (.ex τ A) (.ex τ B)) := by
  have step : ∀ {P Q}, sys.HasFormula P = true → sys.HasFormula Q = true →
      P.bvarHasType 0 τ = true → Q.bvarHasType 0 τ = true →
      P.noLooseBVar 1 = true → Q.noLooseBVar 1 = true →
      P.WellTyped = true → Q.WellTyped = true →
      P.hasFVar x τ = false → Q.hasFVar x τ = false →
      Derives sys Γ (.imp (P.openFormula 0 (.fvar x τ)) (Q.openFormula 0 (.fvar x τ))) →
      Derives sys Γ (.imp (.ex τ P) (.ex τ Q)) :=
    fun hP hQ hbvP hbvQ hnlP hnlQ hwtP hwtQ hxP hxQ hpq ↦ by
      have vExP := ValidSys.ex hsys hP hbvP hnlP hwtP
      have vExQ := ValidSys.ex hsys hQ hbvQ hnlQ hwtQ
      obtain ⟨vPx, _⟩ := valid_imp_iff.mp (valid_of_derives hpq)
      exact vExP.impIntro (.existsElim hsys hxP
        (by rcases hsys with rfl | rfl <;> simpa using hxQ)
        (fun C hC ↦ by
          rcases List.mem_cons.mp hC with rfl | hC
          · simpa using hxP
          · exact hxΓ C hC)
        vExP.assume
        (vExQ.exI hsys (t := .fvar x τ) (by simp) (by simp) (.impElim (dWeak hpq) vPx.assume)))
  exact iff_intro (step hA hB hbvA hbvB hnlA hnlB hwtA hwtB hxA hxB (iff_mp h))
    (step hB hA hbvB hbvA hnlB hnlA hwtB hwtA hxB hxA (iff_mpr h))

private lemma embed {sys₁ sys₂ : System}
    (hhas : ∀ {F}, sys₁.HasFormula F = true → sys₂.HasFormula F = true)
    (hbot : sys₁ = .MA → sys₂ = .MA) (hpa : sys₁ = .PA → sys₂ = .PA)
    (hhapa : sys₁ = .HA ∨ sys₁ = .PA → sys₂ = .HA ∨ sys₂ = .PA)
    {Γ : List Formula} {A : Formula} (h : Derives sys₁ Γ A) : Derives sys₂ Γ A := by
  induction h with
  | assume hA hnl hwt hm => exact .assume (hhas hA) hnl hwt hm | truth => exact .truth
  | conv hs hsnl hc _ ih => exact .conv hs hsnl hc ih
  | boolCases hA hbv hnl hwt => exact .boolCases (hhas hA) hbv hnl hwt
  | natInd hA hbv hnl hwt => exact .natInd (hhas hA) hbv hnl hwt
  | listInd ρ hA hbv hnl hwt => exact .listInd ρ (hhas hA) hbv hnl hwt
  | andIntro _ _ ihA ihB => exact .andIntro ihA ihB
  | andElim0 _ ih => exact .andElim0 ih | andElim1 _ ih => exact .andElim1 ih
  | impIntro hA hnl hwt _ ihB => exact .impIntro (hhas hA) hnl hwt ihB
  | impElim _ _ ihAB ihA => exact .impElim ihAB ihA
  | allIntro hA hbv hnl hwt hxA hxΓ _ ih => exact .allIntro (hhas hA) hbv hnl hwt hxA hxΓ ih
  | allElim ht htnl hAt _ ih => exact .allElim ht htnl (hhas hAt) ih
  | botPlus hsys => exact .botPlus (hbot hsys)
  | orIntro0 hs hB hnl hwt _ ihA => exact .orIntro0 (hhapa hs) (hhas hB) hnl hwt ihA
  | orIntro1 hs hA hAnl hAwt _ ihB => exact .orIntro1 (hhapa hs) (hhas hA) hAnl hAwt ihB
  | orElim hs _ _ _ ih1 ih2 ih3 => exact .orElim (hhapa hs) ih1 ih2 ih3
  | existsIntro hs ht htnl hA hbv hnl hwt _ ih =>
    exact .existsIntro (hhapa hs) ht htnl (hhas hA) hbv hnl hwt ih
  | existsElim hs hxA hxC hxΓ _ _ ih1 ih2 => exact .existsElim (hhapa hs) hxA hxC hxΓ ih1 ih2
  | lem hs hA hnl hwt => exact .lem (hpa hs) (hhas hA) hnl hwt

/-- Embeds $\mathsf{NA}^\omega$-derivations into $\mathsf{HA}^\omega$. -/
theorem toHA {Γ : List Formula} {A : Formula} (h : Derives .NA Γ A) : Derives .HA Γ A :=
  embed (sys₁ := .NA) (sys₂ := .HA)
    (fun hA ↦ by simpa using Formula.isNAForm_imp_isHAForm (by simpa using hA))
    (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by rcases h with h | h <;> cases h) h
/-- Embeds $\mathsf{HA}^\omega$-derivations into $\mathsf{PA}^\omega$. -/
theorem toPA {Γ : List Formula} {A : Formula} (h : Derives .HA Γ A) : Derives .PA Γ A :=
  embed (sys₁ := .HA) (sys₂ := .PA) (fun hA ↦ by simpa using hA) (fun h ↦ by cases h)
    (fun h ↦ by cases h) (fun _ ↦ Or.inr rfl) h
/-- Embeds $\mathsf{NA}^\omega$-derivations into $\mathsf{PA}^\omega$. -/
theorem na_to_pa {Γ : List Formula} {A : Formula} (h : Derives .NA Γ A) : Derives .PA Γ A :=
  toPA (toHA h)

end Derives

end Papers.arxiv_2605_20452
