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

public import Papers.arxiv_2605_20452.Deduction

/-!
# Natural Deduction Proof Terms

Proof terms for $\mathsf{NA}^\omega$, $\mathsf{MA}^\omega$, $\mathsf{HA}^\omega$, and
$\mathsf{PA}^\omega$, free typed assumption variables, derivation judgment `ProofTerm.Derives`,
closed provability `ProofTerm.Proves`, erasure soundness into natural deduction `Derives`, and
completeness `Derives.exists_proofTerm`.

## Main declarations

- `Papers.arxiv_2605_20452.ProofTerm`: proof-term syntax with assumption variables `avar`,
  axioms (`truth`, `boolCases`, `natInd`, `listInd`, `botPlus`, `orIntro0`, `orIntro1`, `orElim`,
  `existsIntro`, `existsElim`, `lem`), and inference constructors (`pair`, `proj0`, `proj1`,
  `impIntro`, `impElim`, `allIntro`, `allElim`, `conv`).
- `ProofTerm.freeAssms`, `ProofTerm.maxAssm`, `freshAssm`: free assumption variables and fresh
  assumption index generation.
- `ProofTerm.Derives`, `ProofTerm.Proves`: proof-term derivation judgment and closed proof-term
  derivability without free assumption variables.
- `ProofTerm.freeAssms_subset`, `ProofTerm.toDerives`, `ProofTerm.Proves.toProvable`,
  `ProofTerm.Proves.weakening`: free assumption soundness, weakening, and erasure into
  `Derives` and `Provable`.
- `Papers.arxiv_2605_20452.derives_iff_exists_proofTerm`, `Derives.exists_proofTerm`,
  `provable_iff_exists_proofTerm`, `Provable.exists_proofTerm`: completeness of proof terms.
- `Papers.arxiv_2605_20452.efqProofTermMA`, `efqProofTermMA_proves`: computable
  $\mathsf{MA}^\omega$-proof-term synthesizer for Lemma 2.9 ($\mathbf{F} \to A$).

## Source correspondence

- `ATrans.tex` (`arXiv:2605.20452v3`, Section 2.1, Remark 2.4,
  Definition 2.7 (`def:ProofTerms`), Remark 2.8).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_20452

/-! ### Proof-Term Syntax and Free Assumption Variables -/

/-- Natural deduction proof terms for $\mathsf{NA}^\omega$, $\mathsf{MA}^\omega$,
$\mathsf{HA}^\omega$, and $\mathsf{PA}^\omega$. Assumption variables `avar u A` carry a natural
index `u` and formula `A`; `impIntro u A M` binds `(u, A)` in `M` and `allIntro τ x M` binds
free object variable `(x, τ)`. -/
inductive ProofTerm : Type
  | avar : ℕ → Formula → ProofTerm
  | truth : ProofTerm
  | boolCases : Formula → ProofTerm
  | natInd : Formula → ProofTerm
  | listInd : Ty → Formula → ProofTerm
  | pair : ProofTerm → ProofTerm → ProofTerm
  | proj0 : ProofTerm → ProofTerm
  | proj1 : ProofTerm → ProofTerm
  | impElim : ProofTerm → ProofTerm → ProofTerm
  | impIntro : ℕ → Formula → ProofTerm → ProofTerm
  | allElim : ProofTerm → Term → ProofTerm
  | allIntro : Ty → ℕ → ProofTerm → ProofTerm
  | conv : Term → ProofTerm → ProofTerm
  | botPlus : ProofTerm
  | orIntro0 : Formula → Formula → ProofTerm
  | orIntro1 : Formula → Formula → ProofTerm
  | orElim : Formula → Formula → Formula → ProofTerm
  | existsIntro : Ty → Term → Formula → ProofTerm
  | existsElim : Ty → Formula → Formula → ProofTerm
  | lem : Formula → ProofTerm
  deriving DecidableEq, Repr

namespace ProofTerm

/-- Free typed assumption variables `(u, A)` occurring in proof term `M`. -/
def freeAssms : ProofTerm → List (ℕ × Formula)
  | avar u A => [(u, A)]
  | truth | boolCases _ | natInd _ | listInd _ _ | botPlus
  | orIntro0 _ _ | orIntro1 _ _ | orElim _ _ _ | existsIntro _ _ _
  | existsElim _ _ _ | lem _ => []
  | pair M N | impElim M N => M.freeAssms ++ N.freeAssms
  | proj0 M | proj1 M | allElim M _ | allIntro _ _ M | conv _ M => M.freeAssms
  | impIntro u A M => M.freeAssms.filter (fun p ↦ decide (p ≠ (u, A)))

@[simp] lemma freeAssms_avar (u A) : (avar u A).freeAssms = [(u, A)] := by simp [freeAssms]
@[simp] lemma freeAssms_truth : truth.freeAssms = [] := by simp [freeAssms]
@[simp] lemma freeAssms_boolCases (A) : (boolCases A).freeAssms = [] := by simp [freeAssms]
@[simp] lemma freeAssms_natInd (A) : (natInd A).freeAssms = [] := by simp [freeAssms]
@[simp] lemma freeAssms_listInd (ρ A) : (listInd ρ A).freeAssms = [] := by simp [freeAssms]
@[simp] lemma freeAssms_pair (M N) : (pair M N).freeAssms = M.freeAssms ++ N.freeAssms := by
  simp [freeAssms]
@[simp] lemma freeAssms_proj0 (M) : (proj0 M).freeAssms = M.freeAssms := by simp [freeAssms]
@[simp] lemma freeAssms_proj1 (M) : (proj1 M).freeAssms = M.freeAssms := by simp [freeAssms]
@[simp] lemma freeAssms_impElim (M N) : (impElim M N).freeAssms = M.freeAssms ++ N.freeAssms := by
  simp [freeAssms]
@[simp] lemma freeAssms_impIntro (u A M) :
    (impIntro u A M).freeAssms = M.freeAssms.filter (fun p ↦ decide (p ≠ (u, A))) := by
  simp [freeAssms]
@[simp] lemma freeAssms_allElim (M t) : (allElim M t).freeAssms = M.freeAssms := by simp [freeAssms]
@[simp] lemma freeAssms_allIntro (τ x M) : (allIntro τ x M).freeAssms = M.freeAssms := by
  simp [freeAssms]
@[simp] lemma freeAssms_conv (s M) : (conv s M).freeAssms = M.freeAssms := by simp [freeAssms]
@[simp] lemma freeAssms_botPlus : botPlus.freeAssms = [] := by simp [freeAssms]
@[simp] lemma freeAssms_orIntro0 (A B) : (orIntro0 A B).freeAssms = [] := by simp [freeAssms]
@[simp] lemma freeAssms_orIntro1 (A B) : (orIntro1 A B).freeAssms = [] := by simp [freeAssms]
@[simp] lemma freeAssms_orElim (A B C) : (orElim A B C).freeAssms = [] := by simp [freeAssms]
@[simp] lemma freeAssms_existsIntro (τ t A) : (existsIntro τ t A).freeAssms = [] := by
  simp [freeAssms]
@[simp] lemma freeAssms_existsElim (τ A C) : (existsElim τ A C).freeAssms = [] := by
  simp [freeAssms]
@[simp] lemma freeAssms_lem (A) : (lem A).freeAssms = [] := by simp [freeAssms]

/-- Strict upper bound on assumption variable indices occurring in proof term `M`. -/
def maxAssm : ProofTerm → ℕ
  | avar u _ => u + 1
  | pair M N | impElim M N => max M.maxAssm N.maxAssm
  | proj0 M | proj1 M | allElim M _ | allIntro _ _ M | conv _ M => M.maxAssm
  | impIntro u _ M => max (u + 1) M.maxAssm
  | _ => 0

@[simp] lemma maxAssm_avar (u A) : (avar u A).maxAssm = u + 1 := by simp [maxAssm]
@[simp] lemma maxAssm_truth : truth.maxAssm = 0 := by simp [maxAssm]
@[simp] lemma maxAssm_boolCases (A) : (boolCases A).maxAssm = 0 := by simp [maxAssm]
@[simp] lemma maxAssm_natInd (A) : (natInd A).maxAssm = 0 := by simp [maxAssm]
@[simp] lemma maxAssm_listInd (ρ A) : (listInd ρ A).maxAssm = 0 := by simp [maxAssm]
@[simp] lemma maxAssm_pair (M N) : (pair M N).maxAssm = max M.maxAssm N.maxAssm := by
  simp [maxAssm]
@[simp] lemma maxAssm_proj0 (M) : (proj0 M).maxAssm = M.maxAssm := by simp [maxAssm]
@[simp] lemma maxAssm_proj1 (M) : (proj1 M).maxAssm = M.maxAssm := by simp [maxAssm]
@[simp] lemma maxAssm_impElim (M N) : (impElim M N).maxAssm = max M.maxAssm N.maxAssm := by
  simp [maxAssm]
@[simp] lemma maxAssm_impIntro (u A M) : (impIntro u A M).maxAssm = max (u + 1) M.maxAssm := by
  simp [maxAssm]
@[simp] lemma maxAssm_allElim (M t) : (allElim M t).maxAssm = M.maxAssm := by simp [maxAssm]
@[simp] lemma maxAssm_allIntro (τ x M) : (allIntro τ x M).maxAssm = M.maxAssm := by simp [maxAssm]
@[simp] lemma maxAssm_conv (s M) : (conv s M).maxAssm = M.maxAssm := by simp [maxAssm]
@[simp] lemma maxAssm_botPlus : botPlus.maxAssm = 0 := by simp [maxAssm]
@[simp] lemma maxAssm_orIntro0 (A B) : (orIntro0 A B).maxAssm = 0 := by simp [maxAssm]
@[simp] lemma maxAssm_orIntro1 (A B) : (orIntro1 A B).maxAssm = 0 := by simp [maxAssm]
@[simp] lemma maxAssm_orElim (A B C) : (orElim A B C).maxAssm = 0 := by simp [maxAssm]
@[simp] lemma maxAssm_existsIntro (τ t A) : (existsIntro τ t A).maxAssm = 0 := by simp [maxAssm]
@[simp] lemma maxAssm_existsElim (τ A C) : (existsElim τ A C).maxAssm = 0 := by simp [maxAssm]
@[simp] lemma maxAssm_lem (A) : (lem A).maxAssm = 0 := by simp [maxAssm]

/-- Every free assumption index in `M` is strictly smaller than `M.maxAssm`. -/
theorem lt_maxAssm_of_mem_freeAssms {M : ProofTerm} {p : ℕ × Formula} (hp : p ∈ M.freeAssms) :
    p.1 < M.maxAssm := by
  induction M with
  | avar _ _ => simp only [freeAssms_avar, List.mem_singleton] at hp; subst hp; simp
  | pair _ _ ih1 ih2 | impElim _ _ ih1 ih2 =>
    simp only [freeAssms_pair, freeAssms_impElim, List.mem_append, maxAssm_pair,
      maxAssm_impElim] at hp ⊢
    exact hp.elim (fun h ↦ Nat.lt_of_lt_of_le (ih1 h) (Nat.le_max_left _ _))
      (fun h ↦ Nat.lt_of_lt_of_le (ih2 h) (Nat.le_max_right _ _))
  | impIntro _ _ _ ih =>
    simp only [freeAssms_impIntro, List.mem_filter, decide_eq_true_eq] at hp
    exact Nat.lt_of_lt_of_le (ih hp.1) (Nat.le_max_right _ _)
  | proj0 _ ih | proj1 _ ih | allElim _ _ ih | allIntro _ _ _ ih | conv _ _ ih => exact ih hp
  | _ => simp at hp

end ProofTerm

/-- Strict upper bound on assumption variable indices occurring in context `Γ`. -/
def freshAssm (Γ : List (ℕ × Formula)) : ℕ := Γ.foldr (fun p acc ↦ max (p.1 + 1) acc) 0

@[simp] lemma freshAssm_nil : freshAssm [] = 0 := by simp [freshAssm]
@[simp] lemma freshAssm_cons (p : ℕ × Formula) (Γ : List (ℕ × Formula)) :
    freshAssm (p :: Γ) = max (p.1 + 1) (freshAssm Γ) := by simp [freshAssm]

/-- Every assumption index in `Γ` is strictly below `freshAssm Γ`. -/
theorem lt_freshAssm_of_mem {Γ : List (ℕ × Formula)} {p : ℕ × Formula} (hp : p ∈ Γ) :
    p.1 < freshAssm Γ := by
  induction Γ with
  | nil => cases hp
  | cons _ _ ih =>
    simp only [freshAssm_cons]; rcases List.mem_cons.mp hp with rfl | hm
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih hm) (Nat.le_max_right _ _)

/-- The fresh assumption index `freshAssm Γ` does not occur with any formula in `Γ`. -/
theorem freshAssm_not_mem (Γ : List (ℕ × Formula)) (A : Formula) : (freshAssm Γ, A) ∉ Γ :=
  fun h ↦ Nat.lt_irrefl _ (lt_freshAssm_of_mem h)

/-! ### Proof-Term Derivation Judgment and Structural Properties -/

namespace ProofTerm

/-- Derivation judgment `Γ ⊢ M : A` in system `sys` associating proof term `M` with formula `A`
under typed assumption context `Γ`. -/
inductive Derives (sys : System) : List (ℕ × Formula) → ProofTerm → Formula → Prop
  | avar {Γ : List (ℕ × Formula)} {u : ℕ} {A : Formula}
      (hA : ValidSys sys A) (hmem : (u, A) ∈ Γ) : Derives sys Γ (.avar u A) A
  | truth {Γ : List (ℕ × Formula)} : Derives sys Γ .truth .top
  | boolCases {Γ : List (ℕ × Formula)} {A : Formula} (hA : sys.HasFormula A = true)
      (hbv : A.bvarHasType 0 .bool = true) (hnl : A.noLooseBVar 1 = true)
      (hwt : A.WellTyped = true) :
      Derives sys Γ (.boolCases A)
        (.all .bool (.imp (A.openFormula 0 .tt) (.imp (A.openFormula 0 .ff) A)))
  | natInd {Γ : List (ℕ × Formula)} {A : Formula} (hA : sys.HasFormula A = true)
      (hbv : A.bvarHasType 0 .nat = true) (hnl : A.noLooseBVar 1 = true)
      (hwt : A.WellTyped = true) :
      Derives sys Γ (.natInd A) (.all .nat (.imp (A.openFormula 0 .zero)
        (.imp (.all .nat (.imp A (A.substBVar 0 (.app .succ (.bvar 0 .nat))))) A)))
  | listInd {Γ : List (ℕ × Formula)} (ρ : Ty) {A : Formula} (hA : sys.HasFormula A = true)
      (hbv : A.bvarHasType 0 (.list ρ) = true) (hnl : A.noLooseBVar 1 = true)
      (hwt : A.WellTyped = true) :
      Derives sys Γ (.listInd ρ A) (.all (.list ρ) (.imp (A.openFormula 0 (.nil ρ))
        (.imp (.all ρ (.all (.list ρ) (.imp A
          (A.substBVar 0 (.app (.app (.cons ρ) (.bvar 1 ρ)) (.bvar 0 (.list ρ))))))) A)))
  | pair {Γ : List (ℕ × Formula)} {M N : ProofTerm} {A B : Formula} :
      Derives sys Γ M A → Derives sys Γ N B → Derives sys Γ (.pair M N) (.and A B)
  | proj0 {Γ : List (ℕ × Formula)} {M : ProofTerm} {A B : Formula} :
      Derives sys Γ M (.and A B) → Derives sys Γ (.proj0 M) A
  | proj1 {Γ : List (ℕ × Formula)} {M : ProofTerm} {A B : Formula} :
      Derives sys Γ M (.and A B) → Derives sys Γ (.proj1 M) B
  | impIntro {Γ : List (ℕ × Formula)} {u : ℕ} {A B : Formula} {M : ProofTerm}
      (hA : ValidSys sys A) :
      Derives sys ((u, A) :: Γ) M B → Derives sys Γ (.impIntro u A M) (.imp A B)
  | impElim {Γ : List (ℕ × Formula)} {M N : ProofTerm} {A B : Formula} :
      Derives sys Γ M (.imp A B) → Derives sys Γ N A → Derives sys Γ (.impElim M N) B
  | allIntro {Γ : List (ℕ × Formula)} {τ : Ty} {x : ℕ} {A : Formula} {M : ProofTerm}
      (hA : sys.HasFormula A = true) (hbv : A.bvarHasType 0 τ = true)
      (hnl : A.noLooseBVar 1 = true) (hwt : A.WellTyped = true)
      (hxA : A.hasFVar x τ = false) (hxM : ∀ p ∈ M.freeAssms, p.2.hasFVar x τ = false) :
      Derives sys Γ M (A.openFormula 0 (.fvar x τ)) →
      Derives sys Γ (.allIntro τ x M) (.all τ A)
  | allElim {Γ : List (ℕ × Formula)} {τ : Ty} {t : Term} {A : Formula} {M : ProofTerm}
      (ht : t.typeOf = some τ) (htnl : t.noLooseBVar 0 = true)
      (hAt : sys.HasFormula (A.openFormula 0 t) = true) :
      Derives sys Γ M (.all τ A) → Derives sys Γ (.allElim M t) (A.openFormula 0 t)
  | conv {Γ : List (ℕ × Formula)} {t s : Term} {M : ProofTerm}
      (hs : s.typeOf = some .bool) (hsnl : s.noLooseBVar 0 = true)
      (hconv : ValidBetaIotaConv t s) :
      Derives sys Γ M (.atom t) → Derives sys Γ (.conv s M) (.atom s)
  | botPlus {Γ : List (ℕ × Formula)} (hsys : sys = .MA) :
      Derives sys Γ .botPlus (.imp .falsehood .bot)
  | orIntro0 {Γ : List (ℕ × Formula)} {A B : Formula} (hsys : sys = .HA ∨ sys = .PA)
      (hA : ValidSys sys A) (hB : ValidSys sys B) :
      Derives sys Γ (.orIntro0 A B) (.imp A (.or A B))
  | orIntro1 {Γ : List (ℕ × Formula)} {A B : Formula} (hsys : sys = .HA ∨ sys = .PA)
      (hA : ValidSys sys A) (hB : ValidSys sys B) :
      Derives sys Γ (.orIntro1 A B) (.imp B (.or A B))
  | orElim {Γ : List (ℕ × Formula)} {A B C : Formula} (hsys : sys = .HA ∨ sys = .PA)
      (hA : ValidSys sys A) (hB : ValidSys sys B) (hC : ValidSys sys C) :
      Derives sys Γ (.orElim A B C) (.imp (.or A B) (.imp (.imp A C) (.imp (.imp B C) C)))
  | existsIntro {Γ : List (ℕ × Formula)} {τ : Ty} {t : Term} {A : Formula}
      (hsys : sys = .HA ∨ sys = .PA) (ht : t.typeOf = some τ)
      (htnl : t.noLooseBVar 0 = true) (hA : sys.HasFormula A = true)
      (hbv : A.bvarHasType 0 τ = true) (hnl : A.noLooseBVar 1 = true)
      (hwt : A.WellTyped = true) :
      Derives sys Γ (.existsIntro τ t A) (.imp (A.openFormula 0 t) (.ex τ A))
  | existsElim {Γ : List (ℕ × Formula)} {τ : Ty} {A C : Formula}
      (hsys : sys = .HA ∨ sys = .PA) (hA : sys.HasFormula A = true)
      (hbv : A.bvarHasType 0 τ = true) (hnl : A.noLooseBVar 1 = true)
      (hwt : A.WellTyped = true) (hC : ValidSys sys C) :
      Derives sys Γ (.existsElim τ A C) (.imp (.ex τ A) (.imp (.all τ (.imp A C)) C))
  | lem {Γ : List (ℕ × Formula)} {A : Formula} (hsys : sys = .PA) (hA : ValidSys sys A) :
      Derives sys Γ (.lem A) (.or A (.neg A))

/-- Closed proof-term derivability (proof term with no open assumptions). -/
def Proves (sys : System) (M : ProofTerm) (A : Formula) : Prop := M.Derives sys [] A

lemma proves_def (sys : System) (M : ProofTerm) (A : Formula) :
    Proves sys M A = M.Derives sys [] A := by simp [Proves]

@[simp] lemma proves_iff (sys : System) (M : ProofTerm) (A : Formula) :
    Proves sys M A ↔ M.Derives sys [] A := by simp [Proves]

/-- Every free assumption variable in a well-typed proof term belongs to the context `Γ`. -/
theorem freeAssms_subset {sys : System} {Γ : List (ℕ × Formula)} {M : ProofTerm} {A : Formula}
    (h : M.Derives sys Γ A) : ∀ p ∈ M.freeAssms, p ∈ Γ := by
  induction h with
  | avar _ hmem =>
    intro p hp; simp only [freeAssms_avar, List.mem_singleton] at hp; subst hp; exact hmem
  | pair _ _ ih1 ih2 | impElim _ _ ih1 ih2 =>
    intro p hp; simp only [freeAssms_pair, freeAssms_impElim, List.mem_append] at hp
    exact hp.elim (ih1 p) (ih2 p)
  | impIntro _ _ ih =>
    intro p hp; simp only [freeAssms_impIntro, List.mem_filter, decide_eq_true_eq] at hp
    exact (List.mem_cons.mp (ih p hp.1)).elim (fun heq ↦ absurd heq hp.2) id
  | proj0 _ ih | proj1 _ ih => exact ih
  | allIntro _ _ _ _ _ _ _ ih => exact ih
  | allElim _ _ _ _ ih => exact ih
  | conv _ _ _ _ ih => exact ih
  | _ => intro p hp; simp at hp

/-- A closed proof term satisfying `ProofTerm.Proves` has no free assumption variables. -/
theorem Proves.freeAssms_eq_nil {sys : System} {M : ProofTerm} {A : Formula}
    (h : M.Proves sys A) : M.freeAssms = [] := by
  rw [List.eq_nil_iff_forall_not_mem]; intro p hp
  exact absurd (freeAssms_subset ((proves_iff sys M A).mp h) p hp) List.not_mem_nil

/-- Context weakening for proof-term derivations. -/
theorem Derives.weakening {sys : System} {Γ Δ : List (ℕ × Formula)} {M : ProofTerm} {A : Formula}
    (h : M.Derives sys Γ A) (hsub : ∀ p ∈ Γ, p ∈ Δ) : M.Derives sys Δ A := by
  induction h generalizing Δ with
  | avar hA hmem => exact .avar hA (hsub _ hmem)
  | truth => exact .truth
  | boolCases hA hbv hnl hwt => exact .boolCases hA hbv hnl hwt
  | natInd hA hbv hnl hwt => exact .natInd hA hbv hnl hwt
  | listInd ρ hA hbv hnl hwt => exact .listInd ρ hA hbv hnl hwt
  | pair _ _ ih1 ih2 => exact .pair (ih1 hsub) (ih2 hsub)
  | proj0 _ ih => exact .proj0 (ih hsub)
  | proj1 _ ih => exact .proj1 (ih hsub)
  | impIntro hA _ ih =>
    refine .impIntro hA (ih fun p hp ↦ (List.mem_cons.mp hp).elim
      (fun h ↦ h ▸ List.mem_cons_self) (fun hm ↦ List.mem_cons_of_mem _ (hsub p hm)))
  | impElim _ _ ih1 ih2 => exact .impElim (ih1 hsub) (ih2 hsub)
  | allIntro hA hbv hnl hwt hxA hxM _ ih => exact .allIntro hA hbv hnl hwt hxA hxM (ih hsub)
  | allElim ht htnl hAt _ ih => exact .allElim ht htnl hAt (ih hsub)
  | conv hs hsnl hconv _ ih => exact .conv hs hsnl hconv (ih hsub)
  | botPlus hsys => exact .botPlus hsys
  | orIntro0 hsys hA hB => exact .orIntro0 hsys hA hB
  | orIntro1 hsys hA hB => exact .orIntro1 hsys hA hB
  | orElim hsys hA hB hC => exact .orElim hsys hA hB hC
  | existsIntro hsys ht htnl hA hbv hnl hwt => exact .existsIntro hsys ht htnl hA hbv hnl hwt
  | existsElim hsys hA hbv hnl hwt hC => exact .existsElim hsys hA hbv hnl hwt hC
  | lem hsys hA => exact .lem hsys hA

/-! ### Erasure Soundness into Natural Deduction -/

private lemma toDerives_freeAssms {sys : System} {Γ : List (ℕ × Formula)} {M : ProofTerm}
    {A : Formula} (h : M.Derives sys Γ A) :
    Papers.arxiv_2605_20452.Derives sys (M.freeAssms.map Prod.snd) A := by
  induction h with
  | avar hA _ => exact hA.assume List.mem_cons_self
  | truth => exact .truth
  | boolCases hA hbv hnl hwt => exact .boolCases hA hbv hnl hwt
  | natInd hA hbv hnl hwt => exact .natInd hA hbv hnl hwt
  | listInd ρ hA hbv hnl hwt => exact .listInd ρ hA hbv hnl hwt
  | pair _ _ ih1 ih2 =>
    simp only [freeAssms_pair, List.map_append]
    exact .andIntro (ih1.weakening fun _ hp ↦ List.mem_append_left _ hp)
      (ih2.weakening fun _ hp ↦ List.mem_append_right _ hp)
  | proj0 _ ih => exact .andElim0 ih
  | proj1 _ ih => exact .andElim1 ih
  | @impIntro _ u A' _ _ hA _ ih =>
    simp only [freeAssms_impIntro]
    refine hA.impIntro (ih.weakening fun C hC ↦ ?_)
    rcases List.mem_map.mp hC with ⟨p, hp, rfl⟩
    by_cases hpu : p = (u, A')
    · rw [hpu]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, by simp [hp, hpu], rfl⟩)
  | impElim _ _ ih1 ih2 =>
    simp only [freeAssms_impElim, List.map_append]
    exact .impElim (ih1.weakening fun _ hp ↦ List.mem_append_left _ hp)
      (ih2.weakening fun _ hp ↦ List.mem_append_right _ hp)
  | @allIntro _ τ x _ _ hA hbv hnl hwt hxA hxM _ ih =>
    refine .allIntro hA hbv hnl hwt hxA (fun B hB ↦ ?_) ih
    rcases List.mem_map.mp hB with ⟨p, hp, rfl⟩; exact hxM p hp
  | allElim ht htnl hAt _ ih => exact .allElim ht htnl hAt ih
  | conv hs hsnl hconv _ ih => exact .conv hs hsnl hconv ih
  | botPlus hsys => exact .botPlus hsys
  | orIntro0 hsys hA hB => exact hA.impIntro (hB.orI0 hsys (hA.assume List.mem_cons_self))
  | orIntro1 hsys hA hB => exact hB.impIntro (hA.orI1 hsys (hB.assume List.mem_cons_self))
  | orElim hsys hA hB hC =>
    have vOr := hA.or hsys hB
    exact vOr.impIntro ((hA.imp hC).impIntro ((hB.imp hC).impIntro (.orElim hsys
      (vOr.assume (by simp)) ((hA.imp hC).assume (by simp)) ((hB.imp hC).assume (by simp)))))
  | existsIntro hsys ht htnl hA hbv hnl hwt =>
    have vEx := ValidSys.ex hsys hA hbv hnl hwt
    have vAt : ValidSys sys _ :=
      ⟨System.hasFormula_openFormula ht hbv hA, noLooseBVar_openFormula htnl hnl,
       wellTyped_openFormula htnl hwt⟩
    exact vAt.impIntro (vEx.exI hsys ht htnl (vAt.assume List.mem_cons_self))
  | @existsElim _ τ A' C' hsys hA hbv hnl hwt hC =>
    let vEx := ValidSys.ex hsys hA hbv hnl hwt
    let vAll := ValidSys.all (τ := τ) (A := .imp A' C') (hasFormula_imp_iff.mpr ⟨hA, hC.has⟩)
      (by simp [hbv, formula_bvarHasType_of_noLooseBVar (Nat.le_refl _) hC.nl])
      (by simp [hnl, Formula.noLooseBVar_mono (Nat.zero_le 1) _ hC.nl]) (by simp [hwt, hC.wt])
    let x := freshVar [A', C']
    have hxA : A'.hasFVar x τ = false := freshVar_spec List.mem_cons_self τ
    have hxC : C'.hasFVar x τ = false := freshVar_spec (by simp) τ
    have vAx : ValidSys sys (A'.openFormula 0 (.fvar x τ)) :=
      ⟨System.hasFormula_openFormula (by simp) hbv hA,
       noLooseBVar_openFormula (by simp) hnl, wellTyped_openFormula (by simp) hwt⟩
    simp only [freeAssms_existsElim, List.map_nil]
    refine vEx.impIntro (vAll.impIntro (.existsElim hsys hxA hxC (fun B hB ↦ ?_)
      (vEx.assume (by simp)) ?_))
    · rcases (by simpa using hB : B = .all τ (.imp A' C') ∨ B = .ex τ A') with rfl | rfl <;>
        simp [hxA, hxC]
    · have hApp : Papers.arxiv_2605_20452.Derives sys
          [A'.openFormula 0 (.fvar x τ), .all τ (.imp A' C'), .ex τ A']
          ((Formula.imp A' C').openFormula 0 (.fvar x τ)) :=
        dAllE (vAll.assume (List.mem_cons_of_mem _ List.mem_cons_self)) (by simp) (by simp)
      simp only [Formula.openFormula_imp, Formula.openFormula_of_noLooseBVar hC.nl] at hApp
      exact .impElim hApp (vAx.assume List.mem_cons_self)
  | lem hsys hA => exact .lem hsys hA.has hA.nl hA.wt

/-- Erasure soundness: every proof-term derivation `Γ ⊢ M : A` yields a natural deduction
derivation `Derives sys (Γ.map Prod.snd) A`. -/
theorem toDerives {sys : System} {Γ : List (ℕ × Formula)} {M : ProofTerm} {A : Formula}
    (h : M.Derives sys Γ A) : Papers.arxiv_2605_20452.Derives sys (Γ.map Prod.snd) A :=
  (toDerives_freeAssms h).weakening fun _ hC ↦ by
    rcases List.mem_map.mp hC with ⟨p, hp, rfl⟩; exact List.mem_map_of_mem (freeAssms_subset h p hp)

/-- Closed erasure soundness: `M.Proves sys A` yields `Provable sys A`. -/
theorem Proves.toProvable {sys : System} {M : ProofTerm} {A : Formula} (h : M.Proves sys A) :
    Provable sys A :=
  (provable_iff sys A).mpr (toDerives ((proves_iff sys M A).mp h))

/-- Weakening a closed proof-term derivation `M.Proves sys A` into any context `Γ`. -/
theorem Proves.weakening {sys : System} {Γ : List (ℕ × Formula)} {M : ProofTerm} {A : Formula}
    (h : M.Proves sys A) : M.Derives sys Γ A :=
  ((proves_iff sys M A).mp h).weakening (fun _ hp ↦ absurd hp List.not_mem_nil)

/-! ### Well-Formedness and Derived Combinators -/

namespace Derives

/-- Every formula derived by a proof term is well-formed in `sys`. -/
theorem valid {sys : System} {Γ : List (ℕ × Formula)} {M : ProofTerm} {A : Formula}
    (h : M.Derives sys Γ A) : ValidSys sys A := (toDerives h).valid_of_derives
/-- Every formula derived by a proof term belongs to the language of `sys`. -/
theorem hasFormula {sys : System} {Γ : List (ℕ × Formula)} {M : ProofTerm} {A : Formula}
    (h : M.Derives sys Γ A) : sys.HasFormula A = true := h.valid.has
/-- Every formula derived by a proof term has no loose bound variables. -/
theorem noLooseBVar {sys : System} {Γ : List (ℕ × Formula)} {M : ProofTerm} {A : Formula}
    (h : M.Derives sys Γ A) : A.noLooseBVar 0 = true := h.valid.nl
/-- Every formula derived by a proof term has well-typed quantifier binders. -/
theorem wellTyped {sys : System} {Γ : List (ℕ × Formula)} {M : ProofTerm} {A : Formula}
    (h : M.Derives sys Γ A) : A.WellTyped = true := h.valid.wt

/-- Smart universal-elimination rule discharging `sys.HasFormula (A.openFormula 0 t)` from the
validity of `∀_τ A`. -/
lemma allE {sys : System} {Γ : List (ℕ × Formula)} {M : ProofTerm} {τ : Ty} {t : Term}
    {A : Formula} (h : M.Derives sys Γ (.all τ A)) (ht : t.typeOf = some τ := by simp)
    (htnl : t.noLooseBVar 0 = true := by simp) :
    (M.allElim t).Derives sys Γ (A.openFormula 0 t) := by
  have hw := h.wellTyped; simp only [Formula.wellTyped_all, Bool.and_eq_true] at hw
  exact .allElim ht htnl
    (System.hasFormula_openFormula ht hw.1 (hasFormula_all_iff.mp h.hasFormula)) h

/-- Smart universal-introduction rule using `ValidSys sys (.all τ A)`. -/
lemma allI {sys : System} {Γ : List (ℕ × Formula)} {M : ProofTerm} {τ : Ty} {x : ℕ}
    {A : Formula} (vAll : ValidSys sys (.all τ A)) (hxA : A.hasFVar x τ = false)
    (hxM : ∀ p ∈ M.freeAssms, p.2.hasFVar x τ = false)
    (h : M.Derives sys Γ (A.openFormula 0 (.fvar x τ))) :
    (M.allIntro τ x).Derives sys Γ (.all τ A) := by
  have hw := vAll.wt; simp only [Formula.wellTyped_all, Bool.and_eq_true] at hw
  exact .allIntro (hasFormula_all_iff.mp vAll.has) hw.1 (by simpa using vAll.nl) hw.2 hxA hxM h

/-- Universal-introduction rule verifying variable freshness from the ambient context `Γ`. -/
lemma allI_of_context {sys : System} {Γ : List (ℕ × Formula)} {M : ProofTerm} {τ : Ty} {x : ℕ}
    {A : Formula} (vAll : ValidSys sys (.all τ A)) (hxA : A.hasFVar x τ = false)
    (hxΓ : ∀ p ∈ Γ, p.2.hasFVar x τ = false)
    (h : M.Derives sys Γ (A.openFormula 0 (.fvar x τ))) :
    (M.allIntro τ x).Derives sys Γ (.all τ A) :=
  allI vAll hxA (fun p hp ↦ hxΓ p (freeAssms_subset h p hp)) h

/-- Proof-term composition for implication transitivity in an arbitrary context. -/
theorem imp_trans {sys : System} {Γ : List (ℕ × Formula)} {M N : ProofTerm} {A B C : Formula}
    (hAB : M.Derives sys Γ (.imp A B)) (hBC : N.Derives sys Γ (.imp B C)) :
    (ProofTerm.impIntro 0 A (.impElim N (.impElim M (.avar 0 A)))).Derives sys Γ (.imp A C) := by
  obtain ⟨vA, _⟩ := valid_imp_iff.mp hAB.valid
  exact .impIntro vA (.impElim (hBC.weakening fun _ hp ↦ List.mem_cons_of_mem _ hp)
    (.impElim (hAB.weakening fun _ hp ↦ List.mem_cons_of_mem _ hp)
      (.avar vA List.mem_cons_self)))

/-- Symmetric conversion rule on atomic formulas via $\beta\iota$-equivalence. -/
lemma conv_symm {sys : System} {Γ : List (ℕ × Formula)} {t s : Term} {M : ProofTerm}
    (ht : t.typeOf = some .bool) (htnl : t.noLooseBVar 0 = true)
    (hconv : ValidBetaIotaConv t s) (h : M.Derives sys Γ (.atom s)) :
    (M.conv t).Derives sys Γ (.atom t) :=
  .conv ht htnl (Relation.EqvGen.symm _ _ hconv) h

/-- $\beta$-conversion rule for atomic formulas: $(\lambda_x b)(s) \mapsto b[x := s]$. -/
lemma conv_beta {sys : System} {Γ : List (ℕ × Formula)} {τ : Ty} {body s : Term}
    {M : ProofTerm} (hs : s.typeOf = some τ) (hsnl : s.noLooseBVar 0 = true)
    (hbv : body.bvarHasType 0 τ = true) (hbody : body.noLooseBVar 1 = true)
    (hres : (body.openTerm 0 s).typeOf = some .bool)
    (h : M.Derives sys Γ (.atom (.app (.lam τ body) s))) :
    (M.conv (body.openTerm 0 s)).Derives sys Γ (.atom (body.openTerm 0 s)) :=
  .conv hres (Term.noLooseBVar_openTerm hsnl hbody)
    (Relation.EqvGen.rel _ _ (.beta hs hsnl hbv hbody)) h

/-- $\iota$-conversion rule for Boolean `cases` on `tt`. -/
lemma conv_cases_tt {sys : System} {Γ : List (ℕ × Formula)} {t s : Term} {M : ProofTerm}
    (ht : t.typeOf = some .bool) (htnl : t.noLooseBVar 0 = true) (hs : s.typeOf = some .bool)
    (h : M.Derives sys Γ (.atom (.app (.app (.app (.cases .bool) .tt) t) s))) :
    (M.conv t).Derives sys Γ (.atom t) :=
  .conv ht htnl (Relation.EqvGen.rel _ _ (.casesTrue ht hs)) h

/-- $\iota$-conversion rule for Boolean `cases` on `ff`. -/
lemma conv_cases_ff {sys : System} {Γ : List (ℕ × Formula)} {t s : Term} {M : ProofTerm}
    (ht : t.typeOf = some .bool) (hs : s.typeOf = some .bool) (hsnl : s.noLooseBVar 0 = true)
    (h : M.Derives sys Γ (.atom (.app (.app (.app (.cases .bool) .ff) t) s))) :
    (M.conv s).Derives sys Γ (.atom s) :=
  .conv hs hsnl (Relation.EqvGen.rel _ _ (.casesFalse ht hs)) h

end Derives

end ProofTerm

/-! ### Completeness of Proof Terms -/

private theorem exists_proofTerm_of_derives_map {sys : System} {Δ : List Formula} {A : Formula}
    (h : Derives sys Δ A) :
    ∀ {Γ : List (ℕ × Formula)}, Γ.map Prod.snd = Δ → ∃ M : ProofTerm, M.Derives sys Γ A := by
  induction h with
  | assume hA hnl hwt hmem =>
    intro Γ hmap; subst hmap; rcases List.mem_map.mp hmem with ⟨⟨u, B⟩, hu, rfl⟩
    exact ⟨.avar u B, .avar ⟨hA, hnl, hwt⟩ hu⟩
  | truth => intro _ _; exact ⟨.truth, .truth⟩
  | conv hs hsnl hconv _ ih =>
    intro Γ hmap; obtain ⟨M, hM⟩ := ih hmap; exact ⟨.conv _ M, .conv hs hsnl hconv hM⟩
  | boolCases hA hbv hnl hwt => intro _ _; exact ⟨.boolCases _, .boolCases hA hbv hnl hwt⟩
  | natInd hA hbv hnl hwt => intro _ _; exact ⟨.natInd _, .natInd hA hbv hnl hwt⟩
  | listInd ρ hA hbv hnl hwt => intro _ _; exact ⟨.listInd ρ _, .listInd ρ hA hbv hnl hwt⟩
  | andIntro _ _ ih1 ih2 =>
    intro Γ hmap; obtain ⟨M, hM⟩ := ih1 hmap; obtain ⟨N, hN⟩ := ih2 hmap
    exact ⟨.pair M N, .pair hM hN⟩
  | andElim0 _ ih => intro Γ hmap; obtain ⟨M, hM⟩ := ih hmap; exact ⟨.proj0 M, .proj0 hM⟩
  | andElim1 _ ih => intro Γ hmap; obtain ⟨M, hM⟩ := ih hmap; exact ⟨.proj1 M, .proj1 hM⟩
  | @impIntro _ A' _ hA hnl hwt _ ih =>
    intro Γ hmap; obtain ⟨M, hM⟩ := ih (Γ := (0, A') :: Γ) (by simp [hmap])
    exact ⟨.impIntro 0 A' M, .impIntro ⟨hA, hnl, hwt⟩ hM⟩
  | impElim _ _ ih1 ih2 =>
    intro Γ hmap; obtain ⟨M, hM⟩ := ih1 hmap; obtain ⟨N, hN⟩ := ih2 hmap
    exact ⟨.impElim M N, .impElim hM hN⟩
  | @allIntro _ τ x _ hA hbv hnl hwt hxA hxΓ _ ih =>
    intro Γ hmap; obtain ⟨M, hM⟩ := ih hmap
    refine ⟨.allIntro τ x M, .allIntro hA hbv hnl hwt hxA (fun p hp ↦ ?_) hM⟩
    apply hxΓ p.2; rw [← hmap]; exact List.mem_map_of_mem (ProofTerm.freeAssms_subset hM p hp)
  | allElim ht htnl hAt _ ih =>
    intro Γ hmap; obtain ⟨M, hM⟩ := ih hmap; exact ⟨.allElim M _, .allElim ht htnl hAt hM⟩
  | botPlus hsys => intro _ _; exact ⟨.botPlus, .botPlus hsys⟩
  | orIntro0 hsys hB hBnl hBwt hA ih =>
    intro Γ hmap; obtain ⟨M, hM⟩ := ih hmap
    exact ⟨.impElim (.orIntro0 _ _) M,
      .impElim (.orIntro0 hsys hA.valid_of_derives ⟨hB, hBnl, hBwt⟩) hM⟩
  | orIntro1 hsys hA hAnl hAwt hB ih =>
    intro Γ hmap; obtain ⟨M, hM⟩ := ih hmap
    exact ⟨.impElim (.orIntro1 _ _) M,
      .impElim (.orIntro1 hsys ⟨hA, hAnl, hAwt⟩ hB.valid_of_derives) hM⟩
  | orElim hsys _ h2 h3 ih1 ih2 ih3 =>
    intro Γ hmap
    obtain ⟨M1, hM1⟩ := ih1 hmap; obtain ⟨M2, hM2⟩ := ih2 hmap; obtain ⟨M3, hM3⟩ := ih3 hmap
    obtain ⟨vA, vC⟩ := valid_imp_iff.mp h2.valid_of_derives
    obtain ⟨vB, _⟩ := valid_imp_iff.mp h3.valid_of_derives
    exact ⟨.impElim (.impElim (.impElim (.orElim _ _ _) M1) M2) M3,
      .impElim (.impElim (.impElim (.orElim hsys vA vB vC) hM1) hM2) hM3⟩
  | existsIntro hsys ht htnl hA hbv hnl hwt _ ih =>
    intro Γ hmap; obtain ⟨M, hM⟩ := ih hmap
    exact ⟨.impElim (.existsIntro _ _ _) M,
      .impElim (.existsIntro hsys ht htnl hA hbv hnl hwt) hM⟩
  | @existsElim _ τ x A' C' hsys hxA hxC hxΓ h1 h2 ih1 ih2 =>
    intro Γ hmap; obtain ⟨M1, hM1⟩ := ih1 hmap
    obtain ⟨M2, hM2⟩ := ih2 (Γ := (0, A'.openFormula 0 (.fvar x τ)) :: Γ) (by simp [hmap])
    have vEx := h1.valid_of_derives; have vC := h2.valid_of_derives
    have hwEx := vEx.wt; simp only [Formula.wellTyped_ex, Bool.and_eq_true] at hwEx
    have hA' : sys.HasFormula A' = true := by rcases hsys with rfl | rfl <;> simpa using vEx.has
    have hnlA' : A'.noLooseBVar 1 = true := by simpa using vEx.nl
    have vAx : ValidSys sys (A'.openFormula 0 (.fvar x τ)) :=
      ⟨System.hasFormula_openFormula (by simp) hwEx.1 hA',
       noLooseBVar_openFormula (by simp) hnlA', wellTyped_openFormula (by simp) hwEx.2⟩
    have vAll : ValidSys sys (.all τ (.imp A' C')) := ValidSys.all
      (hasFormula_imp_iff.mpr ⟨hA', vC.has⟩)
      (by simp [hwEx.1, formula_bvarHasType_of_noLooseBVar (Nat.le_refl _) vC.nl])
      (by simp [hnlA', Formula.noLooseBVar_mono (Nat.zero_le 1) _ vC.nl]) (by simp [hwEx.2, vC.wt])
    let M2' : ProofTerm := .impIntro 0 (A'.openFormula 0 (.fvar x τ)) M2
    have hM2' : M2'.Derives sys Γ ((Formula.imp A' C').openFormula 0 (.fvar x τ)) := by
      simpa [Formula.openFormula_of_noLooseBVar vC.nl] using .impIntro vAx hM2
    have hAll := ProofTerm.Derives.allI_of_context vAll (by simp [hxA, hxC])
      (fun p hp ↦ hxΓ p.2 (hmap ▸ List.mem_map_of_mem hp)) hM2'
    exact ⟨.impElim (.impElim (.existsElim τ A' C') M1) (M2'.allIntro τ x),
      .impElim (.impElim (.existsElim hsys hA' hwEx.1 hnlA' hwEx.2 vC) hM1) hAll⟩
  | lem hsys hA hnl hwt => intro _ _; exact ⟨.lem _, .lem hsys ⟨hA, hnl, hwt⟩⟩

/-- Natural deduction derivability `Derives sys (Γ.map Prod.snd) A` holds if and only if
some proof term derives `A` from `Γ`. -/
theorem derives_iff_exists_proofTerm {sys : System} {Γ : List (ℕ × Formula)} {A : Formula} :
    Derives sys (Γ.map Prod.snd) A ↔ ∃ M : ProofTerm, M.Derives sys Γ A where
  mp h := exists_proofTerm_of_derives_map h rfl
  mpr | ⟨_, hM⟩ => ProofTerm.toDerives hM

/-- Completeness of proof terms for natural deduction derivations: every `Derives sys Γ A` is
witnessed by a proof term over `Γ.map fun F ↦ (0, F)`. -/
theorem Derives.exists_proofTerm {sys : System} {Γ : List Formula} {A : Formula}
    (h : Derives sys Γ A) : ∃ M : ProofTerm, M.Derives sys (Γ.map fun F ↦ (0, F)) A :=
  exists_proofTerm_of_derives_map h (by simp [Function.comp_def])

/-- Closed provability `Provable sys A` holds if and only if some closed proof term satisfies
`M.Proves sys A` (with no free assumption variables). -/
theorem provable_iff_exists_proofTerm {sys : System} {A : Formula} :
    Provable sys A ↔ ∃ M : ProofTerm, M.Proves sys A := by
  simpa [provable_iff] using derives_iff_exists_proofTerm (sys := sys) (Γ := []) (A := A)

/-- Every closed natural deduction theorem `Provable sys A` is witnessed by a proof term without
free assumption variables. -/
theorem Provable.exists_proofTerm {sys : System} {A : Formula} (h : Provable sys A) :
    ∃ M : ProofTerm, M.Proves sys A :=
  provable_iff_exists_proofTerm.mp h

/-! ### Computable Proof-Term Synthesizer for $\mathsf{MA}^\omega$ Ex-Falso Quodlibet -/

private def efqDepth : Formula → ℕ
  | .bot | .atom _ => 0 | .all _ A | .ex _ A => efqDepth A + 1
  | .imp A B | .and A B | .or A B => max (efqDepth A) (efqDepth B) + 1

private lemma efqDepth_open (k : ℕ) (u : Term) (A : Formula) :
    efqDepth (A.openFormula k u) = efqDepth A := by
  induction A generalizing k <;> simp_all [efqDepth]

private lemma isMAForm_open_fvar {k x : ℕ} {τ : Ty} {A : Formula}
    (hbv : A.bvarHasType k τ = true) :
    (A.openFormula k (.fvar x τ)).isMAForm = A.isMAForm := by
  induction A generalizing k <;> simp_all [Term.typeOf_openTerm]

/-- Computable $\mathsf{MA}^\omega$-proof term synthesizing $\mathbf{F} \to A$ (Lemma 2.9). -/
def efqProofTermMA : Formula → ProofTerm
  | .bot => .botPlus
  | .atom t =>
    let P : Formula := .imp .falsehood (.atom (.bvar 0 .bool))
    let mTt : ProofTerm := .impIntro 0 .falsehood .truth
    let mFf : ProofTerm := .impIntro 0 .falsehood (.avar 0 .falsehood)
    .impElim (.impElim ((ProofTerm.boolCases P).allElim t) mTt) mFf
  | .imp B C =>
    .impIntro 0 .falsehood (.impIntro 1 B (.impElim (efqProofTermMA C) (.avar 0 .falsehood)))
  | .and B C =>
    .impIntro 0 .falsehood (.pair
      (.impElim (efqProofTermMA B) (.avar 0 .falsehood))
      (.impElim (efqProofTermMA C) (.avar 0 .falsehood)))
  | .all τ B =>
    let x := B.maxFVar
    .impIntro 0 .falsehood
      (.allIntro τ x (.impElim (efqProofTermMA (B.openFormula 0 (.fvar x τ))) (.avar 0 .falsehood)))
  | .or _ _ | .ex _ _ => .truth
termination_by A => efqDepth A
decreasing_by
  all_goals solve
    | (rw [efqDepth_open]; simp [efqDepth])
    | (simp [efqDepth]; omega)

private lemma efqProofTermMA_proves_aux (n : ℕ) :
    ∀ {A : Formula}, efqDepth A ≤ n → A.isMAForm = true →
      A.noLooseBVar 0 = true → A.WellTyped = true →
      (efqProofTermMA A).Proves .MA (.imp .falsehood A) := by
  induction n with
  | zero =>
    intro A hsz hMA hnl _
    cases A with
    | bot => rw [efqProofTermMA, ProofTerm.proves_iff]; exact .botPlus rfl
    | atom t =>
      have ht : t.typeOf = some .bool := by simpa using hMA
      let ab : Formula := .atom (.bvar 0 .bool)
      let P : Formula := .imp .falsehood ab
      have hP : System.MA.HasFormula P = true := by simp [P, ab, Formula.falsehood_def]
      have hPbv : P.bvarHasType 0 .bool = true := by simp [P, ab, Formula.falsehood_def]
      have hPnl : P.noLooseBVar 1 = true := by simp [P, ab, Formula.falsehood_def]
      have hPwt : P.WellTyped = true := by simp [P, ab]
      have hbc : ((ProofTerm.boolCases P).allElim t).Derives .MA []
          ((Formula.imp (P.openFormula 0 .tt) (.imp (P.openFormula 0 .ff) P)).openFormula 0 t) :=
        ProofTerm.Derives.allE (.boolCases hP hPbv hPnl hPwt) ht (by simpa using hnl)
      simp only [P, ab, Formula.openFormula_imp, Formula.openFormula_atom,
        Formula.openFormula_of_noLooseBVar (ValidSys.ff (sys := .MA)).nl,
        Term.openTerm_tt, Term.openTerm_ff, Term.openTerm_bvar, ↓reduceIte] at hbc
      rw [← Formula.top_def, ← Formula.falsehood_def] at hbc
      rw [efqProofTermMA, ProofTerm.proves_iff]
      refine .impElim (.impElim hbc ?_) ?_
      · exact .impIntro ValidSys.ff .truth
      · exact .impIntro ValidSys.ff (.avar ValidSys.ff List.mem_cons_self)
    | _ => simp [efqDepth] at hsz
  | succ n ih =>
    intro A hsz hMA hnl hwt
    cases A with
    | bot => exact ih (Nat.zero_le _) hMA hnl hwt
    | atom _ => exact ih (Nat.zero_le _) hMA hnl hwt
    | imp B C =>
      simp only [Formula.isMAForm_imp, Formula.noLooseBVar_imp, Formula.wellTyped_imp,
        Bool.and_eq_true] at hMA hnl hwt
      have hC := ih (by simp [efqDepth] at hsz; omega) hMA.2 hnl.2 hwt.2
      have vB : ValidSys .MA B := ⟨by simpa using hMA.1, hnl.1, hwt.1⟩
      rw [efqProofTermMA, ProofTerm.proves_iff]
      refine .impIntro ValidSys.ff (.impIntro vB (.impElim hC.weakening
        (.avar ValidSys.ff (List.mem_cons_of_mem _ List.mem_cons_self))))
    | and B C =>
      simp only [Formula.isMAForm_and, Formula.noLooseBVar_and, Formula.wellTyped_and,
        Bool.and_eq_true] at hMA hnl hwt
      have hB := ih (by simp [efqDepth] at hsz; omega) hMA.1 hnl.1 hwt.1
      have hC := ih (by simp [efqDepth] at hsz; omega) hMA.2 hnl.2 hwt.2
      rw [efqProofTermMA, ProofTerm.proves_iff]
      exact .impIntro ValidSys.ff (.pair
        (.impElim hB.weakening (.avar ValidSys.ff List.mem_cons_self))
        (.impElim hC.weakening (.avar ValidSys.ff List.mem_cons_self)))
    | all τ B =>
      simp only [Formula.isMAForm_all, Formula.noLooseBVar_all, Formula.wellTyped_all,
        Bool.and_eq_true] at hMA hnl hwt
      let x := B.maxFVar
      have hxMA : (B.openFormula 0 (.fvar x τ)).isMAForm = true := by
        rwa [isMAForm_open_fvar hwt.1]
      have hxnl : (B.openFormula 0 (.fvar x τ)).noLooseBVar 0 = true :=
        noLooseBVar_openFormula (by simp) hnl
      have hxwt : (B.openFormula 0 (.fvar x τ)).WellTyped = true :=
        wellTyped_openFormula (by simp) hwt.2
      have hBx := ih (by rw [efqDepth_open]; simp [efqDepth] at hsz; omega) hxMA hxnl hxwt
      have hBxNil : (efqProofTermMA (B.openFormula 0 (.fvar x τ))).freeAssms = [] :=
        ProofTerm.Proves.freeAssms_eq_nil hBx
      have vAll : ValidSys .MA (.all τ B) := ValidSys.all (by simpa using hMA) hwt.1 hnl hwt.2
      rw [efqProofTermMA, ProofTerm.proves_iff]
      refine .impIntro ValidSys.ff (ProofTerm.Derives.allI vAll
        (Formula.hasFVar_of_maxFVar_le (Nat.le_refl _)) (fun p hp ↦ ?_)
        (.impElim hBx.weakening (.avar ValidSys.ff List.mem_cons_self)))
      dsimp only [x] at hBxNil
      simp only [ProofTerm.freeAssms_impElim, ProofTerm.freeAssms_avar, hBxNil, List.nil_append,
        List.mem_singleton] at hp
      subst hp; simp [Formula.falsehood_def]
    | or _ _ | ex _ _ => simp at hMA

/-- Soundness of `efqProofTermMA`: for every locally closed, well-typed
$\mathsf{MA}^\omega$-formula $A$, `efqProofTermMA A` is a closed proof term deriving
$\mathbf{F} \to A$. -/
theorem efqProofTermMA_proves {A : Formula} (hMA : A.isMAForm = true)
    (hnl : A.noLooseBVar 0 = true) (hwt : A.WellTyped = true) :
    (efqProofTermMA A).Proves .MA (.imp .falsehood A) :=
  efqProofTermMA_proves_aux (efqDepth A) (Nat.le_refl _) hMA hnl hwt

end Papers.arxiv_2605_20452
