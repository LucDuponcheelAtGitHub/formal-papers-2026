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

public import Papers.arxiv_2605_20452.Syntax

/-!
# Formulas of $\mathsf{NA}^\omega$, $\mathsf{MA}^\omega$, $\mathsf{HA}^\omega$, $\mathsf{PA}^\omega$

Locally-nameless formulas, language predicates (`isNAForm`, `isMAForm`, `isHAForm`), opening,
capture-free substitution, $\bot$-substitution $A^S$, the Gödel--Gentzen negative translation
$A^{\neg\neg}$, and the four arithmetic systems.

## Main declarations

- `Papers.arxiv_2605_20452.Formula`, `Formula.top`, `Formula.falsehood`, `Formula.neg`,
  `Formula.iff`, `Formula.weakOr`, `Formula.weakEx`, `Formula.multiImp`, `Formula.multiAnd`:
  formulas and derived connectives.
- `Formula.isNAForm`, `Formula.isMAForm`, `Formula.isHAForm`, `Formula.isClosedAt`,
  `Formula.isClosed`, `Formula.openFormula`, `Formula.substFormula`, `Formula.substEnv`:
  syntactic predicates and locally-nameless operations on formulas.
- `Formula.substBot`, `Formula.gg`: $\bot$-substitution $A^S$ and Gödel--Gentzen translation
  $A^{\neg\neg}$.
- `Papers.arxiv_2605_20452.System`, `System.HasFormula`: the four arithmetic systems
  $\mathsf{NA}^\omega$, $\mathsf{MA}^\omega$, $\mathsf{HA}^\omega$, and $\mathsf{PA}^\omega$.

## Source correspondence

- `ATrans.tex` (`arXiv:2605.20452v3`, Section 2.1, Definitions 2.5
  and 2.6; Section 2.3, Definition 2.11).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_20452

/-! ### Formulas of $\mathsf{NA}^\omega$, $\mathsf{MA}^\omega$, $\mathsf{HA}^\omega$,
$\mathsf{PA}^\omega$ -/

/-- Locally-nameless formulas covering $\mathsf{NA}^\omega$, $\mathsf{MA}^\omega$,
$\mathsf{HA}^\omega$, and $\mathsf{PA}^\omega$. Quantifiers `all τ A` and `ex τ A` bind de Bruijn
index `0` of type `τ`. -/
inductive Formula : Type
  | bot : Formula
  | atom : Term → Formula
  | imp : Formula → Formula → Formula
  | and : Formula → Formula → Formula
  | all : Ty → Formula → Formula
  | or : Formula → Formula → Formula
  | ex : Ty → Formula → Formula
  deriving DecidableEq, Repr

namespace Formula

/-- Truth formula $\mathbf{T} := \mathsf{at}(\mathsf{tt})$. -/
def top : Formula := atom .tt

/-- Falsity formula $\mathbf{F} := \mathsf{at}(\mathsf{ff})$. -/
def falsehood : Formula := atom .ff

/-- Definitional negation $\neg A := A \to \mathbf{F}$. -/
def neg (A : Formula) : Formula := imp A falsehood

/-- Bi-implication $A \leftrightarrow B := (A \to B) \wedge (B \to A)$. -/
def iff (A B : Formula) : Formula := and (imp A B) (imp B A)

/-- Weak disjunction $A \tilde{\vee} B := \neg(\neg A \wedge \neg B)$. -/
def weakOr (A B : Formula) : Formula := neg (and (neg A) (neg B))

/-- Weak existential quantification $\tilde{\exists}_x A := \neg \forall_x \neg A$. -/
def weakEx (τ : Ty) (A : Formula) : Formula := neg (all τ (neg A))

/-- Iterated implication $D_0 \to \dots \to D_{n-1} \to C$. -/
def multiImp : List Formula → Formula → Formula
  | [], C => C
  | D :: Ds, C => imp D (multiImp Ds C)

/-- Iterated conjunction $G_0 \wedge \dots \wedge G_{m-1}$ with unit $\mathbf{T}$. -/
def multiAnd : List Formula → Formula
  | [] => top
  | [G] => G
  | G :: Gs => and G (multiAnd Gs)

lemma top_def : top = atom .tt := by simp [top]
lemma falsehood_def : falsehood = atom .ff := by simp [falsehood]
lemma neg_def (A : Formula) : neg A = imp A falsehood := by simp [neg]
lemma iff_def (A B : Formula) : iff A B = and (imp A B) (imp B A) := by simp [iff]
lemma weakOr_def (A B : Formula) : weakOr A B = neg (and (neg A) (neg B)) := by simp [weakOr]
lemma weakEx_def (τ : Ty) (A : Formula) : weakEx τ A = neg (all τ (neg A)) := by simp [weakEx]
@[simp] lemma multiImp_nil (C : Formula) : multiImp [] C = C := by simp [multiImp]
@[simp] lemma multiImp_cons (D : Formula) (Ds : List Formula) (C : Formula) :
    multiImp (D :: Ds) C = imp D (multiImp Ds C) := by simp [multiImp]
@[simp] lemma multiAnd_nil : multiAnd [] = top := by simp [multiAnd]
@[simp] lemma multiAnd_singleton (G : Formula) : multiAnd [G] = G := by simp [multiAnd]
@[simp] lemma multiAnd_cons_cons (G H : Formula) (Gs : List Formula) :
    multiAnd (G :: H :: Gs) = and G (multiAnd (H :: Gs)) := by simp [multiAnd]

/-- Checks whether `A` belongs to $\mathsf{Form}_{\mathsf{NA}^\omega}$ (no $\bot, \vee, \exists$,
and every atomic subformula wraps a term of type $\mathbb{B}$). -/
def isNAForm : Formula → Bool
  | bot => false
  | atom t => decide (t.typeOf = some .bool)
  | imp A B => A.isNAForm && B.isNAForm
  | and A B => A.isNAForm && B.isNAForm
  | all _ A => A.isNAForm
  | or _ _ => false
  | ex _ _ => false

@[simp] lemma isNAForm_bot : bot.isNAForm = false := by simp [isNAForm]
@[simp] lemma isNAForm_atom (t : Term) : (atom t).isNAForm = decide (t.typeOf = some .bool) := by
  simp [isNAForm]
@[simp] lemma isNAForm_imp (A B : Formula) :
    (imp A B).isNAForm = (A.isNAForm && B.isNAForm) := by simp [isNAForm]
@[simp] lemma isNAForm_and (A B : Formula) :
    (and A B).isNAForm = (A.isNAForm && B.isNAForm) := by simp [isNAForm]
@[simp] lemma isNAForm_all (τ : Ty) (A : Formula) : (all τ A).isNAForm = A.isNAForm := by
  simp [isNAForm]
@[simp] lemma isNAForm_or (A B : Formula) : (or A B).isNAForm = false := by simp [isNAForm]
@[simp] lemma isNAForm_ex (τ : Ty) (A : Formula) : (ex τ A).isNAForm = false := by simp [isNAForm]

/-- Checks whether `A` belongs to $\mathsf{Form}_{\mathsf{MA}^\omega}$ ($\mathsf{NA}^\omega$
extended with the distinguished predicate variable $\bot$). -/
def isMAForm : Formula → Bool
  | bot => true
  | atom t => decide (t.typeOf = some .bool)
  | imp A B => A.isMAForm && B.isMAForm
  | and A B => A.isMAForm && B.isMAForm
  | all _ A => A.isMAForm
  | or _ _ => false
  | ex _ _ => false

@[simp] lemma isMAForm_bot : bot.isMAForm = true := by simp [isMAForm]
@[simp] lemma isMAForm_atom (t : Term) : (atom t).isMAForm = decide (t.typeOf = some .bool) := by
  simp [isMAForm]
@[simp] lemma isMAForm_imp (A B : Formula) :
    (imp A B).isMAForm = (A.isMAForm && B.isMAForm) := by simp [isMAForm]
@[simp] lemma isMAForm_and (A B : Formula) :
    (and A B).isMAForm = (A.isMAForm && B.isMAForm) := by simp [isMAForm]
@[simp] lemma isMAForm_all (τ : Ty) (A : Formula) : (all τ A).isMAForm = A.isMAForm := by
  simp [isMAForm]
@[simp] lemma isMAForm_or (A B : Formula) : (or A B).isMAForm = false := by simp [isMAForm]
@[simp] lemma isMAForm_ex (τ : Ty) (A : Formula) : (ex τ A).isMAForm = false := by simp [isMAForm]

/-- Checks whether `A` belongs to $\mathsf{Form}_{\mathsf{HA}^\omega} =
\mathsf{Form}_{\mathsf{PA}^\omega}$ ($\mathsf{NA}^\omega$ extended with $\vee$ and $\exists$,
excluding $\bot$). -/
def isHAForm : Formula → Bool
  | bot => false
  | atom t => decide (t.typeOf = some .bool)
  | imp A B => A.isHAForm && B.isHAForm
  | and A B => A.isHAForm && B.isHAForm
  | all _ A => A.isHAForm
  | or A B => A.isHAForm && B.isHAForm
  | ex _ A => A.isHAForm

@[simp] lemma isHAForm_bot : bot.isHAForm = false := by simp [isHAForm]
@[simp] lemma isHAForm_atom (t : Term) : (atom t).isHAForm = decide (t.typeOf = some .bool) := by
  simp [isHAForm]
@[simp] lemma isHAForm_imp (A B : Formula) :
    (imp A B).isHAForm = (A.isHAForm && B.isHAForm) := by simp [isHAForm]
@[simp] lemma isHAForm_and (A B : Formula) :
    (and A B).isHAForm = (A.isHAForm && B.isHAForm) := by simp [isHAForm]
@[simp] lemma isHAForm_all (τ : Ty) (A : Formula) : (all τ A).isHAForm = A.isHAForm := by
  simp [isHAForm]
@[simp] lemma isHAForm_or (A B : Formula) :
    (or A B).isHAForm = (A.isHAForm && B.isHAForm) := by simp [isHAForm]
@[simp] lemma isHAForm_ex (τ : Ty) (A : Formula) : (ex τ A).isHAForm = A.isHAForm := by
  simp [isHAForm]

/-- Every $\mathsf{NA}^\omega$-formula is an $\mathsf{MA}^\omega$-formula. -/
theorem isNAForm_imp_isMAForm {A : Formula} : A.isNAForm = true → A.isMAForm = true := by
  induction A with
  | bot => intro h; simp at h
  | atom _ => intro h; exact h
  | imp A B ihA ihB =>
    intro h
    simp only [isNAForm_imp, isMAForm_imp, Bool.and_eq_true] at h ⊢
    exact ⟨ihA h.1, ihB h.2⟩
  | and A B ihA ihB =>
    intro h
    simp only [isNAForm_and, isMAForm_and, Bool.and_eq_true] at h ⊢
    exact ⟨ihA h.1, ihB h.2⟩
  | all _ A ih => intro h; exact ih h
  | or _ _ => intro h; simp at h
  | ex _ _ => intro h; simp at h

/-- Every $\mathsf{NA}^\omega$-formula is an $\mathsf{HA}^\omega$/$\mathsf{PA}^\omega$-formula. -/
theorem isNAForm_imp_isHAForm {A : Formula} : A.isNAForm = true → A.isHAForm = true := by
  induction A with
  | bot => intro h; simp at h
  | atom _ => intro h; exact h
  | imp A B ihA ihB =>
    intro h
    simp only [isNAForm_imp, isHAForm_imp, Bool.and_eq_true] at h ⊢
    exact ⟨ihA h.1, ihB h.2⟩
  | and A B ihA ihB =>
    intro h
    simp only [isNAForm_and, isHAForm_and, Bool.and_eq_true] at h ⊢
    exact ⟨ihA h.1, ihB h.2⟩
  | all _ A ih => intro h; exact ih h
  | or _ _ => intro h; simp at h
  | ex _ _ => intro h; simp at h

@[simp] lemma isNAForm_top : top.isNAForm = true := by simp [top_def]
@[simp] lemma isNAForm_falsehood : falsehood.isNAForm = true := by simp [falsehood_def]
@[simp] lemma isMAForm_top : top.isMAForm = true := by simp [top_def]
@[simp] lemma isMAForm_falsehood : falsehood.isMAForm = true := by simp [falsehood_def]
@[simp] lemma isHAForm_top : top.isHAForm = true := by simp [top_def]
@[simp] lemma isHAForm_falsehood : falsehood.isHAForm = true := by simp [falsehood_def]

/-- Checks that `A` contains no free object variables and no de Bruijn indices `≥ k`. -/
def isClosedAt (k : ℕ) : Formula → Bool
  | bot => true
  | atom t => t.isClosedAt k
  | imp A B => A.isClosedAt k && B.isClosedAt k
  | and A B => A.isClosedAt k && B.isClosedAt k
  | all _ A => A.isClosedAt (k + 1)
  | or A B => A.isClosedAt k && B.isClosedAt k
  | ex _ A => A.isClosedAt (k + 1)

@[simp] lemma isClosedAt_bot (k : ℕ) : bot.isClosedAt k = true := by simp [isClosedAt]
@[simp] lemma isClosedAt_atom (k : ℕ) (t : Term) : (atom t).isClosedAt k = t.isClosedAt k := by
  simp [isClosedAt]
@[simp] lemma isClosedAt_imp (k : ℕ) (A B : Formula) :
    (imp A B).isClosedAt k = (A.isClosedAt k && B.isClosedAt k) := by simp [isClosedAt]
@[simp] lemma isClosedAt_and (k : ℕ) (A B : Formula) :
    (and A B).isClosedAt k = (A.isClosedAt k && B.isClosedAt k) := by simp [isClosedAt]
@[simp] lemma isClosedAt_all (k : ℕ) (τ : Ty) (A : Formula) :
    (all τ A).isClosedAt k = A.isClosedAt (k + 1) := by simp [isClosedAt]
@[simp] lemma isClosedAt_or (k : ℕ) (A B : Formula) :
    (or A B).isClosedAt k = (A.isClosedAt k && B.isClosedAt k) := by simp [isClosedAt]
@[simp] lemma isClosedAt_ex (k : ℕ) (τ : Ty) (A : Formula) :
    (ex τ A).isClosedAt k = A.isClosedAt (k + 1) := by simp [isClosedAt]

/-- Checks that `A` is a closed formula (sentence). -/
def isClosed (A : Formula) : Bool := A.isClosedAt 0

/-- Definitional unfolding of `Formula.isClosed`. -/
lemma isClosed_def (A : Formula) : A.isClosed = A.isClosedAt 0 := by simp [isClosed]

/-- Monotonicity of `Formula.isClosedAt` in the binder depth `k`. -/
theorem isClosedAt_mono {k m : ℕ} (hkm : k ≤ m) :
    ∀ A : Formula, A.isClosedAt k = true → A.isClosedAt m = true
  | bot, _ => by simp
  | atom t, h => Term.isClosedAt_mono hkm t h
  | imp A B, h => by
    simp only [isClosedAt_imp, Bool.and_eq_true] at h ⊢
    exact ⟨isClosedAt_mono hkm A h.1, isClosedAt_mono hkm B h.2⟩
  | and A B, h => by
    simp only [isClosedAt_and, Bool.and_eq_true] at h ⊢
    exact ⟨isClosedAt_mono hkm A h.1, isClosedAt_mono hkm B h.2⟩
  | all _ A, h => isClosedAt_mono (Nat.add_le_add_right hkm 1) A h
  | or A B, h => by
    simp only [isClosedAt_or, Bool.and_eq_true] at h ⊢
    exact ⟨isClosedAt_mono hkm A h.1, isClosedAt_mono hkm B h.2⟩
  | ex _ A, h => isClosedAt_mono (Nat.add_le_add_right hkm 1) A h

/-- Opens de Bruijn index `k` in formula `A` with term `u`. -/
def openFormula : Formula → ℕ → Term → Formula
  | bot, _, _ => bot
  | atom t, k, u => atom (t.openTerm k u)
  | imp A B, k, u => imp (A.openFormula k u) (B.openFormula k u)
  | and A B, k, u => and (A.openFormula k u) (B.openFormula k u)
  | all τ A, k, u => all τ (A.openFormula (k + 1) u)
  | or A B, k, u => or (A.openFormula k u) (B.openFormula k u)
  | ex τ A, k, u => ex τ (A.openFormula (k + 1) u)

@[simp] lemma openFormula_bot (k : ℕ) (u : Term) : bot.openFormula k u = bot := by
  simp [openFormula]
@[simp] lemma openFormula_atom (t : Term) (k : ℕ) (u : Term) :
    (atom t).openFormula k u = atom (t.openTerm k u) := by simp [openFormula]
@[simp] lemma openFormula_imp (A B : Formula) (k : ℕ) (u : Term) :
    (imp A B).openFormula k u = imp (A.openFormula k u) (B.openFormula k u) := by
  simp [openFormula]
@[simp] lemma openFormula_and (A B : Formula) (k : ℕ) (u : Term) :
    (and A B).openFormula k u = and (A.openFormula k u) (B.openFormula k u) := by
  simp [openFormula]
@[simp] lemma openFormula_all (τ : Ty) (A : Formula) (k : ℕ) (u : Term) :
    (all τ A).openFormula k u = all τ (A.openFormula (k + 1) u) := by simp [openFormula]
@[simp] lemma openFormula_or (A B : Formula) (k : ℕ) (u : Term) :
    (or A B).openFormula k u = or (A.openFormula k u) (B.openFormula k u) := by simp [openFormula]
@[simp] lemma openFormula_ex (τ : Ty) (A : Formula) (k : ℕ) (u : Term) :
    (ex τ A).openFormula k u = ex τ (A.openFormula (k + 1) u) := by simp [openFormula]

/-- Capture-free substitution of free object variable `(x, τ)` by term `u` in formula `A`. -/
def substFormula : Formula → ℕ → Ty → Term → Formula
  | bot, _, _, _ => bot
  | atom t, x, τ, u => atom (t.substTerm x τ u)
  | imp A B, x, τ, u => imp (A.substFormula x τ u) (B.substFormula x τ u)
  | and A B, x, τ, u => and (A.substFormula x τ u) (B.substFormula x τ u)
  | all σ A, x, τ, u => all σ (A.substFormula x τ u)
  | or A B, x, τ, u => or (A.substFormula x τ u) (B.substFormula x τ u)
  | ex σ A, x, τ, u => ex σ (A.substFormula x τ u)

@[simp] lemma substFormula_bot (x : ℕ) (τ : Ty) (u : Term) : bot.substFormula x τ u = bot := by
  simp [substFormula]
@[simp] lemma substFormula_atom (t : Term) (x : ℕ) (τ : Ty) (u : Term) :
    (atom t).substFormula x τ u = atom (t.substTerm x τ u) := by simp [substFormula]
@[simp] lemma substFormula_imp (A B : Formula) (x : ℕ) (τ : Ty) (u : Term) :
    (imp A B).substFormula x τ u = imp (A.substFormula x τ u) (B.substFormula x τ u) := by
  simp [substFormula]
@[simp] lemma substFormula_and (A B : Formula) (x : ℕ) (τ : Ty) (u : Term) :
    (and A B).substFormula x τ u = and (A.substFormula x τ u) (B.substFormula x τ u) := by
  simp [substFormula]
@[simp] lemma substFormula_all (σ : Ty) (A : Formula) (x : ℕ) (τ : Ty) (u : Term) :
    (all σ A).substFormula x τ u = all σ (A.substFormula x τ u) := by simp [substFormula]
@[simp] lemma substFormula_or (A B : Formula) (x : ℕ) (τ : Ty) (u : Term) :
    (or A B).substFormula x τ u = or (A.substFormula x τ u) (B.substFormula x τ u) := by
  simp [substFormula]
@[simp] lemma substFormula_ex (σ : Ty) (A : Formula) (x : ℕ) (τ : Ty) (u : Term) :
    (ex σ A).substFormula x τ u = ex σ (A.substFormula x τ u) := by simp [substFormula]

/-- Simultaneous capture-free substitution of all free object variables in `A`. -/
def substEnv : Formula → (ℕ → Ty → Term) → Formula
  | bot, _ => bot
  | atom t, σ => atom (t.substEnv σ)
  | imp A B, σ => imp (A.substEnv σ) (B.substEnv σ)
  | and A B, σ => and (A.substEnv σ) (B.substEnv σ)
  | all τ A, σ => all τ (A.substEnv σ)
  | or A B, σ => or (A.substEnv σ) (B.substEnv σ)
  | ex τ A, σ => ex τ (A.substEnv σ)

@[simp] lemma substEnv_bot (σ : ℕ → Ty → Term) : bot.substEnv σ = bot := by simp [substEnv]
@[simp] lemma substEnv_atom (t : Term) (σ : ℕ → Ty → Term) :
    (atom t).substEnv σ = atom (t.substEnv σ) := by simp [substEnv]
@[simp] lemma substEnv_imp (A B : Formula) (σ : ℕ → Ty → Term) :
    (imp A B).substEnv σ = imp (A.substEnv σ) (B.substEnv σ) := by simp [substEnv]
@[simp] lemma substEnv_and (A B : Formula) (σ : ℕ → Ty → Term) :
    (and A B).substEnv σ = and (A.substEnv σ) (B.substEnv σ) := by simp [substEnv]
@[simp] lemma substEnv_all (τ : Ty) (A : Formula) (σ : ℕ → Ty → Term) :
    (all τ A).substEnv σ = all τ (A.substEnv σ) := by simp [substEnv]
@[simp] lemma substEnv_or (A B : Formula) (σ : ℕ → Ty → Term) :
    (or A B).substEnv σ = or (A.substEnv σ) (B.substEnv σ) := by simp [substEnv]
@[simp] lemma substEnv_ex (τ : Ty) (A : Formula) (σ : ℕ → Ty → Term) :
    (ex τ A).substEnv σ = ex τ (A.substEnv σ) := by simp [substEnv]

private lemma isClosedAt_imp_and {k : ℕ} {A B : Formula} (h : (imp A B).isClosedAt k = true) :
    A.isClosedAt k = true ∧ B.isClosedAt k = true := by
  simpa [isClosedAt_imp, Bool.and_eq_true] using h

private lemma isClosedAt_and_and {k : ℕ} {A B : Formula} (h : (and A B).isClosedAt k = true) :
    A.isClosedAt k = true ∧ B.isClosedAt k = true := by
  simpa [isClosedAt_and, Bool.and_eq_true] using h

private lemma isClosedAt_or_and {k : ℕ} {A B : Formula} (h : (or A B).isClosedAt k = true) :
    A.isClosedAt k = true ∧ B.isClosedAt k = true := by
  simpa [isClosedAt_or, Bool.and_eq_true] using h

/-- Opening a locally closed formula `A` (`A.isClosedAt k = true`) has no effect. -/
theorem openFormula_of_isClosedAt {k : ℕ} {u : Term} {A : Formula} :
    A.isClosedAt k = true → A.openFormula k u = A := by
  induction A generalizing k with
  | bot => intro _; simp
  | atom t => intro h; simp [Term.openTerm_of_isClosedAt h]
  | imp A B ihA ihB =>
    intro h; obtain ⟨hA, hB⟩ := isClosedAt_imp_and h; simp [ihA hA, ihB hB]
  | and A B ihA ihB =>
    intro h; obtain ⟨hA, hB⟩ := isClosedAt_and_and h; simp [ihA hA, ihB hB]
  | all _ A ih => intro h; simp [ih h]
  | or A B ihA ihB =>
    intro h; obtain ⟨hA, hB⟩ := isClosedAt_or_and h; simp [ihA hA, ihB hB]
  | ex _ A ih => intro h; simp [ih h]

/-- Opening at index `k` with a closed term `u` lowers `isClosedAt (k + 1)` to `isClosedAt k`. -/
theorem isClosedAt_openFormula {k : ℕ} {u : Term} (hu : u.isClosed) {A : Formula} :
    A.isClosedAt (k + 1) = true → (A.openFormula k u).isClosedAt k = true := by
  induction A generalizing k with
  | bot => intro _; simp
  | atom t => intro h; exact Term.isClosedAt_openTerm hu h
  | imp A B ihA ihB =>
    intro h; obtain ⟨hA, hB⟩ := isClosedAt_imp_and h; simp [ihA hA, ihB hB]
  | and A B ihA ihB =>
    intro h; obtain ⟨hA, hB⟩ := isClosedAt_and_and h; simp [ihA hA, ihB hB]
  | all _ A ih => intro h; exact ih h
  | or A B ihA ihB =>
    intro h; obtain ⟨hA, hB⟩ := isClosedAt_or_and h; simp [ihA hA, ihB hB]
  | ex _ A ih => intro h; exact ih h

/-- Substitution on a locally closed formula preserves `Formula.isClosedAt k`. -/
theorem isClosedAt_substFormula {k x : ℕ} {τ : Ty} {u : Term} {A : Formula} :
    A.isClosedAt k = true → (A.substFormula x τ u).isClosedAt k = true := by
  induction A generalizing k with
  | bot => intro _; simp
  | atom t => intro h; exact Term.isClosedAt_substTerm h
  | imp A B ihA ihB =>
    intro h; obtain ⟨hA, hB⟩ := isClosedAt_imp_and h; simp [ihA hA, ihB hB]
  | and A B ihA ihB =>
    intro h; obtain ⟨hA, hB⟩ := isClosedAt_and_and h; simp [ihA hA, ihB hB]
  | all _ A ih => intro h; exact ih h
  | or A B ihA ihB =>
    intro h; obtain ⟨hA, hB⟩ := isClosedAt_or_and h; simp [ihA hA, ihB hB]
  | ex _ A ih => intro h; exact ih h

/-- Free-variable substitution preserves `isNAForm` when `u` has type `τ`. -/
theorem isNAForm_substFormula {x : ℕ} {τ : Ty} {u : Term} (hu : u.typeOf = some τ) {A : Formula} :
    A.isNAForm = true → (A.substFormula x τ u).isNAForm = true := by
  induction A with
  | bot => intro h; simp at h
  | atom t =>
    intro h
    simp only [substFormula_atom, isNAForm_atom, decide_eq_true_eq] at h ⊢
    rw [Term.typeOf_substTerm hu, h]
  | imp A B ihA ihB =>
    intro h
    simp only [isNAForm_imp, Bool.and_eq_true] at h
    simp [ihA h.1, ihB h.2]
  | and A B ihA ihB =>
    intro h
    simp only [isNAForm_and, Bool.and_eq_true] at h
    simp [ihA h.1, ihB h.2]
  | all _ A ih => intro h; exact ih h
  | or _ _ => intro h; simp at h
  | ex _ _ => intro h; simp at h

/-- Free-variable substitution preserves `isMAForm` when `u` has type `τ`. -/
theorem isMAForm_substFormula {x : ℕ} {τ : Ty} {u : Term} (hu : u.typeOf = some τ) {A : Formula} :
    A.isMAForm = true → (A.substFormula x τ u).isMAForm = true := by
  induction A with
  | bot => intro _; simp
  | atom t =>
    intro h
    simp only [substFormula_atom, isMAForm_atom, decide_eq_true_eq] at h ⊢
    rw [Term.typeOf_substTerm hu, h]
  | imp A B ihA ihB =>
    intro h
    simp only [isMAForm_imp, Bool.and_eq_true] at h
    simp [ihA h.1, ihB h.2]
  | and A B ihA ihB =>
    intro h
    simp only [isMAForm_and, Bool.and_eq_true] at h
    simp [ihA h.1, ihB h.2]
  | all _ A ih => intro h; exact ih h
  | or _ _ => intro h; simp at h
  | ex _ _ => intro h; simp at h

/-- Free-variable substitution preserves `isHAForm` when `u` has type `τ`. -/
theorem isHAForm_substFormula {x : ℕ} {τ : Ty} {u : Term} (hu : u.typeOf = some τ) {A : Formula} :
    A.isHAForm = true → (A.substFormula x τ u).isHAForm = true := by
  induction A with
  | bot => intro h; simp at h
  | atom t =>
    intro h
    simp only [substFormula_atom, isHAForm_atom, decide_eq_true_eq] at h ⊢
    rw [Term.typeOf_substTerm hu, h]
  | imp A B ihA ihB =>
    intro h
    simp only [isHAForm_imp, Bool.and_eq_true] at h
    simp [ihA h.1, ihB h.2]
  | and A B ihA ihB =>
    intro h
    simp only [isHAForm_and, Bool.and_eq_true] at h
    simp [ihA h.1, ihB h.2]
  | all _ A ih => intro h; exact ih h
  | or A B ihA ihB =>
    intro h
    simp only [isHAForm_or, Bool.and_eq_true] at h
    simp [ihA h.1, ihB h.2]
  | ex _ A ih => intro h; exact ih h

/-! ### $\bot$-Substitution $A^S$ and Gödel--Gentzen Translation $A^{\neg\neg}$ -/

/-- Substitution $A^S$ replacing every occurrence of $\bot$ in $A$ by formula $S$
(Definition 2.6). -/
def substBot : Formula → Formula → Formula
  | bot, S => S
  | atom t, _ => atom t
  | imp A B, S => imp (A.substBot S) (B.substBot S)
  | and A B, S => and (A.substBot S) (B.substBot S)
  | all τ A, S => all τ (A.substBot S)
  | or A B, S => or (A.substBot S) (B.substBot S)
  | ex τ A, S => ex τ (A.substBot S)

@[simp] lemma substBot_bot (S : Formula) : bot.substBot S = S := by simp [substBot]
@[simp] lemma substBot_atom (S : Formula) (t : Term) : (atom t).substBot S = atom t := by
  simp [substBot]
@[simp] lemma substBot_imp (S A B : Formula) :
    (imp A B).substBot S = imp (A.substBot S) (B.substBot S) := by simp [substBot]
@[simp] lemma substBot_and (S A B : Formula) :
    (and A B).substBot S = and (A.substBot S) (B.substBot S) := by simp [substBot]
@[simp] lemma substBot_all (S : Formula) (τ : Ty) (A : Formula) :
    (all τ A).substBot S = all τ (A.substBot S) := by simp [substBot]
@[simp] lemma substBot_or (S A B : Formula) :
    (or A B).substBot S = or (A.substBot S) (B.substBot S) := by simp [substBot]
@[simp] lemma substBot_ex (S : Formula) (τ : Ty) (A : Formula) :
    (ex τ A).substBot S = ex τ (A.substBot S) := by simp [substBot]
lemma substBot_neg (S A : Formula) : (neg A).substBot S = neg (A.substBot S) := by
  simp [neg_def, falsehood_def]

/-- If $A \in \mathsf{Form}_{\mathsf{NA}^\omega}$, then $A^S = A$ because $\bot$ does not occur in
$A$. -/
theorem substBot_of_isNAForm (S : Formula) {A : Formula} :
    A.isNAForm = true → A.substBot S = A := by
  induction A with
  | bot => intro h; simp at h
  | atom _ => intro _; simp
  | imp A B ihA ihB =>
    intro h
    simp only [isNAForm_imp, Bool.and_eq_true] at h
    simp [ihA h.1, ihB h.2]
  | and A B ihA ihB =>
    intro h
    simp only [isNAForm_and, Bool.and_eq_true] at h
    simp [ihA h.1, ihB h.2]
  | all _ A ih => intro h; simp [ih h]
  | or _ _ => intro h; simp at h
  | ex _ _ => intro h; simp at h

/-- When $S$ is locally closed (`S.isClosedAt k = true`), $\bot$-substitution commutes with
`openFormula k u` without variable collisions. -/
theorem openFormula_substBot {k : ℕ} {u : Term} {S : Formula} (hS : S.isClosedAt k = true)
    (A : Formula) : (A.openFormula k u).substBot S = (A.substBot S).openFormula k u := by
  induction A generalizing k S with
  | bot => simpa using (openFormula_of_isClosedAt hS).symm
  | atom _ => simp
  | imp A B ihA ihB => simp [ihA hS, ihB hS]
  | and A B ihA ihB => simp [ihA hS, ihB hS]
  | all τ A ih =>
    have hS' := isClosedAt_mono (Nat.le_succ k) S hS
    simp [ih hS']
  | or A B ihA ihB => simp [ihA hS, ihB hS]
  | ex τ A ih =>
    have hS' := isClosedAt_mono (Nat.le_succ k) S hS
    simp [ih hS']

private lemma class_substBot {p : Formula → Bool}
    (hp_atom : ∀ t, p (atom t) = decide (t.typeOf = some .bool))
    (hp_imp : ∀ A B, p (imp A B) = (p A && p B))
    (hp_and : ∀ A B, p (and A B) = (p A && p B))
    (hp_all : ∀ τ A, p (all τ A) = p A)
    {S : Formula} (hS : p S = true) {A : Formula} (hA : A.isMAForm = true) :
    p (A.substBot S) = true := by
  induction A with
  | bot => simpa using hS
  | atom t => simpa [hp_atom] using hA
  | imp A B ihA ihB =>
    simp only [isMAForm_imp, Bool.and_eq_true] at hA
    simp [hp_imp, ihA hA.1, ihB hA.2]
  | and A B ihA ihB =>
    simp only [isMAForm_and, Bool.and_eq_true] at hA
    simp [hp_and, ihA hA.1, ihB hA.2]
  | all _ A ih => simpa [hp_all] using ih hA
  | or _ _ => simp at hA
  | ex _ _ => simp at hA

/-- If $A \in \mathsf{Form}_{\mathsf{MA}^\omega}$ and $S \in \mathsf{Form}_{\mathsf{NA}^\omega}$,
then $A^S \in \mathsf{Form}_{\mathsf{NA}^\omega}$. -/
theorem isNAForm_substBot {S : Formula} (hS : S.isNAForm = true) {A : Formula}
    (hA : A.isMAForm = true) : (A.substBot S).isNAForm = true :=
  class_substBot isNAForm_atom isNAForm_imp isNAForm_and isNAForm_all hS hA

/-- If $A, S \in \mathsf{Form}_{\mathsf{MA}^\omega}$, then
$A^S \in \mathsf{Form}_{\mathsf{MA}^\omega}$. -/
theorem isMAForm_substBot {S : Formula} (hS : S.isMAForm = true) {A : Formula}
    (hA : A.isMAForm = true) : (A.substBot S).isMAForm = true :=
  class_substBot isMAForm_atom isMAForm_imp isMAForm_and isMAForm_all hS hA

/-- If $A \in \mathsf{Form}_{\mathsf{MA}^\omega}$ and $S \in \mathsf{Form}_{\mathsf{HA}^\omega}$,
then $A^S \in \mathsf{Form}_{\mathsf{HA}^\omega}$. -/
theorem isHAForm_substBot {S : Formula} (hS : S.isHAForm = true) {A : Formula}
    (hA : A.isMAForm = true) : (A.substBot S).isHAForm = true :=
  class_substBot isHAForm_atom isHAForm_imp isHAForm_and isHAForm_all hS hA

/-- If $A$ and $S$ are closed at depth $k$, then $A^S$ is closed at depth $k$. -/
theorem isClosedAt_substBot {k : ℕ} {S : Formula} (hS : S.isClosedAt k = true) {A : Formula} :
    A.isClosedAt k = true → (A.substBot S).isClosedAt k = true := by
  induction A generalizing k S with
  | bot => intro _; simpa using hS
  | atom _ => intro h; simpa using h
  | imp A B ihA ihB =>
    intro h
    simp only [isClosedAt_imp, Bool.and_eq_true] at h
    simp [ihA hS h.1, ihB hS h.2]
  | and A B ihA ihB =>
    intro h
    simp only [isClosedAt_and, Bool.and_eq_true] at h
    simp [ihA hS h.1, ihB hS h.2]
  | all _ A ih =>
    intro h
    simpa using ih (isClosedAt_mono (Nat.le_succ k) S hS) h
  | or A B ihA ihB =>
    intro h
    simp only [isClosedAt_or, Bool.and_eq_true] at h
    simp [ihA hS h.1, ihB hS h.2]
  | ex _ A ih =>
    intro h
    simpa using ih (isClosedAt_mono (Nat.le_succ k) S hS) h

/-- Gödel--Gentzen negative translation $A^{\neg\neg}$ embedding $\mathsf{PA}^\omega$ into
$\mathsf{NA}^\omega$ (Definition 2.11). -/
def gg : Formula → Formula
  | bot => bot
  | atom .ff => falsehood
  | atom t => neg (neg (atom t))
  | imp A B => imp A.gg B.gg
  | and A B => and A.gg B.gg
  | all τ A => all τ A.gg
  | or A B => weakOr A.gg B.gg
  | ex τ A => weakEx τ A.gg

@[simp] lemma gg_bot : bot.gg = bot := by simp [gg]
@[simp] lemma gg_atom_ff : (atom .ff).gg = falsehood := by simp [gg]
lemma gg_falsehood : falsehood.gg = falsehood := by simp [falsehood_def]
lemma gg_top : top.gg = neg (neg top) := by simp [top_def, gg]
@[simp] lemma gg_imp (A B : Formula) : (imp A B).gg = imp A.gg B.gg := by simp [gg]
@[simp] lemma gg_and (A B : Formula) : (and A B).gg = and A.gg B.gg := by simp [gg]
@[simp] lemma gg_all (τ : Ty) (A : Formula) : (all τ A).gg = all τ A.gg := by simp [gg]
@[simp] lemma gg_or (A B : Formula) : (or A B).gg = weakOr A.gg B.gg := by simp [gg]
@[simp] lemma gg_ex (τ : Ty) (A : Formula) : (ex τ A).gg = weakEx τ A.gg := by simp [gg]
lemma gg_neg (A : Formula) : (neg A).gg = neg A.gg := by simp [neg_def, gg_falsehood]

lemma gg_atom_of_ne_ff {t : Term} (ht : t ≠ .ff) : (atom t).gg = neg (neg (atom t)) := by
  cases t with
  | ff => exact absurd rfl ht
  | _ => simp [gg]

/-- The Gödel--Gentzen translation maps every $\mathsf{HA}^\omega$/$\mathsf{PA}^\omega$-formula
into $\mathsf{Form}_{\mathsf{NA}^\omega}$. -/
theorem isNAForm_gg {A : Formula} : A.isHAForm = true → A.gg.isNAForm = true := by
  induction A with
  | bot => intro h; simp at h
  | atom t =>
    intro h
    by_cases ht : t = .ff
    · subst ht; simp
    · rw [gg_atom_of_ne_ff ht]
      simp only [isHAForm_atom, decide_eq_true_eq] at h
      simp [neg_def, falsehood_def, h]
  | imp A B ihA ihB =>
    intro h
    simp only [isHAForm_imp, Bool.and_eq_true] at h
    simp [ihA h.1, ihB h.2]
  | and A B ihA ihB =>
    intro h
    simp only [isHAForm_and, Bool.and_eq_true] at h
    simp [ihA h.1, ihB h.2]
  | all _ A ih => intro h; simpa using ih h
  | or A B ihA ihB =>
    intro h
    simp only [isHAForm_or, Bool.and_eq_true] at h
    simp [weakOr_def, neg_def, falsehood_def, ihA h.1, ihB h.2]
  | ex _ A ih =>
    intro h
    simp only [isHAForm_ex] at h
    simp [weakEx_def, neg_def, falsehood_def, ih h]

/-- The Gödel--Gentzen translation preserves closedness at depth `k`. -/
theorem isClosedAt_gg {k : ℕ} {A : Formula} :
    A.isClosedAt k = true → A.gg.isClosedAt k = true := by
  induction A generalizing k with
  | bot => intro _; simp
  | atom t =>
    intro h
    by_cases ht : t = .ff
    · subst ht; simp [falsehood_def]
    · rw [gg_atom_of_ne_ff ht]
      simp only [isClosedAt_atom] at h
      simp [neg_def, falsehood_def, h]
  | imp A B ihA ihB =>
    intro h
    simp only [isClosedAt_imp, Bool.and_eq_true] at h
    simp [ihA h.1, ihB h.2]
  | and A B ihA ihB =>
    intro h
    simp only [isClosedAt_and, Bool.and_eq_true] at h
    simp [ihA h.1, ihB h.2]
  | all _ A ih => intro h; simpa using ih h
  | or A B ihA ihB =>
    intro h
    simp only [isClosedAt_or, Bool.and_eq_true] at h
    simp [weakOr_def, neg_def, falsehood_def, ihA h.1, ihB h.2]
  | ex _ A ih =>
    intro h
    simp only [isClosedAt_ex] at h
    simp [weakEx_def, neg_def, falsehood_def, ih h]

end Formula

/-! ### The Four Arithmetic Systems -/

/-- The four finite-type arithmetic systems: Negative Arithmetic `NA` ($\mathsf{NA}^\omega$),
Minimal Arithmetic `MA` ($\mathsf{MA}^\omega$), Heyting Arithmetic `HA` ($\mathsf{HA}^\omega$), and
Peano Arithmetic `PA` ($\mathsf{PA}^\omega$). -/
inductive System : Type
  | NA
  | MA
  | HA
  | PA
  deriving DecidableEq, Repr

namespace System

/-- Formula membership predicate $\mathsf{Form}_{\mathsf{XA}^\omega}$ for each system. -/
def HasFormula : System → Formula → Bool
  | NA, A => A.isNAForm
  | MA, A => A.isMAForm
  | HA, A => A.isHAForm
  | PA, A => A.isHAForm

@[simp] lemma hasFormula_NA (A : Formula) : NA.HasFormula A = A.isNAForm := by simp [HasFormula]
@[simp] lemma hasFormula_MA (A : Formula) : MA.HasFormula A = A.isMAForm := by simp [HasFormula]
@[simp] lemma hasFormula_HA (A : Formula) : HA.HasFormula A = A.isHAForm := by simp [HasFormula]
@[simp] lemma hasFormula_PA (A : Formula) : PA.HasFormula A = A.isHAForm := by simp [HasFormula]

end System

end Papers.arxiv_2605_20452
