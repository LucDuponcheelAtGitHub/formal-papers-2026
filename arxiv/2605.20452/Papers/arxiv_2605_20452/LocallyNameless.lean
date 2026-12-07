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

public import Papers.arxiv_2605_20452.Formula

/-!
# Locally-Nameless Operations, Well-Formed $\beta\iota$-Conversion, and Language Lemmas

Capture-avoiding locally-nameless operations on System T terms and formulas (`hasFVar`,
`noLooseBVar`, `liftBVar`, `substBVar`, `maxFVar`, `bvarHasType`, `WellTyped`), well-typed
$\beta\iota$-conversion (`ValidBetaIotaStep`, `ValidBetaIotaConv`), language preservation lemmas
for `System.HasFormula`, and fresh free-variable generation (`freshVar`).

## Main declarations

- `Papers.arxiv_2605_20452.Term.hasFVar`, `Term.noLooseBVar`, `Term.liftBVar`, `Term.substBVar`,
  `Term.maxFVar`: locally-nameless predicates and de Bruijn operations on System T terms.
- `Papers.arxiv_2605_20452.ValidBetaIotaStep`, `ValidBetaIotaConv`,
  `ValidBetaIotaConv.toBetaIotaConv`, `ValidBetaIotaConv.substEnv`: well-typed
  $\beta\iota$-reduction and conversion.
- `Papers.arxiv_2605_20452.Formula.bvarHasType`, `Formula.hasFVar`, `Formula.noLooseBVar`,
  `Formula.substBVar`, `Formula.maxFVar`, `Formula.WellTyped`: locally-nameless predicates and
  well-typedness on formulas.
- `Papers.arxiv_2605_20452.System.hasFormula_openFormula`, `System.hasFormula_substBVar`,
  `System.hasFormula_substFormula`, `System.hasFormula_substEnv`, `System.hasFormula_substBot`:
  formula-language preservation under substitutions.
- `Papers.arxiv_2605_20452.freshVar`, `maxFVar_le_freshVar`, `freshVar_spec`: fresh variable
  choice avoiding contexts.

## Source correspondence

- `ATrans.tex` (`arXiv:2605.20452v3`, Section 2.1, Remark 2.4,
  Definitions 2.5--2.7; Section 2.2, Lemma 2.10; Section 2.3, Definition 2.11).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_20452

/-! ### Locally-Nameless Operations on System T Terms -/

namespace Term

/-- Checks whether free variable `(x, τ)` occurs in term `t`. -/
def hasFVar (x : ℕ) (τ : Ty) : Term → Bool
  | fvar y σ => decide (x = y ∧ τ = σ) | pair t s | app t s => t.hasFVar x τ || s.hasFVar x τ
  | lam _ b => b.hasFVar x τ | _ => false

@[simp] lemma hasFVar_fvar (x y τ σ) : (fvar y σ).hasFVar x τ = decide (x = y ∧ τ = σ) := by
  simp [hasFVar]
@[simp] lemma hasFVar_bvar (x i τ σ) : (bvar i σ).hasFVar x τ = false := by simp [hasFVar]
@[simp] lemma hasFVar_pair {x τ t s} : (pair t s).hasFVar x τ = (t.hasFVar x τ || s.hasFVar x τ) :=
  by simp [hasFVar]
@[simp] lemma hasFVar_tt (x τ) : tt.hasFVar x τ = false := by simp [hasFVar]
@[simp] lemma hasFVar_ff (x τ) : ff.hasFVar x τ = false := by simp [hasFVar]
@[simp] lemma hasFVar_zero (x τ) : zero.hasFVar x τ = false := by simp [hasFVar]
@[simp] lemma hasFVar_succ (x τ) : succ.hasFVar x τ = false := by simp [hasFVar]
@[simp] lemma hasFVar_nil (x τ σ) : (nil σ).hasFVar x τ = false := by simp [hasFVar]
@[simp] lemma hasFVar_cons (x τ σ) : (cons σ).hasFVar x τ = false := by simp [hasFVar]
@[simp] lemma hasFVar_split (x τ ρ σ τ') : (split ρ σ τ').hasFVar x τ = false := by simp [hasFVar]
@[simp] lemma hasFVar_cases (x τ σ) : (cases σ).hasFVar x τ = false := by simp [hasFVar]
@[simp] lemma hasFVar_recNat (x τ σ) : (recNat σ).hasFVar x τ = false := by simp [hasFVar]
@[simp] lemma hasFVar_recList (x τ ρ σ) : (recList ρ σ).hasFVar x τ = false := by simp [hasFVar]
@[simp] lemma hasFVar_app {x τ t s} : (app t s).hasFVar x τ = (t.hasFVar x τ || s.hasFVar x τ) :=
  by simp [hasFVar]
@[simp] lemma hasFVar_lam (x τ σ b) : (lam σ b).hasFVar x τ = b.hasFVar x τ := by simp [hasFVar]

/-- Checks that `t` has no loose de Bruijn indices `≥ k` (free variables `fvar` are allowed). -/
def noLooseBVar (k : ℕ) : Term → Bool
  | bvar i _ => decide (i < k) | pair t s | app t s => t.noLooseBVar k && s.noLooseBVar k
  | lam _ b => b.noLooseBVar (k + 1) | _ => true

@[simp] lemma noLooseBVar_fvar (k x τ) : (fvar x τ).noLooseBVar k = true := by simp [noLooseBVar]
@[simp] lemma noLooseBVar_bvar (k i τ) : (bvar i τ).noLooseBVar k = decide (i < k) := by
  simp [noLooseBVar]
@[simp] lemma noLooseBVar_pair {k t s} :
    (pair t s).noLooseBVar k = (t.noLooseBVar k && s.noLooseBVar k) := by simp [noLooseBVar]
@[simp] lemma noLooseBVar_tt (k) : tt.noLooseBVar k = true := by simp [noLooseBVar]
@[simp] lemma noLooseBVar_ff (k) : ff.noLooseBVar k = true := by simp [noLooseBVar]
@[simp] lemma noLooseBVar_zero (k) : zero.noLooseBVar k = true := by simp [noLooseBVar]
@[simp] lemma noLooseBVar_succ (k) : succ.noLooseBVar k = true := by simp [noLooseBVar]
@[simp] lemma noLooseBVar_nil (k τ) : (nil τ).noLooseBVar k = true := by simp [noLooseBVar]
@[simp] lemma noLooseBVar_cons (k τ) : (cons τ).noLooseBVar k = true := by simp [noLooseBVar]
@[simp] lemma noLooseBVar_split (k ρ σ τ) : (split ρ σ τ).noLooseBVar k = true := by
  simp [noLooseBVar]
@[simp] lemma noLooseBVar_cases (k τ) : (cases τ).noLooseBVar k = true := by simp [noLooseBVar]
@[simp] lemma noLooseBVar_recNat (k τ) : (recNat τ).noLooseBVar k = true := by simp [noLooseBVar]
@[simp] lemma noLooseBVar_recList (k ρ τ) : (recList ρ τ).noLooseBVar k = true := by
  simp [noLooseBVar]
@[simp] lemma noLooseBVar_app {k t s} :
    (app t s).noLooseBVar k = (t.noLooseBVar k && s.noLooseBVar k) := by simp [noLooseBVar]
@[simp] lemma noLooseBVar_lam (k τ b) : (lam τ b).noLooseBVar k = b.noLooseBVar (k + 1) := by
  simp [noLooseBVar]

/-- Shifts de Bruijn indices `≥ c` up by `d` inside term `t`. -/
def liftBVar (d : ℕ) : ℕ → Term → Term
  | c, bvar i τ => if c ≤ i then bvar (i + d) τ else bvar i τ
  | c, pair t s => pair (t.liftBVar d c) (s.liftBVar d c)
  | c, app t s => app (t.liftBVar d c) (s.liftBVar d c)
  | c, lam τ b => lam τ (b.liftBVar d (c + 1)) | _, t => t

@[simp] lemma liftBVar_fvar (d c x τ) : (fvar x τ).liftBVar d c = fvar x τ := by simp [liftBVar]
@[simp] lemma liftBVar_bvar {d c i τ} :
    (bvar i τ).liftBVar d c = if c ≤ i then bvar (i + d) τ else bvar i τ := by simp [liftBVar]
@[simp] lemma liftBVar_pair {d c t s} :
    (pair t s).liftBVar d c = pair (t.liftBVar d c) (s.liftBVar d c) := by simp [liftBVar]
@[simp] lemma liftBVar_tt (d c) : tt.liftBVar d c = tt := by simp [liftBVar]
@[simp] lemma liftBVar_ff (d c) : ff.liftBVar d c = ff := by simp [liftBVar]
@[simp] lemma liftBVar_zero (d c) : zero.liftBVar d c = zero := by simp [liftBVar]
@[simp] lemma liftBVar_succ (d c) : succ.liftBVar d c = succ := by simp [liftBVar]
@[simp] lemma liftBVar_nil (d c τ) : (nil τ).liftBVar d c = nil τ := by simp [liftBVar]
@[simp] lemma liftBVar_cons (d c τ) : (cons τ).liftBVar d c = cons τ := by simp [liftBVar]
@[simp] lemma liftBVar_split (d c ρ σ τ) : (split ρ σ τ).liftBVar d c = split ρ σ τ := by
  simp [liftBVar]
@[simp] lemma liftBVar_cases (d c τ) : (cases τ).liftBVar d c = cases τ := by simp [liftBVar]
@[simp] lemma liftBVar_recNat (d c τ) : (recNat τ).liftBVar d c = recNat τ := by simp [liftBVar]
@[simp] lemma liftBVar_recList (d c ρ τ) : (recList ρ τ).liftBVar d c = recList ρ τ := by
  simp [liftBVar]
@[simp] lemma liftBVar_app {d c t s} :
    (app t s).liftBVar d c = app (t.liftBVar d c) (s.liftBVar d c) := by simp [liftBVar]
@[simp] lemma liftBVar_lam {d c τ b} :
    (lam τ b).liftBVar d c = lam τ (b.liftBVar d (c + 1)) := by simp [liftBVar]

/-- Capture-avoiding substitution of de Bruijn index `k` by `u` (lifting `u` by `k`). -/
def substBVar : Term → ℕ → Term → Term
  | bvar i τ, k, u => if i = k then u.liftBVar k 0 else bvar i τ
  | pair t s, k, u => pair (t.substBVar k u) (s.substBVar k u)
  | app t s, k, u => app (t.substBVar k u) (s.substBVar k u)
  | lam τ b, k, u => lam τ (b.substBVar (k + 1) u) | t, _, _ => t

@[simp] lemma substBVar_fvar (x τ k u) : (fvar x τ).substBVar k u = fvar x τ := by simp [substBVar]
@[simp] lemma substBVar_bvar {i τ k u} :
    (bvar i τ).substBVar k u = if i = k then u.liftBVar k 0 else bvar i τ := by simp [substBVar]
@[simp] lemma substBVar_pair {t s k u} :
    (pair t s).substBVar k u = pair (t.substBVar k u) (s.substBVar k u) := by simp [substBVar]
@[simp] lemma substBVar_tt (k u) : tt.substBVar k u = tt := by simp [substBVar]
@[simp] lemma substBVar_ff (k u) : ff.substBVar k u = ff := by simp [substBVar]
@[simp] lemma substBVar_zero (k u) : zero.substBVar k u = zero := by simp [substBVar]
@[simp] lemma substBVar_succ (k u) : succ.substBVar k u = succ := by simp [substBVar]
@[simp] lemma substBVar_nil (τ k u) : (nil τ).substBVar k u = nil τ := by simp [substBVar]
@[simp] lemma substBVar_cons (τ k u) : (cons τ).substBVar k u = cons τ := by simp [substBVar]
@[simp] lemma substBVar_split (ρ σ τ k u) : (split ρ σ τ).substBVar k u = split ρ σ τ := by
  simp [substBVar]
@[simp] lemma substBVar_cases (τ k u) : (cases τ).substBVar k u = cases τ := by simp [substBVar]
@[simp] lemma substBVar_recNat (τ k u) : (recNat τ).substBVar k u = recNat τ := by simp [substBVar]
@[simp] lemma substBVar_recList (ρ τ k u) : (recList ρ τ).substBVar k u = recList ρ τ := by
  simp [substBVar]
@[simp] lemma substBVar_app {t s k u} :
    (app t s).substBVar k u = app (t.substBVar k u) (s.substBVar k u) := by simp [substBVar]
@[simp] lemma substBVar_lam {τ b k u} :
    (lam τ b).substBVar k u = lam τ (b.substBVar (k + 1) u) := by simp [substBVar]

/-- Strict upper bound on free-variable indices occurring in `t`. -/
def maxFVar : Term → ℕ
  | fvar x _ => x + 1 | pair t s | app t s => max t.maxFVar s.maxFVar
  | lam _ b => b.maxFVar | _ => 0

@[simp] lemma maxFVar_fvar (x τ) : (fvar x τ).maxFVar = x + 1 := by simp [maxFVar]
@[simp] lemma maxFVar_bvar (i τ) : (bvar i τ).maxFVar = 0 := by simp [maxFVar]
@[simp] lemma maxFVar_pair (t s) : (pair t s).maxFVar = max t.maxFVar s.maxFVar := by simp [maxFVar]
@[simp] lemma maxFVar_tt : tt.maxFVar = 0 := by simp [maxFVar]
@[simp] lemma maxFVar_ff : ff.maxFVar = 0 := by simp [maxFVar]
@[simp] lemma maxFVar_zero : zero.maxFVar = 0 := by simp [maxFVar]
@[simp] lemma maxFVar_succ : succ.maxFVar = 0 := by simp [maxFVar]
@[simp] lemma maxFVar_nil (τ) : (nil τ).maxFVar = 0 := by simp [maxFVar]
@[simp] lemma maxFVar_cons (τ) : (cons τ).maxFVar = 0 := by simp [maxFVar]
@[simp] lemma maxFVar_split (ρ σ τ) : (split ρ σ τ).maxFVar = 0 := by simp [maxFVar]
@[simp] lemma maxFVar_cases (τ) : (cases τ).maxFVar = 0 := by simp [maxFVar]
@[simp] lemma maxFVar_recNat (τ) : (recNat τ).maxFVar = 0 := by simp [maxFVar]
@[simp] lemma maxFVar_recList (ρ τ) : (recList ρ τ).maxFVar = 0 := by simp [maxFVar]
@[simp] lemma maxFVar_app (t s) : (app t s).maxFVar = max t.maxFVar s.maxFVar := by simp [maxFVar]
@[simp] lemma maxFVar_lam (τ b) : (lam τ b).maxFVar = b.maxFVar := by simp [maxFVar]

lemma hasFVar_of_maxFVar_le {t : Term} {x : ℕ} {τ : Ty} (h : t.maxFVar ≤ x) :
    t.hasFVar x τ = false := by induction t <;> simp_all [Nat.max_le]; omega
lemma noLooseBVar_mono {k m : ℕ} (hkm : k ≤ m) (t : Term) :
    t.noLooseBVar k = true → t.noLooseBVar m = true := by
  induction t generalizing k m with
  | bvar _ _ => simp only [noLooseBVar_bvar, decide_eq_true_eq]; omega
  | lam _ _ ih => exact ih (Nat.add_le_add_right hkm 1)
  | pair _ _ ih1 ih2 | app _ _ ih1 ih2 =>
    intro h1
    simp only [noLooseBVar_pair, noLooseBVar_app, Bool.and_eq_true] at h1 ⊢
    exact ⟨ih1 hkm h1.1, ih2 hkm h1.2⟩
  | _ => simp_all
lemma openTerm_of_noLooseBVar {k : ℕ} {u t : Term} :
    t.noLooseBVar k = true → t.openTerm k u = t := by
  induction t generalizing k <;> simp_all [Nat.ne_of_lt]
lemma liftBVar_of_noLooseBVar {d c : ℕ} {t : Term} :
    t.noLooseBVar c = true → t.liftBVar d c = t := by
  induction t generalizing c with
  | bvar _ _ => intro h; simp only [noLooseBVar_bvar, decide_eq_true_eq] at h; simp; omega
  | _ => simp_all
lemma substBVar_of_noLooseBVar {k : ℕ} {u t : Term} :
    t.noLooseBVar k = true → t.substBVar k u = t := by
  induction t generalizing k <;> simp_all [Nat.ne_of_lt]
lemma substBVar_eq_openTerm {u : Term} (hu : u.noLooseBVar 0 = true) (k : ℕ) (t : Term) :
    t.substBVar k u = t.openTerm k u := by
  induction t generalizing k with
  | bvar i _ =>
    by_cases h : i = k <;>
      simp [h, liftBVar_of_noLooseBVar, noLooseBVar_mono (Nat.zero_le 0) u hu]
  | _ => simp_all
lemma noLooseBVar_liftBVar {d c k : ℕ} {t : Term} (hck : c ≤ k) (ht : t.noLooseBVar k = true) :
    (t.liftBVar d c).noLooseBVar (k + d) = true := by
  induction t generalizing c k with
  | bvar i _ =>
    simp only [noLooseBVar_bvar, decide_eq_true_eq] at ht; by_cases h : c ≤ i <;>
      simp only [liftBVar_bvar, h, ↓reduceIte, noLooseBVar_bvar, decide_eq_true_eq] <;> omega
  | lam _ _ ih =>
    have h := ih (Nat.add_le_add_right hck 1) ht; rwa [Nat.add_right_comm k 1 d] at h
  | _ => simp_all
lemma noLooseBVar_substBVar {k m : ℕ} {u t : Term} (hu : u.noLooseBVar m = true)
    (ht : t.noLooseBVar (k + 1) = true) : (t.substBVar k u).noLooseBVar (k + m) = true := by
  induction t generalizing k with
  | bvar i _ =>
    simp only [noLooseBVar_bvar, decide_eq_true_eq] at ht; by_cases h : i = k
    · simp only [substBVar_bvar, h, ↓reduceIte]; rw [Nat.add_comm]
      exact noLooseBVar_liftBVar (Nat.zero_le m) hu
    · simp only [substBVar_bvar, h, ↓reduceIte, noLooseBVar_bvar, decide_eq_true_eq]; omega
  | lam _ _ ih => have h := ih (k := k + 1) ht; rwa [Nat.add_right_comm k 1 m] at h
  | _ => simp_all
lemma noLooseBVar_openTerm {k : ℕ} {u t : Term} (hu : u.noLooseBVar 0 = true) :
    t.noLooseBVar (k + 1) = true → (t.openTerm k u).noLooseBVar k = true := by
  rw [← substBVar_eq_openTerm hu]; simpa using noLooseBVar_substBVar hu
lemma substEnv_fvar_eq (t : Term) : t.substEnv fvar = t := by induction t <;> simp_all
lemma substEnv_single (x : ℕ) (τ : Ty) (u t : Term) :
    t.substEnv (fun y σ ↦ if x = y ∧ τ = σ then u else fvar y σ) = t.substTerm x τ u := by
  induction t <;> simp_all
lemma substEnv_congr {env₁ env₂ : ℕ → Ty → Term} {t : Term}
    (h : ∀ x τ, t.hasFVar x τ = true → env₁ x τ = env₂ x τ) :
    t.substEnv env₁ = t.substEnv env₂ := by induction t <;> simp_all
lemma substEnv_openTerm_fvar {k x : ℕ} {τ : Ty} {u : Term} {env : ℕ → Ty → Term}
    (henv : ∀ y σ, (env y σ).noLooseBVar 0 = true) {t : Term} (hx : t.hasFVar x τ = false) :
    (t.openTerm k (.fvar x τ)).substEnv (fun y σ ↦ if y = x ∧ σ = τ then u else env y σ) =
      (t.substEnv env).openTerm k u := by
  induction t generalizing k with
  | bvar i _ => by_cases h : i = k <;> simp [h]
  | fvar y σ =>
    simp only [hasFVar_fvar, decide_eq_false_iff_not] at hx
    have hne : ¬ (y = x ∧ σ = τ) := fun ⟨h1, h2⟩ ↦ hx ⟨h1.symm, h2.symm⟩
    simp only [openTerm_fvar, substEnv_fvar, hne, ↓reduceIte]
    exact (openTerm_of_noLooseBVar (noLooseBVar_mono (Nat.zero_le k) (env y σ) (henv y σ))).symm
  | _ => simp_all
lemma substEnv_openTerm {k : ℕ} {env : ℕ → Ty → Term} {s t : Term}
    (henv : ∀ x τ, (env x τ).noLooseBVar 0 = true) :
    (t.openTerm k s).substEnv env = (t.substEnv env).openTerm k (s.substEnv env) := by
  induction t generalizing k with
  | bvar i _ => by_cases h : i = k <;> simp [h]
  | fvar x τ =>
    simp only [openTerm_fvar, substEnv_fvar]
    exact (openTerm_of_noLooseBVar (noLooseBVar_mono (Nat.zero_le k) (env x τ) (henv x τ))).symm
  | _ => simp_all
lemma substEnv_liftBVar_comm {d c : ℕ} {env : ℕ → Ty → Term}
    (henv : ∀ x τ, (env x τ).noLooseBVar 0 = true) (t : Term) :
    (t.liftBVar d c).substEnv env = (t.substEnv env).liftBVar d c := by
  induction t generalizing c with
  | bvar i _ => by_cases h : c ≤ i <;> simp [h]
  | fvar x τ =>
    simp only [liftBVar_fvar, substEnv_fvar]
    exact (liftBVar_of_noLooseBVar (noLooseBVar_mono (Nat.zero_le c) (env x τ) (henv x τ))).symm
  | _ => simp_all
lemma substEnv_substBVar {k : ℕ} {env : ℕ → Ty → Term} {u t : Term}
    (henv : ∀ x τ, (env x τ).noLooseBVar 0 = true) :
    (t.substBVar k u).substEnv env = (t.substEnv env).substBVar k (u.substEnv env) := by
  induction t generalizing k with
  | fvar x τ =>
    simp only [substBVar_fvar, substEnv_fvar]
    exact (substBVar_of_noLooseBVar (noLooseBVar_mono (Nat.zero_le k) (env x τ) (henv x τ))).symm
  | bvar i _ => by_cases h : i = k <;> simp [h, substEnv_liftBVar_comm henv u]
  | _ => simp_all
lemma noLooseBVar_substEnv {k : ℕ} {env : ℕ → Ty → Term} {t : Term}
    (henv : ∀ x τ, (env x τ).noLooseBVar 0 = true) (ht : t.noLooseBVar k = true) :
    (t.substEnv env).noLooseBVar k = true := by
  induction t generalizing k <;> simp_all [noLooseBVar_mono (Nat.zero_le _)]
lemma typeOf_substEnv {env : ℕ → Ty → Term} (henv : ∀ x τ, (env x τ).typeOf = some τ) (t : Term) :
    (t.substEnv env).typeOf = t.typeOf := by induction t <;> simp_all
lemma typeOf_liftBVar (d c : ℕ) (t : Term) : (t.liftBVar d c).typeOf = t.typeOf := by
  induction t generalizing c with | bvar i _ => by_cases h : c ≤ i <;> simp [h] | _ => simp_all
lemma typeOf_substBVar {k : ℕ} {u : Term} {τ : Ty} {t : Term}
    (hu : u.typeOf = some τ) (hbv : t.bvarHasType k τ = true) :
    (t.substBVar k u).typeOf = t.typeOf := by
  induction t generalizing k with
  | bvar i _ =>
    simp only [bvarHasType_bvar, decide_eq_true_eq] at hbv; by_cases h : i = k
    · rcases hbv with hne | rfl; · exact absurd h hne
      simp [h, typeOf_liftBVar, hu]
    · simp [h]
  | pair _ _ ih1 ih2 | app _ _ ih1 ih2 =>
    simp only [bvarHasType_pair, bvarHasType_app, Bool.and_eq_true, substBVar_pair,
      substBVar_app, typeOf_pair, typeOf_app] at hbv ⊢
    rw [ih1 hbv.1, ih2 hbv.2]
  | lam _ _ ih => simp only [bvarHasType_lam, substBVar_lam, typeOf_lam] at hbv ⊢; rw [ih hbv]
  | _ => simp_all
private lemma openTerm_liftBVar_ge {k m c x : ℕ} {ρ : Ty} (hkm : k ≤ m) (u : Term) :
    (u.liftBVar k c).openTerm (m + c) (.fvar x ρ) =
      (u.openTerm ((m - k) + c) (.fvar x ρ)).liftBVar k c := by
  induction u generalizing c with
  | bvar j _ =>
    by_cases h : c ≤ j
    · have hiff : j + k = m + c ↔ j = (m - k) + c := by omega
      by_cases h2 : j = (m - k) + c <;> simp [h, hiff, h2]; · omega
    · have h1 : j ≠ m + c := by omega
      have h2 : j ≠ (m - k) + c := by omega
      simp [h, h1, h2]
  | lam _ _ ih =>
    simp only [liftBVar_lam, openTerm_lam, lam.injEq, true_and]
    have h := ih (c := c + 1); rwa [← Nat.add_assoc, ← Nat.add_assoc] at h
  | _ => simp_all
lemma openTerm_substBVar (k x : ℕ) (τ : Ty) (u t : Term) :
    (t.substBVar k u).openTerm k (.fvar x τ) = t.substBVar k (u.openTerm 0 (.fvar x τ)) := by
  induction t generalizing k with
  | bvar i _ =>
    by_cases h : i = k
    · subst h; simpa using openTerm_liftBVar_ge (Nat.le_refl i) u (c := 0)
    · simp [h]
  | _ => simp_all
lemma openTerm_substBVar_gt {k m x : ℕ} {ρ : Ty} {t : Term} (hkm : k < m)
    (hnl : t.noLooseBVar m = true) (u : Term) :
    (t.substBVar k u).openTerm m (.fvar x ρ) = t.substBVar k (u.openTerm (m - k) (.fvar x ρ)) := by
  induction t generalizing k m with
  | bvar i _ =>
    simp only [noLooseBVar_bvar, decide_eq_true_eq] at hnl; by_cases h : i = k
    · subst h; simpa using openTerm_liftBVar_ge (Nat.le_of_lt hkm) u (c := 0)
    · have hne : i ≠ m := by omega
      simp [h, hne]
  | lam _ _ ih =>
    simp only [substBVar_lam, openTerm_lam, lam.injEq, true_and]
    have h := ih (Nat.add_lt_add_right hkm 1) hnl; rwa [Nat.succ_sub_succ] at h
  | _ => simp_all

end Term

lemma bvarHasType_of_noLooseBVar {k m : ℕ} {σ : Ty} {t : Term} (hkm : k ≤ m)
    (ht : t.noLooseBVar k = true) : t.bvarHasType m σ = true := by
  induction t generalizing k m with
  | bvar _ _ =>
    simp only [Term.noLooseBVar_bvar, Term.bvarHasType_bvar, decide_eq_true_eq] at ht ⊢
    left; omega
  | lam _ _ ih => simp only [Term.bvarHasType_lam]; exact ih (Nat.add_le_add_right hkm 1) ht
  | pair _ _ ih1 ih2 | app _ _ ih1 ih2 =>
    simp only [Term.noLooseBVar_pair, Term.noLooseBVar_app, Term.bvarHasType_pair,
      Term.bvarHasType_app, Bool.and_eq_true] at ht ⊢
    exact ⟨ih1 hkm ht.1, ih2 hkm ht.2⟩
  | _ => simp_all

lemma bvarHasType_substEnv {k : ℕ} {σ : Ty} {env : ℕ → Ty → Term} {t : Term}
    (hnl : ∀ x τ, (env x τ).noLooseBVar 0 = true) (ht : t.bvarHasType k σ = true) :
    (t.substEnv env).bvarHasType k σ = true := by
  induction t generalizing k <;> simp_all [bvarHasType_of_noLooseBVar (Nat.zero_le _)]

/-! ### Well-Formed $\beta\iota$-Conversion -/

/-- Single-step well-typed, capture-avoiding $\beta\iota$-reduction on System T terms
(Remark 2.4). -/
inductive ValidBetaIotaStep : Term → Term → Prop
  | beta {τ : Ty} {body s : Term} (hs : s.typeOf = some τ) (hsnl : s.noLooseBVar 0 = true)
      (hbv : body.bvarHasType 0 τ = true) (hbody : body.noLooseBVar 1 = true) :
      ValidBetaIotaStep (.app (.lam τ body) s) (body.openTerm 0 s)
  | splitPair {ρ σ τ : Ty} {a b f : Term} (ha : a.typeOf = some ρ) (hb : b.typeOf = some σ)
      (hf : f.typeOf = some (.arrow ρ (.arrow σ τ))) :
      ValidBetaIotaStep (.app (.app (.split ρ σ τ) (.pair a b)) f) (.app (.app f a) b)
  | casesTrue {τ : Ty} {t s : Term} (ht : t.typeOf = some τ) (hs : s.typeOf = some τ) :
      ValidBetaIotaStep (.app (.app (.app (.cases τ) .tt) t) s) t
  | casesFalse {τ : Ty} {t s : Term} (ht : t.typeOf = some τ) (hs : s.typeOf = some τ) :
      ValidBetaIotaStep (.app (.app (.app (.cases τ) .ff) t) s) s
  | recNatZero {τ : Ty} {b s : Term} (hb : b.typeOf = some τ)
      (hs : s.typeOf = some (.arrow .nat (.arrow τ τ))) :
      ValidBetaIotaStep (.app (.app (.app (.recNat τ) .zero) b) s) b
  | recNatSucc {τ : Ty} {n b s : Term} (hn : n.typeOf = some .nat) (hb : b.typeOf = some τ)
      (hs : s.typeOf = some (.arrow .nat (.arrow τ τ))) :
      ValidBetaIotaStep (.app (.app (.app (.recNat τ) (.app .succ n)) b) s)
        (.app (.app s n) (.app (.app (.app (.recNat τ) n) b) s))
  | recListNil {ρ τ : Ty} {b s : Term} (hb : b.typeOf = some τ)
      (hs : s.typeOf = some (.arrow ρ (.arrow (.list ρ) (.arrow τ τ)))) :
      ValidBetaIotaStep (.app (.app (.app (.recList ρ τ) (.nil ρ)) b) s) b
  | recListCons {ρ τ : Ty} {x l b s : Term} (hx : x.typeOf = some ρ)
      (hl : l.typeOf = some (.list ρ)) (hb : b.typeOf = some τ)
      (hs : s.typeOf = some (.arrow ρ (.arrow (.list ρ) (.arrow τ τ)))) :
      ValidBetaIotaStep (.app (.app (.app (.recList ρ τ) (.app (.app (.cons ρ) x) l)) b) s)
        (.app (.app (.app s x) l) (.app (.app (.app (.recList ρ τ) l) b) s))
  | pairLeft {t t' s : Term} : ValidBetaIotaStep t t' → ValidBetaIotaStep (.pair t s) (.pair t' s)
  | pairRight {t s s' : Term} : ValidBetaIotaStep s s' → ValidBetaIotaStep (.pair t s) (.pair t s')
  | appLeft {t t' s : Term} : ValidBetaIotaStep t t' → ValidBetaIotaStep (.app t s) (.app t' s)
  | appRight {t s s' : Term} : ValidBetaIotaStep s s' → ValidBetaIotaStep (.app t s) (.app t s')
  | lamBody {τ : Ty} {body body' : Term} :
      ValidBetaIotaStep body body' → ValidBetaIotaStep (.lam τ body) (.lam τ body')

/-- Well-typed $\beta\iota$-conversion on System T terms (Remark 2.4). -/
abbrev ValidBetaIotaConv : Term → Term → Prop := Relation.EqvGen ValidBetaIotaStep

/-- Every well-typed $\beta\iota$-conversion is a syntactic `BetaIotaConv`. -/
theorem ValidBetaIotaConv.toBetaIotaConv {t s : Term} (h : ValidBetaIotaConv t s) :
    BetaIotaConv t s := by
  induction h with
  | rel _ _ hs => refine .rel _ _ ?_; induction hs <;> constructor <;> assumption
  | refl _ => exact .refl _ | symm _ _ _ ih => exact .symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Simultaneous free-variable substitution preserves well-typed $\beta\iota$-conversion. -/
theorem ValidBetaIotaConv.substEnv (env : ℕ → Ty → Term)
    (hty : ∀ x τ, (env x τ).typeOf = some τ) (hnl : ∀ x τ, (env x τ).noLooseBVar 0 = true)
    {t s : Term} (h : ValidBetaIotaConv t s) :
    ValidBetaIotaConv (t.substEnv env) (s.substEnv env) := by
  have ht' : ∀ {t : Term} {τ : Ty}, t.typeOf = some τ → (t.substEnv env).typeOf = some τ :=
    fun h ↦ by rw [Term.typeOf_substEnv hty, h]
  induction h with
  | refl _ => exact .refl _ | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  | rel _ _ hs =>
    refine .rel _ _ ?_
    induction hs with
    | beta hs hsnl hbv hbody =>
      simp only [Term.substEnv_app, Term.substEnv_lam]; rw [Term.substEnv_openTerm hnl]
      exact .beta (ht' hs) (Term.noLooseBVar_substEnv hnl hsnl)
        (bvarHasType_substEnv hnl hbv) (Term.noLooseBVar_substEnv hnl hbody)
    | splitPair ha hb hf => simpa using ValidBetaIotaStep.splitPair (ht' ha) (ht' hb) (ht' hf)
    | casesTrue ht hs => simpa using ValidBetaIotaStep.casesTrue (ht' ht) (ht' hs)
    | casesFalse ht hs => simpa using ValidBetaIotaStep.casesFalse (ht' ht) (ht' hs)
    | recNatZero hb hs => simpa using ValidBetaIotaStep.recNatZero (ht' hb) (ht' hs)
    | recNatSucc hn hb hs => simpa using ValidBetaIotaStep.recNatSucc (ht' hn) (ht' hb) (ht' hs)
    | recListNil hb hs => simpa using ValidBetaIotaStep.recListNil (ht' hb) (ht' hs)
    | recListCons hx hl hb hs =>
      simpa using ValidBetaIotaStep.recListCons (ht' hx) (ht' hl) (ht' hb) (ht' hs)
    | pairLeft _ ih => simpa using ValidBetaIotaStep.pairLeft ih
    | pairRight _ ih => simpa using ValidBetaIotaStep.pairRight ih
    | appLeft _ ih => simpa using ValidBetaIotaStep.appLeft ih
    | appRight _ ih => simpa using ValidBetaIotaStep.appRight ih
    | lamBody _ ih => simpa using ValidBetaIotaStep.lamBody ih

/-! ### Locally-Nameless Operations on Formulas -/

namespace Formula

/-- Checks whether every occurrence of bound variable index `k` inside `A` carries type `τ`. -/
def bvarHasType (k : ℕ) (τ : Ty) : Formula → Bool
  | bot => true | atom t => t.bvarHasType k τ
  | imp A B | and A B | or A B => A.bvarHasType k τ && B.bvarHasType k τ
  | all _ A | ex _ A => A.bvarHasType (k + 1) τ

@[simp] lemma bvarHasType_bot (k τ) : bot.bvarHasType k τ = true := by simp [bvarHasType]
@[simp] lemma bvarHasType_atom (k τ t) : (atom t).bvarHasType k τ = t.bvarHasType k τ := by
  simp [bvarHasType]
@[simp] lemma bvarHasType_imp {k τ A B} :
    (imp A B).bvarHasType k τ = (A.bvarHasType k τ && B.bvarHasType k τ) := by simp [bvarHasType]
@[simp] lemma bvarHasType_and {k τ A B} :
    (and A B).bvarHasType k τ = (A.bvarHasType k τ && B.bvarHasType k τ) := by simp [bvarHasType]
@[simp] lemma bvarHasType_all (k τ σ A) : (all σ A).bvarHasType k τ = A.bvarHasType (k + 1) τ := by
  simp [bvarHasType]
@[simp] lemma bvarHasType_or {k τ A B} :
    (or A B).bvarHasType k τ = (A.bvarHasType k τ && B.bvarHasType k τ) := by simp [bvarHasType]
@[simp] lemma bvarHasType_ex (k τ σ A) : (ex σ A).bvarHasType k τ = A.bvarHasType (k + 1) τ := by
  simp [bvarHasType]

/-- Checks whether free variable `(x, τ)` occurs in formula `A`. -/
def hasFVar (x : ℕ) (τ : Ty) : Formula → Bool
  | bot => false | atom t => t.hasFVar x τ
  | imp A B | and A B | or A B => A.hasFVar x τ || B.hasFVar x τ
  | all _ A | ex _ A => A.hasFVar x τ

@[simp] lemma hasFVar_bot (x τ) : bot.hasFVar x τ = false := by simp [hasFVar]
@[simp] lemma hasFVar_atom (x τ t) : (atom t).hasFVar x τ = t.hasFVar x τ := by simp [hasFVar]
@[simp] lemma hasFVar_imp {x τ A B} :
    (imp A B).hasFVar x τ = (A.hasFVar x τ || B.hasFVar x τ) := by simp [hasFVar]
@[simp] lemma hasFVar_and {x τ A B} :
    (and A B).hasFVar x τ = (A.hasFVar x τ || B.hasFVar x τ) := by simp [hasFVar]
@[simp] lemma hasFVar_all (x τ σ A) : (all σ A).hasFVar x τ = A.hasFVar x τ := by simp [hasFVar]
@[simp] lemma hasFVar_or {x τ A B} :
    (or A B).hasFVar x τ = (A.hasFVar x τ || B.hasFVar x τ) := by simp [hasFVar]
@[simp] lemma hasFVar_ex (x τ σ A) : (ex σ A).hasFVar x τ = A.hasFVar x τ := by simp [hasFVar]

/-- Checks that `A` has no loose de Bruijn indices `≥ k`. -/
def noLooseBVar (k : ℕ) : Formula → Bool
  | bot => true | atom t => t.noLooseBVar k
  | imp A B | and A B | or A B => A.noLooseBVar k && B.noLooseBVar k
  | all _ A | ex _ A => A.noLooseBVar (k + 1)

@[simp] lemma noLooseBVar_bot (k) : bot.noLooseBVar k = true := by simp [noLooseBVar]
@[simp] lemma noLooseBVar_atom (k t) : (atom t).noLooseBVar k = t.noLooseBVar k := by
  simp [noLooseBVar]
@[simp] lemma noLooseBVar_imp {k A B} :
    (imp A B).noLooseBVar k = (A.noLooseBVar k && B.noLooseBVar k) := by simp [noLooseBVar]
@[simp] lemma noLooseBVar_and {k A B} :
    (and A B).noLooseBVar k = (A.noLooseBVar k && B.noLooseBVar k) := by simp [noLooseBVar]
@[simp] lemma noLooseBVar_all (k τ A) : (all τ A).noLooseBVar k = A.noLooseBVar (k + 1) := by
  simp [noLooseBVar]
@[simp] lemma noLooseBVar_or {k A B} :
    (or A B).noLooseBVar k = (A.noLooseBVar k && B.noLooseBVar k) := by simp [noLooseBVar]
@[simp] lemma noLooseBVar_ex (k τ A) : (ex τ A).noLooseBVar k = A.noLooseBVar (k + 1) := by
  simp [noLooseBVar]

/-- Capture-avoiding substitution of de Bruijn index `k` by `u` (lifting `u` by `k`). -/
def substBVar (k : ℕ) (u : Term) : Formula → Formula
  | bot => bot | atom t => atom (t.substBVar k u)
  | imp A B => imp (A.substBVar k u) (B.substBVar k u)
  | and A B => and (A.substBVar k u) (B.substBVar k u)
  | all τ A => all τ (A.substBVar (k + 1) u)
  | or A B => or (A.substBVar k u) (B.substBVar k u)
  | ex τ A => ex τ (A.substBVar (k + 1) u)

@[simp] lemma substBVar_bot (k u) : bot.substBVar k u = bot := by simp [substBVar]
@[simp] lemma substBVar_atom (k u t) : (atom t).substBVar k u = atom (t.substBVar k u) := by
  simp [substBVar]
@[simp] lemma substBVar_imp {k u A B} :
    (imp A B).substBVar k u = imp (A.substBVar k u) (B.substBVar k u) := by simp [substBVar]
@[simp] lemma substBVar_and {k u A B} :
    (and A B).substBVar k u = and (A.substBVar k u) (B.substBVar k u) := by simp [substBVar]
@[simp] lemma substBVar_all {k u τ A} :
    (all τ A).substBVar k u = all τ (A.substBVar (k + 1) u) := by simp [substBVar]
@[simp] lemma substBVar_or {k u A B} :
    (or A B).substBVar k u = or (A.substBVar k u) (B.substBVar k u) := by simp [substBVar]
@[simp] lemma substBVar_ex {k u τ A} :
    (ex τ A).substBVar k u = ex τ (A.substBVar (k + 1) u) := by simp [substBVar]

/-- Strict upper bound on free-variable indices occurring in `A`. -/
def maxFVar : Formula → ℕ
  | bot => 0 | atom t => t.maxFVar
  | imp A B | and A B | or A B => max A.maxFVar B.maxFVar
  | all _ A | ex _ A => A.maxFVar

@[simp] lemma maxFVar_bot : bot.maxFVar = 0 := by simp [maxFVar]
@[simp] lemma maxFVar_atom (t) : (atom t).maxFVar = t.maxFVar := by simp [maxFVar]
@[simp] lemma maxFVar_imp (A B) : (imp A B).maxFVar = max A.maxFVar B.maxFVar := by simp [maxFVar]
@[simp] lemma maxFVar_and (A B) : (and A B).maxFVar = max A.maxFVar B.maxFVar := by simp [maxFVar]
@[simp] lemma maxFVar_all (τ A) : (all τ A).maxFVar = A.maxFVar := by simp [maxFVar]
@[simp] lemma maxFVar_or (A B) : (or A B).maxFVar = max A.maxFVar B.maxFVar := by simp [maxFVar]
@[simp] lemma maxFVar_ex (τ A) : (ex τ A).maxFVar = A.maxFVar := by simp [maxFVar]

/-- Checks that every bound variable introduced by a quantifier has its declared type. -/
def WellTyped : Formula → Bool
  | bot | atom _ => true | imp A B | and A B | or A B => A.WellTyped && B.WellTyped
  | all σ A | ex σ A => A.bvarHasType 0 σ && A.WellTyped

@[simp] lemma wellTyped_bot : bot.WellTyped = true := by simp [WellTyped]
@[simp] lemma wellTyped_atom (t) : (atom t).WellTyped = true := by simp [WellTyped]
@[simp] lemma wellTyped_imp (A B) : (imp A B).WellTyped = (A.WellTyped && B.WellTyped) := by
  simp [WellTyped]
@[simp] lemma wellTyped_and (A B) : (and A B).WellTyped = (A.WellTyped && B.WellTyped) := by
  simp [WellTyped]
@[simp] lemma wellTyped_all (σ A) : (all σ A).WellTyped = (A.bvarHasType 0 σ && A.WellTyped) := by
  simp [WellTyped]
@[simp] lemma wellTyped_or (A B) : (or A B).WellTyped = (A.WellTyped && B.WellTyped) := by
  simp [WellTyped]
@[simp] lemma wellTyped_ex (σ A) : (ex σ A).WellTyped = (A.bvarHasType 0 σ && A.WellTyped) := by
  simp [WellTyped]
@[simp] lemma wellTyped_top : top.WellTyped = true := by simp [top_def]
@[simp] lemma wellTyped_falsehood : falsehood.WellTyped = true := by simp [falsehood_def]
@[simp] lemma wellTyped_neg (A) : (neg A).WellTyped = A.WellTyped := by simp [neg_def]

lemma hasFVar_of_maxFVar_le {A : Formula} {x : ℕ} {τ : Ty} (h : A.maxFVar ≤ x) :
    A.hasFVar x τ = false := by
  induction A <;> simp_all [Term.hasFVar_of_maxFVar_le, Nat.max_le]
lemma noLooseBVar_mono {k m : ℕ} (hkm : k ≤ m) (A : Formula) :
    A.noLooseBVar k = true → A.noLooseBVar m = true := by
  induction A generalizing k m with
  | atom _ => exact Term.noLooseBVar_mono hkm _
  | all _ _ ih | ex _ _ ih => exact ih (Nat.add_le_add_right hkm 1)
  | imp _ _ ih1 ih2 | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    intro h1
    simp only [noLooseBVar_imp, noLooseBVar_and, noLooseBVar_or, Bool.and_eq_true] at h1 ⊢
    exact ⟨ih1 hkm h1.1, ih2 hkm h1.2⟩
  | _ => simp_all
lemma openFormula_of_noLooseBVar {k : ℕ} {u : Term} {A : Formula} :
    A.noLooseBVar k = true → A.openFormula k u = A := by
  induction A generalizing k <;> simp_all [Term.openTerm_of_noLooseBVar]
lemma substBVar_of_noLooseBVar {k : ℕ} {u : Term} {A : Formula} :
    A.noLooseBVar k = true → A.substBVar k u = A := by
  induction A generalizing k <;> simp_all [Term.substBVar_of_noLooseBVar]
lemma substEnv_fvar_eq (A : Formula) : A.substEnv Term.fvar = A := by
  induction A <;> simp_all [Term.substEnv_fvar_eq]
lemma substEnv_single (x : ℕ) (τ : Ty) (u : Term) (A : Formula) :
    A.substEnv (fun y σ ↦ if x = y ∧ τ = σ then u else .fvar y σ) = A.substFormula x τ u := by
  induction A <;> simp_all [Term.substEnv_single]
lemma substEnv_congr {env₁ env₂ : ℕ → Ty → Term} {A : Formula}
    (h : ∀ x τ, A.hasFVar x τ = true → env₁ x τ = env₂ x τ) :
    A.substEnv env₁ = A.substEnv env₂ := by
  induction A with
  | atom _ => simp only [substEnv_atom]; exact congrArg Formula.atom (Term.substEnv_congr h)
  | _ => simp_all
lemma substEnv_openFormula_fvar {k x : ℕ} {τ : Ty} {u : Term} {env : ℕ → Ty → Term}
    (henv : ∀ y σ, (env y σ).noLooseBVar 0 = true) {A : Formula} (hx : A.hasFVar x τ = false) :
    (A.openFormula k (.fvar x τ)).substEnv (fun y σ ↦ if y = x ∧ σ = τ then u else env y σ) =
      (A.substEnv env).openFormula k u := by
  induction A generalizing k <;> simp_all [Term.substEnv_openTerm_fvar henv]
lemma substEnv_openFormula {k : ℕ} {env : ℕ → Ty → Term} {s : Term} {A : Formula}
    (henv : ∀ x τ, (env x τ).noLooseBVar 0 = true) :
    (A.openFormula k s).substEnv env = (A.substEnv env).openFormula k (s.substEnv env) := by
  induction A generalizing k <;> simp_all [Term.substEnv_openTerm henv]
lemma substEnv_substBVar {k : ℕ} {env : ℕ → Ty → Term} {s : Term} {A : Formula}
    (henv : ∀ x τ, (env x τ).noLooseBVar 0 = true) :
    (A.substBVar k s).substEnv env = (A.substEnv env).substBVar k (s.substEnv env) := by
  induction A generalizing k <;> simp_all [Term.substEnv_substBVar henv]
lemma substBot_of_isMAForm_hasFVar {x : ℕ} {τ : Ty} {S A : Formula}
    (hA : A.hasFVar x τ = false) (hS : S.hasFVar x τ = false) :
    (A.substBot S).hasFVar x τ = false := by induction A <;> simp_all
lemma bvarHasType_substBot {k : ℕ} {τ : Ty} {S A : Formula}
    (hS : ∀ m, S.bvarHasType m τ = true) (hA : A.bvarHasType k τ = true) :
    (A.substBot S).bvarHasType k τ = true := by induction A generalizing k <;> simp_all
lemma openFormula_substBot_of_noLooseBVar {k : ℕ} {u : Term} {S : Formula}
    (hS : S.noLooseBVar 0 = true) (A : Formula) :
    (A.openFormula k u).substBot S = (A.substBot S).openFormula k u := by
  induction A generalizing k with
  | bot =>
    simp only [openFormula_bot, substBot_bot]
    exact (openFormula_of_noLooseBVar (noLooseBVar_mono (Nat.zero_le k) S hS)).symm
  | _ => simp_all
lemma substBVar_substBot (k : ℕ) (u : Term) {S : Formula}
    (hS : S.noLooseBVar 0 = true) (A : Formula) :
    (A.substBVar k u).substBot S = (A.substBot S).substBVar k u := by
  induction A generalizing k with
  | bot =>
    simp only [substBVar_bot, substBot_bot]
    exact (substBVar_of_noLooseBVar (noLooseBVar_mono (Nat.zero_le k) S hS)).symm
  | _ => simp_all
lemma openFormula_substBVar (k x : ℕ) (τ : Ty) (u : Term) (A : Formula) :
    (A.substBVar k u).openFormula k (.fvar x τ) = A.substBVar k (u.openTerm 0 (.fvar x τ)) := by
  induction A generalizing k <;> simp_all [Term.openTerm_substBVar]
lemma substBVar_eq_openFormula {k : ℕ} {s : Term} (hs : s.noLooseBVar 0 = true) (B : Formula) :
    B.substBVar k s = B.openFormula k s := by
  induction B generalizing k <;> simp_all [Term.substBVar_eq_openTerm hs]
lemma openFormula_substBVar_gt {k m x : ℕ} {ρ : Ty} {A : Formula} (hkm : k < m)
    (hnl : A.noLooseBVar m = true) (u : Term) :
    (A.substBVar k u).openFormula m (.fvar x ρ) =
      A.substBVar k (u.openTerm (m - k) (.fvar x ρ)) := by
  induction A generalizing k m with
  | atom _ => simp [Term.openTerm_substBVar_gt hkm hnl]
  | all _ _ ih | ex _ _ ih =>
    simp only [substBVar_all, substBVar_ex, openFormula_all, openFormula_ex, all.injEq, ex.injEq,
      true_and]
    have h := ih (Nat.add_lt_add_right hkm 1) hnl; rwa [Nat.succ_sub_succ] at h
  | _ => simp_all
lemma substBVar_gg (k : ℕ) {u : Term} (hu : u ≠ .ff) (A : Formula) :
    (A.substBVar k u).gg = A.gg.substBVar k u := by
  induction A generalizing k with
  | atom t =>
    by_cases ht : t = .ff; · subst ht; simp [falsehood_def]
    · rw [gg_atom_of_ne_ff ht]
      have hne : t.substBVar k u ≠ .ff := by
        cases t with
        | ff => exact absurd rfl ht
        | bvar i _ => simp only [Term.substBVar_bvar]; split; · cases u <;> simp_all
                      · simp
        | _ => simp
      rw [substBVar_atom, gg_atom_of_ne_ff hne]; simp [neg_def, falsehood_def]
  | or _ _ ihA ihB => simp [weakOr_def, neg_def, falsehood_def, ihA, ihB]
  | ex _ _ ih => simp [weakEx_def, neg_def, falsehood_def, ih]
  | _ => simp_all
lemma openFormula_fvar_gg (k x : ℕ) (τ : Ty) (A : Formula) :
    (A.openFormula k (.fvar x τ)).gg = A.gg.openFormula k (.fvar x τ) := by
  rw [← substBVar_eq_openFormula (by simp), substBVar_gg k (by simp),
    substBVar_eq_openFormula (by simp)]
lemma hasFVar_gg (x : ℕ) (τ : Ty) (A : Formula) : A.gg.hasFVar x τ = A.hasFVar x τ := by
  induction A with
  | atom t =>
    by_cases ht : t = .ff; · subst ht; simp [falsehood_def]
    · rw [gg_atom_of_ne_ff ht]; simp [neg_def, falsehood_def]
  | or _ _ ihA ihB => simp [weakOr_def, neg_def, falsehood_def, ihA, ihB]
  | ex _ _ ih => simp [weakEx_def, neg_def, falsehood_def, ih]
  | _ => simp_all
lemma openFormula_neg (k : ℕ) (u : Term) (A : Formula) :
    (neg A).openFormula k u = neg (A.openFormula k u) := by
  simp [neg_def, falsehood_def]

lemma bvarHasType_gg {k : ℕ} {τ : Ty} {A : Formula} :
    A.bvarHasType k τ = true → A.gg.bvarHasType k τ = true := by
  induction A generalizing k with
  | atom t =>
    intro h; by_cases ht : t = .ff; · subst ht; simp [falsehood_def]
    · rw [gg_atom_of_ne_ff ht]; simpa [neg_def, falsehood_def] using h
  | or _ _ ihA ihB =>
    intro h; simp only [bvarHasType_or, Bool.and_eq_true] at h
    simp [weakOr_def, neg_def, falsehood_def, ihA h.1, ihB h.2]
  | ex _ _ ih => intro h; simp [weakEx_def, neg_def, falsehood_def, ih h]
  | _ => simp_all

end Formula

lemma bvarHasType_substEnv_formula {k : ℕ} {σ : Ty} {env : ℕ → Ty → Term} {A : Formula}
    (henv : ∀ x τ, (env x τ).noLooseBVar 0 = true) (hA : A.bvarHasType k σ = true) :
    (A.substEnv env).bvarHasType k σ = true := by
  induction A generalizing k <;> simp_all [bvarHasType_substEnv henv]
lemma noLooseBVar_substBVar {k m : ℕ} {u : Term} {A : Formula}
    (hu : u.noLooseBVar m = true) (hA : A.noLooseBVar (k + 1) = true) :
    (A.substBVar k u).noLooseBVar (k + m) = true := by
  induction A generalizing k with
  | atom _ => exact Term.noLooseBVar_substBVar hu hA
  | all _ _ ih | ex _ _ ih => have h := ih (k := k + 1) hA; rwa [Nat.add_right_comm k 1 m] at h
  | _ => simp_all
lemma noLooseBVar_openFormula {k : ℕ} {u : Term} {A : Formula}
    (hu : u.noLooseBVar 0 = true) (hA : A.noLooseBVar (k + 1) = true) :
    (A.openFormula k u).noLooseBVar k = true := by
  rw [← Formula.substBVar_eq_openFormula hu]; simpa using noLooseBVar_substBVar hu hA
lemma formula_bvarHasType_of_noLooseBVar {k m : ℕ} {σ : Ty} {A : Formula}
    (hkm : k ≤ m) (hA : A.noLooseBVar k = true) : A.bvarHasType m σ = true := by
  induction A generalizing k m with
  | atom _ => exact bvarHasType_of_noLooseBVar hkm hA
  | all _ _ ih | ex _ _ ih => exact ih (Nat.add_le_add_right hkm 1) hA
  | imp _ _ ih1 ih2 | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp only [Formula.noLooseBVar_imp, Formula.noLooseBVar_and, Formula.noLooseBVar_or,
      Formula.bvarHasType_imp, Formula.bvarHasType_and, Formula.bvarHasType_or,
      Bool.and_eq_true] at hA ⊢
    exact ⟨ih1 hkm hA.1, ih2 hkm hA.2⟩
  | _ => simp_all
private lemma term_bvarHasType_liftBVar_ge {k m c : ℕ} {σ : Ty} (hmk : m < k) (u : Term) :
    (u.liftBVar k c).bvarHasType (m + c) σ = true := by
  induction u generalizing c with
  | bvar i _ =>
    by_cases h : c ≤ i <;>
      simp only [Term.liftBVar_bvar, h, ↓reduceIte, Term.bvarHasType_bvar, decide_eq_true_eq] <;>
      omega
  | lam _ _ ih =>
    have h' := ih (c := c + 1); simp only [Term.liftBVar_lam, Term.bvarHasType_lam]
    rwa [← Nat.add_assoc] at h'
  | _ => simp_all
private lemma term_bvarHasType_liftBVar_shift {d c n : ℕ} {σ : Ty} (hcn : c ≤ n) (u : Term) :
    (u.liftBVar d c).bvarHasType (n + d) σ = u.bvarHasType n σ := by
  induction u generalizing c n with
  | bvar i _ =>
    by_cases h : c ≤ i <;>
      simp only [Term.liftBVar_bvar, h, ↓reduceIte, Term.bvarHasType_bvar, decide_eq_decide] <;>
      exact ⟨by rintro (h1 | rfl); left; omega; right; rfl,
        by rintro (h1 | rfl); left; omega; right; rfl⟩
  | lam _ _ ih =>
    have h1 := ih (Nat.add_le_add_right hcn 1)
    simp only [Term.liftBVar_lam, Term.bvarHasType_lam]; rwa [Nat.add_right_comm n 1 d] at h1
  | _ => simp_all
private lemma bvarHasType_substBVar_of_lt {k m : ℕ} {u : Term} {σ : Ty} (hmk : m < k)
    (A : Formula) : (A.substBVar k u).bvarHasType m σ = A.bvarHasType m σ := by
  suffices ht : ∀ {k m} (t : Term), m < k → (t.substBVar k u).bvarHasType m σ = t.bvarHasType m σ by
    induction A generalizing k m <;> simp_all
  intro k m t hmk; induction t generalizing k m with
  | bvar i _ =>
    by_cases h : i = k
    · subst i; have h0 := term_bvarHasType_liftBVar_ge (c := 0) (σ := σ) hmk u
      simp only [Nat.add_zero] at h0; simp only [Term.substBVar_bvar, ↓reduceIte,
        Term.bvarHasType_bvar, h0]; symm; exact decide_eq_true (.inl (by omega))
    · simp [h]
  | lam _ _ ih =>
    simp only [Term.substBVar_lam, Term.bvarHasType_lam]; exact ih (Nat.add_lt_add_right hmk 1)
  | _ => simp_all
private lemma wellTyped_substBVar (k : ℕ) (u : Term) {A : Formula}
    (hA : A.WellTyped = true) : (A.substBVar k u).WellTyped = true := by
  induction A generalizing k with
  | all _ A ih | ex _ A ih =>
    simp only [Formula.substBVar_all, Formula.substBVar_ex, Formula.wellTyped_all,
      Formula.wellTyped_ex, Bool.and_eq_true] at hA ⊢
    exact ⟨by simpa [bvarHasType_substBVar_of_lt (Nat.zero_lt_succ k) A] using hA.1,
      ih (k + 1) hA.2⟩
  | _ => simp_all
lemma wellTyped_substBVar0 {u : Term} {A : Formula}
    (hA : A.WellTyped = true) : (A.substBVar 0 u).WellTyped = true := wellTyped_substBVar 0 u hA
lemma wellTyped_openFormula {k : ℕ} {u : Term} {A : Formula}
    (hu : u.noLooseBVar 0 = true) (hA : A.WellTyped = true) :
    (A.openFormula k u).WellTyped = true := by
  rw [← Formula.substBVar_eq_openFormula hu]; exact wellTyped_substBVar k u hA
private lemma bvarHasType_substBVar_aux {k m : ℕ} {u : Term} {σ : Ty} {A : Formula}
    (hu : u.bvarHasType m σ = true)
    (hA : A.bvarHasType (k + m) σ = true ∨ A.noLooseBVar (k + 1) = true) :
    (A.substBVar k u).bvarHasType (k + m) σ = true := by
  suffices ht : ∀ (k : ℕ) (t : Term),
      t.bvarHasType (k + m) σ = true ∨ t.noLooseBVar (k + 1) = true →
      (t.substBVar k u).bvarHasType (k + m) σ = true by
    induction A generalizing k with
    | atom _ => exact ht k _ hA
    | all _ _ ih | ex _ _ ih =>
      have h1 := ih (k := k + 1) (hA.imp (fun h ↦ by rwa [Nat.succ_add]) id)
      simp only [Formula.substBVar_all, Formula.substBVar_ex, Formula.bvarHasType_all,
        Formula.bvarHasType_ex]; rwa [Nat.succ_add] at h1
    | _ => rcases hA with h | h <;> simp_all
  intro k t hA; induction t generalizing k with
  | bvar i _ =>
    by_cases h : i = k
    · subst i; simp only [Term.substBVar_bvar, ↓reduceIte]
      rw [Nat.add_comm k m, term_bvarHasType_liftBVar_shift (Nat.zero_le m) u, hu]
    · simp only [Term.substBVar_bvar, h, ↓reduceIte]; rcases hA with h1 | h1; · exact h1
      simp only [Term.noLooseBVar_bvar, Term.bvarHasType_bvar, decide_eq_true_eq] at h1 ⊢
      left; omega
  | lam _ _ ih =>
    have h1 := ih (k + 1) (hA.imp (fun h ↦ by
      simp only [Term.bvarHasType_lam] at h; rwa [Nat.succ_add]) id)
    simp only [Term.substBVar_lam, Term.bvarHasType_lam]; rwa [Nat.succ_add] at h1
  | _ => rcases hA with h | h <;> simp_all
lemma bvarHasType_substBVar0 {u : Term} {σ : Ty} {A : Formula}
    (hu : u.bvarHasType 0 σ = true) (hA : A.bvarHasType 0 σ = true) :
    (A.substBVar 0 u).bvarHasType 0 σ = true := by
  simpa using bvarHasType_substBVar_aux (k := 0) (m := 0) hu (.inl hA)
lemma bvarHasType_substBVar0_of_noLooseBVar1 {m : ℕ} {u : Term} {σ : Ty} {A : Formula}
    (hu : u.bvarHasType m σ = true) (hnl : A.noLooseBVar 1 = true) :
    (A.substBVar 0 u).bvarHasType m σ = true := by
  simpa using bvarHasType_substBVar_aux (k := 0) (m := m) hu (.inr hnl)

/-! ### Formula Language Preservation and Fresh Variables -/

namespace System

private lemma hasFormula_bvar_map {sys : System} {τ : Ty}
    (ft : ℕ → Term → Term) (ff : ℕ → Formula → Formula)
    (hbot : ∀ k, ff k .bot = .bot) (hatom : ∀ k t, ff k (.atom t) = .atom (ft k t))
    (himp : ∀ k A B, ff k (.imp A B) = .imp (ff k A) (ff k B))
    (hand : ∀ k A B, ff k (.and A B) = .and (ff k A) (ff k B))
    (hor : ∀ k A B, ff k (.or A B) = .or (ff k A) (ff k B))
    (hall : ∀ k σ A, ff k (.all σ A) = .all σ (ff (k + 1) A))
    (hex : ∀ k σ A, ff k (.ex σ A) = .ex σ (ff (k + 1) A))
    (ht : ∀ k t, t.bvarHasType k τ = true → t.typeOf = some .bool →
      (ft k t).typeOf = some .bool)
    {k : ℕ} {A : Formula} (hbv : A.bvarHasType k τ = true) (hA : sys.HasFormula A = true) :
    sys.HasFormula (ff k A) = true := by
  induction A generalizing k with
  | bot => rwa [hbot]
  | atom t =>
    rw [hatom]; cases sys <;> simp only [hasFormula_NA, hasFormula_MA, hasFormula_HA,
      hasFormula_PA, Formula.isNAForm_atom, Formula.isMAForm_atom, Formula.isHAForm_atom,
      decide_eq_true_eq] at hA ⊢ <;> exact ht k t hbv hA
  | imp _ _ ihA ihB | and _ _ ihA ihB | or _ _ ihA ihB =>
    (first | rw [himp] | rw [hand] | rw [hor]); cases sys <;> simp_all [Bool.and_eq_true]
  | all _ _ ih | ex _ _ ih =>
    (first | rw [hall] | rw [hex]); cases sys <;> simp_all

lemma hasFormula_openFormula {sys : System} {k : ℕ} {u : Term} {τ : Ty} {A : Formula}
    (hu : u.typeOf = some τ) (hbv : A.bvarHasType k τ = true) (hA : sys.HasFormula A = true) :
    sys.HasFormula (A.openFormula k u) = true :=
  hasFormula_bvar_map (fun k t ↦ t.openTerm k u) (fun k A ↦ A.openFormula k u)
    (fun _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ t hbv h ↦ by rw [Term.typeOf_openTerm hu hbv, h]) hbv hA

lemma hasFormula_substBVar {sys : System} {k : ℕ} {u : Term} {τ : Ty} {A : Formula}
    (hu : u.typeOf = some τ) (hbv : A.bvarHasType k τ = true) (hA : sys.HasFormula A = true) :
    sys.HasFormula (A.substBVar k u) = true :=
  hasFormula_bvar_map (fun k t ↦ t.substBVar k u) (fun k A ↦ A.substBVar k u)
    (fun _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ t hbv h ↦ by rw [Term.typeOf_substBVar hu hbv, h]) hbv hA

lemma hasFormula_substFormula {sys : System} {x : ℕ} {τ : Ty} {u : Term}
    (hu : u.typeOf = some τ) {A : Formula} (hA : sys.HasFormula A = true) :
    sys.HasFormula (A.substFormula x τ u) = true := by
  cases sys <;> simp_all [Formula.isNAForm_substFormula, Formula.isMAForm_substFormula,
    Formula.isHAForm_substFormula]

lemma hasFormula_substEnv {sys : System} {env : ℕ → Ty → Term}
    (henv : ∀ x τ, (env x τ).typeOf = some τ) {A : Formula} (hA : sys.HasFormula A = true) :
    sys.HasFormula (A.substEnv env) = true := by
  induction A with
  | bot => simp_all
  | atom t =>
    cases sys <;> simp only [hasFormula_NA, hasFormula_MA, hasFormula_HA, hasFormula_PA,
      Formula.isNAForm_atom, Formula.isMAForm_atom, Formula.isHAForm_atom, Formula.substEnv_atom,
      decide_eq_true_eq] at hA ⊢ <;> rw [Term.typeOf_substEnv henv, hA]
  | imp _ _ ihA ihB | and _ _ ihA ihB | or _ _ ihA ihB =>
    cases sys <;> simp_all [Bool.and_eq_true]
  | all _ _ ih | ex _ _ ih => cases sys <;> simp_all

lemma hasFormula_substBot {sys : System} {S A : Formula}
    (hS : sys.HasFormula S = true) (hA : A.isMAForm = true) :
    sys.HasFormula (A.substBot S) = true := by
  cases sys <;> simp_all [Formula.isNAForm_substBot, Formula.isMAForm_substBot,
    Formula.isHAForm_substBot]

end System

lemma hasFormula_imp_iff {sys : System} {A B : Formula} :
    sys.HasFormula (.imp A B) = true ↔ sys.HasFormula A = true ∧ sys.HasFormula B = true := by
  cases sys <;> simp
lemma hasFormula_and_iff {sys : System} {A B : Formula} :
    sys.HasFormula (.and A B) = true ↔ sys.HasFormula A = true ∧ sys.HasFormula B = true := by
  cases sys <;> simp
lemma hasFormula_all_iff {sys : System} {τ : Ty} {A : Formula} :
    sys.HasFormula (.all τ A) = true ↔ sys.HasFormula A = true := by cases sys <;> simp

/-- Strict upper bound on free-variable indices occurring in context `Γ`. -/
def freshVar (Γ : List Formula) : ℕ := Γ.foldr (fun B acc ↦ max B.maxFVar acc) 0

@[simp] lemma freshVar_nil : freshVar [] = 0 := by simp [freshVar]
@[simp] lemma freshVar_cons (B : Formula) (Γ : List Formula) :
    freshVar (B :: Γ) = max B.maxFVar (freshVar Γ) := by simp [freshVar]

lemma maxFVar_le_freshVar {Γ : List Formula} {B : Formula} (hB : B ∈ Γ) :
    B.maxFVar ≤ freshVar Γ := by
  induction Γ with
  | nil => cases hB
  | cons _ _ ih =>
    simp only [freshVar_cons]; rcases List.mem_cons.mp hB with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

lemma freshVar_spec {Γ : List Formula} {B : Formula} (hB : B ∈ Γ) (τ : Ty) :
    B.hasFVar (freshVar Γ) τ = false := Formula.hasFVar_of_maxFVar_le (maxFVar_le_freshVar hB)

end Papers.arxiv_2605_20452
