module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Korda, "Lyapunov stability of
   polynomial vector fields is undecidable", arXiv:2609.22058 (v2),
   https://arxiv.org/abs/2609.22058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2609_22058.FormulaSmooth
public import Papers.arxiv_2609_22058.SymbolicPoly

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Symbolic Radical Extraction, Rational System `G`, and First Integrals

Formalization of the radical-extraction compiler, rational auxiliary ODE `G` (`\eqref{eq:G}`),
first integrals lemma (`\label{lem:integrals}`), and polynomial numerator representation `numW`
from Section 5 (`\label{sec:roots}`) of Milan Korda, *"Lyapunov stability of polynomial vector
fields is undecidable"* (`arXiv:2609.22058v2`), under standard Lean axioms.

## Main declarations

* **Symbolic radical compiler**: `liftBase`, `compileFormulaAux`, `compileFormulaList`, `RadSystem`.
* **Rational ODE system `G`**: `RadSystem.joinXY`, `RadSystem.projX`, `RadSystem.projW`,
  `RadSystem.DPoly`, `RadSystem.xiStar`, `RadSystem.subSq`, `RadSystem.scriptD`,
  `RadSystem.tildeNumF`, `RadSystem.tildeNumO`, `RadSystem.defectR`, `RadSystem.defectVec`,
  `RadSystem.tildeF`, `RadSystem.tildeO`, `RadSystem.ratW`, `RadSystem.ratLambda`,
  `RadSystem.ratFieldG`, `RadSystem.contDiff_ratFieldG`, `RadSystem.locallyLipschitz_ratFieldG`.
* **First integrals (`\label{lem:integrals}`)**: `RadSystem.hasDerivWithinAt_scriptD`,
  `RadSystem.ratio_const_of_isLocalForwardODESol`, `RadSystem.defectR_eq_zero_invariant`,
  `RadSystem.sq_w_eq_xiStar_of_defectR_eq_zero`.
* **Common-denominator polynomial representation**: `RadSystem.maxFieldPowL`, `RadSystem.numW`,
  `RadSystem.ratW_eq_div_poly`.

## Source correspondence

- `arnold_arxiv_v2.tex` (`arXiv:2609.22058v2`), Section 5:
  - Radical list `\eqref{eq:radicals}`: `compileFormulaAux`, `RadSystem`, `RadSystem.xiStar`.
  - Auxiliary system `G` (`\eqref{eq:G}`): `RadSystem.scriptD`, `RadSystem.defectR`,
    `RadSystem.ratLambda`, `RadSystem.ratW`, `RadSystem.ratFieldG`, `RadSystem.numW`.
  - First integrals (`\label{lem:integrals}`): `RadSystem.hasDerivWithinAt_scriptD`,
    `RadSystem.ratio_const_of_isLocalForwardODESol`, `RadSystem.defectR_eq_zero_invariant`,
    `RadSystem.sq_w_eq_xiStar_of_defectR_eq_zero`.

-/

@[expose] public section

open Filter Function MeasureTheory Metric Real Set Topology
open scoped BigOperators

namespace Papers.arxiv_2609_22058

/-! ### 1. Symbolic Radical Compilation and `RadSystem` -/

section RadicalCompilation

/-- Lift a base polynomial in `d₀` variables into `d₀ + J` variables. -/
noncomputable def liftBase {d₀ : ℕ} (J : ℕ) (p : MvPolynomial (Fin d₀) ℚ) :
    MvPolynomial (Fin (d₀ + J)) ℚ :=
  MvPolynomial.rename (Fin.castAdd J) p

lemma liftBase_def {d₀ : ℕ} (J : ℕ) (p : MvPolynomial (Fin d₀) ℚ) :
    liftBase J p = MvPolynomial.rename (Fin.castAdd J) p := rfl

lemma vars_liftBase {d₀ : ℕ} (J : ℕ) (p : MvPolynomial (Fin d₀) ℚ) :
    ∀ v ∈ (liftBase J p).vars, v.val < d₀ := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := MvPolynomial.mem_vars_rename (Fin.castAdd J) p hv
  exact i.isLt

/-- Compile a `Formula d₀` at radical cursor `cur` into a numerator polynomial `N`, power
exponent `kPow`, and newly introduced radicals `(k_j, N_j)` in `MvPolynomial (Fin (d₀ + J)) ℚ`. -/
noncomputable def compileFormulaAux (d₀ J cur : ℕ) (L₀ : MvPolynomial (Fin d₀) ℚ) :
    Formula d₀ →
      MvPolynomial (Fin (d₀ + J)) ℚ × ℕ × List (ℕ × MvPolynomial (Fin (d₀ + J)) ℚ)
  | .var i => (MvPolynomial.X (Fin.castAdd J i), 0, [])
  | .const c => (MvPolynomial.C c, 0, [])
  | .add e₁ e₂ =>
    let r₁ := compileFormulaAux d₀ J cur L₀ e₁
    let r₂ := compileFormulaAux d₀ J (cur + e₁.numAbs) L₀ e₂
    let k := max r₁.2.1 r₂.2.1
    let Llift := liftBase J L₀
    (r₁.1 * Llift ^ (k - r₁.2.1) + r₂.1 * Llift ^ (k - r₂.2.1), k, r₁.2.2 ++ r₂.2.2)
  | .mul e₁ e₂ =>
    let r₁ := compileFormulaAux d₀ J cur L₀ e₁
    let r₂ := compileFormulaAux d₀ J (cur + e₁.numAbs) L₀ e₂
    (r₁.1 * r₂.1, r₁.2.1 + r₂.2.1, r₁.2.2 ++ r₂.2.2)
  | .abs e₁ =>
    let r₁ := compileFormulaAux d₀ J cur L₀ e₁
    let j := cur + e₁.numAbs
    let k' := max r₁.2.1 1
    let Llift := liftBase J L₀
    let N' := if r₁.2.1 = 0 then r₁.1 * Llift else r₁.1
    let Xj : MvPolynomial (Fin (d₀ + J)) ℚ :=
      if hj : j < J then MvPolynomial.X (Fin.natAdd d₀ ⟨j, hj⟩) else 0
    (Xj, k', r₁.2.2 ++ [(k', N')])

@[simp] lemma compileFormulaAux_var (d₀ J cur : ℕ) (L₀ : MvPolynomial (Fin d₀) ℚ) (i : Fin d₀) :
    compileFormulaAux d₀ J cur L₀ (.var i) = (MvPolynomial.X (Fin.castAdd J i), 0, []) := rfl
@[simp] lemma compileFormulaAux_const (d₀ J cur : ℕ) (L₀ : MvPolynomial (Fin d₀) ℚ) (c : ℚ) :
    compileFormulaAux d₀ J cur L₀ (.const c) = (MvPolynomial.C c, 0, []) := rfl
@[simp] lemma compileFormulaAux_add (d₀ J cur : ℕ) (L₀ : MvPolynomial (Fin d₀) ℚ)
    (e₁ e₂ : Formula d₀) :
    compileFormulaAux d₀ J cur L₀ (.add e₁ e₂) =
      let r₁ := compileFormulaAux d₀ J cur L₀ e₁
      let r₂ := compileFormulaAux d₀ J (cur + e₁.numAbs) L₀ e₂
      let k := max r₁.2.1 r₂.2.1
      let Llift := liftBase J L₀
      (r₁.1 * Llift ^ (k - r₁.2.1) + r₂.1 * Llift ^ (k - r₂.2.1), k, r₁.2.2 ++ r₂.2.2) := rfl
@[simp] lemma compileFormulaAux_mul (d₀ J cur : ℕ) (L₀ : MvPolynomial (Fin d₀) ℚ)
    (e₁ e₂ : Formula d₀) :
    compileFormulaAux d₀ J cur L₀ (.mul e₁ e₂) =
      let r₁ := compileFormulaAux d₀ J cur L₀ e₁
      let r₂ := compileFormulaAux d₀ J (cur + e₁.numAbs) L₀ e₂
      (r₁.1 * r₂.1, r₁.2.1 + r₂.2.1, r₁.2.2 ++ r₂.2.2) := rfl
@[simp] lemma compileFormulaAux_abs (d₀ J cur : ℕ) (L₀ : MvPolynomial (Fin d₀) ℚ)
    (e₁ : Formula d₀) :
    compileFormulaAux d₀ J cur L₀ (.abs e₁) =
      let r₁ := compileFormulaAux d₀ J cur L₀ e₁
      let j := cur + e₁.numAbs
      let k' := max r₁.2.1 1
      let Llift := liftBase J L₀
      let N' := if r₁.2.1 = 0 then r₁.1 * Llift else r₁.1
      let Xj : MvPolynomial (Fin (d₀ + J)) ℚ :=
        if hj : j < J then MvPolynomial.X (Fin.natAdd d₀ ⟨j, hj⟩) else 0
      (Xj, k', r₁.2.2 ++ [(k', N')]) := rfl

@[simp] lemma length_compileFormulaAux (d₀ J cur : ℕ) (L₀ : MvPolynomial (Fin d₀) ℚ)
    (e : Formula d₀) : (compileFormulaAux d₀ J cur L₀ e).2.2.length = e.numAbs := by
  induction e generalizing cur with
  | var _ | const _ => rfl
  | add e₁ e₂ ih₁ ih₂ | mul e₁ e₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | abs e₁ ih₁ => simp [ih₁]

lemma compileFormulaAux_powL_eq_zero_of_numAbs_zero (d₀ J cur : ℕ)
    (L₀ : MvPolynomial (Fin d₀) ℚ) {e : Formula d₀} (he : e.numAbs = 0) :
    (compileFormulaAux d₀ J cur L₀ e).2.1 = 0 := by
  induction e generalizing cur with
  | var _ | const _ => rfl
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [Formula.numAbs_add, Nat.add_eq_zero_iff] at he
    simp [compileFormulaAux, ih₁ cur he.1, ih₂ (cur + e₁.numAbs) he.2]
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [Formula.numAbs_mul, Nat.add_eq_zero_iff] at he
    simp [compileFormulaAux, ih₁ cur he.1, ih₂ (cur + e₁.numAbs) he.2]
  | abs _ => simp at he

lemma compileFormulaAux_radK_pos (d₀ J cur : ℕ) (L₀ : MvPolynomial (Fin d₀) ℚ) (e : Formula d₀)
    {t : ℕ} (ht : t < (compileFormulaAux d₀ J cur L₀ e).2.2.length) :
    1 ≤ (compileFormulaAux d₀ J cur L₀ e).2.2[t].1 := by
  induction e generalizing cur t with
  | var _ | const _ => simp [compileFormulaAux] at ht
  | add e₁ e₂ ih₁ ih₂ | mul e₁ e₂ ih₁ ih₂ =>
    dsimp [compileFormulaAux] at ht ⊢
    rcases lt_or_ge t (compileFormulaAux d₀ J cur L₀ e₁).2.2.length with hlt | hge
    · rw [List.getElem_append_left hlt]; exact ih₁ cur hlt
    · rw [List.getElem_append_right hge]
      exact ih₂ _ (by simp only [List.length_append] at ht; omega)
  | abs e₁ ih₁ =>
    dsimp [compileFormulaAux] at ht ⊢
    rcases lt_or_ge t (compileFormulaAux d₀ J cur L₀ e₁).2.2.length with hlt | hge
    · rw [List.getElem_append_left hlt]; exact ih₁ cur hlt
    · have heq : t = (compileFormulaAux d₀ J cur L₀ e₁).2.2.length := by
        simp only [List.length_append, List.length_singleton] at ht; omega
      subst heq
      rw [List.getElem_append_right le_rfl]
      simp

lemma compileFormulaAux_vars (d₀ J cur : ℕ) (L₀ : MvPolynomial (Fin d₀) ℚ) (e : Formula d₀) :
    (∀ v ∈ (compileFormulaAux d₀ J cur L₀ e).1.vars, v.val < d₀ + (cur + e.numAbs)) ∧
    (∀ t (ht : t < (compileFormulaAux d₀ J cur L₀ e).2.2.length),
      ∀ v ∈ (compileFormulaAux d₀ J cur L₀ e).2.2[t].2.vars, v.val < d₀ + (cur + t)) := by
  classical
  induction e generalizing cur with
  | var i =>
    refine ⟨fun v hv ↦ ?_, fun _ ht ↦ by simp [compileFormulaAux] at ht⟩
    dsimp [compileFormulaAux] at hv
    simp only [MvPolynomial.vars_X, Finset.mem_singleton] at hv
    subst hv; simp only [Fin.val_castAdd]; omega
  | const c =>
    refine ⟨fun v hv ↦ ?_, fun _ ht ↦ by simp [compileFormulaAux] at ht⟩
    dsimp [compileFormulaAux] at hv; simp at hv
  | add e₁ e₂ ih₁ ih₂ =>
    obtain ⟨hv₁, hr₁⟩ := ih₁ cur
    obtain ⟨hv₂, hr₂⟩ := ih₂ (cur + e₁.numAbs)
    refine ⟨fun v hv ↦ ?_, fun t ht v hv ↦ ?_⟩
    · dsimp [compileFormulaAux] at hv
      rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hv) with h1 | h2
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with h1a | h1b
        · have := hv₁ v h1a; simp only [Formula.numAbs_add]; omega
        · have := vars_liftBase J L₀ v (MvPolynomial.vars_pow _ _ h1b); omega
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with h2a | h2b
        · have := hv₂ v h2a; simp only [Formula.numAbs_add]; omega
        · have := vars_liftBase J L₀ v (MvPolynomial.vars_pow _ _ h2b); omega
    · dsimp [compileFormulaAux] at ht hv
      rcases lt_or_ge t (compileFormulaAux d₀ J cur L₀ e₁).2.2.length with hlt | hge
      · rw [List.getElem_append_left hlt] at hv; exact hr₁ t hlt v hv
      · rw [List.getElem_append_right hge] at hv
        have hlen := length_compileFormulaAux d₀ J cur L₀ e₁
        have ht' : t - (compileFormulaAux d₀ J cur L₀ e₁).2.2.length <
            (compileFormulaAux d₀ J (cur + e₁.numAbs) L₀ e₂).2.2.length := by
          simp only [List.length_append] at ht; omega
        have := hr₂ _ ht' v hv
        omega
  | mul e₁ e₂ ih₁ ih₂ =>
    obtain ⟨hv₁, hr₁⟩ := ih₁ cur
    obtain ⟨hv₂, hr₂⟩ := ih₂ (cur + e₁.numAbs)
    refine ⟨fun v hv ↦ ?_, fun t ht v hv ↦ ?_⟩
    · dsimp [compileFormulaAux] at hv
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hv) with h1 | h2
      · have := hv₁ v h1; simp only [Formula.numAbs_mul]; omega
      · have := hv₂ v h2; simp only [Formula.numAbs_mul]; omega
    · dsimp [compileFormulaAux] at ht hv
      rcases lt_or_ge t (compileFormulaAux d₀ J cur L₀ e₁).2.2.length with hlt | hge
      · rw [List.getElem_append_left hlt] at hv; exact hr₁ t hlt v hv
      · rw [List.getElem_append_right hge] at hv
        have hlen := length_compileFormulaAux d₀ J cur L₀ e₁
        have ht' : t - (compileFormulaAux d₀ J cur L₀ e₁).2.2.length <
            (compileFormulaAux d₀ J (cur + e₁.numAbs) L₀ e₂).2.2.length := by
          simp only [List.length_append] at ht; omega
        have := hr₂ _ ht' v hv
        omega
  | abs e₁ ih₁ =>
    obtain ⟨hv₁, hr₁⟩ := ih₁ cur
    refine ⟨fun v hv ↦ ?_, fun t ht v hv ↦ ?_⟩
    · dsimp [compileFormulaAux] at hv
      split_ifs at hv with hlt
      · simp only [MvPolynomial.vars_X, Finset.mem_singleton] at hv
        subst hv; simp only [Formula.numAbs_abs]; omega
      · simp at hv
    · dsimp [compileFormulaAux] at ht hv
      rcases lt_or_ge t (compileFormulaAux d₀ J cur L₀ e₁).2.2.length with hlt | hge
      · rw [List.getElem_append_left hlt] at hv; exact hr₁ t hlt v hv
      · have hlen : (compileFormulaAux d₀ J cur L₀ e₁).2.2.length = e₁.numAbs :=
          length_compileFormulaAux d₀ J cur L₀ e₁
        have heq : t = e₁.numAbs := by
          simp only [List.length_append, List.length_singleton, hlen] at ht; omega
        rw [List.getElem_append_right (by omega)] at hv
        simp only [hlen, heq, Nat.sub_self, List.getElem_cons_zero] at hv
        split_ifs at hv
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hv) with ha | hb
          · exact heq ▸ hv₁ v ha
          · have := vars_liftBase J L₀ v hb; omega
        · exact heq ▸ hv₁ v hv

/-- Compile a list of `Formula d₀` sequentially into expressions and radicals. -/
noncomputable def compileFormulaList (d₀ J cur : ℕ) (L₀ : MvPolynomial (Fin d₀) ℚ) :
    List (Formula d₀) →
      List (MvPolynomial (Fin (d₀ + J)) ℚ × ℕ) × List (ℕ × MvPolynomial (Fin (d₀ + J)) ℚ)
  | [] => ([], [])
  | e :: es =>
    let r₁ := compileFormulaAux d₀ J cur L₀ e
    let r₂ := compileFormulaList d₀ J (cur + e.numAbs) L₀ es
    ((r₁.1, r₁.2.1) :: r₂.1, r₁.2.2 ++ r₂.2)

@[simp] lemma compileFormulaList_nil (d₀ J cur : ℕ) (L₀ : MvPolynomial (Fin d₀) ℚ) :
    compileFormulaList d₀ J cur L₀ [] = ([], []) := rfl
@[simp] lemma compileFormulaList_cons (d₀ J cur : ℕ) (L₀ : MvPolynomial (Fin d₀) ℚ)
    (e : Formula d₀) (es : List (Formula d₀)) :
    compileFormulaList d₀ J cur L₀ (e :: es) =
      let r₁ := compileFormulaAux d₀ J cur L₀ e
      let r₂ := compileFormulaList d₀ J (cur + e.numAbs) L₀ es
      ((r₁.1, r₁.2.1) :: r₂.1, r₁.2.2 ++ r₂.2) := rfl

lemma length_compileFormulaList_exprs (d₀ J cur : ℕ) (L₀ : MvPolynomial (Fin d₀) ℚ)
    (fs : List (Formula d₀)) :
    (compileFormulaList d₀ J cur L₀ fs).1.length = fs.length := by
  induction fs generalizing cur with
  | nil => rfl
  | cons _ _ ih => simp [compileFormulaList, ih]

lemma length_compileFormulaList_rads (d₀ J cur : ℕ) (L₀ : MvPolynomial (Fin d₀) ℚ)
    (fs : List (Formula d₀)) :
    (compileFormulaList d₀ J cur L₀ fs).2.length = (fs.map Formula.numAbs).sum := by
  induction fs generalizing cur with
  | nil => rfl
  | cons e es ih => simp [compileFormulaList, ih]

lemma compileFormulaList_radK_pos (d₀ J cur : ℕ) (L₀ : MvPolynomial (Fin d₀) ℚ)
    (fs : List (Formula d₀)) {t : ℕ} (ht : t < (compileFormulaList d₀ J cur L₀ fs).2.length) :
    1 ≤ (compileFormulaList d₀ J cur L₀ fs).2[t].1 := by
  induction fs generalizing cur t with
  | nil => simp [compileFormulaList] at ht
  | cons e es ih =>
    dsimp [compileFormulaList] at ht ⊢
    rcases lt_or_ge t (compileFormulaAux d₀ J cur L₀ e).2.2.length with hlt | hge
    · rw [List.getElem_append_left hlt]; exact compileFormulaAux_radK_pos d₀ J cur L₀ e hlt
    · rw [List.getElem_append_right hge]
      exact ih _ (by simp only [List.length_append] at ht; omega)

lemma compileFormulaList_vars (d₀ J cur : ℕ) (L₀ : MvPolynomial (Fin d₀) ℚ)
    (fs : List (Formula d₀)) {t : ℕ} (ht : t < (compileFormulaList d₀ J cur L₀ fs).2.length)
    {v : Fin (d₀ + J)} (hv : v ∈ (compileFormulaList d₀ J cur L₀ fs).2[t].2.vars) :
    v.val < d₀ + (cur + t) := by
  induction fs generalizing cur t with
  | nil => simp [compileFormulaList] at ht
  | cons e es ih =>
    dsimp [compileFormulaList] at ht hv
    rcases lt_or_ge t (compileFormulaAux d₀ J cur L₀ e).2.2.length with hlt | hge
    · rw [List.getElem_append_left hlt] at hv
      exact (compileFormulaAux_vars d₀ J cur L₀ e).2 t hlt v hv
    · rw [List.getElem_append_right hge] at hv
      have ht' : t - (compileFormulaAux d₀ J cur L₀ e).2.2.length <
          (compileFormulaList d₀ J (cur + e.numAbs) L₀ es).2.length := by
        simp only [List.length_append] at ht; omega
      have hlen := length_compileFormulaAux d₀ J cur L₀ e
      have := ih (cur + e.numAbs) ht' hv
      omega

/-- Symbolic radical system extracted from a list of formulas, separating `d₀` base variables and
`J` ordered radical variables. -/
structure RadSystem (d₀ J : ℕ) : Type where
  /-- Scale polynomial `L₀` in `d₀` base variables. -/
  scaleL : MvPolynomial (Fin d₀) ℚ
  /-- Power exponents `k_j ≥ 1` of the `J` radicals. -/
  radK : Fin J → ℕ
  /-- Inner numerators `N_j` of the `J` radicals in `ℚ[x, η]`. -/
  radNum : Fin J → MvPolynomial (Fin (d₀ + J)) ℚ
  /-- Compiled numerators `Ñ_α` of the `d₀` vector field components. -/
  fieldNum : Fin d₀ → MvPolynomial (Fin (d₀ + J)) ℚ
  /-- Scale-power exponents `k_α` of the `d₀` vector field components. -/
  fieldPowL : Fin d₀ → ℕ
  /-- Compiled numerator `Ñ_o` of the scalar output. -/
  outNum : MvPolynomial (Fin (d₀ + J)) ℚ
  /-- Scale-power exponent `k_o` of the scalar output. -/
  outPowL : ℕ
  /-- Every radical satisfies `1 ≤ k_j`. -/
  radK_pos : ∀ j : Fin J, 1 ≤ radK j
  /-- Each `N_j` depends only on `x` and earlier radicals `η_i` (`i < j`). -/
  radNum_vars : ∀ j : Fin J, ∀ v ∈ (radNum j).vars, v.val < d₀ + j.val

end RadicalCompilation

/-! ### 2. Rational System `G`, First Integrals (`lem:integrals`), and Numerators `numW` -/

namespace RadSystem

/-- Concatenate base vector `x : Fin d₀ → ℝ` and auxiliary vector `η : Fin J → ℝ`. -/
def joinXY {d₀ J : ℕ} (x : Fin d₀ → ℝ) (η : Fin J → ℝ) : Fin (d₀ + J) → ℝ :=
  Fin.addCases x η

@[simp] lemma joinXY_castAdd {d₀ J : ℕ} (x : Fin d₀ → ℝ) (η : Fin J → ℝ) (α : Fin d₀) :
    joinXY x η (Fin.castAdd J α) = x α := Fin.addCases_left _
@[simp] lemma joinXY_natAdd {d₀ J : ℕ} (x : Fin d₀ → ℝ) (η : Fin J → ℝ) (j : Fin J) :
    joinXY x η (Fin.natAdd d₀ j) = η j := Fin.addCases_right _

/-- Extract the base `x` coordinates from `z : EuclideanSpace ℝ (Fin (d₀ + J))`. -/
def projX {d₀ J : ℕ} (z : EuclideanSpace ℝ (Fin (d₀ + J))) : Fin d₀ → ℝ :=
  fun α ↦ z (Fin.castAdd J α)

/-- Extract the auxiliary `w` coordinates from `z : EuclideanSpace ℝ (Fin (d₀ + J))`. -/
def projW {d₀ J : ℕ} (z : EuclideanSpace ℝ (Fin (d₀ + J))) : Fin J → ℝ :=
  fun j ↦ z (Fin.natAdd d₀ j)

lemma projX_def {d₀ J : ℕ} (z : EuclideanSpace ℝ (Fin (d₀ + J))) :
    projX z = fun α ↦ z (Fin.castAdd J α) := rfl

lemma projW_def {d₀ J : ℕ} (z : EuclideanSpace ℝ (Fin (d₀ + J))) :
    projW z = fun j ↦ z (Fin.natAdd d₀ j) := rfl

/-- Radicand polynomial `D_j = N_j^2 + L^{2 k_j - 2}` in `ℚ[x, η]`. -/
noncomputable def DPoly {d₀ J : ℕ} (rs : RadSystem d₀ J) (j : Fin J) :
    MvPolynomial (Fin (d₀ + J)) ℚ :=
  rs.radNum j ^ 2 + liftBase J rs.scaleL ^ (2 * rs.radK j - 2)

lemma DPoly_def {d₀ J : ℕ} (rs : RadSystem d₀ J) (j : Fin J) :
    rs.DPoly j = rs.radNum j ^ 2 + liftBase J rs.scaleL ^ (2 * rs.radK j - 2) := rfl

lemma vars_DPoly {d₀ J : ℕ} (rs : RadSystem d₀ J) (j : Fin J) :
    ∀ v ∈ (rs.DPoly j).vars, v.val < d₀ + j.val := by
  classical
  intro v hv
  rw [DPoly_def] at hv
  rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hv) with h1 | h2
  · exact rs.radNum_vars j v (MvPolynomial.vars_pow _ _ h1)
  · exact (vars_liftBase J rs.scaleL v (MvPolynomial.vars_pow _ _ h2)).trans_le
      (Nat.le_add_right _ _)

lemma one_le_aeval_DPoly {d₀ J : ℕ} {rs : RadSystem d₀ J}
    (hL : ∀ x : Fin d₀ → ℝ, 1 ≤ MvPolynomial.aeval x rs.scaleL)
    (j : Fin J) (x : Fin d₀ → ℝ) (η : Fin J → ℝ) :
    1 ≤ MvPolynomial.aeval (joinXY x η) (rs.DPoly j) := by
  rw [DPoly_def, map_add, map_pow, map_pow, liftBase_def, MvPolynomial.aeval_rename]
  have hcomp : joinXY x η ∘ Fin.castAdd J = x := funext (joinXY_castAdd x η)
  rw [hcomp]
  have hpow : 1 ≤ MvPolynomial.aeval x rs.scaleL ^ (2 * rs.radK j - 2) :=
    one_le_pow₀ (hL x)
  linarith [sq_nonneg (MvPolynomial.aeval (joinXY x η) (rs.radNum j))]

/-- Recursive auxiliary for exact radical values `ξ^*_j(x)`. -/
noncomputable def xiStarAux {d₀ J : ℕ} (rs : RadSystem d₀ J) (x : Fin d₀ → ℝ) :
    ℕ → ℝ
  | j =>
    if hj : j < J then
      Real.sqrt (MvPolynomial.aeval
        (joinXY x fun i : Fin J ↦ if _hi : i.val < j then xiStarAux rs x i.val else 0)
        (rs.DPoly ⟨j, hj⟩))
    else 0
termination_by j => j

/-- Recursive exact radical values `ξ^*_j(x) = √(D_j(x, ξ^*_{< j}(x)))`. -/
noncomputable def xiStar {d₀ J : ℕ} (rs : RadSystem d₀ J) (x : Fin d₀ → ℝ) (j : Fin J) : ℝ :=
  xiStarAux rs x j.val

lemma xiStar_sq {d₀ J : ℕ} {rs : RadSystem d₀ J}
    (hL : ∀ x : Fin d₀ → ℝ, 1 ≤ MvPolynomial.aeval x rs.scaleL)
    (x : Fin d₀ → ℝ) (j : Fin J) :
    rs.xiStar x j ^ 2 = MvPolynomial.aeval (joinXY x (rs.xiStar x)) (rs.DPoly j) := by
  have heval : MvPolynomial.aeval
      (joinXY x fun i : Fin J ↦ if _hi : i.val < j.val then xiStarAux rs x i.val else 0)
      (rs.DPoly j) = MvPolynomial.aeval (joinXY x (rs.xiStar x)) (rs.DPoly j) := by
    refine MvPolynomial.eval₂Hom_congr' rfl (fun v hv _ ↦ ?_) rfl
    have hvlt := rs.vars_DPoly j v hv
    by_cases hvd : v.val < d₀
    · have hveq : v = Fin.castAdd J ⟨v.val, hvd⟩ := Fin.ext rfl
      rw [hveq, joinXY_castAdd, joinXY_castAdd]
    · have hjv : v.val - d₀ < j.val := by omega
      have hveq : v = Fin.natAdd d₀ ⟨v.val - d₀, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hveq, joinXY_natAdd, joinXY_natAdd]; simp [xiStar, hjv]
  rw [xiStar, xiStarAux]
  simp only [j.isLt, ↓reduceDIte]
  rw [heval, Real.sq_sqrt]
  exact zero_le_one.trans (rs.one_le_aeval_DPoly hL j x (rs.xiStar x))

lemma one_le_xiStar {d₀ J : ℕ} {rs : RadSystem d₀ J}
    (hL : ∀ x : Fin d₀ → ℝ, 1 ≤ MvPolynomial.aeval x rs.scaleL)
    (x : Fin d₀ → ℝ) (j : Fin J) : 1 ≤ rs.xiStar x j := by
  have hsq : 1 ^ 2 ≤ rs.xiStar x j ^ 2 := by
    rw [one_pow, rs.xiStar_sq hL]; exact rs.one_le_aeval_DPoly hL j x (rs.xiStar x)
  have hnn : 0 ≤ rs.xiStar x j := by
    rw [xiStar, xiStarAux]; simp only [j.isLt, ↓reduceDIte]; exact Real.sqrt_nonneg _
  nlinarith

lemma xiStar_eq_sqrt {d₀ J : ℕ} {rs : RadSystem d₀ J}
    (hL : ∀ x : Fin d₀ → ℝ, 1 ≤ MvPolynomial.aeval x rs.scaleL)
    (x : Fin d₀ → ℝ) (j : Fin J) :
    rs.xiStar x j = Real.sqrt (MvPolynomial.aeval (joinXY x (rs.xiStar x)) (rs.DPoly j)) := by
  have hnn : 0 ≤ rs.xiStar x j := zero_le_one.trans (rs.one_le_xiStar hL x j)
  rw [← Real.sqrt_sq hnn, rs.xiStar_sq hL]

/-- Polynomial substitution `η_j ↦ w_j^2`. -/
noncomputable def subSq (d₀ J : ℕ) : Fin (d₀ + J) → MvPolynomial (Fin (d₀ + J)) ℚ :=
  Fin.addCases (fun α ↦ MvPolynomial.X (Fin.castAdd J α))
    (fun j ↦ MvPolynomial.X (Fin.natAdd d₀ j) ^ 2)

@[simp] lemma subSq_castAdd (d₀ J : ℕ) (α : Fin d₀) :
    subSq d₀ J (Fin.castAdd J α) = MvPolynomial.X (Fin.castAdd J α) := by
  simp [subSq]

@[simp] lemma subSq_natAdd (d₀ J : ℕ) (j : Fin J) :
    subSq d₀ J (Fin.natAdd d₀ j) = MvPolynomial.X (Fin.natAdd d₀ j) ^ 2 := by
  simp [subSq]

@[simp] lemma aeval_subSq {d₀ J : ℕ} (z : Fin (d₀ + J) → ℝ) (p : MvPolynomial (Fin (d₀ + J)) ℚ) :
    MvPolynomial.aeval z (MvPolynomial.aeval (subSq d₀ J) p) =
      MvPolynomial.aeval (joinXY (fun α ↦ z (Fin.castAdd J α))
        (fun j ↦ z (Fin.natAdd d₀ j) ^ 2)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, MvPolynomial.aeval_X, hp]
    refine Fin.addCases (fun α ↦ ?_) (fun j ↦ ?_) v
    · simp
    · simp

/-- Symbolic radicand `D_j(x, w_1^2, ..., w_{j-1}^2)` in `ℚ[x, w]`. -/
noncomputable def scriptD {d₀ J : ℕ} (rs : RadSystem d₀ J) (j : Fin J) :
    MvPolynomial (Fin (d₀ + J)) ℚ :=
  MvPolynomial.aeval (subSq d₀ J) (rs.DPoly j)

/-- Symbolic numerator `Ñ_α(x, w^2)` of `f̃_α` in `ℚ[x, w]`. -/
noncomputable def tildeNumF {d₀ J : ℕ} (rs : RadSystem d₀ J) (α : Fin d₀) :
    MvPolynomial (Fin (d₀ + J)) ℚ :=
  MvPolynomial.aeval (subSq d₀ J) (rs.fieldNum α)

/-- Symbolic numerator `Ñ_o(x, w^2)` of `õ` in `ℚ[x, w]`. -/
noncomputable def tildeNumO {d₀ J : ℕ} (rs : RadSystem d₀ J) : MvPolynomial (Fin (d₀ + J)) ℚ :=
  MvPolynomial.aeval (subSq d₀ J) rs.outNum

lemma scriptD_def {d₀ J : ℕ} (rs : RadSystem d₀ J) (j : Fin J) :
    rs.scriptD j = MvPolynomial.aeval (subSq d₀ J) (rs.DPoly j) := rfl

lemma tildeNumF_def {d₀ J : ℕ} (rs : RadSystem d₀ J) (α : Fin d₀) :
    rs.tildeNumF α = MvPolynomial.aeval (subSq d₀ J) (rs.fieldNum α) := rfl

lemma tildeNumO_def {d₀ J : ℕ} (rs : RadSystem d₀ J) :
    rs.tildeNumO = MvPolynomial.aeval (subSq d₀ J) rs.outNum := rfl

lemma vars_scriptD {d₀ J : ℕ} (rs : RadSystem d₀ J) (j : Fin J) :
    ∀ v ∈ (rs.scriptD j).vars, v.val < d₀ + j.val := by
  classical
  intro v hv
  refine (Finset.mem_filter.mp (vars_aeval_subset (subSq d₀ J) (rs.DPoly j)
    (Finset.univ.filter fun u : Fin (d₀ + J) ↦ u.val < d₀ + j.val) (fun u hu ↦ ?_) hv)).2
  have hult := rs.vars_DPoly j u hu
  by_cases hud : u.val < d₀
  · have hueq : u = Fin.castAdd J ⟨u.val, hud⟩ := Fin.ext rfl
    rw [hueq, subSq_castAdd, MvPolynomial.vars_X]
    intro w hw; simp only [Finset.mem_singleton] at hw; subst hw
    simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_castAdd, true_and]; omega
  · have hueq : u = Fin.natAdd d₀ ⟨u.val - d₀, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hueq, subSq_natAdd]
    intro w hw
    have hw' := MvPolynomial.vars_pow _ 2 hw
    simp only [MvPolynomial.vars_X, Finset.mem_singleton] at hw'; subst hw'
    simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_natAdd, true_and]; omega

lemma one_le_aeval_scriptD {d₀ J : ℕ} {rs : RadSystem d₀ J}
    (hL : ∀ x : Fin d₀ → ℝ, 1 ≤ MvPolynomial.aeval x rs.scaleL)
    (j : Fin J) (z : EuclideanSpace ℝ (Fin (d₀ + J))) :
    1 ≤ MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD j) := by
  rw [scriptD_def, aeval_subSq]; exact rs.one_le_aeval_DPoly hL j _ _

/-- Defect `R_j(x, w) = w_j^4 - D_j(x, w)`. -/
noncomputable def defectR {d₀ J : ℕ} (rs : RadSystem d₀ J)
    (z : EuclideanSpace ℝ (Fin (d₀ + J))) (j : Fin J) : ℝ :=
  z (Fin.natAdd d₀ j) ^ 4 - MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD j)

lemma defectR_def {d₀ J : ℕ} (rs : RadSystem d₀ J)
    (z : EuclideanSpace ℝ (Fin (d₀ + J))) (j : Fin J) :
    rs.defectR z j = z (Fin.natAdd d₀ j) ^ 4 - MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD j) :=
  rfl

/-- Defect vector `R(x, w) ∈ ℝ^J` with Euclidean norm `‖defectVec z‖`. -/
noncomputable def defectVec {d₀ J : ℕ} (rs : RadSystem d₀ J)
    (z : EuclideanSpace ℝ (Fin (d₀ + J))) : EuclideanSpace ℝ (Fin J) :=
  WithLp.toLp 2 (rs.defectR z)

lemma norm_sq_defectVec {d₀ J : ℕ} (rs : RadSystem d₀ J)
    (z : EuclideanSpace ℝ (Fin (d₀ + J))) :
    ‖rs.defectVec z‖ ^ 2 = ∑ j : Fin J, rs.defectR z j ^ 2 := by
  simp [defectVec, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

lemma abs_defectR_le_norm_defectVec {d₀ J : ℕ} (rs : RadSystem d₀ J)
    (z : EuclideanSpace ℝ (Fin (d₀ + J))) (j : Fin J) :
    |rs.defectR z j| ≤ ‖rs.defectVec z‖ :=
  PiLp.norm_apply_le (rs.defectVec z) j

/-- Rational vector field component `f̃_α(x, w) = Ñ_α(x, w) / L(x)^{k_α}`. -/
noncomputable def tildeF {d₀ J : ℕ} (rs : RadSystem d₀ J)
    (z : EuclideanSpace ℝ (Fin (d₀ + J))) (α : Fin d₀) : ℝ :=
  MvPolynomial.aeval (WithLp.ofLp z) (rs.tildeNumF α) /
    (MvPolynomial.aeval (projX z) rs.scaleL) ^ rs.fieldPowL α

lemma tildeF_def {d₀ J : ℕ} (rs : RadSystem d₀ J)
    (z : EuclideanSpace ℝ (Fin (d₀ + J))) (α : Fin d₀) :
    rs.tildeF z α =
      MvPolynomial.aeval (WithLp.ofLp z) (rs.tildeNumF α) /
        (MvPolynomial.aeval (projX z) rs.scaleL) ^ rs.fieldPowL α := rfl

/-- Rational scalar output `õ(x, w) = Ñ_o(x, w) / L(x)^{k_o}`. -/
noncomputable def tildeO {d₀ J : ℕ} (rs : RadSystem d₀ J)
    (z : EuclideanSpace ℝ (Fin (d₀ + J))) : ℝ :=
  MvPolynomial.aeval (WithLp.ofLp z) rs.tildeNumO /
    (MvPolynomial.aeval (projX z) rs.scaleL) ^ rs.outPowL

lemma tildeO_def {d₀ J : ℕ} (rs : RadSystem d₀ J)
    (z : EuclideanSpace ℝ (Fin (d₀ + J))) :
    rs.tildeO z =
      MvPolynomial.aeval (WithLp.ofLp z) rs.tildeNumO /
        (MvPolynomial.aeval (projX z) rs.scaleL) ^ rs.outPowL := rfl

/-- Recursive auxiliary for `ẇ_j = w_j Λ_j / (4 D_j)`. -/
noncomputable def ratWRec {d₀ J : ℕ} (rs : RadSystem d₀ J)
    (z : EuclideanSpace ℝ (Fin (d₀ + J))) : ℕ → ℝ
  | j =>
    if hj : j < J then
      let Λj : ℝ :=
        (∑ α : Fin d₀,
          MvPolynomial.aeval (WithLp.ofLp z)
            (MvPolynomial.pderiv (Fin.castAdd J α) (rs.scriptD ⟨j, hj⟩)) * rs.tildeF z α) +
        (∑ i : Fin j,
          MvPolynomial.aeval (WithLp.ofLp z)
            (MvPolynomial.pderiv (Fin.natAdd d₀ ⟨i.val, lt_trans i.isLt hj⟩)
              (rs.scriptD ⟨j, hj⟩)) * ratWRec rs z i.val)
      z (Fin.natAdd d₀ ⟨j, hj⟩) * Λj /
        (4 * MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD ⟨j, hj⟩))
    else 0
termination_by j => j

/-- Auxiliary drift component `ẇ_j = w_j Λ_j / (4 D_j)` of system `G`. -/
noncomputable def ratW {d₀ J : ℕ} (rs : RadSystem d₀ J) (j : Fin J)
    (z : EuclideanSpace ℝ (Fin (d₀ + J))) : ℝ :=
  ratWRec rs z j.val

/-- Auxiliary chain-rule derivative `Λ_j` of `D_j` along `G`. -/
noncomputable def ratLambda {d₀ J : ℕ} (rs : RadSystem d₀ J) (j : Fin J)
    (z : EuclideanSpace ℝ (Fin (d₀ + J))) : ℝ :=
  (∑ α : Fin d₀,
    MvPolynomial.aeval (WithLp.ofLp z)
      (MvPolynomial.pderiv (Fin.castAdd J α) (rs.scriptD j)) * rs.tildeF z α) +
  (∑ i : Fin j.val,
    MvPolynomial.aeval (WithLp.ofLp z)
      (MvPolynomial.pderiv (Fin.natAdd d₀ ⟨i.val, lt_trans i.isLt j.isLt⟩)
        (rs.scriptD j)) * rs.ratW ⟨i.val, lt_trans i.isLt j.isLt⟩ z)

lemma ratW_eq {d₀ J : ℕ} (rs : RadSystem d₀ J) (j : Fin J)
    (z : EuclideanSpace ℝ (Fin (d₀ + J))) :
    rs.ratW j z =
      z (Fin.natAdd d₀ j) * rs.ratLambda j z /
        (4 * MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD j)) := by
  rw [ratW, ratWRec]; simp only [j.isLt, ↓reduceDIte]; rfl

/-- Full rational vector field `G(x, w) = (f̃(x, w), ẇ)` on `ℝ^{d₀ + J}`. -/
noncomputable def ratFieldG {d₀ J : ℕ} (rs : RadSystem d₀ J)
    (z : EuclideanSpace ℝ (Fin (d₀ + J))) : EuclideanSpace ℝ (Fin (d₀ + J)) :=
  WithLp.toLp 2 (Fin.addCases (rs.tildeF z) (fun j ↦ rs.ratW j z))

@[simp] lemma ratFieldG_castAdd {d₀ J : ℕ} (rs : RadSystem d₀ J)
    (z : EuclideanSpace ℝ (Fin (d₀ + J))) (α : Fin d₀) :
    rs.ratFieldG z (Fin.castAdd J α) = rs.tildeF z α := by
  simp [ratFieldG]

@[simp] lemma ratFieldG_natAdd {d₀ J : ℕ} (rs : RadSystem d₀ J)
    (z : EuclideanSpace ℝ (Fin (d₀ + J))) (j : Fin J) :
    rs.ratFieldG z (Fin.natAdd d₀ j) = rs.ratW j z := by
  simp [ratFieldG]

lemma contDiff_tildeF {d₀ J : ℕ} {rs : RadSystem d₀ J}
    (hL : ∀ x : Fin d₀ → ℝ, 1 ≤ MvPolynomial.aeval x rs.scaleL) (α : Fin d₀) :
    ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin (d₀ + J)) ↦ rs.tildeF z α) := by
  have hL' : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin (d₀ + J)) ↦
      MvPolynomial.aeval (projX z) rs.scaleL) := by
    convert contDiff_aeval_piLp (liftBase J rs.scaleL) using 1
    ext z; simp [liftBase_def, MvPolynomial.aeval_rename]; rfl
  exact (contDiff_aeval_piLp (rs.tildeNumF α)).div (hL'.pow _) fun z ↦
    (pow_pos (zero_lt_one.trans_le (hL (projX z))) _).ne'

lemma contDiff_ratW {d₀ J : ℕ} {rs : RadSystem d₀ J}
    (hL : ∀ x : Fin d₀ → ℝ, 1 ≤ MvPolynomial.aeval x rs.scaleL) :
    ∀ j : Fin J, ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin (d₀ + J)) ↦ rs.ratW j z) := by
  have hind : ∀ (m : ℕ) (hm : m < J),
      ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin (d₀ + J)) ↦ rs.ratW ⟨m, hm⟩ z) := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      have hlam : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin (d₀ + J)) ↦
          rs.ratLambda ⟨m, hm⟩ z) := by
        simp_rw [ratLambda]
        refine (ContDiff.sum fun α _ ↦
          (contDiff_aeval_piLp _).mul (contDiff_tildeF hL α)).add
          (ContDiff.sum fun i _ ↦
            (contDiff_aeval_piLp _).mul (ih i.val i.isLt (lt_trans i.isLt hm)))
      have hw : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin (d₀ + J)) ↦
          z (Fin.natAdd d₀ ⟨m, hm⟩)) :=
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (d₀ + J) ↦ ℝ) _).contDiff
      have hden : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin (d₀ + J)) ↦
          4 * MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD ⟨m, hm⟩)) :=
        contDiff_const.mul (contDiff_aeval_piLp _)
      have heq : (fun z : EuclideanSpace ℝ (Fin (d₀ + J)) ↦ rs.ratW ⟨m, hm⟩ z) =
          fun z ↦ (z (Fin.natAdd d₀ ⟨m, hm⟩) * rs.ratLambda ⟨m, hm⟩ z) /
            (4 * MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD ⟨m, hm⟩)) :=
        funext (rs.ratW_eq ⟨m, hm⟩)
      rw [heq]
      exact (hw.mul hlam).div hden fun z ↦
        (mul_pos (by norm_num) (zero_lt_one.trans_le (rs.one_le_aeval_scriptD hL _ z))).ne'
  exact fun j ↦ hind j.val j.isLt

/-- `ratFieldG` is `C^∞` on `ℝ^{d₀ + J}`. -/
theorem contDiff_ratFieldG {d₀ J : ℕ} {rs : RadSystem d₀ J}
    (hL : ∀ x : Fin d₀ → ℝ, 1 ≤ MvPolynomial.aeval x rs.scaleL) :
    ContDiff ℝ ⊤ rs.ratFieldG := by
  refine (contDiff_piLp 2).mpr fun v ↦ ?_
  refine Fin.addCases (fun α ↦ ?_) (fun j ↦ ?_) v
  · simpa only [ratFieldG_castAdd] using contDiff_tildeF hL α
  · simpa only [ratFieldG_natAdd] using contDiff_ratW hL j

/-- `ratFieldG` is locally Lipschitz on `ℝ^{d₀ + J}`. -/
theorem locallyLipschitz_ratFieldG {d₀ J : ℕ} {rs : RadSystem d₀ J}
    (hL : ∀ x : Fin d₀ → ℝ, 1 ≤ MvPolynomial.aeval x rs.scaleL) :
    LocallyLipschitz rs.ratFieldG :=
  ((rs.contDiff_ratFieldG hL).of_le le_top).locallyLipschitz

/-- **Lemma `lem:integrals` (Part 1)**: along any solution of `ratFieldG`, `d/dt D_j = Λ_j`. -/
theorem hasDerivWithinAt_scriptD {d₀ J : ℕ} {rs : RadSystem d₀ J}
    {z₀ : EuclideanSpace ℝ (Fin (d₀ + J))} {T : ℝ}
    {Y : ℝ → EuclideanSpace ℝ (Fin (d₀ + J))}
    (hY : ODE.IsLocalForwardODESol rs.ratFieldG univ z₀ T Y)
    (j : Fin J) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u ↦ MvPolynomial.aeval (WithLp.ofLp (Y u)) (rs.scriptD j))
      (rs.ratLambda j (Y t)) (Icc 0 T) t := by
  have hcoord : ∀ v : Fin (d₀ + J), HasDerivWithinAt (fun u ↦ Y u v)
      (rs.ratFieldG (Y t) v) (Icc 0 T) t := fun v ↦
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (Y t) v).comp_hasDerivWithinAt t (hY.hasDerivWithinAt ht)
  refine (hasDerivWithinAt_aeval (rs.scriptD j) hcoord).congr_deriv ?_
  rw [Fin.sum_univ_add, ratLambda]
  congr 1
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [ratFieldG_castAdd]
  · have hsplit : (Finset.univ : Finset (Fin J)) =
        (Finset.univ.filter fun i : Fin J ↦ i.val < j.val) ∪
        (Finset.univ.filter fun i : Fin J ↦ j.val ≤ i.val) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
      exact lt_or_ge i.val j.val
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin J ↦ i.val < j.val)
        (Finset.univ.filter fun i : Fin J ↦ j.val ≤ i.val) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      simp only [Finset.mem_filter] at hi1 hi2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin J ↦ j.val ≤ i.val),
        MvPolynomial.aeval (WithLp.ofLp (Y t))
          (MvPolynomial.pderiv (Fin.natAdd d₀ i) (rs.scriptD j)) *
          rs.ratFieldG (Y t) (Fin.natAdd d₀ i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hge := (Finset.mem_filter.mp hi).2
      have hnot : Fin.natAdd d₀ i ∉ (rs.scriptD j).vars := fun hmem ↦ by
        have := rs.vars_scriptD j _ hmem; simp at this; omega
      rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hnot, map_zero, zero_mul]
    rw [hzero, add_zero]
    refine (Finset.sum_bij (fun (i : Fin j.val) _ ↦ (⟨i.val, lt_trans i.isLt j.isLt⟩ : Fin J))
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun i₁ _ i₂ _ heq ↦ Fin.ext (congr_arg (Fin.val (n := J)) heq))
      (fun r hr ↦ ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ ↦ ?_)).symm
    rw [ratFieldG_natAdd]

/-- **Lemma `lem:integrals` (Part 2)**: each ratio `w_j^4 / D_j` is constant along solutions of
`ratFieldG`. -/
theorem ratio_const_of_isLocalForwardODESol {d₀ J : ℕ} {rs : RadSystem d₀ J}
    (hL : ∀ x : Fin d₀ → ℝ, 1 ≤ MvPolynomial.aeval x rs.scaleL)
    {z₀ : EuclideanSpace ℝ (Fin (d₀ + J))} {T : ℝ}
    {Y : ℝ → EuclideanSpace ℝ (Fin (d₀ + J))}
    (hY : ODE.IsLocalForwardODESol rs.ratFieldG univ z₀ T Y)
    (j : Fin J) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Y t (Fin.natAdd d₀ j) ^ 4 / MvPolynomial.aeval (WithLp.ofLp (Y t)) (rs.scriptD j) =
      Y 0 (Fin.natAdd d₀ j) ^ 4 / MvPolynomial.aeval (WithLp.ofLp (Y 0)) (rs.scriptD j) := by
  have hder : ∀ u ∈ Icc 0 T,
      HasDerivWithinAt
        (fun s ↦ Y s (Fin.natAdd d₀ j) ^ 4 /
          MvPolynomial.aeval (WithLp.ofLp (Y s)) (rs.scriptD j))
        0 (Icc 0 T) u := fun u hu ↦ by
    have hD_ne : MvPolynomial.aeval (WithLp.ofLp (Y u)) (rs.scriptD j) ≠ 0 :=
      (zero_lt_one.trans_le (rs.one_le_aeval_scriptD hL j (Y u))).ne'
    have hw : HasDerivWithinAt (fun s ↦ Y s (Fin.natAdd d₀ j))
        (rs.ratW j (Y u)) (Icc 0 T) u :=
      ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (Y u) (Fin.natAdd d₀ j)).comp_hasDerivWithinAt u
        (hY.hasDerivWithinAt hu)).congr_deriv (rs.ratFieldG_natAdd (Y u) j)
    have hw4 : HasDerivWithinAt (fun s ↦ Y s (Fin.natAdd d₀ j) ^ 4)
        (Y u (Fin.natAdd d₀ j) ^ 4 * rs.ratLambda j (Y u) /
          MvPolynomial.aeval (WithLp.ofLp (Y u)) (rs.scriptD j)) (Icc 0 T) u := by
      refine (hw.pow 4).congr_deriv ?_
      dsimp only
      rw [rs.ratW_eq]
      field_simp [hD_ne]; ring
    have hD := rs.hasDerivWithinAt_scriptD hY j hu
    refine (hw4.div hD hD_ne).congr_deriv ?_
    field_simp [hD_ne]; ring
  simpa [norm_le_zero_iff, sub_eq_zero] using
    (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hder
      (fun _ _ ↦ by simp) ⟨le_rfl, hY.nonneg⟩ ht

/-- **Lemma `lem:integrals` (Part 3)**: the defect zero-locus `{R = 0}` is forward-invariant under
`ratFieldG`. -/
theorem defectR_eq_zero_invariant {d₀ J : ℕ} {rs : RadSystem d₀ J}
    (hL : ∀ x : Fin d₀ → ℝ, 1 ≤ MvPolynomial.aeval x rs.scaleL)
    {z₀ : EuclideanSpace ℝ (Fin (d₀ + J))} {T : ℝ}
    {Y : ℝ → EuclideanSpace ℝ (Fin (d₀ + J))}
    (hY : ODE.IsLocalForwardODESol rs.ratFieldG univ z₀ T Y)
    (hinit : ∀ j : Fin J, rs.defectR (Y 0) j = 0) {t : ℝ} (ht : t ∈ Icc 0 T) (j : Fin J) :
    rs.defectR (Y t) j = 0 := by
  have hrat := rs.ratio_const_of_isLocalForwardODESol hL hY j ht
  have hD0_ne : MvPolynomial.aeval (WithLp.ofLp (Y 0)) (rs.scriptD j) ≠ 0 :=
    (zero_lt_one.trans_le (rs.one_le_aeval_scriptD hL j (Y 0))).ne'
  have hDt_ne : MvPolynomial.aeval (WithLp.ofLp (Y t)) (rs.scriptD j) ≠ 0 :=
    (zero_lt_one.trans_le (rs.one_le_aeval_scriptD hL j (Y t))).ne'
  have h0 : Y 0 (Fin.natAdd d₀ j) ^ 4 = MvPolynomial.aeval (WithLp.ofLp (Y 0)) (rs.scriptD j) :=
    sub_eq_zero.mp (hinit j)
  rw [h0, div_self hD0_ne, div_eq_one_iff_eq hDt_ne] at hrat
  exact sub_eq_zero.mpr hrat

/-- **Lemma `lem:integrals` (Part 4)**: on `{R = 0}`, `w_j^2 = ξ^*_j(x)` for all `j`. -/
theorem sq_w_eq_xiStar_of_defectR_eq_zero {d₀ J : ℕ} {rs : RadSystem d₀ J}
    (hL : ∀ x : Fin d₀ → ℝ, 1 ≤ MvPolynomial.aeval x rs.scaleL)
    {z : EuclideanSpace ℝ (Fin (d₀ + J))} (hz : ∀ j : Fin J, rs.defectR z j = 0)
    (j : Fin J) : z (Fin.natAdd d₀ j) ^ 2 = rs.xiStar (projX z) j := by
  have hind : ∀ (m : ℕ) (hm : m < J), z (Fin.natAdd d₀ ⟨m, hm⟩) ^ 2 =
      rs.xiStar (projX z) ⟨m, hm⟩ := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      have hR : z (Fin.natAdd d₀ ⟨m, hm⟩) ^ 4 =
          MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD ⟨m, hm⟩) :=
        sub_eq_zero.mp (hz ⟨m, hm⟩)
      have hD_eq : MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD ⟨m, hm⟩) =
          MvPolynomial.aeval (joinXY (projX z) (rs.xiStar (projX z)))
            (rs.DPoly ⟨m, hm⟩) := by
        rw [scriptD_def, aeval_subSq]
        refine MvPolynomial.eval₂Hom_congr' rfl (fun v hv _ ↦ ?_) rfl
        have hvlt := rs.vars_DPoly ⟨m, hm⟩ v hv
        dsimp only at hvlt
        by_cases hvd : v.val < d₀
        · have hveq : v = Fin.castAdd J ⟨v.val, hvd⟩ := Fin.ext rfl
          rw [hveq, joinXY_castAdd, joinXY_castAdd]; rfl
        · have hvm : v.val - d₀ < m := by omega
          have hvJ : v.val - d₀ < J := lt_trans hvm hm
          have hveq : v = Fin.natAdd d₀ ⟨v.val - d₀, hvJ⟩ := Fin.ext (by dsimp; omega)
          rw [hveq, joinXY_natAdd, joinXY_natAdd]
          exact ih (v.val - d₀) hvm hvJ
      rw [hD_eq, ← rs.xiStar_sq hL (projX z) ⟨m, hm⟩] at hR
      have hsq : (z (Fin.natAdd d₀ ⟨m, hm⟩) ^ 2) ^ 2 = rs.xiStar (projX z) ⟨m, hm⟩ ^ 2 := by
        linarith
      have hxi_nn : 0 ≤ rs.xiStar (projX z) ⟨m, hm⟩ := zero_le_one.trans (rs.one_le_xiStar hL _ _)
      nlinarith [sq_nonneg (z (Fin.natAdd d₀ ⟨m, hm⟩))]
  exact hind j.val j.isLt

/-- Maximum scale-power exponent `K_f = max_α fieldPowL α` across base field components. -/
def maxFieldPowL {d₀ J : ℕ} (rs : RadSystem d₀ J) : ℕ :=
  Finset.univ.sup rs.fieldPowL

lemma maxFieldPowL_def {d₀ J : ℕ} (rs : RadSystem d₀ J) :
    rs.maxFieldPowL = Finset.univ.sup rs.fieldPowL := rfl

/-- Recursive numerator polynomial `numWRec rs j ∈ ℚ[x, w]` of `ẇ_j`. -/
noncomputable def numWRec {d₀ J : ℕ} (rs : RadSystem d₀ J) :
    ℕ → MvPolynomial (Fin (d₀ + J)) ℚ
  | j =>
    if hj : j < J then
      let Llift := liftBase J rs.scaleL
      let K_f := rs.maxFieldPowL
      let prodLT := ∏ r : Fin j, rs.scriptD ⟨r.val, lt_trans r.isLt hj⟩
      let termX := ∑ α : Fin d₀,
        MvPolynomial.pderiv (Fin.castAdd J α) (rs.scriptD ⟨j, hj⟩) *
          rs.tildeNumF α * Llift ^ (K_f - rs.fieldPowL α) * prodLT
      let termW := ∑ i : Fin j,
        MvPolynomial.pderiv (Fin.natAdd d₀ ⟨i.val, lt_trans i.isLt hj⟩) (rs.scriptD ⟨j, hj⟩) *
          numWRec rs i.val *
            ∏ r : Fin j, if i.val < r.val then rs.scriptD ⟨r.val, lt_trans r.isLt hj⟩ else 1
      MvPolynomial.C (1 / 4 : ℚ) * MvPolynomial.X (Fin.natAdd d₀ ⟨j, hj⟩) * (termX + termW)
    else 0
termination_by j => j

lemma numWRec_def {d₀ J : ℕ} (rs : RadSystem d₀ J) (j : ℕ) :
    numWRec rs j =
      if hj : j < J then
        let Llift := liftBase J rs.scaleL
        let K_f := rs.maxFieldPowL
        let prodLT := ∏ r : Fin j, rs.scriptD ⟨r.val, lt_trans r.isLt hj⟩
        let termX := ∑ α : Fin d₀,
          MvPolynomial.pderiv (Fin.castAdd J α) (rs.scriptD ⟨j, hj⟩) *
            rs.tildeNumF α * Llift ^ (K_f - rs.fieldPowL α) * prodLT
        let termW := ∑ i : Fin j,
          MvPolynomial.pderiv (Fin.natAdd d₀ ⟨i.val, lt_trans i.isLt hj⟩) (rs.scriptD ⟨j, hj⟩) *
            numWRec rs i.val *
              ∏ r : Fin j, if i.val < r.val then rs.scriptD ⟨r.val, lt_trans r.isLt hj⟩ else 1
        MvPolynomial.C (1 / 4 : ℚ) * MvPolynomial.X (Fin.natAdd d₀ ⟨j, hj⟩) * (termX + termW)
      else 0 := by
  conv_lhs => rw [numWRec]

/-- Polynomial numerator `U_j ∈ ℚ[x, w]` of the auxiliary drift component `ẇ_j`. -/
noncomputable def numW {d₀ J : ℕ} (rs : RadSystem d₀ J) (j : Fin J) :
    MvPolynomial (Fin (d₀ + J)) ℚ :=
  numWRec rs j.val

lemma numW_def {d₀ J : ℕ} (rs : RadSystem d₀ J) (j : Fin J) :
    rs.numW j = numWRec rs j.val := rfl

private lemma prod_split_le_lt {j : ℕ} (i : Fin j) (f : Fin j → ℝ) :
    (∏ r : Fin j, f r) =
      (∏ r : Fin (i.val + 1), f ⟨r.val, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ r.isLt) i.isLt⟩) *
        (∏ r : Fin j, if i.val < r.val then f r else 1) := by
  have hpart : (∏ r : Fin j, f r) =
      (∏ r : Fin j, if r.val ≤ i.val then f r else 1) *
        (∏ r : Fin j, if i.val < r.val then f r else 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    by_cases hle : r.val ≤ i.val
    · simp [hle, show ¬ i.val < r.val by omega]
    · simp [hle, show i.val < r.val by omega]
  rw [hpart]; congr 1
  rw [← Finset.prod_filter (p := fun r : Fin j ↦ r.val ≤ i.val)]
  refine Finset.prod_nbij' (fun r ↦ ⟨min r.val i.val, by omega⟩)
    (fun r ↦ ⟨r.val, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ r.isLt) i.isLt⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ r.isLt⟩)
    (fun r hr ↦ Fin.ext (Nat.min_eq_left (Finset.mem_filter.mp hr).2))
    (fun r _ ↦ Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ r.isLt)))
    (fun r hr ↦ by congr 1; exact Fin.ext (Nat.min_eq_left (Finset.mem_filter.mp hr).2).symm)

/-- Algebraic identity expressing `ratW j z` with common denominator
`L^{K_f} * ∏_{r ≤ j} D_r`. -/
theorem ratW_eq_div_poly {d₀ J : ℕ} {rs : RadSystem d₀ J}
    (hL : ∀ x : Fin d₀ → ℝ, 1 ≤ MvPolynomial.aeval x rs.scaleL)
    (j : Fin J) (z : EuclideanSpace ℝ (Fin (d₀ + J))) :
    rs.ratW j z =
      MvPolynomial.aeval (WithLp.ofLp z) (rs.numW j) /
        ((MvPolynomial.aeval (projX z) rs.scaleL) ^ rs.maxFieldPowL *
          ∏ r : Fin (j.val + 1),
            MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD ⟨r.val, by omega⟩)) := by
  set Lx := MvPolynomial.aeval (projX z) rs.scaleL
  have hLx_pos : 0 < Lx := zero_lt_one.trans_le (hL (projX z))
  have hLlift : MvPolynomial.aeval (WithLp.ofLp z) (liftBase J rs.scaleL) = Lx := by
    simp [liftBase_def, MvPolynomial.aeval_rename]; rfl
  have hind : ∀ (m : ℕ) (hm : m < J),
      rs.ratW ⟨m, hm⟩ z =
        MvPolynomial.aeval (WithLp.ofLp z) (rs.numW ⟨m, hm⟩) /
          (Lx ^ rs.maxFieldPowL *
            ∏ r : Fin (m + 1),
              MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD ⟨r.val, by omega⟩)) := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      rw [rs.ratW_eq ⟨m, hm⟩ z, numW, numWRec]
      simp only [hm, ↓reduceDIte]
      let Dprod : ℝ := ∏ r : Fin m,
        MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD ⟨r.val, lt_trans r.isLt hm⟩)
      have hD_ne : ∀ (r : ℕ) (hr : r < J),
          MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD ⟨r, hr⟩) ≠ 0 := fun r hr ↦
        (zero_lt_one.trans_le (rs.one_le_aeval_scriptD hL ⟨r, hr⟩ z)).ne'
      have hDprod_ne : Dprod ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r _ ↦ hD_ne r.val (lt_trans r.isLt hm)
      dsimp only [Dprod] at hDprod_ne
      have hLam_eq : rs.ratLambda ⟨m, hm⟩ z =
          (MvPolynomial.aeval (WithLp.ofLp z)
            (∑ α : Fin d₀,
              MvPolynomial.pderiv (Fin.castAdd J α) (rs.scriptD ⟨m, hm⟩) *
                rs.tildeNumF α * liftBase J rs.scaleL ^ (rs.maxFieldPowL - rs.fieldPowL α) *
                ∏ r : Fin m, rs.scriptD ⟨r.val, lt_trans r.isLt hm⟩) +
          MvPolynomial.aeval (WithLp.ofLp z)
            (∑ i : Fin m,
              MvPolynomial.pderiv (Fin.natAdd d₀ ⟨i.val, lt_trans i.isLt hm⟩)
                (rs.scriptD ⟨m, hm⟩) * numWRec rs i.val *
                ∏ r : Fin m, if i.val < r.val then rs.scriptD ⟨r.val, lt_trans r.isLt hm⟩
                  else 1)) /
            (Lx ^ rs.maxFieldPowL * Dprod) := by
        rw [ratLambda, add_div]; congr 1
        · rw [map_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [map_mul, map_mul, map_mul, map_pow, hLlift, map_prod, tildeF]
          have hle : rs.fieldPowL α ≤ rs.maxFieldPowL := Finset.le_sup (Finset.mem_univ α)
          have hpow : Lx ^ rs.fieldPowL α * Lx ^ (rs.maxFieldPowL - rs.fieldPowL α) =
              Lx ^ rs.maxFieldPowL := by
            rw [← pow_add, Nat.add_sub_cancel' hle]
          change _ * (_ / Lx ^ rs.fieldPowL α) = _
          dsimp only [Dprod]
          field_simp [hLx_pos.ne', hDprod_ne]
          calc MvPolynomial.aeval (WithLp.ofLp z)
                (MvPolynomial.pderiv (Fin.castAdd J α) (rs.scriptD ⟨m, hm⟩)) *
              MvPolynomial.aeval (WithLp.ofLp z) (rs.tildeNumF α) * Lx ^ rs.maxFieldPowL =
              MvPolynomial.aeval (WithLp.ofLp z)
                (MvPolynomial.pderiv (Fin.castAdd J α) (rs.scriptD ⟨m, hm⟩)) *
              MvPolynomial.aeval (WithLp.ofLp z) (rs.tildeNumF α) *
              (Lx ^ rs.fieldPowL α * Lx ^ (rs.maxFieldPowL - rs.fieldPowL α)) := by rw [hpow]
            _ = _ := by ring
        · rw [map_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hih := ih i.val i.isLt (lt_trans i.isLt hm)
          change _ * rs.ratW ⟨i.val, lt_trans i.isLt hm⟩ z = _
          rw [hih]; dsimp only [numW]
          rw [map_mul, map_mul, map_prod]
          have hsplit : (∏ r : Fin m,
                MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD ⟨r.val, lt_trans r.isLt hm⟩)) =
              (∏ r : Fin (i.val + 1),
                MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD ⟨r.val, by omega⟩)) *
              (∏ r : Fin m, if i.val < r.val then
                MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD ⟨r.val, lt_trans r.isLt hm⟩)
                else 1) :=
            prod_split_le_lt i
              (fun r ↦ MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD ⟨r.val, lt_trans r.isLt hm⟩))
          have hprod_eq : (∏ r : Fin m, MvPolynomial.aeval (WithLp.ofLp z)
              (if i.val < r.val then rs.scriptD ⟨r.val, lt_trans r.isLt hm⟩ else 1)) =
              (∏ r : Fin m, if i.val < r.val then
                MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD ⟨r.val, lt_trans r.isLt hm⟩)
                else 1) := Finset.prod_congr rfl fun r _ ↦ by split_ifs <;> simp
          have hprod_i_ne : (∏ r : Fin (i.val + 1), MvPolynomial.aeval (WithLp.ofLp z)
                (rs.scriptD ⟨r.val, by omega⟩)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun r _ ↦ hD_ne r.val (by omega)
          rw [hprod_eq]
          dsimp only [Dprod]
          field_simp [hLx_pos.ne', hDprod_ne, hprod_i_ne]
          rw [hsplit]; ring
      rw [hLam_eq, map_mul, map_mul, map_add, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        eq_ratCast, Fin.prod_univ_castSucc]
      have hDm_ne : MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD ⟨m, hm⟩) ≠ 0 := hD_ne m hm
      have h4_ne : (4 : ℝ) ≠ 0 := by norm_num
      dsimp only [Dprod]
      field_simp [hLx_pos.ne', hDprod_ne, hDm_ne, h4_ne]
      norm_num; ring
  exact hind j.val j.isLt

end RadSystem

end Papers.arxiv_2609_22058
