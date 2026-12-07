module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingen Pan, "Strict Optimality of Frequency
   and Distribution Estimation Under Local Differential Privacy", arXiv:2603.11523 (v2),
   https://arxiv.org/abs/2603.11523v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11523.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal and Symmetric LDP Configurations (`arXiv:2603.11523v2`)

This module formalizes Sections 2.4–2.5 of Mingen Pan, *"Strict Optimality of Frequency and
Distribution Estimation Under Local Differential Privacy"* (`arXiv:2603.11523v2`):

## Main declarations
- `ExtremalMechanism`: extremal $\varepsilon$-LDP configuration (`def:extremal`, `def:support_set`,
  Eq. `eq:extremal_matrix_form`), together with `ExtremalMechanism.sum_support_mul_baseProb`
  (`lem:constant_sp`) and `ExtremalMechanism.isLDPMechanism`.
- `SymmetricMechanism`, `symReconMatrix`, and `symEstimator_expectation_and_var`: symmetric
  configurations (`def:sym`, Eq. `eq:sym_fx`) and their exact frequency and distribution
  expectation/variance formulas (`thm:sym_exp_var`).

## Source correspondence
- `usenix.tex` lines 223–268 and 280–320 (`arXiv:2603.11523v2`).

## Formalization Notes
None.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Convexity TauCeti.Probability

namespace Papers.arxiv_2603_11523

section ExtremalAndSymmetricConfigs

variable {d m n : ℕ}

private lemma sum_mul_sum_swap_cfg {m d : ℕ} (a : Fin m → ℝ) (P : Matrix (Fin m) (Fin d) ℝ)
    (v : Fin d → ℝ) :
    ∑ o : Fin m, a o * ∑ x' : Fin d, P o x' * v x' =
      ∑ x' : Fin d, (∑ o : Fin m, a o * P o x') * v x' := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun o _ ↦ by ring

/-- An extremal $\varepsilon$-LDP mechanism (`def:extremal`, `def:support_set`,
`eq:extremal_matrix_form`): each output $o \in \mathrm{Fin}\,m$ has a base probability
`baseProb o ≥ 0` and binary support row `supportMat o x ∈ {0, 1}` such that
$P_{o, x} = p_o ((e^\varepsilon - 1) S_{o, x} + 1)$. -/
structure ExtremalMechanism (P : Matrix (Fin m) (Fin d) ℝ) (ε : ℝ) where
  /-- Base probability $p_o \ge 0$ of output $o \in \mathrm{Fin}\,m$. -/
  baseProb : Fin m → ℝ
  /-- Binary support matrix $S_{o, x} \in \{0, 1\}$. -/
  supportMat : Matrix (Fin m) (Fin d) ℝ
  /-- Every base probability is nonnegative. -/
  baseProb_nonneg : ∀ o, 0 ≤ baseProb o
  /-- Every entry of the support matrix lies in $\{0, 1\}$. -/
  supportMat_binary : ∀ o x, supportMat o x = 0 ∨ supportMat o x = 1
  /-- Matrix decomposition $P = P_O [(e^\varepsilon - 1) S + J]$. -/
  matrix_eq : P = Matrix.diagonal baseProb *
    ((Real.exp ε - 1) • supportMat + allOnesMat m d)

/-- Entrywise expansion of `ExtremalMechanism.matrix_eq`. -/
lemma ExtremalMechanism.entry_eq {P : Matrix (Fin m) (Fin d) ℝ} {ε : ℝ}
    (E : ExtremalMechanism P ε) (o : Fin m) (x : Fin d) :
    P o x = E.baseProb o * ((Real.exp ε - 1) * E.supportMat o x + 1) := by
  have h := congr_fun (congr_fun E.matrix_eq o) x
  simpa [Matrix.mul_apply, Matrix.diagonal_apply] using h

/-- Binary emission dichotomy $P_{o, x} \in \{p_o, e^\varepsilon p_o\}$ (`def:extremal`). -/
lemma ExtremalMechanism.entry_dichotomy {P : Matrix (Fin m) (Fin d) ℝ} {ε : ℝ}
    (E : ExtremalMechanism P ε) (o : Fin m) (x : Fin d) :
    P o x = E.baseProb o ∨ P o x = Real.exp ε * E.baseProb o := by
  rw [E.entry_eq o x]
  rcases E.supportMat_binary o x with h0 | h1
  · left; simp [h0]
  · right; rw [h1]; ring

/-- Support size $k_o = \sum_x S_{o, x}$ of output $o$ in an extremal mechanism. -/
def ExtremalMechanism.supportSize {P : Matrix (Fin m) (Fin d) ℝ} {ε : ℝ}
    (E : ExtremalMechanism P ε) (o : Fin m) : ℝ :=
  ∑ x : Fin d, E.supportMat o x

/-- Unfolding formula for `ExtremalMechanism.supportSize`. -/
lemma ExtremalMechanism.supportSize_def {P : Matrix (Fin m) (Fin d) ℝ} {ε : ℝ}
    (E : ExtremalMechanism P ε) (o : Fin m) :
    E.supportSize o = ∑ x : Fin d, E.supportMat o x := by rfl

/-- Support sizes are nonnegative. -/
lemma ExtremalMechanism.supportSize_nonneg {P : Matrix (Fin m) (Fin d) ℝ} {ε : ℝ}
    (E : ExtremalMechanism P ε) (o : Fin m) : 0 ≤ E.supportSize o := by
  refine Finset.sum_nonneg fun x _ ↦ ?_
  rcases E.supportMat_binary o x with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Support sizes are bounded above by $d$. -/
lemma ExtremalMechanism.supportSize_le_card {P : Matrix (Fin m) (Fin d) ℝ} {ε : ℝ}
    (E : ExtremalMechanism P ε) (o : Fin m) : E.supportSize o ≤ d := by
  calc
    E.supportSize o = ∑ x : Fin d, E.supportMat o x := E.supportSize_def o
    _ ≤ ∑ _x : Fin d, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ by
      rcases E.supportMat_binary o x with h0 | h1
      · simp [h0]
      · simp [h1]
    _ = d := by simp

/-- Each extremal support size $k_o$ is the cast of a natural number $k_{\mathbb{N}} \le d$. -/
lemma ExtremalMechanism.supportSize_eq_natCast {P : Matrix (Fin m) (Fin d) ℝ} {ε : ℝ}
    (E : ExtremalMechanism P ε) (o : Fin m) :
    ∃ k : ℕ, k ≤ d ∧ E.supportSize o = (k : ℝ) := by
  refine ⟨(Finset.univ.filter fun x : Fin d ↦ E.supportMat o x = 1).card, ?_, ?_⟩
  · exact (Finset.card_le_univ _).trans (by simp)
  · rw [ExtremalMechanism.supportSize_def, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases E.supportMat_binary o x with h0 | h1
    · simp [h0]
    · simp [h1]

/-- Squaring entries of a binary support matrix gives the same entry. -/
@[simp]
lemma ExtremalMechanism.supportMat_sq {P : Matrix (Fin m) (Fin d) ℝ} {ε : ℝ}
    (E : ExtremalMechanism P ε) (o : Fin m) (x : Fin d) :
    E.supportMat o x ^ 2 = E.supportMat o x := by
  rcases E.supportMat_binary o x with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Lemma (`lem:constant_sp`, `usenix.tex:252`): In an extremal $\varepsilon$-LDP mechanism with
$\varepsilon \ne 0$, for every input $x \in \mathrm{Fin}\,d$,
$\sum_o S_{o, x} p_o = \frac{1 - \sum_o p_o}{e^\varepsilon - 1}$. -/
theorem ExtremalMechanism.sum_support_mul_baseProb {P : Matrix (Fin m) (Fin d) ℝ} {ε : ℝ}
    (E : ExtremalMechanism P ε) (hP : IsDiscreteMarkovKernel (kernelOfMatrix P))
    (hε : ε ≠ 0) (x : Fin d) :
    ∑ o : Fin m, E.supportMat o x * E.baseProb o =
      (1 - ∑ o : Fin m, E.baseProb o) / (Real.exp ε - 1) := by
  have hexp_ne : Real.exp ε - 1 ≠ 0 := by
    intro h0
    have h1 : Real.exp ε = 1 := sub_eq_zero.mp h0
    exact hε (by simpa using congrArg Real.log h1)
  have hcol : ∑ o : Fin m, P o x = 1 := by simpa using hP.sum_eq_one x
  have hexp : ∑ o : Fin m, P o x =
      (Real.exp ε - 1) * ∑ o : Fin m, E.supportMat o x * E.baseProb o +
        ∑ o : Fin m, E.baseProb o := by
    calc
      ∑ o : Fin m, P o x = ∑ o : Fin m,
          ((Real.exp ε - 1) * (E.supportMat o x * E.baseProb o) + E.baseProb o) := by
        refine Finset.sum_congr rfl fun o _ ↦ ?_
        rw [E.entry_eq o x]; ring
      _ = (Real.exp ε - 1) * ∑ o : Fin m, E.supportMat o x * E.baseProb o +
            ∑ o : Fin m, E.baseProb o := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hcol] at hexp
  exact eq_div_of_mul_eq hexp_ne (by linarith)

/-- An extremal mechanism with $\varepsilon \ge 0$ is $\varepsilon$-pure LDP provided every column
of $P$ sums to $1$. -/
lemma ExtremalMechanism.isLDPMechanism {P : Matrix (Fin m) (Fin d) ℝ} {ε : ℝ}
    (E : ExtremalMechanism P ε) (hcol : ∀ x : Fin d, ∑ o : Fin m, P o x = 1) (hε : 0 ≤ ε) :
    IsLDPMechanism (kernelOfMatrix P) ε := by
  have hexp_ge : 1 ≤ Real.exp ε := Real.one_le_exp hε
  rw [isLDPMechanism_iff]
  refine ⟨?_, ?_⟩
  · rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x o ↦ ?_, fun x ↦ by simpa using hcol x⟩
    rw [kernelOfMatrix_apply, E.entry_eq o x]
    rcases E.supportMat_binary o x with h0 | h1
    · simpa [h0] using E.baseProb_nonneg o
    · rw [h1]; nlinarith [E.baseProb_nonneg o]
  · intro x x' o
    simp only [kernelOfMatrix_apply, E.entry_eq o]
    rcases E.supportMat_binary o x with h0 | h1 <;>
      rcases E.supportMat_binary o x' with h0' | h1'
    · simp only [h0, h0', mul_zero, zero_add, mul_one]
      exact le_mul_of_one_le_left (E.baseProb_nonneg o) hexp_ge
    · simp only [h0, h1', mul_zero, zero_add, mul_one]
      have h_le : 1 ≤ Real.exp ε * Real.exp ε := by nlinarith
      nlinarith [E.baseProb_nonneg o]
    · simp only [h1, h0', mul_one, mul_zero, zero_add]
      nlinarith [E.baseProb_nonneg o]
    · simp only [h1, h1', mul_one]
      have hpos : 0 ≤ E.baseProb o * ((Real.exp ε - 1) + 1) := by
        nlinarith [E.baseProb_nonneg o]
      exact le_mul_of_one_le_left hpos hexp_ge

/-- A symmetric configuration (`def:sym`, `eq:sym_matrix_form`): a perturbation matrix $P$, binary
support matrix $S$, and constants $(p^*, q^*)$ satisfying
$S^T P = (p^* - q^*) I_d + q^* J_{d \times d}$. -/
structure SymmetricMechanism (P : Matrix (Fin m) (Fin d) ℝ) (pStar qStar : ℝ) where
  /-- Binary support matrix $S_{o, x} \in \{0, 1\}$. -/
  supportMat : Matrix (Fin m) (Fin d) ℝ
  /-- Every entry of `supportMat` lies in $\{0, 1\}$. -/
  supportMat_binary : ∀ o x, supportMat o x = 0 ∨ supportMat o x = 1
  /-- Matrix identity $S^T P = (p^* - q^*) I_d + q^* J_d$. -/
  support_prod_eq : Matrix.transpose supportMat * P = (pStar - qStar) • 1 + qStar • allOnesMat d d

/-- Entrywise self-support probability in `SymmetricMechanism` (`def:sym`). -/
lemma SymmetricMechanism.support_col_inner_self {P : Matrix (Fin m) (Fin d) ℝ} {pStar qStar : ℝ}
    (Sym : SymmetricMechanism P pStar qStar) (x : Fin d) :
    ∑ o : Fin m, Sym.supportMat o x * P o x = pStar := by
  have h := congr_fun (congr_fun Sym.support_prod_eq x) x
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- Entrywise cross-support probability for distinct inputs $x \ne x'$ in `SymmetricMechanism`. -/
lemma SymmetricMechanism.support_col_inner_ne {P : Matrix (Fin m) (Fin d) ℝ} {pStar qStar : ℝ}
    (Sym : SymmetricMechanism P pStar qStar) {x x' : Fin d} (hxx' : x ≠ x') :
    ∑ o : Fin m, Sym.supportMat o x * P o x' = qStar := by
  have h := congr_fun (congr_fun Sym.support_prod_eq x) x'
  simpa [Matrix.mul_apply, Matrix.one_apply, hxx'] using h

/-- Reconstruction matrix for a symmetric configuration (Eq. `eq:sym_fx`):
$Q_{x, o} = \frac{S_{o, x} - q^*}{p^* - q^*}$. -/
noncomputable def symReconMatrix (S : Matrix (Fin m) (Fin d) ℝ) (pStar qStar : ℝ) :
    Matrix (Fin d) (Fin m) ℝ :=
  Matrix.of fun x o ↦ (S o x - qStar) / (pStar - qStar)

/-- Entrywise evaluation of `symReconMatrix`. -/
@[simp, grind =]
lemma symReconMatrix_apply (S : Matrix (Fin m) (Fin d) ℝ) (pStar qStar : ℝ) (x : Fin d)
    (o : Fin m) :
    symReconMatrix S pStar qStar x o = (S o x - qStar) / (pStar - qStar) := by rfl

/-- When $p^* \ne q^*$ and columns of $P$ sum to $1$, `symReconMatrix` is an unbiased reconstruction
matrix for any `SymmetricMechanism`. -/
lemma SymmetricMechanism.isUnbiasedRecon_symReconMatrix {P : Matrix (Fin m) (Fin d) ℝ}
    {pStar qStar : ℝ} (Sym : SymmetricMechanism P pStar qStar)
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (hpq : pStar ≠ qStar) :
    IsUnbiasedRecon P (symReconMatrix Sym.supportMat pStar qStar) := by
  have hdiff : pStar - qStar ≠ 0 := sub_ne_zero.mpr hpq
  rw [isUnbiasedRecon_iff]
  ext x x'
  rw [Matrix.mul_apply]
  simp only [symReconMatrix_apply, Matrix.one_apply]
  have hsum : ∑ o : Fin m, P o x' = 1 := by simpa using hP.sum_eq_one x'
  have hSP : ∑ o : Fin m, Sym.supportMat o x * P o x' =
      (if x = x' then pStar - qStar else 0) + qStar := by
    by_cases hxx' : x = x'
    · subst hxx'
      simp [Sym.support_col_inner_self x]
    · simp [hxx', Sym.support_col_inner_ne hxx']
  calc
    ∑ o : Fin m, (Sym.supportMat o x - qStar) / (pStar - qStar) * P o x'
        = (∑ o : Fin m, (Sym.supportMat o x * P o x' - qStar * P o x')) / (pStar - qStar) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun o _ ↦ by ring
    _ = ((∑ o : Fin m, Sym.supportMat o x * P o x') - qStar * ∑ o : Fin m, P o x') /
          (pStar - qStar) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (((if x = x' then pStar - qStar else 0) + qStar) - qStar * 1) / (pStar - qStar) := by
      rw [hSP, hsum]
    _ = if x = x' then 1 else 0 := by
      by_cases hxx' : x = x'
      · simp [hxx', div_self hdiff]
      · simp [hxx']

/-- Theorem (`thm:sym_exp_var`, `usenix.tex:310`): For any `SymmetricMechanism P pStar qStar` with
$p^* \ne q^*$, the symmetric estimator $\mathrm{LN}(P, \mathrm{symReconMatrix})$ is unbiased and
satisfies the exact frequency and distribution variance formulas:
- $\mathrm{Var}(\hat{f}(x)) = \frac{q^*(1-q^*)}{n(p^*-q^*)^2} +
  f(x)\frac{1 - p^* - q^*}{n(p^*-q^*)}$
- $\mathrm{Var}(\hat{\theta}(x)) = \frac{q^*(1-q^*)}{n(p^*-q^*)^2} +
  \theta(x)\frac{1 - p^* - q^*}{n(p^*-q^*)} + \frac{\theta(x) - \theta(x)^2}{n}$. -/
theorem symEstimator_expectation_and_var {P : Matrix (Fin m) (Fin d) ℝ} {pStar qStar : ℝ}
    (Sym : SymmetricMechanism P pStar qStar) (hP : IsDiscreteMarkovKernel (kernelOfMatrix P))
    (hpq : pStar ≠ qStar) (hn : 1 ≤ n) :
    let Q := symReconMatrix Sym.supportMat pStar qStar
    (∀ (X : Fin n → Fin d) (x : Fin d),
      (∫ O, linearEstimator Q O x ∂clientResponseMeasure hP X = empiricalFreq X x) ∧
      Var[fun O ↦ linearEstimator Q O x; clientResponseMeasure hP X] =
        (qStar * (1 - qStar)) / ((n : ℝ) * (pStar - qStar) ^ 2) +
          empiricalFreq X x * ((1 - pStar - qStar) / ((n : ℝ) * (pStar - qStar)))) ∧
    (∀ (θ : StdSimplex NNReal (Fin d)) (x : Fin d),
      (∫ O, linearEstimator Q O x ∂distResponseMeasure hP θ n = (θ.weights x : ℝ)) ∧
      Var[fun O ↦ linearEstimator Q O x; distResponseMeasure hP θ n] =
        (qStar * (1 - qStar)) / ((n : ℝ) * (pStar - qStar) ^ 2) +
          (θ.weights x : ℝ) * ((1 - pStar - qStar) / ((n : ℝ) * (pStar - qStar))) +
          ((θ.weights x : ℝ) - ((θ.weights x : ℝ)) ^ 2) / (n : ℝ)) := by
  intro Q
  have hQ : IsUnbiasedRecon P Q := Sym.isUnbiasedRecon_symReconMatrix hP hpq
  have hQP_id : IsUnbiasedRecon (perturbMatrix (kernelOfMatrix P)) Q := by
    rw [perturbMatrix_kernelOfMatrix]; exact hQ
  have hdiff : pStar - qStar ≠ 0 := sub_ne_zero.mpr hpq
  have hhadamard : ∀ (v : Fin d → ℝ) (hv : ∑ x' : Fin d, v x' = 1) (x : Fin d),
      Matrix.mulVec (hadamardSq Q * P) v x =
        (qStar ^ 2 + (1 - 2 * qStar) * ((pStar - qStar) * v x + qStar)) / (pStar - qStar) ^ 2 := by
    intro v hv x
    have hS_sq : ∀ o : Fin m, (Q x o) ^ 2 =
        ((1 - 2 * qStar) * Sym.supportMat o x + qStar ^ 2) / (pStar - qStar) ^ 2 := by
      intro o
      simp only [Q, symReconMatrix_apply]
      rcases Sym.supportMat_binary o x with h0 | h1
      · simp [h0]; field_simp [hdiff]
      · simp [h1]; field_simp [hdiff]; ring
    have hSP_v : ∑ o : Fin m, Sym.supportMat o x * (∑ x' : Fin d, P o x' * v x') =
        (pStar - qStar) * v x + qStar := by
      calc
        ∑ o : Fin m, Sym.supportMat o x * ∑ x' : Fin d, P o x' * v x'
            = ∑ x' : Fin d, (∑ o : Fin m, Sym.supportMat o x * P o x') * v x' :=
          sum_mul_sum_swap_cfg (fun o ↦ Sym.supportMat o x) P v
        _ = ∑ x' : Fin d, ((if x = x' then pStar - qStar else 0) + qStar) * v x' := by
          refine Finset.sum_congr rfl fun x' _ ↦ ?_
          by_cases hxx' : x = x'
          · subst hxx'
            simp [Sym.support_col_inner_self x]
          · simp [hxx', Sym.support_col_inner_ne hxx']
        _ = (pStar - qStar) * v x + qStar * ∑ x' : Fin d, v x' := by
          simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
        _ = (pStar - qStar) * v x + qStar := by rw [hv, mul_one]
    have hP_v : ∑ o : Fin m, ∑ x' : Fin d, P o x' * v x' = 1 := by
      rw [Finset.sum_comm]
      calc
        ∑ x' : Fin d, ∑ o : Fin m, P o x' * v x'
            = ∑ x' : Fin d, (∑ o : Fin m, P o x') * v x' :=
          Finset.sum_congr rfl fun x' _ ↦ (Finset.sum_mul _ _ _).symm
        _ = ∑ x' : Fin d, v x' := Finset.sum_congr rfl fun x' _ ↦ by
          have hs : ∑ o : Fin m, P o x' = 1 := by simpa using hP.sum_eq_one x'
          rw [hs, one_mul]
        _ = 1 := hv
    rw [Matrix.mulVec_apply_eq_sum]
    simp only [Matrix.mul_apply, hadamardSq_apply]
    calc
      ∑ x' : Fin d, (∑ o : Fin m, (Q x o) ^ 2 * P o x') * v x'
          = ∑ o : Fin m, (Q x o) ^ 2 * ∑ x' : Fin d, P o x' * v x' := by
        symm
        exact sum_mul_sum_swap_cfg (fun o ↦ (Q x o) ^ 2) P v
      _ = ∑ o : Fin m, (((1 - 2 * qStar) * Sym.supportMat o x + qStar ^ 2) /
            (pStar - qStar) ^ 2) * ∑ x' : Fin d, P o x' * v x' := by
        refine Finset.sum_congr rfl fun o _ ↦ by rw [hS_sq o]
      _ = ∑ o : Fin m, ((1 - 2 * qStar) * (Sym.supportMat o x * ∑ x' : Fin d, P o x' * v x') +
            qStar ^ 2 * ∑ x' : Fin d, P o x' * v x') / (pStar - qStar) ^ 2 := by
        refine Finset.sum_congr rfl fun o _ ↦ by ring
      _ = ((1 - 2 * qStar) * ∑ o : Fin m, Sym.supportMat o x * (∑ x' : Fin d, P o x' * v x') +
            qStar ^ 2 * ∑ o : Fin m, ∑ x' : Fin d, P o x' * v x') / (pStar - qStar) ^ 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (qStar ^ 2 + (1 - 2 * qStar) * ((pStar - qStar) * v x + qStar)) /
            (pStar - qStar) ^ 2 := by
        rw [hSP_v, hP_v, mul_one]; ring
  refine ⟨fun X x ↦ ?_, fun θ x ↦ ?_⟩
  · have hunb := linearEstimator_unbiased_freq hP hQP_id X hn x
    have hvar := var_linearEstimator_freq hP hQP_id X hn x
    rw [perturbMatrix_kernelOfMatrix] at hvar
    rw [hhadamard (empiricalFreq X) (sum_empiricalFreq X hn) x] at hvar
    refine ⟨hunb, hvar.trans ?_⟩
    field_simp [hdiff]; ring
  · obtain ⟨hexp, hvar⟩ := expectation_and_var_linearEstimator_dist hP hQP_id θ hn x
    rw [perturbMatrix_kernelOfMatrix] at hvar
    have hθ_sum : ∑ x' : Fin d, (θ.weights x' : ℝ) = 1 := by exact_mod_cast θ.total_of_fintype
    rw [hhadamard (fun x' ↦ (θ.weights x' : ℝ)) hθ_sum x] at hvar
    refine ⟨hexp, hvar.trans ?_⟩
    field_simp [hdiff]; ring

end ExtremalAndSymmetricConfigs

end Papers.arxiv_2603_11523
