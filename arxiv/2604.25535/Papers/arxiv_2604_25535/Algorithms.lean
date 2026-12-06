module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Hachem, "The SK model with a sparse
   variance profile: free energy and AMP-based magnetization estimation at high temperature",
   arXiv:2604.25535 (v2), https://arxiv.org/abs/2604.25535. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2604_25535.OverlapFixedPoint

/-!
# Intermediate Cavity, Non-Backtracking, and Polynomial AMP Algorithms

Canonical definitions of the reduced interaction matrices $W_{(A)}$, cavity magnetizations
$m_{(A)}$, the five intermediate iterative schemes ($y^l_{(A)}$, $\tilde{x}^l_{(A)}$,
$\check{x}^l_{(A)}$, $\check{z}^l_{(j)} / \check{z}^k$, and $z^l$), the polynomial state-evolution
recursion $\check{q}^l$, and the class $\mathrm{PL}$ of pseudo-Lipschitz test functions introduced
in Section 2.3 of `arXiv:2604.25535v2`.

## Main declarations

- `Papers.arxiv_2604_25535.zeroRowsCols`, `cavityMag`: reduced matrix $W_{(A)}$ with rows and
  columns in $A$ zeroed out, and reduced magnetization $m_{(A)} \in [-1, 1]^n$ (`0` on $A$).
- `Papers.arxiv_2604_25535.yIter`: path-of-indices cavity iterates $y^l_{(A)}$ initialized at
  $m_{(A)}$ (`arxiv.tex`, lines 1015--1057).
- `Papers.arxiv_2604_25535.txIter`: path-of-indices iterates $\tilde{x}^l_{(A)}$ with activation
  `skTanh h` initialized at $\mathrm{Tanh}(0)$ (Equation (15), lines 1059--1108).
- `Papers.arxiv_2604_25535.cxIter`: path-of-indices iterates $\check{x}^l_{(A)}$ with polynomial
  activation $f$ (Equation (16), lines 1079--1108, 1345--1352).
- `Papers.arxiv_2604_25535.czCavityIter`, `czIter`: non-backtracking (NB) iterates
  $\check{z}^l_{(j)}$ and terminal iterate $\check{z}^k$ (`arxiv.tex`, lines 1110--1123).
- `Papers.arxiv_2604_25535.ampZIter`: polynomial AMP iterates $z^l$ (Equation (17), lines
  1124--1131).
- `Papers.arxiv_2604_25535.cqIterStep`, `cqIter`: polynomial state-evolution variances
  $\check{q}^{l+1} = t S \mathbb{E}[f(\widecheck{X}^l)^2]$ (Equation (18), lines 1215--1218,
  1255, 1257, 1472).
- `Papers.arxiv_2604_25535.IsPseudoLipschitz`: pseudo-Lipschitz function class $\mathrm{PL}$
  (`arxiv.tex`, lines 1154--1164).

## Source correspondence

- Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, `arXiv:2604.25535v2`, Section 2.3
  (`arxiv.tex`, lines 1015--1220, 1345--1357).

## Formalization Notes

- In `arxiv.tex`, displayed Equation (18) (lines 1215--1218) omits the square exponent
  on $f(\widecheck{X}^l)$, writing $\check{q}^{l+1} = t S \mathbb{E} f(\widecheck{X}^l)$, whereas
  the proof of Lemma 10 (lines 1255, 1257) and the proof of Proposition 13 (line 1472) use the
  variance recursion $\check{q}^{l+1} = t S \mathbb{E}[f(\widecheck{X}^l)^2]$. Here `cqIterStep`
  and `cqIter` implement the intended squared recursion; the literal unsquared recursion and its
  counterexample are analyzed in `PolyApprox.lean` and documented in
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2604_25535

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal NNReal BigOperators

/-! ### Reduced interaction matrices $W_{(A)}$ and cavity magnetizations $m_{(A)}$ -/

/-- Matrix $W_{(A)}$ obtained from $W$ by setting all entries in rows $A$ and columns $A$ to zero
(`arxiv.tex`, lines 532--550 and 1076--1077). -/
def zeroRowsCols {n : ℕ} (A : Finset (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i ∈ A ∨ j ∈ A then 0 else W i j

@[simp]
theorem zeroRowsCols_apply {n : ℕ} (A : Finset (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    zeroRowsCols A W i j = if i ∈ A ∨ j ∈ A then 0 else W i j := by rfl

@[simp]
theorem zeroRowsCols_empty {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    zeroRowsCols ∅ W = W := by
  ext i j
  simp [zeroRowsCols]

theorem zeroRowsCols_apply_of_notMem {n : ℕ} {A : Finset (Fin n)}
    (W : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hi : i ∉ A) (hj : j ∉ A) :
    zeroRowsCols A W i j = W i j := by
  simp [zeroRowsCols, hi, hj]

theorem zeroRowsCols_isSymm {n : ℕ} (A : Finset (Fin n)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsSymm) : (zeroRowsCols A W).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, zeroRowsCols_apply]
  by_cases h1 : j ∈ A ∨ i ∈ A
  · have h2 : i ∈ A ∨ j ∈ A := h1.symm
    simp [h1, h2]
  · have h2 : ¬ (i ∈ A ∨ j ∈ A) := fun h ↦ h1 h.symm
    simp [h1, h2, hW.apply j i]

/-- Reduced magnetization vector $m_{(A)} \in [-1, 1]^n$ at $u = 1$: $m_{(A), i} = 0$ for
$i \in A$, and for $i \notin A$ the Gibbs expectation of $\sigma_i$ under $W_{(A)}$ (which agrees
with the reduced Hamiltonian $H_{1, (A)}$ on $A^c$ since spins in $A$ decouple). -/
noncomputable def cavityMag {n : ℕ} (A : Finset (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) : Fin n → ℝ :=
  fun i ↦ if i ∈ A then 0 else skMagnetization (zeroRowsCols A W) h i

theorem cavityMag_def {n : ℕ} (A : Finset (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (i : Fin n) :
    cavityMag A W h i = if i ∈ A then 0 else skMagnetization (zeroRowsCols A W) h i := by rfl

@[simp]
theorem cavityMag_of_mem {n : ℕ} {A : Finset (Fin n)} (W : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) {i : Fin n} (hi : i ∈ A) :
    cavityMag A W h i = 0 := by
  simp [cavityMag_def, hi]

theorem cavityMag_of_notMem {n : ℕ} {A : Finset (Fin n)} (W : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) {i : Fin n} (hi : i ∉ A) :
    cavityMag A W h i = skMagnetization (zeroRowsCols A W) h i := by
  simp [cavityMag_def, hi]

@[simp]
theorem cavityMag_empty {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    cavityMag ∅ W h = skMagnetization W h := by
  ext i
  simp [cavityMag_def]

theorem abs_cavityMag_le_one {n : ℕ} (A : Finset (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (i : Fin n) :
    |cavityMag A W h i| ≤ 1 := by
  rw [cavityMag_def]
  split_ifs
  · simp
  · exact abs_skMagnetization_le_one (zeroRowsCols A W) h i

/-! ### Path-of-indices algorithms: $y^l_{(A)}$, $\tilde{x}^l_{(A)}$, and $\check{x}^l_{(A)}$ -/

/-- Path-of-indices cavity iterates $y^l_{(A)}$ (`arxiv.tex`, lines 1015--1055), with
$y^l_{(A), i} = -h$ for $i \in A$ (so $\mathrm{Tanh}(y^l_{(A), i}) = 0$) and initialized at $l = 1$
from `cavityMag (insert i A) W h`. -/
noncomputable def yIter {n : ℕ} (h : ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Finset (Fin n) → Fin n → ℝ
  | 0, A, i => if i ∈ A then -h else 0
  | 1, A, i => if i ∈ A then -h else (W *ᵥ cavityMag (insert i A) W h) i
  | l + 2, A, i => if i ∈ A then -h else (W *ᵥ (skTanh h ∘ yIter h W (l + 1) (insert i A))) i

private lemma sum_univ_eq_sum_filter_notMem {n : ℕ} (B : Finset (Fin n)) (g : Fin n → ℝ)
    (hg : ∀ r ∈ B, g r = 0) :
    ∑ r : Fin n, g r = ∑ r ∈ Finset.univ.filter (· ∉ B), g r := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∉ B)))]
  intro r _ hr
  have hmem : r ∈ B := by
    by_contra hnot
    exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hnot⟩)
  exact hg r hmem

@[simp]
theorem yIter_of_mem {n : ℕ} (h : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (l : ℕ) {A : Finset (Fin n)} {i : Fin n} (hi : i ∈ A) :
    yIter h W l A i = -h := by
  rcases l with _ | _ | l <;> simp [yIter, hi]

@[simp]
theorem yIter_one_of_notMem {n : ℕ} (h : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    {A : Finset (Fin n)} {i : Fin n} (hi : i ∉ A) :
    yIter h W 1 A i =
      ∑ r ∈ Finset.univ.filter (· ∉ insert i A), W i r * cavityMag (insert i A) W h r := by
  simp only [yIter, hi, ↓reduceIte, Matrix.mulVec, dotProduct]
  exact sum_univ_eq_sum_filter_notMem (insert i A) _ fun r hr ↦ by
    simp [cavityMag_of_mem W h hr]

@[simp]
theorem yIter_succ_succ_of_notMem {n : ℕ} (h : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (l : ℕ) {A : Finset (Fin n)} {i : Fin n} (hi : i ∉ A) :
    yIter h W (l + 2) A i =
      ∑ r ∈ Finset.univ.filter (· ∉ insert i A),
        W i r * skTanh h (yIter h W (l + 1) (insert i A) r) := by
  simp only [yIter, hi, ↓reduceIte, Matrix.mulVec, dotProduct, Function.comp_apply]
  exact sum_univ_eq_sum_filter_notMem (insert i A) _ fun r hr ↦ by
    simp [yIter_of_mem h W (l + 1) hr]

/-- Path-of-indices iterates $\tilde{x}^l_{(A)}$ with activation `skTanh h` initialized from
$\tilde{x}^0_{(A), r} = 0$ for $r \notin A$ (Equation (15), `arxiv.tex`, lines 1059--1108). -/
noncomputable def txIter {n : ℕ} (h : ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Finset (Fin n) → Fin n → ℝ
  | 0, A, i => if i ∈ A then -h else 0
  | l + 1, A, i => if i ∈ A then -h else (W *ᵥ (skTanh h ∘ txIter h W l (insert i A))) i

@[simp]
theorem txIter_of_mem {n : ℕ} (h : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (l : ℕ) {A : Finset (Fin n)} {i : Fin n} (hi : i ∈ A) :
    txIter h W l A i = -h := by
  cases l <;> simp [txIter, hi]

@[simp]
theorem txIter_zero_of_notMem {n : ℕ} (h : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    {A : Finset (Fin n)} {i : Fin n} (hi : i ∉ A) :
    txIter h W 0 A i = 0 := by
  simp [txIter, hi]

@[simp]
theorem txIter_succ_of_notMem {n : ℕ} (h : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (l : ℕ) {A : Finset (Fin n)} {i : Fin n} (hi : i ∉ A) :
    txIter h W (l + 1) A i =
      ∑ r ∈ Finset.univ.filter (· ∉ insert i A),
        W i r * skTanh h (txIter h W l (insert i A) r) := by
  simp only [txIter, hi, ↓reduceIte, Matrix.mulVec, dotProduct, Function.comp_apply]
  exact sum_univ_eq_sum_filter_notMem (insert i A) _ fun r hr ↦ by
    simp [txIter_of_mem h W l hr]

/-- Path-of-indices iterates $\check{x}^l_{(A)}$ with polynomial activation $f$
(Equation (16), `arxiv.tex`, lines 1079--1108 and 1345--1352), with convention
$f(\check{x}^l_{(A), r}) = 0$ for $r \in A$ and $\check{x}^0 = 0$. -/
noncomputable def cxIter {n : ℕ} (f : Polynomial ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Finset (Fin n) → Fin n → ℝ
  | 0, _, _ => 0
  | l + 1, A, i =>
      if i ∈ A then 0
      else ∑ r ∈ Finset.univ.filter (· ∉ insert i A),
        W i r * f.eval (cxIter f W l (insert i A) r)

@[simp]
theorem cxIter_zero {n : ℕ} (f : Polynomial ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Finset (Fin n)) (i : Fin n) :
    cxIter f W 0 A i = 0 := by rfl

@[simp]
theorem cxIter_of_mem {n : ℕ} (f : Polynomial ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (l : ℕ) {A : Finset (Fin n)} {i : Fin n} (hi : i ∈ A) :
    cxIter f W l A i = 0 := by
  cases l <;> simp [cxIter, hi]

@[simp]
theorem cxIter_succ_of_notMem {n : ℕ} (f : Polynomial ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (l : ℕ) {A : Finset (Fin n)} {i : Fin n} (hi : i ∉ A) :
    cxIter f W (l + 1) A i =
      ∑ r ∈ Finset.univ.filter (· ∉ insert i A),
        W i r * f.eval (cxIter f W l (insert i A) r) := by
  simp [cxIter, hi]

/-! ### Non-backtracking (NB) iterates $\check{z}^l_{(j)}, \check{z}^k$ and polynomial AMP $z^l$ -/

/-- Non-backtracking message iterates $\check{z}^l_{(j), i}$ (`arxiv.tex`, lines 1116--1119):
$\check{z}^0_{(j), i} = 0$ and
$\check{z}^{l+1}_{(j), i} = \sum_{r \neq j} W_{ir} f(\check{z}^l_{(i), r})$. -/
noncomputable def czCavityIter {n : ℕ} (f : Polynomial ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Fin n → Fin n → ℝ
  | 0, _, _ => 0
  | l + 1, j, i =>
      ∑ r ∈ Finset.univ.filter (· ≠ j), W i r * f.eval (czCavityIter f W l i r)

@[simp]
theorem czCavityIter_zero {n : ℕ} (f : Polynomial ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (j i : Fin n) :
    czCavityIter f W 0 j i = 0 := by rfl

@[simp]
theorem czCavityIter_succ {n : ℕ} (f : Polynomial ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (l : ℕ) (j i : Fin n) :
    czCavityIter f W (l + 1) j i =
      ∑ r ∈ Finset.univ.filter (· ≠ j), W i r * f.eval (czCavityIter f W l i r) := by rfl

/-- Terminal non-backtracking iterate $\check{z}^k_i = \sum_r W_{ir} f(\check{z}^{k-1}_{(i), r})$
(`arxiv.tex`, lines 1120--1123), with $\check{z}^0 = 0$. -/
noncomputable def czIter {n : ℕ} (f : Polynomial ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Fin n → ℝ
  | 0, _ => 0
  | k + 1, i => ∑ r : Fin n, W i r * f.eval (czCavityIter f W k i r)

@[simp]
theorem czIter_zero {n : ℕ} (f : Polynomial ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    czIter f W 0 i = 0 := by rfl

@[simp]
theorem czIter_succ {n : ℕ} (f : Polynomial ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) (i : Fin n) :
    czIter f W (k + 1) i = ∑ r : Fin n, W i r * f.eval (czCavityIter f W k i r) := by rfl

/-- Entrywise square matrix $W \odot W = [W_{ij}^2]_{i, j \in [n]}$. -/
def hadamardSq {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (W i j) ^ 2

@[simp]
theorem hadamardSq_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    hadamardSq W i j = (W i j) ^ 2 := by rfl

/-- Polynomial AMP iterates $z^l$ (Equation (17), `arxiv.tex`, lines 1124--1131):
$z^0 = 0$, $z^1 = W f(0)$, and
$z^{l+2} = W f(z^{l+1}) - \mathrm{diag}((W \odot W) f'(z^{l+1})) f(z^l)$. -/
noncomputable def ampZIter {n : ℕ} (f : Polynomial ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Fin n → ℝ
  | 0 => 0
  | 1 => W *ᵥ (fun _ ↦ f.eval 0)
  | l + 2 =>
      W *ᵥ (f.eval ∘ ampZIter f W (l + 1)) -
        Matrix.diagonal (hadamardSq W *ᵥ (f.derivative.eval ∘ ampZIter f W (l + 1))) *ᵥ
          (f.eval ∘ ampZIter f W l)

@[simp]
theorem ampZIter_zero {n : ℕ} (f : Polynomial ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    ampZIter f W 0 = 0 := by rfl

@[simp]
theorem ampZIter_one {n : ℕ} (f : Polynomial ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    ampZIter f W 1 = W *ᵥ (fun _ ↦ f.eval 0) := by rfl

@[simp]
theorem ampZIter_succ_succ {n : ℕ} (f : Polynomial ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (l : ℕ) :
    ampZIter f W (l + 2) =
      W *ᵥ (f.eval ∘ ampZIter f W (l + 1)) -
        Matrix.diagonal (hadamardSq W *ᵥ (f.derivative.eval ∘ ampZIter f W (l + 1))) *ᵥ
          (f.eval ∘ ampZIter f W l) := by rfl

/-! ### Polynomial state-evolution variances $\check{q}^l$ and class $\mathrm{PL}$ -/

/-- One step of the polynomial state-evolution variance recursion
$\check{q} \mapsto t S \mathbb{E}[f(\widecheck{X})^2]$ where
$\widecheck{X}_j \sim \mathcal{N}(0, \check{q}_j)$ (`arxiv.tex`, lines 1215--1218, 1255,
1257, 1472). -/
noncomputable def cqIterStep {n : ℕ} (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (f : Polynomial ℝ) (q : Fin n → ℝ) : Fin n → ℝ :=
  t • (S *ᵥ fun j ↦ ∫ ξ, (f.eval (Real.sqrt (q j) * ξ)) ^ 2 ∂gaussianReal 0 1)

theorem cqIterStep_def {n : ℕ} (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (f : Polynomial ℝ) (q : Fin n → ℝ) :
    cqIterStep t S f q =
      t • (S *ᵥ fun j ↦ ∫ ξ, (f.eval (Real.sqrt (q j) * ξ)) ^ 2 ∂gaussianReal 0 1) := by rfl

@[simp]
theorem cqIterStep_apply {n : ℕ} (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (f : Polynomial ℝ) (q : Fin n → ℝ) (i : Fin n) :
    cqIterStep t S f q i =
      t * ∑ j : Fin n, S i j * ∫ ξ, (f.eval (Real.sqrt (q j) * ξ)) ^ 2 ∂gaussianReal 0 1 := by
  simp [cqIterStep_def, Matrix.mulVec, dotProduct]

/-- Polynomial state-evolution sequence $\check{q}^0 = 0$,
$\check{q}^{l+1} = t S \mathbb{E}[f(\widecheck{X}^l)^2]$. -/
noncomputable def cqIter {n : ℕ} (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (f : Polynomial ℝ) : ℕ → Fin n → ℝ
  | 0 => 0
  | l + 1 => cqIterStep t S f (cqIter t S f l)

@[simp]
theorem cqIter_zero {n : ℕ} (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (f : Polynomial ℝ) :
    cqIter t S f 0 = 0 := by rfl

@[simp]
theorem cqIter_succ {n : ℕ} (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (f : Polynomial ℝ) (l : ℕ) :
    cqIter t S f (l + 1) = cqIterStep t S f (cqIter t S f l) := by rfl

theorem cqIter_nonneg {n : ℕ} {t : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (ht : 0 ≤ t) (hS : ∀ i j : Fin n, 0 ≤ S i j) (f : Polynomial ℝ)
    (l : ℕ) (i : Fin n) :
    0 ≤ cqIter t S f l i := by
  induction l generalizing i with
  | zero => simp
  | succ l _ =>
      rw [cqIter_succ, cqIterStep_apply]
      exact mul_nonneg ht (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hS i j) (integral_nonneg fun _ ↦ sq_nonneg _))

/-- Class $\mathrm{PL}$ of pseudo-Lipschitz test functions (`arxiv.tex`, lines 1154--1164):
continuous functions $\varphi : \mathbb{R} \to \mathbb{R}$ satisfying
$|\varphi(x) - \varphi(y)| \le C |x - y| (1 + |x|^a + |y|^a)$ for some $C > 0$ and integer
$a > 0$. -/
def IsPseudoLipschitz (φ : ℝ → ℝ) : Prop :=
  Continuous φ ∧ ∃ C > 0, ∃ a : ℕ, 0 < a ∧
    ∀ x y : ℝ, |φ x - φ y| ≤ C * |x - y| * (1 + |x| ^ a + |y| ^ a)

theorem isPseudoLipschitz_def (φ : ℝ → ℝ) :
    IsPseudoLipschitz φ =
      (Continuous φ ∧ ∃ C > 0, ∃ a : ℕ, 0 < a ∧
        ∀ x y : ℝ, |φ x - φ y| ≤ C * |x - y| * (1 + |x| ^ a + |y| ^ a)) := by rfl

end Papers.arxiv_2604_25535
