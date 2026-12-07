module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yu Li and Qihang Wang,
"Counterexamples to R-Superlinear Convergence of Cyclic Steepest Descent",
arXiv:2610.00939 (v1), https://arxiv.org/abs/2610.00939. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.SteepestDescent.Benchmarks
public import PaperLib.Optimization.SteepestDescent.Quadratic
public import PaperLib.Optimization.SteepestDescent.RootConvergence

import Mathlib.Algebra.Order.Star.Real

/-!
# Balanced Zig-Zag Counterexamples to R-Superlinear Convergence of Cyclic Steepest Descent

Formalization under standard Lean axioms of the threshold preliminaries, the two-dimensional
balanced zig-zag threshold counterexample, the general two-eigendirection invariant orbit family,
and the higher-dimensional diagonal embedding from Yu Li and Qihang Wang,
*Counterexamples to R-Superlinear Convergence of Cyclic Steepest Descent* (`arXiv:2610.00939v2`):

1. **Threshold formulations and one-dimensional termination**: exact equivalence of the three
   threshold conditions $\lceil(n + 1)/2\rceil \le m$, $(n + 1)/2 \le m$, and $n < 2m$ for all
   natural numbers $n, m$; formalization of the universal $R$-superlinear convergence assertion
   `Optimization.CSDThresholdRSuperlinear` and ICM Conjectures problem `2022-opt-18`
   (`Optimization.UniversalCSDThresholdRSuperlinear`); and exact one-step termination on `Fin 1`,
   yielding `Optimization.csdThresholdRSuperlinear_one`.
2. **Balanced zig-zag threshold counterexample (`n = m = 2`)**: closed-form stepsize, gradient,
   iterate, error, Euclidean norm, and successive error ratio $1/2$ for $A = \mathrm{diag}(1, 3)$,
   $c = 0$, and $x_0 = (1, 1/3)^{\mathsf{T}}$, establishing exact $R$-linear convergence with root
   factor $1/2$ and refuting `Optimization.CSDThresholdRSuperlinear` at $(2, 2)$ as well as
   `Optimization.UniversalCSDThresholdRSuperlinear`.
3. **Two-eigendirection invariant family**: for any positive-definite Hessian $A \succ 0$ with
   orthonormal eigenvectors $u, v$ and eigenvalues $0 < a < b$, any cycle length $m \ge 1$, any
   nonzero scale $t$, and any sign $\sigma \in \{-1, 1\}$, initializing $g_0 = t(u + \sigma v)$
   produces constant recomputed stepsize $2 / (a + b)$, geometric contraction with factor
   $\rho = (b - a) / (b + a) \in (0, 1)$, constant gradient and error norm ratios $\rho$, and exact
   $R$-linear (hence non-$R$-superlinear) convergence of the full gradient and error sequences and
   both cycle-boundary subsequences, together with explicit initialization inhabitation.
4. **Higher-dimensional diagonal embedding**: augmenting $\mathrm{diag}(d_0, d_1)$ ($0 < d_0 < d_1$)
   with positive diagonal entries in dimension $n \ge 2$ and zero extra initial gradient coordinates
   preserves vanishing of those coordinates and embeds the balanced two-eigendirection obstruction
   for every $n \ge 2$ and $m \ge 1$, characterizing universal $R$-superlinear CSD convergence among
   $n \ge 1, m \ge 1$ by $n = 1$.

## Main declarations

- **Threshold preliminaries & one-dimensional base case**:
  `Optimization.csd_threshold_ceil_iff`, `Optimization.csd_threshold_lt_two_mul_iff`,
  `Optimization.csd_threshold_real_iff_lt_two_mul`,
  `Optimization.convergesRSuperlinearlyTo_csdError_iff`,
  `Optimization.convergesRLinearlyWithFactor_csdError_iff`,
  `Optimization.CSDThresholdRSuperlinear`, `Optimization.csdThresholdRSuperlinear_def`,
  `Optimization.csdThresholdRSuperlinear_iff`,
  `Optimization.csdThresholdRSuperlinear_iff_cyclicSteepestDescent`,
  `Optimization.UniversalCSDThresholdRSuperlinear`,
  `Optimization.universalCSDThresholdRSuperlinear_def`,
  `Optimization.universalCSDThresholdRSuperlinear_iff`,
  `Optimization.csd_fin1_terminates_one_step`, `Optimization.csdThresholdRSuperlinear_one`.
- **Two-dimensional threshold counterexample**:
  `Optimization.p5640Matrix`, `Optimization.p5640Matrix_def`,
  `Optimization.p5640Matrix_zero_zero`, `Optimization.p5640Matrix_zero_one`,
  `Optimization.p5640Matrix_one_zero`, `Optimization.p5640Matrix_one_one`,
  `Optimization.p5640Init`, `Optimization.p5640Init_def`,
  `Optimization.p5640Init_ofLp_zero`, `Optimization.p5640Init_ofLp_one`,
  `Optimization.p5640Matrix_posDef`, `Optimization.p5640_minimizer`,
  `Optimization.p5640_grad_zero`, `Optimization.p5640_threshold_eq`,
  `Optimization.p5640_threshold`, `Optimization.p5640_csdGrad_half_pow`,
  `Optimization.p5640_csdGrad`, `Optimization.p5640_cycle_stepsize`,
  `Optimization.p5640_csdStepsize`, `Optimization.p5640_cyclicSteepestDescent_eq_csdError`,
  `Optimization.p5640_csdError_half_pow`, `Optimization.p5640_csdError`,
  `Optimization.p5640_cyclicSteepestDescent`, `Optimization.p5640_norm_csdError`,
  `Optimization.p5640_nonterminating`, `Optimization.p5640_error_ratio`,
  `Optimization.p5640_convergesRLinearlyWithFactor`,
  `Optimization.p5640_not_convergesRSuperlinearlyTo`,
  `Optimization.not_csdThresholdRSuperlinear_two_two`,
  `Optimization.not_universalCSDThresholdRSuperlinear`, `Optimization.thm_p5640`.
- **Two-eigendirection invariant family**:
  `Optimization.invariantOrbitFactor`, `Optimization.invariantOrbitFactor_def`,
  `Optimization.invariantOrbitFactor_self`, `Optimization.invariantOrbitFactor_pos`,
  `Optimization.invariantOrbitFactor_lt_one`, `Optimization.invariantOrbitFactor_mem_Ioo`,
  `Optimization.invariant_orbit_csdGrad`, `Optimization.invariant_orbit_cycle_stepsize`,
  `Optimization.invariant_orbit_csdStepsize`, `Optimization.invariant_orbit_csdError`,
  `Optimization.invariant_orbit_norm_csdGrad`, `Optimization.invariant_orbit_norm_csdError`,
  `Optimization.invariant_orbit_nonterminating`, `Optimization.invariant_orbit_ratios`,
  `Optimization.invariant_orbit_convergesRLinearlyWithFactor_csdGrad`,
  `Optimization.invariant_orbit_convergesRLinearlyWithFactor_csdError`,
  `Optimization.invariant_orbit_convergesRLinearlyWithFactor_cycle_csdGrad`,
  `Optimization.invariant_orbit_convergesRLinearlyWithFactor_cycle_csdError`,
  `Optimization.invariant_orbit_not_convergesRSuperlinearlyTo_csdGrad`,
  `Optimization.invariant_orbit_not_convergesRSuperlinearlyTo_csdError`,
  `Optimization.invariant_orbit_not_convergesRSuperlinearlyTo_cycle_csdGrad`,
  `Optimization.invariant_orbit_not_convergesRSuperlinearlyTo_cycle_csdError`,
  `Optimization.prop_invariant_orbit`,
  `Optimization.quadGrad_quadMinimizer_add_eigenvectors`.
- **Higher-dimensional embedding**:
  `Optimization.csdGrad_diagonal_ofLp_eq_zero_of_init`,
  `Optimization.higher_dim_embedding_obstruction`,
  `Optimization.exists_higher_dim_embedding_init`,
  `Optimization.not_csdThresholdRSuperlinear_of_two_le`,
  `Optimization.csdThresholdRSuperlinear_iff_eq_one`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2610.00939v2`):
- Section 1 & Section 2 (, lines 79–92 and 173–201):
  `csd_threshold_ceil_iff`, `csd_threshold_lt_two_mul_iff`, `CSDThresholdRSuperlinear`,
  `UniversalCSDThresholdRSuperlinear`, `csd_fin1_terminates_one_step`,
  `csdThresholdRSuperlinear_one`.
- Section 3.1,  (`\eqref{eq:p5640-data}`, `\eqref{eq:p5640-gradient}`,
  `\eqref{eq:p5640-error}`, `\eqref{eq:p5640-ratio}`):
  `p5640Matrix`, `p5640Init`, `p5640_csdGrad`, `p5640_csdError`, `p5640_error_ratio`,
  `p5640_convergesRLinearlyWithFactor`, `p5640_not_convergesRSuperlinearlyTo`,
  `not_universalCSDThresholdRSuperlinear`, `thm_p5640`.
- Section 3.1,  (`\eqref{eq:initial-gradient-general}`,
  `\eqref{eq:rho}`, `\eqref{eq:constant-step}`, `\eqref{eq:gradient-orbit}`,
  `\eqref{eq:error-orbit}`, `\eqref{eq:constant-ratios}`):
  `invariantOrbitFactor`, `invariant_orbit_cycle_stepsize`, `invariant_orbit_csdGrad`,
  `invariant_orbit_csdError`, `invariant_orbit_ratios`, `prop_invariant_orbit`,
  `quadGrad_quadMinimizer_add_eigenvectors`.
- Section 3.2, Remark 3.4 (Higher-dimensional embedding, lines 421–430):
  `csdGrad_diagonal_ofLp_eq_zero_of_init`, `higher_dim_embedding_obstruction`,
  `exists_higher_dim_embedding_init`, `not_csdThresholdRSuperlinear_of_two_le`,
  `csdThresholdRSuperlinear_iff_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set

namespace Optimization

/-! ### Threshold formulations and one-dimensional exact termination -/

section ThresholdAndOneDim

/-- For natural numbers `n` and `m`, the integer ceiling threshold `⌈(n + 1) / 2⌉ ≤ m` is
equivalent to the real inequality `(n + 1) / 2 ≤ m`. -/
theorem csd_threshold_ceil_iff (n m : ℕ) :
    Nat.ceil (((n : ℝ) + 1) / 2) ≤ m ↔ ((n : ℝ) + 1) / 2 ≤ (m : ℝ) :=
  Nat.ceil_le

/-- For natural numbers `n` and `m`, the real threshold inequality `(n + 1) / 2 ≤ m` holds if and
only if `n < 2 * m`. -/
theorem csd_threshold_real_iff_lt_two_mul (n m : ℕ) :
    ((n : ℝ) + 1) / 2 ≤ (m : ℝ) ↔ n < 2 * m := by
  constructor
  · intro h
    have h1 : (n : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
    have h2 : ((n + 1 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_mul] using h1
    exact Nat.lt_of_succ_le (Nat.cast_le.mp h2)
  · intro h
    have h1 : n + 1 ≤ 2 * m := Nat.succ_le_of_lt h
    have h2 : ((n + 1 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := Nat.cast_le.mpr h1
    have h3 : (n : ℝ) + 1 ≤ 2 * (m : ℝ) := by simpa [Nat.cast_add, Nat.cast_mul] using h2
    linarith

/-- For natural numbers `n` and `m`, the ceiling threshold `⌈(n + 1) / 2⌉ ≤ m` holds if and only
if `n < 2 * m`. -/
theorem csd_threshold_lt_two_mul_iff (n m : ℕ) :
    Nat.ceil (((n : ℝ) + 1) / 2) ≤ m ↔ n < 2 * m :=
  (csd_threshold_ceil_iff n m).trans (csd_threshold_real_iff_lt_two_mul n m)

/-- Equivalence between $R$-superlinear convergence of the CSD error sequence `csdError A c m x₀` to
`0` and $R$-superlinear convergence of `cyclicSteepestDescent A c m x₀` to `quadMinimizer A c`. -/
theorem convergesRSuperlinearlyTo_csdError_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (m : ℕ) (x₀ : EuclideanSpace ℝ ι) :
    ConvergesRSuperlinearlyTo (csdError A c m x₀) 0 ↔
      ConvergesRSuperlinearlyTo (cyclicSteepestDescent A c m x₀) (quadMinimizer A c) := by
  have heq :
      csdError A c m x₀ = fun k ↦ cyclicSteepestDescent A c m x₀ k - quadMinimizer A c := by
    ext k i
    rw [csdError_def, quadError_def]
  rw [heq, convergesRSuperlinearlyTo_sub_zero_iff]

/-- Equivalence between $R$-linear convergence with factor `ρ` of `csdError A c m x₀` to `0` and of
`cyclicSteepestDescent A c m x₀` to `quadMinimizer A c`. -/
theorem convergesRLinearlyWithFactor_csdError_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (m : ℕ) (x₀ : EuclideanSpace ℝ ι) (ρ : ℝ) :
    ConvergesRLinearlyWithFactor (csdError A c m x₀) 0 ρ ↔
      ConvergesRLinearlyWithFactor (cyclicSteepestDescent A c m x₀) (quadMinimizer A c) ρ := by
  have heq :
      csdError A c m x₀ = fun k ↦ cyclicSteepestDescent A c m x₀ k - quadMinimizer A c := by
    ext k i
    rw [csdError_def, quadError_def]
  rw [heq, convergesRLinearlyWithFactor_sub_zero_iff]

/-- Universal $R$-superlinear convergence of cyclic steepest descent at dimension `n` and cycle
length `m`: for every `n × n` real positive-definite matrix `A`, right-hand side `c`, and initial
point `x₀`, the error sequence `csdError A c m x₀` converges $R$-superlinearly to `0`. -/
def CSDThresholdRSuperlinear (n m : ℕ) : Prop :=
  ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.PosDef →
    ∀ c x₀ : EuclideanSpace ℝ (Fin n), ConvergesRSuperlinearlyTo (csdError A c m x₀) 0

lemma csdThresholdRSuperlinear_def (n m : ℕ) :
    CSDThresholdRSuperlinear n m =
      (∀ (A : Matrix (Fin n) (Fin n) ℝ), A.PosDef →
        ∀ c x₀ : EuclideanSpace ℝ (Fin n), ConvergesRSuperlinearlyTo (csdError A c m x₀) 0) :=
  rfl

@[simp, grind =]
lemma csdThresholdRSuperlinear_iff {n m : ℕ} :
    CSDThresholdRSuperlinear n m ↔
      ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.PosDef →
        ∀ c x₀ : EuclideanSpace ℝ (Fin n), ConvergesRSuperlinearlyTo (csdError A c m x₀) 0 :=
  Iff.rfl

/-- Iterate-level formulation of `CSDThresholdRSuperlinear` in terms of convergence of
`cyclicSteepestDescent A c m x₀` to `quadMinimizer A c`. -/
theorem csdThresholdRSuperlinear_iff_cyclicSteepestDescent {n m : ℕ} :
    CSDThresholdRSuperlinear n m ↔
      ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.PosDef →
        ∀ c x₀ : EuclideanSpace ℝ (Fin n),
          ConvergesRSuperlinearlyTo (cyclicSteepestDescent A c m x₀) (quadMinimizer A c) := by
  simp only [csdThresholdRSuperlinear_iff, convergesRSuperlinearlyTo_csdError_iff]

/-- Universal threshold $R$-superlinear convergence assertion (ICM Conjectures problem
`2022-opt-18`, recording the universal reading of Dai's ICM 2022 survey statement): for every
dimension `n ≥ 1` and cycle length `m ≥ 1` satisfying `⌈(n + 1) / 2⌉ ≤ m`, cyclic steepest descent
converges $R$-superlinearly from every initial point on every positive-definite quadratic. -/
def UniversalCSDThresholdRSuperlinear : Prop :=
  ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → Nat.ceil (((n : ℝ) + 1) / 2) ≤ m →
    CSDThresholdRSuperlinear n m

lemma universalCSDThresholdRSuperlinear_def :
    UniversalCSDThresholdRSuperlinear =
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → Nat.ceil (((n : ℝ) + 1) / 2) ≤ m →
        CSDThresholdRSuperlinear n m) :=
  rfl

@[simp, grind =]
lemma universalCSDThresholdRSuperlinear_iff :
    UniversalCSDThresholdRSuperlinear ↔
      ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → Nat.ceil (((n : ℝ) + 1) / 2) ≤ m →
        CSDThresholdRSuperlinear n m :=
  Iff.rfl

/-- In dimension `n = 1`, cyclic steepest descent on any positive-definite quadratic terminates
after a single update (`k ≥ 1`), reaching `quadMinimizer A c` with zero gradient and zero error. -/
theorem csd_fin1_terminates_one_step {A : Matrix (Fin 1) (Fin 1) ℝ} (hA : A.PosDef)
    (c : EuclideanSpace ℝ (Fin 1)) (m : ℕ) (x₀ : EuclideanSpace ℝ (Fin 1))
    {k : ℕ} (hk : 1 ≤ k) :
    csdGrad A c m x₀ k = 0 ∧
      cyclicSteepestDescent A c m x₀ k = quadMinimizer A c ∧
      csdError A c m x₀ k = 0 :=
  ⟨csdGrad_eq_zero_of_unique hA c m x₀ hk,
    cyclicSteepestDescent_eq_quadMinimizer_of_unique hA c m x₀ hk,
    csdError_eq_zero_of_unique hA c m x₀ hk⟩

/-- Universal $R$-superlinear convergence of cyclic steepest descent holds unconditionally in
dimension `n = 1` for every cycle length `m`. -/
theorem csdThresholdRSuperlinear_one (m : ℕ) : CSDThresholdRSuperlinear 1 m := by
  rw [csdThresholdRSuperlinear_iff]
  intro A hA c x₀
  have hev : csdError A c m x₀ =ᶠ[atTop] fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact (csd_fin1_terminates_one_step hA c m x₀ hk).2.2
  exact (convergesRSuperlinearlyTo_congr hev).mpr (convergesRSuperlinearlyTo_const 0)

end ThresholdAndOneDim

/-! ### Balanced zig-zag threshold counterexample -/

section BalancedZigzagCounterexample

/-- Diagonal positive-definite Hessian $A = \mathrm{diag}(1, 3)$ on $\mathbb{R}^2$ for the minimal
threshold counterexample at $n = m = 2$. -/
noncomputable def p5640Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, 3]

lemma p5640Matrix_def : p5640Matrix = Matrix.diagonal ![1, 3] := rfl

@[simp, grind =]
theorem p5640Matrix_zero_zero : p5640Matrix 0 0 = 1 := by
  simp [p5640Matrix_def]

@[simp, grind =]
theorem p5640Matrix_zero_one : p5640Matrix 0 1 = 0 := by
  simp [p5640Matrix_def]

@[simp, grind =]
theorem p5640Matrix_one_zero : p5640Matrix 1 0 = 0 := by
  simp [p5640Matrix_def]

@[simp, grind =]
theorem p5640Matrix_one_one : p5640Matrix 1 1 = 3 := by
  simp [p5640Matrix_def]

/-- Initial point $x_0 = (1, 1/3)^{\mathsf{T}}$ in `EuclideanSpace ℝ (Fin 2)` generating the
balanced zig-zag trajectory on `p5640Matrix` with right-hand side $c = 0$. -/
noncomputable def p5640Init : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1 / 3]

lemma p5640Init_def : p5640Init = WithLp.toLp 2 ![1, 1 / 3] := rfl

@[simp, grind =]
theorem p5640Init_ofLp_zero : p5640Init.ofLp 0 = 1 := rfl

@[simp, grind =]
theorem p5640Init_ofLp_one : p5640Init.ofLp 1 = 1 / 3 := rfl

/-- Positive definiteness of `p5640Matrix = diag(1, 3)`. -/
theorem p5640Matrix_posDef : p5640Matrix.PosDef := by
  rw [p5640Matrix_def]
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i <;> norm_num

/-- For `p5640Matrix` and `c = 0`, the unique global minimizer is `0`. -/
theorem p5640_minimizer : quadMinimizer p5640Matrix 0 = 0 :=
  quadMinimizer_zero_rhs p5640Matrix

/-- At `p5640Init`, the initial gradient of the homogeneous quadratic defined by `p5640Matrix` is
`(1, 1)`. -/
theorem p5640_grad_zero : quadGrad p5640Matrix 0 p5640Init = WithLp.toLp 2 ![1, 1] := by
  rw [quadGrad_zero_rhs, p5640Matrix_def, p5640Init_def]
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i <;> simp [euclideanLin_diagonal]

/-- In dimension `n = 2`, the ceiling threshold `⌈(2 + 1) / 2⌉` equals `2`. -/
theorem p5640_threshold_eq : Nat.ceil (((2 : ℝ) + 1) / 2) = 2 := by
  refine le_antisymm (Nat.ceil_le.mpr (by norm_num)) ?_
  by_contra hlt
  have hle : Nat.ceil (((2 : ℝ) + 1) / 2) ≤ 1 := by omega
  have hreal := Nat.ceil_le.mp hle
  norm_num at hreal

/-- The pair `(n, m) = (2, 2)` satisfies the cycle-length threshold `⌈(2 + 1) / 2⌉ ≤ 2`. -/
theorem p5640_threshold : Nat.ceil (((2 : ℝ) + 1) / 2) ≤ 2 :=
  p5640_threshold_eq.le

private lemma p5640_exactStepsize_of_balanced {r s : ℝ} (hr : r ≠ 0) (hs : s ^ 2 = 1) :
    quadExactStepsize p5640Matrix (r • WithLp.toLp 2 ![1, s]) = 1 / 2 := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, s]
  have hv : v ≠ 0 := by
    intro h
    have h0 : v.ofLp 0 = 0 := by rw [h]; rfl
    simp [v] at h0
  rw [quadExactStepsize_smul hr, quadExactStepsize_of_ne_zero _ hv, p5640Matrix_def,
    inner_eq_dotProduct_ofLp, inner_euclideanLin_diagonal]
  simp only [v, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [show 1 * 1 + s * s = (2 : ℝ) by nlinarith [hs],
    show 1 * 1 ^ 2 + 3 * s ^ 2 = (4 : ℝ) by nlinarith [hs]]
  norm_num

private lemma two_zpow_neg_natCast_eq_half_pow (k : ℕ) :
    (2 : ℝ) ^ (-(k : ℤ)) = (1 / 2 : ℝ) ^ k := by
  rw [zpow_neg, zpow_natCast, one_div, inv_pow]

/-- Closed-form gradient trajectory of CSD on `p5640Matrix` with `c = 0`, `m = 2`, and initial point
`p5640Init`, written with geometric factor `(1 / 2) ^ k`. -/
theorem p5640_csdGrad_half_pow (k : ℕ) :
    csdGrad p5640Matrix 0 2 p5640Init k =
      ((1 / 2 : ℝ) ^ k) • WithLp.toLp 2 ![1, (-1 : ℝ) ^ k] := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · simpa using p5640_grad_zero
    · have hb := ih (2 * (k / 2)) (Nat.lt_succ_of_le (Nat.mul_div_le k 2))
      have hk := ih k (Nat.lt_succ_self k)
      have hstep : csdStepsize p5640Matrix 0 2 p5640Init k = 1 / 2 := by
        rw [csdStepsize_def, hb]
        exact p5640_exactStepsize_of_balanced (pow_ne_zero _ (by norm_num))
          (by rw [← pow_mul, mul_comm, pow_mul]; norm_num)
      apply WithLp.ofLp_injective 2
      ext i
      rw [p5640Matrix_def] at hstep hk ⊢
      rw [csdGrad_diagonal_succ_ofLp, hstep, hk]
      fin_cases i <;>
        · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
          ring

/-- Closed-form gradient trajectory $g_k = 2^{-k} (1, (-1)^k)^{\mathsf{T}}$ of CSD on `p5640Matrix`
with `c = 0`, `m = 2`, and initial point `p5640Init`. -/
theorem p5640_csdGrad (k : ℕ) :
    csdGrad p5640Matrix 0 2 p5640Init k =
      ((2 : ℝ) ^ (-(k : ℤ))) • WithLp.toLp 2 ![1, (-1 : ℝ) ^ k] := by
  rw [two_zpow_neg_natCast_eq_half_pow, p5640_csdGrad_half_pow]

/-- Every exact steepest-descent stepsize recomputed at a cycle boundary `2 * ℓ` along the
`p5640Matrix` / `p5640Init` trajectory equals `1 / 2`. -/
theorem p5640_cycle_stepsize (ℓ : ℕ) :
    quadExactStepsize p5640Matrix (csdGrad p5640Matrix 0 2 p5640Init (2 * ℓ)) = 1 / 2 := by
  rw [p5640_csdGrad_half_pow]
  exact p5640_exactStepsize_of_balanced (pow_ne_zero _ (by norm_num))
    (by rw [← pow_mul, mul_comm, pow_mul]; norm_num)

/-- Every applied CSD stepsize `csdStepsize p5640Matrix 0 2 p5640Init k` equals `1 / 2`. -/
theorem p5640_csdStepsize (k : ℕ) :
    csdStepsize p5640Matrix 0 2 p5640Init k = 1 / 2 := by
  rw [csdStepsize_def]
  exact p5640_cycle_stepsize (k / 2)

/-- Because `c = 0`, every iterate `cyclicSteepestDescent p5640Matrix 0 2 p5640Init k` coincides
with its error vector `csdError p5640Matrix 0 2 p5640Init k`. -/
theorem p5640_cyclicSteepestDescent_eq_csdError (k : ℕ) :
    cyclicSteepestDescent p5640Matrix 0 2 p5640Init k =
      csdError p5640Matrix 0 2 p5640Init k := by
  rw [csdError_def, quadError_zero_rhs]

/-- Closed-form error trajectory of CSD on `p5640Matrix` with `c = 0`, `m = 2`, and `p5640Init`,
written with geometric factor `(1 / 2) ^ k`. -/
theorem p5640_csdError_half_pow (k : ℕ) :
    csdError p5640Matrix 0 2 p5640Init k =
      ((1 / 2 : ℝ) ^ k) • WithLp.toLp 2 ![1, (-1 : ℝ) ^ k / 3] := by
  apply euclideanLin_injective_of_posDef p5640Matrix_posDef
  rw [← csdGrad_eq_euclideanLin_csdError p5640Matrix_posDef, p5640_csdGrad_half_pow, map_smul]
  congr 1
  apply WithLp.ofLp_injective 2
  ext i
  rw [p5640Matrix_def, euclideanLin_diagonal]
  fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring

/-- Closed-form error trajectory $e_k = 2^{-k} (1, (-1)^k / 3)^{\mathsf{T}}$ of CSD on `p5640Matrix`
with `c = 0`, `m = 2`, and `p5640Init`. -/
theorem p5640_csdError (k : ℕ) :
    csdError p5640Matrix 0 2 p5640Init k =
      ((2 : ℝ) ^ (-(k : ℤ))) • WithLp.toLp 2 ![1, (-1 : ℝ) ^ k / 3] := by
  rw [two_zpow_neg_natCast_eq_half_pow, p5640_csdError_half_pow]

/-- Closed-form iterate trajectory $x_k = 2^{-k} (1, (-1)^k / 3)^{\mathsf{T}}$ of CSD on
`p5640Matrix` with `c = 0`, `m = 2`, and `p5640Init`. -/
theorem p5640_cyclicSteepestDescent (k : ℕ) :
    cyclicSteepestDescent p5640Matrix 0 2 p5640Init k =
      ((2 : ℝ) ^ (-(k : ℤ))) • WithLp.toLp 2 ![1, (-1 : ℝ) ^ k / 3] := by
  rw [p5640_cyclicSteepestDescent_eq_csdError, p5640_csdError]

/-- Exact Euclidean error norm `‖e_k‖ = (√10 / 3) * (1 / 2) ^ k` along the `p5640Matrix` /
`p5640Init` trajectory. -/
theorem p5640_norm_csdError (k : ℕ) :
    ‖csdError p5640Matrix 0 2 p5640Init k‖ = (Real.sqrt 10 / 3) * (1 / 2 : ℝ) ^ k := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, (-1 : ℝ) ^ k / 3]
  have hv_sq : ‖v‖ ^ 2 = 10 / 9 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_dotProduct_ofLp]
    simp only [v, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hsign : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    nlinarith [hsign]
  have hv_norm : ‖v‖ = Real.sqrt 10 / 3 := by
    have h1 : Real.sqrt (‖v‖ ^ 2) = Real.sqrt (10 / 9 : ℝ) := congr_arg Real.sqrt hv_sq
    have h9 : Real.sqrt (9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_sq (norm_nonneg v), Real.sqrt_div (by norm_num), h9] at h1
    exact h1
  rw [p5640_csdError_half_pow, norm_smul, Real.norm_of_nonneg (by positivity), hv_norm, mul_comm]

/-- Every gradient and error vector along the `p5640Matrix` / `p5640Init` CSD trajectory is
nonzero, so the method never terminates finitely. -/
theorem p5640_nonterminating (k : ℕ) :
    csdGrad p5640Matrix 0 2 p5640Init k ≠ 0 ∧ csdError p5640Matrix 0 2 p5640Init k ≠ 0 := by
  have herr_pos : 0 < ‖csdError p5640Matrix 0 2 p5640Init k‖ := by
    rw [p5640_norm_csdError]
    positivity
  have herr_ne : csdError p5640Matrix 0 2 p5640Init k ≠ 0 := norm_pos_iff.mp herr_pos
  refine ⟨?_, herr_ne⟩
  rw [csdGrad_eq_euclideanLin_csdError p5640Matrix_posDef]
  exact mt (euclideanLin_eq_zero_iff_of_posDef p5640Matrix_posDef).mp herr_ne

/-- Constant successive Euclidean error norm ratio `‖e_{k+1}‖ / ‖e_k‖ = 1 / 2` for all `k : ℕ`
along the `p5640Matrix` / `p5640Init` trajectory. -/
theorem p5640_error_ratio (k : ℕ) :
    ‖csdError p5640Matrix 0 2 p5640Init (k + 1)‖ / ‖csdError p5640Matrix 0 2 p5640Init k‖ =
      1 / 2 := by
  have hk_ne : ‖csdError p5640Matrix 0 2 p5640Init k‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (p5640_nonterminating k).2
  have hsucc :
      ‖csdError p5640Matrix 0 2 p5640Init (k + 1)‖ =
        (1 / 2 : ℝ) * ‖csdError p5640Matrix 0 2 p5640Init k‖ := by
    rw [p5640_norm_csdError, p5640_norm_csdError, pow_succ]
    ring
  rw [hsucc, mul_div_cancel_right₀ _ hk_ne]

/-- The CSD error sequence on `p5640Matrix` from `p5640Init` with `m = 2` converges $R$-linearly to
`0` with exact Ortega–Rheinboldt root factor `1 / 2`. -/
theorem p5640_convergesRLinearlyWithFactor :
    ConvergesRLinearlyWithFactor (csdError p5640Matrix 0 2 p5640Init) 0 (1 / 2) := by
  refine convergesRLinearlyWithFactor_zero_of_norm_succ_eq_mul (by norm_num) (by norm_num)
    (norm_ne_zero_iff.mpr (p5640_nonterminating 0).2) fun k ↦ ?_
  rw [p5640_norm_csdError, p5640_norm_csdError, pow_succ]
  ring

/-- The CSD error sequence on `p5640Matrix` from `p5640Init` with `m = 2` does not converge
$R$-superlinearly to `0`. -/
theorem p5640_not_convergesRSuperlinearlyTo :
    ¬ ConvergesRSuperlinearlyTo (csdError p5640Matrix 0 2 p5640Init) 0 :=
  p5640_convergesRLinearlyWithFactor.not_convergesRSuperlinearlyTo

/-- Refutation of universal $R$-superlinear convergence of CSD at the smallest nontrivial dimension
and threshold cycle length `(n, m) = (2, 2)`. -/
theorem not_csdThresholdRSuperlinear_two_two : ¬ CSDThresholdRSuperlinear 2 2 := by
  intro h
  exact p5640_not_convergesRSuperlinearlyTo (h p5640Matrix p5640Matrix_posDef 0 p5640Init)

/-- Refutation of the universal threshold $R$-superlinear convergence assertion
`UniversalCSDThresholdRSuperlinear` (ICM Conjectures problem `2022-opt-18`). -/
theorem not_universalCSDThresholdRSuperlinear : ¬ UniversalCSDThresholdRSuperlinear := by
  intro h
  exact not_csdThresholdRSuperlinear_two_two
    (h 2 2 (by omega) (by omega) p5640_threshold)

/-- Complete threshold counterexample at `(n, m) = (2, 2)`: `p5640Matrix` is positive definite,
`m = 2` satisfies `⌈(2 + 1) / 2⌉ ≤ 2`, every recomputed CSD stepsize is `1 / 2`, the gradient and
error trajectories follow the exact closed forms `2^{-k} (1, (-1)^k)` and `2^{-k} (1, (-1)^k / 3)`
without terminating, every error ratio equals `1 / 2`, the error converges $R$-linearly with exact
factor `1 / 2` and fails $R$-superlinear convergence, and `UniversalCSDThresholdRSuperlinear` is
false. -/
theorem thm_p5640 :
    p5640Matrix.PosDef ∧
      Nat.ceil (((2 : ℝ) + 1) / 2) ≤ 2 ∧
      (∀ ℓ : ℕ, quadExactStepsize p5640Matrix (csdGrad p5640Matrix 0 2 p5640Init (2 * ℓ)) =
        1 / 2) ∧
      (∀ k : ℕ, csdGrad p5640Matrix 0 2 p5640Init k =
        ((2 : ℝ) ^ (-(k : ℤ))) • WithLp.toLp 2 ![1, (-1 : ℝ) ^ k]) ∧
      (∀ k : ℕ,
        cyclicSteepestDescent p5640Matrix 0 2 p5640Init k =
            csdError p5640Matrix 0 2 p5640Init k ∧
          csdError p5640Matrix 0 2 p5640Init k =
            ((2 : ℝ) ^ (-(k : ℤ))) • WithLp.toLp 2 ![1, (-1 : ℝ) ^ k / 3]) ∧
      (∀ k : ℕ,
        csdGrad p5640Matrix 0 2 p5640Init k ≠ 0 ∧
          csdError p5640Matrix 0 2 p5640Init k ≠ 0) ∧
      (∀ k : ℕ,
        ‖csdError p5640Matrix 0 2 p5640Init (k + 1)‖ /
            ‖csdError p5640Matrix 0 2 p5640Init k‖ = 1 / 2) ∧
      ConvergesRLinearlyWithFactor (csdError p5640Matrix 0 2 p5640Init) 0 (1 / 2) ∧
      ¬ ConvergesRSuperlinearlyTo (csdError p5640Matrix 0 2 p5640Init) 0 ∧
      ¬ UniversalCSDThresholdRSuperlinear :=
  ⟨p5640Matrix_posDef, p5640_threshold, p5640_cycle_stepsize, p5640_csdGrad,
    fun k ↦ ⟨p5640_cyclicSteepestDescent_eq_csdError k, p5640_csdError k⟩,
    p5640_nonterminating, p5640_error_ratio, p5640_convergesRLinearlyWithFactor,
    p5640_not_convergesRSuperlinearlyTo, not_universalCSDThresholdRSuperlinear⟩

end BalancedZigzagCounterexample

/-! ### Two-eigendirection invariant family -/

section InvariantOrbitFamily

/-- Spectral contraction factor $\rho = (b - a) / (b + a)$ for a balanced two-eigendirection
steepest-descent orbit associated with eigenvalues `a` and `b`. -/
noncomputable def invariantOrbitFactor (a b : ℝ) : ℝ :=
  (b - a) / (b + a)

lemma invariantOrbitFactor_def (a b : ℝ) :
    invariantOrbitFactor a b = (b - a) / (b + a) := rfl

@[simp, grind =]
theorem invariantOrbitFactor_self (a : ℝ) : invariantOrbitFactor a a = 0 := by
  simp [invariantOrbitFactor_def]

/-- Strict positivity `0 < invariantOrbitFactor a b` whenever `0 < a < b`. -/
theorem invariantOrbitFactor_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < invariantOrbitFactor a b := by
  rw [invariantOrbitFactor_def]
  exact div_pos (sub_pos.mpr hab) (by linarith)

/-- Strict upper bound `invariantOrbitFactor a b < 1` whenever `0 < a < b`. -/
theorem invariantOrbitFactor_lt_one {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    invariantOrbitFactor a b < 1 := by
  rw [invariantOrbitFactor_def, div_lt_one (by linarith)]
  linarith

/-- For `0 < a < b`, `invariantOrbitFactor a b` lies strictly in the open unit interval `(0, 1)`. -/
theorem invariantOrbitFactor_mem_Ioo {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    invariantOrbitFactor a b ∈ Set.Ioo 0 1 :=
  ⟨invariantOrbitFactor_pos ha hab, invariantOrbitFactor_lt_one ha hab⟩

private lemma sq_eq_one_of_sign {σ : ℝ} (hσ : σ = -1 ∨ σ = 1) : σ ^ 2 = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

private lemma sign_pow_mul_sq_eq_one {σ : ℝ} (hσ : σ = -1 ∨ σ = 1) (k : ℕ) :
    ((-1 : ℝ) ^ k * σ) ^ 2 = 1 := by
  rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, sq_eq_one_of_sign hσ]
  norm_num

private lemma inner_self_orthonormal_linComb {ι : Type*} [Fintype ι]
    {u v : EuclideanSpace ℝ ι} (hu_norm : ‖u‖ = 1) (hv_norm : ‖v‖ = 1)
    (huv_orth : inner ℝ u v = 0) (α β : ℝ) :
    inner ℝ (α • u + β • v) (α • u + β • v) = α ^ 2 + β ^ 2 := by
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm]; norm_num
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv_norm]; norm_num
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm, huv_orth]
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, huu, hvv, huv_orth, hvu]
  ring

private lemma norm_orthonormal_linComb {ι : Type*} [Fintype ι]
    {u v : EuclideanSpace ℝ ι} (hu_norm : ‖u‖ = 1) (hv_norm : ‖v‖ = 1)
    (huv_orth : inner ℝ u v = 0) (α β : ℝ) :
    ‖α • u + β • v‖ = Real.sqrt (α ^ 2 + β ^ 2) := by
  have hsq : ‖α • u + β • v‖ ^ 2 = α ^ 2 + β ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_self_orthonormal_linComb hu_norm hv_norm huv_orth]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma quadExactStepsize_balanced_pair {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} {u v : EuclideanSpace ℝ ι}
    (hu_norm : ‖u‖ = 1) (hv_norm : ‖v‖ = 1) (huv_orth : inner ℝ u v = 0)
    {a b : ℝ} (hu_eig : euclideanLin A u = a • u) (hv_eig : euclideanLin A v = b • v)
    {s τ : ℝ} (hs : s ≠ 0) (hτ : τ ^ 2 = 1) :
    quadExactStepsize A (s • (u + τ • v)) = 2 / (a + b) := by
  let w : EuclideanSpace ℝ ι := u + τ • v
  have hww : inner ℝ w w = 2 := by
    have h := inner_self_orthonormal_linComb hu_norm hv_norm huv_orth 1 τ
    simpa [w, hτ, one_add_one_eq_two] using h
  have hw_ne : w ≠ 0 := by
    intro hw0
    rw [hw0, inner_zero_left] at hww
    norm_num at hww
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm]; norm_num
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv_norm]; norm_num
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm, huv_orth]
  have hwAw : inner ℝ w (euclideanLin A w) = a + b := by
    simp only [w, map_add, map_smul, hu_eig, hv_eig, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, huu, hvv, huv_orth, hvu]
    calc
      a * 1 + a * (τ * 0) + (τ * (b * 0) + τ * (b * (τ * 1))) = a + b * τ ^ 2 := by ring
      _ = a + b := by rw [hτ, mul_one]
  rw [quadExactStepsize_smul hs, quadExactStepsize_of_ne_zero A hw_ne, hww, hwAw]

private lemma balanced_pair_step_update {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} {u v : EuclideanSpace ℝ ι}
    {a b : ℝ} (hab_pos : 0 < a + b)
    (hu_eig : euclideanLin A u = a • u) (hv_eig : euclideanLin A v = b • v)
    (s τ : ℝ) :
    s • (u + τ • v) - (2 / (a + b)) • euclideanLin A (s • (u + τ • v)) =
      (s * invariantOrbitFactor a b) • (u + (-τ) • v) := by
  have hab_ne : b + a ≠ 0 := by linarith
  have hab_ne' : a + b ≠ 0 := by linarith
  have hcu : 1 - 2 / (a + b) * a = invariantOrbitFactor a b := by
    rw [invariantOrbitFactor_def]
    field_simp [hab_ne, hab_ne']
    ring
  have hcv : 1 - 2 / (a + b) * b = -invariantOrbitFactor a b := by
    rw [invariantOrbitFactor_def]
    field_simp [hab_ne, hab_ne']
    ring
  rw [map_smul, map_add, map_smul, hu_eig, hv_eig]
  calc
    s • (u + τ • v) - (2 / (a + b)) • (s • (a • u + τ • (b • v)))
        = (s * (1 - 2 / (a + b) * a)) • u + (s * τ * (1 - 2 / (a + b) * b)) • v := by
          ext i
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
    _ = (s * invariantOrbitFactor a b) • u + (s * τ * (-invariantOrbitFactor a b)) • v := by
          rw [hcu, hcv]
    _ = (s * invariantOrbitFactor a b) • (u + (-τ) • v) := by
          rw [smul_add, smul_smul]
          congr 2
          ring

/-- Closed-form gradient trajectory $g_k = t \rho^k (u + (-1)^k \sigma v)$ along CSD for any
balanced two-eigendirection initialization $g_0 = t(u + \sigma v)$ with $0 < a < b$, $m \ge 1$,
$t \ne 0$, and $\sigma \in \{-1, 1\}$. -/
theorem invariant_orbit_csdGrad {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {u v : EuclideanSpace ℝ (Fin n)} (hu_norm : ‖u‖ = 1) (hv_norm : ‖v‖ = 1)
    (huv_orth : inner ℝ u v = 0) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hu_eig : euclideanLin A u = a • u) (hv_eig : euclideanLin A v = b • v)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ≠ 0) {σ : ℝ} (hσ : σ = -1 ∨ σ = 1)
    {c x₀ : EuclideanSpace ℝ (Fin n)} (hg₀ : quadGrad A c x₀ = t • (u + σ • v)) (k : ℕ) :
    csdGrad A c m x₀ k =
      (t * invariantOrbitFactor a b ^ k) • (u + ((-1 : ℝ) ^ k * σ) • v) := by
  have hm_pos : 0 < m := by omega
  have hρ_pos : 0 < invariantOrbitFactor a b := invariantOrbitFactor_pos ha hab
  have hab_pos : 0 < a + b := by linarith
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · simpa using hg₀
    · have hb_le : m * (k / m) ≤ k := Nat.mul_div_le k m
      have hb := ih (m * (k / m)) (Nat.lt_succ_of_le hb_le)
      have hk := ih k (Nat.lt_succ_self k)
      have hs_ne : t * invariantOrbitFactor a b ^ (m * (k / m)) ≠ 0 :=
        mul_ne_zero ht (pow_ne_zero _ hρ_pos.ne')
      have hstep : csdStepsize A c m x₀ k = 2 / (a + b) := by
        have hdiv : m * (k / m) + k % m = k := Nat.div_add_mod k m
        rw [← hdiv, csdStepsize_cycle_offset hm_pos (k / m) (Nat.mod_lt k hm_pos), hb]
        exact quadExactStepsize_balanced_pair hu_norm hv_norm huv_orth hu_eig hv_eig hs_ne
          (sign_pow_mul_sq_eq_one hσ _)
      rw [csdGrad_succ, hstep, hk, balanced_pair_step_update hab_pos hu_eig hv_eig]
      rw [mul_assoc, ← pow_succ, show -((-1 : ℝ) ^ k * σ) = (-1 : ℝ) ^ (k + 1) * σ by
        rw [pow_succ]; ring]

/-- Every exact steepest-descent stepsize recomputed at a cycle boundary `m * ℓ` along a balanced
two-eigendirection CSD orbit equals `2 / (a + b)`. -/
theorem invariant_orbit_cycle_stepsize {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {u v : EuclideanSpace ℝ (Fin n)} (hu_norm : ‖u‖ = 1) (hv_norm : ‖v‖ = 1)
    (huv_orth : inner ℝ u v = 0) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hu_eig : euclideanLin A u = a • u) (hv_eig : euclideanLin A v = b • v)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ≠ 0) {σ : ℝ} (hσ : σ = -1 ∨ σ = 1)
    {c x₀ : EuclideanSpace ℝ (Fin n)} (hg₀ : quadGrad A c x₀ = t • (u + σ • v)) (ℓ : ℕ) :
    quadExactStepsize A (csdGrad A c m x₀ (m * ℓ)) = 2 / (a + b) := by
  have hρ_pos : 0 < invariantOrbitFactor a b := invariantOrbitFactor_pos ha hab
  rw [invariant_orbit_csdGrad hu_norm hv_norm huv_orth ha hab hu_eig hv_eig hm ht hσ hg₀]
  exact quadExactStepsize_balanced_pair hu_norm hv_norm huv_orth hu_eig hv_eig
    (mul_ne_zero ht (pow_ne_zero _ hρ_pos.ne')) (sign_pow_mul_sq_eq_one hσ _)

/-- Every applied stepsize `csdStepsize A c m x₀ k` along a balanced two-eigendirection CSD orbit
equals `2 / (a + b)`. -/
theorem invariant_orbit_csdStepsize {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {u v : EuclideanSpace ℝ (Fin n)} (hu_norm : ‖u‖ = 1) (hv_norm : ‖v‖ = 1)
    (huv_orth : inner ℝ u v = 0) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hu_eig : euclideanLin A u = a • u) (hv_eig : euclideanLin A v = b • v)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ≠ 0) {σ : ℝ} (hσ : σ = -1 ∨ σ = 1)
    {c x₀ : EuclideanSpace ℝ (Fin n)} (hg₀ : quadGrad A c x₀ = t • (u + σ • v)) (k : ℕ) :
    csdStepsize A c m x₀ k = 2 / (a + b) := by
  have hm_pos : 0 < m := by omega
  rw [← Nat.div_add_mod k m, csdStepsize_cycle_offset hm_pos (k / m) (Nat.mod_lt k hm_pos)]
  exact invariant_orbit_cycle_stepsize hu_norm hv_norm huv_orth ha hab hu_eig hv_eig hm ht hσ hg₀
    (k / m)

/-- Closed-form error trajectory $e_k = t \rho^k (a^{-1} u + (-1)^k \sigma b^{-1} v)$ along a
balanced two-eigendirection CSD orbit for $A \succ 0$. -/
theorem invariant_orbit_csdError {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {u v : EuclideanSpace ℝ (Fin n)} (hu_norm : ‖u‖ = 1) (hv_norm : ‖v‖ = 1)
    (huv_orth : inner ℝ u v = 0) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hu_eig : euclideanLin A u = a • u) (hv_eig : euclideanLin A v = b • v)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ≠ 0) {σ : ℝ} (hσ : σ = -1 ∨ σ = 1)
    {c x₀ : EuclideanSpace ℝ (Fin n)} (hg₀ : quadGrad A c x₀ = t • (u + σ • v)) (k : ℕ) :
    csdError A c m x₀ k =
      (t * invariantOrbitFactor a b ^ k) • (a⁻¹ • u + ((-1 : ℝ) ^ k * σ) • b⁻¹ • v) := by
  have hb : 0 < b := ha.trans hab
  rw [csdError_eq_euclideanLin_inv_csdGrad hA,
    invariant_orbit_csdGrad hu_norm hv_norm huv_orth ha hab hu_eig hv_eig hm ht hσ hg₀,
    map_smul, map_add, map_smul, euclideanLin_inv_of_eigenvector hA ha.ne' hu_eig,
    euclideanLin_inv_of_eigenvector hA hb.ne' hv_eig]

/-- Exact Euclidean gradient norm `‖g_k‖ = |t| * √2 * ρ ^ k` along a balanced two-eigendirection
CSD orbit. -/
theorem invariant_orbit_norm_csdGrad {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {u v : EuclideanSpace ℝ (Fin n)} (hu_norm : ‖u‖ = 1) (hv_norm : ‖v‖ = 1)
    (huv_orth : inner ℝ u v = 0) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hu_eig : euclideanLin A u = a • u) (hv_eig : euclideanLin A v = b • v)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ≠ 0) {σ : ℝ} (hσ : σ = -1 ∨ σ = 1)
    {c x₀ : EuclideanSpace ℝ (Fin n)} (hg₀ : quadGrad A c x₀ = t • (u + σ • v)) (k : ℕ) :
    ‖csdGrad A c m x₀ k‖ = |t| * Real.sqrt 2 * invariantOrbitFactor a b ^ k := by
  have hρ_nn : 0 ≤ invariantOrbitFactor a b ^ k := pow_nonneg (invariantOrbitFactor_pos ha hab).le k
  have hvec : ‖u + ((-1 : ℝ) ^ k * σ) • v‖ = Real.sqrt 2 := by
    have h := norm_orthonormal_linComb hu_norm hv_norm huv_orth 1 ((-1 : ℝ) ^ k * σ)
    simpa [sign_pow_mul_sq_eq_one hσ k, one_add_one_eq_two] using h
  rw [invariant_orbit_csdGrad hu_norm hv_norm huv_orth ha hab hu_eig hv_eig hm ht hσ hg₀,
    norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hρ_nn, hvec]
  ring

/-- Exact Euclidean error norm `‖e_k‖ = |t| * √((a⁻¹)^2 + (b⁻¹)^2) * ρ ^ k` along a balanced
two-eigendirection CSD orbit for $A \succ 0$. -/
theorem invariant_orbit_norm_csdError {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {u v : EuclideanSpace ℝ (Fin n)} (hu_norm : ‖u‖ = 1) (hv_norm : ‖v‖ = 1)
    (huv_orth : inner ℝ u v = 0) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hu_eig : euclideanLin A u = a • u) (hv_eig : euclideanLin A v = b • v)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ≠ 0) {σ : ℝ} (hσ : σ = -1 ∨ σ = 1)
    {c x₀ : EuclideanSpace ℝ (Fin n)} (hg₀ : quadGrad A c x₀ = t • (u + σ • v)) (k : ℕ) :
    ‖csdError A c m x₀ k‖ =
      |t| * Real.sqrt ((a⁻¹) ^ 2 + (b⁻¹) ^ 2) * invariantOrbitFactor a b ^ k := by
  have hρ_nn : 0 ≤ invariantOrbitFactor a b ^ k := pow_nonneg (invariantOrbitFactor_pos ha hab).le k
  have hvec : ‖a⁻¹ • u + ((-1 : ℝ) ^ k * σ) • b⁻¹ • v‖ = Real.sqrt ((a⁻¹) ^ 2 + (b⁻¹) ^ 2) := by
    rw [smul_smul, norm_orthonormal_linComb hu_norm hv_norm huv_orth, mul_pow,
      sign_pow_mul_sq_eq_one hσ k, one_mul]
  rw [invariant_orbit_csdError hA hu_norm hv_norm huv_orth ha hab hu_eig hv_eig hm ht hσ hg₀,
    norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hρ_nn, hvec]
  ring

/-- Every gradient and error iterate along a balanced two-eigendirection CSD orbit is nonzero. -/
theorem invariant_orbit_nonterminating {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {u v : EuclideanSpace ℝ (Fin n)} (hu_norm : ‖u‖ = 1) (hv_norm : ‖v‖ = 1)
    (huv_orth : inner ℝ u v = 0) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hu_eig : euclideanLin A u = a • u) (hv_eig : euclideanLin A v = b • v)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ≠ 0) {σ : ℝ} (hσ : σ = -1 ∨ σ = 1)
    {c x₀ : EuclideanSpace ℝ (Fin n)} (hg₀ : quadGrad A c x₀ = t • (u + σ • v)) (k : ℕ) :
    csdGrad A c m x₀ k ≠ 0 ∧ csdError A c m x₀ k ≠ 0 := by
  have hρ_pos : 0 < invariantOrbitFactor a b := invariantOrbitFactor_pos ha hab
  have ht_pos : 0 < |t| := abs_pos.mpr ht
  have hg_pos : 0 < ‖csdGrad A c m x₀ k‖ := by
    rw [invariant_orbit_norm_csdGrad hu_norm hv_norm huv_orth ha hab hu_eig hv_eig hm ht hσ hg₀]
    positivity
  have he_pos : 0 < ‖csdError A c m x₀ k‖ := by
    rw [invariant_orbit_norm_csdError hA hu_norm hv_norm huv_orth ha hab hu_eig hv_eig hm ht hσ hg₀]
    have hrad : 0 < (a⁻¹) ^ 2 + (b⁻¹) ^ 2 := by positivity
    positivity
  exact ⟨norm_pos_iff.mp hg_pos, norm_pos_iff.mp he_pos⟩

/-- Constant successive gradient and error norm ratios `‖g_{k+1}‖ / ‖g_k‖ = ρ` and
`‖e_{k+1}‖ / ‖e_k‖ = ρ` along a balanced two-eigendirection CSD orbit. -/
theorem invariant_orbit_ratios {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {u v : EuclideanSpace ℝ (Fin n)} (hu_norm : ‖u‖ = 1) (hv_norm : ‖v‖ = 1)
    (huv_orth : inner ℝ u v = 0) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hu_eig : euclideanLin A u = a • u) (hv_eig : euclideanLin A v = b • v)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ≠ 0) {σ : ℝ} (hσ : σ = -1 ∨ σ = 1)
    {c x₀ : EuclideanSpace ℝ (Fin n)} (hg₀ : quadGrad A c x₀ = t • (u + σ • v)) (k : ℕ) :
    ‖csdGrad A c m x₀ (k + 1)‖ / ‖csdGrad A c m x₀ k‖ = invariantOrbitFactor a b ∧
      ‖csdError A c m x₀ (k + 1)‖ / ‖csdError A c m x₀ k‖ = invariantOrbitFactor a b := by
  obtain ⟨hg_ne, he_ne⟩ :=
    invariant_orbit_nonterminating hA hu_norm hv_norm huv_orth ha hab hu_eig hv_eig hm ht hσ hg₀ k
  have hg_succ : ‖csdGrad A c m x₀ (k + 1)‖ = invariantOrbitFactor a b * ‖csdGrad A c m x₀ k‖ := by
    rw [invariant_orbit_norm_csdGrad hu_norm hv_norm huv_orth ha hab hu_eig hv_eig hm ht hσ hg₀,
      invariant_orbit_norm_csdGrad hu_norm hv_norm huv_orth ha hab hu_eig hv_eig hm ht hσ hg₀,
      pow_succ]
    ring
  have he_succ :
      ‖csdError A c m x₀ (k + 1)‖ = invariantOrbitFactor a b * ‖csdError A c m x₀ k‖ := by
    rw [invariant_orbit_norm_csdError hA hu_norm hv_norm huv_orth ha hab hu_eig hv_eig hm ht hσ hg₀,
      invariant_orbit_norm_csdError hA hu_norm hv_norm huv_orth ha hab hu_eig hv_eig hm ht hσ hg₀,
      pow_succ]
    ring
  exact ⟨by rw [hg_succ, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hg_ne)],
    by rw [he_succ, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr he_ne)]⟩

private lemma convergesRLinearlyWithFactor_of_geom_norm {E : Type*} [SeminormedAddCommGroup E]
    {x : ℕ → E} {C ρ : ℝ} (hC : 0 < C) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hnorm : ∀ k, ‖x k‖ = C * ρ ^ k) :
    ConvergesRLinearlyWithFactor x 0 ρ := by
  have hx0 : ‖x 0‖ ≠ 0 := by rw [hnorm 0, pow_zero, mul_one]; exact hC.ne'
  refine convergesRLinearlyWithFactor_zero_of_norm_succ_eq_mul hρ0 hρ1 hx0 fun k ↦ ?_
  rw [hnorm (k + 1), hnorm k, pow_succ]
  ring

/-- The full CSD gradient sequence along a balanced two-eigendirection orbit converges $R$-linearly
to `0` with exact root factor `invariantOrbitFactor a b`. -/
theorem invariant_orbit_convergesRLinearlyWithFactor_csdGrad {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {u v : EuclideanSpace ℝ (Fin n)} (hu_norm : ‖u‖ = 1) (hv_norm : ‖v‖ = 1)
    (huv_orth : inner ℝ u v = 0) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hu_eig : euclideanLin A u = a • u) (hv_eig : euclideanLin A v = b • v)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ≠ 0) {σ : ℝ} (hσ : σ = -1 ∨ σ = 1)
    {c x₀ : EuclideanSpace ℝ (Fin n)} (hg₀ : quadGrad A c x₀ = t • (u + σ • v)) :
    ConvergesRLinearlyWithFactor (csdGrad A c m x₀) 0 (invariantOrbitFactor a b) := by
  have ht_pos : 0 < |t| := abs_pos.mpr ht
  exact convergesRLinearlyWithFactor_of_geom_norm (by positivity)
    (invariantOrbitFactor_pos ha hab) (invariantOrbitFactor_lt_one ha hab)
    (invariant_orbit_norm_csdGrad hu_norm hv_norm huv_orth ha hab hu_eig hv_eig hm ht hσ hg₀)

/-- The full CSD error sequence along a balanced two-eigendirection orbit converges $R$-linearly to
`0` with exact root factor `invariantOrbitFactor a b`. -/
theorem invariant_orbit_convergesRLinearlyWithFactor_csdError {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {u v : EuclideanSpace ℝ (Fin n)} (hu_norm : ‖u‖ = 1) (hv_norm : ‖v‖ = 1)
    (huv_orth : inner ℝ u v = 0) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hu_eig : euclideanLin A u = a • u) (hv_eig : euclideanLin A v = b • v)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ≠ 0) {σ : ℝ} (hσ : σ = -1 ∨ σ = 1)
    {c x₀ : EuclideanSpace ℝ (Fin n)} (hg₀ : quadGrad A c x₀ = t • (u + σ • v)) :
    ConvergesRLinearlyWithFactor (csdError A c m x₀) 0 (invariantOrbitFactor a b) := by
  have ht_pos : 0 < |t| := abs_pos.mpr ht
  have hrad : 0 < (a⁻¹) ^ 2 + (b⁻¹) ^ 2 := by positivity
  exact convergesRLinearlyWithFactor_of_geom_norm (by positivity)
    (invariantOrbitFactor_pos ha hab) (invariantOrbitFactor_lt_one ha hab)
    (invariant_orbit_norm_csdError hA hu_norm hv_norm huv_orth ha hab hu_eig hv_eig hm ht hσ hg₀)

/-- The cycle-boundary gradient subsequence `fun ℓ ↦ csdGrad A c m x₀ (m * ℓ)` along a balanced
two-eigendirection orbit converges $R$-linearly to `0` with exact root factor
`invariantOrbitFactor a b ^ m`. -/
theorem invariant_orbit_convergesRLinearlyWithFactor_cycle_csdGrad {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ}
    {u v : EuclideanSpace ℝ (Fin n)} (hu_norm : ‖u‖ = 1) (hv_norm : ‖v‖ = 1)
    (huv_orth : inner ℝ u v = 0) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hu_eig : euclideanLin A u = a • u) (hv_eig : euclideanLin A v = b • v)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ≠ 0) {σ : ℝ} (hσ : σ = -1 ∨ σ = 1)
    {c x₀ : EuclideanSpace ℝ (Fin n)} (hg₀ : quadGrad A c x₀ = t • (u + σ • v)) :
    ConvergesRLinearlyWithFactor (fun ℓ ↦ csdGrad A c m x₀ (m * ℓ)) 0
      (invariantOrbitFactor a b ^ m) := by
  have ht_pos : 0 < |t| := abs_pos.mpr ht
  have hρ0 : 0 < invariantOrbitFactor a b := invariantOrbitFactor_pos ha hab
  have hρ1 : invariantOrbitFactor a b < 1 := invariantOrbitFactor_lt_one ha hab
  refine convergesRLinearlyWithFactor_of_geom_norm (C := |t| * Real.sqrt 2) (by positivity)
    (pow_pos hρ0 m) (pow_lt_one₀ hρ0.le hρ1 (by omega)) fun ℓ ↦ ?_
  rw [invariant_orbit_norm_csdGrad hu_norm hv_norm huv_orth ha hab hu_eig hv_eig hm ht hσ hg₀,
    pow_mul]

/-- The cycle-boundary error subsequence `fun ℓ ↦ csdError A c m x₀ (m * ℓ)` along a balanced
two-eigendirection orbit converges $R$-linearly to `0` with exact root factor
`invariantOrbitFactor a b ^ m`. -/
theorem invariant_orbit_convergesRLinearlyWithFactor_cycle_csdError {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {u v : EuclideanSpace ℝ (Fin n)} (hu_norm : ‖u‖ = 1) (hv_norm : ‖v‖ = 1)
    (huv_orth : inner ℝ u v = 0) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hu_eig : euclideanLin A u = a • u) (hv_eig : euclideanLin A v = b • v)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ≠ 0) {σ : ℝ} (hσ : σ = -1 ∨ σ = 1)
    {c x₀ : EuclideanSpace ℝ (Fin n)} (hg₀ : quadGrad A c x₀ = t • (u + σ • v)) :
    ConvergesRLinearlyWithFactor (fun ℓ ↦ csdError A c m x₀ (m * ℓ)) 0
      (invariantOrbitFactor a b ^ m) := by
  have ht_pos : 0 < |t| := abs_pos.mpr ht
  have hrad : 0 < (a⁻¹) ^ 2 + (b⁻¹) ^ 2 := by positivity
  have hρ0 : 0 < invariantOrbitFactor a b := invariantOrbitFactor_pos ha hab
  have hρ1 : invariantOrbitFactor a b < 1 := invariantOrbitFactor_lt_one ha hab
  refine convergesRLinearlyWithFactor_of_geom_norm
    (C := |t| * Real.sqrt ((a⁻¹) ^ 2 + (b⁻¹) ^ 2)) (by positivity)
    (pow_pos hρ0 m) (pow_lt_one₀ hρ0.le hρ1 (by omega)) fun ℓ ↦ ?_
  rw [invariant_orbit_norm_csdError hA hu_norm hv_norm huv_orth ha hab hu_eig hv_eig hm ht hσ hg₀,
    pow_mul]

/-- The full CSD gradient sequence along a balanced two-eigendirection orbit does not converge
$R$-superlinearly to `0`. -/
theorem invariant_orbit_not_convergesRSuperlinearlyTo_csdGrad {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ}
    {u v : EuclideanSpace ℝ (Fin n)} (hu_norm : ‖u‖ = 1) (hv_norm : ‖v‖ = 1)
    (huv_orth : inner ℝ u v = 0) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hu_eig : euclideanLin A u = a • u) (hv_eig : euclideanLin A v = b • v)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ≠ 0) {σ : ℝ} (hσ : σ = -1 ∨ σ = 1)
    {c x₀ : EuclideanSpace ℝ (Fin n)} (hg₀ : quadGrad A c x₀ = t • (u + σ • v)) :
    ¬ ConvergesRSuperlinearlyTo (csdGrad A c m x₀) 0 :=
  (invariant_orbit_convergesRLinearlyWithFactor_csdGrad hu_norm hv_norm huv_orth ha hab hu_eig
    hv_eig hm ht hσ hg₀).not_convergesRSuperlinearlyTo

/-- The full CSD error sequence along a balanced two-eigendirection orbit does not converge
$R$-superlinearly to `0`. -/
theorem invariant_orbit_not_convergesRSuperlinearlyTo_csdError {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {u v : EuclideanSpace ℝ (Fin n)} (hu_norm : ‖u‖ = 1) (hv_norm : ‖v‖ = 1)
    (huv_orth : inner ℝ u v = 0) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hu_eig : euclideanLin A u = a • u) (hv_eig : euclideanLin A v = b • v)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ≠ 0) {σ : ℝ} (hσ : σ = -1 ∨ σ = 1)
    {c x₀ : EuclideanSpace ℝ (Fin n)} (hg₀ : quadGrad A c x₀ = t • (u + σ • v)) :
    ¬ ConvergesRSuperlinearlyTo (csdError A c m x₀) 0 :=
  (invariant_orbit_convergesRLinearlyWithFactor_csdError hA hu_norm hv_norm huv_orth ha hab hu_eig
    hv_eig hm ht hσ hg₀).not_convergesRSuperlinearlyTo

/-- The cycle-boundary gradient subsequence `fun ℓ ↦ csdGrad A c m x₀ (m * ℓ)` along a balanced
two-eigendirection orbit does not converge $R$-superlinearly to `0`. -/
theorem invariant_orbit_not_convergesRSuperlinearlyTo_cycle_csdGrad {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ}
    {u v : EuclideanSpace ℝ (Fin n)} (hu_norm : ‖u‖ = 1) (hv_norm : ‖v‖ = 1)
    (huv_orth : inner ℝ u v = 0) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hu_eig : euclideanLin A u = a • u) (hv_eig : euclideanLin A v = b • v)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ≠ 0) {σ : ℝ} (hσ : σ = -1 ∨ σ = 1)
    {c x₀ : EuclideanSpace ℝ (Fin n)} (hg₀ : quadGrad A c x₀ = t • (u + σ • v)) :
    ¬ ConvergesRSuperlinearlyTo (fun ℓ ↦ csdGrad A c m x₀ (m * ℓ)) 0 :=
  (invariant_orbit_convergesRLinearlyWithFactor_cycle_csdGrad hu_norm hv_norm huv_orth ha hab
    hu_eig hv_eig hm ht hσ hg₀).not_convergesRSuperlinearlyTo

/-- The cycle-boundary error subsequence `fun ℓ ↦ csdError A c m x₀ (m * ℓ)` along a balanced
two-eigendirection orbit does not converge $R$-superlinearly to `0`. -/
theorem invariant_orbit_not_convergesRSuperlinearlyTo_cycle_csdError {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {u v : EuclideanSpace ℝ (Fin n)} (hu_norm : ‖u‖ = 1) (hv_norm : ‖v‖ = 1)
    (huv_orth : inner ℝ u v = 0) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hu_eig : euclideanLin A u = a • u) (hv_eig : euclideanLin A v = b • v)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ≠ 0) {σ : ℝ} (hσ : σ = -1 ∨ σ = 1)
    {c x₀ : EuclideanSpace ℝ (Fin n)} (hg₀ : quadGrad A c x₀ = t • (u + σ • v)) :
    ¬ ConvergesRSuperlinearlyTo (fun ℓ ↦ csdError A c m x₀ (m * ℓ)) 0 :=
  (invariant_orbit_convergesRLinearlyWithFactor_cycle_csdError hA hu_norm hv_norm huv_orth ha hab
    hu_eig hv_eig hm ht hσ hg₀).not_convergesRSuperlinearlyTo

/-- **Two-eigendirection invariant CSD family**: for any positive-definite matrix `A` with
orthonormal eigenvectors `u, v` and distinct positive eigenvalues `0 < a < b`, any cycle length
`m ≥ 1`, any `t ≠ 0`, and any sign `σ ∈ {-1, 1}`, initializing `quadGrad A c x₀ = t • (u + σ • v)`
yields contraction factor `ρ = invariantOrbitFactor a b ∈ (0, 1)`, constant cycle-boundary stepsize
`2 / (a + b)`, closed-form gradient and error orbits, nontermination, constant norm ratios `ρ`, and
exact $R$-linear (hence non-$R$-superlinear) convergence of the full gradient sequence, full error
sequence, and both cycle-boundary subsequences. -/
theorem prop_invariant_orbit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {u v : EuclideanSpace ℝ (Fin n)} (hu_norm : ‖u‖ = 1) (hv_norm : ‖v‖ = 1)
    (huv_orth : inner ℝ u v = 0) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hu_eig : euclideanLin A u = a • u) (hv_eig : euclideanLin A v = b • v)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ≠ 0) {σ : ℝ} (hσ : σ = -1 ∨ σ = 1)
    {c x₀ : EuclideanSpace ℝ (Fin n)} (hg₀ : quadGrad A c x₀ = t • (u + σ • v)) :
    invariantOrbitFactor a b ∈ Set.Ioo 0 1 ∧
      (∀ ℓ : ℕ, quadExactStepsize A (csdGrad A c m x₀ (m * ℓ)) = 2 / (a + b)) ∧
      (∀ k : ℕ, csdStepsize A c m x₀ k = 2 / (a + b)) ∧
      (∀ k : ℕ, csdGrad A c m x₀ k =
        (t * invariantOrbitFactor a b ^ k) • (u + ((-1 : ℝ) ^ k * σ) • v)) ∧
      (∀ k : ℕ, csdError A c m x₀ k =
        (t * invariantOrbitFactor a b ^ k) • (a⁻¹ • u + ((-1 : ℝ) ^ k * σ) • b⁻¹ • v)) ∧
      (∀ k : ℕ, csdGrad A c m x₀ k ≠ 0 ∧ csdError A c m x₀ k ≠ 0) ∧
      (∀ k : ℕ,
        ‖csdGrad A c m x₀ (k + 1)‖ / ‖csdGrad A c m x₀ k‖ = invariantOrbitFactor a b ∧
          ‖csdError A c m x₀ (k + 1)‖ / ‖csdError A c m x₀ k‖ = invariantOrbitFactor a b) ∧
      ConvergesRLinearlyWithFactor (csdGrad A c m x₀) 0 (invariantOrbitFactor a b) ∧
      ConvergesRLinearlyWithFactor (csdError A c m x₀) 0 (invariantOrbitFactor a b) ∧
      ConvergesRLinearlyWithFactor (fun ℓ ↦ csdGrad A c m x₀ (m * ℓ)) 0
        (invariantOrbitFactor a b ^ m) ∧
      ConvergesRLinearlyWithFactor (fun ℓ ↦ csdError A c m x₀ (m * ℓ)) 0
        (invariantOrbitFactor a b ^ m) ∧
      ¬ ConvergesRSuperlinearlyTo (csdGrad A c m x₀) 0 ∧
      ¬ ConvergesRSuperlinearlyTo (csdError A c m x₀) 0 ∧
      ¬ ConvergesRSuperlinearlyTo (fun ℓ ↦ csdGrad A c m x₀ (m * ℓ)) 0 ∧
      ¬ ConvergesRSuperlinearlyTo (fun ℓ ↦ csdError A c m x₀ (m * ℓ)) 0 :=
  ⟨invariantOrbitFactor_mem_Ioo ha hab,
    invariant_orbit_cycle_stepsize hu_norm hv_norm huv_orth ha hab hu_eig hv_eig hm ht hσ hg₀,
    invariant_orbit_csdStepsize hu_norm hv_norm huv_orth ha hab hu_eig hv_eig hm ht hσ hg₀,
    invariant_orbit_csdGrad hu_norm hv_norm huv_orth ha hab hu_eig hv_eig hm ht hσ hg₀,
    invariant_orbit_csdError hA hu_norm hv_norm huv_orth ha hab hu_eig hv_eig hm ht hσ hg₀,
    invariant_orbit_nonterminating hA hu_norm hv_norm huv_orth ha hab hu_eig hv_eig hm ht hσ hg₀,
    invariant_orbit_ratios hA hu_norm hv_norm huv_orth ha hab hu_eig hv_eig hm ht hσ hg₀,
    invariant_orbit_convergesRLinearlyWithFactor_csdGrad hu_norm hv_norm huv_orth ha hab hu_eig
      hv_eig hm ht hσ hg₀,
    invariant_orbit_convergesRLinearlyWithFactor_csdError hA hu_norm hv_norm huv_orth ha hab hu_eig
      hv_eig hm ht hσ hg₀,
    invariant_orbit_convergesRLinearlyWithFactor_cycle_csdGrad hu_norm hv_norm huv_orth ha hab
      hu_eig hv_eig hm ht hσ hg₀,
    invariant_orbit_convergesRLinearlyWithFactor_cycle_csdError hA hu_norm hv_norm huv_orth ha hab
      hu_eig hv_eig hm ht hσ hg₀,
    invariant_orbit_not_convergesRSuperlinearlyTo_csdGrad hu_norm hv_norm huv_orth ha hab hu_eig
      hv_eig hm ht hσ hg₀,
    invariant_orbit_not_convergesRSuperlinearlyTo_csdError hA hu_norm hv_norm huv_orth ha hab
      hu_eig hv_eig hm ht hσ hg₀,
    invariant_orbit_not_convergesRSuperlinearlyTo_cycle_csdGrad hu_norm hv_norm huv_orth ha hab
      hu_eig hv_eig hm ht hσ hg₀,
    invariant_orbit_not_convergesRSuperlinearlyTo_cycle_csdError hA hu_norm hv_norm huv_orth ha hab
      hu_eig hv_eig hm ht hσ hg₀⟩

/-- Explicit initialization inhabitation: for any `A.PosDef`, eigenvectors `u, v` of
`euclideanLin A` with positive eigenvalues `a, b`, scalars `t, σ : ℝ`, and right-hand side `c`, the
initial point `x₀ = quadMinimizer A c + t • (a⁻¹ • u + σ • b⁻¹ • v)` satisfies
`quadGrad A c x₀ = t • (u + σ • v)`. -/
theorem quadGrad_quadMinimizer_add_eigenvectors {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {u v : EuclideanSpace ℝ (Fin n)} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu_eig : euclideanLin A u = a • u) (hv_eig : euclideanLin A v = b • v)
    (t σ : ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    quadGrad A c (quadMinimizer A c + t • (a⁻¹ • u + σ • b⁻¹ • v)) = t • (u + σ • v) := by
  rw [quadGrad_def, map_add, euclideanLin_quadMinimizer_of_posDef hA, map_smul, map_add, map_smul,
    map_smul, map_smul, hu_eig, hv_eig, smul_smul a⁻¹ a, inv_mul_cancel₀ ha.ne', one_smul,
    smul_smul b⁻¹ b, inv_mul_cancel₀ hb.ne', one_smul, add_sub_cancel_left]

end InvariantOrbitFamily

/-! ### Higher-dimensional diagonal embedding (Remark 3.4) -/

section HigherDimEmbedding

/-- On any diagonal curvature matrix `Matrix.diagonal d`, any gradient coordinate initialized at `0`
remains `0` across all CSD iterations `k : ℕ`. -/
theorem csdGrad_diagonal_ofLp_eq_zero_of_init {n : ℕ} (d : Fin n → ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (m : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    {i : Fin n} (hi : (quadGrad (Matrix.diagonal d) c x₀).ofLp i = 0) (k : ℕ) :
    (csdGrad (Matrix.diagonal d) c m x₀ k).ofLp i = 0 := by
  induction k with
  | zero => simpa using hi
  | succ k ih => rw [csdGrad_diagonal_succ_ofLp, ih, mul_zero]

private lemma euclideanLin_diagonal_single_one {n : ℕ} (d : Fin n → ℝ) (i : Fin n) :
    euclideanLin (Matrix.diagonal d) (EuclideanSpace.single i (1 : ℝ)) =
      d i • EuclideanSpace.single i (1 : ℝ) := by
  apply WithLp.ofLp_injective 2
  ext j
  rw [euclideanLin_diagonal]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, PiLp.ofLp_single, smul_eq_mul, Pi.single_apply]
  split_ifs with hji
  · subst hji; ring
  · ring

/-- **Higher-dimensional balanced zig-zag embedding**: for any dimension `n ≥ 2`, cycle length
`m ≥ 1`, and positive diagonal vector `d : Fin n → ℝ` with `d 0 < d 1`, initializing CSD on
`Matrix.diagonal d` so the first two gradient coordinates equal `1` and all remaining coordinates
(`i ≥ 2`) vanish preserves vanishing of all coordinates `i ≥ 2` and forces exact $R$-linear (hence
non-$R$-superlinear) error convergence with root factor `invariantOrbitFactor (d 0) (d 1)`. -/
theorem higher_dim_embedding_obstruction {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m)
    {d : Fin n → ℝ} (hd_pos : ∀ i, 0 < d i)
    (hd01 : d ⟨0, by omega⟩ < d ⟨1, by omega⟩)
    {c x₀ : EuclideanSpace ℝ (Fin n)}
    (hg0 : (quadGrad (Matrix.diagonal d) c x₀).ofLp ⟨0, by omega⟩ = 1)
    (hg1 : (quadGrad (Matrix.diagonal d) c x₀).ofLp ⟨1, by omega⟩ = 1)
    (hgi : ∀ i : Fin n, 2 ≤ i.val → (quadGrad (Matrix.diagonal d) c x₀).ofLp i = 0) :
    (Matrix.diagonal d).PosDef ∧
      (∀ k : ℕ, ∀ i : Fin n, 2 ≤ i.val →
        (csdGrad (Matrix.diagonal d) c m x₀ k).ofLp i = 0) ∧
      ConvergesRLinearlyWithFactor (csdError (Matrix.diagonal d) c m x₀) 0
        (invariantOrbitFactor (d ⟨0, by omega⟩) (d ⟨1, by omega⟩)) ∧
      ¬ ConvergesRSuperlinearlyTo (csdError (Matrix.diagonal d) c m x₀) 0 := by
  have hA : (Matrix.diagonal d).PosDef := Matrix.PosDef.diagonal hd_pos
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₁ (1 : ℝ)
  have hi01 : i₀ ≠ i₁ := by
    intro h
    have hv := congr_arg Fin.val h
    simp [i₀, i₁] at hv
  have horth_basis := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)
  have hu_norm : ‖u‖ = 1 := horth_basis.1 i₀
  have hv_norm : ‖v‖ = 1 := horth_basis.1 i₁
  have huv_orth : inner ℝ u v = 0 := horth_basis.2 hi01
  have hu_eig : euclideanLin (Matrix.diagonal d) u = d i₀ • u :=
    euclideanLin_diagonal_single_one d i₀
  have hv_eig : euclideanLin (Matrix.diagonal d) v = d i₁ • v :=
    euclideanLin_diagonal_single_one d i₁
  have hg_init : quadGrad (Matrix.diagonal d) c x₀ = (1 : ℝ) • (u + (1 : ℝ) • v) := by
    apply WithLp.ofLp_injective 2
    ext i
    simp only [u, v, one_smul, PiLp.add_apply, PiLp.ofLp_single, Pi.single_apply]
    rcases Nat.lt_trichotomy i.val 1 with hi0 | hi1 | hi2
    · have hii0 : i = i₀ := Fin.ext (by simp [i₀]; omega)
      rw [hii0]
      simp [i₀, i₁, hg0]
    · have hii1 : i = i₁ := Fin.ext (by simp [i₁]; omega)
      rw [hii1]
      simp [i₀, i₁, hg1]
    · have hne0 : i ≠ i₀ := fun h ↦ by rw [h] at hi2; simp [i₀] at hi2
      have hne1 : i ≠ i₁ := fun h ↦ by rw [h] at hi2; simp [i₁] at hi2
      simp [hne0, hne1, hgi i hi2]
  have hrlin :
      ConvergesRLinearlyWithFactor (csdError (Matrix.diagonal d) c m x₀) 0
        (invariantOrbitFactor (d i₀) (d i₁)) :=
    invariant_orbit_convergesRLinearlyWithFactor_csdError hA hu_norm hv_norm huv_orth (hd_pos i₀)
      hd01 hu_eig hv_eig hm one_ne_zero (Or.inr rfl) hg_init
  refine ⟨hA, fun k i hi ↦ csdGrad_diagonal_ofLp_eq_zero_of_init d c m x₀ (hgi i hi) k,
    hrlin, hrlin.not_convergesRSuperlinearlyTo⟩

/-- Existence of an explicit initial point `x₀` realizing the higher-dimensional balanced initial
gradient `(1, 1, 0, ..., 0)` for any `n ≥ 2`, positive diagonal `d`, and right-hand side `c`. -/
theorem exists_higher_dim_embedding_init {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℝ}
    (hd_pos : ∀ i, 0 < d i) (c : EuclideanSpace ℝ (Fin n)) :
    ∃ x₀ : EuclideanSpace ℝ (Fin n),
      (quadGrad (Matrix.diagonal d) c x₀).ofLp ⟨0, by omega⟩ = 1 ∧
        (quadGrad (Matrix.diagonal d) c x₀).ofLp ⟨1, by omega⟩ = 1 ∧
        ∀ i : Fin n, 2 ≤ i.val → (quadGrad (Matrix.diagonal d) c x₀).ofLp i = 0 := by
  have hA : (Matrix.diagonal d).PosDef := Matrix.PosDef.diagonal hd_pos
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₁ (1 : ℝ)
  have hi01 : i₀ ≠ i₁ := by
    intro h
    have hv := congr_arg Fin.val h
    simp [i₀, i₁] at hv
  let x₀ : EuclideanSpace ℝ (Fin n) :=
    quadMinimizer (Matrix.diagonal d) c + (1 : ℝ) • ((d i₀)⁻¹ • u + (1 : ℝ) • (d i₁)⁻¹ • v)
  have hg : quadGrad (Matrix.diagonal d) c x₀ = (1 : ℝ) • (u + (1 : ℝ) • v) :=
    quadGrad_quadMinimizer_add_eigenvectors hA (hd_pos i₀) (hd_pos i₁)
      (euclideanLin_diagonal_single_one d i₀) (euclideanLin_diagonal_single_one d i₁) 1 1 c
  refine ⟨x₀, ?_, ?_, fun i hi2 ↦ ?_⟩
  · rw [hg]
    simp [u, v, i₀, hi01.symm]
  · rw [hg]
    simp [u, v, i₁, hi01]
  · have hne0 : i ≠ i₀ := fun h ↦ by subst h; simp [i₀] at hi2
    have hne1 : i ≠ i₁ := fun h ↦ by subst h; simp [i₁] at hi2
    rw [hg]
    simp [u, v, hne0, hne1]

/-- Universal $R$-superlinear convergence of cyclic steepest descent fails in every dimension
`n ≥ 2` and at every cycle length `m ≥ 1`. -/
theorem not_csdThresholdRSuperlinear_of_two_le {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ¬ CSDThresholdRSuperlinear n m := by
  let d : Fin n → ℝ := fun i ↦ if i.val = 0 then 1 else 2
  have hd_pos : ∀ i, 0 < d i := by
    intro i
    dsimp [d]
    split_ifs <;> norm_num
  have hd01 : d ⟨0, by omega⟩ < d ⟨1, by omega⟩ := by
    dsimp [d]
    norm_num
  obtain ⟨x₀, hg0, hg1, hgi⟩ := exists_higher_dim_embedding_init hn hd_pos 0
  obtain ⟨hA, _, _, hnot⟩ :=
    higher_dim_embedding_obstruction hn hm hd_pos hd01 hg0 hg1 hgi
  intro hcsd
  exact hnot (hcsd (Matrix.diagonal d) hA 0 x₀)

/-- Exact dimension dichotomy for universal $R$-superlinear convergence of CSD (`n ≥ 1`, `m ≥ 1`):
`CSDThresholdRSuperlinear n m` holds if and only if `n = 1`. -/
theorem csdThresholdRSuperlinear_iff_eq_one {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    CSDThresholdRSuperlinear n m ↔ n = 1 := by
  constructor
  · intro h
    by_contra hne
    exact not_csdThresholdRSuperlinear_of_two_le (by omega) hm h
  · rintro rfl
    exact csdThresholdRSuperlinear_one m

end HigherDimEmbedding

end Optimization
