module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gnankan Landry Regis N'guessan, Bum Jun
   Kim, "Discovering Scaling Exponents with Physics-Informed Müntz-Szász Networks",
   arXiv:2601.22751 (v1), https://arxiv.org/abs/2601.22751. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralSteklovRegularity.SectorMode
public import PaperLib.Geometry.Sphere.ColatitudeChart
public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import Papers.arxiv_2601_22751.Defs
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Physics-Informed Exponent Constraints and Constraint-Aware Wedge Critical Points

This module formalizes the PDE-induced exponent structure, wedge Laplace harmonic degeneracy,
boundary-condition exponent quantization, and constraint-aware critical-point theory of
Gnankan Landry Regis N'guessan and Bum Jun Kim, *Discovering Scaling Exponents with
Physics-Informed Müntz-Szász Networks* (`arXiv:2601.22751v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_22751.singularPoissonSolution`,
  `Papers.arxiv_2601_22751.singularPoissonCoeffs`: exact two-term MSN solution
  $u(x) = \frac{x - x^{\beta + 2}}{(\beta + 1)(\beta + 2)}$ of $-u'' = x^\beta$ with
  homogeneous Dirichlet boundary values on $[0, 1]$.
* `Papers.arxiv_2601_22751.pde_induced_exponent_constraints`: existence in two-term MSN form
  with exponents $(1, \beta + 2)$ and classical uniqueness on $[0, 1]$ for $\beta > -1$.
* `Papers.arxiv_2601_22751.singular_forcing_half_solution`,
  `Papers.arxiv_2601_22751.singular_ode_sqrt_solution`: closed-form exponent discovery
  characterizations for $-u'' = x^{-1/2}$ and $x u'' + \frac{1}{2} u' = 0$.
* `Papers.arxiv_2601_22751.planarPolarLaplacian_rpow_mul`,
  `Papers.arxiv_2601_22751.wedgeHarmonicMode`, `Papers.arxiv_2601_22751.wedgeAnsatz`,
  `Papers.arxiv_2601_22751.msnResidualLoss_wedgeAnsatz_eq_zero`: separable polar Laplacian
  identity $r^{\mu - 2}(\mu^2 \Phi + \Phi'')$ and identically vanishing PDE residual of
  $r^\mu \sin(\mu \theta)$ modes across all exponents $\mu$.
* `Papers.arxiv_2601_22751.wedge_dd_quantization_iff`,
  `Papers.arxiv_2601_22751.wedge_nn_quantization_iff`,
  `Papers.arxiv_2601_22751.wedge_dn_quantization_iff`,
  `Papers.arxiv_2601_22751.wedge_nd_quantization_iff`: Kondratiev exponent quantization across
  all four Dirichlet/Neumann wedge boundary combinations.
* `Papers.arxiv_2601_22751.wedgeConstraintLoss`,
  `Papers.arxiv_2601_22751.hasDerivAt_wedgeConstraintLoss_mu`: weighted trigonometric
  quantization penalty and its exact $\mu_k$-partial derivative $w_k \omega \sin(2 \mu_k \omega)$.
* `Papers.arxiv_2601_22751.wedgeAugmentedLoss`,
  `Papers.arxiv_2601_22751.constraint_aware_critical_points`,
  `Papers.arxiv_2601_22751.wedgeAnsatz_constraint_aware_critical_points`,
  `Papers.arxiv_2601_22751.kondratiev_reentrant_corner_critical_point`: Clarke and Fréchet
  critical-point quantization theorems for the constraint-aware wedge objective and concrete
  $270^\circ$ re-entrant corner instantiation.

## Source correspondence

* `msn_pinn_arxiv.tex`, Section 3.4 and Eq. (13)
  (lines 425–469): `planarPolarLaplacian_rpow_mul`, `wedgeHarmonicMode`, `wedgeAnsatz`,
  `msnResidualLoss_wedgeAnsatz_eq_zero`, `wedgeConstraintLoss`,
  `hasDerivAt_wedgeConstraintLoss_mu`.
* `msn_pinn_arxiv.tex`, Proposition 4.7 (lines 616–624) and
  Appendix E (lines 933–938): `singularPoissonSolution`,
  `singularPoissonCoeffs`, `pde_induced_exponent_constraints`.
* `msn_pinn_arxiv.tex`, Theorem 4.8 (lines 625–636) and
  Appendix F (lines 940–957): `wedgeAugmentedLoss`,
  `constraint_aware_critical_points`, `frechet_constraint_aware_critical_points`,
  `wedgeAnsatz_constraint_aware_critical_points`, `hasDerivAt_wedgeAugmentedLoss_mu`.
* `msn_pinn_arxiv.tex`, Sections 5.1–5.3 (lines 674–745):
  `singular_ode_sqrt_solution`, `reentrant_corner_dd_exponents`,
  `kondratiev_reentrant_corner_critical_point`, `singular_forcing_half_solution`.
* `msn_pinn_arxiv.tex`, Appendix I.8 (lines 1233–1307): `wedge_dd_quantization_iff`,
  `wedge_nn_quantization_iff`, `wedge_dn_quantization_iff`, `wedge_nd_quantization_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_22751

open scoped BigOperators Topology

/-! ### 1. PDE-Induced Exponent Constraints and Singular Differential Equations -/

section SingularPDE

/-- Exact analytical solution $u_\beta(x) = \frac{x - x^{\beta + 2}}{(\beta + 1)(\beta + 2)}$
of the singular Poisson boundary-value problem $-u''(x) = x^\beta$ on $(0, 1]$ with
$u(0) = u(1) = 0$ for $\beta > -1$. At $\beta \in \{-1, -2\}$ real division totalizes the
expression to $0$; all PDE theorems guard $\beta > -1$ explicitly. -/
@[nolint defsWithUnderscore]
noncomputable def singularPoissonSolution (β x : ℝ) : ℝ :=
  (x - x ^ (β + 2)) / ((β + 1) * (β + 2))

/-- Definitional expansion of `singularPoissonSolution`. -/
theorem singularPoissonSolution_def (β : ℝ) :
    singularPoissonSolution β = fun x ↦ (x - x ^ (β + 2)) / ((β + 1) * (β + 2)) := by
  rfl

@[simp]
theorem singularPoissonSolution_apply (β x : ℝ) :
    singularPoissonSolution β x = (x - x ^ (β + 2)) / ((β + 1) * (β + 2)) := by
  rfl

/-- Coefficient pair $\left(\frac{1}{(\beta + 1)(\beta + 2)},
-\frac{1}{(\beta + 1)(\beta + 2)}\right)$ expressing `singularPoissonSolution β` as a two-term
MSN with exponent pair $(1, \beta + 2)$. -/
@[nolint defsWithUnderscore]
noncomputable def singularPoissonCoeffs (β : ℝ) : Fin 2 → ℝ :=
  ![1 / ((β + 1) * (β + 2)), -1 / ((β + 1) * (β + 2))]

/-- Definitional expansion of `singularPoissonCoeffs`. -/
theorem singularPoissonCoeffs_def (β : ℝ) :
    singularPoissonCoeffs β = ![1 / ((β + 1) * (β + 2)), -1 / ((β + 1) * (β + 2))] := by
  rfl

@[simp]
theorem singularPoissonCoeffs_zero (β : ℝ) :
    singularPoissonCoeffs β 0 = 1 / ((β + 1) * (β + 2)) := by
  rfl

@[simp]
theorem singularPoissonCoeffs_one (β : ℝ) :
    singularPoissonCoeffs β 1 = -1 / ((β + 1) * (β + 2)) := by
  rfl

/-- Realization of `singularPoissonSolution β` as the two-term MSN ansatz with exponents
$![1, \beta + 2]$ and coefficients `singularPoissonCoeffs β`. -/
theorem singularPoissonSolution_eq_msnAnsatz (β x : ℝ) :
    singularPoissonSolution β x = msnAnsatz ![1, β + 2] (singularPoissonCoeffs β) x := by
  rw [singularPoissonSolution_apply, msnAnsatz_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, singularPoissonCoeffs_zero,
    singularPoissonCoeffs_one, Real.rpow_one]
  ring

/-- For $\beta > -1$, `singularPoissonSolution β` is continuous on $[0, 1]$. -/
theorem continuousOn_singularPoissonSolution {β : ℝ} (hβ : -1 < β) :
    ContinuousOn (singularPoissonSolution β) (Set.Icc 0 1) := by
  have hμ : ∀ k : Fin 2, 0 ≤ (![1, β + 2] : Fin 2 → ℝ) k := by
    intro k
    fin_cases k
    · simp
    · simp; linarith
  exact (continuousOn_msnAnsatz_Icc hμ (singularPoissonCoeffs β)).congr fun x _ ↦
    singularPoissonSolution_eq_msnAnsatz β x

/-- Homogeneous Dirichlet boundary values $u_\beta(0) = 0$ and $u_\beta(1) = 0$ for
$\beta > -1$. -/
theorem singularPoissonSolution_boundary {β : ℝ} (hβ : -1 < β) :
    singularPoissonSolution β 0 = 0 ∧ singularPoissonSolution β 1 = 0 := by
  have hβ2 : β + 2 ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · simp [singularPoissonSolution_apply, Real.zero_rpow hβ2]
  · simp [singularPoissonSolution_apply]

/-- First and second derivative formulas and pointwise Poisson equation
$-u_\beta''(x) = x^\beta$ on $(0, \infty)$ for $\beta > -1$. -/
theorem neg_deriv_deriv_singularPoissonSolution {β x : ℝ} (hβ : -1 < β) (hx : 0 < x) :
    DifferentiableAt ℝ (singularPoissonSolution β) x ∧
      DifferentiableAt ℝ (deriv (singularPoissonSolution β)) x ∧
      -deriv (deriv (singularPoissonSolution β)) x = x ^ β := by
  have hfun : singularPoissonSolution β = msnAnsatz ![1, β + 2] (singularPoissonCoeffs β) :=
    funext (singularPoissonSolution_eq_msnAnsatz β)
  rw [hfun]
  refine ⟨(hasDerivAt_msnAnsatz _ _ hx).differentiableAt,
    (hasDerivAt_deriv_msnAnsatz _ _ hx).differentiableAt, ?_⟩
  rw [deriv_deriv_msnAnsatz _ _ hx, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, singularPoissonCoeffs_zero,
    singularPoissonCoeffs_one, sub_self, mul_zero, zero_mul, zero_add]
  have hβ1 : β + 1 ≠ 0 := by linarith
  have hβ2 : β + 2 ≠ 0 := by linarith
  have hexp : β + 2 - 2 = β := by ring
  have hexp1 : β + 2 - 1 = β + 1 := by ring
  rw [hexp, hexp1]
  field_simp

private lemma eq_affine_on_Icc_of_deriv_deriv_eq_zero {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Icc 0 1))
    (hw_diff : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ w x)
    (hw_diff2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv w) x)
    (hw_zero : ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv w) x = 0) :
    ∃ c₁ c₂ : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, w x = c₁ * x + c₂ := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hdw_const : ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv w x = deriv w (1 / 2) := fun x hx ↦
    IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
      (fun y hy ↦ (hw_diff2 y hy).differentiableWithinAt) (fun y hy ↦ hw_zero y hy) hx hhalf
  let c₁ : ℝ := deriv w (1 / 2)
  let g : ℝ → ℝ := fun x ↦ w x - c₁ * x
  have hg_diff : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g 0 x := by
    intro x hx
    have hd := (hw_diff x hx).hasDerivAt.sub (((hasDerivAt_id x).const_mul c₁).congr_deriv
      (mul_one c₁))
    exact hd.congr_deriv (by dsimp [c₁]; linarith [hdw_const x hx])
  let c₂ : ℝ := g (1 / 2)
  have hg_const : Set.EqOn w (fun x ↦ c₁ * x + c₂) (Set.Ioo 0 1) := by
    intro x hx
    have hgx : g x = c₂ :=
      IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
        (fun y hy ↦ (hg_diff y hy).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ (hg_diff y hy).deriv) hx hhalf
    dsimp [g] at hgx
    linarith
  have hg_icc : Set.EqOn w (fun x ↦ c₁ * x + c₂) (Set.Icc 0 1) :=
    hg_const.of_subset_closure hw_cont
      ((continuous_const.mul continuous_id).add continuous_const).continuousOn
      Set.Ioo_subset_Icc_self (by rw [closure_Ioo (zero_ne_one' ℝ)])
  exact ⟨c₁, c₂, fun x hx ↦ hg_icc hx⟩

/-- PDE-induced exponent constraint for singular Poisson forcing: when $\beta > -1$, the
Dirichlet problem $-u''(x) = x^\beta$ on $(0, 1]$ with $u(0) = u(1) = 0$ admits an exact
classical solution represented by the two-term MSN with exponents $1$ and $\beta + 2$, and
every continuous function on $[0, 1]$ satisfying $-u''(x) = x^\beta$ on $(0, 1)$ with
$u(0) = u(1) = 0$ coincides on $[0, 1]$ with
$\frac{1}{(\beta + 1)(\beta + 2)} x - \frac{1}{(\beta + 1)(\beta + 2)} x^{\beta + 2}$. -/
theorem pde_induced_exponent_constraints {β : ℝ} (hβ : -1 < β) :
    (ContinuousOn (singularPoissonSolution β) (Set.Icc 0 1) ∧
      singularPoissonSolution β 0 = 0 ∧
      singularPoissonSolution β 1 = 0 ∧
      (∀ x ∈ Set.Ioc (0 : ℝ) 1, -deriv (deriv (singularPoissonSolution β)) x = x ^ β) ∧
      ∀ x : ℝ, singularPoissonSolution β x =
        msnAnsatz ![1, β + 2] (singularPoissonCoeffs β) x) ∧
    ∀ u : ℝ → ℝ,
      ContinuousOn u (Set.Icc 0 1) →
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ u x) →
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv u) x) →
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, -deriv (deriv u) x = x ^ β) →
      u 0 = 0 → u 1 = 0 →
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        u x = (1 / ((β + 1) * (β + 2))) * x + (-1 / ((β + 1) * (β + 2))) * x ^ (β + 2) := by
  have hbd := singularPoissonSolution_boundary hβ
  refine ⟨⟨continuousOn_singularPoissonSolution hβ, hbd.1, hbd.2,
    fun x hx ↦ (neg_deriv_deriv_singularPoissonSolution hβ hx.1).2.2,
    singularPoissonSolution_eq_msnAnsatz β⟩, ?_⟩
  intro u hu_cont hu_d1 hu_d2 hu_ode hu0 hu1 x hx
  let v := singularPoissonSolution β
  let w : ℝ → ℝ := fun y ↦ u y - v y
  have hw_cont : ContinuousOn w (Set.Icc 0 1) :=
    hu_cont.sub (continuousOn_singularPoissonSolution hβ)
  have hw_d1 : ∀ y ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ w y := fun y hy ↦
    (hu_d1 y hy).sub (neg_deriv_deriv_singularPoissonSolution hβ hy.1).1
  have hdw_eq : ∀ y ∈ Set.Ioo (0 : ℝ) 1, deriv w y = deriv u y - deriv v y := fun y hy ↦
    deriv_sub (hu_d1 y hy) (neg_deriv_deriv_singularPoissonSolution hβ hy.1).1
  have hw_d2 : ∀ y ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv w) y := by
    intro y hy
    have hev : deriv w =ᶠ[𝓝 y] fun z ↦ deriv u z - deriv v z := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz using hdw_eq z hz
    exact ((hu_d2 y hy).sub
      (neg_deriv_deriv_singularPoissonSolution hβ hy.1).2.1).congr_of_eventuallyEq hev
  have hw_zero : ∀ y ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv w) y = 0 := by
    intro y hy
    have hev : deriv w =ᶠ[𝓝 y] fun z ↦ deriv u z - deriv v z := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz using hdw_eq z hz
    have hd_sub : HasDerivAt (fun z ↦ deriv u z - deriv v z)
        (deriv (deriv u) y - deriv (deriv v) y) y :=
      (hu_d2 y hy).hasDerivAt.sub
        (neg_deriv_deriv_singularPoissonSolution hβ hy.1).2.1.hasDerivAt
    rw [hev.deriv_eq, hd_sub.deriv]
    have hv_ode : -deriv (deriv v) y = y ^ β :=
      (neg_deriv_deriv_singularPoissonSolution hβ hy.1).2.2
    linarith [hu_ode y hy]
  obtain ⟨c₁, c₂, haff⟩ := eq_affine_on_Icc_of_deriv_deriv_eq_zero hw_cont hw_d1 hw_d2 hw_zero
  have hw0 : w 0 = 0 := by dsimp only [w, v]; rw [hu0, hbd.1, sub_self]
  have hw1 : w 1 = 0 := by dsimp only [w, v]; rw [hu1, hbd.2, sub_self]
  have hc2 : c₂ = 0 := by linarith [haff 0 ⟨le_rfl, zero_le_one⟩, hw0]
  have hc1 : c₁ = 0 := by linarith [haff 1 ⟨zero_le_one, le_rfl⟩, hw1, hc2]
  have hwx : u x = singularPoissonSolution β x := by
    have h := haff x hx
    dsimp only [w, v] at h
    rw [hc1, hc2, zero_mul, add_zero, sub_eq_zero] at h
    exact h
  rw [hwx, singularPoissonSolution_apply]
  ring

/-- Specialization to the singular forcing exponent $\beta = -1/2$, inducing the particular
exponent $\beta + 2 = 3/2$ alongside the homogeneous exponent $1$ with exact solution
$u(x) = \frac{4}{3} x - \frac{4}{3} x^{3/2}$. -/
theorem singular_forcing_half_solution :
    (-1 / 2 : ℝ) + 2 = 3 / 2 ∧
      (∀ x : ℝ, singularPoissonSolution (-1 / 2) x =
        (4 / 3 : ℝ) * x - (4 / 3 : ℝ) * x ^ (3 / 2 : ℝ)) ∧
      singularPoissonSolution (-1 / 2) 0 = 0 ∧
      singularPoissonSolution (-1 / 2) 1 = 0 ∧
      ∀ x > (0 : ℝ), -deriv (deriv (singularPoissonSolution (-1 / 2))) x = x ^ (-1 / 2 : ℝ) := by
  have hβ : (-1 : ℝ) < -1 / 2 := by norm_num
  have hbd := singularPoissonSolution_boundary hβ
  refine ⟨by norm_num, fun x ↦ ?_, hbd.1, hbd.2,
    fun x hx ↦ (neg_deriv_deriv_singularPoissonSolution hβ hx).2.2⟩
  rw [singularPoissonSolution_apply, show (-1 / 2 : ℝ) + 2 = 3 / 2 by norm_num]
  ring

/-- Exact solution and exponent uniqueness for the singular boundary-layer ODE
$x u''(x) + \frac{1}{2} u'(x) = 0$ with $u(1) = 1$: the single-term MSN $u(x) = x^{1/2}$
($\sqrt{x}$ on $[0, \infty)$) has identically zero residual on $(0, \infty)$, and among
nontrivial single-term MSNs $c x^\mu$ ($\mu \neq 0$), $(\mu, c) = (1 / 2, 1)$ is the unique
parameter pair solving the boundary-value problem on $(0, 1]$. -/
theorem singular_ode_sqrt_solution :
    (∀ x ≥ (0 : ℝ), msnAnsatz ![1 / 2] ![1] x = Real.sqrt x) ∧
      (∀ x > (0 : ℝ),
        x * deriv (deriv (msnAnsatz ![1 / 2] ![1])) x +
          (1 / 2 : ℝ) * deriv (msnAnsatz ![1 / 2] ![1]) x = 0) ∧
      msnAnsatz ![1 / 2] ![1] 1 = 1 ∧
      ∀ {μ c : ℝ}, μ ≠ 0 →
        ((∀ x ∈ Set.Ioc (0 : ℝ) 1,
            x * deriv (deriv (msnAnsatz ![μ] ![c])) x +
              (1 / 2 : ℝ) * deriv (msnAnsatz ![μ] ![c]) x = 0) ∧
          msnAnsatz ![μ] ![c] 1 = 1 ↔ μ = 1 / 2 ∧ c = 1) := by
  have hode_half : ∀ x > (0 : ℝ),
      x * deriv (deriv (msnAnsatz ![1 / 2] ![1])) x +
        (1 / 2 : ℝ) * deriv (msnAnsatz ![1 / 2] ![1]) x = 0 := by
    intro x hx
    rw [deriv_deriv_msnAnsatz _ _ hx, deriv_msnAnsatz _ _ hx,
      Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero]
    have hx_pow : x * x ^ ((1 / 2 : ℝ) - 2) = x ^ ((1 / 2 : ℝ) - 1) := by
      rw [show (1 / 2 : ℝ) - 1 = 1 + ((1 / 2 : ℝ) - 2) by ring, Real.rpow_add hx, Real.rpow_one]
    calc
      x * (1 * (1 / 2 : ℝ) * (1 / 2 - 1) * x ^ ((1 / 2 : ℝ) - 2)) +
          1 / 2 * (1 * (1 / 2) * x ^ ((1 / 2 : ℝ) - 1))
        = -(1 / 4 : ℝ) * (x * x ^ ((1 / 2 : ℝ) - 2)) +
            (1 / 4 : ℝ) * x ^ ((1 / 2 : ℝ) - 1) := by ring
      _ = 0 := by rw [hx_pow]; ring
  refine ⟨fun x _ ↦ by simp [msnAnsatz_apply, Real.sqrt_eq_rpow], hode_half,
    by simp [msnAnsatz_apply], fun {μ c} hμ ↦ ⟨fun ⟨hode, hbc⟩ ↦ ?_, ?_⟩⟩
  · have hc : c = 1 := by simpa [msnAnsatz_apply] using hbc
    have h1 := hode 1 ⟨zero_lt_one, le_rfl⟩
    rw [deriv_deriv_msnAnsatz _ _ zero_lt_one, deriv_msnAnsatz _ _ zero_lt_one,
      Fin.sum_univ_one, Fin.sum_univ_one] at h1
    simp only [Matrix.cons_val_zero, Real.one_rpow, mul_one, one_mul, hc] at h1
    have hprod : μ * (μ - 1 / 2) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h0 | hhalf
    · exact False.elim (hμ h0)
    · exact ⟨by linarith, hc⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun x hx ↦ hode_half x hx.1, by simp [msnAnsatz_apply]⟩

end SingularPDE

/-! ### 2. Wedge Harmonic Degeneracy, Boundary Quantization, and Constraint Gradient -/

section WedgeHarmonics

/-- Separable polar Laplacian identity: for $r > 0$ and a twice-differentiable angular profile
$\Phi : \mathbb{R} \to \mathbb{R}$,
$\Delta_{\mathrm{polar}}(s^\mu \Phi(\theta)) = r^{\mu - 2} (\mu^2 \Phi(\theta) + \Phi''(\theta))$.
-/
theorem planarPolarLaplacian_rpow_mul {μ r θ : ℝ} {Φ : ℝ → ℝ} (hr : 0 < r)
    (hΦ₁ : ∀ᶠ φ in 𝓝 θ, DifferentiableAt ℝ Φ φ) (hΦ₂ : DifferentiableAt ℝ (deriv Φ) θ) :
    Geometry.Sphere.planarPolarLaplacian (fun s φ ↦ s ^ μ * Φ φ) r θ =
      r ^ (μ - 2) * (μ ^ 2 * Φ θ + deriv (deriv Φ) θ) := by
  have hr1 : ∀ᶠ r' in 𝓝 r,
      HasDerivAt (fun s : ℝ ↦ s ^ μ * Φ θ) (μ * r' ^ (μ - 1) * Φ θ) r' := by
    filter_upwards [lt_mem_nhds hr] with r' hr'
    exact (Real.hasDerivAt_rpow_const (Or.inl hr'.ne')).mul_const (Φ θ)
  have hr2 : HasDerivAt (fun r' : ℝ ↦ μ * r' ^ (μ - 1) * Φ θ)
      (μ * (μ - 1) * r ^ (μ - 2) * Φ θ) r := by
    have hp := Real.hasDerivAt_rpow_const (x := r) (p := μ - 1) (Or.inl hr.ne')
    rw [show μ - 1 - 1 = μ - 2 by ring] at hp
    simpa [mul_assoc] using (hp.const_mul μ).mul_const (Φ θ)
  have hθ1 : ∀ᶠ φ in 𝓝 θ, HasDerivAt (fun s : ℝ ↦ r ^ μ * Φ s) (r ^ μ * deriv Φ φ) φ := by
    filter_upwards [hΦ₁] with φ hφ using hφ.hasDerivAt.const_mul (r ^ μ)
  have hθ2 : HasDerivAt (fun φ : ℝ ↦ r ^ μ * deriv Φ φ) (r ^ μ * deriv (deriv Φ) θ) θ :=
    hΦ₂.hasDerivAt.const_mul (r ^ μ)
  rw [Geometry.Sphere.planarPolarLaplacian_eq_of_hasDerivAt
    (Ψ := fun s φ ↦ s ^ μ * Φ φ) hr.ne' hr1 hr2 hθ1 hθ2]
  have hpow1 : r ^ (μ - 1) = r ^ (μ - 2) * r := by
    calc r ^ (μ - 1) = r ^ ((μ - 2) + 1) := by congr 1; ring
      _ = r ^ (μ - 2) * r := by rw [Real.rpow_add hr, Real.rpow_one]
  have hpow2 : r ^ μ = r ^ (μ - 2) * r ^ 2 := by
    calc r ^ μ = r ^ ((μ - 2) + 2) := by congr 1; ring
      _ = r ^ (μ - 2) * r ^ 2 := by rw [Real.rpow_add hr, Real.rpow_two]
  rw [hpow1, hpow2]
  have hr_ne : r ≠ 0 := hr.ne'
  field_simp [hr_ne]
  ring

/-- Sine polar harmonic wedge mode $u_\mu(r, \theta) = r^\mu \sin(\mu \theta)$ vanishing on the
lower ray $\theta = 0$. -/
@[nolint defsWithUnderscore]
noncomputable def wedgeHarmonicMode (μ r θ : ℝ) : ℝ :=
  r ^ μ * Real.sin (μ * θ)

/-- Definitional expansion of `wedgeHarmonicMode`. -/
theorem wedgeHarmonicMode_def (μ : ℝ) :
    wedgeHarmonicMode μ = fun r θ ↦ r ^ μ * Real.sin (μ * θ) := by
  rfl

@[simp]
theorem wedgeHarmonicMode_apply (μ r θ : ℝ) :
    wedgeHarmonicMode μ r θ = r ^ μ * Real.sin (μ * θ) := by
  rfl

/-- Cosine polar harmonic wedge mode $v_\mu(r, \theta) = r^\mu \cos(\mu \theta)$ having zero
angular derivative on the lower ray $\theta = 0$. -/
@[nolint defsWithUnderscore]
noncomputable def wedgeCosHarmonicMode (μ r θ : ℝ) : ℝ :=
  r ^ μ * Real.cos (μ * θ)

/-- Definitional expansion of `wedgeCosHarmonicMode`. -/
theorem wedgeCosHarmonicMode_def (μ : ℝ) :
    wedgeCosHarmonicMode μ = fun r θ ↦ r ^ μ * Real.cos (μ * θ) := by
  rfl

@[simp]
theorem wedgeCosHarmonicMode_apply (μ r θ : ℝ) :
    wedgeCosHarmonicMode μ r θ = r ^ μ * Real.cos (μ * θ) := by
  rfl

/-- Multi-term separable polar MSN wedge ansatz
$u_{\mu, c}(r, \theta) = \sum_{k=1}^K c_k r^{\mu_k} \sin(\mu_k \theta)$ represented on polar
coordinate pairs $p = (r, \theta) \in \mathbb{R} \times \mathbb{R}$. -/
@[nolint defsWithUnderscore]
noncomputable def wedgeAnsatz {K : ℕ} (μ c : Fin K → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ k : Fin K, c k * p.1 ^ μ k * Real.sin (μ k * p.2)

/-- Definitional expansion of `wedgeAnsatz`. -/
theorem wedgeAnsatz_def {K : ℕ} (μ c : Fin K → ℝ) :
    wedgeAnsatz μ c = fun p ↦ ∑ k : Fin K, c k * p.1 ^ μ k * Real.sin (μ k * p.2) := by
  rfl

@[simp]
theorem wedgeAnsatz_apply {K : ℕ} (μ c : Fin K → ℝ) (p : ℝ × ℝ) :
    wedgeAnsatz μ c p = ∑ k : Fin K, c k * p.1 ^ μ k * Real.sin (μ k * p.2) := by
  rfl

private lemma hasDerivAt_sin_mul_left (μ θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ Real.sin (μ * φ)) (μ * Real.cos (μ * θ)) θ := by
  have hlin : HasDerivAt (fun φ : ℝ ↦ μ * φ) μ θ :=
    ((hasDerivAt_id θ).const_mul μ).congr_deriv (mul_one μ)
  have hd := HasDerivAt.comp θ (Real.hasDerivAt_sin (μ * θ)) hlin
  exact hd.congr_deriv (mul_comm _ _)

private lemma hasDerivAt_cos_mul_left (μ θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ Real.cos (μ * φ)) (-μ * Real.sin (μ * θ)) θ := by
  have hlin : HasDerivAt (fun φ : ℝ ↦ μ * φ) μ θ :=
    ((hasDerivAt_id θ).const_mul μ).congr_deriv (mul_one μ)
  have hd := HasDerivAt.comp θ (Real.hasDerivAt_cos (μ * θ)) hlin
  exact hd.congr_deriv (by ring)

/-- Every sine wedge mode $r^\mu \sin(\mu \theta)$ has identically zero polar Laplacian for
$r > 0$, regardless of the exponent $\mu \in \mathbb{R}$. -/
theorem planarPolarLaplacian_wedgeHarmonicMode (μ : ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    Geometry.Sphere.planarPolarLaplacian (wedgeHarmonicMode μ) r θ = 0 := by
  have h1 : ∀ φ, DifferentiableAt ℝ (fun t ↦ Real.sin (μ * t)) φ := fun φ ↦
    (hasDerivAt_sin_mul_left μ φ).differentiableAt
  have hderiv : deriv (fun t ↦ Real.sin (μ * t)) = fun φ ↦ μ * Real.cos (μ * φ) :=
    funext fun φ ↦ (hasDerivAt_sin_mul_left μ φ).deriv
  have h2 : HasDerivAt (deriv (fun t ↦ Real.sin (μ * t))) (-μ ^ 2 * Real.sin (μ * θ)) θ := by
    rw [hderiv]
    exact ((hasDerivAt_cos_mul_left μ θ).const_mul μ).congr_deriv (by ring)
  rw [wedgeHarmonicMode_def, planarPolarLaplacian_rpow_mul hr
    (Filter.Eventually.of_forall h1) h2.differentiableAt, h2.deriv]
  ring

/-- Every cosine wedge mode $r^\mu \cos(\mu \theta)$ has identically zero polar Laplacian for
$r > 0$, regardless of the exponent $\mu \in \mathbb{R}$. -/
theorem planarPolarLaplacian_wedgeCosHarmonicMode (μ : ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    Geometry.Sphere.planarPolarLaplacian (wedgeCosHarmonicMode μ) r θ = 0 := by
  have h1 : ∀ φ, DifferentiableAt ℝ (fun t ↦ Real.cos (μ * t)) φ := fun φ ↦
    (hasDerivAt_cos_mul_left μ φ).differentiableAt
  have hderiv : deriv (fun t ↦ Real.cos (μ * t)) = fun φ ↦ -μ * Real.sin (μ * φ) :=
    funext fun φ ↦ (hasDerivAt_cos_mul_left μ φ).deriv
  have h2 : HasDerivAt (deriv (fun t ↦ Real.cos (μ * t))) (-μ ^ 2 * Real.cos (μ * θ)) θ := by
    rw [hderiv]
    exact ((hasDerivAt_sin_mul_left μ θ).const_mul (-μ)).congr_deriv (by ring)
  rw [wedgeCosHarmonicMode_def, planarPolarLaplacian_rpow_mul hr
    (Filter.Eventually.of_forall h1) h2.differentiableAt, h2.deriv]
  ring

/-- Every multi-term wedge MSN ansatz `wedgeAnsatz μ c` has identically zero polar Laplacian at
all $r > 0$ and $\theta \in \mathbb{R}$ for arbitrary exponents $\mu$ and coefficients $c$. -/
theorem planarPolarLaplacian_wedgeAnsatz {K : ℕ} (μ c : Fin K → ℝ) {r : ℝ} (hr : 0 < r)
    (θ : ℝ) :
    Geometry.Sphere.planarPolarLaplacian (Function.curry (wedgeAnsatz μ c)) r θ = 0 := by
  have hr1 : ∀ᶠ r' in 𝓝 r, HasDerivAt (fun s ↦ wedgeAnsatz μ c (s, θ))
      (∑ k : Fin K, c k * (μ k * r' ^ (μ k - 1)) * Real.sin (μ k * θ)) r' := by
    filter_upwards [lt_mem_nhds hr] with r' hr'
    have hterm : ∀ k : Fin K, HasDerivAt (fun s ↦ c k * s ^ μ k * Real.sin (μ k * θ))
        (c k * (μ k * r' ^ (μ k - 1)) * Real.sin (μ k * θ)) r' := fun k ↦
      (((Real.hasDerivAt_rpow_const (Or.inl hr'.ne')).const_mul (c k)).mul_const
        (Real.sin (μ k * θ))).congr_deriv (by ring)
    simpa [wedgeAnsatz_apply] using HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k
  have hr2 : HasDerivAt (fun r' ↦ ∑ k : Fin K, c k * (μ k * r' ^ (μ k - 1)) * Real.sin (μ k * θ))
      (∑ k : Fin K, c k * (μ k * (μ k - 1) * r ^ (μ k - 2)) * Real.sin (μ k * θ)) r := by
    have hterm : ∀ k : Fin K,
        HasDerivAt (fun r' ↦ c k * (μ k * r' ^ (μ k - 1)) * Real.sin (μ k * θ))
          (c k * (μ k * (μ k - 1) * r ^ (μ k - 2)) * Real.sin (μ k * θ)) r := by
      intro k
      have hp := Real.hasDerivAt_rpow_const (x := r) (p := μ k - 1) (Or.inl hr.ne')
      rw [show μ k - 1 - 1 = μ k - 2 by ring] at hp
      have hm : HasDerivAt (fun r' ↦ c k * (μ k * r' ^ (μ k - 1)) * Real.sin (μ k * θ))
          (c k * (μ k * ((μ k - 1) * r ^ (μ k - 2))) * Real.sin (μ k * θ)) r :=
        ((hp.const_mul (μ k)).const_mul (c k)).mul_const (Real.sin (μ k * θ))
      exact hm.congr_deriv (by ring)
    exact HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k
  have hθ1 : ∀ᶠ φ in 𝓝 θ, HasDerivAt (fun s ↦ wedgeAnsatz μ c (r, s))
      (∑ k : Fin K, c k * r ^ μ k * (μ k * Real.cos (μ k * φ))) φ := by
    refine Filter.Eventually.of_forall fun φ ↦ ?_
    have hterm : ∀ k : Fin K, HasDerivAt (fun s ↦ c k * r ^ μ k * Real.sin (μ k * s))
        (c k * r ^ μ k * (μ k * Real.cos (μ k * φ))) φ := fun k ↦
      (hasDerivAt_sin_mul_left (μ k) φ).const_mul (c k * r ^ μ k)
    simpa [wedgeAnsatz_apply] using HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k
  have hθ2 : HasDerivAt (fun φ ↦ ∑ k : Fin K, c k * r ^ μ k * (μ k * Real.cos (μ k * φ)))
      (∑ k : Fin K, c k * r ^ μ k * (-μ k ^ 2 * Real.sin (μ k * θ))) θ := by
    have hterm : ∀ k : Fin K, HasDerivAt (fun φ ↦ c k * r ^ μ k * (μ k * Real.cos (μ k * φ)))
        (c k * r ^ μ k * (-μ k ^ 2 * Real.sin (μ k * θ))) θ := fun k ↦
      (((hasDerivAt_cos_mul_left (μ k) θ).const_mul (μ k)).const_mul
        (c k * r ^ μ k)).congr_deriv (by ring)
    exact HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k
  rw [Geometry.Sphere.planarPolarLaplacian_eq_of_hasDerivAt
    (Ψ := Function.curry (wedgeAnsatz μ c)) hr.ne' hr1 hr2 hθ1 hθ2]
  have hsum :
      (∑ k : Fin K, c k * (μ k * (μ k - 1) * r ^ (μ k - 2)) * Real.sin (μ k * θ)) +
        r⁻¹ * (∑ k : Fin K, c k * (μ k * r ^ (μ k - 1)) * Real.sin (μ k * θ)) +
        (r ^ 2)⁻¹ * (∑ k : Fin K, c k * r ^ μ k * (-μ k ^ 2 * Real.sin (μ k * θ))) =
      ∑ k : Fin K,
        (c k * (μ k * (μ k - 1) * r ^ (μ k - 2)) * Real.sin (μ k * θ) +
          r⁻¹ * (c k * (μ k * r ^ (μ k - 1)) * Real.sin (μ k * θ)) +
          (r ^ 2)⁻¹ * (c k * r ^ μ k * (-μ k ^ 2 * Real.sin (μ k * θ)))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [hsum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hpow1 : r ^ (μ k - 1) = r ^ (μ k - 2) * r := by
    calc r ^ (μ k - 1) = r ^ ((μ k - 2) + 1) := by congr 1; ring
      _ = r ^ (μ k - 2) * r := by rw [Real.rpow_add hr, Real.rpow_one]
  have hpow2 : r ^ μ k = r ^ (μ k - 2) * r ^ 2 := by
    calc r ^ μ k = r ^ ((μ k - 2) + 2) := by congr 1; ring
      _ = r ^ (μ k - 2) * r ^ 2 := by rw [Real.rpow_add hr, Real.rpow_two]
  rw [hpow1, hpow2]
  have hr_ne : r ≠ 0 := hr.ne'
  field_simp [hr_ne]
  ring

/-- Exponent-drift degeneracy of the wedge PDE residual loss: for any interior collocation set
`pts_r` with positive radii, `msnResidualLoss` of `wedgeAnsatz` with respect to the polar
Laplacian vanishes identically for every parameter pair $(\mu, c)$. -/
theorem msnResidualLoss_wedgeAnsatz_eq_zero {K : ℕ} {ι_r : Type*} [Fintype ι_r]
    {pts_r : ι_r → ℝ × ℝ} (hpts : ∀ i : ι_r, 0 < (pts_r i).1)
    (μ c : Fin K → ℝ) :
    msnResidualLoss (Function.uncurry wedgeAnsatz)
      (fun u p ↦ Geometry.Sphere.planarPolarLaplacian (Function.curry u) p.1 p.2)
      0 pts_r (μ, c) = 0 := by
  rw [msnResidualLoss_def]
  exact NeuralNetwork.physicsLoss_eq_zero_of_exact _ _ pts_r fun i ↦
    planarPolarLaplacian_wedgeAnsatz μ c (hpts i) (pts_r i).2

/-- Cartesian harmonicity and polar reconstruction of the rotated wedge mode via
`MeasureTheory.polarHarmonicMode`: shifting angle by $-\omega / 2$ identifies
`wedgeHarmonicMode μ r θ` with `MeasureTheory.polarHarmonicMode μ (μ * ω / 2 - π / 2)` and
yields vanishing Cartesian Laplacian on the entire slit plane `MeasureTheory.planarSlitSet`. -/
theorem polarHarmonicMode_centered_wedge (μ ω : ℝ) :
    (∀ {r θ : ℝ}, 0 < r → θ - ω / 2 ∈ Set.Ioc (-Real.pi) Real.pi →
      MeasureTheory.polarHarmonicMode μ (μ * ω / 2 - Real.pi / 2)
          (r * Real.cos (θ - ω / 2), r * Real.sin (θ - ω / 2)) =
        wedgeHarmonicMode μ r θ) ∧
    ∀ p ∈ MeasureTheory.planarSlitSet,
      MeasureTheory.planarLaplacian
        (MeasureTheory.polarHarmonicMode μ (μ * ω / 2 - Real.pi / 2)) p = 0 := by
  refine ⟨fun {r θ} hr hθ ↦ ?_, fun p hp ↦
    MeasureTheory.planarLaplacian_polarHarmonicMode μ (μ * ω / 2 - Real.pi / 2) hp⟩
  rw [MeasureTheory.polarHarmonicMode_polar μ (μ * ω / 2 - Real.pi / 2) hr hθ,
    wedgeHarmonicMode_apply,
    show μ * (θ - ω / 2) + (μ * ω / 2 - Real.pi / 2) = μ * θ - Real.pi / 2 by ring,
    Real.cos_sub_pi_div_two]

private lemma sin_mul_eq_zero_iff_pos {μ ω : ℝ} (hω : 0 < ω) (hμ : 0 < μ) :
    Real.sin (μ * ω) = 0 ↔ ∃ n : ℕ, 1 ≤ n ∧ μ = (n : ℝ) * Real.pi / ω := by
  rw [Real.sin_eq_zero_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk⟩
    have hprod_pos : 0 < (k : ℝ) * Real.pi := by linarith [mul_pos hμ hω]
    have hk_real_pos : 0 < (k : ℝ) := pos_of_mul_pos_left hprod_pos Real.pi_pos.le
    have hk_pos : 0 < k := Int.cast_pos.mp hk_real_pos
    refine ⟨k.toNat, ?_, ?_⟩
    · omega
    · have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hk_pos.le
      rw [hcast, eq_div_iff hω.ne']
      linarith
  · rintro ⟨n, _, rfl⟩
    refine ⟨(n : ℤ), ?_⟩
    push_cast
    field_simp [hω.ne']

private lemma cos_mul_eq_zero_iff_pos {μ ω : ℝ} (hω : 0 < ω) (hμ : 0 < μ) :
    Real.cos (μ * ω) = 0 ↔ ∃ n : ℕ, μ = (2 * (n : ℝ) + 1) * Real.pi / (2 * ω) := by
  rw [Real.cos_eq_zero_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk⟩
    have h2k1_pos : 0 < 2 * (k : ℝ) + 1 := by
      have hmul : 0 < (2 * (k : ℝ) + 1) * (Real.pi / 2) := by
        have h1 : (2 * (k : ℝ) + 1) * (Real.pi / 2) = μ * ω := by linarith
        linarith [mul_pos hμ hω]
      exact pos_of_mul_pos_left hmul (half_pos Real.pi_pos).le
    have hk_nonneg : 0 ≤ k := by
      by_contra hneg
      have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.mp hneg)
      linarith
    refine ⟨k.toNat, ?_⟩
    have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hk_nonneg
    rw [hcast, eq_div_iff (by positivity : 2 * ω ≠ 0)]
    linarith
  · rintro ⟨n, rfl⟩
    refine ⟨(n : ℤ), ?_⟩
    push_cast
    field_simp [hω.ne']

/-- Dirichlet-Dirichlet (DD) wedge exponent quantization: for $\omega > 0$, $\mu > 0$, and
$r > 0$, the sine harmonic mode $u_\mu(r, \theta) = r^\mu \sin(\mu \theta)$ satisfies
$u_\mu(r, 0) = 0$ and vanishes on the upper edge $\theta = \omega$ if and only if
$\sin(\mu \omega) = 0$, equivalently $\mu = n \pi / \omega$ for some $n \ge 1$ (with fundamental
mode $\pi / \omega$). -/
theorem wedge_dd_quantization_iff {ω μ r : ℝ} (hω : 0 < ω) (hμ : 0 < μ) (hr : 0 < r) :
    wedgeHarmonicMode μ r 0 = 0 ∧
      (wedgeHarmonicMode μ r ω = 0 ↔ Real.sin (μ * ω) = 0) ∧
      (Real.sin (μ * ω) = 0 ↔ ∃ n : ℕ, 1 ≤ n ∧ μ = (n : ℝ) * Real.pi / ω) := by
  have hrpow : r ^ μ ≠ 0 := (Real.rpow_pos_of_pos hr μ).ne'
  refine ⟨by simp [wedgeHarmonicMode_apply], ?_, sin_mul_eq_zero_iff_pos hω hμ⟩
  rw [wedgeHarmonicMode_apply, mul_eq_zero, or_iff_right hrpow]

/-- Neumann-Neumann (NN) wedge exponent quantization: for $\omega > 0$, $\mu > 0$, and $r > 0$,
the cosine harmonic mode $v_\mu(r, \theta) = r^\mu \cos(\mu \theta)$ has vanishing angular
derivative at $\theta = 0$ and satisfies $\partial_\theta v_\mu(r, \omega) = 0$ if and only if
$\sin(\mu \omega) = 0$, equivalently $\mu = n \pi / \omega$ for some $n \ge 1$. -/
theorem wedge_nn_quantization_iff {ω μ r : ℝ} (hω : 0 < ω) (hμ : 0 < μ) (hr : 0 < r) :
    deriv (wedgeCosHarmonicMode μ r) 0 = 0 ∧
      (deriv (wedgeCosHarmonicMode μ r) ω = 0 ↔ Real.sin (μ * ω) = 0) ∧
      (Real.sin (μ * ω) = 0 ↔ ∃ n : ℕ, 1 ≤ n ∧ μ = (n : ℝ) * Real.pi / ω) := by
  have hd : ∀ θ, deriv (wedgeCosHarmonicMode μ r) θ = -(r ^ μ * μ) * Real.sin (μ * θ) := by
    intro θ
    rw [wedgeCosHarmonicMode_def]
    exact (((hasDerivAt_cos_mul_left μ θ).const_mul (r ^ μ)).congr_deriv (by ring)).deriv
  have hcoef : -(r ^ μ * μ) ≠ 0 := neg_ne_zero.mpr (mul_pos (Real.rpow_pos_of_pos hr μ) hμ).ne'
  refine ⟨by simp [hd 0], ?_, sin_mul_eq_zero_iff_pos hω hμ⟩
  rw [hd ω, mul_eq_zero, or_iff_right hcoef]

/-- Dirichlet-Neumann (DN) wedge exponent quantization: for $\omega > 0$, $\mu > 0$, and
$r > 0$, the sine harmonic mode $u_\mu(r, \theta) = r^\mu \sin(\mu \theta)$ vanishes at
$\theta = 0$ and satisfies $\partial_\theta u_\mu(r, \omega) = 0$ if and only if
$\cos(\mu \omega) = 0$, equivalently $\mu = (2n + 1)\pi / (2\omega)$ for $n \in \mathbb{N}$
(with fundamental mode $\pi / (2\omega)$). -/
theorem wedge_dn_quantization_iff {ω μ r : ℝ} (hω : 0 < ω) (hμ : 0 < μ) (hr : 0 < r) :
    wedgeHarmonicMode μ r 0 = 0 ∧
      (deriv (wedgeHarmonicMode μ r) ω = 0 ↔ Real.cos (μ * ω) = 0) ∧
      (Real.cos (μ * ω) = 0 ↔ ∃ n : ℕ, μ = (2 * (n : ℝ) + 1) * Real.pi / (2 * ω)) := by
  have hd : deriv (wedgeHarmonicMode μ r) ω = (r ^ μ * μ) * Real.cos (μ * ω) := by
    rw [wedgeHarmonicMode_def]
    exact (((hasDerivAt_sin_mul_left μ ω).const_mul (r ^ μ)).congr_deriv (by ring)).deriv
  have hcoef : r ^ μ * μ ≠ 0 := (mul_pos (Real.rpow_pos_of_pos hr μ) hμ).ne'
  refine ⟨by simp [wedgeHarmonicMode_apply], ?_, cos_mul_eq_zero_iff_pos hω hμ⟩
  rw [hd, mul_eq_zero, or_iff_right hcoef]

/-- Neumann-Dirichlet (ND) wedge exponent quantization: for $\omega > 0$, $\mu > 0$, and
$r > 0$, the cosine harmonic mode $v_\mu(r, \theta) = r^\mu \cos(\mu \theta)$ has vanishing
angular derivative at $\theta = 0$ and satisfies $v_\mu(r, \omega) = 0$ if and only if
$\cos(\mu \omega) = 0$, equivalently $\mu = (2n + 1)\pi / (2\omega)$ for $n \in \mathbb{N}$. -/
theorem wedge_nd_quantization_iff {ω μ r : ℝ} (hω : 0 < ω) (hμ : 0 < μ) (hr : 0 < r) :
    deriv (wedgeCosHarmonicMode μ r) 0 = 0 ∧
      (wedgeCosHarmonicMode μ r ω = 0 ↔ Real.cos (μ * ω) = 0) ∧
      (Real.cos (μ * ω) = 0 ↔ ∃ n : ℕ, μ = (2 * (n : ℝ) + 1) * Real.pi / (2 * ω)) := by
  have hrpow : r ^ μ ≠ 0 := (Real.rpow_pos_of_pos hr μ).ne'
  refine ⟨(wedge_nn_quantization_iff hω hμ hr).1, ?_, cos_mul_eq_zero_iff_pos hω hμ⟩
  rw [wedgeCosHarmonicMode_apply, mul_eq_zero, or_iff_right hrpow]

/-- Kondratiev leading ($2/3$) and second-harmonic ($4/3$) Dirichlet-Dirichlet exponents on the
$270^\circ$ re-entrant corner with opening angle $\omega = 3\pi / 2$. -/
theorem reentrant_corner_dd_exponents :
    let ω := 3 * Real.pi / 2
    (1 : ℝ) * Real.pi / ω = 2 / 3 ∧
      (2 : ℝ) * Real.pi / ω = 4 / 3 ∧
      Real.sin ((2 / 3 : ℝ) * ω) = 0 ∧
      Real.sin ((4 / 3 : ℝ) * ω) = 0 := by
  dsimp only
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨by field_simp [hpi], by field_simp [hpi]; ring, ?_, ?_⟩
  · rw [show (2 / 3 : ℝ) * (3 * Real.pi / 2) = Real.pi by ring, Real.sin_pi]
  · rw [show (4 / 3 : ℝ) * (3 * Real.pi / 2) = 2 * Real.pi by ring, Real.sin_two_pi]

/-- Weighted wedge quantization penalty
$\mathcal{L}_{\mathrm{constraint}}(\mu) = \sum_{k=1}^K w_k \sin^2(\mu_k \omega)$ driving
exponent parameters toward quantized edge-compatible values. -/
@[nolint defsWithUnderscore]
noncomputable def wedgeConstraintLoss {K : ℕ} (ω : ℝ) (w μ : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, w k * Real.sin (μ k * ω) ^ 2

/-- Definitional expansion of `wedgeConstraintLoss`. -/
theorem wedgeConstraintLoss_def {K : ℕ} (ω : ℝ) (w μ : Fin K → ℝ) :
    wedgeConstraintLoss ω w μ = ∑ k : Fin K, w k * Real.sin (μ k * ω) ^ 2 := by
  rfl

@[simp]
theorem wedgeConstraintLoss_apply {K : ℕ} (ω : ℝ) (w μ : Fin K → ℝ) :
    wedgeConstraintLoss ω w μ = ∑ k : Fin K, w k * Real.sin (μ k * ω) ^ 2 := by
  rfl

/-- Nonnegativity of `wedgeConstraintLoss` for nonnegative term weights $w_k \ge 0$. -/
theorem wedgeConstraintLoss_nonneg {K : ℕ} (ω : ℝ) {w : Fin K → ℝ} (hw : ∀ k, 0 ≤ w k)
    (μ : Fin K → ℝ) : 0 ≤ wedgeConstraintLoss ω w μ :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (sq_nonneg _)

/-- Exact coordinate partial derivative of `wedgeConstraintLoss` with respect to $\mu_k$:
$\frac{\partial \mathcal{L}_{\mathrm{constraint}}}{\partial \mu_k}
= w_k \omega \sin(2 \mu_k \omega)$. -/
theorem hasDerivAt_wedgeConstraintLoss_mu {K : ℕ} (ω : ℝ) (w μ : Fin K → ℝ) (k : Fin K) :
    HasDerivAt (fun t : ℝ ↦ wedgeConstraintLoss ω w (Function.update μ k t))
      (w k * ω * Real.sin (2 * μ k * ω)) (μ k) := by
  have hterm : ∀ j : Fin K,
      HasDerivAt (fun t : ℝ ↦ w j * Real.sin (Function.update μ k t j * ω) ^ 2)
        (if j = k then w k * ω * Real.sin (2 * μ k * ω) else 0) (μ k) := by
    intro j
    by_cases hjk : j = k
    · subst hjk
      simp only [Function.update_self, ↓reduceIte]
      have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (t * ω))
          (ω * Real.cos (ω * μ j)) (μ j) := by
        have heq : (fun t : ℝ ↦ Real.sin (t * ω)) = fun t ↦ Real.sin (ω * t) :=
          funext fun t ↦ by rw [mul_comm]
        rw [heq]
        exact hasDerivAt_sin_mul_left ω (μ j)
      have hsq : HasDerivAt (fun t : ℝ ↦ Real.sin (t * ω) ^ 2)
          (2 * Real.sin (μ j * ω) * Real.cos (μ j * ω) * ω) (μ j) := by
        have heq : (fun t : ℝ ↦ Real.sin (t * ω) ^ 2) =
            fun t ↦ Real.sin (t * ω) * Real.sin (t * ω) := funext fun _ ↦ sq _
        rw [heq]
        refine (hsin.mul hsin).congr_deriv ?_
        rw [show ω * μ j = μ j * ω by ring]
        ring
      refine (hsq.const_mul (w j)).congr_deriv ?_
      rw [show 2 * μ j * ω = 2 * (μ j * ω) by ring, Real.sin_two_mul]
      ring
    · simp only [Function.update_of_ne hjk, hjk, ↓reduceIte]
      exact hasDerivAt_const (μ k) _
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
  rw [Finset.sum_ite_eq' Finset.univ k] at hsum
  simpa [wedgeConstraintLoss_apply] using hsum

/-- Coordinate `deriv` form of the $\mu_k$-gradient of `wedgeConstraintLoss`. -/
theorem deriv_wedgeConstraintLoss_mu {K : ℕ} (ω : ℝ) (w μ : Fin K → ℝ) (k : Fin K) :
    deriv (fun t : ℝ ↦ wedgeConstraintLoss ω w (Function.update μ k t)) (μ k) =
      w k * ω * Real.sin (2 * μ k * ω) :=
  (hasDerivAt_wedgeConstraintLoss_mu ω w μ k).deriv

end WedgeHarmonics

/-! ### 3. Constraint-Aware Augmented Loss and Critical Points -/

section WedgeAugmentedLossBasic

variable {X W B : Type*} [SeminormedAddCommGroup W] [SeminormedAddCommGroup B]
variable {ι_r ι_b : Type*} [Fintype ι_r] [Fintype ι_b]

/-- Constraint-aware MSN-PINN wedge objective
$\mathcal{L}(\mu, c) = \mathcal{L}_{\mathrm{res}}(\mu, c) + \mathcal{L}_{\mathrm{BC}}(\mu, c) +
\lambda \sum_{k=1}^K |c_k| \sin^2(\mu_k \omega)$ on the parameter space
$(\mathrm{Fin}\, K \to \mathbb{R}) \times (\mathrm{Fin}\, K \to \mathbb{R})$. -/
@[nolint defsWithUnderscore]
noncomputable def wedgeAugmentedLoss {K : ℕ}
    (ansatz : (Fin K → ℝ) → (Fin K → ℝ) → X → ℝ)
    (D : (X → ℝ) → X → W) (f : X → W)
    (B_op : (X → ℝ) → X → B) (g : X → B)
    (pts_r : ι_r → X) (pts_b : ι_b → X)
    (ω lam : ℝ) (θ : (Fin K → ℝ) × (Fin K → ℝ)) : ℝ :=
  msnResidualLoss (Function.uncurry ansatz) D f pts_r θ +
    msnBoundaryLoss (Function.uncurry ansatz) B_op g pts_b θ +
    lam * ∑ k : Fin K, |θ.2 k| * Real.sin (θ.1 k * ω) ^ 2

/-- Definitional expansion of `wedgeAugmentedLoss`. -/
theorem wedgeAugmentedLoss_def {K : ℕ}
    (ansatz : (Fin K → ℝ) → (Fin K → ℝ) → X → ℝ)
    (D : (X → ℝ) → X → W) (f : X → W)
    (B_op : (X → ℝ) → X → B) (g : X → B)
    (pts_r : ι_r → X) (pts_b : ι_b → X)
    (ω lam : ℝ) (θ : (Fin K → ℝ) × (Fin K → ℝ)) :
    wedgeAugmentedLoss ansatz D f B_op g pts_r pts_b ω lam θ =
      msnResidualLoss (Function.uncurry ansatz) D f pts_r θ +
        msnBoundaryLoss (Function.uncurry ansatz) B_op g pts_b θ +
        lam * ∑ k : Fin K, |θ.2 k| * Real.sin (θ.1 k * ω) ^ 2 := by
  rfl

/-- Nonnegativity of `wedgeAugmentedLoss` whenever $\lambda \ge 0$. -/
theorem wedgeAugmentedLoss_nonneg {K : ℕ}
    (ansatz : (Fin K → ℝ) → (Fin K → ℝ) → X → ℝ)
    (D : (X → ℝ) → X → W) (f : X → W)
    (B_op : (X → ℝ) → X → B) (g : X → B)
    (pts_r : ι_r → X) (pts_b : ι_b → X)
    (ω : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (θ : (Fin K → ℝ) × (Fin K → ℝ)) :
    0 ≤ wedgeAugmentedLoss ansatz D f B_op g pts_r pts_b ω lam θ := by
  rw [wedgeAugmentedLoss_def, msnResidualLoss_def, msnBoundaryLoss_def]
  exact add_nonneg (add_nonneg (NeuralNetwork.physicsLoss_nonneg D f pts_r _)
    (NeuralNetwork.boundaryLoss_nonneg B_op g pts_b _))
    (mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)))

end WedgeAugmentedLossBasic

section ConstraintAwareCriticalPoints

variable {X W B : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {ι_r ι_b : Type*} [Fintype ι_r] [Fintype ι_b]

private lemma hasStrictFDerivAt_norm_sq_of_norm_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : E → W} {r' : E →L[ℝ] W} {x₀ : E}
    (hr : HasStrictFDerivAt r r' x₀) (h0 : ‖r x₀‖ = 0) :
    HasStrictFDerivAt (fun x ↦ ‖r x‖ ^ 2) (0 : E →L[ℝ] ℝ) x₀ := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hcont : ContinuousAt (fun x ↦ ‖r x‖) x₀ := hr.hasFDerivAt.continuousAt.norm
  have hcont1 : ContinuousAt (fun p : E × E ↦ ‖r p.1‖) (x₀, x₀) :=
    ContinuousAt.comp (g := fun x ↦ ‖r x‖) (f := Prod.fst) hcont continuous_fst.continuousAt
  have hcont2 : ContinuousAt (fun p : E × E ↦ ‖r p.2‖) (x₀, x₀) :=
    ContinuousAt.comp (g := fun x ↦ ‖r x‖) (f := Prod.snd) hcont continuous_snd.continuousAt
  have hlim : Filter.Tendsto (fun p : E × E ↦ ‖r p.1‖ + ‖r p.2‖)
      (𝓝 (x₀, x₀)) (𝓝 0) := by
    simpa [h0] using hcont1.tendsto.add hcont2.tendsto
  let L : ℝ := ‖r'‖ + 1
  have hL : 0 < L := by positivity
  filter_upwards [hr.isLittleO.bound zero_lt_one,
    hlim.eventually (gt_mem_nhds (div_pos hε hL))] with p hp_lip hp_sum
  have hdiff : ‖r p.1 - r p.2‖ ≤ L * ‖p.1 - p.2‖ := by
    have h1 : ‖r p.1 - r p.2‖ ≤ ‖r p.1 - r p.2 - r' (p.1 - p.2)‖ + ‖r' (p.1 - p.2)‖ := by
      simpa only [sub_add_cancel] using norm_add_le (r p.1 - r p.2 - r' (p.1 - p.2))
        (r' (p.1 - p.2))
    have h2 : ‖r' (p.1 - p.2)‖ ≤ ‖r'‖ * ‖p.1 - p.2‖ := r'.le_opNorm _
    dsimp only [L]
    linarith
  have habs : |‖r p.1‖ - ‖r p.2‖| ≤ ‖r p.1 - r p.2‖ := abs_norm_sub_norm_le _ _
  have hsum_nonneg : 0 ≤ ‖r p.1‖ + ‖r p.2‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  simp only [zero_apply, sub_zero, Real.norm_eq_abs]
  calc |‖r p.1‖ ^ 2 - ‖r p.2‖ ^ 2|
      = |‖r p.1‖ - ‖r p.2‖| * (‖r p.1‖ + ‖r p.2‖) := by
        rw [show ‖r p.1‖ ^ 2 - ‖r p.2‖ ^ 2 = (‖r p.1‖ - ‖r p.2‖) * (‖r p.1‖ + ‖r p.2‖) by ring,
          abs_mul, abs_of_nonneg hsum_nonneg]
    _ ≤ (L * ‖p.1 - p.2‖) * (ε / L) :=
        mul_le_mul (habs.trans hdiff) hp_sum.le hsum_nonneg (by positivity)
    _ = ε * ‖p.1 - p.2‖ := by field_simp

private lemma hasStrictFDerivAt_meanSq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {r : ι → E → W} {x₀ : E}
    (hr : ∀ i : ι, ContDiffAt ℝ 1 (r i) x₀)
    (hloss : (∑ i : ι, ‖r i x₀‖ ^ 2) / (Fintype.card ι : ℝ) = 0) :
    HasStrictFDerivAt (fun x ↦ (∑ i : ι, ‖r i x‖ ^ 2) / (Fintype.card ι : ℝ))
      (0 : E →L[ℝ] ℝ) x₀ := by
  by_cases hcard : Fintype.card ι = 0
  · have hzero : (fun x ↦ (∑ i : ι, ‖r i x‖ ^ 2) / (Fintype.card ι : ℝ)) = fun _ ↦ 0 := by
      ext x
      simp [hcard]
    rw [hzero]
    exact hasStrictFDerivAt_const (0 : ℝ) x₀
  · have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    have hsum_zero : ∑ i : ι, ‖r i x₀‖ ^ 2 = 0 := by
      rcases div_eq_zero_iff.mp hloss with h | h
      · exact h
      · exact False.elim (hpos.ne' h)
    have hi_zero : ∀ i : ι, ‖r i x₀‖ = 0 := by
      intro i
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖r j x₀‖).mp hsum_zero
        i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hsq
    have hi_fderiv : ∀ i : ι,
        HasStrictFDerivAt (fun x ↦ ‖r i x‖ ^ 2) (0 : E →L[ℝ] ℝ) x₀ := fun i ↦
      hasStrictFDerivAt_norm_sq_of_norm_eq_zero
        ((hr i).hasStrictFDerivAt ((hr i).differentiableAt one_ne_zero).hasFDerivAt one_ne_zero)
        (hi_zero i)
    have hsum_fderiv : HasStrictFDerivAt (fun x ↦ ∑ i : ι, ‖r i x‖ ^ 2)
        (0 : E →L[ℝ] ℝ) x₀ := by
      simpa using HasStrictFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hi_fderiv i
    have hdiv_eq : (fun x ↦ (∑ i : ι, ‖r i x‖ ^ 2) / (Fintype.card ι : ℝ)) =
        ((Fintype.card ι : ℝ)⁻¹ • fun x ↦ ∑ i : ι, ‖r i x‖ ^ 2) := by
      ext x
      simp [div_eq_inv_mul]
    rw [hdiv_eq]
    simpa using hsum_fderiv.const_smul (R := ℝ) ((Fintype.card ι : ℝ)⁻¹)

private lemma isLocallyLipschitzAt_of_hasStrictFDerivAt_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x₀ : E}
    (hf : HasStrictFDerivAt f (0 : E →L[ℝ] ℝ) x₀) :
    VariationalAnalysis.IsLocallyLipschitzAt f x₀ := by
  rw [VariationalAnalysis.isLocallyLipschitzAt_iff]
  refine ⟨1, ?_⟩
  rw [VariationalAnalysis.isLocallyLipschitzWithAt_iff]
  have hbd := hf.isLittleO.bound zero_lt_one
  rw [nhds_prod_eq] at hbd
  obtain ⟨U, hU, V, hV, hsub⟩ := Filter.mem_prod_iff.mp hbd
  refine ⟨zero_le_one, U ∩ V, Filter.inter_mem hU hV, fun y hy z hz ↦ ?_⟩
  have h := @hsub (y, z) ⟨hy.1, hz.2⟩
  simpa [Real.norm_eq_abs] using h

private lemma clarkeDirDeriv_wedgePenalty_single_coeff {K : ℕ} (ω lam : ℝ)
    {μStar cStar : Fin K → ℝ} {k : Fin K} (hc : 0 < |cStar k|) (s : ℝ) :
    VariationalAnalysis.clarkeDirDeriv
        (fun θ : (Fin K → ℝ) × (Fin K → ℝ) ↦
          lam * ∑ j : Fin K, |θ.2 j| * Real.sin (θ.1 j * ω) ^ 2)
        (μStar, cStar) (0, Pi.single k s) =
      (((lam * (if 0 < cStar k then 1 else -1) * s *
        Real.sin (μStar k * ω) ^ 2 : ℝ)) : EReal) := by
  let σ : ℝ := if 0 < cStar k then 1 else -1
  let L_pen := fun θ : (Fin K → ℝ) × (Fin K → ℝ) ↦
    lam * ∑ j : Fin K, |θ.2 j| * Real.sin (θ.1 j * ω) ^ 2
  have hc_ne : cStar k ≠ 0 := abs_pos.mp hc
  let U : Set ((Fin K → ℝ) × (Fin K → ℝ)) :=
    {q | |q.2 k - cStar k| < |cStar k| / 2}
  have hU : U ∈ 𝓝 (μStar, cStar) := by
    have hcont : Continuous (fun q : (Fin K → ℝ) × (Fin K → ℝ) ↦ |q.2 k - cStar k|) :=
      (((continuous_apply k).comp continuous_snd).sub continuous_const).abs
    have hmem : |(μStar, cStar).2 k - cStar k| < |cStar k| / 2 := by simp [half_pos hc]
    exact (isOpen_lt hcont continuous_const).mem_nhds hmem
  let T : Set ℝ := Set.Ioo 0 ((|cStar k| / 2) / (|s| + 1))
  have hT : T ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (div_pos (half_pos hc) (by positivity))
  let vSnd : Fin K → ℝ := Pi.single k s
  have hev : (fun p : ((Fin K → ℝ) × (Fin K → ℝ)) × ℝ ↦
      (L_pen (p.1 + p.2 • ((0 : Fin K → ℝ), vSnd)) - L_pen p.1) / p.2) =ᶠ[
        𝓝 (μStar, cStar) ×ˢ 𝓝[>] (0 : ℝ)]
      fun p ↦ lam * σ * s * Real.sin (p.1.1 k * ω) ^ 2 := by
    filter_upwards [Filter.prod_mem_prod hU hT] with p ⟨hpU, hpT⟩
    have hpU' : |p.1.2 k - cStar k| < |cStar k| / 2 := hpU
    have ht_pos : 0 < p.2 := hpT.1
    have hts : |p.2 * s| < |cStar k| / 2 := by
      have h1 : p.2 * (|s| + 1) < |cStar k| / 2 :=
        (lt_div_iff₀ (by positivity : (0 : ℝ) < |s| + 1)).mp hpT.2
      rw [abs_mul, abs_of_pos ht_pos]
      nlinarith [abs_nonneg s]
    have hsum_diff : (∑ j : Fin K, |(p.1.2 + p.2 • vSnd) j| *
          Real.sin (p.1.1 j * ω) ^ 2) -
        (∑ j : Fin K, |p.1.2 j| * Real.sin (p.1.1 j * ω) ^ 2) =
        (|p.1.2 k + p.2 * s| - |p.1.2 k|) * Real.sin (p.1.1 k * ω) ^ 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
      · simp [vSnd, sub_mul]
      · intro j _ hjk
        simp [vSnd, Pi.single_eq_of_ne hjk]
      · intro hk
        exact False.elim (hk (Finset.mem_univ k))
    have habs_diff : |p.1.2 k + p.2 * s| - |p.1.2 k| = p.2 * (σ * s) := by
      rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
      · have h_abs_c : |cStar k| = -cStar k := abs_of_neg hc_neg
        have hq_neg : p.1.2 k < 0 := by linarith [(abs_lt.mp hpU').2, h_abs_c]
        have hqs_neg : p.1.2 k + p.2 * s < 0 := by
          linarith [(abs_lt.mp hpU').2, (abs_lt.mp hts).2, h_abs_c]
        have hσ : σ = -1 := by simp [σ, not_lt_of_gt hc_neg]
        rw [abs_of_neg hqs_neg, abs_of_neg hq_neg, hσ]
        ring
      · have h_abs_c : |cStar k| = cStar k := abs_of_pos hc_pos
        have hq_pos : 0 < p.1.2 k := by linarith [(abs_lt.mp hpU').1, h_abs_c]
        have hqs_pos : 0 < p.1.2 k + p.2 * s := by
          linarith [(abs_lt.mp hpU').1, (abs_lt.mp hts).1, h_abs_c]
        have hσ : σ = 1 := by simp [σ, hc_pos]
        rw [abs_of_pos hqs_pos, abs_of_pos hq_pos, hσ]
        ring
    dsimp only [L_pen]
    have hp_fst : (p.1 + p.2 • ((0 : Fin K → ℝ), vSnd)).1 = p.1.1 := by simp
    have hp_snd : (p.1 + p.2 • ((0 : Fin K → ℝ), vSnd)).2 = p.1.2 + p.2 • vSnd := rfl
    rw [hp_fst, hp_snd, ← mul_sub, hsum_diff, habs_diff]
    field_simp [ht_pos.ne']
  have hcont_lim : Filter.Tendsto
      (fun p : ((Fin K → ℝ) × (Fin K → ℝ)) × ℝ ↦ lam * σ * s * Real.sin (p.1.1 k * ω) ^ 2)
      (𝓝 (μStar, cStar) ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝 (lam * σ * s * Real.sin (μStar k * ω) ^ 2)) := by
    have hc_map : Continuous (fun p : ((Fin K → ℝ) × (Fin K → ℝ)) × ℝ ↦
        lam * σ * s * Real.sin (p.1.1 k * ω) ^ 2) :=
      continuous_const.mul ((Real.continuous_sin.comp
        ((((continuous_apply k).comp continuous_fst).comp continuous_fst).mul
          continuous_const)).pow 2)
    exact (hc_map.tendsto ((μStar, cStar), (0 : ℝ))).mono_left
      ((Filter.prod_mono_right (𝓝 (μStar, cStar)) nhdsWithin_le_nhds).trans_eq
        nhds_prod_eq.symm)
  have hlim_real : Filter.Tendsto (fun p : ((Fin K → ℝ) × (Fin K → ℝ)) × ℝ ↦
      (L_pen (p.1 + p.2 • ((0 : Fin K → ℝ), vSnd)) - L_pen p.1) / p.2)
      (𝓝 (μStar, cStar) ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝 (lam * σ * s * Real.sin (μStar k * ω) ^ 2)) :=
    hcont_lim.congr' hev.symm
  rw [VariationalAnalysis.clarkeDirDeriv_def]
  exact ((continuous_coe_real_ereal.tendsto _).comp hlim_real).limsup_eq

/-- Constraint-aware critical-point quantization: at any Clarke stationary point
$(\mu^*, c^*)$ ($0 \in \partial_C \mathcal{L}(\mu^*, c^*)$) of `wedgeAugmentedLoss` with
$\omega > 0$, $\lambda \neq 0$, zero collocation PDE residual loss, zero boundary loss, and
$C^1$ parameter dependence of the PDE and boundary evaluations at $(\mu^*, c^*)$, every active
term ($|c_k^*| > 0$) satisfies $\sin(\mu_k^* \omega) = 0$, and if $\mu_k^* \ge 0$ then
$\mu_k^* \in \{n \pi / \omega \mid n \in \mathbb{N}\}$. -/
theorem constraint_aware_critical_points {K : ℕ}
    {ansatz : (Fin K → ℝ) → (Fin K → ℝ) → X → ℝ}
    {D : (X → ℝ) → X → W} {f : X → W}
    {B_op : (X → ℝ) → X → B} {g : X → B}
    {pts_r : ι_r → X} {pts_b : ι_b → X}
    {ω lam : ℝ} {μStar cStar : Fin K → ℝ} {k : Fin K}
    (hω : 0 < ω) (hlam : lam ≠ 0)
    (hD : ∀ i : ι_r, ContDiffAt ℝ 1
      (fun θ : (Fin K → ℝ) × (Fin K → ℝ) ↦ D (ansatz θ.1 θ.2) (pts_r i)) (μStar, cStar))
    (hB : ∀ j : ι_b, ContDiffAt ℝ 1
      (fun θ : (Fin K → ℝ) × (Fin K → ℝ) ↦ B_op (ansatz θ.1 θ.2) (pts_b j)) (μStar, cStar))
    (hcrit : (0 : ((Fin K → ℝ) × (Fin K → ℝ)) →L[ℝ] ℝ) ∈
      VariationalAnalysis.clarkeSubdiff
        (wedgeAugmentedLoss ansatz D f B_op g pts_r pts_b ω lam) (μStar, cStar))
    (hres : msnResidualLoss (Function.uncurry ansatz) D f pts_r (μStar, cStar) = 0)
    (hbc : msnBoundaryLoss (Function.uncurry ansatz) B_op g pts_b (μStar, cStar) = 0)
    (hc : 0 < |cStar k|) :
    Real.sin (μStar k * ω) = 0 ∧
      (0 ≤ μStar k → μStar k ∈ {x : ℝ | ∃ n : ℕ, x = (n : ℝ) * Real.pi / ω}) := by
  have hres' : (∑ i : ι_r,
      ‖D (ansatz (μStar, cStar).1 (μStar, cStar).2) (pts_r i) - f (pts_r i)‖ ^ 2) /
      (Fintype.card ι_r : ℝ) = 0 := by
    simpa only [msnResidualLoss_apply, Function.uncurry_apply_pair] using hres
  have hbc' : (∑ j : ι_b,
      ‖B_op (ansatz (μStar, cStar).1 (μStar, cStar).2) (pts_b j) - g (pts_b j)‖ ^ 2) /
      (Fintype.card ι_b : ℝ) = 0 := by
    simpa only [msnBoundaryLoss_apply, Function.uncurry_apply_pair] using hbc
  have hf_res : HasStrictFDerivAt (msnResidualLoss (Function.uncurry ansatz) D f pts_r)
      (0 : ((Fin K → ℝ) × (Fin K → ℝ)) →L[ℝ] ℝ) (μStar, cStar) := by
    have heq : msnResidualLoss (Function.uncurry ansatz) D f pts_r =
        fun x ↦ (∑ i : ι_r, ‖D (ansatz x.1 x.2) (pts_r i) - f (pts_r i)‖ ^ 2) /
          (Fintype.card ι_r : ℝ) :=
      funext fun x ↦ msnResidualLoss_apply (Function.uncurry ansatz) D f pts_r x
    rw [heq]
    exact hasStrictFDerivAt_meanSq_zero (fun i ↦ (hD i).sub contDiffAt_const) hres'
  have hf_bc : HasStrictFDerivAt (msnBoundaryLoss (Function.uncurry ansatz) B_op g pts_b)
      (0 : ((Fin K → ℝ) × (Fin K → ℝ)) →L[ℝ] ℝ) (μStar, cStar) := by
    have heq : msnBoundaryLoss (Function.uncurry ansatz) B_op g pts_b =
        fun x ↦ (∑ j : ι_b, ‖B_op (ansatz x.1 x.2) (pts_b j) - g (pts_b j)‖ ^ 2) /
          (Fintype.card ι_b : ℝ) :=
      funext fun x ↦ msnBoundaryLoss_apply (Function.uncurry ansatz) B_op g pts_b x
    rw [heq]
    exact hasStrictFDerivAt_meanSq_zero (fun j ↦ (hB j).sub contDiffAt_const) hbc'
  let L_fit : (Fin K → ℝ) × (Fin K → ℝ) → ℝ :=
    msnResidualLoss (Function.uncurry ansatz) D f pts_r +
      msnBoundaryLoss (Function.uncurry ansatz) B_op g pts_b
  let L_pen : (Fin K → ℝ) × (Fin K → ℝ) → ℝ := fun θ ↦
    lam * ∑ j : Fin K, |θ.2 j| * Real.sin (θ.1 j * ω) ^ 2
  have hf_fit : HasStrictFDerivAt L_fit
      (0 : ((Fin K → ℝ) × (Fin K → ℝ)) →L[ℝ] ℝ) (μStar, cStar) := by
    simpa only [add_zero] using hf_res.add hf_bc
  have hlip_fit := isLocallyLipschitzAt_of_hasStrictFDerivAt_zero hf_fit
  have heq_aug : wedgeAugmentedLoss ansatz D f B_op g pts_r pts_b ω lam = L_fit + L_pen :=
    funext fun θ ↦ wedgeAugmentedLoss_def ansatz D f B_op g pts_r pts_b ω lam θ
  have hineq : ∀ s : ℝ,
      0 ≤ lam * (if 0 < cStar k then 1 else -1) * s * Real.sin (μStar k * ω) ^ 2 := by
    intro s
    let v : (Fin K → ℝ) × (Fin K → ℝ) := (0, Pi.single k s)
    have h0 : ((0 : ℝ) : EReal) ≤ VariationalAnalysis.clarkeDirDeriv
        (L_fit + L_pen) (μStar, cStar) v := by
      have hm := (VariationalAnalysis.mem_clarkeSubdiff_iff.mp hcrit) v
      rw [heq_aug] at hm
      simpa only [zero_apply, EReal.coe_zero] using hm
    have hadd := VariationalAnalysis.clarkeDirDeriv_add_le
      (f := L_fit) (g := L_pen) (Or.inl hlip_fit) v
    rw [hf_fit.clarkeDirDeriv_eq v, zero_apply, EReal.coe_zero, zero_add,
      clarkeDirDeriv_wedgePenalty_single_coeff ω lam hc s] at hadd
    exact EReal.coe_le_coe_iff.mp (h0.trans hadd)
  have hpos := hineq 1
  have hneg := hineq (-1)
  have hprod_zero : lam * (if 0 < cStar k then 1 else -1) * Real.sin (μStar k * ω) ^ 2 = 0 := by
    linarith
  have hσ_ne : (if 0 < cStar k then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
  have hsin_sq : Real.sin (μStar k * ω) ^ 2 = 0 := by
    rcases mul_eq_zero.mp hprod_zero with h1 | h2
    · exact False.elim ((mul_ne_zero hlam hσ_ne) h1)
    · exact h2
  have hsin : Real.sin (μStar k * ω) = 0 := sq_eq_zero_iff.mp hsin_sq
  refine ⟨hsin, fun hμ ↦ ?_⟩
  rcases eq_or_lt_of_le hμ with hμ0 | hμ_pos
  · exact ⟨0, by simp [← hμ0]⟩
  · obtain ⟨n, _, hn⟩ := (sin_mul_eq_zero_iff_pos hω hμ_pos).mp hsin
    exact ⟨n, hn⟩

/-- Smooth Fréchet critical-point corollary: any Fréchet stationary point
(`HasFDerivAt ... 0 (μStar, cStar)`) of `wedgeAugmentedLoss` with zero residual and boundary
losses satisfies $\sin(\mu_k^* \omega) = 0$ and $\mu_k^* \in \{n\pi/\omega \mid n \in \mathbb{N}\}$
whenever $|c_k^*| > 0$ and $\mu_k^* \ge 0$. -/
theorem frechet_constraint_aware_critical_points {K : ℕ}
    {ansatz : (Fin K → ℝ) → (Fin K → ℝ) → X → ℝ}
    {D : (X → ℝ) → X → W} {f : X → W}
    {B_op : (X → ℝ) → X → B} {g : X → B}
    {pts_r : ι_r → X} {pts_b : ι_b → X}
    {ω lam : ℝ} {μStar cStar : Fin K → ℝ} {k : Fin K}
    (hω : 0 < ω) (hlam : lam ≠ 0)
    (hD : ∀ i : ι_r, ContDiffAt ℝ 1
      (fun θ : (Fin K → ℝ) × (Fin K → ℝ) ↦ D (ansatz θ.1 θ.2) (pts_r i)) (μStar, cStar))
    (hB : ∀ j : ι_b, ContDiffAt ℝ 1
      (fun θ : (Fin K → ℝ) × (Fin K → ℝ) ↦ B_op (ansatz θ.1 θ.2) (pts_b j)) (μStar, cStar))
    (hfderiv : HasFDerivAt
      (wedgeAugmentedLoss ansatz D f B_op g pts_r pts_b ω lam)
      (0 : ((Fin K → ℝ) × (Fin K → ℝ)) →L[ℝ] ℝ) (μStar, cStar))
    (hres : msnResidualLoss (Function.uncurry ansatz) D f pts_r (μStar, cStar) = 0)
    (hbc : msnBoundaryLoss (Function.uncurry ansatz) B_op g pts_b (μStar, cStar) = 0)
    (hc : 0 < |cStar k|) :
    Real.sin (μStar k * ω) = 0 ∧
      (0 ≤ μStar k → μStar k ∈ {x : ℝ | ∃ n : ℕ, x = (n : ℝ) * Real.pi / ω}) := by
  have hfrechet : (0 : ((Fin K → ℝ) × (Fin K → ℝ)) →L[ℝ] ℝ) ∈
      VariationalAnalysis.frechetSubdiff
        (fun z ↦ ((wedgeAugmentedLoss ansatz D f B_op g pts_r pts_b ω lam z : ℝ) : EReal))
        (μStar, cStar) := by
    rw [VariationalAnalysis.mem_frechetSubdiff_coe_iff]
    intro ε hε
    filter_upwards [hfderiv.isLittleO.bound hε] with y hy
    simp only [zero_apply, sub_zero, add_zero, Real.norm_eq_abs] at hy ⊢
    linarith [neg_le_abs (wedgeAugmentedLoss ansatz D f B_op g pts_r pts_b ω lam y -
      wedgeAugmentedLoss ansatz D f B_op g pts_r pts_b ω lam (μStar, cStar))]
  exact constraint_aware_critical_points hω hlam hD hB
    (VariationalAnalysis.frechetSubdiff_coe_subset_clarkeSubdiff _ _ hfrechet) hres hbc hc

private lemma contDiff_wedgeAnsatz_eval {K : ℕ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContDiff ℝ 1 (fun θ : (Fin K → ℝ) × (Fin K → ℝ) ↦ wedgeAnsatz θ.1 θ.2 p) := by
  have heq : (fun θ : (Fin K → ℝ) × (Fin K → ℝ) ↦ wedgeAnsatz θ.1 θ.2 p) =
      fun θ ↦ ∑ k : Fin K, θ.2 k * Real.exp (Real.log p.1 * θ.1 k) *
        Real.sin (θ.1 k * p.2) := by
    ext θ
    simp [wedgeAnsatz_apply, Real.rpow_def_of_pos hp]
  rw [heq]
  have hterm : ∀ k : Fin K, ContDiff ℝ 1
      (fun θ : (Fin K → ℝ) × (Fin K → ℝ) ↦
        θ.2 k * Real.exp (Real.log p.1 * θ.1 k) * Real.sin (θ.1 k * p.2)) := by
    intro k
    have hμk : ContDiff ℝ 1 (fun θ : (Fin K → ℝ) × (Fin K → ℝ) ↦ θ.1 k) :=
      ((ContinuousLinearMap.proj (R := ℝ) k).comp
        (ContinuousLinearMap.fst ℝ (Fin K → ℝ) (Fin K → ℝ))).contDiff
    have hck : ContDiff ℝ 1 (fun θ : (Fin K → ℝ) × (Fin K → ℝ) ↦ θ.2 k) :=
      ((ContinuousLinearMap.proj (R := ℝ) k).comp
        (ContinuousLinearMap.snd ℝ (Fin K → ℝ) (Fin K → ℝ))).contDiff
    exact (hck.mul (Real.contDiff_exp.comp (contDiff_const.mul hμk))).mul
      (Real.contDiff_sin.comp (hμk.mul contDiff_const))
  exact ContDiff.sum fun k _ ↦ hterm k

/-- Concrete critical-point quantization for `wedgeAnsatz` under the polar Laplace operator and
Dirichlet boundary collocation on positive-radius boundary points: PDE residual loss vanishes
automatically, and any Clarke critical point $(\mu^*, c^*)$ with zero boundary loss and
$|c_k^*| > 0$ satisfies $\sin(\mu_k^* \omega) = 0$ and (for $\mu_k^* \ge 0$)
$\mu_k^* \in \{n \pi / \omega \mid n \in \mathbb{N}\}$. -/
theorem wedgeAnsatz_constraint_aware_critical_points {K : ℕ}
    {pts_r : ι_r → ℝ × ℝ} {pts_b : ι_b → ℝ × ℝ} {g : ℝ × ℝ → ℝ}
    {ω lam : ℝ} {μStar cStar : Fin K → ℝ} {k : Fin K}
    (hω : 0 < ω) (hlam : lam ≠ 0)
    (hpts_r : ∀ i : ι_r, 0 < (pts_r i).1)
    (hpts_b : ∀ j : ι_b, 0 < (pts_b j).1)
    (hcrit : (0 : ((Fin K → ℝ) × (Fin K → ℝ)) →L[ℝ] ℝ) ∈
      VariationalAnalysis.clarkeSubdiff
        (wedgeAugmentedLoss wedgeAnsatz
          (fun u p ↦ Geometry.Sphere.planarPolarLaplacian (Function.curry u) p.1 p.2) 0
          id g pts_r pts_b ω lam) (μStar, cStar))
    (hbc : msnBoundaryLoss (Function.uncurry wedgeAnsatz) id g pts_b (μStar, cStar) = 0)
    (hc : 0 < |cStar k|) :
    msnResidualLoss (Function.uncurry wedgeAnsatz)
        (fun u p ↦ Geometry.Sphere.planarPolarLaplacian (Function.curry u) p.1 p.2) 0
        pts_r (μStar, cStar) = 0 ∧
      Real.sin (μStar k * ω) = 0 ∧
      (0 ≤ μStar k → μStar k ∈ {x : ℝ | ∃ n : ℕ, x = (n : ℝ) * Real.pi / ω}) := by
  have hres := msnResidualLoss_wedgeAnsatz_eq_zero hpts_r μStar cStar
  have hD : ∀ i : ι_r, ContDiffAt ℝ 1
      (fun θ : (Fin K → ℝ) × (Fin K → ℝ) ↦
        Geometry.Sphere.planarPolarLaplacian (Function.curry (wedgeAnsatz θ.1 θ.2))
          (pts_r i).1 (pts_r i).2) (μStar, cStar) := by
    intro i
    have hzero : (fun θ : (Fin K → ℝ) × (Fin K → ℝ) ↦
        Geometry.Sphere.planarPolarLaplacian (Function.curry (wedgeAnsatz θ.1 θ.2))
          (pts_r i).1 (pts_r i).2) = fun _ ↦ 0 :=
      funext fun θ ↦ planarPolarLaplacian_wedgeAnsatz θ.1 θ.2 (hpts_r i) (pts_r i).2
    rw [hzero]
    exact contDiffAt_const
  have hB : ∀ j : ι_b, ContDiffAt ℝ 1
      (fun θ : (Fin K → ℝ) × (Fin K → ℝ) ↦ wedgeAnsatz θ.1 θ.2 (pts_b j)) (μStar, cStar) :=
    fun j ↦ (contDiff_wedgeAnsatz_eval (hpts_b j)).contDiffAt
  exact ⟨hres, constraint_aware_critical_points hω hlam hD hB hcrit hres hbc hc⟩

/-- Coordinate $\mu_k$-partial derivative of `wedgeAugmentedLoss` at a zero-residual,
zero-boundary-loss configuration $(\mu^*, c^*)$: both physics-fit terms contribute zero
$\mu_k$-derivative, leaving $\lambda |c_k^*| \omega \sin(2 \mu_k^* \omega)$. -/
theorem hasDerivAt_wedgeAugmentedLoss_mu {K : ℕ}
    {ansatz : (Fin K → ℝ) → (Fin K → ℝ) → X → ℝ}
    {D : (X → ℝ) → X → W} {f : X → W}
    {B_op : (X → ℝ) → X → B} {g : X → B}
    {pts_r : ι_r → X} {pts_b : ι_b → X}
    (ω lam : ℝ) {μStar cStar : Fin K → ℝ} (k : Fin K)
    (hD : ∀ i : ι_r, ContDiffAt ℝ 1
      (fun θ : (Fin K → ℝ) × (Fin K → ℝ) ↦ D (ansatz θ.1 θ.2) (pts_r i)) (μStar, cStar))
    (hB : ∀ j : ι_b, ContDiffAt ℝ 1
      (fun θ : (Fin K → ℝ) × (Fin K → ℝ) ↦ B_op (ansatz θ.1 θ.2) (pts_b j)) (μStar, cStar))
    (hres : msnResidualLoss (Function.uncurry ansatz) D f pts_r (μStar, cStar) = 0)
    (hbc : msnBoundaryLoss (Function.uncurry ansatz) B_op g pts_b (μStar, cStar) = 0) :
    HasDerivAt (fun t : ℝ ↦ wedgeAugmentedLoss ansatz D f B_op g pts_r pts_b ω lam
        (Function.update μStar k t, cStar))
      (lam * |cStar k| * ω * Real.sin (2 * μStar k * ω)) (μStar k) := by
  have hres' : (∑ i : ι_r,
      ‖D (ansatz (μStar, cStar).1 (μStar, cStar).2) (pts_r i) - f (pts_r i)‖ ^ 2) /
      (Fintype.card ι_r : ℝ) = 0 := by
    simpa only [msnResidualLoss_apply, Function.uncurry_apply_pair] using hres
  have hbc' : (∑ j : ι_b,
      ‖B_op (ansatz (μStar, cStar).1 (μStar, cStar).2) (pts_b j) - g (pts_b j)‖ ^ 2) /
      (Fintype.card ι_b : ℝ) = 0 := by
    simpa only [msnBoundaryLoss_apply, Function.uncurry_apply_pair] using hbc
  have hf_res : HasFDerivAt (msnResidualLoss (Function.uncurry ansatz) D f pts_r)
      (0 : ((Fin K → ℝ) × (Fin K → ℝ)) →L[ℝ] ℝ) (Function.update μStar k (μStar k), cStar) := by
    rw [Function.update_eq_self]
    have heq : msnResidualLoss (Function.uncurry ansatz) D f pts_r =
        fun x ↦ (∑ i : ι_r, ‖D (ansatz x.1 x.2) (pts_r i) - f (pts_r i)‖ ^ 2) /
          (Fintype.card ι_r : ℝ) :=
      funext fun x ↦ msnResidualLoss_apply (Function.uncurry ansatz) D f pts_r x
    rw [heq]
    exact (hasStrictFDerivAt_meanSq_zero (fun i ↦ (hD i).sub contDiffAt_const) hres').hasFDerivAt
  have hf_bc : HasFDerivAt (msnBoundaryLoss (Function.uncurry ansatz) B_op g pts_b)
      (0 : ((Fin K → ℝ) × (Fin K → ℝ)) →L[ℝ] ℝ) (Function.update μStar k (μStar k), cStar) := by
    rw [Function.update_eq_self]
    have heq : msnBoundaryLoss (Function.uncurry ansatz) B_op g pts_b =
        fun x ↦ (∑ j : ι_b, ‖B_op (ansatz x.1 x.2) (pts_b j) - g (pts_b j)‖ ^ 2) /
          (Fintype.card ι_b : ℝ) :=
      funext fun x ↦ msnBoundaryLoss_apply (Function.uncurry ansatz) B_op g pts_b x
    rw [heq]
    exact (hasStrictFDerivAt_meanSq_zero (fun j ↦ (hB j).sub contDiffAt_const) hbc').hasFDerivAt
  have hcurve : HasDerivAt (fun t : ℝ ↦ (Function.update μStar k t, cStar))
      (Pi.single k (1 : ℝ), (0 : Fin K → ℝ)) (μStar k) :=
    (hasDerivAt_update μStar k (μStar k)).prodMk (hasDerivAt_const (μStar k) cStar)
  have hd_res : HasDerivAt (fun t : ℝ ↦ msnResidualLoss (Function.uncurry ansatz) D f pts_r
      (Function.update μStar k t, cStar)) 0 (μStar k) :=
    (HasFDerivAt.comp_hasDerivAt (μStar k) hf_res hcurve).congr_deriv rfl
  have hd_bc : HasDerivAt (fun t : ℝ ↦ msnBoundaryLoss (Function.uncurry ansatz) B_op g pts_b
      (Function.update μStar k t, cStar)) 0 (μStar k) :=
    (HasFDerivAt.comp_hasDerivAt (μStar k) hf_bc hcurve).congr_deriv rfl
  have hd_pen : HasDerivAt (fun t : ℝ ↦ lam * ∑ j : Fin K,
      |cStar j| * Real.sin (Function.update μStar k t j * ω) ^ 2)
      (lam * |cStar k| * ω * Real.sin (2 * μStar k * ω)) (μStar k) :=
    ((hasDerivAt_wedgeConstraintLoss_mu ω (fun j ↦ |cStar j|) μStar k).const_mul lam).congr_deriv
      (by ring)
  have heq_goal : (fun t : ℝ ↦ wedgeAugmentedLoss ansatz D f B_op g pts_r pts_b ω lam
      (Function.update μStar k t, cStar)) =
      ((fun t : ℝ ↦ msnResidualLoss (Function.uncurry ansatz) D f pts_r
          (Function.update μStar k t, cStar)) +
        (fun t : ℝ ↦ msnBoundaryLoss (Function.uncurry ansatz) B_op g pts_b
          (Function.update μStar k t, cStar))) +
        fun t : ℝ ↦ lam * ∑ j : Fin K,
          |cStar j| * Real.sin (Function.update μStar k t j * ω) ^ 2 :=
    funext fun t ↦ wedgeAugmentedLoss_def ansatz D f B_op g pts_r pts_b ω lam
      (Function.update μStar k t, cStar)
  rw [heq_goal]
  simpa only [zero_add] using (hd_res.add hd_bc).add hd_pen

/-- Concrete non-vacuity instantiation on the $270^\circ$ Kondratiev re-entrant corner
($\omega = 3\pi / 2$, $K = 1$, $\mu^* = ![2 / 3]$, $c^* = ![1]$, $\lambda = 1$) with interior
and boundary collocation points on the sector and boundary data $r^{2/3} \sin(2\theta / 3)$,
jointly witnessing zero PDE residual loss, zero boundary loss, Clarke stationarity, active
coefficient $|c_0^*| > 0$, and leading Kondratiev quantization $\mu_0^* = 2 / 3 \in
\{n \pi / \omega \mid n \in \mathbb{N}\}$. -/
theorem kondratiev_reentrant_corner_critical_point :
    let ω : ℝ := 3 * Real.pi / 2
    let pts_r : Fin 1 → ℝ × ℝ := ![(1 / 2, Real.pi / 2)]
    let pts_b : Fin 3 → ℝ × ℝ := ![(1, 0), (1, ω), (1, 3 * Real.pi / 4)]
    let g : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ (2 / 3 : ℝ) * Real.sin ((2 / 3 : ℝ) * p.2)
    let μStar : Fin 1 → ℝ := ![2 / 3]
    let cStar : Fin 1 → ℝ := ![1]
    let D := fun (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) ↦
      Geometry.Sphere.planarPolarLaplacian (Function.curry u) p.1 p.2
    msnResidualLoss (Function.uncurry wedgeAnsatz) D 0 pts_r (μStar, cStar) = 0 ∧
      msnBoundaryLoss (Function.uncurry wedgeAnsatz) id g pts_b (μStar, cStar) = 0 ∧
      (0 : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ) ∈
        VariationalAnalysis.clarkeSubdiff
          (wedgeAugmentedLoss wedgeAnsatz D 0 id g pts_r pts_b ω 1) (μStar, cStar) ∧
      0 < |cStar 0| ∧
      Real.sin (μStar 0 * ω) = 0 ∧
      μStar 0 ∈ {x : ℝ | ∃ n : ℕ, x = (n : ℝ) * Real.pi / ω} := by
  intro ω pts_r pts_b g μStar cStar D
  have hω : 0 < ω := by dsimp [ω]; positivity
  have hpts_r : ∀ i : Fin 1, 0 < (pts_r i).1 := by
    intro i; fin_cases i; dsimp [pts_r]; norm_num
  have hpts_b : ∀ j : Fin 3, 0 < (pts_b j).1 := by
    intro j; fin_cases j <;> (dsimp [pts_b]; norm_num)
  have hbc : msnBoundaryLoss (Function.uncurry wedgeAnsatz) id g pts_b (μStar, cStar) = 0 := by
    rw [msnBoundaryLoss_def]
    refine NeuralNetwork.boundaryLoss_eq_zero_of_exact id g pts_b fun j ↦ ?_
    simp [wedgeAnsatz_apply, μStar, cStar, g]
  have hres := msnResidualLoss_wedgeAnsatz_eq_zero hpts_r μStar cStar
  have hsin : Real.sin (μStar 0 * ω) = 0 := by
    dsimp [μStar, ω]
    rw [show (2 / 3 : ℝ) * (3 * Real.pi / 2) = Real.pi by ring, Real.sin_pi]
  have hloss_zero : wedgeAugmentedLoss wedgeAnsatz D 0 id g pts_r pts_b ω 1 (μStar, cStar) = 0 := by
    rw [wedgeAugmentedLoss_def, hres, hbc, Fin.sum_univ_one, hsin]
    ring
  have hmin : IsLocalMin
      (wedgeAugmentedLoss wedgeAnsatz D 0 id g pts_r pts_b ω 1) (μStar, cStar) := by
    refine Filter.Eventually.of_forall fun θ ↦ ?_
    rw [hloss_zero]
    exact wedgeAugmentedLoss_nonneg wedgeAnsatz D 0 id g pts_r pts_b ω zero_le_one θ
  have hcrit := VariationalAnalysis.zero_mem_clarkeSubdiff_of_isLocalMin hmin
  have hc : 0 < |cStar 0| := by simp [cStar]
  have hmain := wedgeAnsatz_constraint_aware_critical_points hω one_ne_zero hpts_r hpts_b
    hcrit hbc hc
  exact ⟨hres, hbc, hcrit, hc, hmain.2.1, hmain.2.2 (by simp [μStar]; norm_num)⟩

end ConstraintAwareCriticalPoints

end Papers.arxiv_2601_22751
