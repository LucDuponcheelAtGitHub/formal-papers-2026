module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christopher W. Curtis and David M. Bortz,
"Weak-form Extended Dynamic Mode Decomposition", arXiv:2607.25950 (v1),
https://arxiv.org/abs/2607.25950. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Dynamics.Semigroup.Koopman
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Matrix.Normed

/-!
# Weak-Form Extended Dynamic Mode Decomposition: Generator, Pencil, and Galerkin Residual

This module formalizes the continuous-time analytical foundations and modal forecasting error of
Weak-form Extended Dynamic Mode Decomposition (WEDMD) from Section 2 (including Sections 2.1, 2.2,
and 2.4) of Christopher W. Curtis and David M. Bortz, *Weak-form Extended Dynamic Mode
Decomposition* (`arXiv:2607.25950v1`):

1. **Vector-field Koopman generator and exponential modal evolution**: directional-derivative
   generator `vecFieldKoopmanGen`, chain-rule differentiation along ODE trajectories, compatibility
   with `Dynamics.Semigroup.HasKoopmanGenerator`, and exact exponential evolution of generator
   eigenfunctions along trajectories and semiflows (`Dynamics.Semigroup.koopmanOp`).
2. **Weak-form integration by parts and WEDMD matrix pencil**: temporal integration-by-parts
   identities against $C^1$ test functions vanishing at the endpoints $0$ and $t_f$, continuous-time
   Gram and derivative matrices `wedmdGramMatrix` and `wedmdDerivMatrix`, dictionary-expansion
   identities, the generalized eigenvalue problem $\lambda G w = -D w$, and Moore–Penrose
   pseudoinverse reduction $(G^+ D) w = -\lambda w$ under full column rank via `Matrix.pinv`
   (composite Trapezoid Rule discretization is developed in `TrapezoidDiscretization.lean`).
3. **Closure residual and Galerkin orthogonality**: row-vector Koopman closure residual
   `wedmdClosureResidual`, exact weak residual identity valid for arbitrary continuous dictionary
   trajectories, and Galerkin orthogonality characterizing $(G W) \Lambda = -D W$.
4. **Mode time-stepping relative error and 2D witness**: single-mode and maximum relative
   forecasting error `wedmdModeRelErrorSq` and `wedmdMaxModeRelErrorSq` ($\mathcal{E}_c^2(r)$),
   nonnegativity, exact zero-error characterization under nonvanishing denominator, and a concrete
   two-dimensional system on `EuclideanSpace ℝ (Fin 2)` jointly satisfying all hypotheses.

## Main declarations

- `vecFieldKoopmanGen`, `vecFieldKoopmanGen_eq_of_hasFDerivAt`,
  `hasDerivAt_comp_vecFieldKoopmanGen`, `hasKoopmanGenerator_vecFieldKoopmanGen`,
  `trajectory_eq_exp_smul_of_vecFieldKoopmanGen_eq`,
  `koopmanOp_eq_exp_smul_of_vecFieldKoopmanGen_eq`.
- `integral_smul_vecFieldKoopmanGen_eq_integral_smul_deriv`,
  `integral_smul_vecFieldKoopmanGen_eq_neg_integral_deriv_smul`,
  `weak_eigenfunction_integral_eq`.
- `wedmdGramMatrix`, `wedmdDerivMatrix`, `wedmdGramMatrix_mulVec_apply`,
  `wedmdDerivMatrix_mulVec_apply`, `smul_wedmdGramMatrix_mulVec_eq_neg_wedmdDerivMatrix_mulVec`,
  `pinv_mul_self_of_mulVec_injective`, `pinv_mul_mulVec_eq_neg_smul_of_pencil`,
  `wedmdGramMatrix_pinv_mul_derivMatrix_mulVec_eq`.
- `wedmdClosureResidual`, `wedmdClosureResidual_zero_of_init`, `wedmd_weak_residual_identity`,
  `wedmd_galerkin_orthogonality_iff`.
- `wedmdModeRelErrorSq`, `wedmdMaxModeRelErrorSq`, `wedmdModeRelErrorSq_nonneg`,
  `wedmdMaxModeRelErrorSq_nonneg`, `wedmdModeRelErrorSq_eq_zero_iff`,
  `wedmdMaxModeRelErrorSq_eq_zero_iff`, `planarDamped_wedmd_joint_witness`.

## Source correspondence

Source file: `main.tex` (`arXiv:2607.25950v1`):
- Section 2, equations for $\mathcal{K}^t g$, $\mathcal{L}g = \mathbf{f}(\mathbf{x})\cdot\nabla g$,
  and $\mathcal{L}\phi = \lambda \phi \implies \mathcal{K}^t \phi = e^{t\lambda}\phi$ (ll. 60–79):
  `vecFieldKoopmanGen`, `hasDerivAt_comp_vecFieldKoopmanGen`,
  `hasKoopmanGenerator_vecFieldKoopmanGen`,
  `trajectory_eq_exp_smul_of_vecFieldKoopmanGen_eq`,
  `trajectory_eq_complexExp_of_vecFieldKoopmanGen_eq`,
  `trajectory_eq_realExp_of_vecFieldKoopmanGen_eq`,
  `koopmanOp_eq_exp_smul_of_vecFieldKoopmanGen_eq`,
  `koopmanOp_eq_complexExp_of_vecFieldKoopmanGen_eq`,
  `koopmanOp_eq_realExp_of_vecFieldKoopmanGen_eq`.
- Section 2, weak-form integration by parts, dictionary expansion, and pencil $\lambda G w = -D w$
  (ll. 90–123): `integral_smul_vecFieldKoopmanGen_eq_integral_smul_deriv`,
  `integral_smul_vecFieldKoopmanGen_eq_neg_integral_deriv_smul`,
  `integral_smul_deriv_comp_eq_neg_integral_deriv_smul`, `weak_eigenfunction_integral_eq`,
  `wedmdGramMatrix`, `wedmdDerivMatrix`, `wedmdGramMatrix_mulVec_apply`,
  `wedmdDerivMatrix_mulVec_apply`,
  `smul_wedmdGramMatrix_mulVec_eq_neg_wedmdDerivMatrix_mulVec`.
- Section 2.1, full-column-rank Moore–Penrose pseudoinverse reduction $G^+ D w = -\lambda w$
  (ll. 250–258): `pinv_mul_self_of_mulVec_injective`, `pinv_mul_mulVec_eq_neg_smul_of_pencil`,
  `pinv_mul_mulVec_eq_neg_smul_of_ker_eq_zero`, `wedmdGramMatrix_pinv_mul_derivMatrix_mulVec_eq`.
- Section 2.2, closure residual $R(t, x)$ and Galerkin orthogonality (ll. 265–278):
  `wedmdClosureResidual`, `wedmdClosureResidual_zero_of_init`, `wedmd_weak_residual_identity`,
  `wedmd_galerkin_orthogonality_iff`.
- Section 2.4, mode time-stepping relative error $\mathcal{E}_c^2(r)$ (ll. 409–413):
  `wedmdModeRelErrorSq`, `wedmdMaxModeRelErrorSq`, `wedmdModeRelErrorSq_nonneg`,
  `wedmdMaxModeRelErrorSq_nonneg`, `wedmdModeRelErrorSq_eq_zero_iff`,
  `wedmdMaxModeRelErrorSq_eq_zero_iff`, `wedmdModeRelErrorSq_eq_zero_of_trajectory_eigenfunction`.

## Formalization Notes

- In `arXiv:2607.25950v1`, Section 2.1 (p. 6, l. 258), immediately after displaying
  $\mathbf{G}^{-P}\mathbf{D}\mathbf{w} = -\lambda\mathbf{w}$, the prose states "where
  $\mathbf{G}^{-P}$ is the Moore-Penrose pseudoinverse of $\mathbf{D}$", which is a typographical
  slip for the Moore–Penrose pseudoinverse of $\mathbf{G}$ (`G.pinv`; a concrete counterexample to
  substituting `D.pinv` is proved in `wedmdGramMatrix_pinv_deriv_typo_counterexample` in
  `LinearSystems.lean`).
-/

public section

namespace Papers.arxiv_2607_25950

open Dynamics MeasureTheory Set
open scoped Matrix

/-! ### 1. Vector-field Koopman generator and exponential eigenfunction evolution -/

section VecFieldGenerator

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Directional-derivative Koopman generator $(\mathcal{L}_f g)(x) = Dg(x)(f(x))$ associated with
a vector field $f : E \to E$ acting on an observable $g : E \to F$. -/
@[nolint defsWithUnderscore]
noncomputable def vecFieldKoopmanGen (f : E → E) (g : E → F) (x : E) : F :=
  fderiv ℝ g x (f x)

lemma vecFieldKoopmanGen_def (f : E → E) (g : E → F) :
    vecFieldKoopmanGen f g = fun x ↦ fderiv ℝ g x (f x) := by rfl

@[simp, grind =] lemma vecFieldKoopmanGen_apply (f : E → E) (g : E → F) (x : E) :
    vecFieldKoopmanGen f g x = fderiv ℝ g x (f x) := by rfl

/-- Evaluation of `vecFieldKoopmanGen` from an explicit Fréchet derivative `g'` at `x`. -/
lemma vecFieldKoopmanGen_eq_of_hasFDerivAt {g : E → F} {g' : E →L[ℝ] F} {x : E}
    (hg : HasFDerivAt g g' x) (f : E → E) : vecFieldKoopmanGen f g x = g' (f x) := by
  rw [vecFieldKoopmanGen_apply, hg.fderiv]

/-- **Chain-rule bridge along an ODE trajectory.** If $y : \mathbb{R} \to E$ satisfies
$\dot{y}(t) = f(y(t))$ at $t$ and $g : E \to F$ is differentiable at $y(t)$, then
$s \mapsto g(y(s))$ has derivative $(\mathcal{L}_f g)(y(t))$ at $t$. -/
theorem hasDerivAt_comp_vecFieldKoopmanGen {f : E → E} {g : E → F} {y : ℝ → E} {t : ℝ}
    (hy : HasDerivAt y (f (y t)) t) (hg : DifferentiableAt ℝ g (y t)) :
    HasDerivAt (fun s ↦ g (y s)) (vecFieldKoopmanGen f g (y t)) t :=
  hg.hasFDerivAt.comp_hasDerivAt t hy

/-- Pointwise derivative form of `hasDerivAt_comp_vecFieldKoopmanGen`: along a solution trajectory
$\dot{y}(t) = f(y(t))$, $\frac{d}{dt}(g \circ y)(t) = (\mathcal{L}_f g)(y(t))$. -/
theorem deriv_comp_eq_vecFieldKoopmanGen {f : E → E} {g : E → F} {y : ℝ → E} {t : ℝ}
    (hy : HasDerivAt y (f (y t)) t) (hg : DifferentiableAt ℝ g (y t)) :
    deriv (g ∘ y) t = vecFieldKoopmanGen f g (y t) :=
  (hasDerivAt_comp_vecFieldKoopmanGen hy hg).deriv

/-- **Bridge to `Dynamics.Semigroup.HasKoopmanGenerator`.** If a semiflow $\Phi : \mathbb{R} \to
E \to E$ has right time-derivative $f(x)$ at $t = 0$ for every $x \in E$ and $g : E \to F$ is
differentiable everywhere, then $g$ has infinitesimal Koopman generator `vecFieldKoopmanGen f g`. -/
theorem hasKoopmanGenerator_vecFieldKoopmanGen {Φ : ℝ → E → E} {f : E → E}
    {g : E → F} (hΦ : Semigroup.IsSemiflow Φ)
    (hderiv : ∀ x : E, HasDerivWithinAt (fun t : ℝ ↦ Φ t x) (f x) (Ici (0 : ℝ)) 0)
    (hg : ∀ x : E, DifferentiableAt ℝ g x) :
    Semigroup.HasKoopmanGenerator Φ g (vecFieldKoopmanGen f g) := by
  intro x
  have hcomp := (hg (Φ 0 x)).hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) (hderiv x)
  rwa [hΦ.map_zero x] at hcomp

end VecFieldGenerator

section EigenfunctionEvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If a semiflow $\Phi$ is generated by $f$, $g : E \to \mathbb{K}$ is differentiable everywhere,
and $(\mathcal{L}_f g)(x) = \lambda g(x)$ for all $x$, then $g$ is a Koopman generator
eigenfunction of $\Phi$ with eigenvalue $\lambda$. -/
theorem isKoopmanGenEigenfunction_of_vecFieldKoopmanGen_eq {𝕜 : Type*}
    [RCLike 𝕜] {Φ : ℝ → E → E} {f : E → E} {g : E → 𝕜} {lam : 𝕜}
    (hΦ : Semigroup.IsSemiflow Φ)
    (hderiv : ∀ x : E, HasDerivWithinAt (fun t : ℝ ↦ Φ t x) (f x) (Ici (0 : ℝ)) 0)
    (hg : ∀ x : E, DifferentiableAt ℝ g x)
    (heig : ∀ x : E, vecFieldKoopmanGen f g x = lam * g x) :
    Semigroup.IsKoopmanGenEigenfunction Φ g lam := by
  rw [Semigroup.isKoopmanGenEigenfunction_iff]
  have hgen := hasKoopmanGenerator_vecFieldKoopmanGen hΦ hderiv hg
  have heq : vecFieldKoopmanGen f g = lam • g := by
    ext x; rw [Pi.smul_apply, smul_eq_mul, heig x]
  rwa [heq] at hgen

/-- **Trajectory Koopman eigenfunction evolution (interior derivative form).** Over `[RCLike 𝕜]`,
if $y(0) = x$, $0 \le t_f$, $g \circ y$ is continuous on $[0, t_f]$, and on $(0, t_f)$ the curve
$y$ solves $\dot{y}(t) = f(y(t))$ with $g$ differentiable at $y(t)$ and
$(\mathcal{L}_f g)(y(t)) = \lambda g(y(t))$, then
$g(y(t_f)) = \exp(t_f \cdot \lambda)\, g(x)$. -/
theorem trajectory_eq_exp_smul_of_vecFieldKoopmanGen_eq_on_Ioo {𝕜 : Type*} [RCLike 𝕜]
    {f : E → E} {g : E → 𝕜} {y : ℝ → E} {x : E} {tf : ℝ} {lam : 𝕜}
    (hy0 : y 0 = x) (htf : 0 ≤ tf) (hcont : ContinuousOn (g ∘ y) (Icc 0 tf))
    (hy : ∀ t ∈ Ioo 0 tf, HasDerivAt y (f (y t)) t)
    (hg : ∀ t ∈ Ioo 0 tf, DifferentiableAt ℝ g (y t))
    (heig : ∀ t ∈ Ioo 0 tf, vecFieldKoopmanGen f g (y t) = lam * g (y t)) :
    g (y tf) = NormedSpace.exp (tf • lam) * g x := by
  let z : ℝ → 𝕜 := fun t ↦ NormedSpace.exp (t • (-lam)) * g (y t)
  have hz_cont : ContinuousOn z (Icc 0 tf) :=
    ((differentiable_exp_smul_const ℝ (-lam)).continuous.continuousOn).mul hcont
  have hz_deriv : ∀ t ∈ Ioo 0 tf, HasDerivAt z 0 t := by
    intro t ht
    have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (-lam)))
        (NormedSpace.exp (t • (-lam)) * (-lam)) t :=
      hasDerivAt_exp_smul_const (𝕂 := ℝ) (-lam) t
    have hgy : HasDerivAt (fun s : ℝ ↦ g (y s)) (lam * g (y t)) t := by
      rw [← heig t ht]; exact hasDerivAt_comp_vecFieldKoopmanGen (hy t ht) (hg t ht)
    exact (hexp.mul hgy).congr_deriv (by ring)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htf hz_cont hz_deriv
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hint
  have hztf : z tf = g x := by
    have h0 : z tf = z 0 := sub_eq_zero.mp hint.symm
    simpa [z, hy0] using h0
  calc g (y tf)
      = (NormedSpace.exp (tf • lam) * NormedSpace.exp (tf • (-lam))) * g (y tf) := by
          rw [smul_neg, ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right,
            add_neg_cancel, NormedSpace.exp_zero, one_mul]
    _ = NormedSpace.exp (tf • lam) * z tf := mul_assoc _ _ _
    _ = NormedSpace.exp (tf • lam) * g x := by rw [hztf]

/-- **Trajectory Koopman eigenfunction evolution.** Over `[RCLike 𝕜]`, if $y(0) = x$, $0 \le t_f$,
and for all $t \in [0, t_f]$ one has $\dot{y}(t) = f(y(t))$, $g$ differentiable at $y(t)$, and
$(\mathcal{L}_f g)(y(t)) = \lambda g(y(t))$, then $g(y(t_f)) = \exp(t_f \cdot \lambda)\, g(x)$. -/
theorem trajectory_eq_exp_smul_of_vecFieldKoopmanGen_eq {𝕜 : Type*} [RCLike 𝕜]
    {f : E → E} {g : E → 𝕜} {y : ℝ → E} {x : E} {tf : ℝ} {lam : 𝕜}
    (hy0 : y 0 = x) (htf : 0 ≤ tf)
    (hy : ∀ t ∈ Icc 0 tf, HasDerivAt y (f (y t)) t)
    (hg : ∀ t ∈ Icc 0 tf, DifferentiableAt ℝ g (y t))
    (heig : ∀ t ∈ Icc 0 tf, vecFieldKoopmanGen f g (y t) = lam * g (y t)) :
    g (y tf) = NormedSpace.exp (tf • lam) * g x := by
  have hcont : ContinuousOn (g ∘ y) (Icc 0 tf) := fun t ht ↦
    (hasDerivAt_comp_vecFieldKoopmanGen (hy t ht) (hg t ht)).continuousAt.continuousWithinAt
  exact trajectory_eq_exp_smul_of_vecFieldKoopmanGen_eq_on_Ioo hy0 htf hcont
    (fun t ht ↦ hy t (Ioo_subset_Icc_self ht))
    (fun t ht ↦ hg t (Ioo_subset_Icc_self ht))
    (fun t ht ↦ heig t (Ioo_subset_Icc_self ht))

/-- Complex-valued trajectory eigenfunction evolution:
$g(y(t_f)) = e^{t_f \lambda} g(x)$ for $0 \le t_f$. -/
theorem trajectory_eq_complexExp_of_vecFieldKoopmanGen_eq
    {f : E → E} {g : E → ℂ} {y : ℝ → E} {x : E} {tf : ℝ} {lam : ℂ}
    (hy0 : y 0 = x) (htf : 0 ≤ tf)
    (hy : ∀ t ∈ Icc 0 tf, HasDerivAt y (f (y t)) t)
    (hg : ∀ t ∈ Icc 0 tf, DifferentiableAt ℝ g (y t))
    (heig : ∀ t ∈ Icc 0 tf, vecFieldKoopmanGen f g (y t) = lam * g (y t)) :
    g (y tf) = Complex.exp ((tf : ℂ) * lam) * g x := by
  rw [trajectory_eq_exp_smul_of_vecFieldKoopmanGen_eq hy0 htf hy hg heig,
    Complex.exp_eq_exp_ℂ, Complex.real_smul]

/-- Real-valued trajectory eigenfunction evolution:
$g(y(t_f)) = e^{t_f \lambda} g(x)$ for $0 \le t_f$. -/
theorem trajectory_eq_realExp_of_vecFieldKoopmanGen_eq
    {f : E → E} {g : E → ℝ} {y : ℝ → E} {x : E} {tf : ℝ} {lam : ℝ}
    (hy0 : y 0 = x) (htf : 0 ≤ tf)
    (hy : ∀ t ∈ Icc 0 tf, HasDerivAt y (f (y t)) t)
    (hg : ∀ t ∈ Icc 0 tf, DifferentiableAt ℝ g (y t))
    (heig : ∀ t ∈ Icc 0 tf, vecFieldKoopmanGen f g (y t) = lam * g (y t)) :
    g (y tf) = Real.exp (tf * lam) * g x := by
  rw [trajectory_eq_exp_smul_of_vecFieldKoopmanGen_eq hy0 htf hy hg heig,
    Real.exp_eq_exp_ℝ, smul_eq_mul]

/-- **Semiflow Koopman eigenfunction evolution (`Dynamics.Semigroup.koopmanOp`).** Over
`[RCLike 𝕜]`, if a semiflow $\Phi$ with continuous forward orbits is generated by $f$, $g : E \to
\mathbb{K}$ is differentiable everywhere, and $(\mathcal{L}_f g)(x) = \lambda g(x)$ for all $x$,
then $(\mathcal{K}_\Phi^t g)(x) = \exp(t \cdot \lambda)\, g(x)$ for all $t \ge 0$ and $x \in E$. -/
theorem koopmanOp_eq_exp_smul_of_vecFieldKoopmanGen_eq {𝕜 : Type*} [RCLike 𝕜]
    {Φ : ℝ → E → E} {f : E → E} {g : E → 𝕜} {lam : 𝕜}
    (hΦ : Semigroup.IsSemiflow Φ)
    (hderiv : ∀ x : E, HasDerivWithinAt (fun t : ℝ ↦ Φ t x) (f x) (Ici (0 : ℝ)) 0)
    (hΦ_cont : ∀ x : E, ContinuousOn (fun t : ℝ ↦ Φ t x) (Ici (0 : ℝ)))
    (hg : ∀ x : E, DifferentiableAt ℝ g x)
    (heig : ∀ x : E, vecFieldKoopmanGen f g x = lam * g x)
    {t : ℝ} (ht : 0 ≤ t) (x : E) :
    Semigroup.koopmanOp Φ t g x = NormedSpace.exp (t • lam) * g x := by
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun z ↦ (hg z).continuousAt
  have horb : Semigroup.HasContinuousKoopmanOrbit Φ g := fun z ↦
    hg_cont.comp_continuousOn (hΦ_cont z)
  have hgen := isKoopmanGenEigenfunction_of_vecFieldKoopmanGen_eq hΦ hderiv hg heig
  rw [Semigroup.koopmanOp_apply]
  exact hΦ.apply_eq_exp_smul_of_isKoopmanGenEigenfunction horb hgen ht x

/-- Complex-valued semiflow Koopman eigenfunction evolution:
$(\mathcal{K}_\Phi^t g)(x) = e^{t \lambda} g(x)$ for all $t \ge 0$ and $x \in E$. -/
theorem koopmanOp_eq_complexExp_of_vecFieldKoopmanGen_eq
    {Φ : ℝ → E → E} {f : E → E} {g : E → ℂ} {lam : ℂ}
    (hΦ : Semigroup.IsSemiflow Φ)
    (hderiv : ∀ x : E, HasDerivWithinAt (fun t : ℝ ↦ Φ t x) (f x) (Ici (0 : ℝ)) 0)
    (hΦ_cont : ∀ x : E, ContinuousOn (fun t : ℝ ↦ Φ t x) (Ici (0 : ℝ)))
    (hg : ∀ x : E, DifferentiableAt ℝ g x)
    (heig : ∀ x : E, vecFieldKoopmanGen f g x = lam * g x)
    {t : ℝ} (ht : 0 ≤ t) (x : E) :
    Semigroup.koopmanOp Φ t g x = Complex.exp ((t : ℂ) * lam) * g x := by
  rw [koopmanOp_eq_exp_smul_of_vecFieldKoopmanGen_eq hΦ hderiv hΦ_cont hg heig ht x,
    Complex.exp_eq_exp_ℂ, Complex.real_smul]

/-- Real-valued semiflow Koopman eigenfunction evolution:
$(\mathcal{K}_\Phi^t g)(x) = e^{t \lambda} g(x)$ for all $t \ge 0$ and $x \in E$. -/
theorem koopmanOp_eq_realExp_of_vecFieldKoopmanGen_eq
    {Φ : ℝ → E → E} {f : E → E} {g : E → ℝ} {lam : ℝ}
    (hΦ : Semigroup.IsSemiflow Φ)
    (hderiv : ∀ x : E, HasDerivWithinAt (fun t : ℝ ↦ Φ t x) (f x) (Ici (0 : ℝ)) 0)
    (hΦ_cont : ∀ x : E, ContinuousOn (fun t : ℝ ↦ Φ t x) (Ici (0 : ℝ)))
    (hg : ∀ x : E, DifferentiableAt ℝ g x)
    (heig : ∀ x : E, vecFieldKoopmanGen f g x = lam * g x)
    {t : ℝ} (ht : 0 ≤ t) (x : E) :
    Semigroup.koopmanOp Φ t g x = Real.exp (t * lam) * g x := by
  rw [koopmanOp_eq_exp_smul_of_vecFieldKoopmanGen_eq hΦ hderiv hΦ_cont hg heig ht x,
    Real.exp_eq_exp_ℝ, smul_eq_mul]

end EigenfunctionEvolution

/-! ### 2. Weak-form integration by parts and continuous-time WEDMD pencil -/

section WeakIntegrationByParts

variable {E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [RCLike 𝕜]

/-- Along a trajectory $\dot{y}(t) = f(y(t))$ on $[0, t_f]$, integrating $\psi(t)$ against the
directional generator $(\mathcal{L}_f \varphi)(y(t))$ equals integrating $\psi(t)$ against the time
derivative $\frac{d}{dt}(\varphi \circ y)(t)$. -/
theorem integral_smul_vecFieldKoopmanGen_eq_integral_smul_deriv
    {f : E → E} {φ : E → 𝕜} {y : ℝ → E} {ψ : ℝ → ℝ} {tf : ℝ} (htf : 0 ≤ tf)
    (hy : ∀ t ∈ Icc 0 tf, HasDerivAt y (f (y t)) t)
    (hφ : ∀ t ∈ Icc 0 tf, DifferentiableAt ℝ φ (y t)) :
    ∫ t in (0 : ℝ)..tf, (ψ t) • vecFieldKoopmanGen f φ (y t) =
      ∫ t in (0 : ℝ)..tf, (ψ t) • deriv (φ ∘ y) t := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le htf] at ht
  rw [deriv_comp_eq_vecFieldKoopmanGen (hy t ht) (hφ t ht)]

/-- **Weak-form Koopman integration by parts.** For $0 \le t_f$ and a $C^1$ test function
$\psi : \mathbb{R} \to \mathbb{R}$ with $\psi(0) = \psi(t_f) = 0$, along any trajectory
$\dot{y}(t) = f(y(t))$ on $[0, t_f]$ with $\varphi$ differentiable at $y(t)$ and
$t \mapsto (\mathcal{L}_f \varphi)(y(t))$ continuous on $[0, t_f]$,
$\int_0^{t_f} \psi(t)\,(\mathcal{L}_f \varphi)(y(t))\,dt =
-\int_0^{t_f} \dot{\psi}(t)\,\varphi(y(t))\,dt$. -/
theorem integral_smul_vecFieldKoopmanGen_eq_neg_integral_deriv_smul
    {f : E → E} {φ : E → 𝕜} {y : ℝ → E} {ψ : ℝ → ℝ} {tf : ℝ}
    (htf : 0 ≤ tf) (hψ0 : ψ 0 = 0) (hψtf : ψ tf = 0) (hψ : ContDiff ℝ 1 ψ)
    (hy : ∀ t ∈ Icc 0 tf, HasDerivAt y (f (y t)) t)
    (hφ : ∀ t ∈ Icc 0 tf, DifferentiableAt ℝ φ (y t))
    (hL_cont : ContinuousOn (fun t ↦ vecFieldKoopmanGen f φ (y t)) (Icc 0 tf)) :
    ∫ t in (0 : ℝ)..tf, (ψ t) • vecFieldKoopmanGen f φ (y t) =
      -∫ t in (0 : ℝ)..tf, (deriv ψ t) • φ (y t) := by
  have hu : ∀ t ∈ uIcc 0 tf, HasDerivAt ψ (deriv ψ t) t := fun t _ ↦
    (hψ.differentiable_one t).hasDerivAt
  have hv : ∀ t ∈ uIcc 0 tf, HasDerivAt (fun s ↦ φ (y s)) (vecFieldKoopmanGen f φ (y t)) t := by
    rw [uIcc_of_le htf]
    exact fun t ht ↦ hasDerivAt_comp_vecFieldKoopmanGen (hy t ht) (hφ t ht)
  have hu' : IntervalIntegrable (deriv ψ) volume 0 tf :=
    hψ.continuous_deriv_one.intervalIntegrable 0 tf
  have hv' : IntervalIntegrable (fun t ↦ vecFieldKoopmanGen f φ (y t)) volume 0 tf :=
    hL_cont.intervalIntegrable_of_Icc htf
  rw [intervalIntegral.integral_smul_deriv_eq_deriv_smul hu hv hu' hv', hψtf, hψ0,
    zero_smul, zero_smul, sub_self, zero_sub]

/-- Time-derivative form of weak Koopman integration by parts: under the hypotheses of
`integral_smul_vecFieldKoopmanGen_eq_neg_integral_deriv_smul`,
$\int_0^{t_f} \psi(t)\,\frac{d}{dt}(\varphi \circ y)(t)\,dt =
-\int_0^{t_f} \dot{\psi}(t)\,\varphi(y(t))\,dt$. -/
theorem integral_smul_deriv_comp_eq_neg_integral_deriv_smul
    {f : E → E} {φ : E → 𝕜} {y : ℝ → E} {ψ : ℝ → ℝ} {tf : ℝ}
    (htf : 0 ≤ tf) (hψ0 : ψ 0 = 0) (hψtf : ψ tf = 0) (hψ : ContDiff ℝ 1 ψ)
    (hy : ∀ t ∈ Icc 0 tf, HasDerivAt y (f (y t)) t)
    (hφ : ∀ t ∈ Icc 0 tf, DifferentiableAt ℝ φ (y t))
    (hL_cont : ContinuousOn (fun t ↦ vecFieldKoopmanGen f φ (y t)) (Icc 0 tf)) :
    ∫ t in (0 : ℝ)..tf, (ψ t) • deriv (φ ∘ y) t =
      -∫ t in (0 : ℝ)..tf, (deriv ψ t) • φ (y t) := by
  rw [← integral_smul_vecFieldKoopmanGen_eq_integral_smul_deriv htf hy hφ,
    integral_smul_vecFieldKoopmanGen_eq_neg_integral_deriv_smul htf hψ0 hψtf hψ hy hφ hL_cont]

/-- **Weak-form Koopman eigenfunction equation.** If $\psi \in C^1(\mathbb{R})$ satisfies
$\psi(0) = \psi(t_f) = 0$ and $\varphi : E \to \mathbb{K}$ satisfies the generator eigenvalue
relation $(\mathcal{L}_f \varphi)(y(t)) = \lambda \varphi(y(t))$ along $\dot{y}(t) = f(y(t))$ on
$[0, t_f]$, then
$\lambda \int_0^{t_f} \psi(t)\,\varphi(y(t))\,dt =
-\int_0^{t_f} \dot{\psi}(t)\,\varphi(y(t))\,dt$. -/
theorem weak_eigenfunction_integral_eq
    {f : E → E} {φ : E → 𝕜} {y : ℝ → E} {ψ : ℝ → ℝ} {tf : ℝ} {lam : 𝕜}
    (htf : 0 ≤ tf) (hψ0 : ψ 0 = 0) (hψtf : ψ tf = 0) (hψ : ContDiff ℝ 1 ψ)
    (hy : ∀ t ∈ Icc 0 tf, HasDerivAt y (f (y t)) t)
    (hφ : ∀ t ∈ Icc 0 tf, DifferentiableAt ℝ φ (y t))
    (heig : ∀ t ∈ Icc 0 tf, vecFieldKoopmanGen f φ (y t) = lam * φ (y t)) :
    lam * (∫ t in (0 : ℝ)..tf, (ψ t) • φ (y t)) =
      -∫ t in (0 : ℝ)..tf, (deriv ψ t) • φ (y t) := by
  have hφy_cont : ContinuousOn (fun t ↦ φ (y t)) (Icc 0 tf) := fun t ht ↦
    (hasDerivAt_comp_vecFieldKoopmanGen (hy t ht) (hφ t ht)).continuousAt.continuousWithinAt
  have hL_cont : ContinuousOn (fun t ↦ vecFieldKoopmanGen f φ (y t)) (Icc 0 tf) :=
    (continuousOn_const.mul hφy_cont).congr fun t ht ↦ heig t ht
  rw [← integral_smul_vecFieldKoopmanGen_eq_neg_integral_deriv_smul htf hψ0 hψtf hψ hy hφ hL_cont,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le htf] at ht
  rw [heig t ht, mul_smul_comm]

end WeakIntegrationByParts

section WedmdContinuousMatrices

/-- Continuous-time WEDMD Gram matrix $G_{k l} = \int_0^{t_f} \psi_k(t)\,\theta_l(y(t))\,dt$ for a
test-function family $\psi : \kappa \to \mathbb{R} \to \mathbb{R}$, observable dictionary
$\theta : E \to \eta \to \mathbb{K}$, and trajectory $y : \mathbb{R} \to E$. -/
@[nolint defsWithUnderscore]
noncomputable def wedmdGramMatrix {E κ η 𝕜 : Type*} [RCLike 𝕜] (tf : ℝ) (ψ : κ → ℝ → ℝ)
    (θ : E → η → 𝕜) (y : ℝ → E) : Matrix κ η 𝕜 :=
  Matrix.of fun k l ↦ ∫ t in (0 : ℝ)..tf, (ψ k t) • θ (y t) l

lemma wedmdGramMatrix_def {E κ η 𝕜 : Type*} [RCLike 𝕜] (tf : ℝ) (ψ : κ → ℝ → ℝ)
    (θ : E → η → 𝕜) (y : ℝ → E) :
    wedmdGramMatrix tf ψ θ y = Matrix.of fun k l ↦ ∫ t in (0 : ℝ)..tf, (ψ k t) • θ (y t) l := by rfl

@[simp, grind =] lemma wedmdGramMatrix_apply {E κ η 𝕜 : Type*} [RCLike 𝕜] (tf : ℝ)
    (ψ : κ → ℝ → ℝ) (θ : E → η → 𝕜) (y : ℝ → E) (k : κ) (l : η) :
    wedmdGramMatrix tf ψ θ y k l = ∫ t in (0 : ℝ)..tf, (ψ k t) • θ (y t) l := by rfl

/-- Real-valued entry formula for `wedmdGramMatrix`. -/
lemma wedmdGramMatrix_apply_real {E κ η : Type*} (tf : ℝ) (ψ : κ → ℝ → ℝ)
    (θ : E → η → ℝ) (y : ℝ → E) (k : κ) (l : η) :
    wedmdGramMatrix tf ψ θ y k l = ∫ t in (0 : ℝ)..tf, ψ k t * θ (y t) l := by
  simp only [wedmdGramMatrix_apply, smul_eq_mul]

/-- Complex-valued entry formula for `wedmdGramMatrix`. -/
lemma wedmdGramMatrix_apply_complex {E κ η : Type*} (tf : ℝ) (ψ : κ → ℝ → ℝ)
    (θ : E → η → ℂ) (y : ℝ → E) (k : κ) (l : η) :
    wedmdGramMatrix tf ψ θ y k l = ∫ t in (0 : ℝ)..tf, (ψ k t : ℂ) * θ (y t) l := by
  simp only [wedmdGramMatrix_apply, Complex.real_smul]

/-- Continuous-time WEDMD test-derivative matrix
$D_{k l} = \int_0^{t_f} \dot{\psi}_k(t)\,\theta_l(y(t))\,dt$ for a test-function family
$\psi : \kappa \to \mathbb{R} \to \mathbb{R}$, observable dictionary
$\theta : E \to \eta \to \mathbb{K}$, and trajectory $y : \mathbb{R} \to E$. -/
@[nolint defsWithUnderscore]
noncomputable def wedmdDerivMatrix {E κ η 𝕜 : Type*} [RCLike 𝕜] (tf : ℝ) (ψ : κ → ℝ → ℝ)
    (θ : E → η → 𝕜) (y : ℝ → E) : Matrix κ η 𝕜 :=
  Matrix.of fun k l ↦ ∫ t in (0 : ℝ)..tf, (deriv (ψ k) t) • θ (y t) l

lemma wedmdDerivMatrix_def {E κ η 𝕜 : Type*} [RCLike 𝕜] (tf : ℝ) (ψ : κ → ℝ → ℝ)
    (θ : E → η → 𝕜) (y : ℝ → E) : wedmdDerivMatrix tf ψ θ y =
      Matrix.of fun k l ↦ ∫ t in (0 : ℝ)..tf, (deriv (ψ k) t) • θ (y t) l := by rfl

@[simp, grind =] lemma wedmdDerivMatrix_apply {E κ η 𝕜 : Type*} [RCLike 𝕜] (tf : ℝ)
    (ψ : κ → ℝ → ℝ) (θ : E → η → 𝕜) (y : ℝ → E) (k : κ) (l : η) :
    wedmdDerivMatrix tf ψ θ y k l = ∫ t in (0 : ℝ)..tf, (deriv (ψ k) t) • θ (y t) l := by rfl

/-- Real-valued entry formula for `wedmdDerivMatrix`. -/
lemma wedmdDerivMatrix_apply_real {E κ η : Type*} (tf : ℝ) (ψ : κ → ℝ → ℝ)
    (θ : E → η → ℝ) (y : ℝ → E) (k : κ) (l : η) :
    wedmdDerivMatrix tf ψ θ y k l = ∫ t in (0 : ℝ)..tf, deriv (ψ k) t * θ (y t) l := by
  simp only [wedmdDerivMatrix_apply, smul_eq_mul]

/-- Complex-valued entry formula for `wedmdDerivMatrix`. -/
lemma wedmdDerivMatrix_apply_complex {E κ η : Type*} (tf : ℝ) (ψ : κ → ℝ → ℝ)
    (θ : E → η → ℂ) (y : ℝ → E) (k : κ) (l : η) :
    wedmdDerivMatrix tf ψ θ y k l = ∫ t in (0 : ℝ)..tf, ((deriv (ψ k) t : ℝ) : ℂ) * θ (y t) l := by
  simp only [wedmdDerivMatrix_apply, Complex.real_smul]

/-- **Dictionary expansion identity for `wedmdGramMatrix`.** For a finite dictionary $\theta$ that
is continuous along $y$ on $[0, t_f]$ and a continuous test function $\psi_k$,
$(G w)_k = \int_0^{t_f} \psi_k(t) \sum_l w_l \theta_l(y(t))\,dt$. -/
theorem wedmdGramMatrix_mulVec_apply {E κ η 𝕜 : Type*} [Fintype η] [RCLike 𝕜]
    {tf : ℝ} {ψ : κ → ℝ → ℝ} {θ : E → η → 𝕜} {y : ℝ → E}
    (htf : 0 ≤ tf) (hθ : ContinuousOn (fun t ↦ θ (y t)) (Icc 0 tf))
    {k : κ} (hψ : ContinuousOn (ψ k) (Icc 0 tf)) (w : η → 𝕜) :
    (wedmdGramMatrix tf ψ θ y *ᵥ w) k =
      ∫ t in (0 : ℝ)..tf, (ψ k t) • ∑ l : η, w l * θ (y t) l := by
  change ∑ l : η, wedmdGramMatrix tf ψ θ y k l * w l = _
  have hint : ∀ l ∈ (Finset.univ : Finset η),
      IntervalIntegrable (fun t ↦ (ψ k t) • (w l * θ (y t) l)) volume 0 tf := by
    intro l _
    have hθl : ContinuousOn (fun t ↦ θ (y t) l) (Icc 0 tf) :=
      (continuous_apply l).comp_continuousOn hθ
    exact (hψ.smul (continuousOn_const.mul hθl)).intervalIntegrable_of_Icc htf
  have hterm : ∀ l : η, wedmdGramMatrix tf ψ θ y k l * w l =
      ∫ t in (0 : ℝ)..tf, (ψ k t) • (w l * θ (y t) l) := by
    intro l
    rw [wedmdGramMatrix_apply, ← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [smul_mul_assoc, mul_comm (θ (y t) l) (w l)]
  simp_rw [hterm]
  rw [← intervalIntegral.integral_finsetSum hint]
  exact intervalIntegral.integral_congr fun t _ ↦ (Finset.smul_sum).symm

/-- **Dictionary expansion identity for `wedmdDerivMatrix`.** For a finite dictionary $\theta$ that
is continuous along $y$ on $[0, t_f]$ and $\psi_k \in C^1(\mathbb{R})$,
$(D w)_k = \int_0^{t_f} \dot{\psi}_k(t) \sum_l w_l \theta_l(y(t))\,dt$. -/
theorem wedmdDerivMatrix_mulVec_apply {E κ η 𝕜 : Type*} [Fintype η] [RCLike 𝕜]
    {tf : ℝ} {ψ : κ → ℝ → ℝ} {θ : E → η → 𝕜} {y : ℝ → E}
    (htf : 0 ≤ tf) (hθ : ContinuousOn (fun t ↦ θ (y t)) (Icc 0 tf))
    {k : κ} (hψ : ContDiff ℝ 1 (ψ k)) (w : η → 𝕜) :
    (wedmdDerivMatrix tf ψ θ y *ᵥ w) k =
      ∫ t in (0 : ℝ)..tf, (deriv (ψ k) t) • ∑ l : η, w l * θ (y t) l := by
  change ∑ l : η, wedmdDerivMatrix tf ψ θ y k l * w l = _
  have hψ' : ContinuousOn (deriv (ψ k)) (Icc 0 tf) := hψ.continuous_deriv_one.continuousOn
  have hint : ∀ l ∈ (Finset.univ : Finset η),
      IntervalIntegrable (fun t ↦ (deriv (ψ k) t) • (w l * θ (y t) l)) volume 0 tf := by
    intro l _
    have hθl : ContinuousOn (fun t ↦ θ (y t) l) (Icc 0 tf) :=
      (continuous_apply l).comp_continuousOn hθ
    exact (hψ'.smul (continuousOn_const.mul hθl)).intervalIntegrable_of_Icc htf
  have hterm : ∀ l : η, wedmdDerivMatrix tf ψ θ y k l * w l =
      ∫ t in (0 : ℝ)..tf, (deriv (ψ k) t) • (w l * θ (y t) l) := by
    intro l
    rw [wedmdDerivMatrix_apply, ← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [smul_mul_assoc, mul_comm (θ (y t) l) (w l)]
  simp_rw [hterm]
  rw [← intervalIntegral.integral_finsetSum hint]
  exact intervalIntegral.integral_congr fun t _ ↦ (Finset.smul_sum).symm

/-- **Continuous-time WEDMD generalized eigenvalue pencil.** If the dictionary expansion
$\varphi(x) = \sum_l w_l \theta_l(x)$ satisfies $(\mathcal{L}_f \varphi)(y(t)) = \lambda
\varphi(y(t))$ along $\dot{y}(t) = f(y(t))$ on $[0, t_f]$ and each test function $\psi_k \in C^1$
vanishes at $0$ and $t_f$, then $\lambda (G w) = -D w$. -/
theorem smul_wedmdGramMatrix_mulVec_eq_neg_wedmdDerivMatrix_mulVec
    {E κ η 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype η] [RCLike 𝕜]
    {f : E → E} {tf : ℝ} {ψ : κ → ℝ → ℝ} {θ : E → η → 𝕜} {y : ℝ → E} {w : η → 𝕜} {lam : 𝕜}
    (htf : 0 ≤ tf)
    (hψ0 : ∀ k : κ, ψ k 0 = 0) (hψtf : ∀ k : κ, ψ k tf = 0)
    (hψ : ∀ k : κ, ContDiff ℝ 1 (ψ k))
    (hy : ∀ t ∈ Icc 0 tf, HasDerivAt y (f (y t)) t)
    (hθ : ContinuousOn (fun t ↦ θ (y t)) (Icc 0 tf))
    (hφ_diff : ∀ t ∈ Icc 0 tf, DifferentiableAt ℝ (fun x ↦ ∑ l : η, w l * θ x l) (y t))
    (heig : ∀ t ∈ Icc 0 tf,
      vecFieldKoopmanGen f (fun x ↦ ∑ l : η, w l * θ x l) (y t) =
        lam * ∑ l : η, w l * θ (y t) l) :
    lam • (wedmdGramMatrix tf ψ θ y *ᵥ w) = -(wedmdDerivMatrix tf ψ θ y *ᵥ w) := by
  ext k
  rw [Pi.smul_apply, smul_eq_mul, Pi.neg_apply,
    wedmdGramMatrix_mulVec_apply htf hθ (hψ k).continuous.continuousOn w,
    wedmdDerivMatrix_mulVec_apply htf hθ (hψ k) w]
  exact weak_eigenfunction_integral_eq (φ := fun x ↦ ∑ l : η, w l * θ x l)
    htf (hψ0 k) (hψtf k) (hψ k) hy hφ_diff heig

end WedmdContinuousMatrices

section PseudoinverseReduction

open scoped ComplexOrder

/-- **Left-inverse property of `Matrix.pinv` under full column rank.** For a matrix
$G : \mathrm{Matrix}\;\kappa\;\eta\;\mathbb{K}$ over `[RCLike 𝕜]` whose column multiplication map
`G.mulVec` is injective, $G^+ G = I$. -/
theorem pinv_mul_self_of_mulVec_injective {κ η 𝕜 : Type*} [Fintype κ] [Fintype η]
    [DecidableEq η] [RCLike 𝕜] {G : Matrix κ η 𝕜} (hG : Function.Injective G.mulVec) :
    G.pinv * G = 1 := by
  have hunit : IsUnit (Gᴴ * G) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective G).mpr hG
  have hdet : IsUnit (Gᴴ * G).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [Matrix.pinv_eq_of_mulVec_injective hG, Matrix.mul_assoc, (Gᴴ * G).nonsing_inv_mul hdet]

/-- **Moore–Penrose pseudoinverse reduction of the WEDMD pencil.** If $G$ has full column rank
(`Function.Injective G.mulVec`) and $(w, \lambda)$ solves the generalized eigenvalue problem
$\lambda (G w) = -(D w)$, then $(w, -\lambda)$ solves the standard eigenvalue problem
$(G^+ D) w = (-\lambda) w$. Note that `G.pinv` is the Moore–Penrose pseudoinverse of `G` (in
`arXiv:2607.25950v1` Section 2.1, l. 258, "pseudoinverse of $D$" is a typographical slip for the
pseudoinverse of $G$). -/
theorem pinv_mul_mulVec_eq_neg_smul_of_pencil {κ η 𝕜 : Type*} [Fintype κ] [Fintype η]
    [RCLike 𝕜] {G D : Matrix κ η 𝕜} {w : η → 𝕜} {lam : 𝕜}
    (hG : Function.Injective G.mulVec) (hpencil : lam • (G *ᵥ w) = -(D *ᵥ w)) :
    (G.pinv * D) *ᵥ w = (-lam) • w := by
  classical
  have hDw : D *ᵥ w = (-lam) • (G *ᵥ w) := by
    rw [neg_smul, ← neg_eq_iff_eq_neg]; exact hpencil.symm
  rw [← Matrix.mulVec_mulVec, hDw, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    pinv_mul_self_of_mulVec_injective hG, Matrix.one_mulVec]

/-- Trivial-kernel formulation of `pinv_mul_mulVec_eq_neg_smul_of_pencil`: if
$G v = 0 \implies v = 0$ for all $v$, then $\lambda (G w) = -(D w)$ implies
$(G^+ D) w = (-\lambda) w$. -/
theorem pinv_mul_mulVec_eq_neg_smul_of_ker_eq_zero {κ η 𝕜 : Type*} [Fintype κ] [Fintype η]
    [RCLike 𝕜] {G D : Matrix κ η 𝕜} {w : η → 𝕜} {lam : 𝕜}
    (hker : ∀ v : η → 𝕜, G *ᵥ v = 0 → v = 0) (hpencil : lam • (G *ᵥ w) = -(D *ᵥ w)) :
    (G.pinv * D) *ᵥ w = (-lam) • w := by
  refine pinv_mul_mulVec_eq_neg_smul_of_pencil (fun u v huv ↦ ?_) hpencil
  exact sub_eq_zero.mp (hker (u - v) (by rw [Matrix.mulVec_sub, huv, sub_self]))

/-- **Combined continuous-time WEDMD eigenproblem reduction.** When `wedmdGramMatrix tf ψ θ y` has
injective `mulVec` and $\varphi(x) = \sum_l w_l \theta_l(x)$ is an exact generator eigenfunction
along $y$ with eigenvalue $\lambda$, $w$ is an eigenvector of $G^+ D$ with eigenvalue $-\lambda$. -/
theorem wedmdGramMatrix_pinv_mul_derivMatrix_mulVec_eq
    {E κ η 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ] [Fintype η]
    [RCLike 𝕜]
    {f : E → E} {tf : ℝ} {ψ : κ → ℝ → ℝ} {θ : E → η → 𝕜} {y : ℝ → E} {w : η → 𝕜} {lam : 𝕜}
    (htf : 0 ≤ tf)
    (hψ0 : ∀ k : κ, ψ k 0 = 0) (hψtf : ∀ k : κ, ψ k tf = 0)
    (hψ : ∀ k : κ, ContDiff ℝ 1 (ψ k))
    (hy : ∀ t ∈ Icc 0 tf, HasDerivAt y (f (y t)) t)
    (hθ : ContinuousOn (fun t ↦ θ (y t)) (Icc 0 tf))
    (hφ_diff : ∀ t ∈ Icc 0 tf, DifferentiableAt ℝ (fun x ↦ ∑ l : η, w l * θ x l) (y t))
    (heig : ∀ t ∈ Icc 0 tf,
      vecFieldKoopmanGen f (fun x ↦ ∑ l : η, w l * θ x l) (y t) =
        lam * ∑ l : η, w l * θ (y t) l)
    (hG : Function.Injective (wedmdGramMatrix tf ψ θ y).mulVec) :
    ((wedmdGramMatrix tf ψ θ y).pinv * wedmdDerivMatrix tf ψ θ y) *ᵥ w = (-lam) • w :=
  pinv_mul_mulVec_eq_neg_smul_of_pencil hG
    (smul_wedmdGramMatrix_mulVec_eq_neg_wedmdDerivMatrix_mulVec htf hψ0 hψtf hψ hy hθ hφ_diff heig)

end PseudoinverseReduction

/-! ### 3. Closure residual and Galerkin orthogonality -/

section ClosureResidual

/-- Row-vector Koopman closure residual
$R(t, x)_m = (\Theta(y(t)) W)_m - (\Theta(x) W e^{t \Lambda})_m$ measuring the failure of a finite
dictionary subspace `(θ, W, Λ)` to evolve exponentially along a trajectory $y$ starting at $x$. -/
@[nolint defsWithUnderscore]
noncomputable def wedmdClosureResidual {E η μ 𝕜 : Type*} [Fintype η] [Fintype μ] [DecidableEq μ]
    [RCLike 𝕜] (θ : E → η → 𝕜) (W : Matrix η μ 𝕜) (Λ : Matrix μ μ 𝕜) (y : ℝ → E)
    (t : ℝ) (x : E) : μ → 𝕜 :=
  fun m ↦ Matrix.vecMul (θ (y t)) W m -
    Matrix.vecMul (Matrix.vecMul (θ x) W) (NormedSpace.exp (t • Λ)) m

lemma wedmdClosureResidual_def {E η μ 𝕜 : Type*} [Fintype η] [Fintype μ] [DecidableEq μ]
    [RCLike 𝕜] (θ : E → η → 𝕜) (W : Matrix η μ 𝕜) (Λ : Matrix μ μ 𝕜) (y : ℝ → E)
    (t : ℝ) (x : E) : wedmdClosureResidual θ W Λ y t x = fun m ↦ Matrix.vecMul (θ (y t)) W m -
      Matrix.vecMul (Matrix.vecMul (θ x) W) (NormedSpace.exp (t • Λ)) m := by rfl

@[simp, grind =] lemma wedmdClosureResidual_apply {E η μ 𝕜 : Type*} [Fintype η] [Fintype μ]
    [DecidableEq μ] [RCLike 𝕜] (θ : E → η → 𝕜) (W : Matrix η μ 𝕜) (Λ : Matrix μ μ 𝕜) (y : ℝ → E)
    (t : ℝ) (x : E) (m : μ) :
    wedmdClosureResidual θ W Λ y t x m = Matrix.vecMul (θ (y t)) W m -
      Matrix.vecMul (Matrix.vecMul (θ x) W) (NormedSpace.exp (t • Λ)) m := by rfl

/-- At $t = 0$, if $y(0) = x$, the Koopman closure residual vanishes identically. -/
@[simp] lemma wedmdClosureResidual_zero_of_init {E η μ 𝕜 : Type*} [Fintype η] [Fintype μ]
    [DecidableEq μ] [RCLike 𝕜] (θ : E → η → 𝕜) (W : Matrix η μ 𝕜) (Λ : Matrix μ μ 𝕜)
    {y : ℝ → E} {x : E} (hy0 : y 0 = x) :
    wedmdClosureResidual θ W Λ y 0 x = 0 := by
  ext m; simp [wedmdClosureResidual_apply, hy0]

section ResidualIdentityProof

open scoped Matrix.Norms.Operator

private lemma hasDerivAt_vecMul_exp_smul {μ 𝕜 : Type*} [Fintype μ] [DecidableEq μ] [RCLike 𝕜]
    (v₀ : μ → 𝕜) (Λ : Matrix μ μ 𝕜) (m : μ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Matrix.vecMul v₀ (NormedSpace.exp (s • Λ)) m)
      (Matrix.vecMul (Matrix.vecMul v₀ (NormedSpace.exp (t • Λ))) Λ m) t := by
  let L : Matrix μ μ 𝕜 →L[ℝ] 𝕜 :=
    { toLinearMap :=
        { toFun := fun M ↦ Matrix.vecMul v₀ M m
          map_add' := fun M N ↦ by rw [Matrix.vecMul_add, Pi.add_apply]
          map_smul' := fun r M ↦ by rw [Matrix.vecMul_smul, Pi.smul_apply, RingHom.id_apply] }
      cont := by
        change Continuous (fun M : Matrix μ μ 𝕜 ↦ ∑ n : μ, v₀ n * M n m)
        exact continuous_finsetSum _ fun n _ ↦
          continuous_const.mul ((continuous_apply m).comp (continuous_apply n)) }
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • Λ))
      (NormedSpace.exp (t • Λ) * Λ) t :=
    hasDerivAt_exp_smul_const (𝕂 := ℝ) Λ t
  refine (L.hasFDerivAt.comp_hasDerivAt t hexp).congr_deriv ?_
  change Matrix.vecMul v₀ (NormedSpace.exp (t • Λ) * Λ) m = _
  rw [Matrix.vecMul_vecMul]

private lemma integral_modal_exp_ibp_zero {μ 𝕜 : Type*} [Fintype μ] [DecidableEq μ] [RCLike 𝕜]
    {tf : ℝ} {ψk : ℝ → ℝ} (hψ0 : ψk 0 = 0) (hψtf : ψk tf = 0) (hψ : ContDiff ℝ 1 ψk)
    (v₀ : μ → 𝕜) (Λ : Matrix μ μ 𝕜) (m : μ) :
    ∫ t in (0 : ℝ)..tf,
      ((ψk t) • Matrix.vecMul (Matrix.vecMul v₀ (NormedSpace.exp (t • Λ))) Λ m +
        (deriv ψk t) • Matrix.vecMul v₀ (NormedSpace.exp (t • Λ)) m) = 0 := by
  let p : ℝ → 𝕜 := fun t ↦ Matrix.vecMul v₀ (NormedSpace.exp (t • Λ)) m
  let p' : ℝ → 𝕜 := fun t ↦ Matrix.vecMul (Matrix.vecMul v₀ (NormedSpace.exp (t • Λ))) Λ m
  have hp_deriv : ∀ t : ℝ, HasDerivAt p (p' t) t := hasDerivAt_vecMul_exp_smul v₀ Λ m
  have hp_cont : Continuous p := continuous_iff_continuousAt.mpr fun t ↦ (hp_deriv t).continuousAt
  have hp'_cont : Continuous p' := by
    change Continuous (fun t : ℝ ↦
      ∑ n : μ, (∑ j : μ, v₀ j * NormedSpace.exp (t • Λ) j n) * Λ n m)
    have hexp_cont : Continuous (fun t : ℝ ↦ NormedSpace.exp (t • Λ)) :=
      (differentiable_exp_smul_const ℝ Λ).continuous
    refine continuous_finsetSum _ fun n _ ↦ (continuous_finsetSum _ fun j _ ↦ ?_).mul
      continuous_const
    exact continuous_const.mul (hexp_cont.matrix_elem j n)
  have hprod_deriv : ∀ t ∈ uIcc 0 tf,
      HasDerivAt (fun s : ℝ ↦ (ψk s) • p s) ((ψk t) • p' t + (deriv ψk t) • p t) t :=
    fun t _ ↦ (hψ.differentiable_one t).hasDerivAt.smul (hp_deriv t)
  have hprod_int : IntervalIntegrable (fun t ↦ (ψk t) • p' t + (deriv ψk t) • p t) volume 0 tf :=
    ((hψ.continuous.smul hp'_cont).add (hψ.continuous_deriv_one.smul hp_cont)).intervalIntegrable
      0 tf
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv hprod_int,
    hψtf, hψ0, zero_smul, zero_smul, sub_self]

end ResidualIdentityProof

private lemma wedmdMatrix_mul_apply_eq_integral_vecMul {E η μ 𝕜 : Type*} [Fintype η] [RCLike 𝕜]
    {tf : ℝ} {φ : ℝ → ℝ} {θ : E → η → 𝕜} {y : ℝ → E}
    (htf : 0 ≤ tf) (hθ : ContinuousOn (fun t ↦ θ (y t)) (Icc 0 tf))
    (hφ : ContinuousOn φ (Icc 0 tf)) (W : Matrix η μ 𝕜) (m : μ) :
    (∑ l : η, (∫ t in (0 : ℝ)..tf, (φ t) • θ (y t) l) * W l m) =
      ∫ t in (0 : ℝ)..tf, (φ t) • Matrix.vecMul (θ (y t)) W m := by
  have hint : ∀ l ∈ (Finset.univ : Finset η),
      IntervalIntegrable (fun t ↦ (φ t) • (θ (y t) l * W l m)) volume 0 tf := by
    intro l _
    have hθl : ContinuousOn (fun t ↦ θ (y t) l) (Icc 0 tf) :=
      (continuous_apply l).comp_continuousOn hθ
    exact (hφ.smul (hθl.mul continuousOn_const)).intervalIntegrable_of_Icc htf
  have hterm : ∀ l : η, (∫ t in (0 : ℝ)..tf, (φ t) • θ (y t) l) * W l m =
      ∫ t in (0 : ℝ)..tf, (φ t) • (θ (y t) l * W l m) := by
    intro l
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun t _ ↦ smul_mul_assoc (φ t) (θ (y t) l) (W l m)
  simp_rw [hterm]
  rw [← intervalIntegral.integral_finsetSum hint]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Matrix.vecMul_apply_eq_sum, Finset.smul_sum]

/-- **Exact WEDMD weak residual identity.** For $0 \le t_f$, any trajectory $y$ along which
$\theta \circ y$ is continuous on $[0, t_f]$, any initial point $x \in E$, and any $C^1$ test
function $\psi_k$ with $\psi_k(0) = \psi_k(t_f) = 0$,
$-(D W)_{k m} = ((G W) \Lambda)_{k m} - \int_0^{t_f} \bigl(\psi_k(t)\,(R(t, x)\Lambda)_m +
\dot{\psi}_k(t)\,R(t, x)_m\bigr)\,dt$. -/
theorem wedmd_weak_residual_identity {E κ η μ 𝕜 : Type*} [Fintype η] [Fintype μ] [DecidableEq μ]
    [RCLike 𝕜] {tf : ℝ} {ψ : κ → ℝ → ℝ} {θ : E → η → 𝕜} {y : ℝ → E}
    (htf : 0 ≤ tf) (hθ : ContinuousOn (fun t ↦ θ (y t)) (Icc 0 tf))
    (W : Matrix η μ 𝕜) (Λ : Matrix μ μ 𝕜) (x : E) {k : κ}
    (hψ : ContDiff ℝ 1 (ψ k)) (hψ0 : ψ k 0 = 0) (hψtf : ψ k tf = 0) (m : μ) :
    -(wedmdDerivMatrix tf ψ θ y * W) k m =
      ((wedmdGramMatrix tf ψ θ y * W) * Λ) k m -
        ∫ t in (0 : ℝ)..tf,
          ((ψ k t) • Matrix.vecMul (wedmdClosureResidual θ W Λ y t x) Λ m +
            (deriv (ψ k) t) • wedmdClosureResidual θ W Λ y t x m) := by
  let u : ℝ → μ → 𝕜 := fun t ↦ Matrix.vecMul (θ (y t)) W
  let v₀ : μ → 𝕜 := Matrix.vecMul (θ x) W
  let p : ℝ → μ → 𝕜 := fun t ↦ Matrix.vecMul v₀ (NormedSpace.exp (t • Λ))
  have hu_cont : ∀ n : μ, ContinuousOn (fun t ↦ u t n) (Icc 0 tf) := fun n ↦
    continuousOn_finsetSum _ fun l _ ↦
      ((continuous_apply l).comp_continuousOn hθ).mul continuousOn_const
  have huΛ_cont : ContinuousOn (fun t ↦ Matrix.vecMul (u t) Λ m) (Icc 0 tf) :=
    continuousOn_finsetSum _ fun n _ ↦ (hu_cont n).mul continuousOn_const
  have hDW : (wedmdDerivMatrix tf ψ θ y * W) k m =
      ∫ t in (0 : ℝ)..tf, (deriv (ψ k) t) • u t m := by
    rw [Matrix.mul_apply]
    simp only [wedmdDerivMatrix_apply]
    exact wedmdMatrix_mul_apply_eq_integral_vecMul htf hθ
      hψ.continuous_deriv_one.continuousOn W m
  have hGWΛ : ((wedmdGramMatrix tf ψ θ y * W) * Λ) k m =
      ∫ t in (0 : ℝ)..tf, (ψ k t) • Matrix.vecMul (u t) Λ m := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [wedmdGramMatrix_apply]
    simpa only [u, Matrix.vecMul_vecMul] using
      wedmdMatrix_mul_apply_eq_integral_vecMul htf hθ hψ.continuous.continuousOn (W * Λ) m
  have hp_cont : ∀ n : μ, Continuous (fun t ↦ p t n) := by
    open scoped Matrix.Norms.Operator in
    intro n
    have hexp_cont : Continuous (fun t : ℝ ↦ NormedSpace.exp (t • Λ)) :=
      (differentiable_exp_smul_const ℝ Λ).continuous
    exact continuous_finsetSum _ fun j _ ↦
      continuous_const.mul (hexp_cont.matrix_elem j n)
  have hpΛ_cont : Continuous (fun t ↦ Matrix.vecMul (p t) Λ m) :=
    continuous_finsetSum _ fun n _ ↦ (hp_cont n).mul continuous_const
  have hint_u1 : IntervalIntegrable (fun t ↦ (ψ k t) • Matrix.vecMul (u t) Λ m) volume 0 tf :=
    (ContinuousOn.smul hψ.continuous.continuousOn huΛ_cont).intervalIntegrable_of_Icc htf
  have hint_u2 : IntervalIntegrable (fun t ↦ (deriv (ψ k) t) • u t m) volume 0 tf :=
    (ContinuousOn.smul hψ.continuous_deriv_one.continuousOn
      (hu_cont m)).intervalIntegrable_of_Icc htf
  have hint_p : IntervalIntegrable
      (fun t ↦ (ψ k t) • Matrix.vecMul (p t) Λ m + (deriv (ψ k) t) • p t m) volume 0 tf :=
    ((Continuous.smul hψ.continuous hpΛ_cont).add
      (Continuous.smul hψ.continuous_deriv_one (hp_cont m))).intervalIntegrable 0 tf
  have hsplit : ∀ t : ℝ,
      (ψ k t) • Matrix.vecMul (wedmdClosureResidual θ W Λ y t x) Λ m +
          (deriv (ψ k) t) • wedmdClosureResidual θ W Λ y t x m =
        ((ψ k t) • Matrix.vecMul (u t) Λ m + (deriv (ψ k) t) • u t m) -
          ((ψ k t) • Matrix.vecMul (p t) Λ m + (deriv (ψ k) t) • p t m) := by
    intro t
    have hR : wedmdClosureResidual θ W Λ y t x = u t - p t := by rfl
    have hRΛ : Matrix.vecMul (wedmdClosureResidual θ W Λ y t x) Λ m =
        Matrix.vecMul (u t) Λ m - Matrix.vecMul (p t) Λ m := by
      rw [hR, sub_eq_add_neg, Matrix.add_vecMul, Matrix.neg_vecMul, Pi.add_apply, Pi.neg_apply,
        ← sub_eq_add_neg]
    rw [hRΛ, wedmdClosureResidual_apply, smul_sub, smul_sub]
    abel
  have hint_res :
      ∫ t in (0 : ℝ)..tf,
        ((ψ k t) • Matrix.vecMul (wedmdClosureResidual θ W Λ y t x) Λ m +
          (deriv (ψ k) t) • wedmdClosureResidual θ W Λ y t x m) =
      ((wedmdGramMatrix tf ψ θ y * W) * Λ) k m + (wedmdDerivMatrix tf ψ θ y * W) k m := by
    simp_rw [hsplit]
    rw [intervalIntegral.integral_sub (hint_u1.add hint_u2) hint_p,
      integral_modal_exp_ibp_zero hψ0 hψtf hψ v₀ Λ m, sub_zero,
      intervalIntegral.integral_add hint_u1 hint_u2, ← hGWΛ, ← hDW]
  rw [hint_res]
  abel

/-- **WEDMD Galerkin orthogonality equivalence.** Under the hypotheses of
`wedmd_weak_residual_identity` for all $k \in \kappa$, $(G W) \Lambda = -(D W)$ holds if and only
if the closure residual $R(t, x)$ satisfies the Petrov–Galerkin orthogonality condition
$\int_0^{t_f} \bigl(\psi_k(t)\,(R(t, x)\Lambda)_m + \dot{\psi}_k(t)\,R(t, x)_m\bigr)\,dt = 0$
for all $k \in \kappa$ and $m \in \mu$. -/
theorem wedmd_galerkin_orthogonality_iff {E κ η μ 𝕜 : Type*} [Fintype η] [Fintype μ]
    [DecidableEq μ] [RCLike 𝕜] {tf : ℝ} {ψ : κ → ℝ → ℝ} {θ : E → η → 𝕜} {y : ℝ → E}
    (htf : 0 ≤ tf) (hθ : ContinuousOn (fun t ↦ θ (y t)) (Icc 0 tf))
    (W : Matrix η μ 𝕜) (Λ : Matrix μ μ 𝕜) (x : E)
    (hψ : ∀ k : κ, ContDiff ℝ 1 (ψ k))
    (hψ0 : ∀ k : κ, ψ k 0 = 0) (hψtf : ∀ k : κ, ψ k tf = 0) :
    (wedmdGramMatrix tf ψ θ y * W) * Λ = -(wedmdDerivMatrix tf ψ θ y * W) ↔
      ∀ k : κ, ∀ m : μ,
        ∫ t in (0 : ℝ)..tf,
          ((ψ k t) • Matrix.vecMul (wedmdClosureResidual θ W Λ y t x) Λ m +
            (deriv (ψ k) t) • wedmdClosureResidual θ W Λ y t x m) = 0 := by
  rw [← Matrix.ext_iff]
  refine forall_congr' fun k ↦ forall_congr' fun m ↦ ?_
  rw [Matrix.neg_apply, wedmd_weak_residual_identity htf hθ W Λ x (hψ k) (hψ0 k) (hψtf k) m]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by rw [h, sub_zero]⟩

end ClosureResidual

/-! ### 4. Mode time-stepping relative error $\mathcal{E}_c(r)$ -/

section ModeRelativeError

/-- Squared time-stepping relative error of a single approximate Koopman mode `(w, lam)` over
discrete samples $1 \le j \le N$ with step size `dt`:
$\frac{\sum_{j=1}^N |\Theta(y_j) w - \Theta(x) w e^{j\,\delta t\,\lambda}|^2}
{\sum_{j=1}^N |\Theta(y_j) w|^2}$. -/
@[nolint defsWithUnderscore]
noncomputable def wedmdModeRelErrorSq {E η : Type*} [Fintype η] (N : ℕ) (dt : ℝ)
    (θ : E → η → ℂ) (x : E) (yData : ℕ → E) (w : η → ℂ) (lam : ℂ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 N,
      ‖dotProduct (θ (yData j)) w -
        dotProduct (θ x) w * Complex.exp (((j : ℝ) * dt : ℂ) * lam)‖ ^ 2) /
    (∑ j ∈ Finset.Icc 1 N, ‖dotProduct (θ (yData j)) w‖ ^ 2)

lemma wedmdModeRelErrorSq_def {E η : Type*} [Fintype η] (N : ℕ) (dt : ℝ)
    (θ : E → η → ℂ) (x : E) (yData : ℕ → E) (w : η → ℂ) (lam : ℂ) :
    wedmdModeRelErrorSq N dt θ x yData w lam =
      (∑ j ∈ Finset.Icc 1 N,
          ‖dotProduct (θ (yData j)) w -
            dotProduct (θ x) w * Complex.exp (((j : ℝ) * dt : ℂ) * lam)‖ ^ 2) /
        (∑ j ∈ Finset.Icc 1 N, ‖dotProduct (θ (yData j)) w‖ ^ 2) := by rfl

/-- Maximum squared time-stepping relative error $\mathcal{E}_c^2(r)$ across a nonempty finite
family of modes `(W.col m, lam m)` ($m \in \mu$). -/
@[nolint defsWithUnderscore]
noncomputable def wedmdMaxModeRelErrorSq {E η μ : Type*} [Fintype η] [Fintype μ] [Nonempty μ]
    (N : ℕ) (dt : ℝ) (θ : E → η → ℂ) (x : E) (yData : ℕ → E) (W : Matrix η μ ℂ)
    (lam : μ → ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun m : μ ↦
    wedmdModeRelErrorSq N dt θ x yData (W.col m) (lam m)

lemma wedmdMaxModeRelErrorSq_def {E η μ : Type*} [Fintype η] [Fintype μ] [Nonempty μ]
    (N : ℕ) (dt : ℝ) (θ : E → η → ℂ) (x : E) (yData : ℕ → E) (W : Matrix η μ ℂ)
    (lam : μ → ℂ) : wedmdMaxModeRelErrorSq N dt θ x yData W lam =
      Finset.univ.sup' Finset.univ_nonempty fun m : μ ↦
        wedmdModeRelErrorSq N dt θ x yData (W.col m) (lam m) := by rfl

/-- The squared single-mode time-stepping relative error `wedmdModeRelErrorSq` is nonnegative. -/
theorem wedmdModeRelErrorSq_nonneg {E η : Type*} [Fintype η] (N : ℕ) (dt : ℝ)
    (θ : E → η → ℂ) (x : E) (yData : ℕ → E) (w : η → ℂ) (lam : ℂ) :
    0 ≤ wedmdModeRelErrorSq N dt θ x yData w lam := by
  rw [wedmdModeRelErrorSq_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Every individual mode's squared relative error is bounded above by `wedmdMaxModeRelErrorSq`. -/
theorem wedmdModeRelErrorSq_le_wedmdMaxModeRelErrorSq {E η μ : Type*} [Fintype η] [Fintype μ]
    [Nonempty μ] (N : ℕ) (dt : ℝ) (θ : E → η → ℂ) (x : E) (yData : ℕ → E)
    (W : Matrix η μ ℂ) (lam : μ → ℂ) (m : μ) :
    wedmdModeRelErrorSq N dt θ x yData (W.col m) (lam m) ≤
      wedmdMaxModeRelErrorSq N dt θ x yData W lam :=
  Finset.le_sup' (fun m : μ ↦ wedmdModeRelErrorSq N dt θ x yData (W.col m) (lam m))
    (Finset.mem_univ m)

/-- Upper-bound characterization for `wedmdMaxModeRelErrorSq`. -/
theorem wedmdMaxModeRelErrorSq_le_iff {E η μ : Type*} [Fintype η] [Fintype μ] [Nonempty μ]
    (N : ℕ) (dt : ℝ) (θ : E → η → ℂ) (x : E) (yData : ℕ → E)
    (W : Matrix η μ ℂ) (lam : μ → ℂ) {B : ℝ} :
    wedmdMaxModeRelErrorSq N dt θ x yData W lam ≤ B ↔
      ∀ m : μ, wedmdModeRelErrorSq N dt θ x yData (W.col m) (lam m) ≤ B := by
  rw [wedmdMaxModeRelErrorSq_def, Finset.sup'_le_iff]
  exact ⟨fun h m ↦ h m (Finset.mem_univ m), fun h m _ ↦ h m⟩

/-- The maximum squared mode relative error $\mathcal{E}_c^2(r)$ is nonnegative. -/
theorem wedmdMaxModeRelErrorSq_nonneg {E η μ : Type*} [Fintype η] [Fintype μ] [Nonempty μ]
    (N : ℕ) (dt : ℝ) (θ : E → η → ℂ) (x : E) (yData : ℕ → E)
    (W : Matrix η μ ℂ) (lam : μ → ℂ) :
    0 ≤ wedmdMaxModeRelErrorSq N dt θ x yData W lam := by
  obtain ⟨m₀⟩ := ‹Nonempty μ›
  exact (wedmdModeRelErrorSq_nonneg N dt θ x yData (W.col m₀) (lam m₀)).trans
    (wedmdModeRelErrorSq_le_wedmdMaxModeRelErrorSq N dt θ x yData W lam m₀)

/-- **Exact zero-error characterization for `wedmdModeRelErrorSq`.** When the denominator
$\sum_{j=1}^N |\Theta(y_j) w|^2$ is nonzero, `wedmdModeRelErrorSq` vanishes if and only if the mode
evolves by exact exponential time-stepping $\Theta(y_j) w = \Theta(x) w e^{j\,\delta t\,\lambda}$ at
every sampled step $1 \le j \le N$. -/
theorem wedmdModeRelErrorSq_eq_zero_iff {E η : Type*} [Fintype η] {N : ℕ} {dt : ℝ}
    {θ : E → η → ℂ} {x : E} {yData : ℕ → E} {w : η → ℂ} {lam : ℂ}
    (hden : ∑ j ∈ Finset.Icc 1 N, ‖dotProduct (θ (yData j)) w‖ ^ 2 ≠ 0) :
    wedmdModeRelErrorSq N dt θ x yData w lam = 0 ↔
      ∀ j ∈ Finset.Icc 1 N,
        dotProduct (θ (yData j)) w =
          dotProduct (θ x) w * Complex.exp (((j : ℝ) * dt : ℂ) * lam) := by
  rw [wedmdModeRelErrorSq_def, div_eq_zero_iff, or_iff_left hden,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- **Exact zero-error characterization for `wedmdMaxModeRelErrorSq` ($\mathcal{E}_c^2(r) = 0$).**
When every mode column has nonvanishing sampled energy on $1 \le j \le N$, the maximum relative
error vanishes if and only if every mode satisfies exact exponential time-stepping across all
$1 \le j \le N$. -/
theorem wedmdMaxModeRelErrorSq_eq_zero_iff {E η μ : Type*} [Fintype η] [Fintype μ] [Nonempty μ]
    {N : ℕ} {dt : ℝ} {θ : E → η → ℂ} {x : E} {yData : ℕ → E}
    {W : Matrix η μ ℂ} {lam : μ → ℂ}
    (hden : ∀ m : μ, ∑ j ∈ Finset.Icc 1 N, ‖dotProduct (θ (yData j)) (W.col m)‖ ^ 2 ≠ 0) :
    wedmdMaxModeRelErrorSq N dt θ x yData W lam = 0 ↔
      ∀ m : μ, ∀ j ∈ Finset.Icc 1 N,
        dotProduct (θ (yData j)) (W.col m) =
          dotProduct (θ x) (W.col m) * Complex.exp (((j : ℝ) * dt : ℂ) * lam m) := by
  have hle0 : wedmdMaxModeRelErrorSq N dt θ x yData W lam = 0 ↔
      wedmdMaxModeRelErrorSq N dt θ x yData W lam ≤ 0 :=
    ⟨le_of_eq, fun h ↦ le_antisymm h (wedmdMaxModeRelErrorSq_nonneg N dt θ x yData W lam)⟩
  rw [hle0, wedmdMaxModeRelErrorSq_le_iff]
  refine forall_congr' fun m ↦ ?_
  have hm0 : wedmdModeRelErrorSq N dt θ x yData (W.col m) (lam m) ≤ 0 ↔
      wedmdModeRelErrorSq N dt θ x yData (W.col m) (lam m) = 0 :=
    ⟨fun h ↦ le_antisymm h (wedmdModeRelErrorSq_nonneg N dt θ x yData (W.col m) (lam m)),
      le_of_eq⟩
  rw [hm0, wedmdModeRelErrorSq_eq_zero_iff (hden m)]

/-- Along any continuous-time ODE trajectory $y$ with $y(0) = x$ and $0 \le \delta t$, if the
dictionary observable $z \mapsto \Theta(z) w$ is an exact generator eigenfunction with eigenvalue
`lam` and has nonvanishing sampled energy, then its sampled time series `j ↦ y (j * dt)` achieves
zero `wedmdModeRelErrorSq`. -/
theorem wedmdModeRelErrorSq_eq_zero_of_trajectory_eigenfunction
    {E η : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype η]
    {f : E → E} {N : ℕ} {dt : ℝ} {θ : E → η → ℂ} {y : ℝ → E} {x : E} {w : η → ℂ} {lam : ℂ}
    (hy0 : y 0 = x) (hdt : 0 ≤ dt)
    (hy : ∀ t ∈ Icc 0 ((N : ℝ) * dt), HasDerivAt y (f (y t)) t)
    (hφ : ∀ t ∈ Icc 0 ((N : ℝ) * dt),
      DifferentiableAt ℝ (fun z ↦ dotProduct (θ z) w) (y t))
    (heig : ∀ t ∈ Icc 0 ((N : ℝ) * dt),
      vecFieldKoopmanGen f (fun z ↦ dotProduct (θ z) w) (y t) =
        lam * dotProduct (θ (y t)) w)
    (hden : ∑ j ∈ Finset.Icc 1 N, ‖dotProduct (θ (y ((j : ℝ) * dt))) w‖ ^ 2 ≠ 0) :
    wedmdModeRelErrorSq N dt θ x (fun j ↦ y ((j : ℝ) * dt)) w lam = 0 := by
  rw [wedmdModeRelErrorSq_eq_zero_iff hden]
  intro j hj
  rw [Finset.mem_Icc] at hj
  have hjdt_nonneg : 0 ≤ (j : ℝ) * dt := mul_nonneg (Nat.cast_nonneg j) hdt
  have hsub : Icc 0 ((j : ℝ) * dt) ⊆ Icc 0 ((N : ℝ) * dt) :=
    Icc_subset_Icc_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.2) hdt)
  have hev := trajectory_eq_complexExp_of_vecFieldKoopmanGen_eq (g := fun z ↦
    dotProduct (θ z) w) hy0 hjdt_nonneg
    (fun t ht ↦ hy t (hsub ht)) (fun t ht ↦ hφ t (hsub ht)) (fun t ht ↦ heig t (hsub ht))
  have hcast : (((j : ℝ) * dt : ℝ) : ℂ) = (j : ℝ) * (dt : ℂ) := by push_cast; rfl
  rw [hev, hcast, mul_comm (Complex.exp _)]

end ModeRelativeError

/-! ### 5. Concrete two-dimensional joint satisfiability witness on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarWitness

/-- Two-dimensional anisotropic linear damping vector field $f(x_0, x_1) = (-x_0, -2 x_1)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def planarDampedVecField (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x 0, -(2 : ℝ) * x 1]

lemma planarDampedVecField_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarDampedVecField x = WithLp.toLp 2 ![-x 0, -(2 : ℝ) * x 1] := by rfl

@[simp, grind =] lemma planarDampedVecField_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarDampedVecField x 0 = -x 0 := by rfl

@[simp, grind =] lemma planarDampedVecField_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarDampedVecField x 1 = -(2 : ℝ) * x 1 := by rfl

/-- Exact flow $\Phi_t(x_0, x_1) = (e^{-t} x_0, e^{-2 t} x_1)$ of `planarDampedVecField` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def planarDampedFlow (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.exp (-t) * x 0, Real.exp (-(2 : ℝ) * t) * x 1]

lemma planarDampedFlow_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarDampedFlow t x =
      WithLp.toLp 2 ![Real.exp (-t) * x 0, Real.exp (-(2 : ℝ) * t) * x 1] := by rfl

@[simp, grind =] lemma planarDampedFlow_apply_zero (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarDampedFlow t x 0 = Real.exp (-t) * x 0 := by rfl

@[simp, grind =] lemma planarDampedFlow_apply_one (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarDampedFlow t x 1 = Real.exp (-(2 : ℝ) * t) * x 1 := by rfl

/-- Complex-valued canonical coordinate observable dictionary $\theta(x) = (x_0, x_1) \in
\mathbb{C}^2$ on `EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
def planarDampedDict (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℂ :=
  ![(x 0 : ℂ), (x 1 : ℂ)]

lemma planarDampedDict_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarDampedDict x = ![(x 0 : ℂ), (x 1 : ℂ)] := by rfl

@[simp, grind =] lemma planarDampedDict_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarDampedDict x 0 = (x 0 : ℂ) := by rfl

@[simp, grind =] lemma planarDampedDict_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarDampedDict x 1 = (x 1 : ℂ) := by rfl

/-- Smooth polynomial test-function pair on $[0, 1]$ vanishing to second order at $t = 0$ and
$t = 1$: $\psi_0(t) = t^2(1 - t)^2$ and $\psi_1(t) = t^3(1 - t)^2$. -/
@[nolint defsWithUnderscore]
def planarBumpTest : Fin 2 → ℝ → ℝ :=
  ![fun t ↦ t ^ 2 * (1 - t) ^ 2, fun t ↦ t ^ 3 * (1 - t) ^ 2]

lemma planarBumpTest_def :
    planarBumpTest = ![fun t ↦ t ^ 2 * (1 - t) ^ 2, fun t ↦ t ^ 3 * (1 - t) ^ 2] := by rfl

@[simp, grind =] lemma planarBumpTest_zero_apply (t : ℝ) :
    planarBumpTest 0 t = t ^ 2 * (1 - t) ^ 2 := by rfl

@[simp, grind =] lemma planarBumpTest_one_apply (t : ℝ) :
    planarBumpTest 1 t = t ^ 3 * (1 - t) ^ 2 := by rfl

/-- `planarDampedFlow` is a semiflow on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isSemiflow_planarDampedFlow : Semigroup.IsSemiflow planarDampedFlow := by
  refine ⟨fun x ↦ PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩),
    fun s t _ _ x ↦ PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
  · simp only [planarDampedFlow_apply_zero, neg_add, Real.exp_add, mul_assoc]
  · simp only [planarDampedFlow_apply_one]
    have hexp : Real.exp (-(2 : ℝ) * (s + t)) =
        Real.exp (-(2 : ℝ) * s) * Real.exp (-(2 : ℝ) * t) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp, mul_assoc]

private lemma hasDerivAt_planarDampedFlow (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ planarDampedFlow s x)
      (planarDampedVecField (planarDampedFlow t x)) t := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have hpi : HasDerivAt (fun s : ℝ ↦ ![Real.exp (-s) * x 0, Real.exp (-(2 : ℝ) * s) * x 1])
      ![-(Real.exp (-t) * x 0), -(2 : ℝ) * (Real.exp (-(2 : ℝ) * t) * x 1)] t := by
    refine hasDerivAt_pi.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · refine (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).mul_const (x 0)).congr_deriv ?_
      simp only [Matrix.cons_val_zero]
      ring
    · refine (((Real.hasDerivAt_exp (-(2 : ℝ) * t)).comp t
        ((hasDerivAt_id t).const_mul (-(2 : ℝ)))).mul_const (x 1)).congr_deriv ?_
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi

private lemma hasFDerivAt_planarDampedDict_coord (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ planarDampedDict z i)
      (Complex.ofRealCLM.comp (EuclideanSpace.proj i)) x := by
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · exact (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) 0)).hasFDerivAt (x := x)
  · exact (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) 1)).hasFDerivAt (x := x)

/-- **Two-dimensional non-vacuity and sharpness witness on `EuclideanSpace ℝ (Fin 2)`.** For the
damped planar system `planarDampedFlow` starting at $x_0 = (1, 1)$ with canonical dictionary
`planarDampedDict`, polynomial test pair `planarBumpTest`, mode matrix $W = I_2$, and distinct
eigenvalues $\Lambda = \mathrm{diag}(-1, -2)$:
1. Both dictionary coordinates are Koopman generator eigenfunctions with eigenvalues $-1$ and $-2$.
2. The closure residual vanishes at all times $t \in \mathbb{R}$, and the continuous-time WEDMD
   pencil $(G W) \Lambda = -(D W)$ holds on $[0, 1]$.
3. For sampled data at $N = 2$, $\delta t = 1/2$, every mode denominator is strictly positive, the
   maximum relative error $\mathcal{E}_c^2(r)$ equals $0$ at the true eigenvalues $(-1, -2)$, and
   the single-mode relative error is strictly positive at a mismatched eigenvalue $\lambda = 0$. -/
theorem planarDamped_wedmd_joint_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ planarDampedFlow t x₀
    let W : Matrix (Fin 2) (Fin 2) ℂ := 1
    let lamVec : Fin 2 → ℂ := ![-1, -2]
    let Λ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal lamVec
    let yData : ℕ → EuclideanSpace ℝ (Fin 2) := fun j ↦ y ((j : ℝ) * (1 / 2 : ℝ))
    Semigroup.IsKoopmanGenEigenfunction planarDampedFlow (fun x ↦ planarDampedDict x 0) (-1) ∧
      Semigroup.IsKoopmanGenEigenfunction planarDampedFlow (fun x ↦ planarDampedDict x 1) (-2) ∧
      (∀ t : ℝ, wedmdClosureResidual planarDampedDict W Λ y t x₀ = 0) ∧
      (wedmdGramMatrix 1 planarBumpTest planarDampedDict y * W) * Λ =
        -(wedmdDerivMatrix 1 planarBumpTest planarDampedDict y * W) ∧
      (∀ m : Fin 2, ∑ j ∈ Finset.Icc 1 2,
        ‖dotProduct (planarDampedDict (yData j)) (W.col m)‖ ^ 2 ≠ 0) ∧
      wedmdMaxModeRelErrorSq 2 (1 / 2) planarDampedDict x₀ yData W lamVec = 0 ∧
      0 < wedmdModeRelErrorSq 2 (1 / 2) planarDampedDict x₀ yData (W.col 0) 0 := by
  intro x₀ y W lamVec Λ yData
  have hderiv_flow : ∀ x, HasDerivWithinAt (fun t ↦ planarDampedFlow t x)
      (planarDampedVecField x) (Ici 0) 0 := fun x ↦ by
    simpa only [isSemiflow_planarDampedFlow.map_zero] using
      (hasDerivAt_planarDampedFlow x 0).hasDerivWithinAt
  have hdiff0 : ∀ x, DifferentiableAt ℝ (fun z ↦ planarDampedDict z 0) x :=
    fun x ↦ (hasFDerivAt_planarDampedDict_coord 0 x).differentiableAt
  have hdiff1 : ∀ x, DifferentiableAt ℝ (fun z ↦ planarDampedDict z 1) x :=
    fun x ↦ (hasFDerivAt_planarDampedDict_coord 1 x).differentiableAt
  have heig0 : ∀ x, vecFieldKoopmanGen planarDampedVecField (fun z ↦ planarDampedDict z 0) x =
      (-1 : ℂ) * planarDampedDict x 0 := fun x ↦ by
    rw [vecFieldKoopmanGen_eq_of_hasFDerivAt (hasFDerivAt_planarDampedDict_coord 0 x)]
    simp [EuclideanSpace.proj]
  have heig1 : ∀ x, vecFieldKoopmanGen planarDampedVecField (fun z ↦ planarDampedDict z 1) x =
      (-2 : ℂ) * planarDampedDict x 1 := fun x ↦ by
    rw [vecFieldKoopmanGen_eq_of_hasFDerivAt (hasFDerivAt_planarDampedDict_coord 1 x)]
    simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.proj, planarDampedDict_apply_one]
    change ((-(2 : ℝ) * x 1 : ℝ) : ℂ) = -2 * (x 1 : ℂ)
    push_cast; ring
  have hgen0 := isKoopmanGenEigenfunction_of_vecFieldKoopmanGen_eq isSemiflow_planarDampedFlow
    hderiv_flow hdiff0 heig0
  have hgen1 := isKoopmanGenEigenfunction_of_vecFieldKoopmanGen_eq isSemiflow_planarDampedFlow
    hderiv_flow hdiff1 heig1
  have hR0 : ∀ t : ℝ, wedmdClosureResidual planarDampedDict W Λ y t x₀ = 0 := by
    intro t
    ext m; revert m
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have hsmul_diag : t • Λ = Matrix.diagonal (fun i : Fin 2 ↦ t • lamVec i) := by
        ext i j; by_cases hij : i = j <;> simp [Λ, hij]
      rw [wedmdClosureResidual_apply, hsmul_diag, Matrix.exp_diagonal]
      simp only [W, Matrix.vecMul_one, Matrix.vecMul_diagonal, Pi.coe_exp, Pi.zero_apply, y, x₀,
        planarDampedDict_apply_zero, planarDampedFlow_apply_zero, Matrix.cons_val_zero, mul_one,
        lamVec, Complex.real_smul, ← Complex.exp_eq_exp_ℂ]
      rw [show (t : ℂ) * (-1 : ℂ) = ((-t : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_exp]
      push_cast; ring
    · have hsmul_diag : t • Λ = Matrix.diagonal (fun i : Fin 2 ↦ t • lamVec i) := by
        ext i j; by_cases hij : i = j <;> simp [Λ, hij]
      rw [wedmdClosureResidual_apply, hsmul_diag, Matrix.exp_diagonal]
      simp only [W, Matrix.vecMul_one, Matrix.vecMul_diagonal, Pi.coe_exp, Pi.zero_apply, y, x₀,
        planarDampedDict_apply_one, planarDampedFlow_apply_one, Matrix.cons_val_one,
        Matrix.cons_val_zero, mul_one, lamVec, Complex.real_smul, ← Complex.exp_eq_exp_ℂ]
      rw [show (t : ℂ) * (-2 : ℂ) = ((-(2 : ℝ) * t : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_exp]
      push_cast; ring
  have hθ_cont : ContinuousOn (fun t : ℝ ↦ planarDampedDict (y t)) (Icc 0 1) :=
    continuousOn_pi.mpr (Fin.forall_fin_two.mpr
      ⟨(Complex.continuous_ofReal.comp
          ((Real.continuous_exp.comp continuous_neg).mul continuous_const)).continuousOn,
       (Complex.continuous_ofReal.comp
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            continuous_const)).continuousOn⟩)
  have hψ_cd : ∀ k : Fin 2, ContDiff ℝ 1 (planarBumpTest k) :=
    Fin.forall_fin_two.mpr
      ⟨by change ContDiff ℝ 1 (fun t : ℝ ↦ t ^ 2 * (1 - t) ^ 2); fun_prop,
       by change ContDiff ℝ 1 (fun t : ℝ ↦ t ^ 3 * (1 - t) ^ 2); fun_prop⟩
  have hψ0 : ∀ k : Fin 2, planarBumpTest k 0 = 0 := Fin.forall_fin_two.mpr ⟨by simp, by simp⟩
  have hψ1 : ∀ k : Fin 2, planarBumpTest k 1 = 0 := Fin.forall_fin_two.mpr ⟨by simp, by simp⟩
  have hpencil : (wedmdGramMatrix 1 planarBumpTest planarDampedDict y * W) * Λ =
      -(wedmdDerivMatrix 1 planarBumpTest planarDampedDict y * W) := by
    rw [wedmd_galerkin_orthogonality_iff zero_le_one hθ_cont W Λ x₀ hψ_cd hψ0 hψ1]
    intro k m
    simp only [hR0, Matrix.zero_vecMul, Pi.zero_apply, smul_zero, add_zero,
      intervalIntegral.integral_zero]
  have hden : ∀ m : Fin 2, ∑ j ∈ Finset.Icc 1 2,
      ‖dotProduct (planarDampedDict (yData j)) (W.col m)‖ ^ 2 ≠ 0 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · refine ne_of_gt (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨1, by simp, ?_⟩)
      have hdot : dotProduct (planarDampedDict (yData 1)) (W.col 0) =
          (Real.exp (-(1 / 2 : ℝ)) : ℂ) := by
        simp [dotProduct, Fin.sum_univ_two, W, yData, y, x₀]
      rw [hdot, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      positivity
    · refine ne_of_gt (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨1, by simp, ?_⟩)
      have hdot : dotProduct (planarDampedDict (yData 1)) (W.col 1) =
          (Real.exp (-1 : ℝ) : ℂ) := by
        simp only [dotProduct, Fin.sum_univ_two, W, Matrix.col_apply, Matrix.one_apply,
          Fin.zero_eq_one_iff, Nat.succ_succ_ne_one, ↓reduceIte, mul_zero, mul_one, zero_add,
          yData, y, x₀, planarDampedDict_apply_one, planarDampedFlow_apply_one]
        congr 1
        norm_num [WithLp.ofLp_toLp]
      rw [hdot, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      positivity
  have hmax0 : wedmdMaxModeRelErrorSq 2 (1 / 2) planarDampedDict x₀ yData W lamVec = 0 := by
    rw [wedmdMaxModeRelErrorSq_eq_zero_iff hden]
    have hy0 : y 0 = x₀ := isSemiflow_planarDampedFlow.map_zero x₀
    have hcol0 : ∀ z, dotProduct (planarDampedDict z) (W.col 0) = planarDampedDict z 0 := fun z ↦ by
      simp [dotProduct, Fin.sum_univ_two, W]
    have hcol1 : ∀ z, dotProduct (planarDampedDict z) (W.col 1) = planarDampedDict z 1 := fun z ↦ by
      simp [dotProduct, Fin.sum_univ_two, W]
    refine Fin.forall_fin_two.mpr ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have herr := wedmdModeRelErrorSq_eq_zero_of_trajectory_eigenfunction
        (f := planarDampedVecField) (N := 2) (dt := 1 / 2) (θ := planarDampedDict) (y := y)
        (x := x₀) (w := W.col 0) (lam := lamVec 0) hy0 (by norm_num)
        (fun t _ ↦ hasDerivAt_planarDampedFlow x₀ t)
        (fun t _ ↦ by simpa only [hcol0] using hdiff0 (y t))
        (fun t _ ↦ by simpa only [hcol0, lamVec, Matrix.cons_val_zero] using heig0 (y t))
        (hden 0)
      exact (wedmdModeRelErrorSq_eq_zero_iff (hden 0)).mp herr j hj
    · have herr := wedmdModeRelErrorSq_eq_zero_of_trajectory_eigenfunction
        (f := planarDampedVecField) (N := 2) (dt := 1 / 2) (θ := planarDampedDict) (y := y)
        (x := x₀) (w := W.col 1) (lam := lamVec 1) hy0 (by norm_num)
        (fun t _ ↦ hasDerivAt_planarDampedFlow x₀ t)
        (fun t _ ↦ by simpa only [hcol1] using hdiff1 (y t))
        (fun t _ ↦ by
          simpa only [hcol1, lamVec, Matrix.cons_val_one, Matrix.cons_val_zero] using heig1 (y t))
        (hden 1)
      exact (wedmdModeRelErrorSq_eq_zero_iff (hden 1)).mp herr j hj
  have hpos_wrong : 0 < wedmdModeRelErrorSq 2 (1 / 2) planarDampedDict x₀ yData (W.col 0) 0 := by
    refine lt_of_le_of_ne (wedmdModeRelErrorSq_nonneg _ _ _ _ _ _ _) (Ne.symm fun h0 ↦ ?_)
    have hj1 := (wedmdModeRelErrorSq_eq_zero_iff (hden 0)).mp h0 1 (by simp)
    have hL : dotProduct (planarDampedDict (yData 1)) (W.col 0) =
        (Real.exp (-(1 / 2 : ℝ)) : ℂ) := by
      simp [dotProduct, Fin.sum_univ_two, W, yData, y, x₀]
    have hx0 : dotProduct (planarDampedDict x₀) (W.col 0) = 1 := by
      simp [dotProduct, Fin.sum_univ_two, W, x₀]
    rw [hL, hx0, mul_zero, Complex.exp_zero, mul_one] at hj1
    have hexp_eq : Real.exp (-(1 / 2 : ℝ)) = Real.exp 0 := by
      rw [Real.exp_zero]; exact_mod_cast hj1
    linarith [Real.exp_injective hexp_eq]
  exact ⟨hgen0, hgen1, hR0, hpencil, hden, hmax0, hpos_wrong⟩

end PlanarWitness

end Papers.arxiv_2607_25950
