module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph Saxton, Katarzyna Saxton, "Some
   remarks on structured Keyfitz-Kranzer systems", arXiv:2607.28860,
   https://arxiv.org/abs/2607.28860, DOI: https://doi.org/10.1007/s10659-026-10220-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2607_28860.LinearHyperbolic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Polar Decomposition, Characteristic Operators, and Riemann Invariants

Formalization of the polar amplitude-angle decomposition $u = r\Theta$, directional characteristic
derivative operators $D_c = \partial_t + c \partial_x$, classical Keyfitz–Kranzer solutions,
orthogonal decoupling into $r_t + (\phi r)_x = 0$ and $\Theta_t + \phi \Theta_x = 0$, and the
Riemann invariants $D_\lambda \Theta = 0$ and $D_\mu \lambda = 0$ from Section 2 of Ralph Saxton
and Katarzyna Saxton, *Some remarks on structured Keyfitz-Kranzer systems* (`arXiv:2607.28860`,
`Ohio-finref4.tex`, lines 214–260).

## Main declarations

- `rad`, `unitTheta`, `norm_unitTheta`, `unitTheta_mem_sphere`, `rad_smul_unitTheta`: radial
  amplitude $r = \|u\|$, unit direction $\Theta = \|u\|^{-1} u \in S^{n-1}$, and $r \Theta = u$.
- `inner_unitTheta_deriv_time_eq_zero`, `inner_unitTheta_deriv_space_eq_zero`:
  $\langle \Theta, \Theta_t\rangle = 0$ and $\langle \Theta, \Theta_x\rangle = 0$.
- `dirDeriv`, `dirDerivVec`, `dirDeriv_mul`, `dirDerivVec_smul`,
  `dirDeriv_norm_eq_zero_of_dirDerivVec_eq_zero`: directional characteristic operators.
- `IsClassicalKKSol`, `polar_decoupling_eq`, `polar_decoupling_iff`, `IsClassicalKKSol.rad_eq_zero`,
  `IsClassicalKKSol.unitTheta_eq_zero`: polar decoupling (`\re{KKp}`–`\re{KKb}`).
- `dirDerivVec_unitTheta_eq_zero`, `dirDeriv_eigenvalueMu_eq_zero`: Riemann invariants
  $D_\lambda \Theta = 0$ (`\re{Riemann2}`) and $D_\mu \lambda = 0$ (`\re{Riemann}`).

## Source correspondence

- `Ohio-finref4.tex`, Section 2 (lines 214–260):
  `\re{KK}`, `\re{KKp}`, `\re{KKab}`, `\re{KKa}`, `\re{KKb}`, `\re{inv}`, `\re{Riemann}`,
  `\re{Riemann2}`.

## Formalization Notes

None for this module.
-/

@[expose] public section

noncomputable section

open Filter Metric Topology RealInnerProductSpace

namespace Papers.arxiv_2607_28860

section Helpers

private lemma inner_deriv_eq_zero_of_eventually_norm_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ : ℝ → E} {τ : ℝ} (hγ : ∀ᶠ s in 𝓝 τ, ‖γ s‖ = ‖γ τ‖) :
    ⟪γ τ, deriv γ τ⟫ = 0 := by
  have hextr : IsLocalExtr (fun s ↦ ‖γ s‖) τ :=
    IsMinFilter.isExtrFilter (hγ.mono fun _ hs ↦ hs.ge)
  simpa [fderiv_apply_one_eq_deriv] using hextr.inner_fderiv_eq_zero (1 : ℝ)

private lemma hasDerivAt_norm_of_ne_zero' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ : ℝ → E} {τ : ℝ} {γ' : E}
    (hγ : HasDerivAt γ γ' τ) (hne : γ τ ≠ 0) :
    HasDerivAt (fun s ↦ ‖γ s‖) ⟪(‖γ τ‖)⁻¹ • γ τ, γ'⟫ τ := by
  have hnorm_diff : DifferentiableAt ℝ (fun s ↦ ‖γ s‖) τ := hγ.differentiableAt.norm ℝ hne
  have hsq1 : HasDerivAt (fun s ↦ ‖γ s‖ ^ 2) (2 * ‖γ τ‖ * deriv (fun s ↦ ‖γ s‖) τ) τ := by
    convert hnorm_diff.hasDerivAt.fun_pow 2 using 1; simp [mul_assoc, mul_comm]
  have huniq := hsq1.unique hγ.norm_sq
  have hval : deriv (fun s ↦ ‖γ s‖) τ = ⟪(‖γ τ‖)⁻¹ • γ τ, γ'⟫ := by
    rw [real_inner_smul_left]
    have hmul : ‖γ τ‖ * deriv (fun s ↦ ‖γ s‖) τ = ⟪γ τ, γ'⟫ := by linarith
    rw [← hmul, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hne)]
  exact hval ▸ hnorm_diff.hasDerivAt

private lemma deriv_fun_smul' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ} {F : ℝ → E} {x : ℝ} (hg : DifferentiableAt ℝ g x) (hF : DifferentiableAt ℝ F x) :
    deriv (fun t ↦ g t • F t) x = deriv g x • F x + g x • deriv F x := by
  have hd := (hg.hasDerivAt.fun_smul hF.hasDerivAt).deriv; rwa [add_comm] at hd

end Helpers

section PolarDecomposition

/-- Radial amplitude $r(t, x) = \|u(t, x)\|$ of
$u : \mathbb{R} \times \mathbb{R} \to \mathbb{R}^n$. -/
def rad {n : ℕ} (u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) (p : ℝ × ℝ) : ℝ := ‖u p‖

theorem rad_def {n : ℕ} (u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) : rad u = fun p ↦ ‖u p‖ := rfl

@[simp, grind =]
theorem rad_apply {n : ℕ} (u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) (p : ℝ × ℝ) :
    rad u p = ‖u p‖ := rfl

/-- The radial amplitude `rad u p` is nonnegative. -/
theorem rad_nonneg {n : ℕ} (u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) (p : ℝ × ℝ) : 0 ≤ rad u p :=
  norm_nonneg (u p)

/-- At any nonvanishing point `u p ≠ 0`, `rad u p` is strictly positive. -/
theorem rad_pos_of_ne_zero {n : ℕ} {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {p : ℝ × ℝ}
    (hp : u p ≠ 0) : 0 < rad u p := norm_pos_iff.mpr hp

/-- The radial amplitude vanishes if and only if `u p = 0`. -/
theorem rad_eq_zero_iff {n : ℕ} (u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) (p : ℝ × ℝ) :
    rad u p = 0 ↔ u p = 0 := norm_eq_zero

/-- Unit angular direction $\Theta(t, x) = \|u(t, x)\|^{-1} u(t, x)$ associated with
$u : \mathbb{R} \times \mathbb{R} \to \mathbb{R}^n$ (returning `0` where `u = 0`). -/
def unitTheta {n : ℕ} (u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin n) := (‖u p‖)⁻¹ • u p

theorem unitTheta_def {n : ℕ} (u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) :
    unitTheta u = fun p ↦ (‖u p‖)⁻¹ • u p := rfl

@[simp, grind =]
theorem unitTheta_apply {n : ℕ} (u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) (p : ℝ × ℝ) :
    unitTheta u p = (‖u p‖)⁻¹ • u p := rfl

/-- At any nonvanishing point `u p ≠ 0`, `unitTheta u p` has unit Euclidean norm. -/
theorem norm_unitTheta {n : ℕ} {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {p : ℝ × ℝ}
    (hp : u p ≠ 0) : ‖unitTheta u p‖ = 1 := by
  rw [unitTheta_apply, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]

/-- At any nonvanishing point `u p ≠ 0`, `unitTheta u p` lies on `Metric.sphere 0 1`. -/
theorem unitTheta_mem_sphere {n : ℕ} {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {p : ℝ × ℝ}
    (hp : u p ≠ 0) : unitTheta u p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]; exact norm_unitTheta hp

/-- Polar reconstruction `rad u p • unitTheta u p = u p` holds unconditionally. -/
theorem rad_smul_unitTheta {n : ℕ} (u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) (p : ℝ × ℝ) :
    rad u p • unitTheta u p = u p := by
  rw [rad_apply, unitTheta_apply, smul_smul]
  by_cases hp : u p = 0
  · simp [hp]
  · rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp), one_smul]

/-- Time-differentiability of `rad u` at `(t, x)` when `u` is `t`-differentiable and `u ≠ 0`. -/
theorem differentiableAt_rad_time {n : ℕ} {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {t x : ℝ}
    (hut : DifferentiableAt ℝ (fun s ↦ u (s, x)) t) (hne : u (t, x) ≠ 0) :
    DifferentiableAt ℝ (fun s ↦ rad u (s, x)) t := by simpa [rad_def] using hut.norm ℝ hne

/-- Space-differentiability of `rad u` at `(t, x)` when `u` is `x`-differentiable and `u ≠ 0`. -/
theorem differentiableAt_rad_space {n : ℕ} {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {t x : ℝ}
    (hux : DifferentiableAt ℝ (fun y ↦ u (t, y)) x) (hne : u (t, x) ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ rad u (t, y)) x := by simpa [rad_def] using hux.norm ℝ hne

/-- Time-differentiability of `unitTheta u` at `(t, x)` when `u` is `t`-differentiable
and `u ≠ 0`. -/
theorem differentiableAt_unitTheta_time {n : ℕ} {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {t x : ℝ}
    (hut : DifferentiableAt ℝ (fun s ↦ u (s, x)) t) (hne : u (t, x) ≠ 0) :
    DifferentiableAt ℝ (fun s ↦ unitTheta u (s, x)) t :=
  ((hut.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hut

/-- Space-differentiability of `unitTheta u` at `(t, x)` when `u` is `x`-differentiable
and `u ≠ 0`. -/
theorem differentiableAt_unitTheta_space {n : ℕ} {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {t x : ℝ}
    (hux : DifferentiableAt ℝ (fun y ↦ u (t, y)) x) (hne : u (t, x) ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ unitTheta u (t, y)) x :=
  ((hux.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hux

private lemma inner_unitTheta_deriv_eq_zero_of_curve {n : ℕ}
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    ⟪(‖γ τ‖)⁻¹ • γ τ, deriv (fun s ↦ (‖γ s‖)⁻¹ • γ s) τ⟫ = 0 := by
  let θ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ (‖γ s‖)⁻¹ • γ s
  by_cases hne : γ τ = 0
  · simp [hne]
  · by_cases hd : DifferentiableAt ℝ θ τ
    · have hθ_ne : θ τ ≠ 0 := fun h0 ↦ by
        have h1 : ‖θ τ‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
        rw [h0, norm_zero] at h1; norm_num at h1
      have hev : ∀ᶠ s in 𝓝 τ, ‖θ s‖ = ‖θ τ‖ :=
        (hd.continuousAt.eventually_ne hθ_ne).mono fun s hs ↦ by
          have hs_ne : γ s ≠ 0 := fun h0 ↦ hs (by simp [θ, h0])
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs_ne),
            norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
      exact inner_deriv_eq_zero_of_eventually_norm_eq hev
    · rw [deriv_zero_of_not_differentiableAt hd, inner_zero_right]

/-- The time derivative `∂ₜ Θ` of `unitTheta u` is orthogonal to `Θ` at every `(t, x)`. -/
theorem inner_unitTheta_deriv_time_eq_zero {n : ℕ} (u : ℝ × ℝ → EuclideanSpace ℝ (Fin n))
    (t x : ℝ) : ⟪unitTheta u (t, x), deriv (fun s ↦ unitTheta u (s, x)) t⟫ = 0 :=
  inner_unitTheta_deriv_eq_zero_of_curve (fun s ↦ u (s, x)) t

/-- The spatial derivative `∂ₓ Θ` of `unitTheta u` is orthogonal to `Θ` at every `(t, x)`. -/
theorem inner_unitTheta_deriv_space_eq_zero {n : ℕ} (u : ℝ × ℝ → EuclideanSpace ℝ (Fin n))
    (t x : ℝ) : ⟪unitTheta u (t, x), deriv (fun y ↦ unitTheta u (t, y)) x⟫ = 0 :=
  inner_unitTheta_deriv_eq_zero_of_curve (fun y ↦ u (t, y)) x

end PolarDecomposition

section DirectionalDerivatives

/-- Scalar directional characteristic derivative $D_c f(t, x) = \partial_t f(t, x) +
c(t, x)\, \partial_x f(t, x)$ along $c : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
def dirDeriv (c f : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ f (s, x)) t + c (t, x) * deriv (fun y ↦ f (t, y)) x

theorem dirDeriv_def (c f : ℝ × ℝ → ℝ) :
    dirDeriv c f = fun t x ↦ deriv (fun s ↦ f (s, x)) t + c (t, x) * deriv (fun y ↦ f (t, y)) x :=
  rfl

@[simp, grind =]
theorem dirDeriv_apply (c f : ℝ × ℝ → ℝ) (t x : ℝ) :
    dirDeriv c f t x = deriv (fun s ↦ f (s, x)) t + c (t, x) * deriv (fun y ↦ f (t, y)) x := rfl

/-- Vector-valued directional characteristic derivative $D_c F(t, x) = \partial_t F(t, x) +
c(t, x) \cdot \partial_x F(t, x)$ for $F : \mathbb{R} \times \mathbb{R} \to E$. -/
def dirDerivVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ × ℝ → ℝ) (F : ℝ × ℝ → E) (t x : ℝ) : E :=
  deriv (fun s ↦ F (s, x)) t + c (t, x) • deriv (fun y ↦ F (t, y)) x

theorem dirDerivVec_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ × ℝ → ℝ) (F : ℝ × ℝ → E) :
    dirDerivVec c F =
      fun t x ↦ deriv (fun s ↦ F (s, x)) t + c (t, x) • deriv (fun y ↦ F (t, y)) x := rfl

@[simp, grind =]
theorem dirDerivVec_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ × ℝ → ℝ) (F : ℝ × ℝ → E) (t x : ℝ) :
    dirDerivVec c F t x = deriv (fun s ↦ F (s, x)) t + c (t, x) • deriv (fun y ↦ F (t, y)) x :=
  rfl

/-- Product rule for `dirDeriv` of two differentiable scalar functions. -/
theorem dirDeriv_mul {c g h : ℝ × ℝ → ℝ} {t x : ℝ}
    (hgt : DifferentiableAt ℝ (fun s ↦ g (s, x)) t)
    (hgx : DifferentiableAt ℝ (fun y ↦ g (t, y)) x)
    (hht : DifferentiableAt ℝ (fun s ↦ h (s, x)) t)
    (hhx : DifferentiableAt ℝ (fun y ↦ h (t, y)) x) :
    dirDeriv c (fun p ↦ g p * h p) t x =
      dirDeriv c g t x * h (t, x) + g (t, x) * dirDeriv c h t x := by
  simp only [dirDeriv_apply, deriv_fun_mul hgt hht, deriv_fun_mul hgx hhx]; ring

/-- Product rule for `dirDerivVec` of a scalar function scaling a vector function. -/
theorem dirDerivVec_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c g : ℝ × ℝ → ℝ} {F : ℝ × ℝ → E} {t x : ℝ}
    (hgt : DifferentiableAt ℝ (fun s ↦ g (s, x)) t)
    (hgx : DifferentiableAt ℝ (fun y ↦ g (t, y)) x)
    (hFt : DifferentiableAt ℝ (fun s ↦ F (s, x)) t)
    (hFx : DifferentiableAt ℝ (fun y ↦ F (t, y)) x) :
    dirDerivVec c (fun p ↦ g p • F p) t x =
      dirDeriv c g t x • F (t, x) + g (t, x) • dirDerivVec c F t x := by
  simp only [dirDerivVec_apply, dirDeriv_apply, deriv_fun_smul' hgt hFt, deriv_fun_smul' hgx hFx,
    add_smul, smul_add, smul_smul, mul_comm (c (t, x)) (g (t, x))]
  abel

/-- If `dirDerivVec c W t x = 0` for a `t`- and `x`-differentiable field `W` with `W (t, x) ≠ 0`,
then the norm `‖W‖` satisfies `dirDeriv c (fun p ↦ ‖W p‖) t x = 0`. -/
theorem dirDeriv_norm_eq_zero_of_dirDerivVec_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ × ℝ → ℝ} {W : ℝ × ℝ → E} {t x : ℝ}
    (hWt : DifferentiableAt ℝ (fun s ↦ W (s, x)) t)
    (hWx : DifferentiableAt ℝ (fun y ↦ W (t, y)) x) (hne : W (t, x) ≠ 0)
    (hzero : dirDerivVec c W t x = 0) :
    dirDeriv c (fun p ↦ ‖W p‖) t x = 0 := by
  have hnt := hasDerivAt_norm_of_ne_zero' hWt.hasDerivAt hne
  have hnx := hasDerivAt_norm_of_ne_zero' hWx.hasDerivAt hne
  rw [dirDeriv_apply, hnt.deriv, hnx.deriv, ← real_inner_smul_right, ← inner_add_right]
  have hdir : deriv (fun s ↦ W (s, x)) t + c (t, x) • deriv (fun y ↦ W (t, y)) x = 0 := by
    simpa [dirDerivVec_apply] using hzero
  rw [hdir, inner_zero_right]

/-- `dirDerivVec c (unitTheta u) t x` is always orthogonal to `unitTheta u (t, x)`. -/
theorem inner_dirDerivVec_unitTheta_eq_zero {n : ℕ} (c : ℝ × ℝ → ℝ)
    (u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) (t x : ℝ) :
    ⟪unitTheta u (t, x), dirDerivVec c (unitTheta u) t x⟫ = 0 := by
  rw [dirDerivVec_apply, inner_add_right, real_inner_smul_right,
    inner_unitTheta_deriv_time_eq_zero, inner_unitTheta_deriv_space_eq_zero, mul_zero, add_zero]

end DirectionalDerivatives

section PolarDecoupling

/-- Classical solution predicate for $\partial_t u + \partial_x (\phi(u)\, u) = 0$ on
$S \subseteq \mathbb{R} \times \mathbb{R}$. -/
def IsClassicalKKSol {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) (S : Set (ℝ × ℝ)) : Prop :=
  ∀ t x : ℝ, (t, x) ∈ S →
    DifferentiableAt ℝ (fun s ↦ u (s, x)) t ∧
      DifferentiableAt ℝ (fun y ↦ φ (u (t, y)) • u (t, y)) x ∧
      deriv (fun s ↦ u (s, x)) t + deriv (fun y ↦ φ (u (t, y)) • u (t, y)) x = 0

theorem isClassicalKKSol_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) (S : Set (ℝ × ℝ)) :
    IsClassicalKKSol φ u S =
      ∀ t x : ℝ, (t, x) ∈ S →
        DifferentiableAt ℝ (fun s ↦ u (s, x)) t ∧
          DifferentiableAt ℝ (fun y ↦ φ (u (t, y)) • u (t, y)) x ∧
          deriv (fun s ↦ u (s, x)) t + deriv (fun y ↦ φ (u (t, y)) • u (t, y)) x = 0 := rfl

@[simp, grind =]
theorem isClassicalKKSol_iff {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {S : Set (ℝ × ℝ)} :
    IsClassicalKKSol φ u S ↔
      ∀ t x : ℝ, (t, x) ∈ S →
        DifferentiableAt ℝ (fun s ↦ u (s, x)) t ∧
          DifferentiableAt ℝ (fun y ↦ φ (u (t, y)) • u (t, y)) x ∧
          deriv (fun s ↦ u (s, x)) t + deriv (fun y ↦ φ (u (t, y)) • u (t, y)) x = 0 := Iff.rfl

/-- Domain monotonicity for `IsClassicalKKSol`. -/
theorem IsClassicalKKSol.mono {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {S₁ S₂ : Set (ℝ × ℝ)}
    (hsol : IsClassicalKKSol φ u S₂) (hsub : S₁ ⊆ S₂) : IsClassicalKKSol φ u S₁ :=
  fun t x htx ↦ hsol t x (hsub htx)

/-- Time-differentiability extracted from `IsClassicalKKSol`. -/
theorem IsClassicalKKSol.differentiableAt_time {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {S : Set (ℝ × ℝ)}
    (hsol : IsClassicalKKSol φ u S) {t x : ℝ} (htx : (t, x) ∈ S) :
    DifferentiableAt ℝ (fun s ↦ u (s, x)) t := (hsol t x htx).1

/-- Spatial flux differentiability extracted from `IsClassicalKKSol`. -/
theorem IsClassicalKKSol.differentiableAt_flux_space {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {S : Set (ℝ × ℝ)}
    (hsol : IsClassicalKKSol φ u S) {t x : ℝ} (htx : (t, x) ∈ S) :
    DifferentiableAt ℝ (fun y ↦ φ (u (t, y)) • u (t, y)) x := (hsol t x htx).2.1

/-- Pointwise PDE identity extracted from `IsClassicalKKSol`. -/
theorem IsClassicalKKSol.pde_eq_zero {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {S : Set (ℝ × ℝ)}
    (hsol : IsClassicalKKSol φ u S) {t x : ℝ} (htx : (t, x) ∈ S) :
    deriv (fun s ↦ u (s, x)) t + deriv (fun y ↦ φ (u (t, y)) • u (t, y)) x = 0 :=
  (hsol t x htx).2.2

/-- **Polar decomposition of the Keyfitz–Kranzer operator** (`\re{KKp}`, `\re{KKab}`):
$$u_t + (\phi(u) u)_x = (r_t + (\phi(u) r)_x) \Theta + r (\Theta_t + \phi(u) \Theta_x).$$ -/
theorem polar_decoupling_eq {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) {t x : ℝ}
    (hut : DifferentiableAt ℝ (fun s ↦ u (s, x)) t)
    (hux : DifferentiableAt ℝ (fun y ↦ u (t, y)) x)
    (hφx : DifferentiableAt ℝ (fun y ↦ φ (u (t, y))) x) (hne : u (t, x) ≠ 0) :
    deriv (fun s ↦ u (s, x)) t + deriv (fun y ↦ φ (u (t, y)) • u (t, y)) x =
      (deriv (fun s ↦ rad u (s, x)) t + deriv (fun y ↦ φ (u (t, y)) * rad u (t, y)) x) •
          unitTheta u (t, x) +
        rad u (t, x) •
          (deriv (fun s ↦ unitTheta u (s, x)) t +
            φ (u (t, x)) • deriv (fun y ↦ unitTheta u (t, y)) x) := by
  have hrt := differentiableAt_rad_time hut hne
  have hrx := differentiableAt_rad_space hux hne
  have hθt := differentiableAt_unitTheta_time hut hne
  have hθx := differentiableAt_unitTheta_space hux hne
  have hut_eq : deriv (fun s ↦ u (s, x)) t =
      deriv (fun s ↦ rad u (s, x)) t • unitTheta u (t, x) +
        rad u (t, x) • deriv (fun s ↦ unitTheta u (s, x)) t := by
    have hfun : (fun s ↦ u (s, x)) = (fun s ↦ rad u (s, x) • unitTheta u (s, x)) :=
      funext fun s ↦ (rad_smul_unitTheta u (s, x)).symm
    rw [hfun, deriv_fun_smul' hrt hθt]
  have hux_eq : deriv (fun y ↦ φ (u (t, y)) • u (t, y)) x =
      deriv (fun y ↦ φ (u (t, y)) * rad u (t, y)) x • unitTheta u (t, x) +
        (φ (u (t, x)) * rad u (t, x)) • deriv (fun y ↦ unitTheta u (t, y)) x := by
    have hfun : (fun y ↦ φ (u (t, y)) • u (t, y)) =
        (fun y ↦ (φ (u (t, y)) * rad u (t, y)) • unitTheta u (t, y)) :=
      funext fun y ↦ by rw [mul_smul, rad_smul_unitTheta]
    rw [hfun, deriv_fun_smul' (hφx.fun_mul hrx) hθx]
  rw [hut_eq, hux_eq]
  simp only [add_smul, smul_add, smul_smul, mul_comm (φ (u (t, x))) (rad u (t, x))]
  abel

/-- **Polar decoupling equivalence** (`\re{KKa}`, `\re{KKb}`): at `u (t, x) ≠ 0`,
$u_t + (\phi(u) u)_x = 0$ iff $r_t + (\phi(u) r)_x = 0$ and $\Theta_t + \phi(u) \Theta_x = 0$. -/
theorem polar_decoupling_iff {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) {t x : ℝ}
    (hut : DifferentiableAt ℝ (fun s ↦ u (s, x)) t)
    (hux : DifferentiableAt ℝ (fun y ↦ u (t, y)) x)
    (hφx : DifferentiableAt ℝ (fun y ↦ φ (u (t, y))) x) (hne : u (t, x) ≠ 0) :
    deriv (fun s ↦ u (s, x)) t + deriv (fun y ↦ φ (u (t, y)) • u (t, y)) x = 0 ↔
      (deriv (fun s ↦ rad u (s, x)) t + deriv (fun y ↦ φ (u (t, y)) * rad u (t, y)) x = 0 ∧
        deriv (fun s ↦ unitTheta u (s, x)) t +
          φ (u (t, x)) • deriv (fun y ↦ unitTheta u (t, y)) x = 0) := by
  rw [polar_decoupling_eq φ u hut hux hφx hne]
  set A : ℝ :=
    deriv (fun s ↦ rad u (s, x)) t + deriv (fun y ↦ φ (u (t, y)) * rad u (t, y)) x
  set B : EuclideanSpace ℝ (Fin n) :=
    deriv (fun s ↦ unitTheta u (s, x)) t + φ (u (t, x)) • deriv (fun y ↦ unitTheta u (t, y)) x
  constructor
  · intro hsum
    have hinner : ⟪unitTheta u (t, x), A • unitTheta u (t, x) + rad u (t, x) • B⟫ = 0 := by
      rw [hsum, inner_zero_right]
    have hB_orth : ⟪unitTheta u (t, x), B⟫ = 0 := by
      simpa [B, dirDerivVec_apply] using
        inner_dirDerivVec_unitTheta_eq_zero (fun p ↦ φ (u p)) u t x
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_unitTheta hne, hB_orth, one_pow, mul_one, mul_zero, add_zero] at hinner
    have hB_zero : B = 0 := by
      rw [hinner, zero_smul, zero_add] at hsum
      exact (smul_eq_zero.mp hsum).resolve_left (rad_pos_of_ne_zero hne).ne'
    exact ⟨hinner, hB_zero⟩
  · rintro ⟨hA, hB⟩; rw [hA, hB, zero_smul, smul_zero, add_zero]

/-- Radial conservation equation `\re{KKa}` extracted from `IsClassicalKKSol`. -/
theorem IsClassicalKKSol.rad_eq_zero {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {S : Set (ℝ × ℝ)}
    (hsol : IsClassicalKKSol φ u S) {t x : ℝ} (htx : (t, x) ∈ S)
    (hux : DifferentiableAt ℝ (fun y ↦ u (t, y)) x)
    (hφx : DifferentiableAt ℝ (fun y ↦ φ (u (t, y))) x) (hne : u (t, x) ≠ 0) :
    deriv (fun s ↦ rad u (s, x)) t + deriv (fun y ↦ φ (u (t, y)) * rad u (t, y)) x = 0 :=
  ((polar_decoupling_iff φ u (hsol.differentiableAt_time htx) hux hφx hne).mp
    (hsol.pde_eq_zero htx)).1

/-- Expanded form $D_\lambda r + r \phi_x = 0$ of `\re{KKa}` for `IsClassicalKKSol`. -/
theorem IsClassicalKKSol.rad_dirDeriv_eq_zero {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {S : Set (ℝ × ℝ)}
    (hsol : IsClassicalKKSol φ u S) {t x : ℝ} (htx : (t, x) ∈ S)
    (hux : DifferentiableAt ℝ (fun y ↦ u (t, y)) x)
    (hφx : DifferentiableAt ℝ (fun y ↦ φ (u (t, y))) x) (hne : u (t, x) ≠ 0) :
    dirDeriv (fun p ↦ φ (u p)) (rad u) t x + rad u (t, x) * deriv (fun y ↦ φ (u (t, y))) x = 0 := by
  have hrx := differentiableAt_rad_space hux hne
  have hrad := hsol.rad_eq_zero htx hux hφx hne
  rw [deriv_fun_mul hφx hrx] at hrad
  rw [dirDeriv_apply]; linarith

/-- Angular transport equation `\re{KKb}` extracted from `IsClassicalKKSol`. -/
theorem IsClassicalKKSol.unitTheta_eq_zero {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {S : Set (ℝ × ℝ)}
    (hsol : IsClassicalKKSol φ u S) {t x : ℝ} (htx : (t, x) ∈ S)
    (hux : DifferentiableAt ℝ (fun y ↦ u (t, y)) x)
    (hφx : DifferentiableAt ℝ (fun y ↦ φ (u (t, y))) x) (hne : u (t, x) ≠ 0) :
    deriv (fun s ↦ unitTheta u (s, x)) t +
      φ (u (t, x)) • deriv (fun y ↦ unitTheta u (t, y)) x = 0 :=
  ((polar_decoupling_iff φ u (hsol.differentiableAt_time htx) hux hφx hne).mp
    (hsol.pde_eq_zero htx)).2

/-- Characteristic angular transport (`\re{inv}` ii / `\re{Riemann2}`): $D_\lambda \Theta = 0$. -/
theorem dirDerivVec_unitTheta_eq_zero {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {t x : ℝ}
    (hut : DifferentiableAt ℝ (fun s ↦ u (s, x)) t)
    (hux : DifferentiableAt ℝ (fun y ↦ u (t, y)) x)
    (hφx : DifferentiableAt ℝ (fun y ↦ φ (u (t, y))) x) (hne : u (t, x) ≠ 0)
    (hKK : deriv (fun s ↦ u (s, x)) t + deriv (fun y ↦ φ (u (t, y)) • u (t, y)) x = 0) :
    dirDerivVec (fun p ↦ φ (u p)) (unitTheta u) t x = 0 :=
  ((polar_decoupling_iff φ u hut hux hφx hne).mp hKK).2

/-- Characteristic angular transport (`\re{inv}` ii / `\re{Riemann2}`) from `IsClassicalKKSol`. -/
theorem IsClassicalKKSol.dirDerivVec_unitTheta_eq_zero {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)}
    {S : Set (ℝ × ℝ)} (hsol : IsClassicalKKSol φ u S) {t x : ℝ} (htx : (t, x) ∈ S)
    (hux : DifferentiableAt ℝ (fun y ↦ u (t, y)) x)
    (hφx : DifferentiableAt ℝ (fun y ↦ φ (u (t, y))) x) (hne : u (t, x) ≠ 0) :
    dirDerivVec (fun p ↦ φ (u p)) (unitTheta u) t x = 0 :=
  hsol.unitTheta_eq_zero htx hux hφx hne

/-- **Characteristic invariance of the nonlinear eigenvalue** (`\re{inv}` i / `\re{Riemann}`):
$D_\mu \lambda = 0$ with $\lambda = \phi(u)$, $\mu = \phi(u) + \langle u, \nabla\phi(u)\rangle$. -/
theorem dirDeriv_eigenvalueMu_eq_zero {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {t x : ℝ}
    (hφ : DifferentiableAt ℝ φ (u (t, x)))
    (hut : DifferentiableAt ℝ (fun s ↦ u (s, x)) t)
    (hux : DifferentiableAt ℝ (fun y ↦ u (t, y)) x)
    (hKK : deriv (fun s ↦ u (s, x)) t + deriv (fun y ↦ φ (u (t, y)) • u (t, y)) x = 0) :
    dirDeriv (fun p ↦ kkMu φ (u p)) (fun p ↦ kkLambda φ (u p)) t x = 0 := by
  have hφt : HasDerivAt (fun s ↦ φ (u (s, x)))
      ⟪gradient φ (u (t, x)), deriv (fun s ↦ u (s, x)) t⟫ t := by
    have hd := hφ.hasGradientAt.hasFDerivAt.comp_hasDerivAt t hut.hasDerivAt
    rw [InnerProductSpace.toDual_apply_apply] at hd
    exact hd
  have hφx : HasDerivAt (fun y ↦ φ (u (t, y)))
      ⟪gradient φ (u (t, x)), deriv (fun y ↦ u (t, y)) x⟫ x := by
    have hd := hφ.hasGradientAt.hasFDerivAt.comp_hasDerivAt x hux.hasDerivAt
    rw [InnerProductSpace.toDual_apply_apply] at hd
    exact hd
  have hflux_deriv : deriv (fun y ↦ φ (u (t, y)) • u (t, y)) x =
      deriv (fun y ↦ φ (u (t, y))) x • u (t, x) + φ (u (t, x)) • deriv (fun y ↦ u (t, y)) x :=
    deriv_fun_smul' hφx.differentiableAt hux
  have hinner :
      ⟪gradient φ (u (t, x)),
        deriv (fun s ↦ u (s, x)) t + deriv (fun y ↦ φ (u (t, y)) • u (t, y)) x⟫ = 0 := by
    rw [hKK, inner_zero_right]
  rw [inner_add_right, hflux_deriv, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    ← hφt.deriv, ← hφx.deriv, real_inner_comm] at hinner
  simp only [dirDeriv_apply, kkMu_def, kkLambda_def]; linarith

/-- Characteristic invariance `D_μ λ = 0` extracted from `IsClassicalKKSol`. -/
theorem IsClassicalKKSol.dirDeriv_eigenvalueMu_eq_zero {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)}
    {S : Set (ℝ × ℝ)} (hsol : IsClassicalKKSol φ u S) {t x : ℝ} (htx : (t, x) ∈ S)
    (hφ : DifferentiableAt ℝ φ (u (t, x)))
    (hux : DifferentiableAt ℝ (fun y ↦ u (t, y)) x) :
    dirDeriv (fun p ↦ kkMu φ (u p)) (fun p ↦ kkLambda φ (u p)) t x = 0 :=
  Papers.arxiv_2607_28860.dirDeriv_eigenvalueMu_eq_zero hφ
    (hsol.differentiableAt_time htx) hux (hsol.pde_eq_zero htx)

end PolarDecoupling

end Papers.arxiv_2607_28860
