module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Otten, Nam Nguyen, Thomas Watts,
   "Preservation of Positive-Definiteness by Bernstein Operators on the Circle",
   arXiv:2608.04836, https://arxiv.org/abs/2608.04836v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Circle.Geodesic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Positive-Definite Isotropic Kernels and Bernstein Operators on the Circle: Core Definitions

Defines the fundamental objects from Section 1 and Section 2 of Otten, Nguyen, and Watts
(`arXiv:2608.04836v1`):

- `Papers.arxiv_2608_04836.IsPositiveDefiniteOnCircle`: continuity on $[0, \pi]$ together with
  positive semidefiniteness of $(f(d_{S^1}(z_p, z_q)))_{p,q}$ for all finite point sets on
  `Circle`.
- `Papers.arxiv_2608_04836.cosineCoeffPi` and `Papers.arxiv_2608_04836.rescaledCosineCoeff`:
  the Fourier cosine coefficients on $[0, \pi]$ and rescaled coefficients on $[0, 1]$.
- `Papers.arxiv_2608_04836.bernsteinOpPi` and `Papers.arxiv_2608_04836.bernsteinOpUnit`:
  the classical degree-$n$ Bernstein operators on $[0, \pi]$ and $[0, 1]$.
- `Papers.arxiv_2608_04836.QPoly` and `Papers.arxiv_2608_04836.QFun`: the polynomial and
  function representations of $Q_{n,m}(t) = B_n[\cos(mx)](\pi t) =
  \mathrm{Re}[(1 - t + t e^{im\pi/n})^n]$.

## Source correspondence

* `main.tex` (`arXiv:2608.04836v1`):
  - `\label{def:pd-circle}`: `IsPositiveDefiniteOnCircle`, `cosineCoeffPi`,
    `rescaledCosineCoeff`, `cosineCoeffPi_eq_rescaledCosineCoeff`.
  - `\label{eq:Bndef}`: `bernsteinOpPi`, `bernsteinOpUnit`, `bernsteinOpPi_pi_mul`.
  - `\label{eq:Qclosed}`: `QPoly`, `QFun`, `QPoly_eval`, `degree_QPoly_le`, `QFun_eq_re_pow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_04836

open scoped Polynomial Real
open Complex MeasureTheory Polynomial Set

/-! ### Cosine coefficients and positive-definite isotropic kernels on $S^1$ -/

/-- The $m$-th cosine coefficient $b_m = \frac{2}{\pi} \int_0^\pi f(x) \cos(m x)\,dx$ of a
function $f : \mathbb{R} \to \mathbb{R}$ on $[0, \pi]$. -/
noncomputable def cosineCoeffPi (f : ℝ → ℝ) (m : ℕ) : ℝ :=
  (2 / Real.pi) * ∫ x in (0 : ℝ)..Real.pi, f x * Real.cos ((m : ℝ) * x)

/-- Definitional unfolding of `cosineCoeffPi`. -/
lemma cosineCoeffPi_def (f : ℝ → ℝ) (m : ℕ) :
    cosineCoeffPi f m = (2 / Real.pi) * ∫ x in (0 : ℝ)..Real.pi, f x * Real.cos ((m : ℝ) * x) :=
  rfl

/-- The $k$-th rescaled cosine coefficient $\widehat{P}_k = 2 \int_0^1 P(t) \cos(k \pi t)\,dt$ of
a function $P : \mathbb{R} \to \mathbb{R}$ on $[0, 1]$. -/
noncomputable def rescaledCosineCoeff (P : ℝ → ℝ) (k : ℕ) : ℝ :=
  2 * ∫ t in (0 : ℝ)..1, P t * Real.cos ((k : ℝ) * Real.pi * t)

/-- Definitional unfolding of `rescaledCosineCoeff`. -/
lemma rescaledCosineCoeff_def (P : ℝ → ℝ) (k : ℕ) :
    rescaledCosineCoeff P k = 2 * ∫ t in (0 : ℝ)..1, P t * Real.cos ((k : ℝ) * Real.pi * t) :=
  rfl

/-- Rescaling $x = \pi t$ identifies `cosineCoeffPi g k` with
`rescaledCosineCoeff (fun t ↦ g (π t)) k`. -/
theorem cosineCoeffPi_eq_rescaledCosineCoeff (g : ℝ → ℝ) (k : ℕ) :
    cosineCoeffPi g k = rescaledCosineCoeff (fun t ↦ g (Real.pi * t)) k := by
  rw [cosineCoeffPi_def, rescaledCosineCoeff_def]
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun x ↦ g x * Real.cos ((k : ℝ) * x)) Real.pi_ne_zero (a := 0) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub
  have hring : ∀ t : ℝ, g (Real.pi * t) * Real.cos ((k : ℝ) * (Real.pi * t)) =
      g (Real.pi * t) * Real.cos ((k : ℝ) * Real.pi * t) := fun t ↦ by ring_nf
  simp_rw [hring] at hsub
  rw [hsub]
  field_simp [Real.pi_ne_zero]

/-- A continuous function $f : [0, \pi] \to \mathbb{R}$ is positive-definite on $S^1$ if for every
finite point family $z_0, \dots, z_{N-1} \in S^1$, the kernel matrix
$(f(d_{S^1}(z_p, z_q)))_{p,q}$ is positive semidefinite. -/
def IsPositiveDefiniteOnCircle (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Icc 0 Real.pi) ∧
    ∀ (N : ℕ) (z : Fin N → Circle),
      Matrix.PosSemidef (Matrix.of fun p q : Fin N ↦ f (Circle.geodesicDist (z p) (z q)))

/-- Definitional unfolding of `IsPositiveDefiniteOnCircle`. -/
lemma isPositiveDefiniteOnCircle_def (f : ℝ → ℝ) :
    IsPositiveDefiniteOnCircle f ↔
      ContinuousOn f (Set.Icc 0 Real.pi) ∧
        ∀ (N : ℕ) (z : Fin N → Circle),
          Matrix.PosSemidef (Matrix.of fun p q : Fin N ↦ f (Circle.geodesicDist (z p) (z q))) :=
  Iff.rfl

/-! ### Bernstein operators on $[0, \pi]$ and $[0, 1]$, and basis images $Q_{n,m}$ -/

/-- The degree-$n$ Bernstein operator on $[0, \pi]$:
$B_n[f](x) = \sum_{j=0}^n \binom{n}{j} (x/\pi)^j (1 - x/\pi)^{n-j} f(j\pi / n)$. -/
noncomputable def bernsteinOpPi (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    (n.choose j : ℝ) * (x / Real.pi) ^ j * (1 - x / Real.pi) ^ (n - j) *
      f ((j : ℝ) * Real.pi / (n : ℝ))

/-- Definitional unfolding of `bernsteinOpPi`. -/
lemma bernsteinOpPi_def (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    bernsteinOpPi n f x =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * (x / Real.pi) ^ j * (1 - x / Real.pi) ^ (n - j) *
          f ((j : ℝ) * Real.pi / (n : ℝ)) :=
  rfl

/-- The degree-$n$ Bernstein operator on $[0, 1]$:
$\tilde{B}_n[g](t) = \sum_{j=0}^n \binom{n}{j} t^j (1 - t)^{n-j} g(j / n)$. -/
noncomputable def bernsteinOpUnit (n : ℕ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    (n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j) * g ((j : ℝ) / (n : ℝ))

/-- Definitional unfolding of `bernsteinOpUnit`. -/
lemma bernsteinOpUnit_def (n : ℕ) (g : ℝ → ℝ) (t : ℝ) :
    bernsteinOpUnit n g t =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j) * g ((j : ℝ) / (n : ℝ)) :=
  rfl

/-- Rescaling identity $B_n[f](\pi t) = \tilde{B}_n[x \mapsto f(\pi x)](t)$. -/
@[simp]
theorem bernsteinOpPi_pi_mul (n : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    bernsteinOpPi n f (Real.pi * t) = bernsteinOpUnit n (fun s ↦ f (Real.pi * s)) t := by
  rw [bernsteinOpPi_def, bernsteinOpUnit_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpi : Real.pi * t / Real.pi = t := mul_div_cancel_left₀ t Real.pi_ne_zero
  have harg : (j : ℝ) * Real.pi / (n : ℝ) = Real.pi * ((j : ℝ) / (n : ℝ)) := by ring
  rw [hpi, harg]

/-- Agreement on `unitInterval` between `bernsteinOpUnit` and Mathlib's `bernsteinApproximation`. -/
theorem bernsteinOpUnit_eq_bernsteinApproximation (n : ℕ) (g : C(unitInterval, ℝ))
    (t : unitInterval) :
    bernsteinOpUnit n (Function.extend Subtype.val g 0) t = bernsteinApproximation n g t := by
  rw [bernsteinOpUnit_def, bernsteinApproximation.apply, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bernstein_apply, smul_eq_mul]
  congr 1
  exact Subtype.val_injective.extend_apply g 0 (bernstein.z j)

/-- The polynomial $Q_{n,m}(X) \in \mathbb{R}[X]$ representing $B_n[\cos(mx)](\pi t)$. -/
noncomputable def QPoly (n : ℕ) (m : ℤ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.C ((n.choose j : ℝ) * Real.cos ((m : ℝ) * Real.pi * (j : ℝ) / (n : ℝ))) *
      X ^ j * (1 - X) ^ (n - j)

/-- Definitional unfolding of `QPoly`. -/
lemma QPoly_def (n : ℕ) (m : ℤ) :
    QPoly n m =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose j : ℝ) * Real.cos ((m : ℝ) * Real.pi * (j : ℝ) / (n : ℝ))) *
          X ^ j * (1 - X) ^ (n - j) :=
  rfl

/-- The rescaled Bernstein basis image $Q_{n,m}(t) := B_n[\cos(mx)](\pi t)$ for $t \in \mathbb{R}$.
-/
noncomputable def QFun (n : ℕ) (m : ℤ) (t : ℝ) : ℝ :=
  bernsteinOpPi n (fun x ↦ Real.cos ((m : ℝ) * x)) (Real.pi * t)

/-- Definitional unfolding of `QFun`. -/
lemma QFun_def (n : ℕ) (m : ℤ) (t : ℝ) :
    QFun n m t = bernsteinOpPi n (fun x ↦ Real.cos ((m : ℝ) * x)) (Real.pi * t) :=
  rfl

/-- `QFun n m` is polynomial evaluation of `QPoly n m`. -/
@[simp]
theorem QPoly_eval (n : ℕ) (m : ℤ) (t : ℝ) :
    (QPoly n m).eval t = QFun n m t := by
  rw [QPoly_def, QFun_def, bernsteinOpPi_pi_mul, bernsteinOpUnit_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.eval_one]
  have harg : (m : ℝ) * (Real.pi * ((j : ℝ) / (n : ℝ))) =
      (m : ℝ) * Real.pi * (j : ℝ) / (n : ℝ) := by ring
  rw [harg]
  ring

/-- Degree bound $\deg Q_{n,m} \le n$. -/
theorem degree_QPoly_le (n : ℕ) (m : ℤ) : (QPoly n m).degree ≤ n := by
  rw [QPoly_def]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : (Polynomial.C ((n.choose j : ℝ) *
      Real.cos ((m : ℝ) * Real.pi * (j : ℝ) / (n : ℝ))) * X ^ j).degree ≤
      (j : WithBot ℕ) :=
    (Polynomial.degree_mul_le _ _).trans
      ((add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le j)).trans (by simp))
  have h2 : ((1 - X : ℝ[X]) ^ (n - j)).degree ≤ ((n - j : ℕ) : WithBot ℕ) := by
    refine (Polynomial.degree_pow_le _ _).trans ?_
    have hsub : (1 - X : ℝ[X]).degree ≤ 1 :=
      (Polynomial.degree_sub_le 1 X).trans (by simp)
    exact (nsmul_le_nsmul_right hsub (n - j)).trans (by simp)
  refine (Polynomial.degree_mul_le _ _).trans ((add_le_add h1 h2).trans ?_)
  exact_mod_cast (Nat.add_sub_of_le hj_le).le

/-- Closed form:
$Q_{n,m}(t) = \mathrm{Re}[(1 - t + t \zeta)^n]$ where $\zeta = e^{im\pi / n}$. -/
theorem QFun_eq_re_pow (n : ℕ) (m : ℤ) (t : ℝ) :
    QFun n m t =
      ((1 - (t : ℂ) + (t : ℂ) * Complex.exp (Complex.I * (m : ℝ) * Real.pi / (n : ℝ))) ^ n).re := by
  set ζ : ℂ := Complex.exp (Complex.I * (m : ℝ) * Real.pi / (n : ℝ))
  have hbinom :
      (1 - (t : ℂ) + (t : ℂ) * ζ) ^ n =
        ∑ j ∈ Finset.range (n + 1),
          ((t : ℂ) * ζ) ^ j * (1 - (t : ℂ)) ^ (n - j) * (n.choose j : ℂ) := by
    rw [show 1 - (t : ℂ) + (t : ℂ) * ζ = (t : ℂ) * ζ + (1 - (t : ℂ)) by ring, add_pow]
  rw [hbinom, Complex.re_sum, QFun_def, bernsteinOpPi_pi_mul, bernsteinOpUnit_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hζj : (ζ ^ j).re = Real.cos ((m : ℝ) * (Real.pi * ((j : ℝ) / (n : ℝ)))) := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have harg : (j : ℂ) * (Complex.I * (m : ℝ) * Real.pi / (n : ℝ)) =
        (((m : ℝ) * (Real.pi * ((j : ℝ) / (n : ℝ))) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  have hreal :
      (((t : ℂ) * ζ) ^ j * (1 - (t : ℂ)) ^ (n - j) * (n.choose j : ℂ)).re =
        ((n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j)) * (ζ ^ j).re := by
    have hcast : ((t : ℂ) * ζ) ^ j * (1 - (t : ℂ)) ^ (n - j) * (n.choose j : ℂ) =
        (((n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j) : ℝ) : ℂ) * ζ ^ j := by
      rw [mul_pow]
      push_cast
      ring
    rw [hcast, Complex.re_ofReal_mul]
  rw [hreal, hζj]

end Papers.arxiv_2608_04836
