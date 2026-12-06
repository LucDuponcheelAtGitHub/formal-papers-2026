module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra Paicu, Dorian Popa, Mircea Dan
   Rus, "An integral formula for the inhomogeneous Jordan--von Neumann equation",
   arXiv:2606.24565, https://arxiv.org/abs/2606.24565. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2606_24565.IntegralFormula
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Illustrative Examples (`arXiv:2606.24565`, Section 4)

Explicit verification of the integral representation formula `jvnIntegralSolution` and
`Theorem 1.1` on the three examples in Section 4 of Paicu--Popa--Rus:

1. `Example 4.1`: $g(x, y) = x^2 y^2$, yielding $f(x) = x^4 / 12$ with $\mathsf{Q}[f] = g$.
2. `Example 4.2`: $g(x, y) = 2 e^x \cosh y - 2 e^x - 2 e^y = \mathsf{Q}[e^x]$, yielding
   $f(x) = e^x - x^2 / 2$, which agrees with $e^x$ modulo $-\tfrac{1}{2} x^2 \in \ker \mathsf{Q}$.
3. `Example 4.3`: $g(x, y) = 2 \cos x \cos y - 2 \cos x - 2 \cos y = \mathsf{Q}[\cos x]$,
   yielding $f(x) = \cos x + x^2 / 2$, which agrees with $\cos x$ modulo
   $\tfrac{1}{2} x^2 \in \ker \mathsf{Q}$.

## Source correspondence

* `ex:quartic` (`integral-formula-quadratic-arxiv.tex:373`): `exampleQuarticG`,
  `satisfiesJvNCocycle_exampleQuarticG`, `jvnIntegralSolution_exampleQuarticG`,
  `jvnOperator_quartic`.
* `ex:exp` (`integral-formula-quadratic-arxiv.tex:386`): `exampleExpG`,
  `jvnOperator_exp`, `satisfiesJvNCocycle_exampleExpG`, `jvnIntegralSolution_exampleExpG`,
  `neg_half_sq_mem_ker_jvnOperator`, `jvnIntegralSolution_exampleExpG_sub_exp_mem_ker`,
  `jvnOperator_exp_sub_half_sq`.
* `ex:cos` (`integral-formula-quadratic-arxiv.tex:401`): `exampleCosG`,
  `jvnOperator_cos`, `satisfiesJvNCocycle_exampleCosG`, `jvnIntegralSolution_exampleCosG`,
  `half_sq_mem_ker_jvnOperator`, `jvnIntegralSolution_exampleCosG_sub_cos_mem_ker`,
  `jvnOperator_cos_add_half_sq`.
-/

public section

namespace Papers.arxiv_2606_24565

open MeasureTheory intervalIntegral

/-! ### Example 4.1 (`ex:quartic`): $g(x, y) = x^2 y^2$ -/

/-- Right-hand side $g(x, y) = x^2 y^2$ from `Example 4.1`. -/
def exampleQuarticG (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 2 * p.2 ^ 2

/-- `Example 4.1`: $g(x, y) = x^2 y^2$ satisfies the three-variable cocycle identity (both sides
equal $2(x^2 y^2 + x^2 z^2 + y^2 z^2)$). -/
theorem satisfiesJvNCocycle_exampleQuarticG : SatisfiesJvNCocycle exampleQuarticG := by
  intro x y z
  simp only [exampleQuarticG]
  ring

@[simp]
theorem exampleQuarticG_zero : exampleQuarticG (0, 0) = 0 := by
  simp [exampleQuarticG]

theorem partialTwo_exampleQuarticG_zero : partialTwo exampleQuarticG 0 0 = 0 := by
  simp [partialTwo_def, exampleQuarticG]

theorem secondPartialTwo_exampleQuarticG_axis (t : ℝ) :
    secondPartialTwo exampleQuarticG t 0 = 2 * t ^ 2 := by
  rw [secondPartialTwo_def]
  have hd1 : ∀ y : ℝ, deriv (fun u : ℝ ↦ exampleQuarticG (t, u)) y = 2 * t ^ 2 * y := by
    intro y
    have h : HasDerivAt (fun u : ℝ ↦ t ^ 2 * u ^ 2) (2 * t ^ 2 * y) y :=
      ((hasDerivAt_pow 2 y).const_mul (t ^ 2)).congr_deriv (by push_cast; ring)
    exact h.deriv
  have hd2 : HasDerivAt (fun y : ℝ ↦ 2 * t ^ 2 * y) (2 * t ^ 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * t ^ 2)
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1]
  exact hd2.deriv

/-- `Example 4.1`: the integral formula applied to $g(x, y) = x^2 y^2$ evaluates to
$f(x) = x^4 / 12$. -/
theorem jvnIntegralSolution_exampleQuarticG (x : ℝ) :
    jvnIntegralSolution exampleQuarticG x = x ^ 4 / 12 := by
  rw [jvnIntegralSolution_def, exampleQuarticG_zero, partialTwo_exampleQuarticG_zero]
  have hsec : (fun t : ℝ ↦ (x - t) * secondPartialTwo exampleQuarticG t 0) =
      fun t : ℝ ↦ (x - t) * (2 * t ^ 2) := by
    ext t
    rw [secondPartialTwo_exampleQuarticG_axis]
  rw [hsec]
  let F : ℝ → ℝ := fun t ↦ (2 / 3 : ℝ) * x * t ^ 3 - (1 / 2 : ℝ) * t ^ 4
  have hF : ∀ t : ℝ, HasDerivAt F ((x - t) * (2 * t ^ 2)) t := by
    intro t
    have h1 := ((hasDerivAt_pow 3 t).const_mul ((2 / 3 : ℝ) * x))
    have h2 := ((hasDerivAt_pow 4 t).const_mul (1 / 2 : ℝ))
    exact (h1.sub h2).congr_deriv (by push_cast; ring)
  have hint_cont : Continuous (fun t : ℝ ↦ (x - t) * (2 * t ^ 2)) := by
    continuity
  rw [integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t) (hint_cont.intervalIntegrable 0 x)]
  dsimp only [F]
  ring

/-- `Example 4.1`: $\mathsf{Q}[x^4 / 12] = x^2 y^2$. -/
theorem jvnOperator_quartic :
    jvnOperator (fun x : ℝ ↦ x ^ 4 / 12) = exampleQuarticG := by
  ext ⟨x, y⟩
  simp only [jvnOperator_apply, exampleQuarticG]
  ring

/-! ### Example 4.2 (`ex:exp`): $g(x, y) = 2 e^x \cosh y - 2 e^x - 2 e^y$ -/

/-- Right-hand side $g(x, y) = 2 e^x \cosh y - 2 e^x - 2 e^y$ from `Example 4.2`. -/
noncomputable def exampleExpG (p : ℝ × ℝ) : ℝ :=
  2 * Real.exp p.1 * Real.cosh p.2 - 2 * Real.exp p.1 - 2 * Real.exp p.2

/-- `Example 4.2`: $\mathsf{Q}[e^x] = 2 e^x \cosh y - 2 e^x - 2 e^y$. -/
theorem jvnOperator_exp : jvnOperator Real.exp = exampleExpG := by
  ext ⟨x, y⟩
  simp only [jvnOperator_apply, exampleExpG, Real.exp_add, Real.exp_sub, Real.exp_neg,
    Real.cosh_eq]
  have hne : Real.exp y ≠ 0 := Real.exp_ne_zero y
  field_simp

/-- `Example 4.2`: $g(x, y) = 2 e^x \cosh y - 2 e^x - 2 e^y$ satisfies the cocycle identity
since $g = \mathsf{Q}[e^x]$. -/
theorem satisfiesJvNCocycle_exampleExpG : SatisfiesJvNCocycle exampleExpG :=
  satisfiesJvNCocycle_of_eq_jvnOperator jvnOperator_exp

@[simp]
theorem exampleExpG_zero : exampleExpG (0, 0) = -2 := by
  simp [exampleExpG]

theorem partialTwo_exampleExpG_zero : partialTwo exampleExpG 0 0 = -2 := by
  rw [partialTwo_def]
  have ha := ((Real.hasDerivAt_cosh (0 : ℝ)).const_mul (2 * Real.exp 0))
  have hb := (Real.hasDerivAt_exp (0 : ℝ)).const_mul (2 : ℝ)
  have h : HasDerivAt (fun t : ℝ ↦ exampleExpG (0, t)) (-2) 0 :=
    ((ha.sub_const (2 * Real.exp 0)).sub hb).congr_deriv (by simp)
  exact h.deriv

theorem secondPartialTwo_exampleExpG_axis (t : ℝ) :
    secondPartialTwo exampleExpG t 0 = 2 * Real.exp t - 2 := by
  rw [secondPartialTwo_def]
  have hd1 : ∀ y : ℝ, deriv (fun u : ℝ ↦ exampleExpG (t, u)) y =
      2 * Real.exp t * Real.sinh y - 2 * Real.exp y := by
    intro y
    have ha := ((Real.hasDerivAt_cosh y).const_mul (2 * Real.exp t))
    have hb := (Real.hasDerivAt_exp y).const_mul (2 : ℝ)
    exact ((ha.sub_const (2 * Real.exp t)).sub hb).deriv
  have hd2 : HasDerivAt (fun y : ℝ ↦ 2 * Real.exp t * Real.sinh y - 2 * Real.exp y)
      (2 * Real.exp t - 2) 0 := by
    have ha := ((Real.hasDerivAt_sinh (0 : ℝ)).const_mul (2 * Real.exp t))
    have hb := (Real.hasDerivAt_exp (0 : ℝ)).const_mul (2 : ℝ)
    exact (ha.sub hb).congr_deriv (by simp)
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1]
  exact hd2.deriv

/-- `Example 4.2`: the integral formula applied to $g(x, y) = 2 e^x \cosh y - 2 e^x - 2 e^y$
evaluates to $f(x) = e^x - x^2 / 2$. -/
theorem jvnIntegralSolution_exampleExpG (x : ℝ) :
    jvnIntegralSolution exampleExpG x = Real.exp x - x ^ 2 / 2 := by
  rw [jvnIntegralSolution_def, exampleExpG_zero, partialTwo_exampleExpG_zero]
  have hsec : (fun t : ℝ ↦ (x - t) * secondPartialTwo exampleExpG t 0) =
      fun t : ℝ ↦ (x - t) * (2 * Real.exp t - 2) := by
    ext t
    rw [secondPartialTwo_exampleExpG_axis]
  rw [hsec]
  let F : ℝ → ℝ := fun t ↦ 2 * (x - t + 1) * Real.exp t + (x - t) ^ 2
  have hF : ∀ t : ℝ, HasDerivAt F ((x - t) * (2 * Real.exp t - 2)) t := by
    intro t
    have hlin : HasDerivAt (fun u : ℝ ↦ 2 * (x - u + 1)) (-2) t := by
      have h1 := ((hasDerivAt_id t).const_sub x).add_const (1 : ℝ)
      exact (h1.const_mul (2 : ℝ)).congr_deriv (by ring)
    have hprod := hlin.mul (Real.hasDerivAt_exp t)
    have hquad : HasDerivAt (fun u : ℝ ↦ (x - u) ^ 2) (-2 * (x - t)) t := by
      have h1 := (hasDerivAt_id t).const_sub x
      simpa [Function.comp_def] using ((hasDerivAt_pow 2 (x - t)).comp t h1).congr_deriv
        (by push_cast; ring)
    exact (hprod.add hquad).congr_deriv (by ring)
  have hint_cont : Continuous (fun t : ℝ ↦ (x - t) * (2 * Real.exp t - 2)) := by
    continuity
  rw [integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t) (hint_cont.intervalIntegrable 0 x)]
  dsimp only [F]
  simp
  ring

/-- The quadratic function $x \mapsto -\tfrac{1}{2} x^2$ lies in $\ker \mathsf{Q}$. -/
theorem neg_half_sq_mem_ker_jvnOperator :
    (fun x : ℝ ↦ -(1 / 2 : ℝ) * x ^ 2) ∈ LinearMap.ker jvnOperator := by
  rw [LinearMap.mem_ker]
  ext ⟨x, y⟩
  simp only [jvnOperator_apply, Pi.zero_apply]
  ring

/-- `Example 4.2`: the integral solution $e^x - x^2 / 2$ differs from $e^x$ by
$-\tfrac{1}{2} x^2 \in \ker \mathsf{Q}$. -/
theorem jvnIntegralSolution_exampleExpG_sub_exp_mem_ker :
    jvnIntegralSolution exampleExpG - Real.exp ∈ LinearMap.ker jvnOperator := by
  have heq : jvnIntegralSolution exampleExpG - Real.exp =
      fun x : ℝ ↦ -(1 / 2 : ℝ) * x ^ 2 := by
    ext x
    simp only [Pi.sub_apply, jvnIntegralSolution_exampleExpG]
    ring
  rw [heq]
  exact neg_half_sq_mem_ker_jvnOperator

/-- `Example 4.2`: $\mathsf{Q}[e^x - x^2 / 2] = 2 e^x \cosh y - 2 e^x - 2 e^y$. -/
theorem jvnOperator_exp_sub_half_sq :
    jvnOperator (fun x : ℝ ↦ Real.exp x - x ^ 2 / 2) = exampleExpG := by
  have heq : (fun x : ℝ ↦ Real.exp x - x ^ 2 / 2) = jvnIntegralSolution exampleExpG :=
    funext fun x ↦ (jvnIntegralSolution_exampleExpG x).symm
  rw [heq, ← jvnOperator_exp]
  rw [jvnOperator_eq_iff_sub_mem_ker, jvnOperator_exp]
  exact jvnIntegralSolution_exampleExpG_sub_exp_mem_ker

/-! ### Example 4.3 (`ex:cos`): $g(x, y) = 2 \cos x \cos y - 2 \cos x - 2 \cos y$ -/

/-- Right-hand side $g(x, y) = 2 \cos x \cos y - 2 \cos x - 2 \cos y$ from `Example 4.3`. -/
noncomputable def exampleCosG (p : ℝ × ℝ) : ℝ :=
  2 * Real.cos p.1 * Real.cos p.2 - 2 * Real.cos p.1 - 2 * Real.cos p.2

/-- `Example 4.3`: $\mathsf{Q}[\cos x] = 2 \cos x \cos y - 2 \cos x - 2 \cos y$. -/
theorem jvnOperator_cos : jvnOperator Real.cos = exampleCosG := by
  ext ⟨x, y⟩
  simp only [jvnOperator_apply, exampleCosG, Real.cos_add, Real.cos_sub]
  ring

/-- `Example 4.3`: $g(x, y) = 2 \cos x \cos y - 2 \cos x - 2 \cos y$ satisfies the cocycle
identity since $g = \mathsf{Q}[\cos x]$. -/
theorem satisfiesJvNCocycle_exampleCosG : SatisfiesJvNCocycle exampleCosG :=
  satisfiesJvNCocycle_of_eq_jvnOperator jvnOperator_cos

@[simp]
theorem exampleCosG_zero : exampleCosG (0, 0) = -2 := by
  simp [exampleCosG]

theorem partialTwo_exampleCosG_zero : partialTwo exampleCosG 0 0 = 0 := by
  rw [partialTwo_def]
  have ha := ((Real.hasDerivAt_cos (0 : ℝ)).const_mul (2 * Real.cos 0))
  have hb := (Real.hasDerivAt_cos (0 : ℝ)).const_mul (2 : ℝ)
  have h : HasDerivAt (fun t : ℝ ↦ exampleCosG (0, t)) 0 0 :=
    ((ha.sub_const (2 * Real.cos 0)).sub hb).congr_deriv (by simp)
  exact h.deriv

theorem secondPartialTwo_exampleCosG_axis (t : ℝ) :
    secondPartialTwo exampleCosG t 0 = 2 - 2 * Real.cos t := by
  rw [secondPartialTwo_def]
  have hd1 : ∀ y : ℝ, deriv (fun u : ℝ ↦ exampleCosG (t, u)) y =
      2 * Real.cos t * (-Real.sin y) - 2 * (-Real.sin y) := by
    intro y
    have ha := ((Real.hasDerivAt_cos y).const_mul (2 * Real.cos t))
    have hb := (Real.hasDerivAt_cos y).const_mul (2 : ℝ)
    exact ((ha.sub_const (2 * Real.cos t)).sub hb).deriv
  have hd2 : HasDerivAt (fun y : ℝ ↦ 2 * Real.cos t * (-Real.sin y) - 2 * (-Real.sin y))
      (2 - 2 * Real.cos t) 0 := by
    have ha := ((Real.hasDerivAt_sin (0 : ℝ)).neg.const_mul (2 * Real.cos t))
    have hb := (Real.hasDerivAt_sin (0 : ℝ)).neg.const_mul (2 : ℝ)
    exact (ha.sub hb).congr_deriv (by simp; ring)
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1]
  exact hd2.deriv

/-- `Example 4.3`: the integral formula applied to
$g(x, y) = 2 \cos x \cos y - 2 \cos x - 2 \cos y$ evaluates to $f(x) = \cos x + x^2 / 2$. -/
theorem jvnIntegralSolution_exampleCosG (x : ℝ) :
    jvnIntegralSolution exampleCosG x = Real.cos x + x ^ 2 / 2 := by
  rw [jvnIntegralSolution_def, exampleCosG_zero, partialTwo_exampleCosG_zero]
  have hsec : (fun t : ℝ ↦ (x - t) * secondPartialTwo exampleCosG t 0) =
      fun t : ℝ ↦ (x - t) * (2 - 2 * Real.cos t) := by
    ext t
    rw [secondPartialTwo_exampleCosG_axis]
  rw [hsec]
  let F : ℝ → ℝ := fun t ↦ -(x - t) ^ 2 - 2 * (x - t) * Real.sin t + 2 * Real.cos t
  have hF : ∀ t : ℝ, HasDerivAt F ((x - t) * (2 - 2 * Real.cos t)) t := by
    intro t
    have hquad : HasDerivAt (fun u : ℝ ↦ -(x - u) ^ 2) (2 * (x - t)) t := by
      have h1 := (hasDerivAt_id t).const_sub x
      have h2 := ((hasDerivAt_pow 2 (x - t)).comp t h1).const_mul (-1 : ℝ)
      simpa [Function.comp_def] using h2.congr_deriv (by push_cast; ring)
    have hlin : HasDerivAt (fun u : ℝ ↦ 2 * (x - u)) (-2) t :=
      (((hasDerivAt_id t).const_sub x).const_mul (2 : ℝ)).congr_deriv (by ring)
    have hprod := hlin.mul (Real.hasDerivAt_sin t)
    have hcos := (Real.hasDerivAt_cos t).const_mul (2 : ℝ)
    exact ((hquad.sub hprod).add hcos).congr_deriv (by ring)
  have hint_cont : Continuous (fun t : ℝ ↦ (x - t) * (2 - 2 * Real.cos t)) := by
    continuity
  rw [integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t) (hint_cont.intervalIntegrable 0 x)]
  dsimp only [F]
  simp
  ring

/-- The quadratic function $x \mapsto \tfrac{1}{2} x^2$ lies in $\ker \mathsf{Q}$. -/
theorem half_sq_mem_ker_jvnOperator :
    (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) ∈ LinearMap.ker jvnOperator := by
  rw [LinearMap.mem_ker]
  ext ⟨x, y⟩
  simp only [jvnOperator_apply, Pi.zero_apply]
  ring

/-- `Example 4.3`: the integral solution $\cos x + x^2 / 2$ differs from $\cos x$ by
$\tfrac{1}{2} x^2 \in \ker \mathsf{Q}$. -/
theorem jvnIntegralSolution_exampleCosG_sub_cos_mem_ker :
    jvnIntegralSolution exampleCosG - Real.cos ∈ LinearMap.ker jvnOperator := by
  have heq : jvnIntegralSolution exampleCosG - Real.cos =
      fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 := by
    ext x
    simp only [Pi.sub_apply, jvnIntegralSolution_exampleCosG]
    ring
  rw [heq]
  exact half_sq_mem_ker_jvnOperator

/-- `Example 4.3`: $\mathsf{Q}[\cos x + x^2 / 2] = 2 \cos x \cos y - 2 \cos x - 2 \cos y$. -/
theorem jvnOperator_cos_add_half_sq :
    jvnOperator (fun x : ℝ ↦ Real.cos x + x ^ 2 / 2) = exampleCosG := by
  have heq : (fun x : ℝ ↦ Real.cos x + x ^ 2 / 2) = jvnIntegralSolution exampleCosG :=
    funext fun x ↦ (jvnIntegralSolution_exampleCosG x).symm
  rw [heq, ← jvnOperator_cos]
  rw [jvnOperator_eq_iff_sub_mem_ker, jvnOperator_cos]
  exact jvnIntegralSolution_exampleCosG_sub_cos_mem_ker

end Papers.arxiv_2606_24565
