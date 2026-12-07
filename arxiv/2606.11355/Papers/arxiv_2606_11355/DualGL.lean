module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Woźny, "Dual Gauss--Legendre
   polynomials", arXiv:2606.11355 (v1), https://arxiv.org/abs/2606.11355. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11355.Defs
public import Papers.arxiv_2606_11355.DualBases
public import Papers.arxiv_2606_11355.GLBasis

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.RingTheory.Binomial

/-!
# Dual $G^n_j$ and Dual Gauss--Legendre Polynomials

Formalizes Section 3 of Woźny, "Dual Gauss--Legendre
polynomials":
1. Pochhammer, endpoint, derivative-shift, and $G^n$-expansion identities for classical Jacobi
   polynomials.
2. Explicit Jacobi-series representation of the dual $G^n_j$ polynomials
   (`isDualBasisOn_dualGLAuxPoly`, Theorem 3.3 `\label{T:dual-G^n_i}`), the reproducing-kernel
   bridge to the Jacobi Christoffel--Darboux kernel, the closed-form quotient representation for
   $1 \le j \le n$ (`eval_dualGLAuxPoly_succ_closedForm`, Theorem 3.5
   `\label{T:dual-G^n_i-closed-form}`), and its Legendre specialization.
3. Explicit Jacobi-series representation of the dual Gauss--Legendre polynomials
   (`isDualBasisOn_dualGLPoly`, Theorem 3.6 `\label{T:dual-F^n_i}`) and the recurrence relation
   $dF^n_j = dF^n_{j-1} + dG^n_j$ (`dualGLPoly_succ_eq_add_dualGLAuxPoly`, Theorem 3.7
   `\label{T:dual-F^n_i-G^n_i}`).

## Main declarations

* `Papers.arxiv_2606_11355.jacobiNormSq_eq_paper`,
  `Papers.arxiv_2606_11355.coeff_jacobiPoly_eq_pochhammer`,
  `Papers.arxiv_2606_11355.eval_one_jacobiPoly_eq_pochhammer`,
  `Papers.arxiv_2606_11355.eval_neg_one_jacobiPoly_eq_pochhammer`,
  `Papers.arxiv_2606_11355.derivative_jacobiPoly_eq_shifted`,
  `Papers.arxiv_2606_11355.jacobiPoly_eq_sum_glAuxPoly`.
* `Papers.arxiv_2606_11355.isDualBasisOn_dualGLAuxPoly`,
  `Papers.arxiv_2606_11355.jacobiInner_glAuxPoly_dualGLAuxPoly`,
  `Papers.arxiv_2606_11355.closedForm_prefactor`,
  `Papers.arxiv_2606_11355.jacobiCDKernel`,
  `Papers.arxiv_2606_11355.jacobiDerivNodeCoeff`,
  `Papers.arxiv_2606_11355.closedForm_prefactor_mul_jacobiCDKernel`,
  `Papers.arxiv_2606_11355.eval_dualGLAuxPoly_succ_closedForm`,
  `Papers.arxiv_2606_11355.jacobiCDKernel_zero_zero_tauNode`.
* `Papers.arxiv_2606_11355.jacobiPoly_eq_sum_glPoly`,
  `Papers.arxiv_2606_11355.isDualBasisOn_dualGLPoly`,
  `Papers.arxiv_2606_11355.jacobiInner_glPoly_dualGLPoly`,
  `Papers.arxiv_2606_11355.dualGLCoeff_succ_eq_add_dualGLAuxCoeff`,
  `Papers.arxiv_2606_11355.dualGLPoly_succ_eq_add_dualGLAuxPoly`.

## Source correspondence

* Compiled source `GL-dual-basis.tex` (`arXiv:2606.11355v2`):
  - `\label{E:Def-h_k}`,
    `\label{E:Convention}`: `jacobiNormSq_eq_paper`, `coeff_jacobiPoly_eq_pochhammer`,
    `eval_one_jacobiPoly_eq_pochhammer`, `eval_neg_one_jacobiPoly_eq_pochhammer`,
    `derivative_jacobiPoly_eq_shifted`.
  - `\label{T:dual-G^n_i}`: `jacobiPoly_eq_sum_glAuxPoly`, `isDualBasisOn_dualGLAuxPoly`,
    `jacobiInner_glAuxPoly_dualGLAuxPoly`.
  - `\label{T:dual-G^n_i-closed-form}`: `closedForm_prefactor`, `jacobiCDKernel`,
    `jacobiDerivNodeCoeff`, `closedForm_prefactor_mul_jacobiCDKernel`,
    `eval_dualGLAuxPoly_succ_closedForm`, `jacobiCDKernel_zero_zero_tauNode`.
  - `\label{T:dual-F^n_i}`: `jacobiPoly_eq_sum_glPoly`, `isDualBasisOn_dualGLPoly`,
    `jacobiInner_glPoly_dualGLPoly`.
  - `\label{T:dual-F^n_i-G^n_i}`: `dualGLCoeff_succ_eq_add_dualGLAuxCoeff`,
    `dualGLPoly_succ_eq_add_dualGLAuxPoly`.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped Nat

namespace Papers.arxiv_2606_11355

section JacobiIdentities

/-- Closed-form Gamma expression for $h_k^{(\alpha,\beta)}$ arranged in the paper's convention. -/
theorem jacobiNormSq_eq_paper {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (k : ℕ)
    (hk : k ≠ 0 ∨ α + β + 1 ≠ 0) :
    jacobiNormSq α β k =
      2 ^ (α + β + 1) *
        (Real.Gamma (k + α + 1) * Real.Gamma (k + β + 1) /
          ((k.factorial : ℝ) * (2 * (k : ℝ) + α + β + 1) * Real.Gamma (k + α + β + 1))) := by
  rw [jacobiNormSq_eq hα hβ k hk]
  field_simp

private lemma factorial_mul_choose_eq_ascPochhammer_eval (r : ℝ) (k : ℕ) :
    (k.factorial : ℝ) * Ring.choose (r + (k : ℝ) - 1) k = (ascPochhammer ℝ k).eval r := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    have hchoose := Ring.choose_smul_choose (r + (k : ℝ)) (show k ≤ k + 1 by omega)
    rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.add_sub_cancel_left,
      Ring.choose_one_right] at hchoose
    push_cast at hchoose
    have harg1 : r + ((k + 1 : ℕ) : ℝ) - 1 = r + (k : ℝ) := by push_cast; ring
    have harg2 : r + (k : ℝ) = (r + 1) + (k : ℝ) - 1 := by ring
    rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one,
      ← ih (r + 1), harg1, Nat.factorial_succ]
    push_cast
    calc (((k : ℝ) + 1) * (k.factorial : ℝ)) * Ring.choose (r + (k : ℝ)) (k + 1)
        = (k.factorial : ℝ) * (((k : ℝ) + 1) * Ring.choose (r + (k : ℝ)) (k + 1)) := by ring
      _ = (k.factorial : ℝ) * (Ring.choose (r + (k : ℝ)) k * r) := by rw [hchoose]; ring
      _ = r * ((k.factorial : ℝ) * Ring.choose ((r + 1) + (k : ℝ) - 1) k) := by
            rw [← harg2]; ring

/-- Leading coefficient formula $\ell_k^{(\alpha,\beta)} = \frac{(k + \alpha + \beta + 1)_k}
{k!\,2^k}$. -/
theorem coeff_jacobiPoly_eq_pochhammer (α β : ℝ) (k : ℕ) :
    (jacobiPoly ℝ α β k).coeff k =
      (ascPochhammer ℝ k).eval ((k : ℝ) + α + β + 1) / ((k.factorial : ℝ) * 2 ^ k) := by
  rw [coeff_jacobiPoly_self, ← factorial_mul_choose_eq_ascPochhammer_eval]
  have harg : α + β + 2 * (k : ℝ) = ((k : ℝ) + α + β + 1) + (k : ℝ) - 1 := by ring
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [harg]
  field_simp [hfac]

/-- Right-endpoint evaluation $P_k^{(\alpha,\beta)}(1) = \frac{(\alpha + 1)_k}{k!}$. -/
theorem eval_one_jacobiPoly_eq_pochhammer (α β : ℝ) (k : ℕ) :
    (jacobiPoly ℝ α β k).eval 1 = (ascPochhammer ℝ k).eval (α + 1) / (k.factorial : ℝ) := by
  rw [eval_one_jacobiPoly, ← factorial_mul_choose_eq_ascPochhammer_eval]
  have harg : α + (k : ℝ) = (α + 1) + (k : ℝ) - 1 := by ring
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [harg]
  field_simp [hfac]

/-- Left-endpoint evaluation $P_k^{(\alpha,\beta)}(-1) = (-1)^k \frac{(\beta + 1)_k}{k!}$. -/
theorem eval_neg_one_jacobiPoly_eq_pochhammer (α β : ℝ) (k : ℕ) :
    (jacobiPoly ℝ α β k).eval (-1) =
      (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (β + 1) / (k.factorial : ℝ) := by
  rw [eval_neg_one_jacobiPoly, ← factorial_mul_choose_eq_ascPochhammer_eval]
  have harg : β + (k : ℝ) = (β + 1) + (k : ℝ) - 1 := by ring
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [harg]
  field_simp [hfac]

/-- Derivative-shift identity $\frac{\mathrm{d}}{\mathrm{d}x} P_k^{(\alpha,\beta)}(x) =
\frac{k + \alpha + \beta + 1}{2} P_{k-1}^{(\alpha+1,\beta+1)}(x)$ for all `k : ℕ`, using
`shiftedJacobi` for $P_{-1}^{(\alpha+1,\beta+1)} \equiv 0$. -/
theorem derivative_jacobiPoly_eq_shifted (α β : ℝ) (k : ℕ) :
    (jacobiPoly ℝ α β k).derivative =
      C (((k : ℝ) + α + β + 1) / 2) * shiftedJacobi (α + 1) (β + 1) k := by
  cases k with
  | zero =>
    rw [jacobiPoly_zero, derivative_one, shiftedJacobi_zero, mul_zero]
  | succ m =>
    rw [derivative_jacobiPoly_succ, shiftedJacobi_succ]
    congr 2
    push_cast
    ring

/-- Expansion of the Jacobi polynomial $P_k^{(\alpha,\beta)}$ (`k ≤ n`) in the auxiliary basis
`glAuxPoly n` with coefficients `dualGLAuxCoeff α β n j k`. -/
theorem jacobiPoly_eq_sum_glAuxPoly (α β : ℝ) {n k : ℕ} (hk : k ≤ n) :
    jacobiPoly ℝ α β k =
      ∑ j : Fin (n + 1), C (dualGLAuxCoeff α β n j ⟨k, Nat.lt_succ_of_le hk⟩) * glAuxPoly n j := by
  have hdeg : (jacobiPoly ℝ α β k).degree ≤ (n : WithBot ℕ) :=
    (degree_jacobiPoly_le ℝ α β k).trans (WithBot.coe_le_coe.mpr hk)
  rw [poly_eq_sum_glAuxPoly n hdeg, Fin.sum_univ_succ]
  congr 1
  · rw [dualGLAuxCoeff_zero, eval_neg_one_jacobiPoly_eq_pochhammer,
      eval_one_jacobiPoly_eq_pochhammer]
    congr 1
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    field_simp [hfac]
    ring_nf
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [dualGLAuxCoeff_succ, derivative_jacobiPoly_eq_shifted, eval_mul, eval_C]
    congr 1
    ring_nf

end JacobiIdentities

section DualGLAuxPolynomials

private lemma jacobiInner_ortho_jacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (i j : ℕ) :
    jacobiInner α β (jacobiPoly ℝ α β i) (jacobiPoly ℝ α β j) =
      if i = j then jacobiNormSq α β i else 0 := by
  split_ifs with hij
  · subst hij
    rw [jacobiInner_def, jacobiNormSq_def]
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  · rw [jacobiInner_def]
    simpa [jacobiWeight_def] using integral_jacobiPoly_mul_eq_zero hα hβ hij

private lemma jacobiInner_mul_X_left (α β : ℝ) (f g : ℝ[X]) :
    jacobiInner α β (X * f) g = jacobiInner α β f (X * g) := by
  simp only [jacobiInner_def, eval_mul, eval_X]
  refine intervalIntegral.integral_congr fun x _ ↦ by ring

private lemma isDualBasisOn_jacobiPoly_coeff {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    {b : Fin (n + 1) → ℝ[X]} (hb_li : LinearIndependent ℝ b)
    (hb_span : Submodule.span ℝ (Set.range b) = Polynomial.degreeLE ℝ n)
    (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hq_eq : ∀ i : Fin (n + 1),
      jacobiPoly ℝ α β (i : ℕ) = ∑ j : Fin (n + 1), C (c i j) * b j) :
    IsDualBasisOn (Polynomial.degreeLE ℝ n) (jacobiInner α β) b
      (fun i : Fin (n + 1) ↦
        ∑ j : Fin (n + 1), C ((jacobiNormSq α β (j : ℕ))⁻¹ * c j i) *
          jacobiPoly ℝ α β (j : ℕ)) :=
  dualPolyBasis_of_ortho
    (jacobiInner_add_left hα hβ)
    (jacobiInner_smul_left α β)
    (jacobiInner_comm α β)
    (q := jacobiPoly ℝ α β)
    (h := jacobiNormSq α β)
    (m := n)
    (fun k _ ↦ natDegree_jacobiPoly_of_gt_neg_one hα hβ k)
    (fun i j _ _ ↦ jacobiInner_ortho_jacobiPoly hα hβ i j)
    (fun k _ ↦ jacobiNormSq_pos hα hβ k)
    hb_li hb_span c hq_eq

/-- Dual basis theorem for the auxiliary polynomials `glAuxPoly n` and `dualGLAuxPoly α β n`
with respect to `jacobiInner α β` on `Polynomial.degreeLE ℝ n`
(Theorem 3.3). -/
theorem isDualBasisOn_dualGLAuxPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    IsDualBasisOn (Polynomial.degreeLE ℝ n) (jacobiInner α β)
      (glAuxPoly n) (dualGLAuxPoly α β n) := by
  have h := isDualBasisOn_jacobiPoly_coeff hα hβ n
    (linearIndependent_glAuxPoly n)
    (span_glAuxPoly n)
    (fun i j ↦ dualGLAuxCoeff α β n j i)
    (fun i ↦ jacobiPoly_eq_sum_glAuxPoly α β (Nat.lt_succ_iff.mp i.isLt))
  have hd :
      (fun j : Fin (n + 1) ↦
        ∑ i : Fin (n + 1), C ((jacobiNormSq α β (i : ℕ))⁻¹ * dualGLAuxCoeff α β n j i) *
          jacobiPoly ℝ α β (i : ℕ)) = dualGLAuxPoly α β n :=
    funext fun j ↦ (dualGLAuxPoly_def α β n j).symm
  rwa [hd] at h

/-- Biorthogonality
$\langle G_i^n, dG_j^n(\cdot; \alpha, \beta) \rangle_{\alpha,\beta} = \delta_{ij}$
(Theorem 3.3). -/
theorem jacobiInner_glAuxPoly_dualGLAuxPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (i j : Fin (n + 1)) :
    jacobiInner α β (glAuxPoly n i) (dualGLAuxPoly α β n j) = if i = j then 1 else 0 :=
  ((isDualBasisOn_iff _ _ _ _).mp (isDualBasisOn_dualGLAuxPoly hα hβ n)).2.2.2.2 i j

/-- Prefactor $2 \frac{(n + 1)(n + \alpha + \beta + 1)}{h_n^{(\alpha,\beta)}
(2n + \alpha + \beta + 1)(2n + \alpha + \beta + 2)}$ in Theorem 3.5. -/
def closedForm_prefactor (α β : ℝ) (n : ℕ) : ℝ :=
  2 * ((n : ℝ) + 1) * ((n : ℝ) + α + β + 1) /
    (jacobiNormSq α β n * ((2 * (n : ℝ) + α + β + 1) * (2 * (n : ℝ) + α + β + 2)))

/-- Definitional unfolding of `closedForm_prefactor`. -/
theorem closedForm_prefactor_def (α β : ℝ) (n : ℕ) :
    closedForm_prefactor α β n =
      2 * ((n : ℝ) + 1) * ((n : ℝ) + α + β + 1) /
        (jacobiNormSq α β n * ((2 * (n : ℝ) + α + β + 1) * (2 * (n : ℝ) + α + β + 2))) :=
  (rfl)

/-- Christoffel--Darboux quotient kernel
$K_n^{(\alpha,\beta)}(x, y) = \frac{P_{n+1}^{(\alpha,\beta)}(x) P_n^{(\alpha,\beta)}(y) -
P_n^{(\alpha,\beta)}(x) P_{n+1}^{(\alpha,\beta)}(y)}{x - y}$. -/
def jacobiCDKernel (α β : ℝ) (n : ℕ) (x y : ℝ) : ℝ :=
  ((jacobiPoly ℝ α β (n + 1)).eval x * (jacobiPoly ℝ α β n).eval y -
    (jacobiPoly ℝ α β n).eval x * (jacobiPoly ℝ α β (n + 1)).eval y) / (x - y)

/-- Definitional unfolding of `jacobiCDKernel`. -/
theorem jacobiCDKernel_def (α β : ℝ) (n : ℕ) (x y : ℝ) :
    jacobiCDKernel α β n x y =
      ((jacobiPoly ℝ α β (n + 1)).eval x * (jacobiPoly ℝ α β n).eval y -
        (jacobiPoly ℝ α β n).eval x * (jacobiPoly ℝ α β (n + 1)).eval y) / (x - y) :=
  (rfl)

/-- Derivative-node coefficient
$b_{ik}^{(\alpha,\beta)} = \frac{1}{2}(i + \alpha + \beta + 1)
P_{i-1}^{(\alpha+1,\beta+1)}(\tau_k)$. -/
def jacobiDerivNodeCoeff (α β : ℝ) (n i : ℕ) (k : Fin n) : ℝ :=
  ((i : ℝ) + α + β + 1) / 2 * (shiftedJacobi (α + 1) (β + 1) i).eval (tauNode n k)

/-- Definitional unfolding of `jacobiDerivNodeCoeff`. -/
theorem jacobiDerivNodeCoeff_def (α β : ℝ) (n i : ℕ) (k : Fin n) :
    jacobiDerivNodeCoeff α β n i k =
      ((i : ℝ) + α + β + 1) / 2 * (shiftedJacobi (α + 1) (β + 1) i).eval (tauNode n k) :=
  (rfl)

private lemma derivative_jacobiPoly_eval_tauNode_eq_coeff (α β : ℝ) (n i : ℕ) (k : Fin n) :
    (jacobiPoly ℝ α β i).derivative.eval (tauNode n k) = jacobiDerivNodeCoeff α β n i k := by
  rw [derivative_jacobiPoly_eq_shifted, eval_mul, eval_C, jacobiDerivNodeCoeff_def]

private lemma ascPochhammer_eval_pos {x : ℝ} (hx : 0 < x) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]
    exact mul_pos hx (ih (by linarith))

private lemma leadingCoeff_jacobiPoly_ratio {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (hn : n ≠ 0 ∨ α + β + 1 ≠ 0) :
    (jacobiPoly ℝ α β n).leadingCoeff /
        ((jacobiPoly ℝ α β (n + 1)).leadingCoeff * jacobiNormSq α β n) =
      closedForm_prefactor α β n := by
  have hlc : ∀ m : ℕ, (jacobiPoly ℝ α β m).leadingCoeff =
      (ascPochhammer ℝ m).eval ((m : ℝ) + α + β + 1) / ((m.factorial : ℝ) * 2 ^ m) := by
    intro m
    rw [leadingCoeff, natDegree_jacobiPoly_of_gt_neg_one hα hβ m, coeff_jacobiPoly_eq_pochhammer]
  rw [hlc n, hlc (n + 1), closedForm_prefactor_def]
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = α + (β + 1) := ⟨α + (β + 1), rfl⟩
  simp only [add_assoc] at hn ⊢
  rw [← hσ] at hn ⊢
  have hσ_gt : -1 < σ := by linarith
  have hrel1 : ((n : ℝ) + σ) * (ascPochhammer ℝ n).eval ((n : ℝ) + 1 + σ) =
      (2 * (n : ℝ) + σ) * (ascPochhammer ℝ n).eval ((n : ℝ) + σ) := by
    have hl := congrArg (fun p : ℝ[X] ↦ p.eval ((n : ℝ) + σ)) (ascPochhammer_succ_left ℝ n)
    have hr := congrArg (fun p : ℝ[X] ↦ p.eval ((n : ℝ) + σ)) (ascPochhammer_succ_right ℝ n)
    simp only [eval_mul, eval_X, eval_comp, eval_add, eval_one, eval_natCast] at hl hr
    have ha1 : (n : ℝ) + σ + 1 = (n : ℝ) + 1 + σ := by ring
    have ha2 : (n : ℝ) + σ + (n : ℝ) = 2 * (n : ℝ) + σ := by ring
    rw [ha1] at hl
    rw [ha2] at hr
    linarith [hl.symm.trans hr]
  have hrel2 : (ascPochhammer ℝ (n + 1)).eval (((n + 1 : ℕ) : ℝ) + σ) =
      (ascPochhammer ℝ n).eval ((n : ℝ) + 1 + σ) * (2 * (n : ℝ) + σ + 1) := by
    have hr := congrArg (fun p : ℝ[X] ↦ p.eval ((n : ℝ) + 1 + σ)) (ascPochhammer_succ_right ℝ n)
    simp only [eval_mul, eval_add, eval_X, eval_natCast] at hr
    have ha1 : ((n + 1 : ℕ) : ℝ) + σ = (n : ℝ) + 1 + σ := by push_cast; ring
    have ha2 : (n : ℝ) + 1 + σ + (n : ℝ) = 2 * (n : ℝ) + σ + 1 := by ring
    rw [ha1, hr, ha2]
  have hrel : ((n : ℝ) + σ) * (ascPochhammer ℝ (n + 1)).eval (((n + 1 : ℕ) : ℝ) + σ) =
      (2 * (n : ℝ) + σ) * (2 * (n : ℝ) + σ + 1) * (ascPochhammer ℝ n).eval ((n : ℝ) + σ) := by
    calc ((n : ℝ) + σ) * (ascPochhammer ℝ (n + 1)).eval (((n + 1 : ℕ) : ℝ) + σ)
        = (((n : ℝ) + σ) * (ascPochhammer ℝ n).eval ((n : ℝ) + 1 + σ)) *
            (2 * (n : ℝ) + σ + 1) := by rw [hrel2]; ring
      _ = (2 * (n : ℝ) + σ) * (2 * (n : ℝ) + σ + 1) *
            (ascPochhammer ℝ n).eval ((n : ℝ) + σ) := by rw [hrel1]; ring
  have hns_ne : (n : ℝ) + σ ≠ 0 := by
    rcases hn with hn0 | hσ0
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      linarith
    · intro h0
      have hne0 : n ≠ 0 := fun hn0 ↦
        hσ0 (by simp only [hn0, Nat.cast_zero, zero_add] at h0; exact h0)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne0
      linarith
  have h2ns_ne : 2 * (n : ℝ) + σ ≠ 0 := by
    rcases hn with hn0 | hσ0
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      linarith
    · intro h0
      have hne0 : n ≠ 0 := fun hn0 ↦
        hσ0 (by simp only [hn0, Nat.cast_zero, mul_zero, zero_add] at h0; exact h0)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne0
      linarith
  have h2ns1_ne : 2 * (n : ℝ) + σ + 1 ≠ 0 := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hpoch_n1_ne : (ascPochhammer ℝ (n + 1)).eval (((n + 1 : ℕ) : ℝ) + σ) ≠ 0 := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have ha1 : ((n + 1 : ℕ) : ℝ) + σ = (n : ℝ) + 1 + σ := by push_cast; ring
    rw [ha1]
    exact (ascPochhammer_eval_pos (by linarith) (n + 1)).ne'
  have hfac_n : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hfac_n1 : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hpow_n1 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
  have hnorm : jacobiNormSq α β n ≠ 0 := jacobiNormSq_ne_zero hα hβ n
  have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [hfac_n1, hpow_n1]
  have h2ns1_ne' : 2 * (n : ℝ) + (α + (β + 2)) ≠ 0 := by linarith
  have hrel' : ((n : ℝ) + σ) * (ascPochhammer ℝ (n + 1)).eval (((n + 1 : ℕ) : ℝ) + σ) =
      (2 * (n : ℝ) + σ) * (2 * (n : ℝ) + (α + (β + 2))) *
        (ascPochhammer ℝ n).eval ((n : ℝ) + σ) := by
    rw [hrel, hσ]
    ring
  have hprod_ne : (2 * (n : ℝ) + σ) * (2 * (n : ℝ) + (α + (β + 2))) ≠ 0 :=
    mul_ne_zero h2ns_ne h2ns1_ne'
  field_simp [hfac_n, h2n, hn1_ne, hpoch_n1_ne, hnorm, hprod_ne]
  have hprod_ne' : ((n : ℝ) * 2 + σ) * ((n : ℝ) * 2 + (α + (β + 2))) ≠ 0 := by
    convert hprod_ne using 2 <;> ring
  rw [hrel', eq_div_iff hprod_ne']
  ring

/-- Reproducing-kernel expansion of `closedForm_prefactor α β n * jacobiCDKernel α β n x y` in
terms of `glAuxPoly n` and `dualGLAuxPoly α β n` for `x ≠ y` (Section 3.2 display identity). -/
theorem closedForm_prefactor_mul_jacobiCDKernel {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (hn : n ≠ 0 ∨ α + β + 1 ≠ 0) {x y : ℝ} (hxy : x ≠ y) :
    closedForm_prefactor α β n * jacobiCDKernel α β n x y =
      ∑ i : Fin (n + 1), (glAuxPoly n i).eval x * (dualGLAuxPoly α β n i).eval y := by
  have hsum := christoffelDarbouxKernel_eq_sum_dual
    (q := jacobiPoly ℝ α β)
    (h := jacobiNormSq α β)
    (m := n)
    (b := glAuxPoly n)
    (fun i j ↦ dualGLAuxCoeff α β n j i)
    (fun i ↦ jacobiPoly_eq_sum_glAuxPoly α β (Nat.lt_succ_iff.mp i.isLt))
    x y
  dsimp only at hsum
  simp_rw [← dualGLAuxPoly_def] at hsum
  have hquot := christoffelDarbouxKernel_eq_quotient
    (jacobiInner_add_left hα hβ)
    (jacobiInner_smul_left α β)
    (jacobiInner_comm α β)
    (jacobiInner_mul_X_left α β)
    (q := jacobiPoly ℝ α β)
    (h := jacobiNormSq α β)
    (m := n)
    (fun k _ ↦ natDegree_jacobiPoly_of_gt_neg_one hα hβ k)
    (fun i j _ _ ↦ jacobiInner_ortho_jacobiPoly hα hβ i j)
    (fun k _ ↦ jacobiNormSq_pos hα hβ k)
    hxy
  rw [← hsum, hquot, jacobiCDKernel_def, leadingCoeff_jacobiPoly_ratio hα hβ n hn]

/-- Closed-form expression for the dual polynomials $dG_j^n(t; \alpha, \beta)$ for
$j = k + 1 \in \{1, \ldots, n\}$ at $t \ne \tau_k$
(Theorem 3.5). -/
theorem eval_dualGLAuxPoly_succ_closedForm {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} (hn : 0 < n) (k : Fin n) {t : ℝ} (ht : t ≠ tauNode n k) :
    (dualGLAuxPoly α β n k.succ).eval t =
      glWeight n k * closedForm_prefactor α β n *
        ((jacobiDerivNodeCoeff α β n (n + 1) k * (jacobiPoly ℝ α β n).eval t -
          jacobiDerivNodeCoeff α β n n k * (jacobiPoly ℝ α β (n + 1)).eval t -
          jacobiCDKernel α β n (tauNode n k) t) / (tauNode n k - t)) := by
  let x₀ : ℝ := tauNode n k
  have hx₀t : x₀ ≠ t := ht.symm
  have hsub : x₀ - t ≠ 0 := sub_ne_zero.mpr hx₀t
  let N : ℝ → ℝ := fun x ↦
    (jacobiPoly ℝ α β (n + 1)).eval x * (jacobiPoly ℝ α β n).eval t -
      (jacobiPoly ℝ α β n).eval x * (jacobiPoly ℝ α β (n + 1)).eval t
  let N' : ℝ :=
    jacobiDerivNodeCoeff α β n (n + 1) k * (jacobiPoly ℝ α β n).eval t -
      jacobiDerivNodeCoeff α β n n k * (jacobiPoly ℝ α β (n + 1)).eval t
  have hN : HasDerivAt N N' x₀ := by
    have hd1 : HasDerivAt (fun x ↦ (jacobiPoly ℝ α β (n + 1)).eval x)
        (jacobiDerivNodeCoeff α β n (n + 1) k) x₀ := by
      simpa [x₀, derivative_jacobiPoly_eval_tauNode_eq_coeff] using
        (jacobiPoly ℝ α β (n + 1)).hasDerivAt x₀
    have hd2 : HasDerivAt (fun x ↦ (jacobiPoly ℝ α β n).eval x)
        (jacobiDerivNodeCoeff α β n n k) x₀ := by
      simpa [x₀, derivative_jacobiPoly_eval_tauNode_eq_coeff] using
        (jacobiPoly ℝ α β n).hasDerivAt x₀
    exact (hd1.mul_const _).sub (hd2.mul_const _)
  have hD : HasDerivAt (fun x ↦ x - t) 1 x₀ := (hasDerivAt_id x₀).sub_const t
  have hQ : HasDerivAt (fun x ↦ N x / (x - t))
      ((N' * (x₀ - t) - N x₀ * 1) / (x₀ - t) ^ 2) x₀ :=
    hN.div hD hsub
  have hL : HasDerivAt (fun x ↦ closedForm_prefactor α β n * jacobiCDKernel α β n x t)
      (closedForm_prefactor α β n *
        ((N' - jacobiCDKernel α β n x₀ t) / (x₀ - t))) x₀ := by
    have hq_eq : (N' * (x₀ - t) - N x₀ * 1) / (x₀ - t) ^ 2 =
        (N' - jacobiCDKernel α β n x₀ t) / (x₀ - t) := by
      dsimp [N, jacobiCDKernel]
      field_simp [hsub]
    rw [hq_eq] at hQ
    simpa [jacobiCDKernel_def, N] using hQ.const_mul (closedForm_prefactor α β n)
  have hR : HasDerivAt
      (fun x ↦ ∑ i : Fin (n + 1), (glAuxPoly n i).eval x * (dualGLAuxPoly α β n i).eval t)
      ((glWeight n k)⁻¹ * (dualGLAuxPoly α β n k.succ).eval t) x₀ := by
    have hsum_deriv : HasDerivAt
        (fun x ↦ ∑ i : Fin (n + 1), (glAuxPoly n i).eval x * (dualGLAuxPoly α β n i).eval t)
        (∑ i : Fin (n + 1),
          (glAuxPoly n i).derivative.eval x₀ * (dualGLAuxPoly α β n i).eval t) x₀ := by
      have hs := HasDerivAt.sum (u := univ) fun i (_ : i ∈ univ) ↦
        ((glAuxPoly n i).hasDerivAt x₀).mul_const ((dualGLAuxPoly α β n i).eval t)
      convert hs using 1
      ext x
      simp
    have hsum_val :
        (∑ i : Fin (n + 1),
          (glAuxPoly n i).derivative.eval x₀ * (dualGLAuxPoly α β n i).eval t) =
        (glWeight n k)⁻¹ * (dualGLAuxPoly α β n k.succ).eval t := by
      rw [Fin.sum_univ_succ]
      simp only [glAuxPoly_zero, derivative_C, eval_zero, zero_mul, zero_add]
      have hterm : ∀ j ∈ (univ : Finset (Fin n)),
          (glAuxPoly n j.succ).derivative.eval x₀ * (dualGLAuxPoly α β n j.succ).eval t =
            if j = k then (glWeight n k)⁻¹ * (dualGLAuxPoly α β n k.succ).eval t else 0 := by
        intro j _
        rw [derivative_glAuxPoly_succ_eq_inv_glWeight_mul_lagrange hn j, eval_mul, eval_C]
        by_cases hjk : j = k
        · subst hjk
          simp [x₀]
        · simp [x₀, eval_lagrangeNodePoly_of_ne n hjk, hjk]
      rw [sum_congr rfl hterm, sum_ite_eq' univ k]
      simp
    rwa [hsum_val] at hsum_deriv
  have hev : (fun x ↦ closedForm_prefactor α β n * jacobiCDKernel α β n x t) =ᶠ[nhds x₀]
      (fun x ↦ ∑ i : Fin (n + 1), (glAuxPoly n i).eval x * (dualGLAuxPoly α β n i).eval t) := by
    refine Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hx₀t) fun x hx ↦ ?_
    exact closedForm_prefactor_mul_jacobiCDKernel hα hβ n (Or.inl hn.ne') hx
  have huniq := (hL.congr_of_eventuallyEq hev.symm).unique hR
  have hw : glWeight n k ≠ 0 := glWeight_ne_zero n k
  calc (dualGLAuxPoly α β n k.succ).eval t
      = glWeight n k * ((glWeight n k)⁻¹ * (dualGLAuxPoly α β n k.succ).eval t) := by
          field_simp [hw]
    _ = glWeight n k * (closedForm_prefactor α β n *
          ((N' - jacobiCDKernel α β n x₀ t) / (x₀ - t))) := by rw [← huniq]
    _ = glWeight n k * closedForm_prefactor α β n *
          ((jacobiDerivNodeCoeff α β n (n + 1) k * (jacobiPoly ℝ α β n).eval t -
            jacobiDerivNodeCoeff α β n n k * (jacobiPoly ℝ α β (n + 1)).eval t -
            jacobiCDKernel α β n (tauNode n k) t) / (tauNode n k - t)) := by
          dsimp [N', x₀]
          ring

/-- Legendre specialization $K_n^{(0,0)}(\tau_k, t) = \frac{P_{n+1}(\tau_k) P_n(t)}
{\tau_k - t}$ at any Gauss--Legendre node $\tau_k$ (Section 3.2 display identity). -/
theorem jacobiCDKernel_zero_zero_tauNode {n : ℕ} (hn : 0 < n) (k : Fin n)
    {t : ℝ} (ht : t ≠ tauNode n k) :
    jacobiCDKernel 0 0 n (tauNode n k) t =
      (jacobiPoly ℝ 0 0 (n + 1)).eval (tauNode n k) * (jacobiPoly ℝ 0 0 n).eval t /
        (tauNode n k - t) := by
  have _ := hn
  have _ := ht
  rw [jacobiCDKernel_def, eval_tauNode, zero_mul, sub_zero]

end DualGLAuxPolynomials

section DualGLPolynomials

/-- Expansion of the Jacobi polynomial $P_k^{(\alpha,\beta)}$ (`k ≤ n`) in the Gauss--Legendre
basis `glPoly n` with coefficients `dualGLCoeff α β n j k`. -/
theorem jacobiPoly_eq_sum_glPoly (α β : ℝ) {n k : ℕ} (hk : k ≤ n) :
    jacobiPoly ℝ α β k =
      ∑ j : Fin (n + 1), C (dualGLCoeff α β n j ⟨k, Nat.lt_succ_of_le hk⟩) * glPoly n j := by
  have hdeg : (jacobiPoly ℝ α β k).degree ≤ (n : WithBot ℕ) :=
    (degree_jacobiPoly_le ℝ α β k).trans (WithBot.coe_le_coe.mpr hk)
  rw [poly_eq_sum_glPoly n hdeg]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [dualGLCoeff_def, eval_neg_one_jacobiPoly_eq_pochhammer]
  congr 2
  have hsum :
      (∑ ℓ ∈ filter (fun m : Fin n ↦ (m : ℕ) < (j : ℕ)) univ,
        (jacobiPoly ℝ α β k).derivative.eval (tauNode n ℓ) * glWeight n ℓ) =
      (((k : ℝ) + α + β + 1) / 2) *
        ∑ ℓ ∈ filter (fun m : Fin n ↦ (m : ℕ) < (j : ℕ)) univ,
          glWeight n ℓ * (shiftedJacobi (α + 1) (β + 1) k).eval (tauNode n ℓ) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun ℓ _ ↦ ?_
    rw [derivative_jacobiPoly_eq_shifted, eval_mul, eval_C]
    ring
  rw [hsum]

/-- Dual basis theorem for the Gauss--Legendre basis `glPoly n` and `dualGLPoly α β n`
with respect to `jacobiInner α β` on `Polynomial.degreeLE ℝ n`
(Theorem 3.6). -/
theorem isDualBasisOn_dualGLPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    IsDualBasisOn (Polynomial.degreeLE ℝ n) (jacobiInner α β)
      (glPoly n) (dualGLPoly α β n) := by
  have h := isDualBasisOn_jacobiPoly_coeff hα hβ n
    (linearIndependent_glPoly n)
    (span_glPoly_eq_degreeLE n)
    (fun i j ↦ dualGLCoeff α β n j i)
    (fun i ↦ jacobiPoly_eq_sum_glPoly α β (Nat.lt_succ_iff.mp i.isLt))
  have hd :
      (fun j : Fin (n + 1) ↦
        ∑ i : Fin (n + 1), C ((jacobiNormSq α β (i : ℕ))⁻¹ * dualGLCoeff α β n j i) *
          jacobiPoly ℝ α β (i : ℕ)) = dualGLPoly α β n :=
    funext fun j ↦ (dualGLPoly_def α β n j).symm
  rwa [hd] at h

/-- Biorthogonality
$\langle F_i^n, dF_j^n(\cdot; \alpha, \beta) \rangle_{\alpha,\beta} = \delta_{ij}$
(Theorem 3.6). -/
theorem jacobiInner_glPoly_dualGLPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (i j : Fin (n + 1)) :
    jacobiInner α β (glPoly n i) (dualGLPoly α β n j) = if i = j then 1 else 0 :=
  ((isDualBasisOn_iff _ _ _ _).mp (isDualBasisOn_dualGLPoly hα hβ n)).2.2.2.2 i j

/-- Coefficient recurrence $a_{k+1,i}^{(\alpha,\beta)} = a_{k,i}^{(\alpha,\beta)} +
c_{k+1,i}^{(\alpha,\beta)}$ for `k : Fin n` (proof of Theorem 3.7). -/
theorem dualGLCoeff_succ_eq_add_dualGLAuxCoeff (α β : ℝ) (n : ℕ) (k : Fin n)
    (i : Fin (n + 1)) :
    dualGLCoeff α β n k.succ i =
      dualGLCoeff α β n k.castSucc i + dualGLAuxCoeff α β n k.succ i := by
  rw [dualGLCoeff_def, dualGLCoeff_def, dualGLAuxCoeff_succ]
  have hfilt : filter (fun ℓ : Fin n ↦ (ℓ : ℕ) < (k.succ : ℕ)) univ =
      insert k (filter (fun ℓ : Fin n ↦ (ℓ : ℕ) < (k.castSucc : ℕ)) univ) := by
    ext ℓ
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.val_succ, Fin.val_castSucc]
    constructor
    · intro hlt
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
      · exact Or.inr hlt'
      · exact Or.inl (Fin.ext heq)
    · rintro (h | hlt)
      · exact h ▸ Nat.lt_succ_self (ℓ : ℕ)
      · exact Nat.lt_succ_of_lt hlt
  have hk_not_mem : k ∉ filter (fun ℓ : Fin n ↦ (ℓ : ℕ) < (k.castSucc : ℕ)) univ := by
    simp
  rw [hfilt, Finset.sum_insert hk_not_mem]
  ring

/-- Recurrence relation $dF_{k+1}^n(t; \alpha, \beta) = dF_k^n(t; \alpha, \beta) +
dG_{k+1}^n(t; \alpha, \beta)$ for `k : Fin n` (Theorem 3.7). -/
theorem dualGLPoly_succ_eq_add_dualGLAuxPoly (α β : ℝ) (n : ℕ) (k : Fin n) :
    dualGLPoly α β n k.succ =
      dualGLPoly α β n k.castSucc + dualGLAuxPoly α β n k.succ := by
  simp only [dualGLPoly_def, dualGLAuxPoly_def, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [dualGLCoeff_succ_eq_add_dualGLAuxCoeff, mul_add, map_add, add_mul]

end DualGLPolynomials

end Papers.arxiv_2606_11355
