module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandela B. Quashie, J. W. Burby, Andrew J.
   Christlieb, Qi Tang, "A Structure-Preserving Decorated Particle Method for the Vlasov-Poisson
   System", arXiv:2605.21794, https://arxiv.org/abs/2605.21794v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21794.PeriodicCG
public import Papers.arxiv_2605_21794.PeriodicPoisson1D
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Periodic Monopole CG Convergence via Céa's Lemma and Aubin–Nitsche Duality

This module formalizes under standard Lean axioms the $L^2((0, L))$ norm infrastructure and the
monopole error analysis from Section 6 of `arXiv:2605.21794v1` (`numerical-analysis.tex`) for
arbitrary polynomial degree $k \ge 1$ and arbitrary periodic meshes:

- **$L^2((0, L))$ norm and inequalities**: Cauchy–Schwarz (`abs_integral_mul_le_l2`), Minkowski
  triangle inequality (`l2NormOnZeroL_add_le`, `l2NormOnZeroL_sub_le`), and finite-sum triangle
  inequality (`l2NormOnZeroL_sum_le`).
- **Monopole error estimates**: Galerkin orthogonality (`monopole_galerkin_orthogonality`), $H^1$
  Céa bound (`monopole_cea_h1`, `monopole_h1_error_le`) giving
  $\|\varphi_M' - (\varphi_h^M)'\|_{L^2(0, L)} \le h^{1/2} |\psi^{\ast}|$, and Aubin–Nitsche
  $L^2$ duality gain (`monopole_l2_error_le`) giving
  $\|\varphi_M - \varphi_h^M\|_{L^2(0, L)} \le \sqrt{2}\, h^{3/2} |\psi^{\ast}|$ for every
  $k \ge 1$.

(Dipole $P_1$/general-$k$ error bounds, combined single-source/multi-particle $L^2$ convergence,
and arbitrary-degree best-approximation sharpness live in `DipoleConvergence.lean` and
`GalerkinSharpness.lean`.)

## Main declarations

- `Papers.arxiv_2605_21794.l2NormOnZeroL`: exact $L^2((0, L))$ norm
  $\sqrt{\int_0^L |g(q)|^2\,dq}$.
- `Papers.arxiv_2605_21794.monopole_galerkin_orthogonality`,
  `Papers.arxiv_2605_21794.monopole_cea_h1`: Galerkin orthogonality and Céa optimality in the
  $\dot{H}^1$ seminorm for $\varphi_M$.
- `Papers.arxiv_2605_21794.monopole_h1_error_le`,
  `Papers.arxiv_2605_21794.monopole_l2_error_le`: $O(h^{1/2})$ $H^1$ and $O(h^{3/2})$ $L^2$
  monopole convergence bounds for any $k \ge 1$.

## Source correspondence

- `numerical-analysis.tex`, Section 6:
  Céa $H^1$ estimate and Aubin–Nitsche duality bound `\label{eq:proof-monopole}` — formalized via
  `monopole_h1_error_le` and `monopole_l2_error_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_21794

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Polynomial Topology

/-! ### Exact $L^2(0, L)$ norm and Cauchy–Schwarz / Minkowski helpers -/

/-- Exact $L^2((0, L))$ norm $\|g\|_{L^2(0, L)} = \sqrt{\int_0^L g(q)^2\,dq}$. -/
noncomputable def l2NormOnZeroL (L : ℝ) (g : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ q in (0 : ℝ)..L, (g q) ^ 2)

theorem l2NormOnZeroL_def (L : ℝ) (g : ℝ → ℝ) :
    l2NormOnZeroL L g = Real.sqrt (∫ q in (0 : ℝ)..L, (g q) ^ 2) := by
  simp [l2NormOnZeroL]

theorem l2NormOnZeroL_nonneg (L : ℝ) (g : ℝ → ℝ) : 0 ≤ l2NormOnZeroL L g :=
  Real.sqrt_nonneg _

theorem l2NormOnZeroL_sq {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ) :
    (l2NormOnZeroL L g) ^ 2 = ∫ q in (0 : ℝ)..L, (g q) ^ 2 := by
  rw [l2NormOnZeroL_def]
  exact Real.sq_sqrt (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _)

/-- Interval Cauchy–Schwarz inequality:
$\left|\int_a^b f(q)\,g(q)\,dq\right| \le \sqrt{\int_a^b f(q)^2\,dq}\,\sqrt{\int_a^b g(q)^2\,dq}$
for $a \le b$. -/
theorem abs_integral_mul_le_l2 {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun q ↦ (f q) ^ 2) volume a b)
    (hg : IntervalIntegrable (fun q ↦ (g q) ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun q ↦ f q * g q) volume a b) :
    |∫ q in a..b, f q * g q| ≤
      Real.sqrt (∫ q in a..b, (f q) ^ 2) * Real.sqrt (∫ q in a..b, (g q) ^ 2) := by
  set A : ℝ := ∫ q in a..b, (f q) ^ 2
  set B : ℝ := ∫ q in a..b, (g q) ^ 2
  set C : ℝ := ∫ q in a..b, f q * g q
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hC_sq : C ^ 2 ≤ A * B := by
    by_cases hB0 : B = 0
    · have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * C * t := by
        intro t
        have hnonneg : 0 ≤ ∫ q in a..b, (t * f q + g q) ^ 2 :=
          intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
        have hexp : (fun q ↦ (t * f q + g q) ^ 2) =
            fun q ↦ (t ^ 2 * (f q) ^ 2 + (2 * t) * (f q * g q)) + (g q) ^ 2 := by
          ext q; ring
        rw [hexp, intervalIntegral.integral_add ((hf.const_mul _).add (hfg.const_mul _)) hg,
          intervalIntegral.integral_add (hf.const_mul _) (hfg.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnonneg
        have hB' : (∫ q in a..b, (g q) ^ 2) = 0 := hB0
        rw [hB', add_zero] at hnonneg
        linarith
      by_cases hC0 : C = 0
      · simp [hC0, hB0]
      · exfalso
        have hposC2 : 0 < C ^ 2 := sq_pos_of_ne_zero hC0
        have hAp : 0 < A + 1 := by linarith
        have hval := hquad (-(C / (A + 1)))
        have hcalc : A * (-(C / (A + 1))) ^ 2 + 2 * C * (-(C / (A + 1))) =
            -((A + 2) * C ^ 2) / (A + 1) ^ 2 := by
          field_simp [hAp.ne']; ring
        rw [hcalc] at hval
        have hnum : 0 < (A + 2) * C ^ 2 := mul_pos (by linarith) hposC2
        have hneg : -((A + 2) * C ^ 2) / (A + 1) ^ 2 < 0 :=
          div_neg_of_neg_of_pos (neg_neg_of_pos hnum) (sq_pos_of_pos hAp)
        linarith
    · have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have hnonneg : 0 ≤ ∫ q in a..b, (B * f q - C * g q) ^ 2 :=
        intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
      have hexp : (fun q ↦ (B * f q - C * g q) ^ 2) =
          fun q ↦ (B ^ 2 * (f q) ^ 2 - (2 * B * C) * (f q * g q)) + C ^ 2 * (g q) ^ 2 := by
        ext q; ring
      rw [hexp, intervalIntegral.integral_add ((hf.const_mul _).sub (hfg.const_mul _))
        (hg.const_mul _), intervalIntegral.integral_sub (hf.const_mul _) (hfg.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hnonneg
      have hfac : (B ^ 2 * A - 2 * B * C * C) + C ^ 2 * B = B * (A * B - C ^ 2) := by ring
      rw [hfac] at hnonneg
      have hAB := nonneg_of_mul_nonneg_right hnonneg hB_pos
      linarith
  rw [← Real.sqrt_mul hA]
  exact (Real.le_sqrt (abs_nonneg _) (mul_nonneg hA hB)).mpr (by simpa [sq_abs] using hC_sq)

/-- Interval Minkowski triangle inequality for $L^2(a, b)$. -/
theorem sqrt_integral_add_sq_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun q ↦ (f q) ^ 2) volume a b)
    (hg : IntervalIntegrable (fun q ↦ (g q) ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun q ↦ f q * g q) volume a b) :
    Real.sqrt (∫ q in a..b, (f q + g q) ^ 2) ≤
      Real.sqrt (∫ q in a..b, (f q) ^ 2) + Real.sqrt (∫ q in a..b, (g q) ^ 2) := by
  have hA : 0 ≤ ∫ q in a..b, (f q) ^ 2 := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hB : 0 ≤ ∫ q in a..b, (g q) ^ 2 := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hcs := abs_integral_mul_le_l2 hab hf hg hfg
  have hcs_le : (∫ q in a..b, f q * g q) ≤
      Real.sqrt (∫ q in a..b, (f q) ^ 2) * Real.sqrt (∫ q in a..b, (g q) ^ 2) :=
    (le_abs_self _).trans hcs
  have hexp : (fun q ↦ (f q + g q) ^ 2) =
      fun q ↦ ((f q) ^ 2 + 2 * (f q * g q)) + (g q) ^ 2 := by ext q; ring
  have hsq : (∫ q in a..b, (f q + g q) ^ 2) ≤
      (Real.sqrt (∫ q in a..b, (f q) ^ 2) + Real.sqrt (∫ q in a..b, (g q) ^ 2)) ^ 2 := by
    rw [hexp, intervalIntegral.integral_add (hf.add (hfg.const_mul 2)) hg,
      intervalIntegral.integral_add hf (hfg.const_mul 2), intervalIntegral.integral_const_mul,
      add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

theorem l2NormOnZeroL_add_le {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun q ↦ (f q) ^ 2) volume 0 L)
    (hg : IntervalIntegrable (fun q ↦ (g q) ^ 2) volume 0 L)
    (hfg : IntervalIntegrable (fun q ↦ f q * g q) volume 0 L) :
    l2NormOnZeroL L (f + g) ≤ l2NormOnZeroL L f + l2NormOnZeroL L g :=
  sqrt_integral_add_sq_le hL.le hf hg hfg

theorem l2NormOnZeroL_sub_le {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun q ↦ (f q) ^ 2) volume 0 L)
    (hg : IntervalIntegrable (fun q ↦ (g q) ^ 2) volume 0 L)
    (hfg : IntervalIntegrable (fun q ↦ f q * g q) volume 0 L) :
    l2NormOnZeroL L (f - g) ≤ l2NormOnZeroL L f + l2NormOnZeroL L g := by
  have hsub : f - g = f + (-g) := sub_eq_add_neg f g
  rw [hsub]
  have hng : (fun q ↦ ((-g) q) ^ 2) = fun q ↦ (g q) ^ 2 := by ext q; simp
  have hfng : (fun q ↦ f q * (-g) q) = fun q ↦ -(f q * g q) := by ext q; simp
  have h1 := l2NormOnZeroL_add_le hL hf (hng ▸ hg) (hfng ▸ hfg.neg)
  simpa [l2NormOnZeroL, hng] using h1

theorem l2NormOnZeroL_sum_le {L : ℝ} (hL : 0 < L) {n : ℕ} (f : Fin n → ℝ → ℝ)
    (hf_sq : ∀ a, IntervalIntegrable (fun q ↦ (f a q) ^ 2) volume 0 L)
    (hf_prod : ∀ a b, IntervalIntegrable (fun q ↦ f a q * f b q) volume 0 L) :
    l2NormOnZeroL L (∑ a : Fin n, f a) ≤ ∑ a : Fin n, l2NormOnZeroL L (f a) := by
  induction n with
  | zero => simp [l2NormOnZeroL]
  | succ n ih =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      set S : ℝ → ℝ := ∑ a : Fin n, f a.castSucc
      have hS_sq : IntervalIntegrable (fun q ↦ (S q) ^ 2) volume 0 L := by
        have hsum_fn : ∀ (k : ℕ) (g : Fin k → ℝ → ℝ),
            (∀ a, IntervalIntegrable (g a) volume 0 L) →
            IntervalIntegrable (fun q ↦ ∑ a : Fin k, g a q) volume 0 L := by
          intro k g hg_i
          induction k with
          | zero => simp
          | succ k ihk =>
              have hsplit : (fun q ↦ ∑ a : Fin (k + 1), g a q) =
                  fun q ↦ (∑ a : Fin k, g a.castSucc q) + g (Fin.last k) q := by
                ext q; exact Fin.sum_univ_castSucc (fun a ↦ g a q)
              rw [hsplit]
              exact (ihk (fun a ↦ g a.castSucc) (fun a ↦ hg_i a.castSucc)).add
                (hg_i (Fin.last k))
        have hEq : (fun q ↦ (S q) ^ 2) = fun q ↦ ∑ a : Fin n, ∑ b : Fin n,
            f a.castSucc q * f b.castSucc q := by
          ext q
          simp only [S, Finset.sum_apply, sq, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_comm
        rw [hEq]
        exact hsum_fn n (fun a q ↦ ∑ b : Fin n, f a.castSucc q * f b.castSucc q) fun a ↦
          hsum_fn n (fun b q ↦ f a.castSucc q * f b.castSucc q) fun b ↦
            hf_prod a.castSucc b.castSucc
      have hS_prod : IntervalIntegrable (fun q ↦ S q * f (Fin.last n) q) volume 0 L := by
        have hEq : (fun q ↦ S q * f (Fin.last n) q) =
            fun q ↦ ∑ a : Fin n, f a.castSucc q * f (Fin.last n) q := by
          ext q; simp [S, Finset.sum_apply, Finset.sum_mul]
        rw [hEq]
        clear hEq hS_sq
        induction n with
        | zero => simp
        | succ m ihm =>
            have hsplit : (fun q ↦ ∑ a : Fin (m + 1), f a.castSucc q * f (Fin.last (m + 1)) q) =
                fun q ↦ (∑ a : Fin m, f a.castSucc.castSucc q * f (Fin.last (m + 1)) q) +
                  f (Fin.last m).castSucc q * f (Fin.last (m + 1)) q := by
              ext q; exact Fin.sum_univ_castSucc (fun a ↦ f a.castSucc q * f (Fin.last (m + 1)) q)
            rw [hsplit]
            have hprev := (ih (fun a ↦ f a.castSucc) (fun a ↦ hf_sq a.castSucc)
              (fun a b ↦ hf_prod a.castSucc b.castSucc))
            clear hprev ihm
            have : ∀ (k : ℕ) (g : Fin k → ℝ → ℝ),
                (∀ a, IntervalIntegrable (g a) volume 0 L) →
                IntervalIntegrable (fun q ↦ ∑ a : Fin k, g a q) volume 0 L := by
              intro k g hg_i
              induction k with
              | zero => simp
              | succ k ihk =>
                  have hsp : (fun q ↦ ∑ a : Fin (k + 1), g a q) =
                      fun q ↦ (∑ a : Fin k, g a.castSucc q) + g (Fin.last k) q := by
                    ext q; exact Fin.sum_univ_castSucc (fun a ↦ g a q)
                  rw [hsp]
                  exact (ihk (fun a ↦ g a.castSucc) (fun a ↦ hg_i a.castSucc)).add
                    (hg_i (Fin.last k))
            exact (this m (fun a q ↦ f a.castSucc.castSucc q * f (Fin.last (m + 1)) q)
              fun a ↦ hf_prod _ _).add (hf_prod _ _)
      have htri := l2NormOnZeroL_add_le hL hS_sq (hf_sq (Fin.last n)) hS_prod
      have hih := ih (fun a ↦ f a.castSucc) (fun a ↦ hf_sq a.castSucc)
        (fun a b ↦ hf_prod a.castSucc b.castSucc)
      linarith [htri, hih]

theorem l2NormOnZeroL_abs_mul {L : ℝ} (c : ℝ) (g : ℝ → ℝ) :
    l2NormOnZeroL L (fun q ↦ c * g q) = |c| * l2NormOnZeroL L g := by
  rw [l2NormOnZeroL_def, l2NormOnZeroL_def]
  have hfun : (fun q ↦ (c * g q) ^ 2) = fun q ↦ c ^ 2 * (g q) ^ 2 := by ext q; ring
  rw [hfun, intervalIntegral.integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-! ### Monopole regularity, $P_1$ nodal interpolation, $H^1$ Céa bound, and $L^2$ duality -/

theorem intervalIntegrable_deriv_monopolePotential {L : ℝ} (hL : 0 < L) (Q ψStar a b : ℝ) :
    IntervalIntegrable (deriv (monopolePotential L Q ψStar)) volume a b := by
  have h0L : IntervalIntegrable (deriv (monopolePotential L Q ψStar)) volume 0 L := by
    have hshift := (periodic_dipolePotential L Q ψStar).intervalIntegrable₀ hL.ne'
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mpr
        ((memLp_dipolePotential hL Q ψStar 1).integrable le_rfl))
    have h0L_dp := hshift 0 L
    refine h0L_dp.congr_ae ?_
    have hae : ∀ᵐ q ∂volume, ∀ m : ℤ, q ≠ Q + m * L :=
      ae_all_iff.mpr fun m ↦ by simp [ae_iff]
    refine ae_restrict_of_ae (hae.mono fun q hq ↦ (deriv_monopolePotential hL hq).symm)
  exact (periodic_monopolePotential L Q ψStar).deriv.intervalIntegrable₀ hL.ne' h0L a b

theorem intervalIntegrable_sq_deriv_monopolePotential {L : ℝ} (hL : 0 < L)
    (Q ψStar a b : ℝ) :
    IntervalIntegrable (fun q ↦ (deriv (monopolePotential L Q ψStar) q) ^ 2) volume a b := by
  have hper : Function.Periodic (fun q ↦ (deriv (monopolePotential L Q ψStar) q) ^ 2) L :=
    fun q ↦ by simp [(periodic_monopolePotential L Q ψStar).deriv q]
  refine hper.intervalIntegrable₀ hL.ne' ?_ a b
  have hdp2 : IntervalIntegrable (fun q ↦ (dipolePotential L Q ψStar q) ^ 2) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
    exact (memLp_two_iff_integrable_sq
      (measurable_dipolePotential L Q ψStar).aestronglyMeasurable).mp
      (memLp_two_dipolePotential hL Q ψStar)
  refine hdp2.congr_ae ?_
  have hae : ∀ᵐ q ∂volume, ∀ m : ℤ, q ≠ Q + m * L :=
    ae_all_iff.mpr fun m ↦ by simp [ae_iff]
  refine ae_restrict_of_ae (hae.mono fun q hq ↦ ?_)
  dsimp only
  rw [deriv_monopolePotential hL hq]

theorem memLp_two_deriv_monopolePotential {L : ℝ} (hL : 0 < L) (Q ψStar : ℝ) :
    MemLp (deriv (monopolePotential L Q ψStar)) 2 (volume.restrict (Ioc 0 L)) := by
  refine (memLp_two_dipolePotential hL Q ψStar).ae_eq ?_
  have hae : ∀ᵐ q ∂volume, ∀ m : ℤ, q ≠ Q + m * L :=
    ae_all_iff.mpr fun m ↦ by simp [ae_iff]
  refine ae_restrict_of_ae (hae.mono fun q hq ↦ (deriv_monopolePotential hL hq).symm)

theorem intervalIntegrable_deriv_monopolePotential_mul {L : ℝ} (hL : 0 < L) (Q ψStar : ℝ)
    {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioc 0 L))) :
    IntervalIntegrable (fun q ↦ deriv (monopolePotential L Q ψStar) q * g q) volume 0 L := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
  exact (memLp_two_deriv_monopolePotential hL Q ψStar).integrable_mul hg

/-- Piecewise-$C^1$ weak identity for `monopolePotential` against any $v \in
\mathrm{periodicLagrangeSpace}\ M\ k$. -/
theorem integral_deriv_monopolePotential_mul_periodicLagrange {L : ℝ} {N : ℕ}
    (M : PeriodicMesh L N) (k : ℕ) (Q ψStar : ℝ) {v : ℝ → ℝ}
    (hv : v ∈ periodicLagrangeSpace M k) :
    (∫ q in (0 : ℝ)..L, deriv (monopolePotential L Q ψStar) q * deriv v q) =
      ψStar * v Q - (ψStar / L) * (∫ q in (0 : ℝ)..L, v q) :=
  integral_deriv_monopolePotential_mul_eq_of_le M.pos_L
    (mem_periodicLagrangeSpace_iff.mp hv).1
    (mem_periodicLagrangeSpace_iff.mp hv).2.1
    (intervalIntegrable_deriv_of_mem_periodicLagrangeSpace M k hv 0 L)
    (fun a b _ _ _ ↦ (integral_deriv_eq_sub_of_mem_periodicLagrangeSpace M k hv a b).symm)

/-- Galerkin orthogonality for the monopole approximation on $V_h^{(k)}$:
$\int_0^L (\varphi_M - \varphi_h^M)'(q)\,v_h'(q)\,dq = 0$ for all $v_h \in V_h^{(k)}$. -/
theorem monopole_galerkin_orthogonality {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    (Q ψStar : ℝ) {v_h : ℝ → ℝ} (hv_h : v_h ∈ periodicCGSpace M k) :
    (∫ q in (0 : ℝ)..L,
      (deriv (monopolePotential L Q ψStar) q - deriv (cgMonopoleApprox M k Q ψStar) q) *
        deriv v_h q) = 0 := by
  have hv_lag := (mem_periodicCGSpace_iff.mp hv_h).1
  have hv_mean := (mem_periodicCGSpace_iff.mp hv_h).2
  have hcg_lag := (mem_periodicCGSpace_iff.mp (cgMonopoleApprox_mem M k Q ψStar)).1
  have hint₁ : IntervalIntegrable
      (fun q ↦ deriv (monopolePotential L Q ψStar) q * deriv v_h q) volume 0 L :=
    intervalIntegrable_deriv_monopolePotential_mul M.pos_L Q ψStar
      (memLp_two_deriv_of_mem_periodicLagrangeSpace M k hv_lag)
  have hint₂ : IntervalIntegrable
      (fun q ↦ deriv (cgMonopoleApprox M k Q ψStar) q * deriv v_h q) volume 0 L :=
    intervalIntegrable_deriv_mul_deriv_of_mem_periodicLagrangeSpace M k hcg_lag hv_lag 0 L
  have hsub : (fun q ↦
      (deriv (monopolePotential L Q ψStar) q - deriv (cgMonopoleApprox M k Q ψStar) q) *
        deriv v_h q) =
      fun q ↦ deriv (monopolePotential L Q ψStar) q * deriv v_h q -
        deriv (cgMonopoleApprox M k Q ψStar) q * deriv v_h q := by
    ext q; ring
  rw [hsub, intervalIntegral.integral_sub hint₁ hint₂,
    integral_deriv_monopolePotential_mul_periodicLagrange M k Q ψStar hv_lag, hv_mean, mul_zero,
    sub_zero, cgMonopoleApprox_variational M k Q ψStar hv_h, sub_self]

/-- **Céa's lemma** for the monopole Galerkin approximation on $V_h^{(k)}$:
for every $v_h \in V_h^{(k)}$,
$\int_0^L (\varphi_M' - (\varphi_h^M)')^2\,dq \le \int_0^L (\varphi_M' - v_h')^2\,dq$. -/
theorem monopole_cea_h1 {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) (Q ψStar : ℝ)
    {v_h : ℝ → ℝ} (hv_h : v_h ∈ periodicCGSpace M k) :
    (∫ q in (0 : ℝ)..L,
      (deriv (monopolePotential L Q ψStar) q - deriv (cgMonopoleApprox M k Q ψStar) q) ^ 2) ≤
      ∫ q in (0 : ℝ)..L,
        (deriv (monopolePotential L Q ψStar) q - deriv v_h q) ^ 2 := by
  let e := fun q ↦ deriv (monopolePotential L Q ψStar) q - deriv (cgMonopoleApprox M k Q ψStar) q
  let w := fun q ↦ deriv (cgMonopoleApprox M k Q ψStar) q - deriv v_h q
  have hv_lag := (mem_periodicCGSpace_iff.mp hv_h).1
  have hcg_lag := (mem_periodicCGSpace_iff.mp (cgMonopoleApprox_mem M k Q ψStar)).1
  have hw_mem : cgMonopoleApprox M k Q ψStar - v_h ∈ periodicCGSpace M k :=
    Submodule.sub_mem _ (cgMonopoleApprox_mem M k Q ψStar) hv_h
  have hw_lag := (mem_periodicCGSpace_iff.mp hw_mem).1
  have hdw_ae : deriv (cgMonopoleApprox M k Q ψStar - v_h) =ᵐ[volume] w := by
    have hnot_lat : ∀ᵐ q ∂volume, ∀ m : ℤ, q ≠ m * L :=
      ae_all_iff.mpr fun m ↦ by simp [ae_iff]
    have hnot_node : ∀ᵐ q ∂volume, ∀ m : ℤ, ¬ M.IsMeshNode (q - m * L) := by
      have h0L : ∀ᵐ q ∂volume, ¬ M.IsMeshNode q := by
        have hfin : ({q : ℝ | M.IsMeshNode q}).Finite := by
          have hEq : {q : ℝ | M.IsMeshNode q} = Set.range M.nodes := by
            ext q; simp [PeriodicMesh.isMeshNode_def]
          rw [hEq]
          exact Set.finite_range M.nodes
        exact ae_iff.mpr (by simpa using hfin.measure_zero volume)
      exact ae_all_iff.mpr fun m ↦ (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ)
        ((m : ℝ) * L)).quasiMeasurePreserving.ae h0L
    filter_upwards [hnot_lat, hnot_node] with q hlat hnn
    let m : ℤ := ⌊q / L⌋
    have hmem : q - m * L ∈ Ico 0 L := by
      have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (q / L)) M.pos_L.le
      have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (q / L)) M.pos_L
      rw [div_mul_cancel₀ _ M.pos_L.ne'] at h1 h2
      exact ⟨by linarith, by linarith⟩
    have hd1 := differentiableAt_of_not_isMeshNode M k hcg_lag hmem (hnn m)
    have hd2 := differentiableAt_of_not_isMeshNode M k hv_lag hmem (hnn m)
    have hper1 : deriv (cgMonopoleApprox M k Q ψStar) (q - m * L) =
        deriv (cgMonopoleApprox M k Q ψStar) q :=
      (mem_periodicLagrangeSpace_iff.mp hcg_lag).2.1.deriv.sub_int_mul_eq m
    have hper2 : deriv v_h (q - m * L) = deriv v_h q :=
      (mem_periodicLagrangeSpace_iff.mp hv_lag).2.1.deriv.sub_int_mul_eq m
    have hper12 : deriv (cgMonopoleApprox M k Q ψStar - v_h) (q - m * L) =
        deriv (cgMonopoleApprox M k Q ψStar - v_h) q :=
      (mem_periodicLagrangeSpace_iff.mp hw_lag).2.1.deriv.sub_int_mul_eq m
    change deriv (cgMonopoleApprox M k Q ψStar - v_h) q =
      deriv (cgMonopoleApprox M k Q ψStar) q - deriv v_h q
    rw [← hper12, ← hper1, ← hper2]
    exact deriv_sub hd1 hd2
  have he_int : IntervalIntegrable (fun q ↦ (e q) ^ 2) volume 0 L := by
    have h1 := intervalIntegrable_sq_deriv_monopolePotential M.pos_L Q ψStar 0 L
    have h2 :
        IntervalIntegrable (fun q ↦ (deriv (cgMonopoleApprox M k Q ψStar) q) ^ 2) volume 0 L := by
      simpa [sq] using intervalIntegrable_deriv_mul_deriv_of_mem_periodicLagrangeSpace M k
        hcg_lag hcg_lag 0 L
    have h12 : IntervalIntegrable (fun q ↦
        deriv (monopolePotential L Q ψStar) q * deriv (cgMonopoleApprox M k Q ψStar) q)
        volume 0 L :=
      intervalIntegrable_deriv_monopolePotential_mul M.pos_L Q ψStar
        (memLp_two_deriv_of_mem_periodicLagrangeSpace M k hcg_lag)
    have hexp : (fun q ↦ (e q) ^ 2) = fun q ↦
        ((deriv (monopolePotential L Q ψStar) q) ^ 2 -
          2 * (deriv (monopolePotential L Q ψStar) q * deriv (cgMonopoleApprox M k Q ψStar) q)) +
          (deriv (cgMonopoleApprox M k Q ψStar) q) ^ 2 := by
      ext q; dsimp [e]; ring
    rw [hexp]
    exact (h1.sub (h12.const_mul 2)).add h2
  have hw_int : IntervalIntegrable (fun q ↦ (w q) ^ 2) volume 0 L := by
    have hsq : IntervalIntegrable (fun q ↦ (deriv (cgMonopoleApprox M k Q ψStar - v_h) q) ^ 2)
        volume 0 L := by
      simpa [sq] using intervalIntegrable_deriv_mul_deriv_of_mem_periodicLagrangeSpace M k
        hw_lag hw_lag 0 L
    exact hsq.congr_ae (ae_restrict_of_ae (hdw_ae.mono fun q hq ↦ by dsimp; rw [hq]))
  have hew_int : IntervalIntegrable (fun q ↦ e q * w q) volume 0 L := by
    have hew0 : IntervalIntegrable
        (fun q ↦ e q * deriv (cgMonopoleApprox M k Q ψStar - v_h) q) volume 0 L := by
      have h1 := intervalIntegrable_deriv_monopolePotential_mul M.pos_L Q ψStar
        (memLp_two_deriv_of_mem_periodicLagrangeSpace M k hw_lag)
      have h2 := intervalIntegrable_deriv_mul_deriv_of_mem_periodicLagrangeSpace M k
        hcg_lag hw_lag 0 L
      have hexp : (fun q ↦ e q * deriv (cgMonopoleApprox M k Q ψStar - v_h) q) =
          fun q ↦ deriv (monopolePotential L Q ψStar) q *
            deriv (cgMonopoleApprox M k Q ψStar - v_h) q -
            deriv (cgMonopoleApprox M k Q ψStar) q *
              deriv (cgMonopoleApprox M k Q ψStar - v_h) q := by
        ext q; dsimp [e]; ring
      rw [hexp]
      exact h1.sub h2
    exact hew0.congr_ae (ae_restrict_of_ae (hdw_ae.mono fun q hq ↦ by dsimp; rw [hq]))
  have h_orth : (∫ q in (0 : ℝ)..L, e q * w q) = 0 := by
    have h0 := monopole_galerkin_orthogonality M k Q ψStar hw_mem
    have hcongr : (fun q ↦ e q * w q) =ᵐ[volume.restrict (uIoc 0 L)]
        fun q ↦ e q * deriv (cgMonopoleApprox M k Q ψStar - v_h) q :=
      ae_restrict_of_ae (hdw_ae.mono fun q hq ↦ by dsimp; rw [hq])
    rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hcongr)]
    exact h0
  have hexp : (fun q ↦ (deriv (monopolePotential L Q ψStar) q - deriv v_h q) ^ 2) =
      fun q ↦ ((e q) ^ 2 + 2 * (e q * w q)) + (w q) ^ 2 := by
    ext q; dsimp [e, w]; ring
  rw [hexp, intervalIntegral.integral_add (he_int.add (hew_int.const_mul 2)) hw_int,
    intervalIntegral.integral_add he_int (hew_int.const_mul 2), intervalIntegral.integral_const_mul,
    h_orth, mul_zero, add_zero]
  have hw_nonneg : 0 ≤ ∫ q in (0 : ℝ)..L, (w q) ^ 2 :=
    intervalIntegral.integral_nonneg M.pos_L.le fun _ _ ↦ sq_nonneg _
  linarith

/-- Nodal $P_1$ interpolant error on any element $i$: unconditionally bounded by
$h_i\,|\psi^{\ast}|^2$. -/
private lemma elem_monopole_nodalInterp_h1_sq_le {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    (Q ψStar : ℝ) (i : Fin N) :
    (∫ q in M.nodes i.castSucc..M.nodes i.succ,
      (deriv (monopolePotential L Q ψStar) q -
        deriv (nodalInterpP1 M (monopolePotential L Q ψStar)) q) ^ 2) ≤
      M.elemLen i * ψStar ^ 2 := by
  let φ := monopolePotential L Q ψStar
  let Iφ := nodalInterpP1 M φ
  have hφ_per : φ L = φ 0 := by simpa [φ] using periodic_monopolePotential L Q ψStar 0
  have hIφ_mem : Iφ ∈ periodicLagrangeSpace M 1 :=
    nodalInterpP1_mem_periodicLagrangeSpace M hφ_per
  have hslope_eq : (elemPoly M 1 Iφ hIφ_mem i).derivative =
      Polynomial.C ((φ (M.nodes i.succ) - φ (M.nodes i.castSucc)) / M.elemLen i) := by
    have hp : elemPoly M 1 Iφ hIφ_mem i =
        Polynomial.C (φ (M.nodes i.castSucc)) +
          Polynomial.C ((φ (M.nodes i.succ) - φ (M.nodes i.castSucc)) / M.elemLen i) *
            (Polynomial.X - Polynomial.C (M.nodes i.castSucc)) := by
      refine elemPoly_eq_of_eval_eq M 1 Iφ hIφ_mem i fun q hq ↦ ?_
      have h := nodalInterpP1_eq_on_elemIcc M hφ_per i hq
      simp only [Iφ, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X] at h ⊢
      exact h
    rw [hp, Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
      Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, mul_one]
  set s₀ : ℝ := (φ (M.nodes i.succ) - φ (M.nodes i.castSucc)) / M.elemLen i
  have hs₀_bound : |s₀| ≤ |ψStar| / 2 := by
    have hlip := lipschitzWith_monopolePotential M.pos_L Q ψStar
    have hdist := hlip.dist_le_mul (M.nodes i.succ) (M.nodes i.castSucc)
    rw [Real.dist_eq, Real.dist_eq,
      abs_of_pos (sub_pos.mpr (M.nodes_castSucc_lt_succ i)),
      Real.coe_toNNReal _ (by positivity)] at hdist
    have hlen : M.nodes i.succ - M.nodes i.castSucc = M.elemLen i := (M.elemLen_def i).symm
    rw [hlen] at hdist
    dsimp [s₀]
    rw [abs_div, abs_of_pos (M.elemLen_pos i)]
    exact (div_le_iff₀ (M.elemLen_pos i)).mpr hdist
  have hderiv_bound :
      (fun q ↦ (deriv φ q - deriv Iφ q) ^ 2) ≤ᵐ[
          volume.restrict (Icc (M.nodes i.castSucc) (M.nodes i.succ))]
        fun _ ↦ ψStar ^ 2 := by
    refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
    have hne1 : ∀ᵐ q ∂volume, ∀ m : ℤ, q ≠ Q + m * L :=
      ae_all_iff.mpr fun m ↦ by simp [ae_iff]
    have hne2 : ∀ᵐ q ∂volume, q ≠ M.nodes i.castSucc := by simp [ae_iff]
    have hne3 : ∀ᵐ q ∂volume, q ≠ M.nodes i.succ := by simp [ae_iff]
    filter_upwards [hne1, hne2, hne3] with q hq_lat hq_ne1 hq_ne2 hq_mem
    have hq_oo : q ∈ M.elemIoo i := by
      rw [M.elemIoo_def]
      exact ⟨lt_of_le_of_ne hq_mem.1 (Ne.symm hq_ne1), lt_of_le_of_ne hq_mem.2 hq_ne2⟩
    have hdIφ : deriv Iφ q = s₀ := by
      rw [deriv_eq_of_mem_elemIoo M 1 hIφ_mem i hq_oo, hslope_eq, Polynomial.eval_C]
    have hdφ : deriv φ q = dipolePotential L Q ψStar q :=
      deriv_monopolePotential M.pos_L hq_lat
    have hφ_le : |deriv φ q| ≤ |ψStar| / 2 := by
      rw [hdφ, ← Real.norm_eq_abs]
      exact norm_dipolePotential_le M.pos_L Q ψStar q
    have hdiff_le : |deriv φ q - deriv Iφ q| ≤ |ψStar| := by
      rw [hdIφ]
      calc |deriv φ q - s₀| ≤ |deriv φ q| + |s₀| := abs_sub _ _
        _ ≤ |ψStar| / 2 + |ψStar| / 2 := add_le_add hφ_le hs₀_bound
        _ = |ψStar| := by ring
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
    rwa [sq_abs, sq_abs] at hsq
  have hint_sq : IntervalIntegrable (fun q ↦ (deriv φ q - deriv Iφ q) ^ 2) volume
      (M.nodes i.castSucc) (M.nodes i.succ) := by
    have h1 : IntervalIntegrable (fun q ↦ (deriv φ q) ^ 2) volume
        (M.nodes i.castSucc) (M.nodes i.succ) :=
      intervalIntegrable_sq_deriv_monopolePotential M.pos_L Q ψStar _ _
    have h2 : IntervalIntegrable (fun q ↦ (deriv Iφ q) ^ 2) volume
        (M.nodes i.castSucc) (M.nodes i.succ) := by
      simpa [sq] using (intervalIntegrable_deriv_mul_deriv_of_mem_periodicLagrangeSpace M 1
        hIφ_mem hIφ_mem (M.nodes i.castSucc) (M.nodes i.succ))
    have h12 : IntervalIntegrable (fun q ↦ deriv φ q * deriv Iφ q) volume
        (M.nodes i.castSucc) (M.nodes i.succ) := by
      have h0L := intervalIntegrable_deriv_monopolePotential_mul M.pos_L Q ψStar
        (memLp_two_deriv_of_mem_periodicLagrangeSpace M 1 hIφ_mem)
      exact ((periodic_monopolePotential L Q ψStar).deriv.mul
        (mem_periodicLagrangeSpace_iff.mp hIφ_mem).2.1.deriv
        ).intervalIntegrable₀ M.pos_L.ne' h0L _ _
    have hexp : (fun q ↦ (deriv φ q - deriv Iφ q) ^ 2) =
        fun q ↦ ((deriv φ q) ^ 2 - 2 * (deriv φ q * deriv Iφ q)) + (deriv Iφ q) ^ 2 := by
      ext q; ring
    rw [hexp]
    exact (h1.sub (h12.const_mul 2)).add h2
  have hle := intervalIntegral.integral_mono_ae_restrict (M.nodes_castSucc_lt_succ i).le hint_sq
    intervalIntegrable_const hderiv_bound
  rw [intervalIntegral.integral_const, smul_eq_mul, ← M.elemLen_def i] at hle
  exact hle

/-- On every element $i$ whose open interior does not contain $Q$, $\varphi_M$ is $C^2$ with
$\varphi_M'' = \psi^{\ast}/L$, so the $P_1$ nodal error obeys
$\int_{e_i} (\varphi_M' - (I_h^1 \varphi_M)')^2\,dq \le h_i^3 (\psi^{\ast}/L)^2$. -/
private lemma elem_monopole_nodalInterp_h1_sq_le_of_not_mem {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    {Q ψStar : ℝ} (hQ : Q ∈ Ico 0 L) (i : Fin N) (hQi : Q ∉ M.elemIoo i) :
    (∫ q in M.nodes i.castSucc..M.nodes i.succ,
      (deriv (monopolePotential L Q ψStar) q -
        deriv (nodalInterpP1 M (monopolePotential L Q ψStar)) q) ^ 2) ≤
      M.elemLen i ^ 3 * (ψStar / L) ^ 2 := by
  let φ := monopolePotential L Q ψStar
  let Iφ := nodalInterpP1 M φ
  have hφ_per : φ L = φ 0 := by simpa [φ] using periodic_monopolePotential L Q ψStar 0
  have hIφ_mem : Iφ ∈ periodicLagrangeSpace M 1 :=
    nodalInterpP1_mem_periodicLagrangeSpace M hφ_per
  have hslope_eq : (elemPoly M 1 Iφ hIφ_mem i).derivative =
      Polynomial.C ((φ (M.nodes i.succ) - φ (M.nodes i.castSucc)) / M.elemLen i) := by
    have hp : elemPoly M 1 Iφ hIφ_mem i =
        Polynomial.C (φ (M.nodes i.castSucc)) +
          Polynomial.C ((φ (M.nodes i.succ) - φ (M.nodes i.castSucc)) / M.elemLen i) *
            (Polynomial.X - Polynomial.C (M.nodes i.castSucc)) := by
      refine elemPoly_eq_of_eval_eq M 1 Iφ hIφ_mem i fun q hq ↦ ?_
      have h := nodalInterpP1_eq_on_elemIcc M hφ_per i hq
      simp only [Iφ, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X] at h ⊢
      exact h
    rw [hp, Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
      Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, mul_one]
  set s₀ : ℝ := (φ (M.nodes i.succ) - φ (M.nodes i.castSucc)) / M.elemLen i
  have h_no_lat : ∀ q ∈ Ioo (M.nodes i.castSucc) (M.nodes i.succ), ∀ m : ℤ, q ≠ Q + m * L := by
    intro q hq m hEq
    have hq0L : q ∈ Ioo 0 L :=
      ⟨(M.nodes_nonneg i.castSucc).trans_lt hq.1, hq.2.trans_le (M.nodes_le_L i.succ)⟩
    have hm1 : -1 < m := by
      exact_mod_cast (mul_lt_mul_iff_left₀ M.pos_L).mp
        (by linarith [hq0L.1, hQ.2] : (-1 : ℝ) * L < (m : ℝ) * L)
    have hm2 : m < 1 := by
      exact_mod_cast (mul_lt_mul_iff_left₀ M.pos_L).mp
        (by linarith [hq0L.2, hQ.1] : (m : ℝ) * L < (1 : ℝ) * L)
    have hm0 : m = 0 := by omega
    rw [hm0, Int.cast_zero, zero_mul, add_zero] at hEq
    exact hQi (by rw [M.elemIoo_def]; exact hEq ▸ hq)
  have hφ_c1 : ∀ q ∈ Ioo (M.nodes i.castSucc) (M.nodes i.succ),
      HasDerivAt φ (dipolePotential L Q ψStar q) q := fun q hq ↦
    hasDerivAt_monopolePotential M.pos_L (h_no_lat q hq)
  have hs₀_mvt : ∃ ξ ∈ Ioo (M.nodes i.castSucc) (M.nodes i.succ),
      dipolePotential L Q ψStar ξ = s₀ := by
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ (dipolePotential L Q ψStar)
      (M.nodes_castSucc_lt_succ i) (continuous_monopolePotential M.pos_L Q ψStar).continuousOn
      hφ_c1
    exact ⟨ξ, hξ, by simpa [s₀, PeriodicMesh.elemLen_def] using hξ_eq⟩
  obtain ⟨ξ, hξ, hξ_eq⟩ := hs₀_mvt
  have hdp_slope : ∀ q ∈ Ioo (M.nodes i.castSucc) (M.nodes i.succ),
      HasDerivAt (dipolePotential L Q ψStar) (ψStar / L) q := fun q hq ↦
    hasDerivAt_dipolePotential M.pos_L (h_no_lat q hq)
  have hdp_diff : ∀ q ∈ Ioo (M.nodes i.castSucc) (M.nodes i.succ),
      dipolePotential L Q ψStar q - dipolePotential L Q ψStar ξ = (ψStar / L) * (q - ξ) := by
    intro q hq
    rcases lt_trichotomy q ξ with hlt | rfl | hgt
    · have hcont : ContinuousOn (dipolePotential L Q ψStar) (Icc q ξ) := fun x hx ↦
        (hdp_slope x ⟨lt_of_lt_of_le hq.1 hx.1,
          lt_of_le_of_lt hx.2 hξ.2⟩).continuousAt.continuousWithinAt
      have hd : ∀ x ∈ Ioo q ξ, HasDerivAt (dipolePotential L Q ψStar) (ψStar / L) x :=
        fun x hx ↦ hdp_slope x ⟨hq.1.trans hx.1, hx.2.trans hξ.2⟩
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (dipolePotential L Q ψStar)
        (fun _ ↦ ψStar / L) hlt hcont hd
      have hne : ξ - q ≠ 0 := (sub_pos.mpr hlt).ne'
      have hdiv := (div_eq_iff hne).mp hc.symm
      linarith
    · simp
    · have hcont : ContinuousOn (dipolePotential L Q ψStar) (Icc ξ q) := fun x hx ↦
        (hdp_slope x ⟨lt_of_lt_of_le hξ.1 hx.1,
          lt_of_le_of_lt hx.2 hq.2⟩).continuousAt.continuousWithinAt
      have hd : ∀ x ∈ Ioo ξ q, HasDerivAt (dipolePotential L Q ψStar) (ψStar / L) x :=
        fun x hx ↦ hdp_slope x ⟨hξ.1.trans hx.1, hx.2.trans hq.2⟩
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (dipolePotential L Q ψStar)
        (fun _ ↦ ψStar / L) hgt hcont hd
      have hne : q - ξ ≠ 0 := (sub_pos.mpr hgt).ne'
      exact (div_eq_iff hne).mp hc.symm
  have hderiv_bound :
      (fun q ↦ (deriv φ q - deriv Iφ q) ^ 2) ≤ᵐ[
          volume.restrict (Icc (M.nodes i.castSucc) (M.nodes i.succ))]
        fun _ ↦ M.elemLen i ^ 2 * (ψStar / L) ^ 2 := by
    refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
    have hne1 : ∀ᵐ q ∂volume, q ≠ M.nodes i.castSucc := by simp [ae_iff]
    have hne2 : ∀ᵐ q ∂volume, q ≠ M.nodes i.succ := by simp [ae_iff]
    filter_upwards [hne1, hne2] with q hq_ne1 hq_ne2 hq_mem
    have hq_oo : q ∈ Ioo (M.nodes i.castSucc) (M.nodes i.succ) :=
      ⟨lt_of_le_of_ne hq_mem.1 (Ne.symm hq_ne1), lt_of_le_of_ne hq_mem.2 hq_ne2⟩
    have hdIφ : deriv Iφ q = s₀ := by
      have hq_eoo : q ∈ M.elemIoo i := by rwa [M.elemIoo_def]
      rw [deriv_eq_of_mem_elemIoo M 1 hIφ_mem i hq_eoo, hslope_eq, Polynomial.eval_C]
    have hdφ : deriv φ q = dipolePotential L Q ψStar q := (hφ_c1 q hq_oo).deriv
    rw [hdφ, hdIφ, ← hξ_eq, hdp_diff q hq_oo, mul_pow]
    have hqξ_le : |q - ξ| ≤ M.elemLen i := by
      rw [M.elemLen_def, abs_le]
      exact ⟨by linarith [hq_oo.1, hξ.2], by linarith [hq_oo.2, hξ.1]⟩
    have hsq_le : (q - ξ) ^ 2 ≤ M.elemLen i ^ 2 := by
      rw [← sq_abs (q - ξ), ← sq_abs (M.elemLen i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [abs_of_pos (M.elemLen_pos i)] using hqξ_le) 2
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
  have hint_sq : IntervalIntegrable (fun q ↦ (deriv φ q - deriv Iφ q) ^ 2) volume
      (M.nodes i.castSucc) (M.nodes i.succ) := by
    have h1 : IntervalIntegrable (fun q ↦ (deriv φ q) ^ 2) volume
        (M.nodes i.castSucc) (M.nodes i.succ) :=
      intervalIntegrable_sq_deriv_monopolePotential M.pos_L Q ψStar _ _
    have h2 : IntervalIntegrable (fun q ↦ (deriv Iφ q) ^ 2) volume
        (M.nodes i.castSucc) (M.nodes i.succ) := by
      simpa [sq] using (intervalIntegrable_deriv_mul_deriv_of_mem_periodicLagrangeSpace M 1
        hIφ_mem hIφ_mem (M.nodes i.castSucc) (M.nodes i.succ))
    have h12 : IntervalIntegrable (fun q ↦ deriv φ q * deriv Iφ q) volume
        (M.nodes i.castSucc) (M.nodes i.succ) := by
      have h0L := intervalIntegrable_deriv_monopolePotential_mul M.pos_L Q ψStar
        (memLp_two_deriv_of_mem_periodicLagrangeSpace M 1 hIφ_mem)
      exact ((periodic_monopolePotential L Q ψStar).deriv.mul
        (mem_periodicLagrangeSpace_iff.mp hIφ_mem).2.1.deriv
        ).intervalIntegrable₀ M.pos_L.ne' h0L _ _
    have hexp : (fun q ↦ (deriv φ q - deriv Iφ q) ^ 2) =
        fun q ↦ ((deriv φ q) ^ 2 - 2 * (deriv φ q * deriv Iφ q)) + (deriv Iφ q) ^ 2 := by
      ext q; ring
    rw [hexp]
    exact (h1.sub (h12.const_mul 2)).add h2
  have hle := intervalIntegral.integral_mono_ae_restrict (M.nodes_castSucc_lt_succ i).le hint_sq
    intervalIntegrable_const hderiv_bound
  rw [intervalIntegral.integral_const, smul_eq_mul, ← M.elemLen_def i] at hle
  linarith [hle]

/-- Global $H^1$ error bound for the monopole CG approximation for any $k \ge 1$ and any mesh
$M$:
$\|\varphi_M' - (\varphi_h^M)'\|_{L^2(0, L)} \le \sqrt{1 + L}\,h^{1/2}\,|\psi^{\ast}|$
(and with $C_M^{H^1} = \sqrt{2}$, using $h \le L$ to make the rate constant independent of $h$). -/
theorem monopole_h1_error_le {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) {k : ℕ} (hk : 1 ≤ k)
    {Q : ℝ} (hQ : Q ∈ Ico 0 L) (ψStar : ℝ) :
    l2NormOnZeroL L (fun q ↦
      deriv (monopolePotential L Q ψStar) q - deriv (cgMonopoleApprox M k Q ψStar) q) ≤
      Real.sqrt 2 * M.meshSize ^ (1 / 2 : ℝ) * |ψStar| := by
  let φ := monopolePotential L Q ψStar
  let Iφ := nodalInterpP1 M φ
  have hφ_per : φ L = φ 0 := by simpa [φ] using periodic_monopolePotential L Q ψStar 0
  have hIφ_mem1 : Iφ ∈ periodicLagrangeSpace M 1 :=
    nodalInterpP1_mem_periodicLagrangeSpace M hφ_per
  have hv_mem : subMean L Iφ ∈ periodicCGSpace M k :=
    periodicCGSpace_mono M hk (subMean_mem_periodicCGSpace M 1 hIφ_mem1)
  have hdv_ae : deriv (subMean L Iφ) = deriv Iφ := by
    ext q
    rw [show subMean L Iφ = fun x ↦ Iφ x - (1 / L) * ∫ s in (0 : ℝ)..L, Iφ s from
      funext (subMean_def L Iφ)]
    exact deriv_sub_const _
  have hcea := monopole_cea_h1 M k Q ψStar hv_mem
  rw [hdv_ae] at hcea
  have hint_global : IntervalIntegrable (fun q ↦ (deriv φ q - deriv Iφ q) ^ 2) volume 0 L := by
    have h1 := intervalIntegrable_sq_deriv_monopolePotential M.pos_L Q ψStar 0 L
    have h2 : IntervalIntegrable (fun q ↦ (deriv Iφ q) ^ 2) volume 0 L := by
      simpa [sq] using intervalIntegrable_deriv_mul_deriv_of_mem_periodicLagrangeSpace M 1
        hIφ_mem1 hIφ_mem1 0 L
    have h12 : IntervalIntegrable (fun q ↦ deriv φ q * deriv Iφ q) volume 0 L :=
      intervalIntegrable_deriv_monopolePotential_mul M.pos_L Q ψStar
        (memLp_two_deriv_of_mem_periodicLagrangeSpace M 1 hIφ_mem1)
    have hexp : (fun q ↦ (deriv φ q - deriv Iφ q) ^ 2) =
        fun q ↦ ((deriv φ q) ^ 2 - 2 * (deriv φ q * deriv Iφ q)) + (deriv Iφ q) ^ 2 := by
      ext q; ring
    rw [hexp]
    exact (h1.sub (h12.const_mul 2)).add h2
  rw [M.integral_zero_to_L_eq_sum_elem hint_global] at hcea
  have hsum_bound : (∑ i : Fin N, ∫ q in M.nodes i.castSucc..M.nodes i.succ,
      (deriv φ q - deriv Iφ q) ^ 2) ≤
      (2 * M.meshSize) * ψStar ^ 2 := by
    by_cases hnode : M.IsMeshNode Q
    · have hle_each : ∀ i : Fin N, Q ∉ M.elemIoo i := by
        intro i hi
        have hnot := (M.not_isMeshNode_iff_existsUnique_elemIoo hQ).mpr ⟨i, hi, fun j hj ↦ by
          by_contra hne
          exact Set.disjoint_left.mp (M.disjoint_elemIoo hne) hj hi⟩
        exact hnot hnode
      calc (∑ i : Fin N, ∫ q in M.nodes i.castSucc..M.nodes i.succ,
              (deriv φ q - deriv Iφ q) ^ 2)
          ≤ ∑ i : Fin N, M.elemLen i ^ 3 * (ψStar / L) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ elem_monopole_nodalInterp_h1_sq_le_of_not_mem M hQ i
              (hle_each i)
        _ ≤ ∑ i : Fin N, (M.meshSize ^ 2 * M.elemLen i) * (ψStar / L) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have h1 := pow_le_pow_left₀ (M.elemLen_pos i).le (M.elemLen_le_meshSize i) 2
            calc M.elemLen i ^ 3 = M.elemLen i ^ 2 * M.elemLen i := by ring
              _ ≤ M.meshSize ^ 2 * M.elemLen i :=
                  mul_le_mul_of_nonneg_right h1 (M.elemLen_pos i).le
        _ = (M.meshSize ^ 2 * (∑ i : Fin N, M.elemLen i)) * (ψStar / L) ^ 2 := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = M.meshSize ^ 2 / L * ψStar ^ 2 := by
            rw [M.sum_elemLen]
            field_simp [M.pos_L.ne']
        _ ≤ (2 * M.meshSize) * ψStar ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hleL := M.meshSize_le_L
            have hdiv : M.meshSize / L ≤ 1 := (div_le_one M.pos_L).mpr hleL
            calc M.meshSize ^ 2 / L = M.meshSize * (M.meshSize / L) := by ring
              _ ≤ M.meshSize * 1 := mul_le_mul_of_nonneg_left hdiv M.meshSize_pos.le
              _ ≤ 2 * M.meshSize := by linarith [M.meshSize_pos]
    · let iQ := M.elemOf hQ hnode
      have hsplit : (∑ i : Fin N, ∫ q in M.nodes i.castSucc..M.nodes i.succ,
            (deriv φ q - deriv Iφ q) ^ 2) =
          (∫ q in M.nodes iQ.castSucc..M.nodes iQ.succ, (deriv φ q - deriv Iφ q) ^ 2) +
          ∑ i ∈ Finset.univ.erase iQ,
            ∫ q in M.nodes i.castSucc..M.nodes i.succ, (deriv φ q - deriv Iφ q) ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iQ)]
      rw [hsplit]
      have hterm_Q : (∫ q in M.nodes iQ.castSucc..M.nodes iQ.succ,
          (deriv φ q - deriv Iφ q) ^ 2) ≤ M.meshSize * ψStar ^ 2 :=
        (elem_monopole_nodalInterp_h1_sq_le M Q ψStar iQ).trans
          (mul_le_mul_of_nonneg_right (M.elemLen_le_meshSize iQ) (sq_nonneg _))
      have hne_Q : ∀ i ∈ Finset.univ.erase iQ, Q ∉ M.elemIoo i := by
        intro i hi hq_mem
        have hi_ne : i ≠ iQ := Finset.ne_of_mem_erase hi
        exact hi_ne (M.elemOf_unique hQ hnode hq_mem)
      have hterm_rest : (∑ i ∈ Finset.univ.erase iQ,
            ∫ q in M.nodes i.castSucc..M.nodes i.succ, (deriv φ q - deriv Iφ q) ^ 2) ≤
          M.meshSize * ψStar ^ 2 := by
        calc (∑ i ∈ Finset.univ.erase iQ,
              ∫ q in M.nodes i.castSucc..M.nodes i.succ, (deriv φ q - deriv Iφ q) ^ 2)
            ≤ ∑ i ∈ Finset.univ.erase iQ, M.elemLen i ^ 3 * (ψStar / L) ^ 2 :=
              Finset.sum_le_sum fun i hi ↦
                elem_monopole_nodalInterp_h1_sq_le_of_not_mem M hQ i (hne_Q i hi)
          _ ≤ ∑ i : Fin N, M.elemLen i ^ 3 * (ψStar / L) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun i _ _ ↦
                mul_nonneg (pow_nonneg (M.elemLen_pos i).le 3) (sq_nonneg _)
          _ ≤ ∑ i : Fin N, (M.meshSize ^ 2 * M.elemLen i) * (ψStar / L) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              have h1 := pow_le_pow_left₀ (M.elemLen_pos i).le (M.elemLen_le_meshSize i) 2
              calc M.elemLen i ^ 3 = M.elemLen i ^ 2 * M.elemLen i := by ring
                _ ≤ M.meshSize ^ 2 * M.elemLen i :=
                    mul_le_mul_of_nonneg_right h1 (M.elemLen_pos i).le
          _ = M.meshSize ^ 2 / L * ψStar ^ 2 := by
              rw [← Finset.sum_mul, ← Finset.mul_sum, M.sum_elemLen]
              field_simp [M.pos_L.ne']
          _ ≤ M.meshSize * ψStar ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              have hdiv : M.meshSize / L ≤ 1 := (div_le_one M.pos_L).mpr M.meshSize_le_L
              calc M.meshSize ^ 2 / L = M.meshSize * (M.meshSize / L) := by ring
                _ ≤ M.meshSize * 1 := mul_le_mul_of_nonneg_left hdiv M.meshSize_pos.le
                _ = M.meshSize := mul_one _
      linarith
  have hsq_le : (∫ q in (0 : ℝ)..L,
      (deriv (monopolePotential L Q ψStar) q - deriv (cgMonopoleApprox M k Q ψStar) q) ^ 2) ≤
      (2 * M.meshSize) * ψStar ^ 2 := hcea.trans hsum_bound
  rw [l2NormOnZeroL_def]
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  have h_eq : Real.sqrt (2 * M.meshSize * ψStar ^ 2) =
      Real.sqrt 2 * M.meshSize ^ (1 / 2 : ℝ) * |ψStar| := by
    have hM : 0 ≤ M.meshSize := M.meshSize_pos.le
    rw [Real.sqrt_mul (by linarith), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq_eq_abs, Real.sqrt_eq_rpow M.meshSize]
  exact hsqrt.trans_eq h_eq

/-- Explicit $C^1$ zero-mean $L$-periodic Aubin–Nitsche dual solution
$z \in H^2(\mathbb{T})$ solving $-z'' = g$ for any continuous zero-mean $L$-periodic $g$,
given by twice integrating $g$ and subtracting period averages. -/
private lemma exists_periodic_c2_dual_of_continuous {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_per : Function.Periodic g L)
    (hg_mean : ∫ q in (0 : ℝ)..L, g q = 0) :
    ∃ z : ℝ → ℝ, ContDiff ℝ 2 z ∧ Function.Periodic z L ∧ (∫ q in (0 : ℝ)..L, z q = 0) ∧
      deriv (deriv z) = fun q ↦ -g q := by
  let G₁ : ℝ → ℝ := fun q ↦ ∫ s in (0 : ℝ)..q, (-g s)
  have hG₁_deriv : ∀ q, HasDerivAt G₁ (-g q) q := fun q ↦
    intervalIntegral.integral_hasDerivAt_right ((hg_cont.neg).intervalIntegrable 0 q)
      ((hg_cont.neg).stronglyMeasurableAtFilter volume (nhds q))
      (hg_cont.neg).continuousAt
  have hG₁_d : deriv G₁ = fun q ↦ -g q := funext fun q ↦ (hG₁_deriv q).deriv
  have hG₁_per : Function.Periodic G₁ L := fun q ↦ by
    dsimp [G₁]
    have hmean_neg : ∫ s in (0 : ℝ)..L, (-g s) = 0 := by
      rw [intervalIntegral.integral_neg, hg_mean, neg_zero]
    have hneg_per : Function.Periodic (fun s ↦ -g s) L := fun s ↦ by simp [hg_per s]
    have hadd := hneg_per.intervalIntegral_add_eq_add 0 q
      (fun a b ↦ (hg_cont.neg).intervalIntegrable a b)
    simpa [zero_add, hmean_neg] using hadd
  have hG₁_c1 : ContDiff ℝ 1 G₁ := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun q ↦ (hG₁_deriv q).differentiableAt, by simpa [hG₁_d] using hg_cont.neg⟩
  let c₁ : ℝ := (1 / L) * ∫ s in (0 : ℝ)..L, G₁ s
  let w : ℝ → ℝ := fun q ↦ G₁ q - c₁
  have hw_deriv : ∀ q, HasDerivAt w (-g q) q := fun q ↦ (hG₁_deriv q).sub_const c₁
  have hw_d : deriv w = fun q ↦ -g q := funext fun q ↦ (hw_deriv q).deriv
  have hw_per : Function.Periodic w L := fun q ↦ by simp [w, hG₁_per q]
  have hw_mean : ∫ s in (0 : ℝ)..L, w s = 0 := by
    dsimp [w, c₁]
    rw [intervalIntegral.integral_sub (hG₁_c1.continuous.intervalIntegrable 0 L)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [hL.ne']; ring
  have hw_c1 : ContDiff ℝ 1 w := hG₁_c1.sub contDiff_const
  let Z₀ : ℝ → ℝ := fun q ↦ ∫ s in (0 : ℝ)..q, w s
  have hZ₀_deriv : ∀ q, HasDerivAt Z₀ (w q) q := fun q ↦
    intervalIntegral.integral_hasDerivAt_right (hw_c1.continuous.intervalIntegrable 0 q)
      (hw_c1.continuous.stronglyMeasurableAtFilter volume (nhds q))
      hw_c1.continuous.continuousAt
  have hZ₀_per : Function.Periodic Z₀ L := fun q ↦ by
    dsimp [Z₀]
    have hadd := hw_per.intervalIntegral_add_eq_add 0 q
      (fun a b ↦ hw_c1.continuous.intervalIntegrable a b)
    simpa [zero_add, hw_mean] using hadd
  let c₂ : ℝ := (1 / L) * ∫ s in (0 : ℝ)..L, Z₀ s
  let z : ℝ → ℝ := fun q ↦ Z₀ q - c₂
  refine ⟨z, ?_, fun q ↦ by simp [z, hZ₀_per q], ?_, ?_⟩
  · have hz_deriv : deriv z = w := by
      ext q; dsimp [z]; rw [((hZ₀_deriv q).sub_const c₂).deriv]
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun q ↦ ((hZ₀_deriv q).sub_const c₂).differentiableAt,
      fun h ↦ by simp at h, by rw [hz_deriv]; exact hw_c1⟩
  · dsimp [z, c₂]
    have hZ₀_cont : Continuous Z₀ := by
      rw [continuous_iff_continuousAt]
      exact fun q ↦ (hZ₀_deriv q).continuousAt
    rw [intervalIntegral.integral_sub (hZ₀_cont.intervalIntegrable 0 L) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [hL.ne']; ring
  · have hz_deriv : deriv z = w := by
      ext q; dsimp [z]; rw [((hZ₀_deriv q).sub_const c₂).deriv]
    rw [hz_deriv, hw_d]

/-- Nodal $P_1$ error for any $C^2$ $L$-periodic function $z$:
$\|z' - (I_h^1 z)'\|_{L^2(0, L)} \le h\,\|z''\|_{L^2(0, L)}$. -/
private lemma nodalInterpP1_c2_h1_error_le {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    {z : ℝ → ℝ} (hz_c2 : ContDiff ℝ 2 z) (hz_per : Function.Periodic z L) :
    (∫ q in (0 : ℝ)..L, (deriv z q - deriv (nodalInterpP1 M z) q) ^ 2) ≤
      M.meshSize ^ 2 * ∫ q in (0 : ℝ)..L, (deriv (deriv z) q) ^ 2 := by
  have hz_c1 : ContDiff ℝ 1 z := hz_c2.of_le (by norm_num)
  have hdz_c1 : ContDiff ℝ 1 (deriv z) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ∞ω) + 1) z from hz_c2)).2.2
  have hdz_cont : Continuous (deriv z) := hdz_c1.continuous
  have hd2z_cont : Continuous (deriv (deriv z)) := hdz_c1.continuous_deriv_one
  have hz_diff : Differentiable ℝ z := hz_c1.differentiable (by norm_num)
  have hdz_diff : Differentiable ℝ (deriv z) := hdz_c1.differentiable (by norm_num)
  let Iz := nodalInterpP1 M z
  have hz_eq0L : z L = z 0 := by simpa using hz_per 0
  have hIz_mem : Iz ∈ periodicLagrangeSpace M 1 :=
    nodalInterpP1_mem_periodicLagrangeSpace M hz_eq0L
  have hint_sq : IntervalIntegrable (fun q ↦ (deriv z q - deriv Iz q) ^ 2) volume 0 L := by
    have h1 : IntervalIntegrable (fun q ↦ (deriv z q) ^ 2) volume 0 L :=
      (hdz_cont.pow 2).intervalIntegrable 0 L
    have h2 : IntervalIntegrable (fun q ↦ (deriv Iz q) ^ 2) volume 0 L := by
      simpa [sq] using intervalIntegrable_deriv_mul_deriv_of_mem_periodicLagrangeSpace M 1
        hIz_mem hIz_mem 0 L
    have h12 : IntervalIntegrable (fun q ↦ deriv z q * deriv Iz q) volume 0 L := by
      have h0 := (intervalIntegrable_deriv_of_mem_periodicLagrangeSpace M 1 hIz_mem 0 L
        ).continuousOn_mul hdz_cont.continuousOn
      simpa [mul_comm] using h0
    have hexp : (fun q ↦ (deriv z q - deriv Iz q) ^ 2) =
        fun q ↦ ((deriv z q) ^ 2 - 2 * (deriv z q * deriv Iz q)) + (deriv Iz q) ^ 2 := by
      ext q; ring
    rw [hexp]
    exact (h1.sub (h12.const_mul 2)).add h2
  have hint_d2 : IntervalIntegrable (fun q ↦ (deriv (deriv z) q) ^ 2) volume 0 L :=
    (hd2z_cont.pow 2).intervalIntegrable 0 L
  rw [M.integral_zero_to_L_eq_sum_elem hint_sq, M.integral_zero_to_L_eq_sum_elem hint_d2,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hslope_eq : (elemPoly M 1 Iz hIz_mem i).derivative =
      Polynomial.C ((z (M.nodes i.succ) - z (M.nodes i.castSucc)) / M.elemLen i) := by
    have hp : elemPoly M 1 Iz hIz_mem i =
        Polynomial.C (z (M.nodes i.castSucc)) +
          Polynomial.C ((z (M.nodes i.succ) - z (M.nodes i.castSucc)) / M.elemLen i) *
            (Polynomial.X - Polynomial.C (M.nodes i.castSucc)) := by
      refine elemPoly_eq_of_eval_eq M 1 Iz hIz_mem i fun q hq ↦ ?_
      have h := nodalInterpP1_eq_on_elemIcc M hz_eq0L i hq
      simp only [Iz, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X] at h ⊢
      exact h
    rw [hp, Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
      Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, mul_one]
  set s₀ : ℝ := (z (M.nodes i.succ) - z (M.nodes i.castSucc)) / M.elemLen i
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope z (deriv z) (M.nodes_castSucc_lt_succ i)
    hz_c1.continuous.continuousOn (fun x _ ↦ (hz_diff x).hasDerivAt)
  have hs₀_eq : deriv z ξ = s₀ := by simpa [s₀, PeriodicMesh.elemLen_def] using hξ_eq
  have hpt : ∀ q ∈ Ioo (M.nodes i.castSucc) (M.nodes i.succ),
      (deriv z q - s₀) ^ 2 ≤
        M.elemLen i * ∫ t in M.nodes i.castSucc..M.nodes i.succ, (deriv (deriv z) t) ^ 2 := by
    intro q hq
    have hftc : deriv z q - deriv z ξ = ∫ t in ξ..q, deriv (deriv z) t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hdz_diff t).hasDerivAt)
        (hd2z_cont.intervalIntegrable _ _)).symm
    have hdiff_abs : |deriv z q - s₀| ≤
        ∫ t in M.nodes i.castSucc..M.nodes i.succ, |deriv (deriv z) t| := by
      rw [← hs₀_eq, hftc]
      rcases le_total ξ q with hxq | hqx
      · calc |∫ t in ξ..q, deriv (deriv z) t|
            ≤ ∫ t in ξ..q, |deriv (deriv z) t| :=
              intervalIntegral.abs_integral_le_integral_abs hxq
          _ ≤ ∫ t in M.nodes i.castSucc..M.nodes i.succ, |deriv (deriv z) t| :=
              intervalIntegral.integral_mono_interval hξ.1.le hxq hq.2.le
                (Eventually.of_forall fun _ ↦ abs_nonneg _)
                (hd2z_cont.abs.intervalIntegrable _ _)
      · rw [intervalIntegral.integral_symm, abs_neg]
        calc |∫ t in q..ξ, deriv (deriv z) t|
            ≤ ∫ t in q..ξ, |deriv (deriv z) t| :=
              intervalIntegral.abs_integral_le_integral_abs hqx
          _ ≤ ∫ t in M.nodes i.castSucc..M.nodes i.succ, |deriv (deriv z) t| :=
              intervalIntegral.integral_mono_interval hq.1.le hqx hξ.2.le
                (Eventually.of_forall fun _ ↦ abs_nonneg _)
                (hd2z_cont.abs.intervalIntegrable _ _)
    have hcs := abs_integral_mul_le_l2 (M.nodes_castSucc_lt_succ i).le
      (f := fun _ ↦ (1 : ℝ)) (g := fun t ↦ |deriv (deriv z) t|)
      intervalIntegrable_const ((hd2z_cont.abs.pow 2).intervalIntegrable _ _)
      ((continuous_const.mul hd2z_cont.abs).intervalIntegrable _ _)
    have h1_int : (∫ _t in M.nodes i.castSucc..M.nodes i.succ, (1 : ℝ) ^ 2) = M.elemLen i := by
      simp [PeriodicMesh.elemLen_def]
    have hcs2 : (∫ t in M.nodes i.castSucc..M.nodes i.succ, |deriv (deriv z) t|) ≤
        Real.sqrt (M.elemLen i) *
          Real.sqrt (∫ t in M.nodes i.castSucc..M.nodes i.succ, (deriv (deriv z) t) ^ 2) := by
      have hpos_int : 0 ≤ ∫ t in M.nodes i.castSucc..M.nodes i.succ, |deriv (deriv z) t| :=
        intervalIntegral.integral_nonneg (M.nodes_castSucc_lt_succ i).le fun _ _ ↦ abs_nonneg _
      have hlen_sub : M.nodes i.succ - M.nodes i.castSucc = M.elemLen i := (M.elemLen_def i).symm
      rw [← hlen_sub]
      simpa [one_mul, sq_abs, abs_of_nonneg hpos_int] using hcs
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hdiff_abs.trans hcs2) 2
    have hI2_nn : 0 ≤ ∫ t in M.nodes i.castSucc..M.nodes i.succ, (deriv (deriv z) t) ^ 2 :=
      intervalIntegral.integral_nonneg (M.nodes_castSucc_lt_succ i).le fun _ _ ↦ sq_nonneg _
    rw [sq_abs, mul_pow, Real.sq_sqrt (M.elemLen_pos i).le, Real.sq_sqrt hI2_nn] at hsq
    exact hsq
  have hae :
      (fun q ↦ (deriv z q - deriv Iz q) ^ 2) ≤ᵐ[
          volume.restrict (Icc (M.nodes i.castSucc) (M.nodes i.succ))]
        fun _ ↦
          M.elemLen i * ∫ t in M.nodes i.castSucc..M.nodes i.succ, (deriv (deriv z) t) ^ 2 := by
    refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
    have hne1 : ∀ᵐ q ∂volume, q ≠ M.nodes i.castSucc := by simp [ae_iff]
    have hne2 : ∀ᵐ q ∂volume, q ≠ M.nodes i.succ := by simp [ae_iff]
    filter_upwards [hne1, hne2] with q hq_ne1 hq_ne2 hq_mem
    have hq_oo : q ∈ Ioo (M.nodes i.castSucc) (M.nodes i.succ) :=
      ⟨lt_of_le_of_ne hq_mem.1 (Ne.symm hq_ne1), lt_of_le_of_ne hq_mem.2 hq_ne2⟩
    have hdIz : deriv Iz q = s₀ := by
      have hq_eoo : q ∈ M.elemIoo i := by rwa [M.elemIoo_def]
      rw [deriv_eq_of_mem_elemIoo M 1 hIz_mem i hq_eoo, hslope_eq, Polynomial.eval_C]
    rw [hdIz]
    exact hpt q hq_oo
  have hint_i : IntervalIntegrable (fun q ↦ (deriv z q - deriv Iz q) ^ 2) volume
      (M.nodes i.castSucc) (M.nodes i.succ) :=
    hint_sq.mono_set (by
      rw [uIcc_of_le (M.nodes_castSucc_lt_succ i).le, uIcc_of_le M.pos_L.le]
      exact M.elemIcc_def i ▸ M.elemIcc_subset_Icc i)
  have hmono := intervalIntegral.integral_mono_ae_restrict (M.nodes_castSucc_lt_succ i).le hint_i
    intervalIntegrable_const hae
  rw [intervalIntegral.integral_const, smul_eq_mul, ← M.elemLen_def i] at hmono
  have hlen2 : M.elemLen i ^ 2 ≤ M.meshSize ^ 2 :=
    pow_le_pow_left₀ (M.elemLen_pos i).le (M.elemLen_le_meshSize i) 2
  have hI2_nn : 0 ≤ ∫ t in M.nodes i.castSucc..M.nodes i.succ, (deriv (deriv z) t) ^ 2 :=
    intervalIntegral.integral_nonneg (M.nodes_castSucc_lt_succ i).le fun _ _ ↦ sq_nonneg _
  calc (∫ q in M.nodes i.castSucc..M.nodes i.succ, (deriv z q - deriv Iz q) ^ 2)
      ≤ M.elemLen i *
          (M.elemLen i * ∫ t in M.nodes i.castSucc..M.nodes i.succ, (deriv (deriv z) t) ^ 2) :=
        hmono
    _ = M.elemLen i ^ 2 * ∫ t in M.nodes i.castSucc..M.nodes i.succ, (deriv (deriv z) t) ^ 2 := by
        ring
    _ ≤ M.meshSize ^ 2 * ∫ t in M.nodes i.castSucc..M.nodes i.succ, (deriv (deriv z) t) ^ 2 :=
        mul_le_mul_of_nonneg_right hlen2 hI2_nn

/-- **Aubin–Nitsche $L^2$ error bound for the monopole CG approximation**:
for every $k \ge 1$, every periodic mesh $M$, and every $Q \in [0, L)$,
$\|\varphi_M - \varphi_h^M\|_{L^2(0, L)} \le \sqrt{2}\,h^{3/2}\,|\psi^{\ast}|$. -/
theorem monopole_l2_error_le {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) {k : ℕ} (hk : 1 ≤ k)
    {Q : ℝ} (hQ : Q ∈ Ico 0 L) (ψStar : ℝ) :
    l2NormOnZeroL L (fun q ↦
      monopolePotential L Q ψStar q - cgMonopoleApprox M k Q ψStar q) ≤
      Real.sqrt 2 * M.meshSize ^ (3 / 2 : ℝ) * |ψStar| := by
  let φ := monopolePotential L Q ψStar
  let φh := cgMonopoleApprox M k Q ψStar
  let g := fun q ↦ φ q - φh q
  have hφh_mem := cgMonopoleApprox_mem M k Q ψStar
  have hφh_lag := (mem_periodicCGSpace_iff.mp hφh_mem).1
  have hφh_mean := (mem_periodicCGSpace_iff.mp hφh_mem).2
  have hφh_cont := (mem_periodicLagrangeSpace_iff.mp hφh_lag).1
  have hφh_per := (mem_periodicLagrangeSpace_iff.mp hφh_lag).2.1
  have hg_cont : Continuous g := (continuous_monopolePotential M.pos_L Q ψStar).sub hφh_cont
  have hg_per : Function.Periodic g L := (periodic_monopolePotential L Q ψStar).sub hφh_per
  have hg_mean : ∫ q in (0 : ℝ)..L, g q = 0 := by
    dsimp [g]
    rw [intervalIntegral.integral_sub (intervalIntegrable_monopolePotential M.pos_L Q ψStar 0 L)
      (hφh_cont.intervalIntegrable 0 L), integral_monopolePotential_eq_zero M.pos_L Q ψStar,
      hφh_mean, sub_zero]
  by_cases hg0 : l2NormOnZeroL L g = 0
  · rw [hg0]; exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (Real.rpow_nonneg M.meshSize_pos.le _)) (abs_nonneg _)
  have hg_pos : 0 < l2NormOnZeroL L g := lt_of_le_of_ne (l2NormOnZeroL_nonneg L g) (Ne.symm hg0)
  obtain ⟨z, hz_c2, hz_per, _, hz_d2⟩ :=
    exists_periodic_c2_dual_of_continuous M.pos_L hg_cont hg_per hg_mean
  have hz_c1 : ContDiff ℝ 1 z := hz_c2.of_le (by norm_num)
  have hdz_c1 : ContDiff ℝ 1 (deriv z) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ∞ω) + 1) z from hz_c2)).2.2
  have hd2z_cont : Continuous (deriv (deriv z)) := hdz_c1.continuous_deriv_one
  have hz_diff : Differentiable ℝ z := hz_c1.differentiable (by norm_num)
  have hdz_diff : Differentiable ℝ (deriv z) := hdz_c1.differentiable (by norm_num)
  have hz_int2 : (∫ q in (0 : ℝ)..L, (deriv (deriv z) q) ^ 2) = (l2NormOnZeroL L g) ^ 2 := by
    rw [l2NormOnZeroL_sq M.pos_L, hz_d2]
    congr 1; ext q; ring
  have hibp_φ : (∫ q in (0 : ℝ)..L, φ q * (-deriv (deriv z) q)) =
      ∫ q in (0 : ℝ)..L, deriv φ q * deriv z q := by
    have hneg_d2 : Function.Periodic (fun q ↦ -deriv (deriv z) q) L := fun q ↦ by
      simp [hz_per.deriv.deriv q]
    have hshift := ((periodic_monopolePotential L Q ψStar).mul hneg_d2).intervalIntegral_add_eq 0 Q
    rw [zero_add] at hshift
    have hshift2 := ((periodic_monopolePotential L Q ψStar).deriv.mul
      hz_per.deriv).intervalIntegral_add_eq Q 0
    rw [zero_add] at hshift2
    change ∫ q in (0 : ℝ)..L, (φ * fun x ↦ -deriv (deriv z) x) q =
      ∫ q in (0 : ℝ)..L, (deriv φ * deriv z) q
    rw [hshift, ← hshift2]
    change ∫ q in Q..(Q + L), φ q * (-deriv (deriv z) q) =
      ∫ q in Q..(Q + L), deriv φ q * deriv z q
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := Q) (b := Q + L) (u := φ) (u' := deriv φ) (v := deriv z) (v' := deriv (deriv z))
      (continuous_monopolePotential M.pos_L Q ψStar).continuousOn hdz_c1.continuous.continuousOn
      (fun x hx ↦ by
        rw [min_eq_left (by linarith [M.pos_L]), max_eq_right (by linarith [M.pos_L])] at hx
        have hx0 : x ∈ Ioo (Q + (0 : ℤ) * L) (Q + ((0 : ℤ) + 1 : ℤ) * L) := by
          push_cast; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hne := ne_add_int_mul_of_mem_Ioo M.pos_L 0 hx0
        rw [deriv_monopolePotential M.pos_L hne]
        exact hasDerivAt_monopolePotential M.pos_L hne)
      (fun x _ ↦ (hdz_diff x).hasDerivAt)
      (intervalIntegrable_deriv_monopolePotential M.pos_L Q ψStar Q (Q + L))
      (hd2z_cont.intervalIntegrable Q (Q + L))
    have hneg : (∫ q in Q..(Q + L), φ q * (-deriv (deriv z) q)) =
        -(∫ q in Q..(Q + L), φ q * deriv (deriv z) q) := by
      have hfn : (fun q ↦ φ q * (-deriv (deriv z) q)) = fun q ↦ -(φ q * deriv (deriv z) q) := by
        ext q; ring
      rw [hfn, intervalIntegral.integral_neg]
    have hφ_perQ : φ (Q + L) = φ Q := periodic_monopolePotential L Q ψStar Q
    rw [hneg, hibp, hφ_perQ, hz_per.deriv Q, sub_self, zero_sub, neg_neg]
  have hibp_φh : (∫ q in (0 : ℝ)..L, φh q * (-deriv (deriv z) q)) =
      ∫ q in (0 : ℝ)..L, deriv φh q * deriv z q := by
    have hsplit_left :
        (∫ q in (0 : ℝ)..L, φh q * (-deriv (deriv z) q)) =
          ∑ i : Fin N, ∫ q in M.nodes i.castSucc..M.nodes i.succ,
            φh q * (-deriv (deriv z) q) :=
      M.integral_zero_to_L_eq_sum_elem
        ((hφh_cont.intervalIntegrable 0 L).mul_continuousOn hd2z_cont.neg.continuousOn)
    have hsplit_right :
        (∫ q in (0 : ℝ)..L, deriv φh q * deriv z q) =
          ∑ i : Fin N, ∫ q in M.nodes i.castSucc..M.nodes i.succ,
            deriv φh q * deriv z q :=
      M.integral_zero_to_L_eq_sum_elem
        ((intervalIntegrable_deriv_of_mem_periodicLagrangeSpace M k hφh_lag 0 L).mul_continuousOn
          hdz_c1.continuous.continuousOn)
    rw [hsplit_left, hsplit_right]
    have hsum_elem : (∑ i : Fin N, ∫ q in M.nodes i.castSucc..M.nodes i.succ,
          φh q * (-deriv (deriv z) q)) =
        (∑ i : Fin N, ∫ q in M.nodes i.castSucc..M.nodes i.succ, deriv φh q * deriv z q) -
          ∑ i : Fin N, (φh (M.nodes i.succ) * deriv z (M.nodes i.succ) -
            φh (M.nodes i.castSucc) * deriv z (M.nodes i.castSucc)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let p := elemPoly M k φh hφh_lag i
      have hp_eq : EqOn φh (fun q ↦ p.eval q) (uIcc (M.nodes i.castSucc) (M.nodes i.succ)) := by
        rw [uIcc_of_le (M.nodes_castSucc_lt_succ i).le]
        intro q hq
        exact (eval_elemPoly_eq_on_elemIcc M k φh hφh_lag i (by rwa [M.elemIcc_def])).symm
      have hdp_ae : ∀ᵐ q ∂volume, q ∈ uIoc (M.nodes i.castSucc) (M.nodes i.succ) →
          deriv φh q = p.derivative.eval q := by
        have hne : ∀ᵐ q ∂volume, q ≠ M.nodes i.succ := by simp [ae_iff]
        filter_upwards [hne] with q hq_ne hq_mem
        rw [uIoc_of_le (M.nodes_castSucc_lt_succ i).le] at hq_mem
        exact deriv_eq_of_mem_elemIoo M k hφh_lag i
          (by rw [M.elemIoo_def]; exact ⟨hq_mem.1, lt_of_le_of_ne hq_mem.2 hq_ne⟩)
      have hleft_congr : (∫ q in M.nodes i.castSucc..M.nodes i.succ,
            φh q * (-deriv (deriv z) q)) =
          -(∫ q in M.nodes i.castSucc..M.nodes i.succ, p.eval q * deriv (deriv z) q) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun q hq ↦ ?_
        have hq' := hp_eq hq
        dsimp only at hq' ⊢
        rw [hq']; ring
      have hright_congr : (∫ q in M.nodes i.castSucc..M.nodes i.succ, deriv φh q * deriv z q) =
          ∫ q in M.nodes i.castSucc..M.nodes i.succ, p.derivative.eval q * deriv z q := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hdp_ae] with q hq hmem
        rw [hq hmem]
      have hmem_l : M.nodes i.castSucc ∈ M.elemIcc i := by
        rw [M.elemIcc_def]; exact ⟨le_rfl, (M.nodes_castSucc_lt_succ i).le⟩
      have hmem_r : M.nodes i.succ ∈ M.elemIcc i := by
        rw [M.elemIcc_def]; exact ⟨(M.nodes_castSucc_lt_succ i).le, le_rfl⟩
      have hibp_i := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (a := M.nodes i.castSucc) (b := M.nodes i.succ)
        (u := fun q ↦ p.eval q) (u' := fun q ↦ p.derivative.eval q)
        (v := deriv z) (v' := deriv (deriv z))
        p.continuous.continuousOn hdz_c1.continuous.continuousOn
        (fun x _ ↦ p.hasDerivAt x) (fun x _ ↦ (hdz_diff x).hasDerivAt)
        (p.derivative.continuous.intervalIntegrable _ _)
        (hd2z_cont.intervalIntegrable _ _)
      rw [hleft_congr, hright_congr, hibp_i,
        eval_elemPoly_eq_on_elemIcc M k φh hφh_lag i hmem_r,
        eval_elemPoly_eq_on_elemIcc M k φh hφh_lag i hmem_l]
      ring
    have htele : (∑ i : Fin N, (φh (M.nodes i.succ) * deriv z (M.nodes i.succ) -
          φh (M.nodes i.castSucc) * deriv z (M.nodes i.castSucc))) = 0 := by
      have haux : ∀ (n : ℕ) (f : Fin (n + 1) → ℝ),
          (∑ i : Fin n, (f i.succ - f i.castSucc)) = f (Fin.last n) - f 0 := by
        intro n f
        induction n with
        | zero => simp
        | succ n ih =>
            rw [Fin.sum_univ_castSucc]
            have hih := ih (fun j ↦ f j.castSucc)
            have h1 : ∀ i : Fin n, i.castSucc.succ = i.succ.castSucc := fun _ ↦ rfl
            simp only [h1]
            have hl : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
            have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
            rw [hl]
            rw [h0] at hih
            linarith [hih]
      have hφh_L : φh L = φh 0 := by simpa using hφh_per 0
      have hz_dL : deriv z L = deriv z 0 := by simpa using hz_per.deriv 0
      rw [haux N (fun j ↦ φh (M.nodes j) * deriv z (M.nodes j)), M.nodes_last, M.nodes_zero,
        hφh_L, hz_dL, sub_self]
    rw [hsum_elem, htele, sub_zero]
  have hdz_memLp : MemLp (deriv z) 2 (volume.restrict (Ioc 0 L)) := by
    obtain ⟨qmax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, M.pos_L.le⟩
      (continuous_norm.comp hdz_c1.continuous).continuousOn
    refine MemLp.of_bound hdz_c1.continuous.measurable.aestronglyMeasurable ‖deriv z qmax‖ ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun q hq ↦ isMaxOn_iff.mp hmax q (Ioc_subset_Icc_self hq)
  have hint_φdz : IntervalIntegrable (fun q ↦ deriv φ q * deriv z q) volume 0 L :=
    intervalIntegrable_deriv_monopolePotential_mul M.pos_L Q ψStar hdz_memLp
  have hint_φhdz : IntervalIntegrable (fun q ↦ deriv φh q * deriv z q) volume 0 L :=
    (intervalIntegrable_deriv_of_mem_periodicLagrangeSpace M k hφh_lag 0 L).mul_continuousOn
      hdz_c1.continuous.continuousOn
  have hnorm_sq : (l2NormOnZeroL L g) ^ 2 =
      ∫ q in (0 : ℝ)..L, (deriv φ q - deriv φh q) * deriv z q := by
    rw [l2NormOnZeroL_sq M.pos_L]
    have hsq_eq : (fun q ↦ (g q) ^ 2) = fun q ↦ g q * (-deriv (deriv z) q) := by
      ext q; rw [hz_d2]; ring
    rw [hsq_eq]
    have hsplit_g : (fun q ↦ g q * (-deriv (deriv z) q)) =
        fun q ↦ φ q * (-deriv (deriv z) q) - φh q * (-deriv (deriv z) q) := by
      ext q; dsimp [g]; ring
    have hint1 : IntervalIntegrable (fun q ↦ φ q * (-deriv (deriv z) q)) volume 0 L :=
      (intervalIntegrable_monopolePotential M.pos_L Q ψStar 0 L).mul_continuousOn
        hd2z_cont.neg.continuousOn
    have hint2 : IntervalIntegrable (fun q ↦ φh q * (-deriv (deriv z) q)) volume 0 L :=
      (hφh_cont.intervalIntegrable 0 L).mul_continuousOn hd2z_cont.neg.continuousOn
    rw [hsplit_g, intervalIntegral.integral_sub hint1 hint2, hibp_φ, hibp_φh]
    have hsub_d : (fun q ↦ (deriv φ q - deriv φh q) * deriv z q) =
        fun q ↦ deriv φ q * deriv z q - deriv φh q * deriv z q := by
      ext q; ring
    rw [hsub_d, intervalIntegral.integral_sub hint_φdz hint_φhdz]
  let Iz := nodalInterpP1 M z
  have hz_eq0L : z L = z 0 := by simpa using hz_per 0
  have hIz_mem1 : Iz ∈ periodicLagrangeSpace M 1 :=
    nodalInterpP1_mem_periodicLagrangeSpace M hz_eq0L
  let w := subMean L Iz
  have hw_mem : w ∈ periodicCGSpace M k :=
    periodicCGSpace_mono M hk (subMean_mem_periodicCGSpace M 1 hIz_mem1)
  have hw_lag := (mem_periodicCGSpace_iff.mp hw_mem).1
  have hdw_eq : deriv w = deriv Iz := by
    ext q
    rw [show w = fun x ↦ Iz x - (1 / L) * ∫ s in (0 : ℝ)..L, Iz s from funext (subMean_def L Iz)]
    exact deriv_sub_const _
  have hint_φdw : IntervalIntegrable (fun q ↦ deriv φ q * deriv w q) volume 0 L :=
    intervalIntegrable_deriv_monopolePotential_mul M.pos_L Q ψStar
      (memLp_two_deriv_of_mem_periodicLagrangeSpace M k hw_lag)
  have hint_φhdw : IntervalIntegrable (fun q ↦ deriv φh q * deriv w q) volume 0 L :=
    intervalIntegrable_deriv_mul_deriv_of_mem_periodicLagrangeSpace M k hφh_lag hw_lag 0 L
  have hint_edw : IntervalIntegrable (fun q ↦ (deriv φ q - deriv φh q) * deriv w q) volume 0 L := by
    have hsub_d : (fun q ↦ (deriv φ q - deriv φh q) * deriv w q) =
        fun q ↦ deriv φ q * deriv w q - deriv φh q * deriv w q := by
      ext q; ring
    rw [hsub_d]
    exact hint_φdw.sub hint_φhdw
  have hint_edz : IntervalIntegrable (fun q ↦ (deriv φ q - deriv φh q) * deriv z q) volume 0 L := by
    have hsub_d : (fun q ↦ (deriv φ q - deriv φh q) * deriv z q) =
        fun q ↦ deriv φ q * deriv z q - deriv φh q * deriv z q := by
      ext q; ring
    rw [hsub_d]
    exact hint_φdz.sub hint_φhdz
  have hint_ediff : IntervalIntegrable
      (fun q ↦ (deriv φ q - deriv φh q) * (deriv z q - deriv Iz q)) volume 0 L := by
    rw [← hdw_eq]
    have hsub_d : (fun q ↦ (deriv φ q - deriv φh q) * (deriv z q - deriv w q)) =
        fun q ↦ (deriv φ q - deriv φh q) * deriv z q - (deriv φ q - deriv φh q) * deriv w q := by
      ext q; ring
    rw [hsub_d]
    exact hint_edz.sub hint_edw
  have hnorm_sub : (l2NormOnZeroL L g) ^ 2 =
      ∫ q in (0 : ℝ)..L, (deriv φ q - deriv φh q) * (deriv z q - deriv Iz q) := by
    rw [hnorm_sq]
    have hsub_eq : (fun q ↦ (deriv φ q - deriv φh q) * (deriv z q - deriv Iz q)) =
        fun q ↦ (deriv φ q - deriv φh q) * deriv z q - (deriv φ q - deriv φh q) * deriv w q := by
      ext q; rw [hdw_eq]; ring
    rw [hsub_eq, intervalIntegral.integral_sub hint_edz hint_edw,
      monopole_galerkin_orthogonality M k Q ψStar hw_mem, sub_zero]
  have hint_e2 : IntervalIntegrable (fun q ↦ (deriv φ q - deriv φh q) ^ 2) volume 0 L := by
    have h1 := intervalIntegrable_sq_deriv_monopolePotential M.pos_L Q ψStar 0 L
    have h2 : IntervalIntegrable (fun q ↦ (deriv φh q) ^ 2) volume 0 L := by
      simpa [sq] using intervalIntegrable_deriv_mul_deriv_of_mem_periodicLagrangeSpace M k
        hφh_lag hφh_lag 0 L
    have h12 : IntervalIntegrable (fun q ↦ deriv φ q * deriv φh q) volume 0 L :=
      intervalIntegrable_deriv_monopolePotential_mul M.pos_L Q ψStar
        (memLp_two_deriv_of_mem_periodicLagrangeSpace M k hφh_lag)
    have hexp : (fun q ↦ (deriv φ q - deriv φh q) ^ 2) =
        fun q ↦ ((deriv φ q) ^ 2 - 2 * (deriv φ q * deriv φh q)) + (deriv φh q) ^ 2 := by
      ext q; ring
    rw [hexp]
    exact (h1.sub (h12.const_mul 2)).add h2
  have hint_dz2 : IntervalIntegrable (fun q ↦ (deriv z q - deriv Iz q) ^ 2) volume 0 L := by
    have h1 : IntervalIntegrable (fun q ↦ (deriv z q) ^ 2) volume 0 L :=
      (hdz_c1.continuous.pow 2).intervalIntegrable 0 L
    have h2 : IntervalIntegrable (fun q ↦ (deriv Iz q) ^ 2) volume 0 L := by
      simpa [sq] using intervalIntegrable_deriv_mul_deriv_of_mem_periodicLagrangeSpace M 1
        hIz_mem1 hIz_mem1 0 L
    have h12 : IntervalIntegrable (fun q ↦ deriv z q * deriv Iz q) volume 0 L := by
      have h0 := (intervalIntegrable_deriv_of_mem_periodicLagrangeSpace M 1 hIz_mem1 0 L
        ).continuousOn_mul hdz_c1.continuous.continuousOn
      simpa [mul_comm] using h0
    have hexp : (fun q ↦ (deriv z q - deriv Iz q) ^ 2) =
        fun q ↦ ((deriv z q) ^ 2 - 2 * (deriv z q * deriv Iz q)) + (deriv Iz q) ^ 2 := by
      ext q; ring
    rw [hexp]
    exact (h1.sub (h12.const_mul 2)).add h2
  have hcs := abs_integral_mul_le_l2 M.pos_L.le hint_e2 hint_dz2 hint_ediff
  rw [← hnorm_sub, abs_of_nonneg (sq_nonneg _)] at hcs
  have hh1 : Real.sqrt (∫ q in (0 : ℝ)..L, (deriv φ q - deriv φh q) ^ 2) ≤
      Real.sqrt 2 * M.meshSize ^ (1 / 2 : ℝ) * |ψStar| :=
    monopole_h1_error_le M hk hQ ψStar
  have hdual : Real.sqrt (∫ q in (0 : ℝ)..L, (deriv z q - deriv Iz q) ^ 2) ≤
      M.meshSize * l2NormOnZeroL L g := by
    have hle := nodalInterpP1_c2_h1_error_le M hz_c2 hz_per
    rw [hz_int2] at hle
    have hsqrt := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq M.meshSize_pos.le,
      Real.sqrt_sq hg_pos.le] at hsqrt
  have hprod : (l2NormOnZeroL L g) ^ 2 ≤
      (Real.sqrt 2 * M.meshSize ^ (1 / 2 : ℝ) * |ψStar|) * (M.meshSize * l2NormOnZeroL L g) :=
    hcs.trans (mul_le_mul hh1 hdual (Real.sqrt_nonneg _) (by
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg M.meshSize_pos.le _))
        (abs_nonneg _)))
  have hcancel : l2NormOnZeroL L g ≤
      Real.sqrt 2 * M.meshSize ^ (1 / 2 : ℝ) * |ψStar| * M.meshSize := by
    have hmul : l2NormOnZeroL L g * l2NormOnZeroL L g ≤
        (Real.sqrt 2 * M.meshSize ^ (1 / 2 : ℝ) * |ψStar| * M.meshSize) * l2NormOnZeroL L g := by
      linarith [sq (l2NormOnZeroL L g)]
    exact le_of_mul_le_mul_right hmul hg_pos
  have hrpow : M.meshSize ^ (1 / 2 : ℝ) * M.meshSize = M.meshSize ^ (3 / 2 : ℝ) := by
    calc M.meshSize ^ (1 / 2 : ℝ) * M.meshSize
        = M.meshSize ^ (1 / 2 : ℝ) * M.meshSize ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = M.meshSize ^ ((1 / 2 : ℝ) + 1) := (Real.rpow_add M.meshSize_pos _ _).symm
      _ = M.meshSize ^ (3 / 2 : ℝ) := by norm_num
  calc l2NormOnZeroL L g
      ≤ Real.sqrt 2 * (M.meshSize ^ (1 / 2 : ℝ) * M.meshSize) * |ψStar| := by linarith
    _ = Real.sqrt 2 * M.meshSize ^ (3 / 2 : ℝ) * |ψStar| := by rw [hrpow]

end Papers.arxiv_2605_21794
