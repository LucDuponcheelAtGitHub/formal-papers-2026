module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irshadullah Khan, Bilal Khan, "A
   Quadratic-Form Representation of the Scalar Casimir Trace from Codimension-Three Riesz
   Reduction", arXiv:2605.06693 (v1), https://arxiv.org/abs/2605.06693. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2605_06693.Defs
public import Papers.arxiv_2605_06693.StochasticTrace

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Papers.arxiv_2605_06693.ParallelPlatesHeat

/-!
# Scalar Parallel-Plate Casimir Benchmark and Zeta Continuation

Formalization of Section 7 (`sec:parallel-plates`) and Appendix A (`app:parallel-zeta`) of
`arXiv:2605.06693v1` (*A Quadratic-Form Representation of the Scalar Casimir Trace from
Codimension-Three Riesz Reduction*):
- Finite lateral box $B_{L,a} = \mathbb{T}_L^2 \times [0, a]$ with Dirichlet eigenvalues
  `plateEigenvalue` ($\lambda_{\mathbf{m},n}$) and heat-regularized stochastic Casimir trace
  `finiteBoxCasimirTrace` ($\mathbb{E}[U_\tau]$).
- Bridge to `StochasticTrace` (`plate_stochastic_trace_identity`, `plate_renormalized_equality`).
- Zeta-regularized large-area expression `plateZetaExpression` ($E(s)/A$), two-dimensional
  transverse momentum integral identity, evaluation in the convergence region $\mathrm{Re}(s) > 2$,
  and analytic continuation to $s = 0$ via $\Gamma(-3/2)/\Gamma(-1/2) = -2/3$ and
  $\zeta(-3) = 1/120$.
- Large-area ($L \to \infty$) heat-regulated limit `largeAreaRegulatedCasimirPerArea` and its
  $\tau \to 0^+$ finite-part evaluation `finitePart_largeAreaRegulatedCasimirPerArea` agreeing with
  `scalarCasimirPerArea` and `plateZetaExpression ... 0`.
- Large-area scalar Casimir energy per unit area `scalarCasimirPerArea`, $N$-channel scaling
  `multiChannelCasimirPerArea`, two-channel specialization ($N = 2$), and $A = n^2 a^2$ area
  normalization.

## Main declarations

- `Papers.arxiv_2605_06693.plateEigenvalue`, `plateEigenvalue_pos`,
  `summable_exp_neg_plateEigenvalue`, `summable_finiteBoxCasimirTerm`, `finiteBoxCasimirTrace`
- `Papers.arxiv_2605_06693.plate_stochastic_trace_identity`, `plate_renormalized_equality`
- `Papers.arxiv_2605_06693.plateZetaExpression`, `plate_dimensional_integral_two`,
  `plate_zeta_sum_eq_re`, `complexGamma_neg_three_half_div_neg_one_half`,
  `riemannZeta_neg_three`, `plateZetaExpression_zero`
- `Papers.arxiv_2605_06693.scalarCasimirPerArea`, `multiChannelCasimirPerArea`,
  `multiChannelCasimirPerArea_eq`, `twoChannelCasimirPerArea_eq`,
  `multiChannelCasimir_area_norm`, `twoChannelCasimir_area_norm`
- `Papers.arxiv_2605_06693.largeAreaRegulatedCasimirPerArea`,
  `tendsto_finiteBoxCasimirTrace_div_sq`, `plateFinitePartPrescription`,
  `finitePart_largeAreaRegulatedCasimirPerArea`,
  `finitePart_largeAreaRegulatedCasimirPerArea_eq_zeta_zero`

## Source correspondence

Corresponds to `brane_reisz_v18__1_.tex` (`arXiv:2605.06693v1`):
- Section 7.1 (`Finite lateral box`): `plateEigenvalue` (`eq:plate-eigenvalues`),
  `finiteBoxCasimirTrace` (`eq:finite-box-trace`), `plate_stochastic_trace_identity`.
- Section 7.2 (`Large-area scalar result`): `scalarCasimirPerArea`
  (`eq:scalar-casimir-per-area`, `eq:expected-stochastic-per-area-scalar`),
  `tendsto_finiteBoxCasimirTrace_div_sq`, `finitePart_largeAreaRegulatedCasimirPerArea`,
  `multiChannelCasimirPerArea_eq` (`eq:expected-stochastic-per-area-N`),
  `twoChannelCasimirPerArea_eq` (`eq:two-channel-plate-energy`).
- Section 7.3 (`The A = n^2 a^2 normalization`): `multiChannelCasimir_area_norm`
  (`eq:expected-stochastic-n-a`), `twoChannelCasimir_area_norm`
  (`eq:expected-stochastic-two-channel-na`).
- Appendix A: `plate_dimensional_integral_two`
  (`eq:dimensional-integral` at $d = 2$), `plateZetaExpression` and
  `plate_zeta_sum_eq_re` (`eq:zeta-regularized-plate`–`eq:plate-zeta-expression`),
  `complexGamma_neg_three_half_div_neg_one_half`, `riemannZeta_neg_three`, and
  `plateZetaExpression_zero` (`eq:scalar-plate-result-app`).

## Formalization Notes

None.
-/

public section

open Complex Filter MeasureTheory Set Topology

namespace Papers.arxiv_2605_06693

/-! ### 1. Finite Lateral Box Spectrum and Heat-Regulated Casimir Trace -/

/-- Eigenvalue $\lambda_{\mathbf{m},n} = (2\pi/L)^2 |\mathbf{m}|^2 + (\pi(n+1)/a)^2$ of the
Dirichlet–periodic Laplacian $-\Delta_{\mathbb{T}_L^2} - \partial_z^2$ on
$B_{L,a} = \mathbb{T}_L^2 \times [0, a]$, indexed by $\mathbf{m} \in \mathbb{Z}^2$ and
$n + 1 \in \mathbb{N}_+$. -/
@[expose] noncomputable def plateEigenvalue (L a : ℝ) (m : Fin 2 → ℤ) (n : ℕ) : ℝ :=
  (2 * Real.pi / L) ^ 2 * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2) +
    (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2

theorem plateEigenvalue_def (L a : ℝ) (m : Fin 2 → ℤ) (n : ℕ) :
    plateEigenvalue L a m n =
      (2 * Real.pi / L) ^ 2 * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2) +
        (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2 :=
  rfl

/-- Lower spectral bound $\lambda_{\mathbf{m},n} \ge (\pi / a)^2$ for $L > 0$ and $a > 0$. -/
theorem plateEigenvalue_pos {L a : ℝ} (_hL : 0 < L) (ha : 0 < a) (m : Fin 2 → ℤ) (n : ℕ) :
    (Real.pi / a) ^ 2 ≤ plateEigenvalue L a m n := by
  rw [plateEigenvalue_def]
  have hlat : 0 ≤ (2 * Real.pi / L) ^ 2 * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2) := by positivity
  have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hdiv : Real.pi / a ≤ Real.pi * ((n + 1 : ℕ) : ℝ) / a := by
    gcongr
    nlinarith [Real.pi_pos]
  have hsq : (Real.pi / a) ^ 2 ≤ (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2 := by
    gcongr
  linarith

/-- Strict positivity $0 < \lambda_{\mathbf{m},n}$ for $L > 0$ and $a > 0$. -/
theorem plateEigenvalue_strictPos {L a : ℝ} (hL : 0 < L) (ha : 0 < a) (m : Fin 2 → ℤ) (n : ℕ) :
    0 < plateEigenvalue L a m n :=
  lt_of_lt_of_le (by positivity) (plateEigenvalue_pos hL ha m n)

private lemma summable_exp_neg_mul_int_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ ↦ Real.exp (-c * (k : ℝ) ^ 2)) := by
  have hx : 0 < c / Real.pi := div_pos hc Real.pi_pos
  refine (HurwitzZeta.hasSum_int_evenKernel (0 : ℝ) hx).summable.congr fun k ↦ ?_
  congr 1
  simp only [add_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Summability of the heat-kernel trace $\sum_{\mathbf{m} \in \mathbb{Z}^2, n \in \mathbb{N}}
e^{-\tau \lambda_{\mathbf{m},n}}$ on $B_{L,a}$ for $L, a, \tau > 0$. -/
theorem summable_exp_neg_plateEigenvalue {L a τ : ℝ} (hL : 0 < L) (ha : 0 < a) (hτ : 0 < τ) :
    Summable (fun p : (Fin 2 → ℤ) × ℕ ↦ Real.exp (-τ * plateEigenvalue L a p.1 p.2)) := by
  have hc1 : 0 < τ * (2 * Real.pi / L) ^ 2 := by positivity
  have hc2 : 0 < τ * (Real.pi / a) ^ 2 := by positivity
  have h1 := summable_exp_neg_mul_int_sq hc1
  have h2 := ((summable_nat_add_iff 1).mpr
    ((summable_exp_neg_mul_int_sq hc2).comp_injective Nat.cast_injective))
  have h12 : Summable (fun q : ℤ × ℤ ↦
      Real.exp (-(τ * (2 * Real.pi / L) ^ 2) * (q.1 : ℝ) ^ 2) *
        Real.exp (-(τ * (2 * Real.pi / L) ^ 2) * (q.2 : ℝ) ^ 2)) :=
    h1.mul_of_nonneg h1 (fun _ ↦ Real.exp_nonneg _) (fun _ ↦ Real.exp_nonneg _)
  have h123 : Summable (fun r : (ℤ × ℤ) × ℕ ↦
      (Real.exp (-(τ * (2 * Real.pi / L) ^ 2) * (r.1.1 : ℝ) ^ 2) *
        Real.exp (-(τ * (2 * Real.pi / L) ^ 2) * (r.1.2 : ℝ) ^ 2)) *
        Real.exp (-(τ * (Real.pi / a) ^ 2) * (((r.2 + 1 : ℕ) : ℤ) : ℝ) ^ 2)) :=
    h12.mul_of_nonneg h2
      (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      (fun _ ↦ Real.exp_nonneg _)
  let e : ((Fin 2 → ℤ) × ℕ) ≃ ((ℤ × ℤ) × ℕ) :=
    { toFun := fun p ↦ ((p.1 0, p.1 1), p.2)
      invFun := fun r ↦ (![r.1.1, r.1.2], r.2)
      left_inv := fun p ↦ by
        ext i
        · fin_cases i <;> rfl
        · rfl
      right_inv := fun r ↦ by
        rcases r with ⟨⟨a₀, a₁⟩, n⟩
        rfl }
  refine (e.summable_iff.mpr h123).congr fun p ↦ ?_
  change (Real.exp (-(τ * (2 * Real.pi / L) ^ 2) * (p.1 0 : ℝ) ^ 2) *
        Real.exp (-(τ * (2 * Real.pi / L) ^ 2) * (p.1 1 : ℝ) ^ 2)) *
        Real.exp (-(τ * (Real.pi / a) ^ 2) * (((p.2 + 1 : ℕ) : ℤ) : ℝ) ^ 2) =
      Real.exp (-τ * plateEigenvalue L a p.1 p.2)
  rw [← Real.exp_add, ← Real.exp_add, plateEigenvalue_def]
  congr 1
  push_cast
  ring

/-- Summability of the heat-regulated Casimir trace summand
$\lambda_{\mathbf{m},n}^{1/2} e^{-\tau \lambda_{\mathbf{m},n}}$ for $L, a, \tau > 0$. -/
theorem summable_finiteBoxCasimirTerm {L a τ : ℝ} (hL : 0 < L) (ha : 0 < a) (hτ : 0 < τ) :
    Summable (fun p : (Fin 2 → ℤ) × ℕ ↦
      (plateEigenvalue L a p.1 p.2) ^ (1 / 2 : ℝ) *
        Real.exp (-τ * plateEigenvalue L a p.1 p.2)) := by
  have hhalf : 0 < τ / 2 := half_pos hτ
  refine Summable.of_nonneg_of_le
    (fun p ↦ mul_nonneg (Real.rpow_nonneg (plateEigenvalue_strictPos hL ha p.1 p.2).le _)
      (Real.exp_nonneg _))
    (fun p ↦ ?_)
    ((summable_exp_neg_plateEigenvalue hL ha hhalf).mul_left (1 + (τ / 2)⁻¹))
  set x := plateEigenvalue L a p.1 p.2
  have hx : 0 ≤ x := (plateEigenvalue_strictPos hL ha p.1 p.2).le
  have hrpow : x ^ (1 / 2 : ℝ) ≤ 1 + x := by
    rw [← Real.sqrt_eq_rpow]
    nlinarith [Real.sqrt_nonneg x, Real.sq_sqrt hx]
  have hx_exp : x ≤ (τ / 2)⁻¹ * Real.exp ((τ / 2) * x) := by
    have h1 := Real.add_one_le_exp ((τ / 2) * x)
    have h2 : (τ / 2) * x ≤ Real.exp ((τ / 2) * x) := by linarith
    have hinv : 0 < (τ / 2)⁻¹ := inv_pos.mpr hhalf
    calc
      x = (τ / 2)⁻¹ * ((τ / 2) * x) := by field_simp
      _ ≤ (τ / 2)⁻¹ * Real.exp ((τ / 2) * x) := mul_le_mul_of_nonneg_left h2 hinv.le
  have hexp_split : Real.exp (-τ * x) = Real.exp (-(τ / 2) * x) * Real.exp (-(τ / 2) * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hprod : Real.exp ((τ / 2) * x) * Real.exp (-(τ / 2) * x) = 1 := by
    rw [← Real.exp_add]
    simp
  have hle1 : Real.exp (-(τ / 2) * x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  calc
    x ^ (1 / 2 : ℝ) * Real.exp (-τ * x)
        ≤ (1 + x) * Real.exp (-τ * x) :=
      mul_le_mul_of_nonneg_right hrpow (Real.exp_nonneg _)
    _ = Real.exp (-(τ / 2) * x) * Real.exp (-(τ / 2) * x) +
          x * (Real.exp (-(τ / 2) * x) * Real.exp (-(τ / 2) * x)) := by
      rw [hexp_split]
      ring
    _ ≤ 1 * Real.exp (-(τ / 2) * x) +
          ((τ / 2)⁻¹ * Real.exp ((τ / 2) * x)) *
            (Real.exp (-(τ / 2) * x) * Real.exp (-(τ / 2) * x)) := by
      gcongr
    _ = (1 + (τ / 2)⁻¹) * Real.exp (-(τ / 2) * x) := by
      calc
        1 * Real.exp (-(τ / 2) * x) +
            ((τ / 2)⁻¹ * Real.exp ((τ / 2) * x)) *
              (Real.exp (-(τ / 2) * x) * Real.exp (-(τ / 2) * x))
            = Real.exp (-(τ / 2) * x) +
                (τ / 2)⁻¹ * (Real.exp ((τ / 2) * x) * Real.exp (-(τ / 2) * x)) *
                  Real.exp (-(τ / 2) * x) := by ring
        _ = (1 + (τ / 2)⁻¹) * Real.exp (-(τ / 2) * x) := by rw [hprod]; ring

/-- Heat-regulated stochastic Casimir trace
$\mathbb{E}[U_\tau] = \frac{\hbar c}{2} \sum_{\mathbf{m} \in \mathbb{Z}^2} \sum_{n=1}^\infty
\lambda_{\mathbf{m},n}^{1/2} e^{-\tau \lambda_{\mathbf{m},n}}$ on the finite lateral box
$B_{L,a} = \mathbb{T}_L^2 \times [0, a]$. -/
@[expose] noncomputable def finiteBoxCasimirTrace (hbar c L a τ : ℝ) : ℝ :=
  (hbar * c / 2) *
    ∑' p : (Fin 2 → ℤ) × ℕ,
      (plateEigenvalue L a p.1 p.2) ^ (1 / 2 : ℝ) *
        Real.exp (-τ * plateEigenvalue L a p.1 p.2)

theorem finiteBoxCasimirTrace_def (hbar c L a τ : ℝ) :
    finiteBoxCasimirTrace hbar c L a τ =
      (hbar * c / 2) *
        ∑' p : (Fin 2 → ℤ) × ℕ,
          (plateEigenvalue L a p.1 p.2) ^ (1 / 2 : ℝ) *
            Real.exp (-τ * plateEigenvalue L a p.1 p.2) :=
  rfl

/-! ### 2. Appendix A: Zeta-Regularized Large-Area Derivation -/

/-- Zeta-regularized parallel-plate energy per unit area
$\frac{E(s)}{A} = \frac{\hbar c}{2} \mu^{2s} \frac{1}{4\pi}
\frac{\Gamma(s - 3/2)}{\Gamma(s - 1/2)} \left(\frac{\pi}{a}\right)^{3 - 2s} \zeta(2s - 3)$
(`eq:plate-zeta-expression`). -/
@[expose] noncomputable def plateZetaExpression (hbar c mu a : ℝ) (s : ℂ) : ℂ :=
  ((hbar * c / 2 : ℝ) : ℂ) * (mu : ℂ) ^ (2 * s) * ((1 / (4 * Real.pi) : ℝ) : ℂ) *
    (Complex.Gamma (s - 3 / 2) / Complex.Gamma (s - 1 / 2)) *
    (((Real.pi / a : ℝ) : ℂ)) ^ (3 - 2 * s) * riemannZeta (2 * s - 3)

theorem plateZetaExpression_def (hbar c mu a : ℝ) (s : ℂ) :
    plateZetaExpression hbar c mu a s =
      ((hbar * c / 2 : ℝ) : ℂ) * (mu : ℂ) ^ (2 * s) * ((1 / (4 * Real.pi) : ℝ) : ℂ) *
        (Complex.Gamma (s - 3 / 2) / Complex.Gamma (s - 1 / 2)) *
        (((Real.pi / a : ℝ) : ℂ)) ^ (3 - 2 * s) * riemannZeta (2 * s - 3) :=
  rfl

/-- Schwinger proper-time representation
$a^{-s} = \Gamma(s)^{-1} \int_0^\infty t^{s-1} e^{-t a}\,dt$ for $s > 0$ and $a > 0$. -/
private lemma plate_schwinger_rpow_identity {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    a ^ (-s) = (Real.Gamma s)⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-t * a) := by
  have hint : ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-t * a) = a ^ (-s) * Real.Gamma s := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := s - 1) (b := a)
      zero_lt_one (by linarith) ha
    have hcongr : ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-t * a) =
        ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-a * t ^ (1 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [Real.rpow_one]
      congr 2
      ring
    rw [hcongr, h]
    have hq : (s - 1 + 1) / (1 : ℝ) = s := by ring
    have hq' : -(s - 1 + 1) / (1 : ℝ) = -s := by ring
    rw [hq, hq']
    ring
  rw [hint]
  have hG : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  field_simp

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi' {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t * a)) (Ioi (0 : ℝ)) := by
  have h0 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := s - 1) (b := a)
    (by linarith) zero_lt_one ha
  refine h0.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_one]
  congr 2
  ring

private lemma gaussian_fin2_integral {t : ℝ} (ht : 0 < t) :
    ∫ x : Fin 2 → ℝ, Real.exp (-t * (x 0 ^ 2 + x 1 ^ 2)) = Real.pi / t := by
  have heq : (fun x : Fin 2 → ℝ ↦ Real.exp (-t * (x 0 ^ 2 + x 1 ^ 2))) =
      fun x : Fin 2 → ℝ ↦ ∏ i : Fin 2, Real.exp (-t * (x i) ^ 2) := by
    ext x
    rw [Fin.prod_univ_two, ← Real.exp_add]
    congr 1
    ring
  rw [heq, integral_fintype_prod_volume_eq_pow (fun u : ℝ ↦ Real.exp (-t * u ^ 2)),
    integral_gaussian t, Fintype.card_fin, Real.sq_sqrt (by positivity)]

/-- Two-dimensional dimensional momentum integral (`eq:dimensional-integral` at $d = 2$):
for $m > 0$ and $\nu > 1$,
$\int_{\mathbb{R}^2} \frac{d^2 k}{(2\pi)^2} (\|k\|^2 + m^2)^{-\nu}
= \frac{1}{4\pi} \frac{\Gamma(\nu - 1)}{\Gamma(\nu)} (m^2)^{1 - \nu}$. -/
theorem plate_dimensional_integral_two {m ν : ℝ} (hm : 0 < m) (hν : 1 < ν) :
    ∫ k : EuclideanSpace ℝ (Fin 2),
        ((2 * Real.pi) ^ 2)⁻¹ * (‖k‖ ^ 2 + m ^ 2) ^ (-ν) =
      (1 / (4 * Real.pi)) * (Real.Gamma (ν - 1) / Real.Gamma ν) * (m ^ 2) ^ (1 - ν) := by
  have hν_pos : 0 < ν := by linarith
  have hν1_pos : 0 < ν - 1 := sub_pos.mpr hν
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
  have hG_pos : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν_pos
  have hG1_pos : 0 < Real.Gamma (ν - 1) := Real.Gamma_pos_of_pos hν1_pos
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  rw [← hmp.integral_comp' (fun k : EuclideanSpace ℝ (Fin 2) ↦
    ((2 * Real.pi) ^ 2)⁻¹ * (‖k‖ ^ 2 + m ^ 2) ^ (-ν))]
  have hnorm : ∀ x : Fin 2 → ℝ,
      ‖MeasurableEquiv.toLp 2 (Fin 2 → ℝ) x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    intro x
    rw [MeasurableEquiv.coe_toLp, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm]
  let f : (Fin 2 → ℝ) × ℝ → ℝ := fun p ↦
    ((2 * Real.pi) ^ 2)⁻¹ * (Real.Gamma ν)⁻¹ *
      (p.2 ^ (ν - 1) * Real.exp (-p.2 * (p.1 0 ^ 2 + p.1 1 ^ 2 + m ^ 2)))
  have hf_meas : Measurable f := by
    unfold f
    fun_prop
  have hlhs : ∀ x : Fin 2 → ℝ,
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f (x, t)) =
        ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹ * (x 0 ^ 2 + x 1 ^ 2 + m ^ 2) ^ (-ν)) := by
    intro x
    have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 + m ^ 2 := by positivity
    have hint : IntegrableOn (fun t ↦ f (x, t)) (Ioi (0 : ℝ)) :=
      (integrableOn_rpow_mul_exp_neg_mul_Ioi' hν_pos hpos).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint]
    · congr 1
      dsimp only [f]
      rw [integral_const_mul, plate_schwinger_rpow_identity hν_pos hpos]
      ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      dsimp only [f]
      positivity
  have hrhs : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : Fin 2 → ℝ, ENNReal.ofReal (f (x, t)) =
      ENNReal.ofReal ((1 / (4 * Real.pi)) * (Real.Gamma (ν - 1) / Real.Gamma ν) *
        (m ^ 2) ^ (1 - ν)) := by
    have hinner : ∀ t ∈ Ioi (0 : ℝ),
        ∫⁻ x : Fin 2 → ℝ, ENNReal.ofReal (f (x, t)) =
          ENNReal.ofReal (((1 / (4 * Real.pi)) * (Real.Gamma ν)⁻¹) *
            (t ^ (ν - 1 - 1) * Real.exp (-t * m ^ 2))) := by
      intro t (ht : 0 < t)
      have heq_x : (fun x : Fin 2 → ℝ ↦ f (x, t)) =
          fun x ↦ (((2 * Real.pi) ^ 2)⁻¹ * (Real.Gamma ν)⁻¹ *
            t ^ (ν - 1) * Real.exp (-t * m ^ 2)) *
            Real.exp (-t * (x 0 ^ 2 + x 1 ^ 2)) := by
        ext x
        dsimp only [f]
        have hexp : Real.exp (-t * (x 0 ^ 2 + x 1 ^ 2 + m ^ 2)) =
            Real.exp (-t * m ^ 2) * Real.exp (-t * (x 0 ^ 2 + x 1 ^ 2)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp]
        ring
      have hint_x : Integrable (fun x : Fin 2 → ℝ ↦ f (x, t)) := by
        rw [heq_x]
        have hprod : Integrable (fun x : Fin 2 → ℝ ↦ ∏ i : Fin 2, Real.exp (-t * (x i) ^ 2)) :=
          Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq ht
        have hcongr_int : Integrable (fun x : Fin 2 → ℝ ↦ Real.exp (-t * (x 0 ^ 2 + x 1 ^ 2))) := by
          refine hprod.congr (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [Fin.prod_univ_two, ← Real.exp_add]
          congr 1
          ring
        exact hcongr_int.const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_x
        (Eventually.of_forall fun x ↦ by dsimp only [f]; positivity)]
      congr 1
      rw [heq_x, integral_const_mul, gaussian_fin2_integral ht]
      have ht_pow : t ^ (ν - 1) * t⁻¹ = t ^ (ν - 1 - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add ht]
        congr 1
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      calc
        ((2 * Real.pi) ^ 2)⁻¹ * (Real.Gamma ν)⁻¹ * t ^ (ν - 1) * Real.exp (-t * m ^ 2) *
            (Real.pi / t)
            = (1 / (4 * Real.pi)) * (Real.Gamma ν)⁻¹ * (t ^ (ν - 1) * t⁻¹) *
                Real.exp (-t * m ^ 2) := by
          field_simp
          ring
        _ = (1 / (4 * Real.pi)) * (Real.Gamma ν)⁻¹ *
              (t ^ (ν - 1 - 1) * Real.exp (-t * m ^ 2)) := by
          rw [ht_pow]
          ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    have hint_t : IntegrableOn (fun t : ℝ ↦
        ((1 / (4 * Real.pi)) * (Real.Gamma ν)⁻¹) *
          (t ^ (ν - 1 - 1) * Real.exp (-t * m ^ 2))) (Ioi (0 : ℝ)) :=
      (integrableOn_rpow_mul_exp_neg_mul_Ioi' hν1_pos hm2).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t]
    · congr 1
      have hschw := plate_schwinger_rpow_identity hν1_pos hm2
      rw [integral_const_mul]
      have hG1 : Real.Gamma (ν - 1) ≠ 0 := hG1_pos.ne'
      have hsub : 1 / (4 * Real.pi) * (Real.Gamma ν)⁻¹ *
            ∫ t in Ioi (0 : ℝ), t ^ (ν - 1 - 1) * Real.exp (-t * m ^ 2) =
          1 / (4 * Real.pi) * (Real.Gamma (ν - 1) / Real.Gamma ν) *
            ((Real.Gamma (ν - 1))⁻¹ *
              ∫ t in Ioi (0 : ℝ), t ^ (ν - 1 - 1) * Real.exp (-t * m ^ 2)) := by
        set J : ℝ := ∫ t in Ioi (0 : ℝ), t ^ (ν - 1 - 1) * Real.exp (-t * m ^ 2)
        field_simp
      rw [hsub, ← hschw, show -(ν - 1) = 1 - ν by ring]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      positivity
  have htonelli : ∫⁻ x : Fin 2 → ℝ,
      ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹ * (x 0 ^ 2 + x 1 ^ 2 + m ^ 2) ^ (-ν)) =
      ENNReal.ofReal ((1 / (4 * Real.pi)) * (Real.Gamma (ν - 1) / Real.Gamma ν) *
        (m ^ 2) ^ (1 - ν)) := by
    calc
      ∫⁻ x : Fin 2 → ℝ,
          ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹ * (x 0 ^ 2 + x 1 ^ 2 + m ^ 2) ^ (-ν))
          = ∫⁻ x : Fin 2 → ℝ, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f (x, t)) :=
        lintegral_congr fun x ↦ (hlhs x).symm
      _ = ∫⁻ p : (Fin 2 → ℝ) × ℝ, ENNReal.ofReal (f p)
            ∂(volume.prod (volume.restrict (Ioi (0 : ℝ)))) :=
        (lintegral_prod (fun p ↦ ENNReal.ofReal (f p)) hf_meas.ennreal_ofReal.aemeasurable).symm
      _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : Fin 2 → ℝ, ENNReal.ofReal (f (x, t)) :=
        lintegral_prod_symm _ hf_meas.ennreal_ofReal.aemeasurable
      _ = ENNReal.ofReal ((1 / (4 * Real.pi)) * (Real.Gamma (ν - 1) / Real.Gamma ν) *
            (m ^ 2) ^ (1 - ν)) := hrhs
  have hnonneg : ∀ᵐ x : Fin 2 → ℝ,
      0 ≤ ((2 * Real.pi) ^ 2)⁻¹ * (x 0 ^ 2 + x 1 ^ 2 + m ^ 2) ^ (-ν) :=
    Eventually.of_forall fun x ↦ by positivity
  have haes : AEStronglyMeasurable
      (fun x : Fin 2 → ℝ ↦ ((2 * Real.pi) ^ 2)⁻¹ * (x 0 ^ 2 + x 1 ^ 2 + m ^ 2) ^ (-ν)) volume := by
    have hcont : Continuous (fun x : Fin 2 → ℝ ↦
        ((2 * Real.pi) ^ 2)⁻¹ * (x 0 ^ 2 + x 1 ^ 2 + m ^ 2) ^ (-ν)) := by
      refine continuous_const.mul (Continuous.rpow_const ?_ fun x ↦ Or.inl ?_)
      · exact (((continuous_apply (0 : Fin 2)).pow 2).add
          ((continuous_apply (1 : Fin 2)).pow 2)).add continuous_const
      · positivity
    exact hcont.aestronglyMeasurable
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hrhs_nonneg :
      0 ≤ (1 / (4 * Real.pi)) * (Real.Gamma (ν - 1) / Real.Gamma ν) * (m ^ 2) ^ (1 - ν) :=
    mul_nonneg (mul_nonneg (by positivity) (div_nonneg hG1_pos.le hG_pos.le))
      (Real.rpow_nonneg hm2.le _)
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg haes, htonelli,
    ENNReal.toReal_ofReal hrhs_nonneg]

/-- In the convergence half-line $s > 2$ ($s \in \mathbb{R}$, $\mu > 0$, $a > 0$), the regularized
mode sum of 2D momentum integrals equals the real part of `plateZetaExpression`
(`eq:zeta-regularized-plate`–`eq:plate-zeta-expression`). -/
theorem plate_zeta_sum_eq_re {hbar c mu a s : ℝ}
    (hmu : 0 < mu) (ha : 0 < a) (hs : 2 < s) :
    (hbar * c / 2) * mu ^ (2 * s) *
      (∑' n : ℕ, ∫ k : EuclideanSpace ℝ (Fin 2),
        ((2 * Real.pi) ^ 2)⁻¹ *
          (‖k‖ ^ 2 + (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2) ^ (1 / 2 - s)) =
      (plateZetaExpression hbar c mu a (s : ℂ)).re := by
  have hν : 1 < s - 1 / 2 := by linarith
  have hterm : ∀ n : ℕ,
      (∫ k : EuclideanSpace ℝ (Fin 2),
        ((2 * Real.pi) ^ 2)⁻¹ *
          (‖k‖ ^ 2 + (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2) ^ (1 / 2 - s)) =
      (1 / (4 * Real.pi)) * (Real.Gamma (s - 3 / 2) / Real.Gamma (s - 1 / 2)) *
        ((Real.pi / a) ^ (3 - 2 * s) * ((n + 1 : ℕ) : ℝ) ^ (3 - 2 * s)) := by
    intro n
    have hm : 0 < Real.pi * ((n + 1 : ℕ) : ℝ) / a := by positivity
    have hint := plate_dimensional_integral_two hm hν
    have hexp1 : -(s - 1 / 2) = 1 / 2 - s := by ring
    have hexp2 : s - 1 / 2 - 1 = s - 3 / 2 := by ring
    have hexp3 : 1 - (s - 1 / 2) = 3 / 2 - s := by ring
    rw [hexp1, hexp2, hexp3] at hint
    rw [hint]
    have hpow : ((Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2) ^ (3 / 2 - s) =
        (Real.pi / a) ^ (3 - 2 * s) * ((n + 1 : ℕ) : ℝ) ^ (3 - 2 * s) := by
      rw [← Real.rpow_natCast (Real.pi * ((n + 1 : ℕ) : ℝ) / a) 2,
        ← Real.rpow_mul (by positivity)]
      norm_cast
      rw [show (2 : ℝ) * (3 / 2 - s) = 3 - 2 * s by ring,
        show Real.pi * ((n + 1 : ℕ) : ℝ) / a = (Real.pi / a) * ((n + 1 : ℕ) : ℝ) by ring,
        Real.mul_rpow (by positivity) (by positivity)]
    rw [hpow]
  simp_rw [hterm, tsum_mul_left]
  have hzeta_re : (riemannZeta (2 * (s : ℂ) - 3)).re =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (3 - 2 * s) := by
    have hs_re : 1 < (2 * (s : ℂ) - 3).re := by
      simp only [sub_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero]
      linarith
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs_re]
    have hcast : (∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ (2 * (s : ℂ) - 3)) =
        (((∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (3 - 2 * s)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hcast_n : ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      have hcast_exp : 2 * (s : ℂ) - 3 = ((2 * s - 3 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast_n, hcast_exp, ← Complex.ofReal_cpow hn_pos.le, one_div,
        ← Complex.ofReal_inv, ← Real.rpow_neg hn_pos.le]
      congr 2
      ring
    rw [hcast, Complex.ofReal_re]
  rw [plateZetaExpression_def]
  have h1 : ((mu : ℂ) ^ (2 * (s : ℂ))) = (((mu ^ (2 * s) : ℝ) : ℂ)) := by
    rw [show 2 * (s : ℂ) = ((2 * s : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_cpow hmu.le]
  have h2 : Complex.Gamma ((s : ℂ) - 3 / 2) = ((Real.Gamma (s - 3 / 2) : ℝ) : ℂ) := by
    rw [show (s : ℂ) - 3 / 2 = ((s - 3 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]
  have h3 : Complex.Gamma ((s : ℂ) - 1 / 2) = ((Real.Gamma (s - 1 / 2) : ℝ) : ℂ) := by
    rw [show (s : ℂ) - 1 / 2 = ((s - 1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]
  have h4 : (((Real.pi / a : ℝ) : ℂ)) ^ (3 - 2 * (s : ℂ)) =
      ((((Real.pi / a) ^ (3 - 2 * s) : ℝ) : ℂ)) := by
    rw [show 3 - 2 * (s : ℂ) = ((3 - 2 * s : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_cpow (by positivity)]
  rw [h1, h2, h3, h4]
  have hcast_pref :
      ((hbar * c / 2 : ℝ) : ℂ) * ((mu ^ (2 * s) : ℝ) : ℂ) * ((1 / (4 * Real.pi) : ℝ) : ℂ) *
          (((Real.Gamma (s - 3 / 2) : ℝ) : ℂ) / ((Real.Gamma (s - 1 / 2) : ℝ) : ℂ)) *
          (((Real.pi / a) ^ (3 - 2 * s) : ℝ) : ℂ) =
        (((hbar * c / 2 * mu ^ (2 * s) * (1 / (4 * Real.pi)) *
            (Real.Gamma (s - 3 / 2) / Real.Gamma (s - 1 / 2)) *
            (Real.pi / a) ^ (3 - 2 * s) : ℝ) : ℂ)) := by
    push_cast
    rfl
  rw [hcast_pref, Complex.re_ofReal_mul, hzeta_re]
  ring

/-- Ratio of Gamma values $\Gamma(-3/2) / \Gamma(-1/2) = -2/3$ used in Appendix A. -/
theorem complexGamma_neg_three_half_div_neg_one_half :
    Complex.Gamma (-3 / 2 : ℂ) / Complex.Gamma (-1 / 2 : ℂ) = -2 / 3 := by
  have hstep : Complex.Gamma (-1 / 2 : ℂ) = (-3 / 2 : ℂ) * Complex.Gamma (-3 / 2 : ℂ) := by
    have heq : (-1 / 2 : ℂ) = (-3 / 2 : ℂ) + 1 := by norm_num
    rw [heq, Complex.Gamma_add_one (-3 / 2 : ℂ) (by norm_num)]
  have hne : Complex.Gamma (-3 / 2 : ℂ) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m h ↦ ?_
    have hre := congrArg Complex.re h
    have hre_lhs : ((-3 / 2 : ℂ)).re = (-3 / 2 : ℝ) := by norm_num
    have hre_rhs : (-(m : ℂ)).re = -(m : ℝ) := by simp
    rw [hre_lhs, hre_rhs] at hre
    have h2 : (3 : ℝ) = 2 * (m : ℝ) := by linarith
    have hm2 : 3 = 2 * m := by exact_mod_cast h2
    omega
  rw [hstep]
  calc
    Complex.Gamma (-3 / 2 : ℂ) / ((-3 / 2 : ℂ) * Complex.Gamma (-3 / 2 : ℂ))
        = (-3 / 2 : ℂ)⁻¹ := by
      rw [mul_comm (-3 / 2 : ℂ) _, div_mul_eq_div_div, div_self hne, one_div]
    _ = -2 / 3 := by norm_num

/-- Special value $\zeta(-3) = 1 / 120$ obtained from the Riemann zeta functional equation
at $s = 4$ and $\zeta(4) = \pi^4 / 90$. -/
theorem riemannZeta_neg_three :
    riemannZeta (-3 : ℂ) = 1 / 120 := by
  have h4 : ∀ n : ℕ, (4 : ℂ) ≠ -n := by
    intro n h
    have hre := congrArg Complex.re h
    simp only [re_ofNat, neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfunc := riemannZeta_one_sub h4 (by norm_num : (4 : ℂ) ≠ 1)
  have h14 : (1 : ℂ) - 4 = -3 := by norm_num
  rw [h14] at hfunc
  have hG4 : Complex.Gamma (4 : ℂ) = 6 := by
    rw [show (4 : ℂ) = ((3 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
    norm_num
  have hcos : Complex.cos ((Real.pi : ℂ) * 4 / 2) = 1 := by
    have harg : (Real.pi : ℂ) * 4 / 2 = (((2 * Real.pi : ℝ) : ℂ)) := by push_cast; ring
    rw [harg, ← Complex.ofReal_cos, Real.cos_two_pi, Complex.ofReal_one]
  have hpow : (2 * (Real.pi : ℂ)) ^ (-(4 : ℂ)) = ((16 * (Real.pi : ℂ) ^ 4))⁻¹ := by
    rw [show (-(4 : ℂ)) = -((4 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
    ring
  rw [hfunc, hG4, hcos, riemannZeta_four, hpow]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  norm_num

/-- Analytic continuation of `plateZetaExpression` to $s = 0$ (`eq:scalar-plate-result-app`):
$\frac{E(0)}{A} = -\frac{\pi^2 \hbar c}{1440 a^3}$, independent of the scale $\mu$. -/
theorem plateZetaExpression_zero (hbar c mu a : ℝ) :
    plateZetaExpression hbar c mu a 0 =
      ((-(Real.pi ^ 2 * hbar * c) / (1440 * a ^ 3) : ℝ) : ℂ) := by
  rw [plateZetaExpression_def]
  have h0 : (2 : ℂ) * 0 = 0 := mul_zero _
  have hs1 : (0 : ℂ) - 3 / 2 = (-3 / 2 : ℂ) := by norm_num
  have hs2 : (0 : ℂ) - 1 / 2 = (-1 / 2 : ℂ) := by norm_num
  have hs3 : (3 : ℂ) - 2 * (0 : ℂ) = 3 := by norm_num
  have hs4 : (2 : ℂ) * (0 : ℂ) - 3 = -3 := by norm_num
  rw [h0, Complex.cpow_zero, hs1, hs2]
  rw [show (3 : ℂ) - 0 = 3 by norm_num, show (0 : ℂ) - 3 = -3 by norm_num,
    complexGamma_neg_three_half_div_neg_one_half, riemannZeta_neg_three]
  have hpow3 : (((Real.pi / a : ℝ) : ℂ)) ^ (3 : ℂ) = (((Real.pi ^ 3 / a ^ 3 : ℝ) : ℂ)) := by
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    push_cast
    ring
  rw [hpow3]
  push_cast
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    field_simp
    ring

/-! ### 3. Large-Area Scalar Result, Multi-Channel Scaling, and Area Normalization -/

/-- Large-area scalar Dirichlet Casimir finite part per unit area
$E_{\mathrm{Cas}}^{(1)} / A = -\frac{\pi^2 \hbar c}{1440 a^3}$
(`eq:scalar-casimir-per-area`, `eq:expected-stochastic-per-area-scalar`). -/
@[expose] noncomputable def scalarCasimirPerArea (hbar c a : ℝ) : ℝ :=
  -(Real.pi ^ 2 * hbar * c) / (1440 * a ^ 3)

theorem scalarCasimirPerArea_def (hbar c a : ℝ) :
    scalarCasimirPerArea hbar c a = -(Real.pi ^ 2 * hbar * c) / (1440 * a ^ 3) :=
  rfl

/-- Agreement between the zeta-regularized limit at $s = 0$ and `scalarCasimirPerArea`. -/
theorem plateZetaExpression_zero_eq_scalarCasimirPerArea (hbar c mu a : ℝ) :
    plateZetaExpression hbar c mu a 0 = ((scalarCasimirPerArea hbar c a : ℝ) : ℂ) := by
  rw [plateZetaExpression_zero, scalarCasimirPerArea_def]

/-- $N$-channel large-area scalar Casimir finite part per unit area
$\lim_{L \to \infty} A^{-1} \mathbb{E}[U_{\mathcal{R}}^{(N)}]
= N \cdot (E_{\mathrm{Cas}}^{(1)} / A)$. -/
@[expose] noncomputable def multiChannelCasimirPerArea (N : ℕ) (hbar c a : ℝ) : ℝ :=
  (N : ℝ) * scalarCasimirPerArea hbar c a

theorem multiChannelCasimirPerArea_def (N : ℕ) (hbar c a : ℝ) :
    multiChannelCasimirPerArea N hbar c a = (N : ℝ) * scalarCasimirPerArea hbar c a :=
  rfl

/-- Explicit $N$-channel formula (`eq:expected-stochastic-per-area-N`):
$\lim_{L \to \infty} \frac{1}{A} \mathbb{E}[U_{\mathcal{R}}^{(N)}]
= -\frac{N \pi^2 \hbar c}{1440 a^3}$. -/
theorem multiChannelCasimirPerArea_eq (N : ℕ) (hbar c a : ℝ) :
    multiChannelCasimirPerArea N hbar c a =
      -((N : ℝ) * Real.pi ^ 2 * hbar * c) / (1440 * a ^ 3) := by
  rw [multiChannelCasimirPerArea_def, scalarCasimirPerArea_def]
  ring

/-- Two-channel specialization (`eq:two-channel-plate-energy`, $N = 2$):
$\frac{E_{\mathrm{Cas}}^{(2)}}{A} = -\frac{\pi^2 \hbar c}{720 a^3}$. -/
theorem twoChannelCasimirPerArea_eq (hbar c a : ℝ) :
    multiChannelCasimirPerArea 2 hbar c a = -(Real.pi ^ 2 * hbar * c) / (720 * a ^ 3) := by
  rw [multiChannelCasimirPerArea_eq]
  push_cast
  ring

/-- Area-normalized $N$-channel Casimir energy for $A = n^2 a^2$ (`eq:expected-stochastic-n-a`):
$\mathbb{E}[U_{\mathcal{R}}^{(N)}] = -\frac{n^2}{a} \frac{N \pi^2 \hbar c}{1440}$. -/
theorem multiChannelCasimir_area_norm (N : ℕ) (hbar c n : ℝ) {a : ℝ} (ha : a ≠ 0) :
    (n ^ 2 * a ^ 2) * multiChannelCasimirPerArea N hbar c a =
      -(n ^ 2 / a) * ((N : ℝ) * Real.pi ^ 2 * hbar * c / 1440) := by
  rw [multiChannelCasimirPerArea_eq]
  field_simp

/-- Area-normalized two-channel Casimir energy for $A = n^2 a^2$
(`eq:expected-stochastic-two-channel-na`):
$\mathbb{E}[U_{\mathcal{R}}^{(2)}] = -\frac{n^2}{a} \frac{\pi^2 \hbar c}{720}$. -/
theorem twoChannelCasimir_area_norm (hbar c n : ℝ) {a : ℝ} (ha : a ≠ 0) :
    (n ^ 2 * a ^ 2) * multiChannelCasimirPerArea 2 hbar c a =
      -(n ^ 2 / a) * (Real.pi ^ 2 * hbar * c / 720) := by
  rw [twoChannelCasimirPerArea_eq]
  field_simp

/-! ### 4. Stochastic Trace Bridge, Large-Area Limit, and Heat-Kernel Finite Part -/

/-- The finite-box Casimir trace `finiteBoxCasimirTrace` is `regularizedCasimirTrace` for
the box spectrum `plateEigenvalue L a`. -/
theorem finiteBoxCasimirTrace_eq_regularizedCasimirTrace (hbar c L a τ : ℝ) :
    finiteBoxCasimirTrace hbar c L a τ =
      regularizedCasimirTrace hbar c
        (fun p : (Fin 2 → ℤ) × ℕ ↦ plateEigenvalue L a p.1 p.2) τ := by
  rw [finiteBoxCasimirTrace_def, regularizedCasimirTrace_def, spectralHeatPowerTrace_def]

/-- Bridge between Theorem 5.2 (`stochastic_trace_identity`) and Section 7.1
(`finiteBoxCasimirTrace`) on any Hilbert space with orthonormal basis indexed by
`((Fin 2 → ℤ) × ℕ)` and Dirichlet-periodic spectrum `plateEigenvalue L a`. -/
theorem plate_stochastic_trace_identity {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace Ω] {P : Measure Ω}
    (b : HilbertBasis ((Fin 2 → ℤ) × ℕ) ℂ H)
    {L a hbar c g τ : ℝ} (hL : 0 < L) (ha : 0 < a)
    (hhbar : 0 ≤ hbar) (hc : 0 ≤ c) (hg : 0 < g) (hτ : 0 < τ)
    {ξ : (Fin 2 → ℤ) × ℕ → Ω → ℂ} (hξ : IsWhiteNoiseModes ξ P) :
    Integrable (regulatedInteractionEnergy b (fun p ↦ plateEigenvalue L a p.1 p.2)
        hbar c g τ ξ) P ∧
      ∫ ω, regulatedInteractionEnergy b (fun p ↦ plateEigenvalue L a p.1 p.2)
          hbar c g τ ξ ω ∂P =
        finiteBoxCasimirTrace hbar c L a τ := by
  rw [finiteBoxCasimirTrace_eq_regularizedCasimirTrace]
  exact stochastic_trace_identity b (ellB := (Real.pi / a) ^ 2) (by positivity)
    (fun p ↦ plateEigenvalue_pos hL ha p.1 p.2)
    (fun _ hτ' ↦ summable_exp_neg_plateEigenvalue hL ha hτ') hhbar hc hg hτ hξ

/-- Bridge between Proposition 6.3 (`renormalized_equality`) and `finiteBoxCasimirTrace`. -/
theorem plate_renormalized_equality {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace Ω] {P : Measure Ω}
    (R : FinitePartPrescription) (b : HilbertBasis ((Fin 2 → ℤ) × ℕ) ℂ H)
    {L a hbar c g : ℝ} (hL : 0 < L) (ha : 0 < a)
    (hhbar : 0 ≤ hbar) (hc : 0 ≤ c) (hg : 0 < g)
    {ξ : (Fin 2 → ℤ) × ℕ → Ω → ℂ} (hξ : IsWhiteNoiseModes ξ P) :
    renormStochasticEnergy R b (fun p ↦ plateEigenvalue L a p.1 p.2) hbar c g ξ P =
      finitePart R (finiteBoxCasimirTrace hbar c L a) := by
  have hfn : finiteBoxCasimirTrace hbar c L a =
      regularizedCasimirTrace hbar c
        (fun p : (Fin 2 → ℤ) × ℕ ↦ plateEigenvalue L a p.1 p.2) := by
    ext τ; exact finiteBoxCasimirTrace_eq_regularizedCasimirTrace hbar c L a τ
  rw [hfn, ← renormCasimirTrace_def
    (eigval := fun p : (Fin 2 → ℤ) × ℕ ↦ plateEigenvalue L a p.1 p.2)]
  exact renormalized_equality R b (ellB := (Real.pi / a) ^ 2) (by positivity)
    (fun p ↦ plateEigenvalue_pos hL ha p.1 p.2)
    (fun _ hτ' ↦ summable_exp_neg_plateEigenvalue hL ha hτ') hhbar hc hg hξ

/-- Heat-regulated large-area Casimir trace per unit area at proper time $\tau > 0$:
$\frac{1}{A} E_{\mathrm{Cas},\tau} = \frac{\hbar c}{2} \sum_{n=1}^\infty \int_{\mathbb{R}^2}
\frac{d^2 k}{(2\pi)^2} (|k|^2 + (\pi n / a)^2)^{1/2} e^{-\tau(|k|^2 + (\pi n / a)^2)}$. -/
@[expose] noncomputable def largeAreaRegulatedCasimirPerArea (hbar c a τ : ℝ) : ℝ :=
  (hbar * c / 2) * ∑' n : ℕ, ∫ k : EuclideanSpace ℝ (Fin 2),
    ((2 * Real.pi) ^ 2)⁻¹ *
      (‖k‖ ^ 2 + (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2) ^ (1 / 2 : ℝ) *
      Real.exp (-τ * (‖k‖ ^ 2 + (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2))

theorem largeAreaRegulatedCasimirPerArea_def (hbar c a τ : ℝ) :
    largeAreaRegulatedCasimirPerArea hbar c a τ =
      (hbar * c / 2) * ∑' n : ℕ, ∫ k : EuclideanSpace ℝ (Fin 2),
        ((2 * Real.pi) ^ 2)⁻¹ *
          (‖k‖ ^ 2 + (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2) ^ (1 / 2 : ℝ) *
          Real.exp (-τ * (‖k‖ ^ 2 + (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2)) :=
  rfl

private lemma measurable_natFloor : Measurable (fun x : ℝ ↦ (Nat.floor x : ℝ)) :=
  Monotone.measurable fun _ _ h ↦ Nat.cast_le.mpr (Nat.floor_mono h)

private lemma measurable_intFloor : Measurable (fun x : ℝ ↦ (Int.floor x : ℝ)) :=
  Monotone.measurable fun _ _ h ↦ Int.cast_le.mpr (Int.floor_mono h)

private lemma rpow_half_mul_exp_neg_le {τ x : ℝ} (hτ : 0 < τ) (hx : 0 ≤ x) :
    x ^ (1 / 2 : ℝ) * Real.exp (-τ * x) ≤ (1 + (τ / 2)⁻¹) * Real.exp (-(τ / 2) * x) := by
  have hrpow : x ^ (1 / 2 : ℝ) ≤ 1 + x := by
    rw [← Real.sqrt_eq_rpow]; nlinarith [Real.sqrt_nonneg x, Real.sq_sqrt hx]
  have hx_exp : x ≤ (τ / 2)⁻¹ * Real.exp ((τ / 2) * x) := by
    calc x = (τ / 2)⁻¹ * ((τ / 2) * x) := by field_simp
      _ ≤ (τ / 2)⁻¹ * Real.exp ((τ / 2) * x) := by
        gcongr; linarith [Real.add_one_le_exp ((τ / 2) * x)]
  have hexp_s : Real.exp (-τ * x) = Real.exp (-(τ / 2) * x) * Real.exp (-(τ / 2) * x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hprod : Real.exp ((τ / 2) * x) * Real.exp (-(τ / 2) * x) = 1 := by
    rw [← Real.exp_add, show (τ / 2) * x + -(τ / 2) * x = 0 by ring, Real.exp_zero]
  have hle1 : Real.exp (-(τ / 2) * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  calc x ^ (1 / 2 : ℝ) * Real.exp (-τ * x) ≤ (1 + x) * Real.exp (-τ * x) := by gcongr
    _ = Real.exp (-(τ / 2) * x) * Real.exp (-(τ / 2) * x) +
          x * (Real.exp (-(τ / 2) * x) * Real.exp (-(τ / 2) * x)) := by rw [hexp_s]; ring
    _ ≤ 1 * Real.exp (-(τ / 2) * x) + ((τ / 2)⁻¹ * Real.exp ((τ / 2) * x)) *
          (Real.exp (-(τ / 2) * x) * Real.exp (-(τ / 2) * x)) := by gcongr
    _ = (1 + (τ / 2)⁻¹) * Real.exp (-(τ / 2) * x) := by
      rw [mul_assoc ((τ / 2)⁻¹), ← mul_assoc (Real.exp ((τ / 2) * x)), hprod]; ring

private noncomputable def plateMomIntegrand (a τ : ℝ) (k : ℝ × ℝ) (n : ℕ) : ℝ :=
  (k.1 ^ 2 + k.2 ^ 2 + (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2) ^ (1 / 2 : ℝ) *
    Real.exp (-τ * (k.1 ^ 2 + k.2 ^ 2 + (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2))

private noncomputable def plateStepFun (L a τ : ℝ) (p : (ℝ × ℝ) × ℕ) : ℝ :=
  let h := 2 * Real.pi / L
  plateMomIntegrand a τ (h * (⌊p.1.1 / h⌋ : ℝ), h * (⌊p.1.2 / h⌋ : ℝ)) p.2

private lemma measurable_plateStepFun (L a τ : ℝ) : Measurable (plateStepFun L a τ) := by
  set h := 2 * Real.pi / L
  have hm1 : Measurable fun p : (ℝ × ℝ) × ℕ ↦ (⌊p.1.1 / h⌋ : ℝ) :=
    measurable_intFloor.comp (measurable_fst.fst.div_const h)
  have hm2 : Measurable fun p : (ℝ × ℝ) × ℕ ↦ (⌊p.1.2 / h⌋ : ℝ) :=
    measurable_intFloor.comp (measurable_fst.snd.div_const h)
  have hmn : Measurable fun p : (ℝ × ℝ) × ℕ ↦ (Real.pi * ((p.2 + 1 : ℕ) : ℝ) / a) ^ 2 :=
    (measurable_from_top : Measurable fun n : ℕ ↦ (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2).comp
      measurable_snd
  have hbase : Measurable fun p : (ℝ × ℝ) × ℕ ↦
      (h * (⌊p.1.1 / h⌋ : ℝ)) ^ 2 + (h * (⌊p.1.2 / h⌋ : ℝ)) ^ 2 +
        (Real.pi * ((p.2 + 1 : ℕ) : ℝ) / a) ^ 2 :=
    (((measurable_const.mul hm1).pow_const 2).add
      ((measurable_const.mul hm2).pow_const 2)).add hmn
  exact (hbase.pow_const _).mul (hbase.const_mul (-τ)).exp

private lemma plateStepFun_integral_eq {L a τ : ℝ} (hL : 0 < L) (ha : 0 < a) (hτ : 0 < τ) :
    ∫ p : (ℝ × ℝ) × ℕ, plateStepFun L a τ p ∂(volume.prod Measure.count) =
      (2 * Real.pi / L) ^ 2 * ∑' p : (Fin 2 → ℤ) × ℕ,
        (plateEigenvalue L a p.1 p.2) ^ (1 / 2 : ℝ) *
          Real.exp (-τ * plateEigenvalue L a p.1 p.2) := by
  set h := 2 * Real.pi / L
  have hh : 0 < h := by positivity
  let Q : ℤ × ℤ → Set (ℝ × ℝ) := fun m ↦
    Ico ((m.1 : ℝ) * h) (((m.1 + 1 : ℤ) : ℝ) * h) ×ˢ
      Ico ((m.2 : ℝ) * h) (((m.2 + 1 : ℤ) : ℝ) * h)
  have hQ_meas : ∀ m, MeasurableSet (Q m) := fun _ ↦ measurableSet_Ico.prod measurableSet_Ico
  have hfl_eq : ∀ {t : ℝ} {k : ℤ}, t ∈ Ico ((k : ℝ) * h) (((k + 1 : ℤ) : ℝ) * h) → ⌊t / h⌋ = k :=
    fun {t k} ht ↦ Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hh).mpr ht.1,
      (div_lt_iff₀ hh).mpr (by simpa using ht.2)⟩
  have hQ_disj : Pairwise fun m₁ m₂ ↦ Disjoint (Q m₁) (Q m₂) := fun m₁ m₂ hne ↦
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne (Prod.ext
      ((hfl_eq hx₁.1).symm.trans (hfl_eq hx₂.1)) ((hfl_eq hx₁.2).symm.trans (hfl_eq hx₂.2)))
  have hQ_univ : (⋃ m : ℤ × ℤ, Q m) = Set.univ := by
    ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion.mpr ⟨(⌊x.1 / h⌋, ⌊x.2 / h⌋),
      ⟨⟨(le_div_iff₀ hh).mp (Int.floor_le _),
        by simpa using (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)⟩,
      ⟨(le_div_iff₀ hh).mp (Int.floor_le _),
        by simpa using (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)⟩⟩⟩⟩
  have hQ_vol : ∀ m : ℤ × ℤ, volume (Q m) = ENNReal.ofReal (h ^ 2) := fun m ↦ by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
    have hlen : ∀ k : ℤ, (((k + 1 : ℤ) : ℝ) * h - (k : ℝ) * h) = h := fun k ↦ by push_cast; ring
    rw [hlen m.1, hlen m.2, ← ENNReal.ofReal_mul hh.le, sq]
  have hpos : ∀ p : (Fin 2 → ℤ) × ℕ, 0 < plateEigenvalue L a p.1 p.2 := fun p ↦
    lt_of_lt_of_le (by positivity) (plateEigenvalue_pos hL ha p.1 p.2)
  have hlint : ∫⁻ p : (ℝ × ℝ) × ℕ, ENNReal.ofReal (plateStepFun L a τ p)
        ∂(volume.prod Measure.count) =
      ENNReal.ofReal (h ^ 2 * ∑' p : (Fin 2 → ℤ) × ℕ,
        (plateEigenvalue L a p.1 p.2) ^ (1 / 2 : ℝ) *
          Real.exp (-τ * plateEigenvalue L a p.1 p.2)) := by
    rw [lintegral_prod_symm _ (measurable_plateStepFun L a τ).ennreal_ofReal.aemeasurable]
    have hinner : ∀ n : ℕ, ∫⁻ x : ℝ × ℝ, ENNReal.ofReal (plateStepFun L a τ (x, n)) =
          ∑' m : ℤ × ℤ, ENNReal.ofReal (h ^ 2 * plateMomIntegrand a τ (h * m.1, h * m.2) n) := by
      intro n
      calc ∫⁻ x : ℝ × ℝ, ENNReal.ofReal (plateStepFun L a τ (x, n))
          = ∫⁻ x in ⋃ m : ℤ × ℤ, Q m, ENNReal.ofReal (plateStepFun L a τ (x, n)) := by
              rw [hQ_univ, Measure.restrict_univ]
        _ = ∑' m : ℤ × ℤ, ∫⁻ x in Q m, ENNReal.ofReal (plateStepFun L a τ (x, n)) :=
              lintegral_iUnion hQ_meas hQ_disj _
        _ = ∑' m : ℤ × ℤ, ENNReal.ofReal (h ^ 2 * plateMomIntegrand a τ (h * m.1, h * m.2) n) := by
              refine tsum_congr fun m ↦ ?_
              have hc : Set.EqOn (fun x : ℝ × ℝ ↦ ENNReal.ofReal (plateStepFun L a τ (x, n)))
                  (fun _ ↦ ENNReal.ofReal (plateMomIntegrand a τ (h * m.1, h * m.2) n)) (Q m) :=
                fun x hx ↦ by dsimp only [plateStepFun]; rw [hfl_eq hx.1, hfl_eq hx.2]
              rw [setLIntegral_congr_fun (hQ_meas m) hc, setLIntegral_const, hQ_vol m,
                mul_comm, ← ENNReal.ofReal_mul (sq_nonneg h)]
    simp_rw [lintegral_count, hinner]
    let e : ((Fin 2 → ℤ) × ℕ) ≃ ℕ × (ℤ × ℤ) :=
      { toFun := fun p ↦ (p.2, (p.1 0, p.1 1))
        invFun := fun r ↦ (![r.2.1, r.2.2], r.1)
        left_inv := fun p ↦ Prod.ext (by ext i; fin_cases i <;> rfl) rfl
        right_inv := fun _ ↦ rfl }
    have hsum_eq : (∑' p : (Fin 2 → ℤ) × ℕ,
          ENNReal.ofReal (h ^ 2 * ((plateEigenvalue L a p.1 p.2) ^ (1 / 2 : ℝ) *
            Real.exp (-τ * plateEigenvalue L a p.1 p.2)))) =
        ∑' n : ℕ, ∑' m : ℤ × ℤ,
          ENNReal.ofReal (h ^ 2 * plateMomIntegrand a τ (h * m.1, h * m.2) n) := by
      rw [← tsum_prod' (f := fun r : ℕ × (ℤ × ℤ) ↦
          ENNReal.ofReal (h ^ 2 * plateMomIntegrand a τ (h * r.2.1, h * r.2.2) r.1)), ← e.tsum_eq]
      refine tsum_congr fun p ↦ ?_
      have hval : plateEigenvalue L a p.1 p.2 = (h * ((e p).2.1 : ℝ)) ^ 2 +
          (h * ((e p).2.2 : ℝ)) ^ 2 + (Real.pi * (((e p).1 + 1 : ℕ) : ℝ) / a) ^ 2 := by
        change plateEigenvalue L a p.1 p.2 = (h * (p.1 0 : ℝ)) ^ 2 +
          (h * (p.1 1 : ℝ)) ^ 2 + (Real.pi * ((p.2 + 1 : ℕ) : ℝ) / a) ^ 2
        dsimp only [plateEigenvalue, h]; push_cast; ring
      dsimp only [plateMomIntegrand]; rw [hval]
    have hs := (summable_finiteBoxCasimirTerm hL ha hτ).mul_left (h ^ 2)
    have hnn : ∀ p : (Fin 2 → ℤ) × ℕ, 0 ≤ h ^ 2 * ((plateEigenvalue L a p.1 p.2) ^ (1 / 2 : ℝ) *
        Real.exp (-τ * plateEigenvalue L a p.1 p.2)) := fun p ↦
      mul_nonneg (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg (hpos p).le _) (Real.exp_nonneg _))
    rw [← hsum_eq, ← ENNReal.ofReal_tsum_of_nonneg hnn hs, tsum_mul_left]
  rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun p ↦ by dsimp only [plateStepFun, plateMomIntegrand]; positivity)
      (measurable_plateStepFun L a τ).aestronglyMeasurable, hlint, ENNReal.toReal_ofReal]
  exact mul_nonneg (sq_nonneg _) (tsum_nonneg fun p ↦
    mul_nonneg (Real.rpow_nonneg (hpos p).le _) (Real.exp_nonneg _))

/-- Large-area limit ($L \to \infty$) of the heat-regulated finite-box Casimir trace per unit
area: $\lim_{L \to \infty} L^{-2} \mathbb{E}[U_\tau] = \mathrm{largeAreaRegulatedCasimirPerArea}
(\hbar, c, a, \tau)$ for every $\tau > 0$. -/
theorem tendsto_finiteBoxCasimirTrace_div_sq {hbar c a τ : ℝ}
    (ha : 0 < a) (hτ : 0 < τ) :
    Tendsto (fun L ↦ finiteBoxCasimirTrace hbar c L a τ / L ^ 2) atTop
      (𝓝 (largeAreaRegulatedCasimirPerArea hbar c a τ)) := by
  let B : ℝ := (1 + (τ / 2)⁻¹) * Real.exp τ
  let bound : (ℝ × ℝ) × ℕ → ℝ := fun p ↦
    B * (Real.exp (-(τ / 4) * p.1.1 ^ 2) * Real.exp (-(τ / 4) * p.1.2 ^ 2)) *
      Real.exp (-(τ / 2) * (Real.pi * ((p.2 + 1 : ℕ) : ℝ) / a) ^ 2)
  have hbound_int : Integrable bound (volume.prod Measure.count) := by
    have hx : Integrable (fun x : ℝ × ℝ ↦
        B * (Real.exp (-(τ / 4) * x.1 ^ 2) * Real.exp (-(τ / 4) * x.2 ^ 2))) :=
      ((integrable_exp_neg_mul_sq (by positivity)).mul_prod
        (integrable_exp_neg_mul_sq (by positivity))).const_mul B
    have hn : Integrable (fun n : ℕ ↦
        Real.exp (-(τ / 2) * (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2)) Measure.count := by
      rw [MeasureTheory.integrable_count_iff]
      refine ((summable_nat_add_iff 1).mpr
        ((summable_exp_neg_mul_int_sq
          (by positivity : 0 < (τ / 2) * (Real.pi / a) ^ 2)).comp_injective
          Nat.cast_injective)).congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      push_cast; congr 1; ring
    exact hx.mul_prod hn
  have hdom : ∀ᶠ L in atTop, ∀ᵐ p ∂(volume.prod Measure.count),
      ‖plateStepFun L a τ p‖ ≤ bound p := by
    filter_upwards [eventually_ge_atTop (2 * Real.pi)] with L hL
    refine Eventually.of_forall fun ⟨x, n⟩ ↦ ?_
    have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
    have hh_pos : 0 < 2 * Real.pi / L := by positivity
    have hh_le : 2 * Real.pi / L ≤ 1 := (div_le_one hL_pos).mpr hL
    set h := 2 * Real.pi / L
    set u := (h * (⌊x.1 / h⌋ : ℝ)) ^ 2 + (h * (⌊x.2 / h⌋ : ℝ)) ^ 2 +
      (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2
    rw [Real.norm_of_nonneg (by dsimp only [plateStepFun, plateMomIntegrand]; positivity)]
    have htri : ∀ t : ℝ, t ^ 2 ≤ 2 * (h * (⌊t / h⌋ : ℝ)) ^ 2 + 2 := fun t ↦ by
      have h1 : (⌊t / h⌋ : ℝ) * h ≤ t := (le_div_iff₀ hh_pos).mp (Int.floor_le (t / h))
      have h2 : t < ((⌊t / h⌋ : ℝ) + 1) * h :=
        (div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one (t / h))
      have h2' : t - h * (⌊t / h⌋ : ℝ) ≤ 1 := by nlinarith
      have hsq : (t - h * (⌊t / h⌋ : ℝ)) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (t - 2 * (h * (⌊t / h⌋ : ℝ)))]
    have hu_low : (1 / 2 : ℝ) * (x.1 ^ 2 + x.2 ^ 2) - 2 +
        (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2 ≤ u := by linarith [htri x.1, htri x.2]
    have hexp_le : Real.exp (-(τ / 2) * u) ≤
        Real.exp τ * (Real.exp (-(τ / 4) * x.1 ^ 2) * Real.exp (-(τ / 4) * x.2 ^ 2)) *
          Real.exp (-(τ / 2) * (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc plateStepFun L a τ (x, n) = u ^ (1 / 2 : ℝ) * Real.exp (-τ * u) := rfl
      _ ≤ (1 + (τ / 2)⁻¹) * Real.exp (-(τ / 2) * u) := rpow_half_mul_exp_neg_le hτ (by positivity)
      _ ≤ bound (x, n) := by
        dsimp only [bound, B]
        nlinarith [mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ 1 + (τ / 2)⁻¹)]
  have hlim : ∀ᵐ p ∂(volume.prod Measure.count),
      Tendsto (fun L ↦ plateStepFun L a τ p) atTop (𝓝 (plateMomIntegrand a τ p.1 p.2)) := by
    refine Eventually.of_forall fun ⟨x, n⟩ ↦ ?_
    have hh_tend : Tendsto (fun L : ℝ ↦ 2 * Real.pi / L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hcoord : ∀ t : ℝ, Tendsto (fun L : ℝ ↦ (2 * Real.pi / L) * (⌊t / (2 * Real.pi / L)⌋ : ℝ))
        atTop (𝓝 t) := fun t ↦ by
      rw [Metric.tendsto_atTop] at hh_tend ⊢
      intro ε hε; obtain ⟨N, hN⟩ := hh_tend ε hε
      refine ⟨max N 1, fun L hL ↦ ?_⟩
      have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hL)
      have hh_pos : 0 < 2 * Real.pi / L := by positivity
      have hN' := hN L (le_trans (le_max_left _ _) hL)
      rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos] at hN'
      have h1 := (le_div_iff₀ hh_pos).mp (Int.floor_le (t / (2 * Real.pi / L)))
      have h2 := (div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one (t / (2 * Real.pi / L)))
      rw [Real.dist_eq, abs_lt]; constructor <;> nlinarith
    have hcont : Continuous fun q : ℝ × ℝ ↦ plateMomIntegrand a τ q n := by
      unfold plateMomIntegrand
      exact (Continuous.rpow_const (by fun_prop) fun q ↦ Or.inl (by positivity)).mul (by fun_prop)
    exact (hcont.tendsto x).comp ((hcoord x.1).prodMk_nhds (hcoord x.2))
  have htend_int : Tendsto
      (fun L ↦ ∫ p : (ℝ × ℝ) × ℕ, plateStepFun L a τ p ∂(volume.prod Measure.count))
      atTop (𝓝 (∫ p : (ℝ × ℝ) × ℕ, plateMomIntegrand a τ p.1 p.2 ∂(volume.prod Measure.count))) :=
    tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun L ↦ (measurable_plateStepFun L a τ).aestronglyMeasurable)
      hdom hbound_int hlim
  have hint_mom : Integrable (fun p : (ℝ × ℝ) × ℕ ↦ plateMomIntegrand a τ p.1 p.2)
      (volume.prod Measure.count) := by
    have hmn : Measurable fun p : (ℝ × ℝ) × ℕ ↦ (Real.pi * ((p.2 + 1 : ℕ) : ℝ) / a) ^ 2 :=
      (measurable_from_top : Measurable fun n : ℕ ↦ (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2).comp
        measurable_snd
    have hb : Measurable fun p : (ℝ × ℝ) × ℕ ↦
        p.1.1 ^ 2 + p.1.2 ^ 2 + (Real.pi * ((p.2 + 1 : ℕ) : ℝ) / a) ^ 2 :=
      ((measurable_fst.fst.pow_const 2).add (measurable_fst.snd.pow_const 2)).add hmn
    refine hbound_int.mono' ((hb.pow_const _).mul (hb.const_mul (-τ)).exp).aestronglyMeasurable
      (Eventually.of_forall fun ⟨x, n⟩ ↦ ?_)
    rw [Real.norm_of_nonneg (by unfold plateMomIntegrand; positivity)]
    set u := x.1 ^ 2 + x.2 ^ 2 + (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2
    have h1 := rpow_half_mul_exp_neg_le hτ (by positivity : 0 ≤ u)
    have h2 : Real.exp (-(τ / 2) * u) ≤
        Real.exp τ * (Real.exp (-(τ / 4) * x.1 ^ 2) * Real.exp (-(τ / 4) * x.2 ^ 2)) *
          Real.exp (-(τ / 2) * (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x.1, sq_nonneg x.2])
    calc plateMomIntegrand a τ x n = u ^ (1 / 2 : ℝ) * Real.exp (-τ * u) := rfl
      _ ≤ (1 + (τ / 2)⁻¹) * Real.exp (-(τ / 2) * u) := h1
      _ ≤ bound (x, n) := by
        dsimp only [bound, B]
        nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 + (τ / 2)⁻¹)]
  have hcount_tsum : (∫ y : ℕ, (∫ x : ℝ × ℝ, plateMomIntegrand a τ x y) ∂Measure.count) =
      ∑' y : ℕ, ∫ x : ℝ × ℝ, plateMomIntegrand a τ x y := by
    let F : ℕ → ℝ := fun y ↦ ∫ x : ℝ × ℝ, plateMomIntegrand a τ x y
    have hF_nn : ∀ y, 0 ≤ F y := fun y ↦
      integral_nonneg fun x ↦ by unfold plateMomIntegrand; positivity
    have hF_int : Integrable F Measure.count := hint_mom.integral_prod_right
    have hF_sum : Summable F := (MeasureTheory.integrable_count_iff.mp hF_int).of_norm
    have hof : ENNReal.ofReal (∫ y : ℕ, F y ∂Measure.count) = ENNReal.ofReal (∑' y : ℕ, F y) := by
      rw [ofReal_integral_eq_lintegral_ofReal hF_int (ae_of_all _ hF_nn), lintegral_count,
        ENNReal.ofReal_tsum_of_nonneg hF_nn hF_sum]
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg (μ := Measure.count) hF_nn) (tsum_nonneg hF_nn)).mp hof
  have htarget :
      (hbar * c / 2) * ((2 * Real.pi) ^ 2)⁻¹ *
          ∫ p : (ℝ × ℝ) × ℕ, plateMomIntegrand a τ p.1 p.2 ∂(volume.prod Measure.count) =
        largeAreaRegulatedCasimirPerArea hbar c a τ := by
    rw [integral_prod_symm _ hint_mom, hcount_tsum, largeAreaRegulatedCasimirPerArea_def,
      mul_assoc, ← tsum_mul_left]; congr 1
    refine tsum_congr fun n ↦ ?_
    have hmp1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
    have hmp2 := MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)
    rw [← hmp1.integral_comp']
    have heq1 : (fun x : Fin 2 → ℝ ↦ ((2 * Real.pi) ^ 2)⁻¹ *
          (‖(MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.symm x‖ ^ 2 +
            (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2) ^ (1 / 2 : ℝ) *
          Real.exp (-τ * (‖(MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.symm x‖ ^ 2 +
            (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2))) =
        fun x : Fin 2 → ℝ ↦ ((2 * Real.pi) ^ 2)⁻¹ *
          plateMomIntegrand a τ (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ) x) n := by
      ext x
      have hnorm : ‖(MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.symm x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
        rw [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      simp only [plateMomIntegrand, MeasurableEquiv.piFinTwo_apply, hnorm]; ring
    rw [heq1]
    have hpi2 : (∫ x : Fin 2 → ℝ, ((2 * Real.pi) ^ 2)⁻¹ *
          plateMomIntegrand a τ (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ) x) n) =
        ∫ y : ℝ × ℝ, ((2 * Real.pi) ^ 2)⁻¹ * plateMomIntegrand a τ y n :=
      hmp2.integral_comp' (g := fun y : ℝ × ℝ ↦ ((2 * Real.pi) ^ 2)⁻¹ * plateMomIntegrand a τ y n)
    rw [hpi2, ← integral_const_mul]
  have hev_eq : (fun L ↦ finiteBoxCasimirTrace hbar c L a τ / L ^ 2) =ᶠ[atTop]
      fun L ↦ (hbar * c / 2) * ((2 * Real.pi) ^ 2)⁻¹ *
        ∫ p : (ℝ × ℝ) × ℕ, plateStepFun L a τ p ∂(volume.prod Measure.count) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L (hL : 0 < L)
    rw [finiteBoxCasimirTrace_def, plateStepFun_integral_eq hL ha hτ]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hL0 : L ≠ 0 := hL.ne'
    field_simp
  rw [← htarget]
  exact ((htend_int.const_mul ((hbar * c / 2) * ((2 * Real.pi) ^ 2)⁻¹)).congr' hev_eq.symm)

private lemma hasDerivAt_sqrt_sq_add_sq {M : ℝ} (hM : 0 < M) (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 + M ^ 2)) (r / Real.sqrt (r ^ 2 + M ^ 2)) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + M ^ 2) (2 * r) r := by
    convert (hasDerivAt_pow 2 r).add_const (M ^ 2) using 1; ring
  have h2 := h1.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (by positivity : r ^ 2 + M ^ 2 ≠ 0))
  simp_rw [Real.sqrt_eq_rpow]
  convert h2 using 1
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity)]; ring

private lemma plate_2d_mom_integral_eq {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) :
    ∫ k : EuclideanSpace ℝ (Fin 2),
        ((2 * Real.pi) ^ 2)⁻¹ * (‖k‖ ^ 2 + M ^ 2) ^ (1 / 2 : ℝ) *
          Real.exp (-τ * (‖k‖ ^ 2 + M ^ 2)) =
      (2 * Real.pi)⁻¹ * ∫ y in Ioi M, y ^ 2 * Real.exp (-τ * y ^ 2) := by
  have hmp1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  have hmp2 := MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)
  rw [← hmp1.integral_comp']
  have heq_f : (fun x : Fin 2 → ℝ ↦ ((2 * Real.pi) ^ 2)⁻¹ *
        (‖(MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.symm x‖ ^ 2 + M ^ 2) ^ (1 / 2 : ℝ) *
        Real.exp (-τ * (‖(MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.symm x‖ ^ 2 + M ^ 2))) =
      fun x : Fin 2 → ℝ ↦
        (fun y : ℝ × ℝ ↦ ((2 * Real.pi) ^ 2)⁻¹ * (y.1 ^ 2 + y.2 ^ 2 + M ^ 2) ^ (1 / 2 : ℝ) *
          Real.exp (-τ * (y.1 ^ 2 + y.2 ^ 2 + M ^ 2)))
          (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ) x) := by
    ext x
    have hnorm : ‖(MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.symm x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    simp only [MeasurableEquiv.piFinTwo_apply, hnorm]
  have hpi2 : (∫ x : Fin 2 → ℝ, (fun y : ℝ × ℝ ↦ ((2 * Real.pi) ^ 2)⁻¹ *
        (y.1 ^ 2 + y.2 ^ 2 + M ^ 2) ^ (1 / 2 : ℝ) *
        Real.exp (-τ * (y.1 ^ 2 + y.2 ^ 2 + M ^ 2)))
        (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ) x)) =
      ∫ y : ℝ × ℝ, ((2 * Real.pi) ^ 2)⁻¹ * (y.1 ^ 2 + y.2 ^ 2 + M ^ 2) ^ (1 / 2 : ℝ) *
        Real.exp (-τ * (y.1 ^ 2 + y.2 ^ 2 + M ^ 2)) :=
    hmp2.integral_comp' (g := fun y : ℝ × ℝ ↦ ((2 * Real.pi) ^ 2)⁻¹ *
      (y.1 ^ 2 + y.2 ^ 2 + M ^ 2) ^ (1 / 2 : ℝ) * Real.exp (-τ * (y.1 ^ 2 + y.2 ^ 2 + M ^ 2)))
  rw [heq_f, hpi2, ← integral_comp_polarCoord_symm]
  have heq_pol : ∀ p : ℝ × ℝ,
      p.1 • (((2 * Real.pi) ^ 2)⁻¹ *
          ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 + M ^ 2) ^ (1 / 2 : ℝ) *
          Real.exp (-τ * ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 + M ^ 2))) =
        (((2 * Real.pi) ^ 2)⁻¹ *
          (p.1 * (p.1 ^ 2 + M ^ 2) ^ (1 / 2 : ℝ) * Real.exp (-τ * (p.1 ^ 2 + M ^ 2)))) *
          (fun _ : ℝ ↦ (1 : ℝ)) p.2 := by
    intro ⟨r, θ⟩
    have hcs : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      nlinarith [Real.cos_sq_add_sin_sq θ]
    simp only [polarCoord_symm_apply, smul_eq_mul, hcs, mul_one]; ring
  simp_rw [heq_pol, polarCoord_target]
  have hprod_mul := setIntegral_prod_mul
    (fun r : ℝ ↦ ((2 * Real.pi) ^ 2)⁻¹ *
      (r * (r ^ 2 + M ^ 2) ^ (1 / 2 : ℝ) * Real.exp (-τ * (r ^ 2 + M ^ 2))))
    (fun _ : ℝ ↦ (1 : ℝ)) (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi) (μ := volume) (ν := volume)
  rw [Measure.volume_eq_prod, hprod_mul, integral_const, integral_const_mul, smul_eq_mul,
    Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpolar_int : ∫ r in Ioi (0 : ℝ), r * (r ^ 2 + M ^ 2) ^ (1 / 2 : ℝ) *
        Real.exp (-τ * (r ^ 2 + M ^ 2)) =
      ∫ y in Ioi M, y ^ 2 * Real.exp (-τ * y ^ 2) := by
    have hy_int : IntegrableOn (fun y : ℝ ↦ y ^ 2 * Real.exp (-τ * y ^ 2)) (Ioi M) :=
      ((integrableOn_rpow_mul_exp_neg_mul_sq hτ (by norm_num : (-1 : ℝ) < 2)).mono_set
        (Ioi_subset_Ioi hM.le)).congr_fun (fun _ _ ↦ by norm_cast) measurableSet_Ioi
    have hr_int : IntegrableOn (fun r : ℝ ↦ r * (r ^ 2 + M ^ 2) ^ (1 / 2 : ℝ) *
        Real.exp (-τ * (r ^ 2 + M ^ 2))) (Ioi (0 : ℝ)) := by
      have h0 : IntegrableOn (fun r : ℝ ↦ (τ / 2)⁻¹ * Real.exp (-(τ / 2) * M ^ 2) *
          Real.exp (-(τ / 2) * r ^ 2)) (Ioi 0) :=
        (integrable_exp_neg_mul_sq (half_pos hτ)).integrableOn.const_mul _
      refine h0.mono' (Continuous.aestronglyMeasurable (Continuous.mul
        (continuous_id.mul (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)))
        (by fun_prop))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      rw [Real.norm_of_nonneg (by positivity)]
      have hsq_le : r * (r ^ 2 + M ^ 2) ^ (1 / 2 : ℝ) ≤ r ^ 2 + M ^ 2 := by
        have h1 : r ≤ Real.sqrt (r ^ 2 + M ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg M])
        rw [← Real.sqrt_eq_rpow]
        exact (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans_eq
          (Real.mul_self_sqrt (by positivity))
      have hle : r ^ 2 + M ^ 2 ≤ (τ / 2)⁻¹ * Real.exp ((τ / 2) * (r ^ 2 + M ^ 2)) := by
        calc r ^ 2 + M ^ 2 = (τ / 2)⁻¹ * ((τ / 2) * (r ^ 2 + M ^ 2)) := by field_simp
          _ ≤ (τ / 2)⁻¹ * Real.exp ((τ / 2) * (r ^ 2 + M ^ 2)) := by
            gcongr; linarith [Real.add_one_le_exp ((τ / 2) * (r ^ 2 + M ^ 2))]
      calc r * (r ^ 2 + M ^ 2) ^ (1 / 2 : ℝ) * Real.exp (-τ * (r ^ 2 + M ^ 2))
          ≤ ((τ / 2)⁻¹ * Real.exp ((τ / 2) * (r ^ 2 + M ^ 2))) * Real.exp (-τ * (r ^ 2 + M ^ 2)) :=
            mul_le_mul_of_nonneg_right (hsq_le.trans hle) (Real.exp_nonneg _)
        _ = (τ / 2)⁻¹ * Real.exp (-(τ / 2) * M ^ 2) * Real.exp (-(τ / 2) * r ^ 2) := by
            rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    have hftc : ∀ R : ℝ, 0 ≤ R →
        (∫ r in (0 : ℝ)..R, r * (r ^ 2 + M ^ 2) ^ (1 / 2 : ℝ) *
            Real.exp (-τ * (r ^ 2 + M ^ 2))) =
          ∫ y in M..Real.sqrt (R ^ 2 + M ^ 2), y ^ 2 * Real.exp (-τ * y ^ 2) := fun R _ ↦ by
      let G : ℝ → ℝ := fun y ↦ ∫ t in M..y, t ^ 2 * Real.exp (-τ * t ^ 2)
      have hG : ∀ y : ℝ, HasDerivAt G (y ^ 2 * Real.exp (-τ * y ^ 2)) y := fun y ↦
        intervalIntegral.integral_hasDerivAt_right
          (by fun_prop : Continuous _).continuousOn.intervalIntegrable
          ((by fun_prop : Continuous _).stronglyMeasurableAtFilter _ _) (by fun_prop)
      have hcomp : ∀ r ∈ uIcc (0 : ℝ) R, HasDerivAt (fun x ↦ G (Real.sqrt (x ^ 2 + M ^ 2)))
          (r * (r ^ 2 + M ^ 2) ^ (1 / 2 : ℝ) * Real.exp (-τ * (r ^ 2 + M ^ 2))) r := fun r _ ↦ by
        refine ((hG (Real.sqrt (r ^ 2 + M ^ 2))).comp r
          (hasDerivAt_sqrt_sq_add_sq hM r)).congr_deriv ?_
        rw [Real.sq_sqrt (by positivity), ← Real.sqrt_eq_rpow]
        have hsq : Real.sqrt (r ^ 2 + M ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp; rw [Real.sq_sqrt (by positivity)]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp
        (by fun_prop : Continuous _).continuousOn.intervalIntegrable]
      dsimp only [G]
      rw [zero_pow (by norm_num), zero_add, Real.sqrt_sq hM.le,
        intervalIntegral.integral_same, sub_zero]
    have htend1 := intervalIntegral_tendsto_integral_Ioi 0 hr_int tendsto_id
    have hle_top : Tendsto (fun R : ℝ ↦ Real.sqrt (R ^ 2 + M ^ 2)) atTop atTop :=
      tendsto_atTop_mono
        (fun R : ℝ ↦ Real.le_sqrt_of_sq_le (by linarith [sq_nonneg M] : R ^ 2 ≤ R ^ 2 + M ^ 2))
        tendsto_id
    have htend2 := intervalIntegral_tendsto_integral_Ioi M hy_int hle_top
    exact tendsto_nhds_unique (htend1.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR; exact hftc R hR)) htend2
  rw [hpolar_int, show Real.pi - -Real.pi = 2 * Real.pi by ring]
  field_simp; congr 2; ext y; ring_nf

private lemma integral_Ioi_comp_mul_left {c a : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf1 : IntegrableOn f (Ioi (c * a))) (hf2 : IntegrableOn (fun x ↦ f (c * x)) (Ioi a)) :
    ∫ y in Ioi (c * a), f y = c * ∫ x in Ioi a, f (c * x) := by
  have h1 := intervalIntegral_tendsto_integral_Ioi a hf2 tendsto_id
  have h2 := (intervalIntegral_tendsto_integral_Ioi (c * a) hf1
    (tendsto_id.const_mul_atTop hc)).const_mul c⁻¹
  have heq : ∀ R : ℝ, ∫ x in a..R, f (c * x) = c⁻¹ * ∫ y in (c * a)..(c * R), f y := fun R ↦ by
    simpa [smul_eq_mul] using intervalIntegral.integral_comp_mul_left (a := a) (b := R) f hc.ne'
  rw [tendsto_nhds_unique (h1.congr heq) h2]; field_simp

/-- Express `largeAreaRegulatedCasimirPerArea` for $a, \tau > 0$ as a single $\lfloor x \rfloor$
integral $\frac{\pi^2 \hbar c}{4 a^3} \int_0^\infty \lfloor x \rfloor x^2 e^{-\varepsilon x^2} dx$
with $\varepsilon = \tau (\pi / a)^2$. -/
theorem largeAreaRegulatedCasimirPerArea_eq_floor_integral {hbar c a τ : ℝ}
    (ha : 0 < a) (hτ : 0 < τ) :
    largeAreaRegulatedCasimirPerArea hbar c a τ =
      (hbar * c * Real.pi ^ 2 / (4 * a ^ 3)) *
        ∫ x in Ioi (0 : ℝ), (Nat.floor x : ℝ) * x ^ 2 *
          Real.exp (-(τ * (Real.pi / a) ^ 2) * x ^ 2) := by
  set α := Real.pi / a
  set ε := τ * α ^ 2
  have hα : 0 < α := by positivity
  have hε : 0 < ε := by positivity
  have hterm : ∀ n : ℕ,
      (∫ k : EuclideanSpace ℝ (Fin 2),
        ((2 * Real.pi) ^ 2)⁻¹ * (‖k‖ ^ 2 + (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2) ^ (1 / 2 : ℝ) *
          Real.exp (-τ * (‖k‖ ^ 2 + (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2))) =
      ((2 * Real.pi)⁻¹ * α ^ 3) *
        ∫ x in Ioi ((n + 1 : ℕ) : ℝ), x ^ 2 * Real.exp (-ε * x ^ 2) := fun n ↦ by
    have hM : 0 < α * ((n + 1 : ℕ) : ℝ) := by positivity
    have hsplit : Real.pi * ((n + 1 : ℕ) : ℝ) / a = α * ((n + 1 : ℕ) : ℝ) := by simp only [α]; ring
    have hf1 : IntegrableOn (fun y : ℝ ↦ y ^ 2 * Real.exp (-τ * y ^ 2))
        (Ioi (α * ((n + 1 : ℕ) : ℝ))) :=
      ((integrableOn_rpow_mul_exp_neg_mul_sq hτ (by norm_num : (-1 : ℝ) < 2)).mono_set
        (Ioi_subset_Ioi hM.le)).congr_fun (fun _ _ ↦ by norm_cast) measurableSet_Ioi
    have h0 : IntegrableOn (fun x : ℝ ↦ α ^ 2 * (x ^ 2 * Real.exp (-ε * x ^ 2)))
        (Ioi ((n + 1 : ℕ) : ℝ)) :=
      ((integrableOn_rpow_mul_exp_neg_mul_sq hε (by norm_num : (-1 : ℝ) < 2)).mono_set
        (Ioi_subset_Ioi (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)))).congr_fun
        (fun _ _ ↦ by norm_cast) measurableSet_Ioi |>.const_mul (α ^ 2)
    have hf2 : IntegrableOn (fun x : ℝ ↦ (α * x) ^ 2 * Real.exp (-τ * (α * x) ^ 2))
        (Ioi ((n + 1 : ℕ) : ℝ)) :=
      h0.congr_fun (fun x _ ↦ by simp only [ε]; ring_nf) measurableSet_Ioi
    rw [hsplit, plate_2d_mom_integral_eq hM hτ, integral_Ioi_comp_mul_left hα hf1 hf2]
    have heq : (fun x : ℝ ↦ (α * x) ^ 2 * Real.exp (-τ * (α * x) ^ 2)) =
        fun x : ℝ ↦ α ^ 2 * (x ^ 2 * Real.exp (-ε * x ^ 2)) := by ext x; simp only [ε]; ring_nf
    rw [heq, integral_const_mul]; ring
  have hsum : (∑' n : ℕ, ∫ x in Ioi ((n + 1 : ℕ) : ℝ), x ^ 2 * Real.exp (-ε * x ^ 2)) =
      ∫ x in Ioi (0 : ℝ), (Nat.floor x : ℝ) * x ^ 2 * Real.exp (-ε * x ^ 2) := by
    have hbase_int : IntegrableOn (fun x : ℝ ↦ x ^ 2 * Real.exp (-ε * x ^ 2)) (Ioi (0 : ℝ)) :=
      (integrableOn_rpow_mul_exp_neg_mul_sq hε (by norm_num : (-1 : ℝ) < 2)).congr_fun
        (fun x _ ↦ by norm_cast) measurableSet_Ioi
    have hfloor_int : IntegrableOn (fun x : ℝ ↦ (Nat.floor x : ℝ) * x ^ 2 *
        Real.exp (-ε * x ^ 2)) (Ioi (0 : ℝ)) := by
      have hx3 : IntegrableOn (fun x : ℝ ↦ x ^ 3 * Real.exp (-ε * x ^ 2)) (Ioi (0 : ℝ)) :=
        (integrableOn_rpow_mul_exp_neg_mul_sq hε (by norm_num : (-1 : ℝ) < 3)).congr_fun
          (fun x _ ↦ by norm_cast) measurableSet_Ioi
      refine hx3.mono' ((measurable_natFloor.mul (measurable_id.pow_const 2) |>.mul
          (((measurable_id.pow_const 2).const_mul (-ε)).exp)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      have hfl : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx.le
      rw [Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfl (sq_nonneg x))
        (Real.exp_nonneg _)).trans_eq (by ring)
    have hnn_g : ∀ x : ℝ, 0 ≤ x ^ 2 * Real.exp (-ε * x ^ 2) := fun x ↦ by positivity
    have hIoi_eq : ∀ n : ℕ,
        (∫ x in Ioi ((n + 1 : ℕ) : ℝ), x ^ 2 * Real.exp (-ε * x ^ 2)) =
          ∫ x in Ioi (0 : ℝ), (Ici ((n + 1 : ℕ) : ℝ)).indicator
            (fun y ↦ y ^ 2 * Real.exp (-ε * y ^ 2)) x := fun n ↦ by
      rw [setIntegral_congr_set Ioi_ae_eq_Ici, ← integral_indicator measurableSet_Ici,
        ← integral_indicator measurableSet_Ioi, Set.indicator_indicator,
        Set.inter_eq_right.mpr (Ici_subset_Ioi.mpr (by positivity))]
    have hpoint : ∀ x ∈ Ioi (0 : ℝ),
        (∑' n : ℕ, ENNReal.ofReal ((Ici ((n + 1 : ℕ) : ℝ)).indicator
            (fun y ↦ y ^ 2 * Real.exp (-ε * y ^ 2)) x)) =
          ENNReal.ofReal ((Nat.floor x : ℝ) * x ^ 2 * Real.exp (-ε * x ^ 2)) := by
      intro x (hx : 0 < x)
      let S : Finset ℕ := Finset.range (Nat.floor x)
      have hsupp : ∀ n : ℕ, n ∉ S →
          ENNReal.ofReal ((Ici ((n + 1 : ℕ) : ℝ)).indicator
            (fun y ↦ y ^ 2 * Real.exp (-ε * y ^ 2)) x) = 0 := fun n hn ↦ by
        simp only [S, Finset.mem_range, not_lt] at hn
        have hxlt : x < ((n + 1 : ℕ) : ℝ) := by
          have := Nat.lt_floor_add_one x
          have : ((Nat.floor x + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.add_le_add_right hn 1
          push_cast at *; linarith
        rw [Set.indicator_of_notMem (by simp only [mem_Ici, not_le]; exact hxlt),
          ENNReal.ofReal_zero]
      rw [tsum_eq_sum hsupp]
      have hmem : ∀ n ∈ S,
          ENNReal.ofReal ((Ici ((n + 1 : ℕ) : ℝ)).indicator
            (fun y ↦ y ^ 2 * Real.exp (-ε * y ^ 2)) x) =
            ENNReal.ofReal (x ^ 2 * Real.exp (-ε * x ^ 2)) := fun n hn ↦ by
        simp only [S, Finset.mem_range] at hn
        rw [Set.indicator_of_mem
          (mem_Ici.mpr (le_trans (by exact_mod_cast hn) (Nat.floor_le hx.le)))]
      rw [Finset.sum_congr rfl hmem, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
    have hlint_eq : (∑' n : ℕ, ENNReal.ofReal
          (∫ x in Ioi ((n + 1 : ℕ) : ℝ), x ^ 2 * Real.exp (-ε * x ^ 2))) =
        ENNReal.ofReal (∫ x in Ioi (0 : ℝ),
          (Nat.floor x : ℝ) * x ^ 2 * Real.exp (-ε * x ^ 2)) := by
      have hterm_lint : ∀ n : ℕ, ENNReal.ofReal
            (∫ x in Ioi ((n + 1 : ℕ) : ℝ), x ^ 2 * Real.exp (-ε * x ^ 2)) =
          ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((Ici ((n + 1 : ℕ) : ℝ)).indicator
            (fun y ↦ y ^ 2 * Real.exp (-ε * y ^ 2)) x) := fun n ↦ by
        rw [hIoi_eq n, ← ofReal_integral_eq_lintegral_ofReal
          ((hbase_int.mono_set (Ici_subset_Ioi.mpr (by positivity))).integrable_indicator
            measurableSet_Ici).restrict
          (ae_of_all _ fun x ↦ by
            dsimp; by_cases hx : x ∈ Ici ((n + 1 : ℕ) : ℝ)
            · rw [Set.indicator_of_mem hx]; exact hnn_g x
            · rw [Set.indicator_of_notMem hx])]
      simp_rw [hterm_lint]
      rw [← lintegral_tsum (fun n ↦ (Measurable.ennreal_ofReal
          (Measurable.indicator (by fun_prop) measurableSet_Ici)).aemeasurable),
        setLIntegral_congr_fun measurableSet_Ioi hpoint,
        ← ofReal_integral_eq_lintegral_ofReal hfloor_int
          (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦ by positivity)]
    have hsum_nn : Summable fun n : ℕ ↦
        ∫ x in Ioi ((n + 1 : ℕ) : ℝ), x ^ 2 * Real.exp (-ε * x ^ 2) := by
      have h_ne : (∑' n : ℕ, ENNReal.ofReal
          (∫ x in Ioi ((n + 1 : ℕ) : ℝ), x ^ 2 * Real.exp (-ε * x ^ 2))) ≠ ⊤ := by
        rw [hlint_eq]; exact ENNReal.ofReal_ne_top
      exact (NNReal.summable_coe.mpr
        (ENNReal.summable_toNNReal_of_tsum_ne_top h_ne)).congr fun n ↦ by
        change (ENNReal.ofReal _).toReal = _
        rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun x _ ↦ hnn_g x)]
    rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ setIntegral_nonneg measurableSet_Ioi fun x _ ↦ hnn_g x) hsum_nn] at hlint_eq
    exact (ENNReal.ofReal_eq_ofReal_iff
      (tsum_nonneg fun n ↦ setIntegral_nonneg measurableSet_Ioi fun x _ ↦ hnn_g x)
      (setIntegral_nonneg measurableSet_Ioi fun x _ ↦ by positivity)).mp hlint_eq
  rw [largeAreaRegulatedCasimirPerArea_def, show (fun n : ℕ ↦ ∫ k : EuclideanSpace ℝ (Fin 2),
        ((2 * Real.pi) ^ 2)⁻¹ * (‖k‖ ^ 2 + (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2) ^ (1 / 2 : ℝ) *
          Real.exp (-τ * (‖k‖ ^ 2 + (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2))) =
      fun n : ℕ ↦ ((2 * Real.pi)⁻¹ * α ^ 3) *
        ∫ x in Ioi ((n + 1 : ℕ) : ℝ), x ^ 2 * Real.exp (-ε * x ^ 2) from funext hterm,
    tsum_mul_left, hsum, ← mul_assoc]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have ha0 : a ≠ 0 := ha.ne'
  rw [show (hbar * c / 2) * ((2 * Real.pi)⁻¹ * α ^ 3) = hbar * c * Real.pi ^ 2 / (4 * a ^ 3) by
    simp only [α]; field_simp; ring]

/-- Parallel-plate heat-kernel subtraction prescription subtracting the bulk $\tau^{-2}$ term and
the single-plate $\tau^{-3/2}$ self-energy term, with zero logarithmic or finite local
counterterms. -/
@[expose] noncomputable def plateFinitePartPrescription (hbar c a : ℝ) :
    FinitePartPrescription where
  exponents := {(3 / 2 : ℝ), (2 : ℝ)}
  exponents_pos := by
    intro β hβ; simp only [Finset.mem_insert, Finset.mem_singleton] at hβ
    rcases hβ with rfl | rfl <;> norm_num
  coeff β :=
    if β = 2 then hbar * c * a / (8 * Real.pi ^ 2)
    else if β = 3 / 2 then -(hbar * c) / (32 * Real.sqrt Real.pi)
    else 0
  logCoeff := 0
  refScale := 1
  refScale_pos := one_pos
  localCounterterm := 0

/-- Minimal-subtraction heat-kernel finite part of `largeAreaRegulatedCasimirPerArea` under
`plateFinitePartPrescription` equals `scalarCasimirPerArea`. -/
theorem finitePart_largeAreaRegulatedCasimirPerArea {hbar c a : ℝ} (ha : 0 < a) :
    finitePart (plateFinitePartPrescription hbar c a) (largeAreaRegulatedCasimirPerArea hbar c a) =
      scalarCasimirPerArea hbar c a := by
  have hsub : Tendsto (fun τ : ℝ ↦
      largeAreaRegulatedCasimirPerArea hbar c a τ -
        (∑ β ∈ (plateFinitePartPrescription hbar c a).exponents,
          (plateFinitePartPrescription hbar c a).coeff β * τ ^ (-β)) -
        (plateFinitePartPrescription hbar c a).logCoeff *
          Real.log ((plateFinitePartPrescription hbar c a).refScale ^ 2 * τ))
      (𝓝[>] (0 : ℝ)) (𝓝 (scalarCasimirPerArea hbar c a)) := by
    have heq : (fun τ : ℝ ↦
        largeAreaRegulatedCasimirPerArea hbar c a τ -
          (∑ β ∈ (plateFinitePartPrescription hbar c a).exponents,
            (plateFinitePartPrescription hbar c a).coeff β * τ ^ (-β)) -
          (plateFinitePartPrescription hbar c a).logCoeff *
            Real.log ((plateFinitePartPrescription hbar c a).refScale ^ 2 * τ)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun τ : ℝ ↦ -(hbar * c * Real.pi ^ 2 / (4 * a ^ 3)) *
          ∫ x in Ioi (0 : ℝ), (x - (Nat.floor x : ℝ) - 1 / 2) *
            plateG0 (τ * (Real.pi / a) ^ 2) x := by
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
      set ε := τ * (Real.pi / a) ^ 2
      have hε : 0 < ε := by positivity
      have hi3 : ∫ x in Ioi (0 : ℝ), x ^ 3 * Real.exp (-ε * x ^ 2) = 1 / (2 * ε ^ 2) := by
        have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 3) (b := ε) zero_lt_two
          (by norm_num) hε
        have hcongr : ∫ x in Ioi (0 : ℝ), x ^ 3 * Real.exp (-ε * x ^ 2) =
            ∫ x in Ioi (0 : ℝ), x ^ (3 : ℝ) * Real.exp (-ε * x ^ (2 : ℝ)) :=
          setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by norm_cast
        rw [hcongr, h, show ((3 : ℝ) + 1) / 2 = (2 : ℝ) by norm_num,
          show -((3 : ℝ) + 1) / 2 = -(2 : ℝ) by norm_num, Real.Gamma_two, Real.rpow_neg hε.le]
        norm_cast; field_simp
      have hi2 : ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-ε * x ^ 2) =
          Real.sqrt Real.pi / (4 * ε ^ (3 / 2 : ℝ)) := by
        have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := ε) zero_lt_two
          (by norm_num) hε
        have hcongr : ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-ε * x ^ 2) =
            ∫ x in Ioi (0 : ℝ), x ^ (2 : ℝ) * Real.exp (-ε * x ^ (2 : ℝ)) :=
          setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by norm_cast
        have hG : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
          rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
            Real.Gamma_one_half_eq]
        rw [hcongr, h, show ((2 : ℝ) + 1) / 2 = (3 / 2 : ℝ) by norm_num,
          show -((2 : ℝ) + 1) / 2 = -(3 / 2 : ℝ) by norm_num, hG, Real.rpow_neg hε.le]
        field_simp; ring
      have hint3 : IntegrableOn (fun x : ℝ ↦ x ^ 3 * Real.exp (-ε * x ^ 2)) (Ioi (0 : ℝ)) :=
        (integrableOn_rpow_mul_exp_neg_mul_sq hε (by norm_num : (-1 : ℝ) < 3)).congr_fun
          (fun _ _ ↦ by norm_cast) measurableSet_Ioi
      have hint2 : IntegrableOn (fun x : ℝ ↦ (1 / 2 : ℝ) * (x ^ 2 * Real.exp (-ε * x ^ 2)))
          (Ioi (0 : ℝ)) :=
        ((integrableOn_rpow_mul_exp_neg_mul_sq hε (by norm_num : (-1 : ℝ) < 2)).congr_fun
          (fun _ _ ↦ by norm_cast) measurableSet_Ioi).const_mul _
      have hintfl : IntegrableOn (fun x : ℝ ↦ (Nat.floor x : ℝ) * plateG0 ε x) (Ioi (0 : ℝ)) := by
        have hcont : Continuous (fun x ↦ plateG0 ε x) := by
          simp_rw [plateG0_def]; fun_prop
        refine hint3.mono' ((measurable_natFloor.mul hcont.measurable).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
        have hfl := Nat.floor_le hx.le
        rw [Real.norm_of_nonneg (by rw [plateG0_def]; positivity)]
        calc (Nat.floor x : ℝ) * plateG0 ε x
            = ((Nat.floor x : ℝ) * x ^ 2) * Real.exp (-ε * x ^ 2) := by rw [plateG0_def]; ring
          _ ≤ (x * x ^ 2) * Real.exp (-ε * x ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfl (sq_nonneg x))
                (Real.exp_nonneg _)
          _ = x ^ 3 * Real.exp (-ε * x ^ 2) := by ring
      have hsplit : (∫ x in Ioi (0 : ℝ), (Nat.floor x : ℝ) * x ^ 2 * Real.exp (-ε * x ^ 2)) =
          (∫ x in Ioi (0 : ℝ), x ^ 3 * Real.exp (-ε * x ^ 2)) -
            (∫ x in Ioi (0 : ℝ), (1 / 2 : ℝ) * (x ^ 2 * Real.exp (-ε * x ^ 2))) -
            (∫ x in Ioi (0 : ℝ), (x - (Nat.floor x : ℝ) - 1 / 2) * plateG0 ε x) := by
        have hfun : (fun x : ℝ ↦ (x ^ 3 * Real.exp (-ε * x ^ 2) -
              (1 / 2 : ℝ) * (x ^ 2 * Real.exp (-ε * x ^ 2))) -
              (Nat.floor x : ℝ) * plateG0 ε x) =
            fun x : ℝ ↦ (x - (Nat.floor x : ℝ) - 1 / 2) * plateG0 ε x := by
          ext x; simp only [plateG0_def]; ring
        have hrew : (fun x : ℝ ↦ (Nat.floor x : ℝ) * x ^ 2 * Real.exp (-ε * x ^ 2)) =
            fun x : ℝ ↦ (Nat.floor x : ℝ) * plateG0 ε x := by
          ext x; simp only [plateG0_def]; ring
        have hsub1 := integral_sub (hint3.sub hint2) hintfl
        have hsub2 := integral_sub hint3 hint2
        change (∫ x in Ioi (0 : ℝ), (Nat.floor x : ℝ) * x ^ 2 * Real.exp (-ε * x ^ 2)) = _
        rw [hrew]; dsimp only [Pi.sub_apply] at hsub1 hsub2
        rw [← hfun, hsub1, hsub2]; ring
      have hsum_coeff : (∑ β ∈ (plateFinitePartPrescription hbar c a).exponents,
          (plateFinitePartPrescription hbar c a).coeff β * τ ^ (-β)) =
          (hbar * c * a / (8 * Real.pi ^ 2)) * τ ^ (-(2 : ℝ)) -
            (hbar * c / (32 * Real.sqrt Real.pi)) * τ ^ (-(3 / 2 : ℝ)) := by
        simp only [plateFinitePartPrescription]
        rw [Finset.sum_pair (by norm_num : (3 / 2 : ℝ) ≠ 2)]
        have hne : (3 / 2 : ℝ) ≠ 2 := by norm_num
        simp [hne]; ring
      rw [largeAreaRegulatedCasimirPerArea_eq_floor_integral ha hτ, hsplit, hi3, integral_const_mul,
        hi2, hsum_coeff]
      simp only [plateFinitePartPrescription, zero_mul, sub_zero]
      have hε_pow : ε ^ (3 / 2 : ℝ) = τ ^ (3 / 2 : ℝ) * (Real.pi / a) ^ 3 := by
        rw [show ε = τ * (Real.pi / a) ^ 2 by rfl, Real.mul_rpow hτ.le (by positivity),
          ← Real.rpow_natCast (Real.pi / a) 2, ← Real.rpow_mul (by positivity)]
        norm_num
      have hε_sq : ε ^ 2 = τ ^ 2 * (Real.pi / a) ^ 4 := by simp only [ε]; ring
      have htau2 : τ ^ (-(2 : ℝ)) = (τ ^ 2)⁻¹ := by rw [Real.rpow_neg hτ.le]; norm_cast
      have htau32 : τ ^ (-(3 / 2 : ℝ)) = (τ ^ (3 / 2 : ℝ))⁻¹ := Real.rpow_neg hτ.le (3 / 2)
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have ha0 : a ≠ 0 := ha.ne'
      have htau0 : τ ≠ 0 := hτ.ne'
      have htau32_0 : τ ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hτ _).ne'
      rw [hε_pow, hε_sq, htau2, htau32]
      field_simp; ring_nf; simp only [Real.sq_sqrt Real.pi_pos.le]; ring
    refine Tendsto.congr' heq.symm ?_
    have ht_eps : Tendsto (fun τ : ℝ ↦ τ * (Real.pi / a) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, by
        filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ); exact mul_pos hτ (by positivity)⟩
      have h0 : Tendsto (fun τ : ℝ ↦ τ * (Real.pi / a) ^ 2) (𝓝 (0 : ℝ))
          (𝓝 (0 * (Real.pi / a) ^ 2)) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hlim_eq : -(hbar * c * Real.pi ^ 2 / (4 * a ^ 3)) * (1 / 360 : ℝ) =
        scalarCasimirPerArea hbar c a := by rw [scalarCasimirPerArea_def]; ring
    rw [← hlim_eq]
    exact (euler_maclaurin_remainder_tendsto.comp ht_eps).const_mul
      (-(hbar * c * Real.pi ^ 2 / (4 * a ^ 3)))
  rw [finitePart_def, plateFinitePartPrescription, add_zero, minimalFinitePart_def]
  exact hsub.limUnder_eq

/-- Agreement between the heat-kernel finite part of the $L \to \infty$ finite-box stochastic
Casimir trace per unit area and the zeta-regularized result `plateZetaExpression hbar c mu a 0`. -/
theorem finitePart_largeAreaRegulatedCasimirPerArea_eq_zeta_zero {hbar c mu a : ℝ} (ha : 0 < a) :
    finitePart (plateFinitePartPrescription hbar c a) (largeAreaRegulatedCasimirPerArea hbar c a) =
      (plateZetaExpression hbar c mu a 0).re := by
  rw [finitePart_largeAreaRegulatedCasimirPerArea ha,
    plateZetaExpression_zero_eq_scalarCasimirPerArea, Complex.ofReal_re]

/-- Direct bridge equating the $\tau \to 0^+$ minimal-subtraction finite part of
$\lim_{L \to \infty} L^{-2}\,\mathrm{finiteBoxCasimirTrace}$ to `scalarCasimirPerArea` and
`plateZetaExpression ... 0` (`eq:scalar-casimir-per-area`, `eq:scalar-plate-result-app`). -/
theorem finitePart_lim_finiteBoxCasimirTrace_div_sq {hbar c mu a : ℝ} (ha : 0 < a) :
    finitePart (plateFinitePartPrescription hbar c a)
        (fun τ ↦ limUnder atTop (fun L ↦ finiteBoxCasimirTrace hbar c L a τ / L ^ 2)) =
      scalarCasimirPerArea hbar c a ∧
      scalarCasimirPerArea hbar c a = (plateZetaExpression hbar c mu a 0).re := by
  have heq : finitePart (plateFinitePartPrescription hbar c a)
        (fun τ ↦ limUnder atTop (fun L ↦ finiteBoxCasimirTrace hbar c L a τ / L ^ 2)) =
      finitePart (plateFinitePartPrescription hbar c a)
        (largeAreaRegulatedCasimirPerArea hbar c a) := by
    rw [finitePart_def, finitePart_def, minimalFinitePart_def, minimalFinitePart_def]
    congr 1; refine congrArg Filter.lim (Filter.map_congr ?_)
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    rw [(tendsto_finiteBoxCasimirTrace_div_sq ha hτ).limUnder_eq]
  rw [heq, finitePart_largeAreaRegulatedCasimirPerArea ha]
  exact ⟨rfl, by rw [plateZetaExpression_zero_eq_scalarCasimirPerArea, Complex.ofReal_re]⟩

/-- Direct large-area, $\tau \to 0^+$ stochastic trace evaluation
(`eq:expected-stochastic-per-area-scalar`): combining `plate_stochastic_trace_identity`,
`tendsto_finiteBoxCasimirTrace_div_sq`, and `finitePart_largeAreaRegulatedCasimirPerArea`. -/
theorem finitePart_lim_plate_stochastic_div_sq {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace Ω] {P : Measure Ω}
    (b : HilbertBasis ((Fin 2 → ℤ) × ℕ) ℂ H)
    {a hbar c g mu : ℝ} (ha : 0 < a) (hhbar : 0 ≤ hbar) (hc : 0 ≤ c) (hg : 0 < g)
    {ξ : (Fin 2 → ℤ) × ℕ → Ω → ℂ} (hξ : IsWhiteNoiseModes ξ P) :
    finitePart (plateFinitePartPrescription hbar c a)
        (fun τ ↦ limUnder atTop (fun L ↦
          (∫ ω, regulatedInteractionEnergy b
            (fun p ↦ plateEigenvalue L a p.1 p.2) hbar c g τ ξ ω ∂P) / L ^ 2)) =
      scalarCasimirPerArea hbar c a ∧
      scalarCasimirPerArea hbar c a = (plateZetaExpression hbar c mu a 0).re := by
  have heq : finitePart (plateFinitePartPrescription hbar c a)
        (fun τ ↦ limUnder atTop (fun L ↦
          (∫ ω, regulatedInteractionEnergy b
            (fun p ↦ plateEigenvalue L a p.1 p.2) hbar c g τ ξ ω ∂P) / L ^ 2)) =
      finitePart (plateFinitePartPrescription hbar c a)
        (fun τ ↦ limUnder atTop (fun L ↦ finiteBoxCasimirTrace hbar c L a τ / L ^ 2)) := by
    rw [finitePart_def, finitePart_def, minimalFinitePart_def, minimalFinitePart_def]
    congr 1; refine congrArg Filter.lim (Filter.map_congr ?_)
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    congr 2; refine congrArg Filter.lim (Filter.map_congr ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L (hL : 0 < L)
    rw [(plate_stochastic_trace_identity b hL ha hhbar hc hg hτ hξ).2]
  rw [heq]; exact finitePart_lim_finiteBoxCasimirTrace_div_sq ha

end Papers.arxiv_2605_06693
