module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irshadullah Khan, Bilal Khan, "A
   Quadratic-Form Representation of the Scalar Casimir Trace from Codimension-Three Riesz
   Reduction", arXiv:2605.06693 (v2), https://arxiv.org/abs/2605.06693. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06693.Defs
public import Papers.arxiv_2605_06693.RieszReduction
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Gaussian Generalized Sources and Prescribed-Covariance Stochastic Trace Identity

Formalization of Assumption 2.1 (`ass:L_B`), Section 5 (`sec:stochastic`), and Section 6
(`sec:renormalized`) of arXiv:2605.06693v2 (*A Quadratic-Form Representation of the Scalar Casimir
Trace from Codimension-Three Riesz Reduction*):
- Compact-resolvent spectral traces `spectralHeatPowerTrace`
  ($\mathrm{Tr}(L_B^p e^{-\tau L_B}) = \sum_j \lambda_j^p e^{-\tau \lambda_j}$),
  exponential damping summability `summable_rpow_mul_exp_neg`, the regularized scalar Casimir
  trace `regularizedCasimirTrace` ($\mathcal{E}_\tau(L_B)$), complex fractional Hilbert scale
  membership `MemComplexHilbertScale` and norm `complexHilbertScaleNorm`
  ($\|v\|_{\mathcal{H}_B^r}^2 = \sum_j \lambda_j^r |v_j|^2$), and fractional powers
  `fractionalPowerOp` ($L_B^p$).
- White-noise mode predicate `IsWhiteNoiseModes` ($\mathbb{E}[\xi_j] = 0$,
  $\mathbb{E}[\overline{\xi_i}\xi_j] = \delta_{ij}$), its canonical infinite-dimensional standard
  Gaussian realization `stdGaussianWhiteNoise` on $(\mathbb{N} \to \mathbb{R}, \bigotimes_n
  \mathcal{N}(0, 1))$, negative Sobolev $L^2(\Omega; \mathcal{H}_B^{-r})$ convergence
  `negativeSobolev_secondMoment`, isonormal white-noise pairing `whiteNoisePairing`, and the
  unregularized generalized source pairing `generalizedSourcePairing`
  ($\sigma(\varphi) = (\hbar c / g)^{1/2} \xi(L_B^{3/4} \varphi)$ on $\mathcal{H}_B^{3/2}$) with
  covariance `generalizedSourcePairing_covariance`.
- Heat-regularized Gaussian generalized source `regulatedSource`
  ($\sigma_\tau = (\hbar c / g)^{1/2} L_B^{3/4} e^{-\tau L_B / 2} \xi$), its second moment
  `integral_norm_sq_regulatedSource`, its prescribed covariance quadratic form
  `regulatedSource_covariance_inner`, the brane Green multiplier `greenMultiplier` ($g L_B^{-1}$),
  and the regulated brane interaction energy `regulatedInteractionEnergy`
  ($U_\tau = \frac{1}{2}\langle \sigma_\tau, g L_B^{-1} \sigma_\tau \rangle$).
- **Theorem 5.2** (`stochastic_trace_identity`):
  $\mathbb{E}[U_\tau] = \frac{\hbar c}{2} \mathrm{Tr}(L_B^{1/2} e^{-\tau L_B})$ for all
  $\tau > 0$.
- **Definitions 6.1–6.2** (`renormCasimirTrace`, `renormStochasticEnergy`) and
  **Proposition 6.3** (`renormalized_equality`):
  $\mathbb{E}[U_{\mathcal{R}}] = E_{\mathrm{Cas},\mathcal{R}}(L_B)$ for every heat-kernel
  finite-part prescription $\mathcal{R}$.
- Bridge between continuous-functional-calculus resolvents (`RieszReduction`) and eigenbasis
  multipliers (`greenMultiplier`, `fractionalPowerOp`, `stochastic_trace_identity_of_mediator`).

## Main declarations

- `Papers.arxiv_2605_06693.spectralHeatPowerTrace`, `summable_rpow_mul_exp_neg`,
  `regularizedCasimirTrace`
- `Papers.arxiv_2605_06693.MemComplexHilbertScale`, `complexHilbertScaleNorm`,
  `fractionalPowerOp`
- `Papers.arxiv_2605_06693.IsWhiteNoiseModes`, `stdGaussianMeasure`, `stdGaussianWhiteNoise`,
  `isWhiteNoiseModes_stdGaussianWhiteNoise`, `negativeSobolev_secondMoment`
- `Papers.arxiv_2605_06693.whiteNoisePairing`, `whiteNoisePairing_inner`,
  `generalizedSourcePairing`, `generalizedSourcePairing_covariance`
- `Papers.arxiv_2605_06693.regulatedSourceCoeff`, `regulatedSource`,
  `integral_norm_sq_regulatedSource`, `regulatedSource_covariance_inner`
- `Papers.arxiv_2605_06693.greenMultiplier`, `regulatedInteractionEnergy`,
  `stochastic_trace_identity`
- `Papers.arxiv_2605_06693.renormCasimirTrace`, `renormStochasticEnergy`,
  `renormalized_equality`, `renormCasimirTrace_scheme_shift`
- `Papers.arxiv_2605_06693.greenMultiplier_eq_smul_resolvent`,
  `braneRestrictedMediator_eq_greenMultiplier`, `invPower_eq_fractionalPowerOp`,
  `stochastic_trace_identity_of_mediator`

## Source correspondence

Corresponds to `brane_reisz_v18__1_.tex` (`arXiv:2605.06693v2`):
- Section 2: compact-resolvent spectral hypotheses and heat-trace summability.
- Section 5: Hilbert scale `eq:white-noise-expansion`,
  unregularized generalized source pairing (L835–850), heat-regularized source
  `eq:sigma-tau`–`eq:sigma-covariance`, regulated interaction energy
  `eq:regulated-U`, and Theorem 5.2 (`thm:stochastic-trace`,
  `eq:stochastic-trace-identity`).
- Section 6: Definition 6.1 (`eq:renorm-casimir`),
  Definition 6.2 (`eq:renorm-stochastic-energy`), Proposition 6.3
  (`prop:renormalized-equality`, `eq:renormalized-equality`), and Remark 6.4.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ComplexInnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2605_06693

/-! ### 1. Compact-Resolvent Spectral Traces and Complex Fractional Hilbert Scale -/

/-- Spectral power-heat trace
$\mathrm{Tr}(L_B^p e^{-\tau L_B}) = \sum_j \lambda_j^p e^{-\tau \lambda_j}$ for a
compact-resolvent operator with eigenvalues `eigval : ι → ℝ`. -/
noncomputable def spectralHeatPowerTrace {ι : Type*} (eigval : ι → ℝ) (p τ : ℝ) : ℝ :=
  ∑' j : ι, (eigval j) ^ p * Real.exp (-τ * eigval j)

theorem spectralHeatPowerTrace_def {ι : Type*} (eigval : ι → ℝ) (p τ : ℝ) :
    spectralHeatPowerTrace eigval p τ = ∑' j : ι, (eigval j) ^ p * Real.exp (-τ * eigval j) := by
  unfold spectralHeatPowerTrace
  rfl

theorem spectralHeatPowerTrace_nonneg {ι : Type*} {eigval : ι → ℝ} (heig : ∀ j, 0 ≤ eigval j)
    (p τ : ℝ) :
    0 ≤ spectralHeatPowerTrace eigval p τ :=
  tsum_nonneg fun j ↦ mul_nonneg (Real.rpow_nonneg (heig j) p) (Real.exp_nonneg _)

/-- Elementary uniform bound $x^p e^{-\tau x} \le C e^{-(\tau / 2) x}$ for $x \ge \ell_B > 0$
and $\tau > 0$. -/
private theorem exists_rpow_mul_exp_neg_bound {ellB p τ : ℝ} (hellB : 0 < ellB) (hτ : 0 < τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ellB ≤ x →
      x ^ p * Real.exp (-τ * x) ≤ C * Real.exp (-(τ / 2) * x) := by
  by_cases hp : p ≤ 0
  · refine ⟨ellB ^ p, Real.rpow_nonneg hellB.le p, fun x hx ↦ ?_⟩
    have hx_pos : 0 < x := hellB.trans_le hx
    have hpow : x ^ p ≤ ellB ^ p := Real.rpow_le_rpow_of_nonpos hellB hx hp
    have hexp : Real.exp (-τ * x) ≤ Real.exp (-(τ / 2) * x) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc
      x ^ p * Real.exp (-τ * x) ≤ ellB ^ p * Real.exp (-τ * x) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
      _ ≤ ellB ^ p * Real.exp (-(τ / 2) * x) :=
        mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hellB.le p)
  · push Not at hp
    set n : ℕ := ⌈p⌉₊
    have hpn : p ≤ (n : ℝ) := Nat.le_ceil p
    have hhalf : 0 < τ / 2 := half_pos hτ
    set C : ℝ := 1 + (n.factorial : ℝ) * (τ / 2)⁻¹ ^ n
    have hC : 0 ≤ C := by positivity
    refine ⟨C, hC, fun x hx ↦ ?_⟩
    have hx_pos : 0 < x := hellB.trans_le hx
    have hx_rpow : x ^ p ≤ 1 + x ^ n := by
      rcases le_or_gt x 1 with hx1 | hx1
      · have : x ^ p ≤ 1 := Real.rpow_le_one hx_pos.le hx1 hp.le
        linarith [pow_nonneg hx_pos.le n]
      · have h1 : x ^ p ≤ x ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le hpn
        rw [Real.rpow_natCast] at h1
        linarith
    have hy_nonneg : 0 ≤ (τ / 2) * x := by positivity
    have hsum_exp : ((τ / 2) * x) ^ n / (n.factorial : ℝ) ≤ Real.exp ((τ / 2) * x) := by
      have hle := Real.sum_le_exp_of_nonneg hy_nonneg (n + 1)
      exact (Finset.single_le_sum (f := fun k ↦ ((τ / 2) * x) ^ k / (k.factorial : ℝ))
        (fun k _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans hle
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hxn_exp : x ^ n * Real.exp (-(τ / 2) * x) ≤ (n.factorial : ℝ) * (τ / 2)⁻¹ ^ n := by
      have hmul : ((τ / 2) * x) ^ n ≤ (n.factorial : ℝ) * Real.exp ((τ / 2) * x) :=
        (div_le_iff₀' hfac_pos).mp hsum_exp
      rw [mul_pow] at hmul
      have h1 : x ^ n ≤ (n.factorial : ℝ) * (τ / 2)⁻¹ ^ n * Real.exp ((τ / 2) * x) := by
        have hpos_pow : 0 < (τ / 2) ^ n := pow_pos hhalf n
        calc
          x ^ n = ((τ / 2) ^ n)⁻¹ * ((τ / 2) ^ n * x ^ n) := by field_simp
          _ ≤ ((τ / 2) ^ n)⁻¹ * ((n.factorial : ℝ) * Real.exp ((τ / 2) * x)) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpos_pow.le)
          _ = (n.factorial : ℝ) * (τ / 2)⁻¹ ^ n * Real.exp ((τ / 2) * x) := by
            rw [inv_pow]; ring
      calc
        x ^ n * Real.exp (-(τ / 2) * x)
            ≤ ((n.factorial : ℝ) * (τ / 2)⁻¹ ^ n * Real.exp ((τ / 2) * x)) *
                Real.exp (-(τ / 2) * x) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
        _ = (n.factorial : ℝ) * (τ / 2)⁻¹ ^ n *
              (Real.exp ((τ / 2) * x) * Real.exp (-((τ / 2) * x))) := by ring_nf
        _ = (n.factorial : ℝ) * (τ / 2)⁻¹ ^ n := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hsplit_exp : Real.exp (-τ * x) = Real.exp (-(τ / 2) * x) * Real.exp (-(τ / 2) * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp_le : Real.exp (-τ * x) ≤ Real.exp (-(τ / 2) * x) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc
      x ^ p * Real.exp (-τ * x)
          ≤ (1 + x ^ n) * Real.exp (-τ * x) :=
            mul_le_mul_of_nonneg_right hx_rpow (Real.exp_nonneg _)
      _ = Real.exp (-τ * x) + (x ^ n * Real.exp (-(τ / 2) * x)) * Real.exp (-(τ / 2) * x) := by
            rw [hsplit_exp]; ring
      _ ≤ 1 * Real.exp (-(τ / 2) * x) +
            ((n.factorial : ℝ) * (τ / 2)⁻¹ ^ n) * Real.exp (-(τ / 2) * x) := by
            rw [one_mul]
            exact add_le_add hexp_le (mul_le_mul_of_nonneg_right hxn_exp (Real.exp_nonneg _))
      _ = C * Real.exp (-(τ / 2) * x) := by simp only [C]; ring

/-- Under Assumption 2.1 (`ass:L_B`), $\sum_j \lambda_j^p e^{-\tau \lambda_j}$ is summable for
every real exponent $p$ and every $\tau > 0$. -/
theorem summable_rpow_mul_exp_neg {ι : Type*} {eigval : ι → ℝ} {ellB : ℝ}
    (hellB : 0 < ellB) (heig : ∀ j, ellB ≤ eigval j)
    (hheat : ∀ τ > 0, Summable (fun j ↦ Real.exp (-τ * eigval j)))
    (p : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Summable (fun j ↦ (eigval j) ^ p * Real.exp (-τ * eigval j)) := by
  obtain ⟨C, _, hC_bound⟩ := exists_rpow_mul_exp_neg_bound (p := p) hellB hτ
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ hC_bound (eigval j) (heig j))
    ((hheat (τ / 2) (half_pos hτ)).mul_left C)
  exact mul_nonneg (Real.rpow_nonneg (hellB.trans_le (heig j)).le p) (Real.exp_nonneg _)

/-- Heat-regularized scalar Casimir trace
$\mathcal{E}_\tau(L_B) = \frac{\hbar c}{2} \mathrm{Tr}(L_B^{1/2} e^{-\tau L_B})$. -/
noncomputable def regularizedCasimirTrace {ι : Type*} (hbar c : ℝ) (eigval : ι → ℝ) (τ : ℝ) : ℝ :=
  (hbar * c / 2) * spectralHeatPowerTrace eigval (1 / 2) τ

theorem regularizedCasimirTrace_def {ι : Type*} (hbar c : ℝ) (eigval : ι → ℝ) (τ : ℝ) :
    regularizedCasimirTrace hbar c eigval τ =
      (hbar * c / 2) * spectralHeatPowerTrace eigval (1 / 2) τ := by
  unfold regularizedCasimirTrace
  rfl

section ComplexScale

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Parseval identity $\sum_j |\langle u_j, v \rangle|^2 = \|v\|^2$ in a complex Hilbert basis. -/
private theorem hilbertBasis_tsum_norm_sq (b : HilbertBasis ι ℂ H) (v : H) :
    ∑' j, ‖b.repr v j‖ ^ 2 = ‖v‖ ^ 2 := by
  have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (b.repr v)
  rw [LinearIsometryEquiv.norm_map] at hlp
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hlp.symm

/-- Square-summability $\sum_j |\langle u_j, v \rangle|^2 < \infty$ of Hilbert-basis coordinates. -/
private theorem hilbertBasis_summable_norm_sq (b : HilbertBasis ι ℂ H) (v : H) :
    Summable fun j ↦ ‖b.repr v j‖ ^ 2 := by
  have hmem := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp (b.repr v).2
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hmem

/-- Membership predicate for the complex fractional Hilbert scale $\mathcal{H}_B^r =
\mathrm{Dom}(L_B^{r/2})$ defined by $\sum_j \lambda_j^r |\langle u_j, v \rangle|^2 <
\infty$. -/
def MemComplexHilbertScale (b : HilbertBasis ι ℂ H) (eigval : ι → ℝ) (r : ℝ) (v : H) : Prop :=
  Summable fun j ↦ (eigval j) ^ r * ‖b.repr v j‖ ^ 2

theorem memComplexHilbertScale_iff (b : HilbertBasis ι ℂ H) (eigval : ι → ℝ) (r : ℝ) (v : H) :
    MemComplexHilbertScale b eigval r v ↔
      Summable fun j ↦ (eigval j) ^ r * ‖b.repr v j‖ ^ 2 :=
  Iff.rfl

/-- Fractional Hilbert scale norm $\|v\|_{\mathcal{H}_B^r} =
\bigl(\sum_j \lambda_j^r |\langle u_j, v \rangle|^2\bigr)^{1/2}$. -/
noncomputable def complexHilbertScaleNorm (b : HilbertBasis ι ℂ H) (eigval : ι → ℝ)
    (r : ℝ) (v : H) : ℝ :=
  Real.sqrt (∑' j, (eigval j) ^ r * ‖b.repr v j‖ ^ 2)

theorem complexHilbertScaleNorm_def (b : HilbertBasis ι ℂ H) (eigval : ι → ℝ) (r : ℝ) (v : H) :
    complexHilbertScaleNorm b eigval r v = Real.sqrt (∑' j, (eigval j) ^ r * ‖b.repr v j‖ ^ 2) := by
  unfold complexHilbertScaleNorm
  rfl

theorem complexHilbertScaleNorm_nonneg (b : HilbertBasis ι ℂ H) (eigval : ι → ℝ) (r : ℝ) (v : H) :
    0 ≤ complexHilbertScaleNorm b eigval r v :=
  Real.sqrt_nonneg _

theorem complexHilbertScaleNorm_sq (b : HilbertBasis ι ℂ H) {eigval : ι → ℝ}
    (heig : ∀ j, 0 ≤ eigval j) (r : ℝ) (v : H) :
    (complexHilbertScaleNorm b eigval r v) ^ 2 = ∑' j, (eigval j) ^ r * ‖b.repr v j‖ ^ 2 :=
  Real.sq_sqrt (tsum_nonneg fun j ↦ mul_nonneg (Real.rpow_nonneg (heig j) r) (sq_nonneg _))

@[simp]
theorem complexHilbertScaleNorm_zero_order (b : HilbertBasis ι ℂ H) (eigval : ι → ℝ) (v : H) :
    complexHilbertScaleNorm b eigval 0 v = ‖v‖ := by
  rw [complexHilbertScaleNorm_def]
  have hsum : ∑' j, (eigval j) ^ (0 : ℝ) * ‖b.repr v j‖ ^ 2 = ‖v‖ ^ 2 := by
    simpa only [Real.rpow_zero, one_mul] using hilbertBasis_tsum_norm_sq b v
  rw [hsum, Real.sqrt_sq (norm_nonneg v)]

/-- Fractional power operator $L_B^p \varphi = \sum_j \lambda_j^p \langle u_j, \varphi \rangle u_j$
acting on $\varphi \in \mathcal{H}_B^{2p} = \mathrm{Dom}(L_B^p)$ (Section 5.1, L839–848). -/
noncomputable def fractionalPowerOp (b : HilbertBasis ι ℂ H)
    (eigval : ι → ℝ) (p : ℝ) (φ : H) : H := by
  classical
  exact if h : Memℓp (fun j ↦ (((eigval j) ^ p : ℝ) : ℂ) * b.repr φ j) 2 then
    b.repr.symm ⟨fun j ↦ (((eigval j) ^ p : ℝ) : ℂ) * b.repr φ j, h⟩
  else 0

theorem memℓp_fractionalPowerOp_of_memComplexHilbertScale (b : HilbertBasis ι ℂ H)
    {eigval : ι → ℝ} (heig : ∀ j, 0 ≤ eigval j) {p : ℝ} {φ : H}
    (hφ : MemComplexHilbertScale b eigval (2 * p) φ) :
    Memℓp (fun j ↦ (((eigval j) ^ p : ℝ) : ℂ) * b.repr φ j) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hterm :
      (fun j ↦ ‖(((eigval j) ^ p : ℝ) : ℂ) * b.repr φ j‖ ^ (2 : ENNReal).toReal) =
        fun j ↦ (eigval j) ^ (2 * p) * ‖b.repr φ j‖ ^ 2 := by
    ext j
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    rw [← Real.rpow_two, ← Real.rpow_mul (heig j)]
    ring_nf
  rw [hterm]
  exact hφ

theorem fractionalPowerOp_repr (b : HilbertBasis ι ℂ H)
    {eigval : ι → ℝ} (heig : ∀ j, 0 ≤ eigval j) {p : ℝ} {φ : H}
    (hφ : MemComplexHilbertScale b eigval (2 * p) φ) (j : ι) :
    b.repr (fractionalPowerOp b eigval p φ) j =
      (((eigval j) ^ p : ℝ) : ℂ) * b.repr φ j := by
  classical
  have hmem := memℓp_fractionalPowerOp_of_memComplexHilbertScale b heig hφ
  simp [fractionalPowerOp, hmem]

end ComplexScale

/-! ### 2. Gaussian White-Noise Modes, Negative Sobolev Scale, and Generalized Source -/

/-- Centered orthonormal white-noise mode family $\{\xi_j\}_{j \in \iota}$ on $(\Omega, P)$
satisfying $\mathbb{E}[\xi_j] = 0$, $\mathbb{E}[|\xi_j|^2] = 1$, and
$\mathbb{E}[\overline{\xi_i}\xi_j] = 0$ for $i \ne j$. -/
def IsWhiteNoiseModes {ι Ω : Type*} [MeasurableSpace Ω] (ξ : ι → Ω → ℂ) (P : Measure Ω) : Prop :=
  (∀ j, MemLp (ξ j) 2 P) ∧
  (∀ j, ∫ ω, ξ j ω ∂P = 0) ∧
  (∀ j, ∫ ω, ‖ξ j ω‖ ^ 2 ∂P = 1) ∧
  (∀ i j, i ≠ j → ∫ ω, star (ξ i ω) * ξ j ω ∂P = 0)

theorem isWhiteNoiseModes_iff {ι Ω : Type*} [MeasurableSpace Ω] (ξ : ι → Ω → ℂ)
    (P : Measure Ω) :
    IsWhiteNoiseModes ξ P ↔
      (∀ j, MemLp (ξ j) 2 P) ∧
      (∀ j, ∫ ω, ξ j ω ∂P = 0) ∧
      (∀ j, ∫ ω, ‖ξ j ω‖ ^ 2 ∂P = 1) ∧
      (∀ i j, i ≠ j → ∫ ω, star (ξ i ω) * ξ j ω ∂P = 0) :=
  Iff.rfl

private theorem MemLp.integrable_norm_sq' {α Ω : Type*} [NormedAddCommGroup α]
    [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → α} (hf : MemLp f 2 P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) P := by
  have h := hf.integrable_norm_rpow (by norm_num) (by norm_num)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

/-- Canonical infinite-dimensional standard Gaussian product measure
$\bigotimes_{n \in \mathbb{N}} \mathcal{N}(0, 1)$ on $\mathbb{N} \to \mathbb{R}$. -/
noncomputable def stdGaussianMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1

/-- Standard real white-noise mode sequence $\xi_n(\omega) = \omega_n \in \mathbb{C}$ on
$(\mathbb{N} \to \mathbb{R}, \mathrm{stdGaussianMeasure})$. -/
noncomputable def stdGaussianWhiteNoise (n : ℕ) (ω : ℕ → ℝ) : ℂ :=
  ((ω n : ℝ) : ℂ)

@[simp]
theorem stdGaussianWhiteNoise_apply (n : ℕ) (ω : ℕ → ℝ) :
    stdGaussianWhiteNoise n ω = ((ω n : ℝ) : ℂ) := by
  unfold stdGaussianWhiteNoise
  rfl

/-- Non-vacuity witness: `stdGaussianWhiteNoise` satisfies `IsWhiteNoiseModes` under
`stdGaussianMeasure`. -/
theorem isWhiteNoiseModes_stdGaussianWhiteNoise :
    IsWhiteNoiseModes stdGaussianWhiteNoise stdGaussianMeasure := by
  have hmp : ∀ n : ℕ, MeasurePreserving (fun ω : ℕ → ℝ ↦ ω n)
      stdGaussianMeasure (gaussianReal 0 1) :=
    fun n ↦ measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) n
  have : IsProbabilityMeasure stdGaussianMeasure := by
    change IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1)
    infer_instance
  have hreal_memLp : ∀ n : ℕ, MemLp (fun ω : ℕ → ℝ ↦ ω n) 2 stdGaussianMeasure := fun n ↦
    (memLp_id_gaussianReal 2).comp_measurePreserving (hmp n)
  have hreal_mean : ∀ n : ℕ, ∫ ω : ℕ → ℝ, ω n ∂stdGaussianMeasure = 0 := by
    intro n
    have hmap := integral_map_of_stronglyMeasurable (μ := stdGaussianMeasure)
      (φ := fun ω : ℕ → ℝ ↦ ω n) (measurable_pi_apply n) stronglyMeasurable_id
    rw [(hmp n).map_eq] at hmap
    simpa [id_def] using hmap.symm.trans integral_id_gaussianReal
  have hreal_sq : ∀ n : ℕ, ∫ ω : ℕ → ℝ, (ω n) ^ 2 ∂stdGaussianMeasure = 1 := by
    intro n
    have hvar := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
    have hvar' : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
      simpa only [sub_zero, NNReal.coe_one] using hvar
    have hmap := integral_map_of_stronglyMeasurable (μ := stdGaussianMeasure)
      (φ := fun ω : ℕ → ℝ ↦ ω n) (measurable_pi_apply n) (continuous_pow 2).stronglyMeasurable
    rw [(hmp n).map_eq, hvar'] at hmap
    exact hmap.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    exact Complex.ofRealCLM.comp_memLp' (hreal_memLp n)
  · intro n
    have hcomp : stdGaussianWhiteNoise n = fun ω : ℕ → ℝ ↦ Complex.ofRealCLM (ω n) := rfl
    rw [hcomp, ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM
      ((hreal_memLp n).integrable one_le_two), hreal_mean n, map_zero]
  · intro n
    have hnorm : (fun ω : ℕ → ℝ ↦ ‖stdGaussianWhiteNoise n ω‖ ^ 2) = fun ω ↦ (ω n) ^ 2 := by
      ext ω
      simp [stdGaussianWhiteNoise, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnorm, hreal_sq n]
  · intro m n hmn
    have hpair :
        (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1).map (fun ω ↦ (ω m, ω n)) =
          (gaussianReal 0 1).prod (gaussianReal 0 1) :=
      Measure.infinitePi_map_eval_prod (P := fun _ : ℕ ↦ gaussianReal 0 1) hmn
    have hmap := integral_map_of_stronglyMeasurable
      (μ := stdGaussianMeasure) (φ := fun ω : ℕ → ℝ ↦ (ω m, ω n))
      ((measurable_pi_apply m).prodMk (measurable_pi_apply n))
      (continuous_fst.mul continuous_snd).stronglyMeasurable
    dsimp only [Pi.mul_apply] at hmap
    have hmul_int : ∫ ω : ℕ → ℝ, ω m * ω n ∂stdGaussianMeasure = 0 := by
      change ∫ ω : ℕ → ℝ, (fun p : ℝ × ℝ ↦ p.1 * p.2) (ω m, ω n) ∂stdGaussianMeasure = 0
      rw [← hmap]
      change ∫ p : ℝ × ℝ, p.1 * p.2
          ∂((Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1).map (fun ω ↦ (ω m, ω n))) = 0
      rw [hpair, integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y),
        integral_id_gaussianReal, mul_zero]
    have hcast :
        (fun ω : ℕ → ℝ ↦ star (stdGaussianWhiteNoise m ω) * stdGaussianWhiteNoise n ω) =
          fun ω ↦ Complex.ofRealCLM (ω m * ω n) := by
      ext ω
      simp [stdGaussianWhiteNoise, Complex.conj_ofReal]
    have hint_prod : Integrable (fun ω : ℕ → ℝ ↦ ω m * ω n) stdGaussianMeasure :=
      (hreal_memLp m).integrable_mul (hreal_memLp n)
    rw [hcast, ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint_prod, hmul_int,
      map_zero]

/-- Tonelli helper for a countable family of nonnegative integrable real functions whose
expectations form a summable series. -/
private theorem integrable_and_integral_tsum_of_nonneg
    {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω] {P : Measure Ω}
    {f : ι → Ω → ℝ} (hf_int : ∀ j, Integrable (f j) P) (hf_nonneg : ∀ j ω, 0 ≤ f j ω)
    (hsum_int : Summable fun j ↦ ∫ ω, f j ω ∂P) :
    (∀ᵐ ω ∂P, Summable fun j ↦ f j ω) ∧
      Integrable (fun ω ↦ ∑' j, f j ω) P ∧
      ∫ ω, ∑' j, f j ω ∂P = ∑' j, ∫ ω, f j ω ∂P := by
  have hlint : ∫⁻ ω, ∑' j, ENNReal.ofReal (f j ω) ∂P =
      ENNReal.ofReal (∑' j, ∫ ω, f j ω ∂P) := by
    rw [lintegral_tsum fun j ↦ (hf_int j).aemeasurable.ennreal_ofReal]
    have hterm : (fun j ↦ ∫⁻ ω, ENNReal.ofReal (f j ω) ∂P) =
        fun j ↦ ENNReal.ofReal (∫ ω, f j ω ∂P) := by
      ext j
      exact (ofReal_integral_eq_lintegral_ofReal (hf_int j)
        (Filter.Eventually.of_forall (hf_nonneg j))).symm
    rw [hterm, ENNReal.ofReal_tsum_of_nonneg
      (fun j ↦ integral_nonneg (hf_nonneg j)) hsum_int]
  have hlt_top : ∫⁻ ω, ∑' j, ENNReal.ofReal (f j ω) ∂P < ⊤ := by
    rw [hlint]
    exact ENNReal.ofReal_lt_top
  have hae_lt : ∀ᵐ ω ∂P, ∑' j, ENNReal.ofReal (f j ω) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum fun j ↦ (hf_int j).aemeasurable.ennreal_ofReal)
      hlt_top.ne
  have hae_sum : ∀ᵐ ω ∂P, Summable fun j ↦ f j ω := by
    filter_upwards [hae_lt] with ω hω
    have hne : (∑' j, ((f j ω).toNNReal : ℝ≥0∞)) ≠ ⊤ := hω.ne
    have hsum_nn := ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hne
    simpa only [Real.coe_toNNReal _ (hf_nonneg _ ω)] using hsum_nn
  have hae_ofReal : (fun ω ↦ ENNReal.ofReal (∑' j, f j ω)) =ᵐ[P]
      fun ω ↦ ∑' j, ENNReal.ofReal (f j ω) := by
    filter_upwards [hae_sum] with ω hω
    exact ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hf_nonneg j ω) hω
  have hg_meas : AEStronglyMeasurable (fun ω ↦ ∑' j, f j ω) P :=
    (AEMeasurable.tsum fun j ↦ (hf_int j).aemeasurable).aestronglyMeasurable
  have hg_nonneg : ∀ ω, 0 ≤ ∑' j, f j ω := fun ω ↦ tsum_nonneg fun j ↦ hf_nonneg j ω
  have hlint_g : ∫⁻ ω, ENNReal.ofReal (∑' j, f j ω) ∂P =
      ENNReal.ofReal (∑' j, ∫ ω, f j ω ∂P) := by
    rw [lintegral_congr_ae hae_ofReal, hlint]
  have hg_int : Integrable (fun ω ↦ ∑' j, f j ω) P := by
    refine ⟨hg_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hnorm_eq : (fun ω ↦ ‖∑' j, f j ω‖ₑ) = fun ω ↦ ENNReal.ofReal (∑' j, f j ω) := by
      ext ω
      rw [Real.eNorm_eq_ofReal (hg_nonneg ω)]
    rw [hnorm_eq, hlint_g]
    exact ENNReal.ofReal_lt_top
  have hint_g : ∫ ω, ∑' j, f j ω ∂P = ∑' j, ∫ ω, f j ω ∂P := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg_nonneg)
    rw [hlint_g] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hg_nonneg)
      (tsum_nonneg fun j ↦ integral_nonneg (hf_nonneg j))).mp h1
  exact ⟨hae_sum, hg_int, hint_g⟩

/-- Negative Sobolev $L^2(\Omega; \mathcal{H}_B^{-r})$ convergence of white noise when
$\mathrm{Tr}(L_B^{-r}) = \sum_j \lambda_j^{-r} < \infty$ (Section 5.1, white-noise expansion). -/
theorem negativeSobolev_secondMoment
    {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω] {P : Measure Ω}
    {eigval : ι → ℝ} (heig : ∀ j, 0 ≤ eigval j) {r : ℝ}
    (htrace : Summable fun j ↦ (eigval j) ^ (-r))
    {ξ : ι → Ω → ℂ} (hξ : IsWhiteNoiseModes ξ P) :
    (∀ᵐ ω ∂P, Summable fun j ↦ (eigval j) ^ (-r) * ‖ξ j ω‖ ^ 2) ∧
      Integrable (fun ω ↦ ∑' j, (eigval j) ^ (-r) * ‖ξ j ω‖ ^ 2) P ∧
      ∫ ω, ∑' j, (eigval j) ^ (-r) * ‖ξ j ω‖ ^ 2 ∂P = ∑' j, (eigval j) ^ (-r) := by
  have hf_int : ∀ j, Integrable (fun ω ↦ (eigval j) ^ (-r) * ‖ξ j ω‖ ^ 2) P := fun j ↦
    (MemLp.integrable_norm_sq' (hξ.1 j)).const_mul _
  have hf_nonneg : ∀ j ω, 0 ≤ (eigval j) ^ (-r) * ‖ξ j ω‖ ^ 2 := fun j ω ↦
    mul_nonneg (Real.rpow_nonneg (heig j) _) (sq_nonneg _)
  have hint_eq : (fun j ↦ ∫ ω, (eigval j) ^ (-r) * ‖ξ j ω‖ ^ 2 ∂P) =
      fun j ↦ (eigval j) ^ (-r) := by
    ext j
    rw [integral_const_mul, hξ.2.2.1 j, mul_one]
  have hsum_int : Summable fun j ↦ ∫ ω, (eigval j) ^ (-r) * ‖ξ j ω‖ ^ 2 ∂P := by
    rw [hint_eq]
    exact htrace
  obtain ⟨hae, hint, heq⟩ := integrable_and_integral_tsum_of_nonneg hf_int hf_nonneg hsum_int
  rw [hint_eq] at heq
  exact ⟨hae, hint, heq⟩

/-- White-noise mode elements `fun j ↦ (hξ.1 j).toLp (ξ j)` form an orthonormal family in
$L^2(\Omega, P; \mathbb{C})$. -/
private theorem orthonormal_whiteNoiseModes_toLp
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ι → Ω → ℂ} (hξ : IsWhiteNoiseModes ξ P) :
    Orthonormal ℂ (fun j ↦ (hξ.1 j).toLp (ξ j)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [L2.inner_def]
  have hae : (fun ω ↦ ⟪((hξ.1 i).toLp (ξ i)) ω, ((hξ.1 j).toLp (ξ j)) ω⟫) =ᵐ[P]
      fun ω ↦ star (ξ i ω) * ξ j ω := by
    filter_upwards [(hξ.1 i).coeFn_toLp, (hξ.1 j).coeFn_toLp] with ω hi hj
    rw [hi, hj, RCLike.inner_apply, mul_comm]
    rfl
  rw [integral_congr_ae hae]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    have hnorm : (fun ω ↦ star (ξ i ω) * ξ i ω) = fun ω ↦ ((‖ξ i ω‖ ^ 2 : ℝ) : ℂ) := by
      ext ω
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    have hcoe : (fun ω ↦ ((‖ξ i ω‖ ^ 2 : ℝ) : ℂ)) = fun ω ↦
        Complex.ofRealCLM (‖ξ i ω‖ ^ 2) := rfl
    rw [hnorm, hcoe, ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM
      (MemLp.integrable_norm_sq' (hξ.1 i)), hξ.2.2.1 i, Complex.ofRealCLM_apply]
    norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hij h).elim), hξ.2.2.2 i j hij]

/-- Cylindrical / isonormal white-noise pairing $\xi(v) = \sum_j \overline{\langle u_j, v \rangle}
\xi_j \in L^2(\Omega, P; \mathbb{C})$ for $v \in H_B$ (Section 5.1, L833–843). -/
noncomputable def whiteNoisePairingLp {ι H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace Ω]
    (b : HilbertBasis ι ℂ H) (ξ : ι → Ω → ℂ) (P : Measure Ω) (v : H) : Lp ℂ 2 P := by
  classical
  exact if hξ : IsWhiteNoiseModes ξ P then
    ∑' j, star (b.repr v j) • (hξ.1 j).toLp (ξ j)
  else 0

/-- Pointwise representative $\omega \mapsto \xi(v)(\omega)$ of the isonormal white-noise pairing
$\xi(v) = \sum_j \overline{\langle u_j, v \rangle} \xi_j$ on $v \in H_B$ (Section 5.1,
L833–843). -/
noncomputable def whiteNoisePairing {ι H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace Ω]
    (b : HilbertBasis ι ℂ H) (ξ : ι → Ω → ℂ) (P : Measure Ω) (v : H) (ω : Ω) : ℂ :=
  (whiteNoisePairingLp b ξ P v : Ω → ℂ) ω

theorem whiteNoisePairing_def {ι H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace Ω]
    (b : HilbertBasis ι ℂ H) (ξ : ι → Ω → ℂ) (P : Measure Ω) (v : H) (ω : Ω) :
    whiteNoisePairing b ξ P v ω = (whiteNoisePairingLp b ξ P v : Ω → ℂ) ω := by
  unfold whiteNoisePairing
  rfl

theorem memLp_whiteNoisePairing {ι H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace Ω]
    (b : HilbertBasis ι ℂ H) (ξ : ι → Ω → ℂ) (P : Measure Ω) (v : H) :
    MemLp (whiteNoisePairing b ξ P v) 2 P :=
  Lp.memLp (whiteNoisePairingLp b ξ P v)

/-- Isonormal covariance $\mathbb{E}[\xi(u)\overline{\xi(v)}] = \langle u, v \rangle_{H_B}$
for all $u, v \in H_B$ (Section 5.1, white-noise expansion). -/
theorem whiteNoisePairing_inner {ι H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace Ω] {P : Measure Ω}
    (b : HilbertBasis ι ℂ H) {ξ : ι → Ω → ℂ} (hξ : IsWhiteNoiseModes ξ P) (u v : H) :
    ∫ ω, whiteNoisePairing b ξ P u ω * star (whiteNoisePairing b ξ P v ω) ∂P = ⟪u, v⟫ := by
  classical
  have hinner_lp :
      ∫ ω, whiteNoisePairing b ξ P u ω * star (whiteNoisePairing b ξ P v ω) ∂P =
        ⟪whiteNoisePairingLp b ξ P v, whiteNoisePairingLp b ξ P u⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [whiteNoisePairing_def, whiteNoisePairing_def, RCLike.inner_apply, RCLike.star_def,
      mul_comm]
  rw [hinner_lp]
  have he : Orthonormal ℂ (fun j ↦ (hξ.1 j).toLp (ξ j)) := orthonormal_whiteNoiseModes_toLp hξ
  have hsum_u : Summable fun j ↦ star (b.repr u j) • (hξ.1 j).toLp (ξ j) := by
    refine (he.orthogonalFamily.summable_iff_norm_sq_summable (fun j ↦ star (b.repr u j))).mpr ?_
    simpa only [norm_star] using hilbertBasis_summable_norm_sq b u
  have hsum_v : Summable fun i ↦ star (b.repr v i) • (hξ.1 i).toLp (ξ i) := by
    refine (he.orthogonalFamily.summable_iff_norm_sq_summable (fun i ↦ star (b.repr v i))).mpr ?_
    simpa only [norm_star] using hilbertBasis_summable_norm_sq b v
  have hv_eq : whiteNoisePairingLp b ξ P v =
      ∑' i, star (b.repr v i) • (hξ.1 i).toLp (ξ i) := by
    simp [whiteNoisePairingLp, hξ]
  have hu_eq : whiteNoisePairingLp b ξ P u =
      ∑' j, star (b.repr u j) • (hξ.1 j).toLp (ξ j) := by
    simp [whiteNoisePairingLp, hξ]
  rw [hv_eq, hu_eq]
  have hterm_i : ∀ i : ι,
      ⟪star (b.repr v i) • (hξ.1 i).toLp (ξ i),
        ∑' j, star (b.repr u j) • (hξ.1 j).toLp (ξ j)⟫ =
        star (b.repr u i) * b.repr v i := by
    intro i
    have hmap := hsum_u.hasSum.mapL
      (innerSL ℂ (star (b.repr v i) • (hξ.1 i).toLp (ξ i)))
    have hdiag :
        ⟪star (b.repr v i) • (hξ.1 i).toLp (ξ i),
          star (b.repr u i) • (hξ.1 i).toLp (ξ i)⟫ =
          star (b.repr u i) * b.repr v i := by
      simp [inner_smul_left, inner_smul_right, he.1 i, mul_comm]
    have hsingle : HasSum
        (fun j ↦ ⟪star (b.repr v i) • (hξ.1 i).toLp (ξ i),
          star (b.repr u j) • (hξ.1 j).toLp (ξ j)⟫)
        (star (b.repr u i) * b.repr v i) := by
      rw [← hdiag]
      refine hasSum_single i fun j hj ↦ ?_
      simp [inner_smul_left, inner_smul_right, he.2 hj.symm]
    have heq := hmap.unique hsingle
    simpa [innerSL_apply_apply, inner_smul_left, inner_smul_right] using heq
  have houter : HasSum (fun i ↦ star (b.repr u i) * b.repr v i)
      ⟪∑' i, star (b.repr v i) • (hξ.1 i).toLp (ξ i),
        ∑' j, star (b.repr u j) • (hξ.1 j).toLp (ξ j)⟫ := by
    let c : Lp ℂ 2 P := ∑' j, star (b.repr u j) • (hξ.1 j).toLp (ξ j)
    have hcont : Continuous (fun x : Lp ℂ 2 P ↦ ⟪x, c⟫) :=
      (continuous_id : Continuous (fun x : Lp ℂ 2 P ↦ x)).inner continuous_const
    have ht : HasSum (fun i ↦ ⟪star (b.repr v i) • (hξ.1 i).toLp (ξ i), c⟫)
        ⟪∑' i, star (b.repr v i) • (hξ.1 i).toLp (ξ i), c⟫ := by
      change Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, ⟪star (b.repr v i) • (hξ.1 i).toLp (ξ i), c⟫)
        _ (𝓝 ⟪∑' i, star (b.repr v i) • (hξ.1 i).toLp (ξ i), c⟫)
      have hcomp :
          (fun s : Finset ι ↦ ∑ i ∈ s, ⟪star (b.repr v i) • (hξ.1 i).toLp (ξ i), c⟫) =
            (fun x : Lp ℂ 2 P ↦ ⟪x, c⟫) ∘
              fun s : Finset ι ↦ ∑ i ∈ s, star (b.repr v i) • (hξ.1 i).toLp (ξ i) := by
        ext s
        simp only [Function.comp_apply, sum_inner]
      rw [hcomp]
      exact hcont.continuousAt.tendsto.comp hsum_v.hasSum
    simpa only [c, hterm_i] using ht
  rw [← houter.tsum_eq, ← b.repr.inner_map_map u v, lp.inner_eq_tsum]
  congr 1
  ext j
  rw [RCLike.inner_apply, mul_comm]
  rfl

/-- Unregularized generalized Gaussian source pairing
$\sigma(\varphi) := (\hbar c / g)^{1/2} \xi(L_B^{3/4} \varphi)$ defined on test vectors
$\varphi \in \mathcal{H}_B^{3/2} = \mathrm{Dom}(L_B^{3/4})$ (Section 5.1, L839–843). -/
noncomputable def generalizedSourcePairing {ι H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace Ω]
    (b : HilbertBasis ι ℂ H) (eigval : ι → ℝ) (hbar c g : ℝ)
    (ξ : ι → Ω → ℂ) (P : Measure Ω) (φ : H) (ω : Ω) : ℂ :=
  ((Real.sqrt (hbar * c / g) : ℝ) : ℂ) *
    whiteNoisePairing b ξ P (fractionalPowerOp b eigval (3 / 4) φ) ω

theorem generalizedSourcePairing_def {ι H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace Ω]
    (b : HilbertBasis ι ℂ H) (eigval : ι → ℝ) (hbar c g : ℝ)
    (ξ : ι → Ω → ℂ) (P : Measure Ω) (φ : H) (ω : Ω) :
    generalizedSourcePairing b eigval hbar c g ξ P φ ω =
      ((Real.sqrt (hbar * c / g) : ℝ) : ℂ) *
        whiteNoisePairing b ξ P (fractionalPowerOp b eigval (3 / 4) φ) ω := by
  unfold generalizedSourcePairing
  rfl

/-- Covariance quadratic form of the unregularized generalized source on
$\varphi, \psi \in \mathcal{H}_B^{3/2}$ (Section 5.1, L845–848):
$\mathbb{E}[\sigma(\varphi)\overline{\sigma(\psi)}] =
\frac{\hbar c}{g} \langle L_B^{3/4} \varphi, L_B^{3/4} \psi \rangle$. -/
theorem generalizedSourcePairing_covariance
    {ι H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace Ω] {P : Measure Ω}
    (b : HilbertBasis ι ℂ H) {hbar c g : ℝ} (hhbar : 0 ≤ hbar) (hc : 0 ≤ c) (hg : 0 ≤ g)
    (eigval : ι → ℝ) {ξ : ι → Ω → ℂ} (hξ : IsWhiteNoiseModes ξ P) (φ ψ : H) :
    ∫ ω, generalizedSourcePairing b eigval hbar c g ξ P φ ω *
        star (generalizedSourcePairing b eigval hbar c g ξ P ψ ω) ∂P =
      ((hbar * c / g : ℝ) : ℂ) *
        ⟪fractionalPowerOp b eigval (3 / 4) φ,
          fractionalPowerOp b eigval (3 / 4) ψ⟫ := by
  have hprod :
      (fun ω ↦ generalizedSourcePairing b eigval hbar c g ξ P φ ω *
        star (generalizedSourcePairing b eigval hbar c g ξ P ψ ω)) =
      fun ω ↦ ((hbar * c / g : ℝ) : ℂ) *
        (whiteNoisePairing b ξ P (fractionalPowerOp b eigval (3 / 4) φ) ω *
          star (whiteNoisePairing b ξ P (fractionalPowerOp b eigval (3 / 4) ψ) ω)) := by
    ext ω
    rw [generalizedSourcePairing_def, generalizedSourcePairing_def, star_mul,
      RCLike.star_def, Complex.conj_ofReal]
    have hconst :
        ((Real.sqrt (hbar * c / g) : ℝ) : ℂ) * ((Real.sqrt (hbar * c / g) : ℝ) : ℂ) =
          ((hbar * c / g : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    calc
      ((Real.sqrt (hbar * c / g) : ℝ) : ℂ) *
          whiteNoisePairing b ξ P (fractionalPowerOp b eigval (3 / 4) φ) ω *
          (((starRingEnd ℂ)
            (whiteNoisePairing b ξ P (fractionalPowerOp b eigval (3 / 4) ψ) ω)) *
            ((Real.sqrt (hbar * c / g) : ℝ) : ℂ))
          = (((Real.sqrt (hbar * c / g) : ℝ) : ℂ) * ((Real.sqrt (hbar * c / g) : ℝ) : ℂ)) *
              (whiteNoisePairing b ξ P (fractionalPowerOp b eigval (3 / 4) φ) ω *
                (starRingEnd ℂ)
                  (whiteNoisePairing b ξ P (fractionalPowerOp b eigval (3 / 4) ψ) ω)) := by
            ring
      _ = ((hbar * c / g : ℝ) : ℂ) *
            (whiteNoisePairing b ξ P (fractionalPowerOp b eigval (3 / 4) φ) ω *
              (starRingEnd ℂ)
                (whiteNoisePairing b ξ P (fractionalPowerOp b eigval (3 / 4) ψ) ω)) := by
            rw [hconst]
  rw [hprod, integral_const_mul,
    whiteNoisePairing_inner b hξ (fractionalPowerOp b eigval (3 / 4) φ)
      (fractionalPowerOp b eigval (3 / 4) ψ)]

/-- Spectral expansion of the unregularized generalized source covariance for
$\varphi, \psi \in \mathcal{H}_B^{3/2}$ (Section 5.1, L845–850):
$\mathbb{E}[\sigma(\varphi)\overline{\sigma(\psi)}] =
\frac{\hbar c}{g} \sum_j \lambda_j^{3/2} \overline{\varphi_j} \psi_j$. -/
theorem generalizedSourcePairing_covariance_tsum
    {ι H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace Ω] {P : Measure Ω}
    (b : HilbertBasis ι ℂ H) {eigval : ι → ℝ} (heig : ∀ j, 0 ≤ eigval j)
    {hbar c g : ℝ} (hhbar : 0 ≤ hbar) (hc : 0 ≤ c) (hg : 0 ≤ g)
    {ξ : ι → Ω → ℂ} (hξ : IsWhiteNoiseModes ξ P)
    {φ ψ : H} (hφ : MemComplexHilbertScale b eigval (3 / 2) φ)
    (hψ : MemComplexHilbertScale b eigval (3 / 2) ψ) :
    ∫ ω, generalizedSourcePairing b eigval hbar c g ξ P φ ω *
        star (generalizedSourcePairing b eigval hbar c g ξ P ψ ω) ∂P =
      ((hbar * c / g : ℝ) : ℂ) *
        ∑' j, (((eigval j) ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
          (star (b.repr φ j) * b.repr ψ j) := by
  rw [generalizedSourcePairing_covariance b hhbar hc hg eigval hξ φ ψ]
  congr 1
  have hφ' : MemComplexHilbertScale b eigval (2 * (3 / 4 : ℝ)) φ := by
    convert hφ using 2; norm_num
  have hψ' : MemComplexHilbertScale b eigval (2 * (3 / 4 : ℝ)) ψ := by
    convert hψ using 2; norm_num
  rw [← b.repr.inner_map_map, lp.inner_eq_tsum]
  congr 1
  ext j
  rw [RCLike.inner_apply, fractionalPowerOp_repr b heig hφ' j,
    fractionalPowerOp_repr b heig hψ' j, map_mul, Complex.conj_ofReal, starRingEnd_apply]
  have hrpow : (((eigval j) ^ (3 / 4 : ℝ) : ℝ) : ℂ) * (((eigval j) ^ (3 / 4 : ℝ) : ℝ) : ℂ) =
      (((eigval j) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add' (heig j) (by norm_num)]
    norm_num
  calc
    (((eigval j) ^ (3 / 4 : ℝ) : ℝ) : ℂ) * b.repr ψ j *
        ((((eigval j) ^ (3 / 4 : ℝ) : ℝ) : ℂ) * star (b.repr φ j))
        = ((((eigval j) ^ (3 / 4 : ℝ) : ℝ) : ℂ) * (((eigval j) ^ (3 / 4 : ℝ) : ℝ) : ℂ)) *
            (star (b.repr φ j) * b.repr ψ j) := by ring
    _ = (((eigval j) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * (star (b.repr φ j) * b.repr ψ j) := by
          rw [hrpow]

/-! ### 3. Heat-Regularized Source $\sigma_\tau$ and Prescribed Covariance -/

/-- Spectral basis component
$\sigma_{\tau, j}(\omega) = (\hbar c / g)^{1/2} \lambda_j^{3/4} e^{-\tau \lambda_j / 2}
\xi_j(\omega)$ of the heat-regularized source (Section 5.1). -/
noncomputable def regulatedSourceCoeff {ι Ω : Type*} (eigval : ι → ℝ) (hbar c g τ : ℝ)
    (ξ : ι → Ω → ℂ) (ω : Ω) (j : ι) : ℂ :=
  ((Real.sqrt (hbar * c / g) * (eigval j) ^ (3 / 4 : ℝ) *
    Real.exp (-τ * eigval j / 2) : ℝ) : ℂ) * ξ j ω

theorem regulatedSourceCoeff_def {ι Ω : Type*} (eigval : ι → ℝ) (hbar c g τ : ℝ)
    (ξ : ι → Ω → ℂ) (ω : Ω) (j : ι) :
    regulatedSourceCoeff eigval hbar c g τ ξ ω j =
      ((Real.sqrt (hbar * c / g) * (eigval j) ^ (3 / 4 : ℝ) *
        Real.exp (-τ * eigval j / 2) : ℝ) : ℂ) * ξ j ω := by
  unfold regulatedSourceCoeff
  rfl

theorem norm_sq_regulatedSourceCoeff {ι Ω : Type*} {eigval : ι → ℝ} (heig : ∀ j, 0 ≤ eigval j)
    {hbar c g : ℝ} (hhbar : 0 ≤ hbar) (hc : 0 ≤ c) (hg : 0 ≤ g) (τ : ℝ)
    (ξ : ι → Ω → ℂ) (ω : Ω) (j : ι) :
    ‖regulatedSourceCoeff eigval hbar c g τ ξ ω j‖ ^ 2 =
      (hbar * c / g) * ((eigval j) ^ (3 / 2 : ℝ) * Real.exp (-τ * eigval j)) * ‖ξ j ω‖ ^ 2 := by
  rw [regulatedSourceCoeff_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    mul_pow, mul_pow]
  have hconst_nonneg : 0 ≤ hbar * c / g := by positivity
  rw [Real.sq_sqrt hconst_nonneg]
  have hrpow : ((eigval j) ^ (3 / 4 : ℝ)) ^ 2 = (eigval j) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (heig j)]
    norm_num
  have hexp : (Real.exp (-τ * eigval j / 2)) ^ 2 = Real.exp (-τ * eigval j) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hrpow, hexp]
  ring

/-- Heat-regularized Gaussian source
$\sigma_\tau = (\hbar c / g)^{1/2} L_B^{3/4} e^{-\tau L_B / 2} \xi \in H_B$ (Section 5.1). -/
noncomputable def regulatedSource {ι H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (eigval : ι → ℝ) (hbar c g τ : ℝ)
    (ξ : ι → Ω → ℂ) (ω : Ω) : H := by
  classical
  exact if h : Memℓp (regulatedSourceCoeff eigval hbar c g τ ξ ω) 2 then
    b.repr.symm ⟨regulatedSourceCoeff eigval hbar c g τ ξ ω, h⟩
  else 0

theorem regulatedSource_repr_of_memℓp {ι H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (eigval : ι → ℝ) (hbar c g τ : ℝ)
    (ξ : ι → Ω → ℂ) {ω : Ω}
    (h : Memℓp (regulatedSourceCoeff eigval hbar c g τ ξ ω) 2) (j : ι) :
    b.repr (regulatedSource b eigval hbar c g τ ξ ω) j =
      regulatedSourceCoeff eigval hbar c g τ ξ ω j := by
  classical
  simp [regulatedSource, h]

theorem norm_sq_regulatedSource_of_memℓp {ι H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (eigval : ι → ℝ) (hbar c g τ : ℝ)
    (ξ : ι → Ω → ℂ) {ω : Ω}
    (h : Memℓp (regulatedSourceCoeff eigval hbar c g τ ξ ω) 2) :
    ‖regulatedSource b eigval hbar c g τ ξ ω‖ ^ 2 =
      ∑' j, ‖regulatedSourceCoeff eigval hbar c g τ ξ ω j‖ ^ 2 := by
  classical
  have hdef : regulatedSource b eigval hbar c g τ ξ ω =
      b.repr.symm ⟨regulatedSourceCoeff eigval hbar c g τ ξ ω, h⟩ := by
    simp [regulatedSource, h]
  rw [hdef, LinearIsometryEquiv.norm_map]
  have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    (⟨regulatedSourceCoeff eigval hbar c g τ ξ ω, h⟩ : lp (fun _ : ι ↦ ℂ) 2)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hlp

/-- Almost-sure $\ell^2$-summability of the heat-regularized source coefficients and second
moment identity (Section 5.1, L858–863). -/
theorem ae_memℓp_and_integral_norm_sq_regulatedSource
    {ι H Ω : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace Ω] {P : Measure Ω}
    (b : HilbertBasis ι ℂ H) {eigval : ι → ℝ} {ellB : ℝ}
    (hellB : 0 < ellB) (heig : ∀ j, ellB ≤ eigval j)
    (hheat : ∀ τ > 0, Summable (fun j ↦ Real.exp (-τ * eigval j)))
    {hbar c g τ : ℝ} (hhbar : 0 ≤ hbar) (hc : 0 ≤ c) (hg : 0 ≤ g) (hτ : 0 < τ)
    {ξ : ι → Ω → ℂ} (hξ : IsWhiteNoiseModes ξ P) :
    (∀ᵐ ω ∂P, Memℓp (regulatedSourceCoeff eigval hbar c g τ ξ ω) 2) ∧
      Integrable (fun ω ↦ ‖regulatedSource b eigval hbar c g τ ξ ω‖ ^ 2) P ∧
      ∫ ω, ‖regulatedSource b eigval hbar c g τ ξ ω‖ ^ 2 ∂P =
        (hbar * c / g) * spectralHeatPowerTrace eigval (3 / 2) τ := by
  have heig0 : ∀ j, 0 ≤ eigval j := fun j ↦ (hellB.trans_le (heig j)).le
  let f : ι → Ω → ℝ := fun j ω ↦ ‖regulatedSourceCoeff eigval hbar c g τ ξ ω j‖ ^ 2
  have hf_eq : ∀ j ω, f j ω =
      ((hbar * c / g) * ((eigval j) ^ (3 / 2 : ℝ) * Real.exp (-τ * eigval j))) * ‖ξ j ω‖ ^ 2 :=
    fun j ω ↦ norm_sq_regulatedSourceCoeff heig0 hhbar hc hg τ ξ ω j
  have hf_int : ∀ j, Integrable (f j) P := by
    intro j
    have heq : f j = fun ω ↦
        ((hbar * c / g) * ((eigval j) ^ (3 / 2 : ℝ) * Real.exp (-τ * eigval j))) * ‖ξ j ω‖ ^ 2 :=
      funext (hf_eq j)
    rw [heq]
    exact (MemLp.integrable_norm_sq' (hξ.1 j)).const_mul _
  have hf_nonneg : ∀ j ω, 0 ≤ f j ω := fun j _ ↦ sq_nonneg _
  have hint_j : (fun j ↦ ∫ ω, f j ω ∂P) = fun j ↦
      (hbar * c / g) * ((eigval j) ^ (3 / 2 : ℝ) * Real.exp (-τ * eigval j)) := by
    ext j
    have heq : f j = fun ω ↦
        ((hbar * c / g) * ((eigval j) ^ (3 / 2 : ℝ) * Real.exp (-τ * eigval j))) * ‖ξ j ω‖ ^ 2 :=
      funext (hf_eq j)
    rw [heq, integral_const_mul, hξ.2.2.1 j, mul_one]
  have hsum_int : Summable fun j ↦ ∫ ω, f j ω ∂P := by
    rw [hint_j]
    exact (summable_rpow_mul_exp_neg hellB heig hheat (3 / 2) hτ).mul_left (hbar * c / g)
  obtain ⟨hae_sum, hint_tsum, heq_tsum⟩ :=
    integrable_and_integral_tsum_of_nonneg hf_int hf_nonneg hsum_int
  have hae_mem : ∀ᵐ ω ∂P, Memℓp (regulatedSourceCoeff eigval hbar c g τ ξ ω) 2 := by
    filter_upwards [hae_sum] with ω hω
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hω
  have hae_norm : (fun ω ↦ ‖regulatedSource b eigval hbar c g τ ξ ω‖ ^ 2) =ᵐ[P]
      fun ω ↦ ∑' j, f j ω := by
    filter_upwards [hae_mem] with ω hω
    exact norm_sq_regulatedSource_of_memℓp b eigval hbar c g τ ξ hω
  refine ⟨hae_mem, hint_tsum.congr hae_norm.symm, ?_⟩
  rw [integral_congr_ae hae_norm, heq_tsum, hint_j, tsum_mul_left, spectralHeatPowerTrace_def]

/-- Second moment of the heat-regularized source (Section 5.1, L860–861):
$\mathbb{E}\|\sigma_\tau\|_{H_B}^2 =
\frac{\hbar c}{g} \mathrm{Tr}(L_B^{3/2} e^{-\tau L_B})$. -/
theorem integral_norm_sq_regulatedSource
    {ι H Ω : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace Ω] {P : Measure Ω}
    (b : HilbertBasis ι ℂ H) {eigval : ι → ℝ} {ellB : ℝ}
    (hellB : 0 < ellB) (heig : ∀ j, ellB ≤ eigval j)
    (hheat : ∀ τ > 0, Summable (fun j ↦ Real.exp (-τ * eigval j)))
    {hbar c g τ : ℝ} (hhbar : 0 ≤ hbar) (hc : 0 ≤ c) (hg : 0 ≤ g) (hτ : 0 < τ)
    {ξ : ι → Ω → ℂ} (hξ : IsWhiteNoiseModes ξ P) :
    ∫ ω, ‖regulatedSource b eigval hbar c g τ ξ ω‖ ^ 2 ∂P =
      (hbar * c / g) * spectralHeatPowerTrace eigval (3 / 2) τ :=
  (ae_memℓp_and_integral_norm_sq_regulatedSource b hellB heig hheat hhbar hc hg hτ hξ).2.2

/-- Prescribed covariance quadratic form of the heat-regularized source (Section 5.1, L870–875):
$\mathbb{E}[\langle \varphi, \sigma_\tau \rangle \overline{\langle \psi, \sigma_\tau \rangle}]
= \frac{\hbar c}{g} \sum_j \lambda_j^{3/2} e^{-\tau \lambda_j} \overline{\varphi_j} \psi_j$. -/
theorem regulatedSource_covariance_inner
    {ι H Ω : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace Ω] {P : Measure Ω}
    (b : HilbertBasis ι ℂ H) {eigval : ι → ℝ} {ellB : ℝ}
    (hellB : 0 < ellB) (heig : ∀ j, ellB ≤ eigval j)
    (hheat : ∀ τ > 0, Summable (fun j ↦ Real.exp (-τ * eigval j)))
    {hbar c g τ : ℝ} (hhbar : 0 ≤ hbar) (hc : 0 ≤ c) (hg : 0 ≤ g) (hτ : 0 < τ)
    {ξ : ι → Ω → ℂ} (hξ : IsWhiteNoiseModes ξ P) (φ ψ : H) :
    ∫ ω, ⟪φ, regulatedSource b eigval hbar c g τ ξ ω⟫ *
        star ⟪ψ, regulatedSource b eigval hbar c g τ ξ ω⟫ ∂P =
      ((hbar * c / g : ℝ) : ℂ) *
        ∑' j, (((eigval j) ^ (3 / 2 : ℝ) * Real.exp (-τ * eigval j) : ℝ) : ℂ) *
          (star (b.repr φ j) * b.repr ψ j) := by
  classical
  have heig0 : ∀ j, 0 ≤ eigval j := fun j ↦ (hellB.trans_le (heig j)).le
  obtain ⟨hae_mem, hint_norm, _⟩ :=
    ae_memℓp_and_integral_norm_sq_regulatedSource b hellB heig hheat hhbar hc hg hτ hξ
  let coeff : ι → Ω → ℂ := fun j ω ↦ regulatedSourceCoeff eigval hbar c g τ ξ ω j
  let F : Finset ι → Ω → ℂ := fun s ω ↦ ∑ i ∈ s, star (b.repr φ i) * coeff i ω
  let G : Finset ι → Ω → ℂ := fun s ω ↦ ∑ j ∈ s, b.repr ψ j * star (coeff j ω)
  have hinner_eq : ∀ {v : H} (u : H),
      ⟪u, v⟫ = ∑' j, star (b.repr u j) * b.repr v j := by
    intro v u
    rw [← b.repr.inner_map_map u v, lp.inner_eq_tsum]
    congr 1
    ext j
    rw [RCLike.inner_apply, mul_comm, starRingEnd_apply]
  have hae_lim : ∀ᵐ ω ∂P, Tendsto (fun s : Finset ι ↦ F s ω * G s ω) atTop
      (𝓝 (⟪φ, regulatedSource b eigval hbar c g τ ξ ω⟫ *
        star ⟪ψ, regulatedSource b eigval hbar c g τ ξ ω⟫)) := by
    filter_upwards [hae_mem] with ω hω
    have h1 : HasSum (fun i ↦ star (b.repr φ i) * coeff i ω)
        ⟪φ, regulatedSource b eigval hbar c g τ ξ ω⟫ := by
      rw [hinner_eq]
      have hterm : (fun i ↦ star (b.repr φ i) *
          b.repr (regulatedSource b eigval hbar c g τ ξ ω) i) =
          fun i ↦ star (b.repr φ i) * coeff i ω := by
        ext i
        rw [regulatedSource_repr_of_memℓp b eigval hbar c g τ ξ hω i]
      rw [← hterm]
      have hlp_sum : Summable fun i ↦ ⟪b.repr φ i,
          b.repr (regulatedSource b eigval hbar c g τ ξ ω) i⟫ :=
        lp.summable_inner (b.repr φ) (b.repr (regulatedSource b eigval hbar c g τ ξ ω))
      refine hlp_sum.congr (fun i ↦ ?_) |>.hasSum
      rw [RCLike.inner_apply, mul_comm, starRingEnd_apply]
    have h2 : HasSum (fun j ↦ b.repr ψ j * star (coeff j ω))
        (star ⟪ψ, regulatedSource b eigval hbar c g τ ξ ω⟫) := by
      rw [hinner_eq]
      have hlp_sum : Summable fun j ↦ star (b.repr ψ j) *
          b.repr (regulatedSource b eigval hbar c g τ ξ ω) j := by
        refine (lp.summable_inner (b.repr ψ)
          (b.repr (regulatedSource b eigval hbar c g τ ξ ω))).congr fun j ↦ ?_
        rw [RCLike.inner_apply, mul_comm, starRingEnd_apply]
      have hconj := (Complex.conjCLE.continuous.continuousAt.tendsto.comp hlp_sum.hasSum)
      have hsimp : (Complex.conjCLE ∘ fun s : Finset ι ↦
          ∑ j ∈ s, star (b.repr ψ j) * b.repr (regulatedSource b eigval hbar c g τ ξ ω) j) =
          fun s ↦ G s ω := by
        ext s
        simp only [Function.comp_apply, Complex.conjCLE_apply, map_sum, map_mul,
          starRingEnd_apply, star_star]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [regulatedSource_repr_of_memℓp b eigval hbar c g τ ξ hω j]
      rwa [hsimp] at hconj
    exact Filter.Tendsto.mul h1 h2
  have hbound : ∀ s : Finset ι, ∀ᵐ ω ∂P,
      ‖F s ω * G s ω‖ ≤ ‖φ‖ * ‖ψ‖ * ‖regulatedSource b eigval hbar c g τ ξ ω‖ ^ 2 := by
    intro s
    filter_upwards [hae_mem] with ω hω
    have hF_cs : ‖F s ω‖ ≤ ‖φ‖ * ‖regulatedSource b eigval hbar c g τ ξ ω‖ := by
      calc
        ‖F s ω‖ ≤ ∑ i ∈ s, ‖b.repr φ i‖ * ‖coeff i ω‖ := by
          simpa only [F, norm_mul, norm_star] using
            norm_sum_le s (fun i ↦ star (b.repr φ i) * coeff i ω)
        _ ≤ Real.sqrt (∑ i ∈ s, ‖b.repr φ i‖ ^ 2) *
              Real.sqrt (∑ i ∈ s, ‖coeff i ω‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt s (fun i ↦ ‖b.repr φ i‖) (fun i ↦ ‖coeff i ω‖)
        _ ≤ ‖φ‖ * ‖regulatedSource b eigval hbar c g τ ξ ω‖ := by
          have hφ_le : Real.sqrt (∑ i ∈ s, ‖b.repr φ i‖ ^ 2) ≤ ‖φ‖ := by
            rw [← Real.sqrt_sq (norm_nonneg φ)]
            apply Real.sqrt_le_sqrt
            have hsum_φ : Summable fun i ↦ ‖b.repr φ i‖ ^ 2 := hilbertBasis_summable_norm_sq b φ
            calc
              ∑ i ∈ s, ‖b.repr φ i‖ ^ 2 ≤ ∑' i, ‖b.repr φ i‖ ^ 2 :=
                hsum_φ.sum_le_tsum s fun _ _ ↦ sq_nonneg _
              _ = ‖φ‖ ^ 2 := hilbertBasis_tsum_norm_sq b φ
          have hσ_le : Real.sqrt (∑ i ∈ s, ‖coeff i ω‖ ^ 2) ≤
              ‖regulatedSource b eigval hbar c g τ ξ ω‖ := by
            rw [← Real.sqrt_sq (norm_nonneg (regulatedSource b eigval hbar c g τ ξ ω))]
            apply Real.sqrt_le_sqrt
            rw [norm_sq_regulatedSource_of_memℓp b eigval hbar c g τ ξ hω]
            have hsum_c : Summable fun i ↦ ‖coeff i ω‖ ^ 2 := by
              rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hω
              simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hω
            exact hsum_c.sum_le_tsum s fun _ _ ↦ sq_nonneg _
          exact mul_le_mul hφ_le hσ_le (Real.sqrt_nonneg _) (norm_nonneg φ)
    have hG_cs : ‖G s ω‖ ≤ ‖ψ‖ * ‖regulatedSource b eigval hbar c g τ ξ ω‖ := by
      calc
        ‖G s ω‖ ≤ ∑ j ∈ s, ‖b.repr ψ j‖ * ‖coeff j ω‖ := by
          simpa only [G, norm_mul, norm_star] using
            norm_sum_le s (fun j ↦ b.repr ψ j * star (coeff j ω))
        _ ≤ Real.sqrt (∑ j ∈ s, ‖b.repr ψ j‖ ^ 2) *
              Real.sqrt (∑ j ∈ s, ‖coeff j ω‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt s (fun j ↦ ‖b.repr ψ j‖) (fun j ↦ ‖coeff j ω‖)
        _ ≤ ‖ψ‖ * ‖regulatedSource b eigval hbar c g τ ξ ω‖ := by
          have hψ_le : Real.sqrt (∑ j ∈ s, ‖b.repr ψ j‖ ^ 2) ≤ ‖ψ‖ := by
            rw [← Real.sqrt_sq (norm_nonneg ψ)]
            apply Real.sqrt_le_sqrt
            have hsum_ψ : Summable fun j ↦ ‖b.repr ψ j‖ ^ 2 := hilbertBasis_summable_norm_sq b ψ
            calc
              ∑ j ∈ s, ‖b.repr ψ j‖ ^ 2 ≤ ∑' j, ‖b.repr ψ j‖ ^ 2 :=
                hsum_ψ.sum_le_tsum s fun _ _ ↦ sq_nonneg _
              _ = ‖ψ‖ ^ 2 := hilbertBasis_tsum_norm_sq b ψ
          have hσ_le : Real.sqrt (∑ j ∈ s, ‖coeff j ω‖ ^ 2) ≤
              ‖regulatedSource b eigval hbar c g τ ξ ω‖ := by
            rw [← Real.sqrt_sq (norm_nonneg (regulatedSource b eigval hbar c g τ ξ ω))]
            apply Real.sqrt_le_sqrt
            rw [norm_sq_regulatedSource_of_memℓp b eigval hbar c g τ ξ hω]
            have hsum_c : Summable fun j ↦ ‖coeff j ω‖ ^ 2 := by
              rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hω
              simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hω
            exact hsum_c.sum_le_tsum s fun _ _ ↦ sq_nonneg _
          exact mul_le_mul hψ_le hσ_le (Real.sqrt_nonneg _) (norm_nonneg ψ)
    rw [norm_mul]
    calc
      ‖F s ω‖ * ‖G s ω‖
          ≤ (‖φ‖ * ‖regulatedSource b eigval hbar c g τ ξ ω‖) *
              (‖ψ‖ * ‖regulatedSource b eigval hbar c g τ ξ ω‖) :=
            mul_le_mul hF_cs hG_cs (norm_nonneg _) (by positivity)
      _ = ‖φ‖ * ‖ψ‖ * ‖regulatedSource b eigval hbar c g τ ξ ω‖ ^ 2 := by ring
  have hmeas_FG : ∀ s : Finset ι, AEStronglyMeasurable (fun ω ↦ F s ω * G s ω) P := by
    intro s
    have hF_m : AEStronglyMeasurable (F s) P := by
      refine Finset.aestronglyMeasurable_fun_sum s (f := fun i ω ↦ star (b.repr φ i) * coeff i ω)
        fun i _ ↦ ?_
      exact ((hξ.1 i).aestronglyMeasurable.const_mul _).const_mul _
    have hG_m : AEStronglyMeasurable (G s) P := by
      refine Finset.aestronglyMeasurable_fun_sum s (f := fun j ω ↦ b.repr ψ j * star (coeff j ω))
        fun j _ ↦ ?_
      have hstar : AEStronglyMeasurable (fun ω ↦ star (coeff j ω)) P :=
        ((hξ.1 j).aestronglyMeasurable.const_mul _).star
      exact hstar.const_mul _
    exact hF_m.mul hG_m
  have ht_dom : Tendsto (fun s : Finset ι ↦ ∫ ω, F s ω * G s ω ∂P) atTop
      (𝓝 (∫ ω, ⟪φ, regulatedSource b eigval hbar c g τ ξ ω⟫ *
        star ⟪ψ, regulatedSource b eigval hbar c g τ ξ ω⟫ ∂P)) :=
    tendsto_integral_filter_of_dominated_convergence
      (fun ω ↦ ‖φ‖ * ‖ψ‖ * ‖regulatedSource b eigval hbar c g τ ξ ω‖ ^ 2)
      (Filter.Eventually.of_forall hmeas_FG) (Filter.Eventually.of_forall hbound)
      (hint_norm.const_mul _) hae_lim
  have hfin_eq : ∀ s : Finset ι, ∫ ω, F s ω * G s ω ∂P =
      ∑ j ∈ s, ((hbar * c / g : ℝ) : ℂ) *
        (((eigval j) ^ (3 / 2 : ℝ) * Real.exp (-τ * eigval j) : ℝ) : ℂ) *
        (star (b.repr φ j) * b.repr ψ j) := by
    intro s
    have hprod : (fun ω ↦ F s ω * G s ω) = fun ω ↦
        ∑ i ∈ s, ∑ j ∈ s,
          (star (b.repr φ i) * b.repr ψ j) * (coeff i ω * star (coeff j ω)) := by
      ext ω
      simp only [F, G, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hprod, integral_finsetSum]
    swap
    · intro i _
      refine integrable_finsetSum s fun j _ ↦ ?_
      have hi_mem : MemLp (coeff i) 2 P := (hξ.1 i).const_mul _
      exact (((hξ.1 i).const_mul _).integrable_mul
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' ((hξ.1 j).const_mul _))).const_mul _
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_finsetSum]
    swap
    · intro j _
      exact (((hξ.1 i).const_mul _).integrable_mul
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' ((hξ.1 j).const_mul _))).const_mul _
    have hdiag : ∀ j ∈ s, ∫ ω, (star (b.repr φ i) * b.repr ψ j) *
        (coeff i ω * star (coeff j ω)) ∂P =
        if j = i then ((hbar * c / g : ℝ) : ℂ) *
            (((eigval i) ^ (3 / 2 : ℝ) * Real.exp (-τ * eigval i) : ℝ) : ℂ) *
            (star (b.repr φ i) * b.repr ψ i)
        else 0 := by
      intro j _; rw [integral_const_mul]
      by_cases hji : j = i
      · subst hji; rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
        have hself : (fun ω ↦ coeff j ω * star (coeff j ω)) = fun ω ↦
            Complex.ofRealCLM (‖coeff j ω‖ ^ 2) := by
          ext ω; change coeff j ω * star (coeff j ω) = ((‖coeff j ω‖ ^ 2 : ℝ) : ℂ)
          rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        have hint_sq : Integrable (fun ω ↦ ‖coeff j ω‖ ^ 2) P :=
          MemLp.integrable_norm_sq' ((hξ.1 j).const_mul _)
        rw [hself, ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint_sq]
        have hval : ∫ ω, ‖coeff j ω‖ ^ 2 ∂P =
            (hbar * c / g) * ((eigval j) ^ (3 / 2 : ℝ) * Real.exp (-τ * eigval j)) := by
          rw [show (fun ω ↦ ‖coeff j ω‖ ^ 2) = fun ω ↦ ((hbar * c / g) *
              ((eigval j) ^ (3 / 2 : ℝ) * Real.exp (-τ * eigval j))) * ‖ξ j ω‖ ^ 2 from
            funext (norm_sq_regulatedSourceCoeff heig0 hhbar hc hg τ ξ · j),
            integral_const_mul, hξ.2.2.1 j, mul_one]
        rw [hval, Complex.ofRealCLM_apply]; push_cast; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hji h).elim)]
        have hcross : (fun ω ↦ coeff i ω * star (coeff j ω)) = fun ω ↦
            (((Real.sqrt (hbar * c / g) * (eigval i) ^ (3 / 4 : ℝ) *
              Real.exp (-τ * eigval i / 2) : ℝ) : ℂ) *
              ((Real.sqrt (hbar * c / g) * (eigval j) ^ (3 / 4 : ℝ) *
                Real.exp (-τ * eigval j / 2) : ℝ) : ℂ)) * (star (ξ j ω) * ξ i ω) := by
          ext ω; simp only [coeff, regulatedSourceCoeff_def, star_mul, RCLike.star_def,
            Complex.conj_ofReal]; ring
        rw [hcross, integral_const_mul, hξ.2.2.2 j i hji, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq' s i,
      ite_eq_left_iff.mpr (fun h ↦ (h hi).elim)]
  have hsum_rhs : Summable fun j ↦
      (((eigval j) ^ (3 / 2 : ℝ) * Real.exp (-τ * eigval j) : ℝ) : ℂ) *
        (star (b.repr φ j) * b.repr ψ j) := by
    refine Summable.of_norm_bounded
      ((summable_rpow_mul_exp_neg hellB heig hheat (3 / 2) hτ).mul_left (‖φ‖ * ‖ψ‖)) fun j ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (heig0 j) _) (Real.exp_nonneg _)),
      norm_mul, norm_star]
    have hle_b : ∀ x : H, ‖b.repr x j‖ ≤ ‖x‖ := fun x ↦ by
      rw [b.repr_apply_apply]
      exact (norm_inner_le_norm (b j) x).trans (by simp [b.orthonormal.1 j])
    have hbd : (eigval j) ^ (3 / 2 : ℝ) * Real.exp (-τ * eigval j) * (‖b.repr φ j‖ * ‖b.repr ψ j‖) ≤
        ‖φ‖ * ‖ψ‖ * ((eigval j) ^ (3 / 2 : ℝ) * Real.exp (-τ * eigval j)) := by
      rw [mul_comm (‖φ‖ * ‖ψ‖)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hle_b φ) (hle_b ψ) (norm_nonneg _) (norm_nonneg φ))
        (mul_nonneg (Real.rpow_nonneg (heig0 j) _) (Real.exp_nonneg _))
    exact hbd
  have ht_rhs : Tendsto (fun s : Finset ι ↦ ∫ ω, F s ω * G s ω ∂P) atTop
      (𝓝 (((hbar * c / g : ℝ) : ℂ) *
        ∑' j, (((eigval j) ^ (3 / 2 : ℝ) * Real.exp (-τ * eigval j) : ℝ) : ℂ) *
          (star (b.repr φ j) * b.repr ψ j))) := by
    have hrew : (fun s : Finset ι ↦ ∫ ω, F s ω * G s ω ∂P) = fun s ↦
        ((hbar * c / g : ℝ) : ℂ) *
          ∑ j ∈ s, (((eigval j) ^ (3 / 2 : ℝ) * Real.exp (-τ * eigval j) : ℝ) : ℂ) *
            (star (b.repr φ j) * b.repr ψ j) := by
      ext s; rw [hfin_eq s, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew]
    exact hsum_rhs.hasSum.const_mul _
  exact tendsto_nhds_unique ht_dom ht_rhs

/-! ### 4. Bounded Green Operator $g L_B^{-1}$ and Regulated Interaction Energy $U_\tau$ -/

/-- Spectral basis multiplier $v \mapsto g L_B^{-1} v$ acting diagonally by
$(g / \lambda_j) u_j$ on the eigenbasis `b`. -/
noncomputable def greenMultiplier {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (eigval : ι → ℝ) (g : ℝ) (v : H) : H := by
  classical
  exact if h : Memℓp (fun j ↦ ((g / eigval j : ℝ) : ℂ) * b.repr v j) 2 then
    b.repr.symm ⟨fun j ↦ ((g / eigval j : ℝ) : ℂ) * b.repr v j, h⟩
  else 0

theorem memℓp_greenMultiplier {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) {eigval : ι → ℝ} {ellB : ℝ}
    (hellB : 0 < ellB) (heig : ∀ j, ellB ≤ eigval j) (g : ℝ) (v : H) :
    Memℓp (fun j ↦ ((g / eigval j : ℝ) : ℂ) * b.repr v j) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hv : Summable fun j ↦ ‖b.repr v j‖ ^ 2 := hilbertBasis_summable_norm_sq b v
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
    (hv.mul_left ((|g| / ellB) ^ 2))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow]
  have hdiv : |g / eigval j| ≤ |g| / ellB := by
    rw [abs_div, abs_of_pos (hellB.trans_le (heig j))]
    exact div_le_div_of_nonneg_left (abs_nonneg g) hellB (heig j)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) hdiv 2) (sq_nonneg _)

theorem greenMultiplier_repr {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) {eigval : ι → ℝ} {ellB : ℝ}
    (hellB : 0 < ellB) (heig : ∀ j, ellB ≤ eigval j) (g : ℝ) (v : H) (j : ι) :
    b.repr (greenMultiplier b eigval g v) j = ((g / eigval j : ℝ) : ℂ) * b.repr v j := by
  classical
  have hmem := memℓp_greenMultiplier b hellB heig g v
  unfold greenMultiplier
  split_ifs with h
  · rw [b.repr.apply_symm_apply]
  · exact (h hmem).elim

theorem inner_greenMultiplier_self_re {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) {eigval : ι → ℝ} {ellB : ℝ}
    (hellB : 0 < ellB) (heig : ∀ j, ellB ≤ eigval j) (g : ℝ) (v : H) :
    (⟪v, greenMultiplier b eigval g v⟫).re = ∑' j, (g / eigval j) * ‖b.repr v j‖ ^ 2 := by
  rw [← b.repr.inner_map_map v (greenMultiplier b eigval g v), lp.inner_eq_tsum]
  have hterm : (fun j ↦ ⟪b.repr v j, b.repr (greenMultiplier b eigval g v) j⟫) =
      fun j ↦ (((g / eigval j) * ‖b.repr v j‖ ^ 2 : ℝ) : ℂ) := by
    ext j
    rw [greenMultiplier_repr b hellB heig g v j, RCLike.inner_apply]
    calc
      (((g / eigval j : ℝ) : ℂ) * b.repr v j) * (starRingEnd ℂ) (b.repr v j)
          = ((g / eigval j : ℝ) : ℂ) * (b.repr v j * (starRingEnd ℂ) (b.repr v j)) := by ring
      _ = ((g / eigval j : ℝ) : ℂ) * (((‖b.repr v j‖ ^ 2 : ℝ) : ℂ)) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      _ = (((g / eigval j) * ‖b.repr v j‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
  rw [hterm, ← Complex.ofReal_tsum]
  rfl

/-- Regulated brane interaction energy
$U_\tau(\omega) = \frac{1}{2} \mathrm{Re}\langle \sigma_\tau(\omega),
g L_B^{-1} \sigma_\tau(\omega) \rangle$ (Section 5.2). -/
noncomputable def regulatedInteractionEnergy {ι H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (eigval : ι → ℝ) (hbar c g τ : ℝ)
    (ξ : ι → Ω → ℂ) (ω : Ω) : ℝ :=
  (1 / 2 : ℝ) * (⟪regulatedSource b eigval hbar c g τ ξ ω,
    greenMultiplier b eigval g (regulatedSource b eigval hbar c g τ ξ ω)⟫).re

theorem regulatedInteractionEnergy_def {ι H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (eigval : ι → ℝ) (hbar c g τ : ℝ)
    (ξ : ι → Ω → ℂ) (ω : Ω) :
    regulatedInteractionEnergy b eigval hbar c g τ ξ ω =
      (1 / 2 : ℝ) * (⟪regulatedSource b eigval hbar c g τ ξ ω,
        greenMultiplier b eigval g (regulatedSource b eigval hbar c g τ ξ ω)⟫).re := by
  unfold regulatedInteractionEnergy
  rfl

/-- Nonnegativity of $U_\tau(\omega)$ whenever $g \ge 0$ and $\lambda_j \ge \ell_B > 0$
(Remark 5.3, L948–950). -/
theorem regulatedInteractionEnergy_nonneg {ι H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) {eigval : ι → ℝ} {ellB : ℝ}
    (hellB : 0 < ellB) (heig : ∀ j, ellB ≤ eigval j)
    {hbar c g τ : ℝ} (hg : 0 ≤ g) (ξ : ι → Ω → ℂ) (ω : Ω) :
    0 ≤ regulatedInteractionEnergy b eigval hbar c g τ ξ ω := by
  rw [regulatedInteractionEnergy_def, inner_greenMultiplier_self_re b hellB heig g]
  refine mul_nonneg (by norm_num) (tsum_nonneg fun j ↦ ?_)
  exact mul_nonneg (div_nonneg hg (hellB.trans_le (heig j)).le) (sq_nonneg _)

/-- **Theorem 5.2** (`thm:stochastic-trace`, Section 5.2, L912–920):
under the prescribed Gaussian source covariance, the expected regulated brane interaction energy
equals the regularized scalar Casimir trace for every $\tau > 0$:
$$\mathbb{E}[U_\tau] = \frac{\hbar c}{2} \mathrm{Tr}\!\left(L_B^{1/2} e^{-\tau L_B}\right).$$ -/
theorem stochastic_trace_identity
    {ι H Ω : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace Ω] {P : Measure Ω}
    (b : HilbertBasis ι ℂ H) {eigval : ι → ℝ} {ellB : ℝ}
    (hellB : 0 < ellB) (heig : ∀ j, ellB ≤ eigval j)
    (hheat : ∀ τ > 0, Summable (fun j ↦ Real.exp (-τ * eigval j)))
    {hbar c g τ : ℝ} (hhbar : 0 ≤ hbar) (hc : 0 ≤ c) (hg : 0 < g) (hτ : 0 < τ)
    {ξ : ι → Ω → ℂ} (hξ : IsWhiteNoiseModes ξ P) :
    Integrable (regulatedInteractionEnergy b eigval hbar c g τ ξ) P ∧
      ∫ ω, regulatedInteractionEnergy b eigval hbar c g τ ξ ω ∂P =
        regularizedCasimirTrace hbar c eigval τ := by
  have heig0 : ∀ j, 0 ≤ eigval j := fun j ↦ (hellB.trans_le (heig j)).le
  obtain ⟨hae_mem, _, _⟩ :=
    ae_memℓp_and_integral_norm_sq_regulatedSource b hellB heig hheat hhbar hc hg.le hτ hξ
  let term : ι → Ω → ℝ := fun j ω ↦
    ((hbar * c / 2) * ((eigval j) ^ (1 / 2 : ℝ) * Real.exp (-τ * eigval j))) * ‖ξ j ω‖ ^ 2
  have hae_U : regulatedInteractionEnergy b eigval hbar c g τ ξ =ᵐ[P]
      fun ω ↦ ∑' j, term j ω := by
    filter_upwards [hae_mem] with ω hω
    rw [regulatedInteractionEnergy_def, inner_greenMultiplier_self_re b hellB heig g,
      ← tsum_mul_left]
    congr 1
    ext j
    rw [regulatedSource_repr_of_memℓp b eigval hbar c g τ ξ hω j,
      norm_sq_regulatedSourceCoeff heig0 hhbar hc hg.le τ ξ ω j]
    have hlam_pos : 0 < eigval j := hellB.trans_le (heig j)
    have hrpow : (eigval j)⁻¹ * (eigval j) ^ (3 / 2 : ℝ) = (eigval j) ^ (1 / 2 : ℝ) := by
      have hinv : (eigval j)⁻¹ = (eigval j) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg hlam_pos.le, Real.rpow_one]
      rw [hinv, ← Real.rpow_add hlam_pos]
      norm_num
    have hg_ne : g ≠ 0 := hg.ne'
    calc
      (1 / 2 : ℝ) * ((g / eigval j) *
          ((hbar * c / g) * ((eigval j) ^ (3 / 2 : ℝ) * Real.exp (-τ * eigval j)) *
            ‖ξ j ω‖ ^ 2))
          = ((hbar * c / 2) * (((eigval j)⁻¹ * (eigval j) ^ (3 / 2 : ℝ)) *
              Real.exp (-τ * eigval j))) * ‖ξ j ω‖ ^ 2 := by
            field_simp
      _ = term j ω := by rw [hrpow]
  have hf_int : ∀ j, Integrable (term j) P := fun j ↦
    (MemLp.integrable_norm_sq' (hξ.1 j)).const_mul _
  have hf_nonneg : ∀ j ω, 0 ≤ term j ω := fun j _ ↦
    mul_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (Real.rpow_nonneg (heig0 j) _) (Real.exp_nonneg _))) (sq_nonneg _)
  have hint_j : (fun j ↦ ∫ ω, term j ω ∂P) = fun j ↦
      (hbar * c / 2) * ((eigval j) ^ (1 / 2 : ℝ) * Real.exp (-τ * eigval j)) := by
    ext j
    simp only [term, integral_const_mul, hξ.2.2.1 j, mul_one]
  have hsum_int : Summable fun j ↦ ∫ ω, term j ω ∂P := by
    rw [hint_j]
    exact (summable_rpow_mul_exp_neg hellB heig hheat (1 / 2) hτ).mul_left (hbar * c / 2)
  obtain ⟨_, hint_tsum, heq_tsum⟩ :=
    integrable_and_integral_tsum_of_nonneg hf_int hf_nonneg hsum_int
  refine ⟨hint_tsum.congr hae_U.symm, ?_⟩
  rw [integral_congr_ae hae_U, heq_tsum, hint_j, tsum_mul_left,
    regularizedCasimirTrace_def, spectralHeatPowerTrace_def]

/-! ### 5. Renormalized Finite Parts (Section 6) -/

/-- **Definition 6.1** (Section 6, L996–1004): renormalized scalar Casimir trace
$E_{\mathrm{Cas},\mathcal{R}}(L_B) := \mathrm{FP}_{\mathcal{R}, \tau \to 0^+}
\frac{\hbar c}{2} \mathrm{Tr}(L_B^{1/2} e^{-\tau L_B})$. -/
noncomputable def renormCasimirTrace {ι : Type*} (R : FinitePartPrescription) (hbar c : ℝ)
    (eigval : ι → ℝ) : ℝ :=
  finitePart R (regularizedCasimirTrace hbar c eigval)

theorem renormCasimirTrace_def {ι : Type*} (R : FinitePartPrescription) (hbar c : ℝ)
    (eigval : ι → ℝ) :
    renormCasimirTrace R hbar c eigval =
      finitePart R (regularizedCasimirTrace hbar c eigval) := by
  unfold renormCasimirTrace
  exact Eq.refl (finitePart R (regularizedCasimirTrace hbar c eigval))

/-- **Definition 6.2** (Section 6, L1006–1014): renormalized expected
stochastic interaction $\mathbb{E}[U_{\mathcal{R}}] :=
\mathrm{FP}_{\mathcal{R}, \tau \to 0^+} \mathbb{E}[U_\tau]$. -/
noncomputable def renormStochasticEnergy {ι H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace Ω] (R : FinitePartPrescription) (b : HilbertBasis ι ℂ H)
    (eigval : ι → ℝ) (hbar c g : ℝ) (ξ : ι → Ω → ℂ) (P : Measure Ω) : ℝ :=
  finitePart R (fun τ ↦ ∫ ω, regulatedInteractionEnergy b eigval hbar c g τ ξ ω ∂P)

theorem renormStochasticEnergy_def {ι H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace Ω] (R : FinitePartPrescription) (b : HilbertBasis ι ℂ H)
    (eigval : ι → ℝ) (hbar c g : ℝ) (ξ : ι → Ω → ℂ) (P : Measure Ω) :
    renormStochasticEnergy R b eigval hbar c g ξ P =
      finitePart R (fun τ ↦ ∫ ω, regulatedInteractionEnergy b eigval hbar c g τ ξ ω ∂P) := by
  unfold renormStochasticEnergy
  exact Eq.refl (finitePart R _)

/-- **Proposition 6.3** (`prop:renormalized-equality`, Section 6, L1016–1023): for every
heat-kernel finite-part prescription $\mathcal{R}$ applied identically to both sides,
$\mathbb{E}[U_{\mathcal{R}}] = E_{\mathrm{Cas},\mathcal{R}}(L_B)$. -/
theorem renormalized_equality
    {ι H Ω : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace Ω] {P : Measure Ω}
    (R : FinitePartPrescription) (b : HilbertBasis ι ℂ H)
    {eigval : ι → ℝ} {ellB : ℝ} (hellB : 0 < ellB) (heig : ∀ j, ellB ≤ eigval j)
    (hheat : ∀ τ > 0, Summable (fun j ↦ Real.exp (-τ * eigval j)))
    {hbar c g : ℝ} (hhbar : 0 ≤ hbar) (hc : 0 ≤ c) (hg : 0 < g)
    {ξ : ι → Ω → ℂ} (hξ : IsWhiteNoiseModes ξ P) :
    renormStochasticEnergy R b eigval hbar c g ξ P =
      renormCasimirTrace R hbar c eigval := by
  rw [renormStochasticEnergy_def R, renormCasimirTrace_def R, finitePart_def R, finitePart_def R,
    minimalFinitePart_def R, minimalFinitePart_def R]
  congr 1; simp only [limUnder]; congr 1; refine Filter.map_congr ?_
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  rw [(stochastic_trace_identity b hellB heig hheat hhbar hc hg hτ hξ).2]

/-- Remark 6.4 (`Scheme dependence`, L1029–1031): two finite-part prescriptions $\mathcal{R}_1,
\mathcal{R}_2$ sharing the same singular subtraction terms shift the renormalized Casimir trace
by the difference of their finite local counterterms. -/
theorem renormCasimirTrace_scheme_shift {ι : Type*}
    (R₁ R₂ : FinitePartPrescription)
    (hexp : R₁.exponents = R₂.exponents) (hcoeff : R₁.coeff = R₂.coeff)
    (hlog : R₁.logCoeff = R₂.logCoeff) (href : R₁.refScale = R₂.refScale)
    (hbar c : ℝ) (eigval : ι → ℝ) :
    renormCasimirTrace R₂ hbar c eigval - renormCasimirTrace R₁ hbar c eigval =
      R₂.localCounterterm - R₁.localCounterterm := by
  simp only [renormCasimirTrace_def, finitePart_def, minimalFinitePart_def, hexp, hcoeff, hlog,
    href]; ring

/-! ### 6. Bridge Between Functional-Calculus Resolvents and Eigenbasis Multipliers -/

section ResolventBridge
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma inv_eigval_mem_spectrum (b : HilbertBasis ι ℂ H) {R : H →L[ℂ] H}
    {eigval : ι → ℝ} (hR_eig : ∀ j, R (b j) = (((eigval j)⁻¹ : ℝ) : ℂ) • b j) (j : ι) :
    (eigval j)⁻¹ ∈ spectrum ℝ R := by
  rw [spectrum.mem_iff]; rintro ⟨u, hu⟩
  have h1 : (algebraMap ℝ (H →L[ℂ] H) (eigval j)⁻¹ - R) (b j) = 0 := by
    rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, hR_eig j,
      RCLike.real_smul_eq_coe_smul (K := ℂ), sub_eq_zero]
    congr 1
  have h2 := congrArg (fun T : H →L[ℂ] H ↦ T (b j)) u.inv_mul
  rw [hu, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, h1, map_zero,
    one_apply_eq_self] at h2
  exact one_ne_zero (by rw [← b.orthonormal.1 j, ← h2, norm_zero])

private lemma cfcHom_apply_basis (b : HilbertBasis ι ℂ H) {R : H →L[ℂ] H}
    (hR_sa : IsSelfAdjoint R) {eigval : ι → ℝ}
    (hR_eig : ∀ j, R (b j) = (((eigval j)⁻¹ : ℝ) : ℂ) • b j) (j : ι)
    (f : C(spectrum ℝ R, ℝ)) :
    cfcHom hR_sa f (b j) =
      ((f ⟨(eigval j)⁻¹, inv_eigval_mem_spectrum b hR_eig j⟩ : ℝ) : ℂ) • b j := by
  let x₀ : spectrum ℝ R := ⟨(eigval j)⁻¹, inv_eigval_mem_spectrum b hR_eig j⟩
  let A : Subalgebra ℝ C(spectrum ℝ R, ℝ) :=
    { carrier := {g | cfcHom hR_sa g (b j) = ((g x₀ : ℝ) : ℂ) • b j}
      mul_mem' := fun {g₁ g₂} hg₁ hg₂ ↦ by
        change cfcHom hR_sa (g₁ * g₂) (b j) = _
        rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hg₂, map_smul,
          hg₁, smul_smul]; simp [mul_comm]
      one_mem' := by simp
      add_mem' := fun {g₁ g₂} hg₁ hg₂ ↦ by
        change cfcHom hR_sa (g₁ + g₂) (b j) = _
        rw [map_add, add_apply, hg₁, hg₂, ContinuousMap.add_apply, Complex.ofReal_add, add_smul]
      zero_mem' := by simp
      algebraMap_mem' := fun r ↦ by
        change cfcHom hR_sa (algebraMap ℝ _ r) (b j) = _
        rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
          RCLike.real_smul_eq_coe_smul (K := ℂ)]; simp }
  have hclosed : IsClosed (A : Set C(spectrum ℝ R, ℝ)) := isClosed_eq
    ((ContinuousLinearMap.apply ℂ H (b j)).continuous.comp (cfcHom_continuous hR_sa))
    ((Complex.continuous_ofReal.comp (continuous_eval_const x₀)).smul continuous_const)
  have hid : (ContinuousMap.id ℝ).restrict (spectrum ℝ R) ∈ A := by
    change cfcHom hR_sa ((ContinuousMap.id ℝ).restrict (spectrum ℝ R)) (b j) = _
    rw [cfcHom_id]; exact hR_eig j
  have htop : A = ⊤ := (SetLike.coe_injective hclosed.closure_eq).symm.trans
    (ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A
      fun x y hxy ↦ ⟨_, ⟨_, hid, rfl⟩, Subtype.coe_ne_coe.mpr hxy⟩)
  have hmem : f ∈ A := by rw [htop]; trivial
  exact hmem

private lemma repr_cfc_of_basis (b : HilbertBasis ι ℂ H) {R : H →L[ℂ] H}
    (hR_sa : IsSelfAdjoint R) {eigval : ι → ℝ}
    (hR_eig : ∀ j, R (b j) = (((eigval j)⁻¹ : ℝ) : ℂ) • b j)
    {f : ℝ → ℝ} (hf : ContinuousOn f (spectrum ℝ R)) (v : H) (j : ι) :
    b.repr (cfc (p := IsSelfAdjoint) f R v) j = ((f (eigval j)⁻¹ : ℝ) : ℂ) * b.repr v j := by
  have hbj : cfc (p := IsSelfAdjoint) f R (b j) = ((f (eigval j)⁻¹ : ℝ) : ℂ) • b j := by
    rw [cfc_apply f R]; exact cfcHom_apply_basis b hR_sa hR_eig j _
  have hsa : IsSelfAdjoint (cfc (p := IsSelfAdjoint) f R) := by
    change star (cfc (p := IsSelfAdjoint) f R) = cfc (p := IsSelfAdjoint) f R
    rw [← cfc_star f R]; simp
  rw [b.repr_apply_apply, b.repr_apply_apply, ← ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.isSelfAdjoint_iff'.mp hsa, hbj, inner_smul_left, Complex.conj_ofReal]

/-- Equivalence between `greenMultiplier b eigval g` and `g • R` when `R` is diagonalized on `b`
with eigenvalues `(eigval j)⁻¹`. -/
theorem greenMultiplier_eq_smul_resolvent (b : HilbertBasis ι ℂ H) {R : H →L[ℂ] H}
    (hR_sa : IsSelfAdjoint R) {eigval : ι → ℝ} {ellB : ℝ}
    (hellB : 0 < ellB) (heig : ∀ j, ellB ≤ eigval j)
    (hR_eig : ∀ j, R (b j) = (((eigval j)⁻¹ : ℝ) : ℂ) • b j) (g : ℝ) (v : H) :
    greenMultiplier b eigval g v = g • R v := by
  apply b.repr.injective; ext j
  rw [greenMultiplier_repr b hellB heig g v j, RCLike.real_smul_eq_coe_smul (K := ℂ),
    map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  conv_rhs => rw [← cfc_id ℝ R, repr_cfc_of_basis b hR_sa hR_eig continuousOn_id v j]
  simp [div_eq_mul_inv, mul_assoc]

/-- Codimension-three brane restriction `braneRestrictedMediator κ (5 / 2) R` (`RieszReduction`)
equals `greenMultiplier b eigval (couplingConstant κ)` (`StochasticTrace`). -/
theorem braneRestrictedMediator_eq_greenMultiplier (b : HilbertBasis ι ℂ H) {R : H →L[ℂ] H}
    {eigval : ι → ℝ} {ellB : ℝ} (hellB : 0 < ellB) (heig : ∀ j, ellB ≤ eigval j)
    (hR_sa : IsSelfAdjoint R) (hR_nonneg : 0 ≤ R) (hR_le : R ≤ (ellB⁻¹ : ℂ) • 1)
    (hR_eig : ∀ j, R (b j) = (((eigval j)⁻¹ : ℝ) : ℂ) • b j) (κ : ℝ) (v : H) :
    braneRestrictedMediator κ (5 / 2) R v = greenMultiplier b eigval (couplingConstant κ) v := by
  rw [(brane_restriction_codim_three hellB hR_sa hR_nonneg hR_le).2 κ, smul_apply,
    greenMultiplier_eq_smul_resolvent b hR_sa hellB heig hR_eig]

/-- Bridge between `invPower R p` (`cfc`) and `fractionalPowerOp b eigval (-p)` for `p ≥ 0`. -/
theorem invPower_eq_fractionalPowerOp (b : HilbertBasis ι ℂ H) {R : H →L[ℂ] H}
    {eigval : ι → ℝ} {ellB : ℝ} (hellB : 0 < ellB) (heig : ∀ j, ellB ≤ eigval j)
    (hR_sa : IsSelfAdjoint R) (hR_nonneg : 0 ≤ R)
    (hR_eig : ∀ j, R (b j) = (((eigval j)⁻¹ : ℝ) : ℂ) • b j) {p : ℝ} (hp : 0 ≤ p) (v : H) :
    invPower R p v = fractionalPowerOp b eigval (-p) v := by
  have heig0 : ∀ j, 0 ≤ eigval j := fun j ↦ (hellB.trans_le (heig j)).le
  have hmem : MemComplexHilbertScale b eigval (2 * (-p)) v :=
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (Real.rpow_nonneg (heig0 j) _) (sq_nonneg _))
      (fun j ↦ mul_le_mul_of_nonneg_right (by
        rw [show 2 * (-p) = -(2 * p) by ring, Real.rpow_neg (heig0 j), Real.rpow_neg hellB.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hellB _)
          (Real.rpow_le_rpow hellB.le (heig j) (by positivity))) (sq_nonneg _))
      ((hilbertBasis_summable_norm_sq b v).mul_left (ellB ^ (2 * (-p))))
  apply b.repr.injective; ext j
  rw [invPower_def, repr_cfc_of_basis b hR_sa hR_eig ((continuousOn_rpowInvFn hp).mono
    fun x hx ↦ spectrum_nonneg_of_nonneg hR_nonneg hx) v j,
    fractionalPowerOp_repr b heig0 hmem j, rpowInvFn_inv_eq p (heig0 j)]

/-- Theorem 5.2 expressed directly with `braneRestrictedMediator κ (5 / 2) R` (`RieszReduction`). -/
theorem stochastic_trace_identity_of_mediator {Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} (b : HilbertBasis ι ℂ H) {R : H →L[ℂ] H}
    {eigval : ι → ℝ} {ellB : ℝ} (hellB : 0 < ellB) (heig : ∀ j, ellB ≤ eigval j)
    (hheat : ∀ τ > 0, Summable (fun j ↦ Real.exp (-τ * eigval j)))
    (hR_sa : IsSelfAdjoint R) (hR_nonneg : 0 ≤ R) (hR_le : R ≤ (ellB⁻¹ : ℂ) • 1)
    (hR_eig : ∀ j, R (b j) = (((eigval j)⁻¹ : ℝ) : ℂ) • b j)
    {hbar c κ τ : ℝ} (hhbar : 0 ≤ hbar) (hc : 0 ≤ c) (hκ : 0 < κ) (hτ : 0 < τ)
    {ξ : ι → Ω → ℂ} (hξ : IsWhiteNoiseModes ξ P) :
    let g := couplingConstant κ
    let U : Ω → ℝ := fun ω ↦ (1 / 2 : ℝ) *
      (⟪regulatedSource b eigval hbar c g τ ξ ω,
        braneRestrictedMediator κ (5 / 2) R (regulatedSource b eigval hbar c g τ ξ ω)⟫).re
    Integrable U P ∧ ∫ ω, U ω ∂P = regularizedCasimirTrace hbar c eigval τ := by
  have heq : (fun ω ↦ (1 / 2 : ℝ) * (⟪regulatedSource b eigval hbar c (couplingConstant κ) τ ξ ω,
      braneRestrictedMediator κ (5 / 2) R
        (regulatedSource b eigval hbar c (couplingConstant κ) τ ξ ω)⟫).re) =
      regulatedInteractionEnergy b eigval hbar c (couplingConstant κ) τ ξ := by
    ext ω; rw [regulatedInteractionEnergy_def,
      braneRestrictedMediator_eq_greenMultiplier b hellB heig hR_sa hR_nonneg hR_le hR_eig]
  dsimp only; rw [heq]
  have hgpos : 0 < couplingConstant κ := by
    rw [couplingConstant_def]; exact div_pos hκ (by positivity)
  exact stochastic_trace_identity b hellB heig hheat hhbar hc hgpos hτ hξ

end ResolventBridge
end Papers.arxiv_2605_06693
