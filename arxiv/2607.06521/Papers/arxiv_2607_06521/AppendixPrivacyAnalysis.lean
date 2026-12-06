module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel J. Spencer, Kaiyan Shi, Emil T.
   Khabiboulline, Gorjan Alagic, Alexey V. Gorshkov, "Differentially private quantum sensor
   networks", arXiv:2607.06521 (v1), https://arxiv.org/abs/2607.06521. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2607_06521.CentralizedAndDecentralized
public import Papers.arxiv_2607_06521.PrivacyFoundations
public import Papers.arxiv_2607_06521.SensorNetwork
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Appendix Privacy and Noise Analysis for Quantum Sensor Networks

This module formalizes Appendix A (`main.tex:1218-1402`) and Appendix B (`main.tex:1403-1688`) of
Daniel J. Spencer, Kaiyan Shi, Emil T. Khabiboulline, Gorjan Alagic, and Alexey V. Gorshkov,
*Differentially private quantum sensor networks*, `arXiv:2607.06521v1`:

1. **Appendix A (`main.tex:1218-1402`)**:
   - Pure-state squared overlap `pureStateOverlapSq` and exact $2 \times 2$ rank-1 quantum
     hockey-stick divergence `pureStateHockeyStickFormula` via `Matrix.posPartTrace_fin_two`
     (`main.tex:1250,1254`).
   - Characterization of least private single-qubit pure states $|+_\phi\rangle =
     \frac{1}{\sqrt{2}}(|0\rangle + e^{i\phi}|1\rangle)$ (`least_private_single_qubit_pure_le`,
     `least_private_single_qubit_pure_strict`, Lemma 1, `main.tex:1227-1233`) and extension to
     mixed single-qubit input states (`mixed_single_qubit_hockeyStickDiv_le`, Corollary 1,
     `main.tex:1269-1271`) via `Matrix.hockeyStickDiv_convex_sum`.
   - Bipartite honest–adversary decomposition (`honestZeroBranch`, `honestOneBranch`,
     `bipartiteHonestAdversaryState`) and characterization of least private bipartite pure states
     $\frac{1}{\sqrt{2}}(|0\rangle_H|u\rangle_A + |1\rangle_H|v\rangle_A)$
     (`least_private_adversary_state_le`, `least_private_adversary_state_iff`, Lemma 2,
     `main.tex:1291-1301`), attained by both GHZ states and product states
     $|+_\phi\rangle \otimes |\chi\rangle$.
   - Quantum Fisher information maximization for $G = \frac{1}{2}\sum_{i=1}^n \sigma_i^z$
     (`variance_avgSensingGenerator_le`, `optimal_sensing_states_iff`, Lemma 3,
     `main.tex:1353-1358`), proving $\mathrm{Var}_\psi(G) \le n^2 / 4$ with equality iff $\psi$ is
     an equal-weight superposition of $|0\rangle^{\otimes n}$ and $|1\rangle^{\otimes n}$, yielding
     $F_Q = n^2 t^2$.
2. **Appendix B (`main.tex:1403-1688`)**:
   - **Appendix B.1 (`main.tex:1406-1545`)**: Laplace-averaged $2 \times 2$ conditional adversary
     state difference `averagedTwoDimDifference` (`main.tex:1481`) derived via
     `TauCeti.Probability.charFun_laplaceMeasure`, exact positive-part trace
     `posPartTrace_averagedTwoDimDifference` (`main.tex:1490-1494`), pure-DP ($\delta = 0$)
     threshold equivalences `k1_pure_dp_threshold_iff` and `k1_pure_dp_scale_threshold_iff`
     (`main.tex:1501,1505`), and logarithmic privacy scaling `k1_logarithmic_privacy_scaling_iff`
     (`main.tex:1521`).
   - **Appendix B.2 (`main.tex:1546-1661`)**: Exponential and gamma densities `exponentialPDF` and
     `gammaPDF` (Definitions 18 and 19, `main.tex:1549-1576`), exact Laplace-averaged parity
     expectation `integral_expectationValue_parityOp_resampledLaplace` (`main.tex:1642`),
     resampled-noise phase variance `resampledPhaseVariance_eq` (Theorem 10, `main.tex:1580-1585`),
     and exponential blowup lower bound `resampledPhaseVariance_ge_pow_sub_one` (`main.tex:1660`).
   - **Appendix B.3 (`main.tex:1662-1688`)**: Standard quantum limit ($\alpha = 1$) MSE and
     privacy scaling equivalence between unentangled (`unentangledLocalMse`) and entangled
     (`noisyHamiltonianMse`) protocols (`unentangled_and_entangled_sql_equivalence`, Theorem 11,
     `main.tex:1665-1687`).

## Formalization notes

See `README.md#formalization-notes` for formalization notes on Sections 2.2, 3, and 4.3;
Appendices A and B formalized in this module require no source adjustments.
-/

public section

namespace Papers.arxiv_2607_06521

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ComplexOrder MatrixOrder InnerProductSpace Matrix

/-! ### Appendix A: Pure-State Overlap and Single-Qubit Privacy Leakage -/

section SingleQubitLeakiness

/-- Pure-state squared overlap $|f|^2 = 1 - 4 p (1 - p) \sin^2(\delta_\theta / 2)$ between
single-qubit states evolved under $U_\theta$ and $U_{\theta'}$ with $\delta_\theta = t(\theta -
\theta')$ (Appendix A, `main.tex:1250`). -/
noncomputable def pureStateOverlapSq (p δθ : ℝ) : ℝ :=
  1 - 4 * p * (1 - p) * Real.sin (δθ / 2) ^ 2

/-- For $p \in [0, 1]$, `pureStateOverlapSq p δθ` is nonnegative. -/
lemma pureStateOverlapSq_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (δθ : ℝ) :
    0 ≤ pureStateOverlapSq p δθ := by
  have hp4 : 4 * p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg (2 * p - 1)]
  have hp4_nonneg : 0 ≤ 4 * p * (1 - p) := by nlinarith [hp.1, hp.2]
  have hprod : 4 * p * (1 - p) * Real.sin (δθ / 2) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_le_one (δθ / 2)]
  rw [pureStateOverlapSq]; linarith

/-- For $p \in [0, 1]$, `pureStateOverlapSq p δθ` is at most $1$. -/
lemma pureStateOverlapSq_le_one {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (δθ : ℝ) :
    pureStateOverlapSq p δθ ≤ 1 := by
  have hp4_nonneg : 0 ≤ 4 * p * (1 - p) := by nlinarith [hp.1, hp.2]
  rw [pureStateOverlapSq]; nlinarith [sq_nonneg (Real.sin (δθ / 2))]

/-- Excess squared overlap above $p = 1/2$:
$|f(p)|^2 - |f(1/2)|^2 = (2p - 1)^2 \sin^2(\delta_\theta / 2)$. -/
lemma pureStateOverlapSq_sub_half (p δθ : ℝ) :
    pureStateOverlapSq p δθ - pureStateOverlapSq (1 / 2) δθ =
      (2 * p - 1) ^ 2 * Real.sin (δθ / 2) ^ 2 := by
  rw [pureStateOverlapSq, pureStateOverlapSq]; ring

/-- The uniform superposition weight $p = 1/2$ minimizes `pureStateOverlapSq p δθ`. -/
lemma pureStateOverlapSq_half_le (p δθ : ℝ) :
    pureStateOverlapSq (1 / 2) δθ ≤ pureStateOverlapSq p δθ := by
  linarith [pureStateOverlapSq_sub_half p δθ,
    mul_nonneg (sq_nonneg (2 * p - 1)) (sq_nonneg (Real.sin (δθ / 2)))]

/-- When $\sin(\delta_\theta / 2) \ne 0$, $p = 1/2$ strictly minimizes `pureStateOverlapSq p δθ`. -/
lemma pureStateOverlapSq_half_lt {p δθ : ℝ} (hp : p ≠ 1 / 2)
    (hsin : Real.sin (δθ / 2) ≠ 0) :
    pureStateOverlapSq (1 / 2) δθ < pureStateOverlapSq p δθ := by
  have hne : 2 * p - 1 ≠ 0 := fun h ↦ hp (by linarith)
  linarith [pureStateOverlapSq_sub_half p δθ,
    mul_pos (sq_pos_of_ne_zero hne) (sq_pos_of_ne_zero hsin)]

/-- For $\gamma \ge 0$, `pureStateHockeyStickFormula γ` is antitone in the squared overlap. -/
lemma pureStateHockeyStickFormula_anti {γ ovSq₁ ovSq₂ : ℝ} (hγ : 0 ≤ γ)
    (hle : ovSq₁ ≤ ovSq₂) :
    pureStateHockeyStickFormula γ ovSq₂ ≤ pureStateHockeyStickFormula γ ovSq₁ := by
  rw [pureStateHockeyStickFormula_def, pureStateHockeyStickFormula_def]
  refine max_le_max_left 0 ?_
  linarith [Real.sqrt_le_sqrt (show (1 - γ) ^ 2 + 4 * γ * (1 - ovSq₂) ≤
    (1 - γ) ^ 2 + 4 * γ * (1 - ovSq₁) by nlinarith)]

/-- For $\gamma > 0$ and $\mathrm{ovSq}_1 < \mathrm{ovSq}_2 \le 1$,
`pureStateHockeyStickFormula γ` is strictly antitone in the squared overlap. -/
lemma pureStateHockeyStickFormula_strictAnti {γ ovSq₁ ovSq₂ : ℝ} (hγ : 0 < γ)
    (hlt : ovSq₁ < ovSq₂) (hle1 : ovSq₂ ≤ 1) :
    pureStateHockeyStickFormula γ ovSq₂ < pureStateHockeyStickFormula γ ovSq₁ := by
  have hd2_nonneg : 0 ≤ (1 - γ) ^ 2 + 4 * γ * (1 - ovSq₂) := by nlinarith [sq_nonneg (1 - γ)]
  have hsqrt_lt : √((1 - γ) ^ 2 + 4 * γ * (1 - ovSq₂)) <
      √((1 - γ) ^ 2 + 4 * γ * (1 - ovSq₁)) :=
    Real.sqrt_lt_sqrt hd2_nonneg (by nlinarith)
  have habs_le : |1 - γ| ≤ √((1 - γ) ^ 2 + 4 * γ * (1 - ovSq₂)) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hpos1 : 0 < (1 - γ) / 2 + (1 / 2) * √((1 - γ) ^ 2 + 4 * γ * (1 - ovSq₁)) := by
    linarith [neg_abs_le (1 - γ)]
  rw [pureStateHockeyStickFormula_def, pureStateHockeyStickFormula_def, max_eq_right hpos1.le]
  exact max_lt hpos1 (by linarith)

/-- Single-qubit pure state ansatz
$|\psi_0\rangle = \sqrt{p}|0\rangle + e^{i\phi}\sqrt{1-p}|1\rangle$ (`main.tex:1238`). -/
noncomputable def singleQubitPureAnsatz (p φ : ℝ) : Fin 2 → ℂ :=
  ![(√p : ℂ), Complex.exp (Complex.I * (φ : ℂ)) * (√(1 - p) : ℂ)]

/-- Squared norm of `singleQubitPureAnsatz p φ` equals $1$ for $p \in [0, 1]$. -/
lemma norm_sq_singleQubitPureAnsatz {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (φ : ℝ) :
    ‖singleQubitPureAnsatz p φ 0‖ ^ 2 + ‖singleQubitPureAnsatz p φ 1‖ ^ 2 = 1 := by
  have hexp : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  simp only [singleQubitPureAnsatz, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Complex.norm_real, Real.norm_eq_abs, norm_mul, hexp, one_mul,
    sq_abs, Real.sq_sqrt hp.1, Real.sq_sqrt (sub_nonneg.mpr hp.2)]
  ring

private lemma singleQubitZEvolution_conj_rankOneFinTwo (t θ : ℝ) (ψ : Fin 2 → ℂ) :
    singleQubitZEvolution t θ * rankOneFinTwo ψ * (singleQubitZEvolution t θ)ᴴ =
      rankOneFinTwo (fun i ↦ singleQubitZEvolution t θ i i * ψ i) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [singleQubitZEvolution_def, rankOneFinTwo_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

private lemma normSq_balanced_phase_sum (p δθ : ℝ) :
    Complex.normSq ((p : ℂ) * Complex.exp (Complex.I * (δθ : ℂ) / 2) +
      ((1 - p : ℝ) : ℂ) * Complex.exp (-Complex.I * (δθ : ℂ) / 2)) =
    pureStateOverlapSq p δθ := by
  have he1 : Complex.I * (δθ : ℂ) / 2 = ((δθ / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have he2 : -Complex.I * (δθ : ℂ) / 2 = ((-(δθ / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [he1, he2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Real.cos_neg, Real.sin_neg,
    pureStateOverlapSq]
  linear_combination (1 : ℝ) * Real.sin_sq_add_cos_sq (δθ / 2)

/-- Exact hockey-stick divergence of any normalized single-qubit pure state $\psi$ evolved under
$U_\theta$ versus $U_{\theta'}$ (`main.tex:1250-1255`). -/
theorem hockeyStickDiv_singleQubitZEvolution_pure {γ : ℝ} (hγ : 0 ≤ γ) (t θ θ' : ℝ)
    {ψ : Fin 2 → ℂ} (hψ : ‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 = 1) :
    Matrix.hockeyStickDiv γ
        (singleQubitZEvolution t θ * rankOneFinTwo ψ * (singleQubitZEvolution t θ)ᴴ)
        (singleQubitZEvolution t θ' * rankOneFinTwo ψ * (singleQubitZEvolution t θ')ᴴ) =
      pureStateHockeyStickFormula γ (pureStateOverlapSq (‖ψ 0‖ ^ 2) (t * (θ - θ'))) := by
  rw [singleQubitZEvolution_conj_rankOneFinTwo, singleQubitZEvolution_conj_rankOneFinTwo]
  have hev_norm (ϑ : ℝ) :
      ‖singleQubitZEvolution t ϑ 0 0 * ψ 0‖ ^ 2 +
        ‖singleQubitZEvolution t ϑ 1 1 * ψ 1‖ ^ 2 = 1 := by
    have h0 : ‖Complex.exp (-Complex.I * (ϑ : ℂ) * (t : ℂ) / 2)‖ = 1 := by
      rw [show -Complex.I * (ϑ : ℂ) * (t : ℂ) / 2 = ((-ϑ * t / 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have h1 : ‖Complex.exp (Complex.I * (ϑ : ℂ) * (t : ℂ) / 2)‖ = 1 := by
      rw [show Complex.I * (ϑ : ℂ) * (t : ℂ) / 2 = ((ϑ * t / 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    simp only [singleQubitZEvolution_def, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_mul, h0, h1, one_mul, hψ]
  rw [hockeyStickDiv_rankOneFinTwo hγ (hev_norm θ) (hev_norm θ')]
  refine congr_arg (pureStateHockeyStickFormula γ) (?_ :
    ‖star (singleQubitZEvolution t θ 0 0 * ψ 0) * (singleQubitZEvolution t θ' 0 0 * ψ 0) +
      star (singleQubitZEvolution t θ 1 1 * ψ 1) * (singleQubitZEvolution t θ' 1 1 * ψ 1)‖ ^ 2 =
    pureStateOverlapSq (‖ψ 0‖ ^ 2) (t * (θ - θ')))
  set δθ : ℝ := t * (θ - θ')
  set p : ℝ := ‖ψ 0‖ ^ 2
  have hp1 : ‖ψ 1‖ ^ 2 = 1 - p := by dsimp [p]; linarith
  have hphase0 :
      star (singleQubitZEvolution t θ 0 0) * singleQubitZEvolution t θ' 0 0 =
        Complex.exp (Complex.I * (δθ : ℂ) / 2) := by
    simp only [singleQubitZEvolution_def, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
      Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1; simp only [δθ, map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_ofNat]; push_cast; ring
  have hphase1 :
      star (singleQubitZEvolution t θ 1 1) * singleQubitZEvolution t θ' 1 1 =
        Complex.exp (-Complex.I * (δθ : ℂ) / 2) := by
    simp only [singleQubitZEvolution_def, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1; simp only [δθ, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_ofNat]; push_cast; ring
  have h0 : star (singleQubitZEvolution t θ 0 0 * ψ 0) * (singleQubitZEvolution t θ' 0 0 * ψ 0) =
      (p : ℂ) * Complex.exp (Complex.I * (δθ : ℂ) / 2) := by
    calc star (singleQubitZEvolution t θ 0 0 * ψ 0) * (singleQubitZEvolution t θ' 0 0 * ψ 0)
      _ = (ψ 0 * (starRingEnd ℂ) (ψ 0)) *
            (star (singleQubitZEvolution t θ 0 0) * singleQubitZEvolution t θ' 0 0) := by
          simp only [star_mul, Complex.star_def]; ring
      _ = (p : ℂ) * Complex.exp (Complex.I * (δθ : ℂ) / 2) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hphase0]
  have h1 : star (singleQubitZEvolution t θ 1 1 * ψ 1) * (singleQubitZEvolution t θ' 1 1 * ψ 1) =
      ((1 - p : ℝ) : ℂ) * Complex.exp (-Complex.I * (δθ : ℂ) / 2) := by
    calc star (singleQubitZEvolution t θ 1 1 * ψ 1) * (singleQubitZEvolution t θ' 1 1 * ψ 1)
      _ = (ψ 1 * (starRingEnd ℂ) (ψ 1)) *
            (star (singleQubitZEvolution t θ 1 1) * singleQubitZEvolution t θ' 1 1) := by
          simp only [star_mul, Complex.star_def]; ring
      _ = ((1 - p : ℝ) : ℂ) * Complex.exp (-Complex.I * (δθ : ℂ) / 2) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hp1, hphase1]
  rw [h0, h1, ← Complex.normSq_eq_norm_sq, normSq_balanced_phase_sum]

/-- **Lemma 1 (`main.tex:1227-1233`, non-strict bound)**: among all pure
single-qubit input states $|\psi_0\rangle = \sqrt{p}|0\rangle + e^{i\phi}\sqrt{1-p}|1\rangle$
($p \in [0, 1]$), $|+_\phi\rangle$ ($p = 1/2$) maximizes $E_\gamma(\rho_\theta \,\|\,
\rho_{\theta'})$. -/
theorem least_private_single_qubit_pure_le {γ : ℝ} (hγ : 0 ≤ γ) (t θ θ' φ : ℝ)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Matrix.hockeyStickDiv γ
        (singleQubitZEvolution t θ * rankOneFinTwo (singleQubitPureAnsatz p φ) *
          (singleQubitZEvolution t θ)ᴴ)
        (singleQubitZEvolution t θ' * rankOneFinTwo (singleQubitPureAnsatz p φ) *
          (singleQubitZEvolution t θ')ᴴ) ≤
      Matrix.hockeyStickDiv γ
        (singleQubitZEvolution t θ * rankOneFinTwo (singleQubitPureAnsatz (1 / 2) φ) *
          (singleQubitZEvolution t θ)ᴴ)
        (singleQubitZEvolution t θ' * rankOneFinTwo (singleQubitPureAnsatz (1 / 2) φ) *
          (singleQubitZEvolution t θ')ᴴ) := by
  have hp_half : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [hockeyStickDiv_singleQubitZEvolution_pure hγ t θ θ' (norm_sq_singleQubitPureAnsatz hp φ),
    hockeyStickDiv_singleQubitZEvolution_pure hγ t θ θ' (norm_sq_singleQubitPureAnsatz hp_half φ),
    show ‖singleQubitPureAnsatz p φ 0‖ ^ 2 = p by simp [singleQubitPureAnsatz, Real.sq_sqrt hp.1],
    show ‖singleQubitPureAnsatz (1 / 2) φ 0‖ ^ 2 = 1 / 2 by simp [singleQubitPureAnsatz]]
  exact pureStateHockeyStickFormula_anti hγ (pureStateOverlapSq_half_le p (t * (θ - θ')))

/-- **Lemma 1 (`main.tex:1227-1233`, strict optimality)**: when $\gamma > 0$
and $\sin(t(\theta - \theta')/2) \ne 0$, every pure state with $p \ne 1/2$ yields strictly smaller
quantum hockey-stick divergence than $|+_\phi\rangle$ ($p = 1/2$). -/
theorem least_private_single_qubit_pure_strict {γ : ℝ} (hγ : 0 < γ) {t θ θ' : ℝ}
    (hsin : Real.sin (t * (θ - θ') / 2) ≠ 0) (φ : ℝ)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp_ne : p ≠ 1 / 2) :
    Matrix.hockeyStickDiv γ
        (singleQubitZEvolution t θ * rankOneFinTwo (singleQubitPureAnsatz p φ) *
          (singleQubitZEvolution t θ)ᴴ)
        (singleQubitZEvolution t θ' * rankOneFinTwo (singleQubitPureAnsatz p φ) *
          (singleQubitZEvolution t θ')ᴴ) <
      Matrix.hockeyStickDiv γ
        (singleQubitZEvolution t θ * rankOneFinTwo (singleQubitPureAnsatz (1 / 2) φ) *
          (singleQubitZEvolution t θ)ᴴ)
        (singleQubitZEvolution t θ' * rankOneFinTwo (singleQubitPureAnsatz (1 / 2) φ) *
          (singleQubitZEvolution t θ')ᴴ) := by
  have hp_half : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [hockeyStickDiv_singleQubitZEvolution_pure hγ.le t θ θ' (norm_sq_singleQubitPureAnsatz hp φ),
    hockeyStickDiv_singleQubitZEvolution_pure hγ.le t θ θ'
      (norm_sq_singleQubitPureAnsatz hp_half φ),
    show ‖singleQubitPureAnsatz p φ 0‖ ^ 2 = p by simp [singleQubitPureAnsatz, Real.sq_sqrt hp.1],
    show ‖singleQubitPureAnsatz (1 / 2) φ 0‖ ^ 2 = 1 / 2 by simp [singleQubitPureAnsatz]]
  exact pureStateHockeyStickFormula_strictAnti hγ
    (pureStateOverlapSq_half_lt hp_ne hsin) (pureStateOverlapSq_le_one hp (t * (θ - θ')))

/-- **Corollary 1 (`main.tex:1269-1271`)**: no mixed single-qubit input state
$\rho_0 = \sum_{i \in s} w_i |\psi_i\rangle\langle\psi_i|$ yields a larger quantum hockey-stick
divergence under $U_\theta$ versus $U_{\theta'}$ than the uniform pure states $|+_\phi\rangle$. -/
theorem mixed_single_qubit_hockeyStickDiv_le {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    {ψ : ι → Fin 2 → ℂ} (hψ : ∀ i ∈ s, ‖ψ i 0‖ ^ 2 + ‖ψ i 1‖ ^ 2 = 1)
    {γ : ℝ} (hγ : 0 ≤ γ) (t θ θ' : ℝ) :
    let ρ₀ := ∑ i ∈ s, w i • rankOneFinTwo (ψ i)
    Matrix.hockeyStickDiv γ
        (singleQubitZEvolution t θ * ρ₀ * (singleQubitZEvolution t θ)ᴴ)
        (singleQubitZEvolution t θ' * ρ₀ * (singleQubitZEvolution t θ')ᴴ) ≤
      pureStateHockeyStickFormula γ (pureStateOverlapSq (1 / 2) (t * (θ - θ'))) := by
  intro ρ₀
  have hconj (ϑ : ℝ) :
      singleQubitZEvolution t ϑ * ρ₀ * (singleQubitZEvolution t ϑ)ᴴ =
        ∑ i ∈ s, w i •
          (singleQubitZEvolution t ϑ * rankOneFinTwo (ψ i) * (singleQubitZEvolution t ϑ)ᴴ) := by
    simp only [ρ₀, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hherm (ϑ : ℝ) (i : ι) :
      (singleQubitZEvolution t ϑ * rankOneFinTwo (ψ i) *
        (singleQubitZEvolution t ϑ)ᴴ).IsHermitian := by
    rw [singleQubitZEvolution_conj_rankOneFinTwo]; exact isHermitian_rankOneFinTwo _
  rw [hconj θ, hconj θ']
  calc Matrix.hockeyStickDiv γ
        (∑ i ∈ s, w i •
          (singleQubitZEvolution t θ * rankOneFinTwo (ψ i) * (singleQubitZEvolution t θ)ᴴ))
        (∑ i ∈ s, w i •
          (singleQubitZEvolution t θ' * rankOneFinTwo (ψ i) * (singleQubitZEvolution t θ')ᴴ))
    _ ≤ ∑ i ∈ s, w i * Matrix.hockeyStickDiv γ
          (singleQubitZEvolution t θ * rankOneFinTwo (ψ i) * (singleQubitZEvolution t θ)ᴴ)
          (singleQubitZEvolution t θ' * rankOneFinTwo (ψ i) * (singleQubitZEvolution t θ')ᴴ) :=
        Matrix.hockeyStickDiv_convex_sum s hw γ (fun i _ ↦ hherm θ i) (fun i _ ↦ hherm θ' i)
    _ ≤ ∑ i ∈ s, w i *
          pureStateHockeyStickFormula γ (pureStateOverlapSq (1 / 2) (t * (θ - θ'))) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [hockeyStickDiv_singleQubitZEvolution_pure hγ t θ θ' (hψ i hi)]
        exact mul_le_mul_of_nonneg_left
          (pureStateHockeyStickFormula_anti hγ
            (pureStateOverlapSq_half_le (‖ψ i 0‖ ^ 2) (t * (θ - θ'))))
          (hw i hi)
    _ = pureStateHockeyStickFormula γ (pureStateOverlapSq (1 / 2) (t * (θ - θ'))) := by
        rw [← Finset.sum_mul, hw_sum, one_mul]

end SingleQubitLeakiness

/-! ### Appendix A: Bipartite Honest–Adversary States and Optimal Sensing States -/

section AdversaryAndOptimalStates

/-- Adversary-register branch $|a\rangle_A$ conditioned on honest qubit `0` being $|0\rangle$. -/
noncomputable def honestZeroBranch {n : ℕ} (Ψ₀ : QuantumInformation.QubitSpace (n + 1)) :
    QuantumInformation.QubitSpace n :=
  WithLp.toLp 2 (fun y : Fin n → Bool ↦ Ψ₀.ofLp (Fin.cons false y))

/-- Adversary-register branch $|b\rangle_A$ conditioned on honest qubit `0` being $|1\rangle$. -/
noncomputable def honestOneBranch {n : ℕ} (Ψ₀ : QuantumInformation.QubitSpace (n + 1)) :
    QuantumInformation.QubitSpace n :=
  WithLp.toLp 2 (fun y : Fin n → Bool ↦ Ψ₀.ofLp (Fin.cons true y))

/-- Bipartite state $|0\rangle_H \otimes |a\rangle_A + |1\rangle_H \otimes |b\rangle_A$ on
`QubitSpace (n + 1)` with honest qubit `0` and $n$-qubit adversarial register. -/
noncomputable def bipartiteHonestAdversaryState {n : ℕ}
    (a b : QuantumInformation.QubitSpace n) : QuantumInformation.QubitSpace (n + 1) :=
  WithLp.toLp 2 (fun x : Fin (n + 1) → Bool ↦
    if x 0 then b.ofLp (Fin.tail x) else a.ofLp (Fin.tail x))

@[simp]
lemma honestZeroBranch_bipartiteHonestAdversaryState {n : ℕ}
    (a b : QuantumInformation.QubitSpace n) :
    honestZeroBranch (bipartiteHonestAdversaryState a b) = a := by
  ext y; simp [honestZeroBranch, bipartiteHonestAdversaryState]

@[simp]
lemma honestOneBranch_bipartiteHonestAdversaryState {n : ℕ}
    (a b : QuantumInformation.QubitSpace n) :
    honestOneBranch (bipartiteHonestAdversaryState a b) = b := by
  ext y; simp [honestOneBranch, bipartiteHonestAdversaryState]

private def finConsBoolEquiv (n : ℕ) : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := by ext <;> simp
  right_inv x := Fin.cons_self_tail x

/-- Branch norm-squared conservation $\langle a | a \rangle + \langle b | b \rangle = \|\Psi_0\|^2$
(`main.tex:1310`). -/
lemma norm_sq_honestBranches_add {n : ℕ} (Ψ₀ : QuantumInformation.QubitSpace (n + 1)) :
    ‖honestZeroBranch Ψ₀‖ ^ 2 + ‖honestOneBranch Ψ₀‖ ^ 2 = ‖Ψ₀‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, honestZeroBranch, honestOneBranch]
  rw [← Equiv.sum_comp (finConsBoolEquiv n), Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

private lemma sensingUnitary_honestOnly_apply {n : ℕ} (t θ : ℝ)
    (Ψ₀ : QuantumInformation.QubitSpace (n + 1)) (x : Fin (n + 1) → Bool) :
    (sensingUnitary t (Function.update (0 : Fin (n + 1) → ℝ) 0 θ) Ψ₀).ofLp x =
      Complex.exp (-Complex.I * (t : ℂ) *
        (((θ / 2) * QuantumInformation.bitSpin (x 0) : ℝ) : ℂ)) * Ψ₀.ofLp x := by
  rw [sensingUnitary_apply]; congr 3; rw [Fin.sum_univ_succ]; simp

/-- Post-evolution overlap
$\langle \Psi_\theta | \Psi_{\theta'} \rangle = p_0 e^{i\delta_\theta / 2} +
p_1 e^{-i\delta_\theta / 2}$ under $(U_\theta \otimes I_A)|\Psi_0\rangle$ (`main.tex:1318`). -/
theorem inner_evolvedBipartite_eq {n : ℕ} (t θ θ' : ℝ)
    (Ψ₀ : QuantumInformation.QubitSpace (n + 1)) :
    ⟪sensingUnitary t (Function.update (0 : Fin (n + 1) → ℝ) 0 θ) Ψ₀,
      sensingUnitary t (Function.update (0 : Fin (n + 1) → ℝ) 0 θ') Ψ₀⟫_ℂ =
      ((‖honestZeroBranch Ψ₀‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((t * (θ - θ') : ℝ) : ℂ) / 2) +
        ((‖honestOneBranch Ψ₀‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((t * (θ - θ') : ℝ) : ℂ) / 2) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, sensingUnitary_honestOnly_apply]
  rw [← Equiv.sum_comp (finConsBoolEquiv n), Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  simp only [finConsBoolEquiv, Equiv.coe_fn_mk, Fin.cons_zero, QuantumInformation.bitSpin_false,
    QuantumInformation.bitSpin_true, mul_one, mul_neg]
  have hph0 :
      Complex.exp (-Complex.I * (t : ℂ) * ((θ' / 2 : ℝ) : ℂ)) *
        starRingEnd ℂ (Complex.exp (-Complex.I * (t : ℂ) * ((θ / 2 : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((t * (θ - θ') : ℝ) : ℂ) / 2) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
  have hph1 :
      Complex.exp (-Complex.I * (t : ℂ) * ((-(θ' / 2) : ℝ) : ℂ)) *
        starRingEnd ℂ (Complex.exp (-Complex.I * (t : ℂ) * ((-(θ / 2) : ℝ) : ℂ))) =
      Complex.exp (-Complex.I * ((t * (θ - θ') : ℝ) : ℂ) / 2) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
  have ht0 (y : Fin n → Bool) :
      Complex.exp (-Complex.I * (t : ℂ) * ((θ' / 2 : ℝ) : ℂ)) * Ψ₀.ofLp (Fin.cons false y) *
        starRingEnd ℂ
          (Complex.exp (-Complex.I * (t : ℂ) * ((θ / 2 : ℝ) : ℂ)) * Ψ₀.ofLp (Fin.cons false y)) =
      ((‖Ψ₀.ofLp (Fin.cons false y)‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((t * (θ - θ') : ℝ) : ℂ) / 2) := by
    rw [map_mul, ← hph0, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; ring
  have ht1 (y : Fin n → Bool) :
      Complex.exp (-Complex.I * (t : ℂ) * ((-(θ' / 2) : ℝ) : ℂ)) * Ψ₀.ofLp (Fin.cons true y) *
        starRingEnd ℂ
          (Complex.exp (-Complex.I * (t : ℂ) * ((-(θ / 2) : ℝ) : ℂ)) *
            Ψ₀.ofLp (Fin.cons true y)) =
      ((‖Ψ₀.ofLp (Fin.cons true y)‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((t * (θ - θ') : ℝ) : ℂ) / 2) := by
    rw [map_mul, ← hph1, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; ring
  simp_rw [ht0, ht1, ← Finset.sum_mul, EuclideanSpace.norm_sq_eq, honestZeroBranch, honestOneBranch]
  push_cast; rfl

/-- Squared post-evolution overlap
$|\langle \Psi_\theta | \Psi_{\theta'} \rangle|^2 = 1 - 4 p_0 p_1 \sin^2(\delta_\theta / 2)$
for any normalized bipartite state $\Psi_0 \in \mathrm{QubitSpace}(n + 1)$ (`main.tex:1322`). -/
theorem norm_sq_inner_evolvedBipartite_eq {n : ℕ} (t θ θ' : ℝ)
    {Ψ₀ : QuantumInformation.QubitSpace (n + 1)} (hΨ₀ : QuantumInformation.IsNormalizedState Ψ₀) :
    ‖⟪sensingUnitary t (Function.update (0 : Fin (n + 1) → ℝ) 0 θ) Ψ₀,
        sensingUnitary t (Function.update (0 : Fin (n + 1) → ℝ) 0 θ') Ψ₀⟫_ℂ‖ ^ 2 =
      pureStateOverlapSq (‖honestZeroBranch Ψ₀‖ ^ 2) (t * (θ - θ')) := by
  rw [inner_evolvedBipartite_eq, ← Complex.normSq_eq_norm_sq]
  have hp₁ : ‖honestOneBranch Ψ₀‖ ^ 2 = 1 - ‖honestZeroBranch Ψ₀‖ ^ 2 := by
    have hsum := norm_sq_honestBranches_add Ψ₀
    rw [hΨ₀.norm_sq_eq_one] at hsum; linarith
  rw [hp₁, normSq_balanced_phase_sum]

/-- Pure-state rank-1 density matrix $|\Psi\rangle\langle\Psi| = \mathrm{vecMulVec}\,\Psi\,
\overline{\Psi}$ associated with $\Psi \in \mathrm{QubitSpace}\,m$ (`main.tex:1296`). -/
def pureStateDensityMatrix {m : ℕ} (Ψ : QuantumInformation.QubitSpace m) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  Matrix.vecMulVec Ψ.ofLp (star Ψ.ofLp)

/-- For any normalized $m$-qubit state $\Psi$, `pureStateDensityMatrix Ψ` is a density matrix. -/
theorem isDensityMatrix_pureStateDensityMatrix {m : ℕ}
    {Ψ : QuantumInformation.QubitSpace m} (hΨ : QuantumInformation.IsNormalizedState Ψ) :
    (pureStateDensityMatrix Ψ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.posSemidef_vecMulVec_self_star Ψ.ofLp, ?_⟩
  have hnorm : ∑ x : Fin m → Bool, ‖Ψ.ofLp x‖ ^ 2 = 1 := by
    simpa [EuclideanSpace.norm_sq_eq] using hΨ.norm_sq_eq_one
  simp only [pureStateDensityMatrix, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_sum, hnorm, Complex.ofReal_one]

/-- Exact quantum hockey-stick divergence between two normalized $m$-qubit pure states
`pureStateDensityMatrix Ψ` and `pureStateDensityMatrix Φ` via `hockeyStickDiv_vecMulVec_star`
(`main.tex:1254,1296`). -/
theorem hockeyStickDiv_pureStateDensityMatrix {m : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    {Ψ Φ : QuantumInformation.QubitSpace m}
    (hΨ : QuantumInformation.IsNormalizedState Ψ)
    (hΦ : QuantumInformation.IsNormalizedState Φ) :
    Matrix.hockeyStickDiv γ (pureStateDensityMatrix Ψ) (pureStateDensityMatrix Φ) =
      pureStateHockeyStickFormula γ (‖⟪Ψ, Φ⟫_ℂ‖ ^ 2) := by
  have hΨ1 : ∑ x : Fin m → Bool, ‖Ψ.ofLp x‖ ^ 2 = 1 := by
    simpa [EuclideanSpace.norm_sq_eq] using hΨ.norm_sq_eq_one
  have hΦ1 : ∑ x : Fin m → Bool, ‖Φ.ofLp x‖ ^ 2 = 1 := by
    simpa [EuclideanSpace.norm_sq_eq] using hΦ.norm_sq_eq_one
  rw [pureStateDensityMatrix, pureStateDensityMatrix, hockeyStickDiv_vecMulVec_star hγ hΨ1 hΦ1]
  congr 2
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-- **Lemma 2 (`main.tex:1291-1301`, non-strict bound)**: for
any normalized bipartite pure state $\Psi_0 \in \mathrm{QubitSpace}(n + 1)$, the post-evolution
rank-1 density-matrix hockey-stick divergence between $|\Psi_\theta\rangle\langle\Psi_\theta|$ and
$|\Psi_{\theta'}\rangle\langle\Psi_{\theta'}|$ under $(U_\theta \otimes I_A)$ versus
$(U_{\theta'} \otimes I_A)$ is bounded above by the balanced-branch ($p_0 = p_1 = 1/2$) value. -/
theorem least_private_adversary_state_le {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (t θ θ' : ℝ)
    {Ψ₀ : QuantumInformation.QubitSpace (n + 1)} (hΨ₀ : QuantumInformation.IsNormalizedState Ψ₀) :
    Matrix.hockeyStickDiv γ
        (pureStateDensityMatrix (sensingUnitary t (Function.update (0 : Fin (n + 1) → ℝ) 0 θ) Ψ₀))
        (pureStateDensityMatrix
          (sensingUnitary t (Function.update (0 : Fin (n + 1) → ℝ) 0 θ') Ψ₀)) ≤
      pureStateHockeyStickFormula γ (pureStateOverlapSq (1 / 2) (t * (θ - θ'))) := by
  rw [hockeyStickDiv_pureStateDensityMatrix hγ (isNormalizedState_sensingUnitary hΨ₀ t _)
    (isNormalizedState_sensingUnitary hΨ₀ t _), norm_sq_inner_evolvedBipartite_eq t θ θ' hΨ₀]
  exact pureStateHockeyStickFormula_anti hγ
    (pureStateOverlapSq_half_le (‖honestZeroBranch Ψ₀‖ ^ 2) (t * (θ - θ')))

/-- **Lemma 2 (`main.tex:1291-1301`, strict optimality)**: when
$\gamma > 0$ and $\sin(t(\theta - \theta')/2) \ne 0$, a normalized bipartite pure state achieves
the maximal rank-1 density-matrix hockey-stick divergence if and only if $\|a\|^2 = \|b\|^2 = 1/2$.
-/
theorem least_private_adversary_state_iff {n : ℕ} {γ : ℝ} (hγ : 0 < γ) {t θ θ' : ℝ}
    (hsin : Real.sin (t * (θ - θ') / 2) ≠ 0)
    {Ψ₀ : QuantumInformation.QubitSpace (n + 1)} (hΨ₀ : QuantumInformation.IsNormalizedState Ψ₀) :
    Matrix.hockeyStickDiv γ
          (pureStateDensityMatrix
            (sensingUnitary t (Function.update (0 : Fin (n + 1) → ℝ) 0 θ) Ψ₀))
          (pureStateDensityMatrix
            (sensingUnitary t (Function.update (0 : Fin (n + 1) → ℝ) 0 θ') Ψ₀)) =
        pureStateHockeyStickFormula γ (pureStateOverlapSq (1 / 2) (t * (θ - θ'))) ↔
      ‖honestZeroBranch Ψ₀‖ ^ 2 = 1 / 2 ∧ ‖honestOneBranch Ψ₀‖ ^ 2 = 1 / 2 := by
  have hsum := norm_sq_honestBranches_add Ψ₀
  rw [hΨ₀.norm_sq_eq_one] at hsum
  have hp0 : ‖honestZeroBranch Ψ₀‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith⟩
  rw [hockeyStickDiv_pureStateDensityMatrix hγ.le (isNormalizedState_sensingUnitary hΨ₀ t _)
    (isNormalizedState_sensingUnitary hΨ₀ t _), norm_sq_inner_evolvedBipartite_eq t θ θ' hΨ₀]
  constructor
  · intro heq
    by_cases hp_half : ‖honestZeroBranch Ψ₀‖ ^ 2 = 1 / 2
    · exact ⟨hp_half, by linarith⟩
    · exfalso
      have hlt := pureStateHockeyStickFormula_strictAnti hγ
        (pureStateOverlapSq_half_lt hp_half hsin) (pureStateOverlapSq_le_one hp0 (t * (θ - θ')))
      linarith
  · rintro ⟨hp_half, _⟩; rw [hp_half]

/-- The $(n + 1)$-qubit GHZ state `ghzState (n + 1)` achieves the maximal rank-1 density-matrix
privacy leakage in Lemma 2 (`main.tex:1337`). -/
theorem ghzState_succ_achieves_max_leakage (n : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (t θ θ' : ℝ) :
    Matrix.hockeyStickDiv γ
        (pureStateDensityMatrix
          (sensingUnitary t (Function.update (0 : Fin (n + 1) → ℝ) 0 θ) (ghzState (n + 1))))
        (pureStateDensityMatrix
          (sensingUnitary t (Function.update (0 : Fin (n + 1) → ℝ) 0 θ') (ghzState (n + 1)))) =
      pureStateHockeyStickFormula γ (pureStateOverlapSq (1 / 2) (t * (θ - θ'))) := by
  have h0 : honestZeroBranch (ghzState (n + 1)) =
      ((1 / √2 : ℝ) : ℂ) • QuantumInformation.ket (fun _ : Fin n ↦ false) := by
    ext y
    have hne_true : Fin.cons false y ≠ (fun _ : Fin (n + 1) ↦ true) := fun h ↦ by
      simpa using congrFun h 0
    by_cases hy : y = fun _ : Fin n ↦ false
    · subst hy
      have hcons0 : Fin.cons false (fun _ : Fin n ↦ false) = fun _ : Fin (n + 1) ↦ false :=
        funext (Fin.cases rfl fun _ ↦ rfl)
      have h01 : (fun _ : Fin (n + 1) ↦ false) ≠ (fun _ : Fin (n + 1) ↦ true) :=
        fun h ↦ hne_true (hcons0.trans h)
      simp [honestZeroBranch, ghzState_def, hcons0, h01]
    · have hne : Fin.cons false y ≠ (fun _ : Fin (n + 1) ↦ false) := fun heq ↦
        hy (funext fun i ↦ by simpa using congrFun heq i.succ)
      simp [honestZeroBranch, ghzState_def, hne, hne_true, hy]
  have hnorm0 : ‖honestZeroBranch (ghzState (n + 1))‖ ^ 2 = 1 / 2 := by
    rw [h0, norm_smul, QuantumInformation.norm_ket, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hghz := isNormalizedState_ghzState (Nat.succ_pos n)
  rw [hockeyStickDiv_pureStateDensityMatrix hγ (isNormalizedState_sensingUnitary hghz t _)
    (isNormalizedState_sensingUnitary hghz t _), norm_sq_inner_evolvedBipartite_eq t θ θ' hghz,
    hnorm0]

/-- Every product state $|+_\phi\rangle_H \otimes |\chi\rangle_A$ with normalized $|\chi\rangle_A$
also achieves the exact same maximal rank-1 density-matrix privacy leakage (`main.tex:1341`). -/
theorem productState_achieves_max_leakage {n : ℕ} (φ : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (t θ θ' : ℝ)
    {χ : QuantumInformation.QubitSpace n} (hχ : QuantumInformation.IsNormalizedState χ) :
    let Ψ₀ := bipartiteHonestAdversaryState
      (((1 / √2 : ℝ) : ℂ) • χ)
      ((((1 / √2 : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) • χ)
    Matrix.hockeyStickDiv γ
        (pureStateDensityMatrix (sensingUnitary t (Function.update (0 : Fin (n + 1) → ℝ) 0 θ) Ψ₀))
        (pureStateDensityMatrix
          (sensingUnitary t (Function.update (0 : Fin (n + 1) → ℝ) 0 θ') Ψ₀)) =
      pureStateHockeyStickFormula γ (pureStateOverlapSq (1 / 2) (t * (θ - θ'))) := by
  intro Ψ₀
  have hnorm0 : ‖honestZeroBranch Ψ₀‖ ^ 2 = 1 / 2 := by
    rw [honestZeroBranch_bipartiteHonestAdversaryState, norm_smul, hχ.norm_eq_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hexp : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hnorm1 : ‖honestOneBranch Ψ₀‖ ^ 2 = 1 / 2 := by
    rw [honestOneBranch_bipartiteHonestAdversaryState, norm_smul, hχ.norm_eq_one, mul_one,
      norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
      Real.sq_sqrt (by norm_num)]
  have hΨ₀ : QuantumInformation.IsNormalizedState Ψ₀ := by
    rw [QuantumInformation.isNormalizedState_iff]
    have hsum := norm_sq_honestBranches_add Ψ₀
    rw [hnorm0, hnorm1] at hsum
    nlinarith [norm_nonneg Ψ₀]
  rw [hockeyStickDiv_pureStateDensityMatrix hγ (isNormalizedState_sensingUnitary hΨ₀ t _)
    (isNormalizedState_sensingUnitary hΨ₀ t _), norm_sq_inner_evolvedBipartite_eq t θ θ' hΨ₀,
    hnorm0]

/-- Generator $G = \frac{1}{2} \sum_{i=1}^n \sigma_i^z$ associated with the network average
function $q(\boldsymbol{\theta}) = \frac{1}{n}\sum_{i=1}^n \theta_i$ (`main.tex:1363`). -/
noncomputable def avgSensingGenerator (n : ℕ) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n :=
  ((1 / 2 : ℝ) : ℂ) • ∑ i : Fin n, QuantumInformation.pauliZOp i

/-- Quantum Fisher information $F_Q = 4 t^2 \mathrm{Var}_{\psi_0}[G]$ for estimating $q$ under
evolution $e^{-i t q G}$ (`main.tex:1378`). -/
noncomputable def quantumFisherInfo (n : ℕ) (t : ℝ)
    (ψ : QuantumInformation.QubitSpace n) : ℝ :=
  4 * t ^ 2 * QuantumInformation.variance (avgSensingGenerator n) ψ

private noncomputable def avgGeneratorEigenvalue {n : ℕ} (x : Fin n → Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, QuantumInformation.bitSpin (x i)

private lemma avgSensingGenerator_eq_diagBasisOp (n : ℕ) :
    avgSensingGenerator n = QuantumInformation.diagBasisOp avgGeneratorEigenvalue := by
  ext ψ x; simp [avgSensingGenerator, avgGeneratorEigenvalue, Finset.sum_mul, mul_assoc]

private lemma avgGeneratorEigenvalue_sq_le {n : ℕ} (x : Fin n → Bool) :
    avgGeneratorEigenvalue x ^ 2 ≤ (n : ℝ) ^ 2 / 4 := by
  have habs : |avgGeneratorEigenvalue x| ≤ (n : ℝ) / 2 := by
    rw [avgGeneratorEigenvalue, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |∑ i : Fin n, QuantumInformation.bitSpin (x i)|
      _ ≤ (1 / 2 : ℝ) * ∑ i : Fin n, |QuantumInformation.bitSpin (x i)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
      _ = (n : ℝ) / 2 := by simp; ring
  have hsq : |avgGeneratorEigenvalue x| ^ 2 ≤ ((n : ℝ) / 2) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs] at hsq; linarith

private lemma avgGeneratorEigenvalue_eq_half_nat_iff {n : ℕ} (x : Fin n → Bool) :
    avgGeneratorEigenvalue x = (n : ℝ) / 2 ↔ x = fun _ ↦ false := by
  constructor
  · intro h
    have hsum : ∑ i : Fin n, QuantumInformation.bitSpin (x i) = (n : ℝ) := by
      dsimp [avgGeneratorEigenvalue] at h; linarith
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)), QuantumInformation.bitSpin (x i) ≤ 1 := by
      intro i _; cases x i <;> simp
    have hall := (Finset.sum_eq_sum_iff_of_le hle).mp (by simpa using hsum)
    funext i
    have hi := hall i (Finset.mem_univ i)
    cases hxi : x i <;> simp [hxi] at hi ⊢; norm_num at hi
  · rintro rfl; simp [avgGeneratorEigenvalue]; ring

private lemma avgGeneratorEigenvalue_eq_neg_half_nat_iff {n : ℕ} (x : Fin n → Bool) :
    avgGeneratorEigenvalue x = -((n : ℝ) / 2) ↔ x = fun _ ↦ true := by
  constructor
  · intro h
    have hsum : ∑ i : Fin n, (-QuantumInformation.bitSpin (x i)) = (n : ℝ) := by
      dsimp [avgGeneratorEigenvalue] at h; rw [Finset.sum_neg_distrib]; linarith
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)), -QuantumInformation.bitSpin (x i) ≤ 1 := by
      intro i _; cases x i <;> simp
    have hall := (Finset.sum_eq_sum_iff_of_le hle).mp (by simpa using hsum)
    funext i
    have hi := hall i (Finset.mem_univ i)
    cases hxi : x i <;> simp [hxi] at hi ⊢; norm_num at hi
  · rintro rfl; simp [avgGeneratorEigenvalue]; ring

private lemma avgGeneratorEigenvalue_sq_lt_of_ne {n : ℕ} {x : Fin n → Bool}
    (h0 : x ≠ fun _ ↦ false) (h1 : x ≠ fun _ ↦ true) :
    avgGeneratorEigenvalue x ^ 2 < (n : ℝ) ^ 2 / 4 := by
  refine lt_of_le_of_ne (avgGeneratorEigenvalue_sq_le x) fun heq ↦ ?_
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show avgGeneratorEigenvalue x ^ 2 = ((n : ℝ) / 2) ^ 2 by
    linarith) with hpos | hneg
  · exact h0 ((avgGeneratorEigenvalue_eq_half_nat_iff x).mp hpos)
  · exact h1 ((avgGeneratorEigenvalue_eq_neg_half_nat_iff x).mp hneg)

private lemma variance_avgSensingGenerator_eq_sum {n : ℕ}
    {ψ : QuantumInformation.QubitSpace n} (hψ : QuantumInformation.IsNormalizedState ψ) :
    QuantumInformation.variance (avgSensingGenerator n) ψ =
      (∑ x : Fin n → Bool, avgGeneratorEigenvalue x ^ 2 * ‖ψ.ofLp x‖ ^ 2) -
        (∑ x : Fin n → Bool, avgGeneratorEigenvalue x * ‖ψ.ofLp x‖ ^ 2) ^ 2 := by
  rw [avgSensingGenerator_eq_diagBasisOp,
    hψ.variance_eq_expectationValue_comp_self_sub_sq (QuantumInformation.isSymmetric_diagBasisOp _),
    QuantumInformation.diagBasisOp_comp]
  have hexp (f : (Fin n → Bool) → ℝ) :
      QuantumInformation.expectationValue (QuantumInformation.diagBasisOp f) ψ =
        ∑ x : Fin n → Bool, f x * ‖ψ.ofLp x‖ ^ 2 := by
    simp only [QuantumInformation.expectationValue_apply, PiLp.inner_apply,
      QuantumInformation.diagBasisOp_apply, RCLike.inner_apply, Complex.re_sum,
      ← Complex.normSq_eq_norm_sq]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hexp, hexp]; simp only [Pi.mul_apply, sq]

/-- **Generator variance bound (`main.tex:1382`)**: for every normalized $n$-qubit state $\psi$,
$\mathrm{Var}_\psi(G) \le n^2 / 4$. -/
theorem variance_avgSensingGenerator_le {n : ℕ}
    {ψ : QuantumInformation.QubitSpace n} (hψ : QuantumInformation.IsNormalizedState ψ) :
    QuantumInformation.variance (avgSensingGenerator n) ψ ≤ (n : ℝ) ^ 2 / 4 := by
  rw [variance_avgSensingGenerator_eq_sum hψ]
  have hnorm : ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 = 1 := by
    simpa [EuclideanSpace.norm_sq_eq] using hψ.norm_sq_eq_one
  have hbound : ∑ x : Fin n → Bool, avgGeneratorEigenvalue x ^ 2 * ‖ψ.ofLp x‖ ^ 2 ≤
      (n : ℝ) ^ 2 / 4 := by
    calc ∑ x : Fin n → Bool, avgGeneratorEigenvalue x ^ 2 * ‖ψ.ofLp x‖ ^ 2
      _ ≤ ∑ x : Fin n → Bool, ((n : ℝ) ^ 2 / 4) * ‖ψ.ofLp x‖ ^ 2 :=
          Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_right (avgGeneratorEigenvalue_sq_le x) (sq_nonneg _)
      _ = (n : ℝ) ^ 2 / 4 := by rw [← Finset.mul_sum, hnorm, mul_one]
  linarith [sq_nonneg (∑ x : Fin n → Bool, avgGeneratorEigenvalue x * ‖ψ.ofLp x‖ ^ 2)]

/-- **Lemma 3 (`main.tex:1353-1394`)**: for $n > 0$, a
normalized $n$-qubit state $\psi$ saturates $\mathrm{Var}_\psi(G) = n^2 / 4$ (and hence maximizes
the quantum Fisher information at $F_Q = n^2 t^2$) if and only if $\psi$ is an equal-weight
superposition of $|0\rangle^{\otimes n}$ and $|1\rangle^{\otimes n}$. -/
theorem optimal_sensing_states_iff {n : ℕ} (hn : 0 < n)
    {ψ : QuantumInformation.QubitSpace n} (hψ : QuantumInformation.IsNormalizedState ψ) :
    QuantumInformation.variance (avgSensingGenerator n) ψ = (n : ℝ) ^ 2 / 4 ↔
      (‖ψ.ofLp (fun _ ↦ false)‖ ^ 2 = 1 / 2 ∧
        ‖ψ.ofLp (fun _ ↦ true)‖ ^ 2 = 1 / 2 ∧
        ∀ x : Fin n → Bool, x ≠ (fun _ ↦ false) → x ≠ (fun _ ↦ true) → ψ.ofLp x = 0) := by
  have hne : (fun _ : Fin n ↦ false) ≠ (fun _ : Fin n ↦ true) := fun h ↦ by
    have h0 := congrFun h ⟨0, hn⟩; simp at h0
  have hnorm : ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 = 1 := by
    simpa [EuclideanSpace.norm_sq_eq] using hψ.norm_sq_eq_one
  have hcollapse_of (hsupp : ∀ x : Fin n → Bool, x ≠ (fun _ ↦ false) → x ≠ (fun _ ↦ true) →
      ψ.ofLp x = 0) (f : (Fin n → Bool) → ℝ) :
      ∑ x : Fin n → Bool, f x * ‖ψ.ofLp x‖ ^ 2 =
        f (fun _ ↦ false) * ‖ψ.ofLp (fun _ ↦ false)‖ ^ 2 +
          f (fun _ ↦ true) * ‖ψ.ofLp (fun _ ↦ true)‖ ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin n ↦ false)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩), ← add_assoc]
    have hrest : ∑ x ∈ (Finset.univ.erase (fun _ ↦ false)).erase (fun _ ↦ true),
        f x * ‖ψ.ofLp x‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      simp [hsupp x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        (Finset.mem_erase.mp hx).1]
    rw [hrest, add_zero]
  constructor
  · intro hvar
    rw [variance_avgSensingGenerator_eq_sum hψ] at hvar
    have hbound : ∑ x : Fin n → Bool, avgGeneratorEigenvalue x ^ 2 * ‖ψ.ofLp x‖ ^ 2 ≤
        (n : ℝ) ^ 2 / 4 := by
      calc ∑ x : Fin n → Bool, avgGeneratorEigenvalue x ^ 2 * ‖ψ.ofLp x‖ ^ 2
        _ ≤ ∑ x : Fin n → Bool, ((n : ℝ) ^ 2 / 4) * ‖ψ.ofLp x‖ ^ 2 :=
            Finset.sum_le_sum fun x _ ↦
              mul_le_mul_of_nonneg_right (avgGeneratorEigenvalue_sq_le x) (sq_nonneg _)
        _ = (n : ℝ) ^ 2 / 4 := by rw [← Finset.mul_sum, hnorm, mul_one]
    have hmean0 : ∑ x : Fin n → Bool, avgGeneratorEigenvalue x * ‖ψ.ofLp x‖ ^ 2 = 0 := by
      have hsq0 : (∑ x : Fin n → Bool, avgGeneratorEigenvalue x * ‖ψ.ofLp x‖ ^ 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (∑ x : Fin n → Bool, avgGeneratorEigenvalue x * ‖ψ.ofLp x‖ ^ 2)]
      exact sq_eq_zero_iff.mp hsq0
    have hgap0 : ∑ x : Fin n → Bool,
        ((n : ℝ) ^ 2 / 4 - avgGeneratorEigenvalue x ^ 2) * ‖ψ.ofLp x‖ ^ 2 = 0 := by
      have hexp : ∑ x : Fin n → Bool,
          ((n : ℝ) ^ 2 / 4 - avgGeneratorEigenvalue x ^ 2) * ‖ψ.ofLp x‖ ^ 2 =
          ((n : ℝ) ^ 2 / 4) * (∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2) -
            ∑ x : Fin n → Bool, avgGeneratorEigenvalue x ^ 2 * ‖ψ.ofLp x‖ ^ 2 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hexp, hnorm, mul_one]
      linarith [sq_nonneg (∑ x : Fin n → Bool, avgGeneratorEigenvalue x * ‖ψ.ofLp x‖ ^ 2)]
    have hsupp : ∀ x : Fin n → Bool, x ≠ (fun _ ↦ false) → x ≠ (fun _ ↦ true) → ψ.ofLp x = 0 := by
      intro x hx0 hx1
      have hmem := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦
        mul_nonneg (sub_nonneg.mpr (avgGeneratorEigenvalue_sq_le y)) (sq_nonneg _))).mp
        hgap0 x (Finset.mem_univ x)
      rcases mul_eq_zero.mp hmem with hdiff0 | hamp0
      · exfalso; linarith [avgGeneratorEigenvalue_sq_lt_of_ne hx0 hx1]
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hamp0)
    have hsum2 : ‖ψ.ofLp (fun _ ↦ false)‖ ^ 2 + ‖ψ.ofLp (fun _ ↦ true)‖ ^ 2 = 1 := by
      simpa [hnorm] using (hcollapse_of hsupp (fun _ ↦ 1)).symm
    have hmean2 : ((n : ℝ) / 2) *
        (‖ψ.ofLp (fun _ ↦ false)‖ ^ 2 - ‖ψ.ofLp (fun _ ↦ true)‖ ^ 2) = 0 := by
      have hc := hcollapse_of hsupp avgGeneratorEigenvalue
      rw [(avgGeneratorEigenvalue_eq_half_nat_iff _).mpr rfl,
        (avgGeneratorEigenvalue_eq_neg_half_nat_iff _).mpr rfl] at hc
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) / 2 := half_pos (Nat.cast_pos.mpr hn)
    have heq_amp : ‖ψ.ofLp (fun _ ↦ false)‖ ^ 2 = ‖ψ.ofLp (fun _ ↦ true)‖ ^ 2 := by
      rcases mul_eq_zero.mp hmean2 with h0 | hdiff <;> linarith
    exact ⟨by linarith, by linarith, hsupp⟩
  · rintro ⟨hp0, hp1, hsupp⟩
    rw [variance_avgSensingGenerator_eq_sum hψ,
      hcollapse_of hsupp (fun x ↦ avgGeneratorEigenvalue x ^ 2),
      hcollapse_of hsupp avgGeneratorEigenvalue,
      (avgGeneratorEigenvalue_eq_half_nat_iff _).mpr rfl,
      (avgGeneratorEigenvalue_eq_neg_half_nat_iff _).mpr rfl, hp0, hp1]
    ring

/-- The $n$-qubit GHZ state `ghzState n` ($n > 0$) attains the Heisenberg-optimal quantum
Fisher information $F_Q = n^2 t^2$ (`main.tex:1394`). -/
theorem quantumFisherInfo_ghzState {n : ℕ} (hn : 0 < n) (t : ℝ) :
    quantumFisherInfo n t (ghzState n) = (n : ℝ) ^ 2 * t ^ 2 := by
  have hne : (fun _ : Fin n ↦ false) ≠ (fun _ : Fin n ↦ true) := fun h ↦ by
    have h0 := congrFun h ⟨0, hn⟩; simp at h0
  have hvar : QuantumInformation.variance (avgSensingGenerator n) (ghzState n) =
      (n : ℝ) ^ 2 / 4 := by
    refine (optimal_sensing_states_iff hn (isNormalizedState_ghzState hn)).mpr ⟨?_, ?_, ?_⟩
    · simp [ghzState_def, hne, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    · simp [ghzState_def, hne.symm, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    · intro x hx0 hx1; simp [ghzState_def, hx0, hx1]
  rw [quantumFisherInfo, hvar]; ring

end AdversaryAndOptimalStates

/-! ### Appendix B.1: Quantum Hockey-Stick Privacy Analysis for $K = 1, \nu = 1$ -/

section HockeyStickPrivacyK1

/-- Conditional state on $\mathrm{span}\{|0\rangle^{\otimes(n-1)}, |1\rangle^{\otimes(n-1)}\}$ for
honest parameter $\theta$ and sampled noise $\eta$ (Appendix B.1,
`main.tex:1433`). -/
noncomputable def conditionalAdversaryState2D (t θ η : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = j then (1 / 2 : ℂ)
    else if i = 0 then (1 / 2 : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * ((θ + η : ℝ) : ℂ))
    else (1 / 2 : ℂ) * Complex.exp (Complex.I * (t : ℂ) * ((θ + η : ℝ) : ℂ))

/-- Laplace-averaged effective $2 \times 2$ state difference
$\int_{-\infty}^\infty (\sigma(\theta_1, \eta_1) - \gamma \sigma(\theta_1', \eta_1))\,
d\mathrm{Lap}(0, b)(\eta_1)$ for $K = 1, \nu = 1$ (`main.tex:1481`). -/
noncomputable def averagedTwoDimDifference (γ b t θ₁ θ₁' : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = j then (((1 - γ) / 2 : ℝ) : ℂ)
    else if i = 0 then
      (Complex.exp (-Complex.I * (t : ℂ) * (θ₁ : ℂ)) -
        (γ : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (θ₁' : ℂ))) /
        (2 * ((1 + b ^ 2 * t ^ 2 : ℝ) : ℂ))
    else
      (Complex.exp (Complex.I * (t : ℂ) * (θ₁ : ℂ)) -
        (γ : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (θ₁' : ℂ))) /
        (2 * ((1 + b ^ 2 * t ^ 2 : ℝ) : ℂ))

/-- Exact Laplace integral derivation of `averagedTwoDimDifference` via
`TauCeti.Probability.charFun_laplaceMeasure` (`main.tex:1474-1481`). -/
theorem integral_conditionalAdversaryState2D_sub_eq {b : ℝ} (hb : 0 < b)
    (γ t θ₁ θ₁' : ℝ) (i j : Fin 2) :
    (∫ η : ℝ,
        (conditionalAdversaryState2D t θ₁ η i j -
          (γ : ℂ) * conditionalAdversaryState2D t θ₁' η i j)
      ∂TauCeti.Probability.laplaceMeasure 0 b) =
      averagedTwoDimDifference γ b t θ₁ θ₁' i j := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 b) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  have hden : (1 + (b : ℂ) ^ 2 * (t : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : (1 + b ^ 2 * t ^ 2 : ℝ) ≠ 0)
  fin_cases i <;> fin_cases j
  · simp only [conditionalAdversaryState2D, averagedTwoDimDifference, Matrix.of_apply,
      ↓reduceIte, integral_const, probReal_univ, one_smul]
    push_cast; ring
  · change (∫ η : ℝ,
        (conditionalAdversaryState2D t θ₁ η 0 1 -
          (γ : ℂ) * conditionalAdversaryState2D t θ₁' η 0 1)
      ∂TauCeti.Probability.laplaceMeasure 0 b) =
      averagedTwoDimDifference γ b t θ₁ θ₁' 0 1
    have hcf := TauCeti.Probability.charFun_laplaceMeasure hb 0 (-t)
    rw [charFun_apply_real] at hcf
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, neg_sq,
      Complex.ofReal_neg] at hcf
    have hint (η : ℝ) :
        conditionalAdversaryState2D t θ₁ η 0 1 -
          (γ : ℂ) * conditionalAdversaryState2D t θ₁' η 0 1 =
        ((1 / 2 : ℂ) * (Complex.exp (-Complex.I * (t : ℂ) * (θ₁ : ℂ)) -
          (γ : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (θ₁' : ℂ)))) *
          Complex.exp (-(t : ℂ) * (η : ℂ) * Complex.I) := by
      have h01 (ϑ : ℝ) : conditionalAdversaryState2D t ϑ η 0 1 =
          (1 / 2 : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (ϑ : ℂ)) *
            Complex.exp (-(t : ℂ) * (η : ℂ) * Complex.I) := by
        simp only [conditionalAdversaryState2D, Matrix.of_apply, Fin.ext_iff, Fin.val_zero,
          Fin.val_one, zero_ne_one, ↓reduceIte, Complex.ofReal_add, mul_assoc, ← Complex.exp_add]
        congr 2; ring
      rw [h01 θ₁, h01 θ₁']; ring
    simp_rw [hint, MeasureTheory.integral_const_mul, hcf]
    simp only [averagedTwoDimDifference, Matrix.of_apply, Fin.ext_iff, Fin.val_zero,
      Fin.val_one, zero_ne_one, ↓reduceIte]
    push_cast; field_simp [hden]
  · change (∫ η : ℝ,
        (conditionalAdversaryState2D t θ₁ η 1 0 -
          (γ : ℂ) * conditionalAdversaryState2D t θ₁' η 1 0)
      ∂TauCeti.Probability.laplaceMeasure 0 b) =
      averagedTwoDimDifference γ b t θ₁ θ₁' 1 0
    have hcf := TauCeti.Probability.charFun_laplaceMeasure hb 0 t
    rw [charFun_apply_real] at hcf
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero] at hcf
    have hint (η : ℝ) :
        conditionalAdversaryState2D t θ₁ η 1 0 -
          (γ : ℂ) * conditionalAdversaryState2D t θ₁' η 1 0 =
        ((1 / 2 : ℂ) * (Complex.exp (Complex.I * (t : ℂ) * (θ₁ : ℂ)) -
          (γ : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (θ₁' : ℂ)))) *
          Complex.exp ((t : ℂ) * (η : ℂ) * Complex.I) := by
      have h10 (ϑ : ℝ) : conditionalAdversaryState2D t ϑ η 1 0 =
          (1 / 2 : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (ϑ : ℂ)) *
            Complex.exp ((t : ℂ) * (η : ℂ) * Complex.I) := by
        simp only [conditionalAdversaryState2D, Matrix.of_apply, Fin.ext_iff, Fin.val_one,
          Fin.val_zero, one_ne_zero, ↓reduceIte, Complex.ofReal_add, mul_assoc, ← Complex.exp_add]
        congr 2; ring
      rw [h10 θ₁, h10 θ₁']; ring
    simp_rw [hint, MeasureTheory.integral_const_mul, hcf]
    simp only [averagedTwoDimDifference, Matrix.of_apply, Fin.ext_iff, Fin.val_one,
      Fin.val_zero, one_ne_zero, ↓reduceIte]
    push_cast; field_simp [hden]
  · simp only [conditionalAdversaryState2D, averagedTwoDimDifference, Matrix.of_apply,
      ↓reduceIte, integral_const, probReal_univ, one_smul]
    push_cast; ring

/-- Exact spectral positive-part trace of `averagedTwoDimDifference γ b t θ₁ θ₁'` for $\gamma \ge 1$
(`main.tex:1490-1494`):
$\mathrm{Tr}[(\rho_{\theta_1}(t) - \gamma \rho_{\theta_1'}(t))_+] =
\max\bigl(0,\, \frac{1-\gamma}{2} +
\frac{\sqrt{1 + \gamma^2 - 2\gamma\cos(t(\theta_1 - \theta_1'))}}{2(1 + b^2 t^2)}\bigr)$. -/
theorem posPartTrace_averagedTwoDimDifference {γ : ℝ} (hγ : 1 ≤ γ) (b t θ₁ θ₁' : ℝ) :
    Matrix.posPartTrace (averagedTwoDimDifference γ b t θ₁ θ₁') =
      max 0 ((1 - γ) / 2 +
        √(1 + γ ^ 2 - 2 * γ * Real.cos (t * (θ₁ - θ₁'))) / (2 * (1 + b ^ 2 * t ^ 2))) := by
  let a : ℝ := (1 - γ) / 2
  let off : ℂ := (Complex.exp (-Complex.I * (t : ℂ) * (θ₁ : ℂ)) -
      (γ : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (θ₁' : ℂ))) /
    (2 * ((1 + b ^ 2 * t ^ 2 : ℝ) : ℂ))
  have hmat : averagedTwoDimDifference γ b t θ₁ θ₁' =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then if j = 0 then (a : ℂ) else off
        else if j = 0 then star off else (a : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [averagedTwoDimDifference, a, off, ← Complex.exp_conj, map_mul, map_neg,
        Complex.conj_I, Complex.conj_ofReal]
  rw [hmat]
  have hpos := Matrix.posPartTrace_fin_two a a off
  have hden_pos : 0 < 1 + b ^ 2 * t ^ 2 := by positivity
  have hnum_norm :
      ‖Complex.exp (-Complex.I * (t : ℂ) * (θ₁ : ℂ)) -
          (γ : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (θ₁' : ℂ))‖ ^ 2 =
        1 + γ ^ 2 - 2 * γ * Real.cos (t * (θ₁ - θ₁')) := by
    have he1 : -Complex.I * (t : ℂ) * (θ₁ : ℂ) = ((-t * θ₁ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have he2 : -Complex.I * (t : ℂ) * (θ₁' : ℂ) = ((-t * θ₁' : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [← Complex.normSq_eq_norm_sq, he1, he2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    have hcos_sub : Real.cos (t * (θ₁ - θ₁')) =
        Real.cos (-t * θ₁) * Real.cos (-t * θ₁') + Real.sin (-t * θ₁) * Real.sin (-t * θ₁') := by
      rw [show t * (θ₁ - θ₁') = (-t * θ₁') - (-t * θ₁) by ring, Real.cos_sub]; ring
    rw [hcos_sub]
    linear_combination
      (1 : ℝ) * Real.sin_sq_add_cos_sq (-t * θ₁) +
      (γ ^ 2) * Real.sin_sq_add_cos_sq (-t * θ₁')
  have hdisc : (a - a) ^ 2 + 4 * ‖off‖ ^ 2 =
      (1 + γ ^ 2 - 2 * γ * Real.cos (t * (θ₁ - θ₁'))) / (1 + b ^ 2 * t ^ 2) ^ 2 := by
    have hnorm_off : ‖off‖ ^ 2 =
        (1 + γ ^ 2 - 2 * γ * Real.cos (t * (θ₁ - θ₁'))) / (4 * (1 + b ^ 2 * t ^ 2) ^ 2) := by
      dsimp [off]
      rw [norm_div, div_pow, hnum_norm, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hden_pos.le]
      ring
    rw [sub_self, zero_pow (by norm_num), zero_add, hnorm_off]
    field_simp [hden_pos.ne']
  have hsqrt_disc : √((a - a) ^ 2 + 4 * ‖off‖ ^ 2) =
      √(1 + γ ^ 2 - 2 * γ * Real.cos (t * (θ₁ - θ₁'))) / (1 + b ^ 2 * t ^ 2) := by
    rw [hdisc, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hden_pos.le]
  have hneg_branch : ((a + a) - √((a - a) ^ 2 + 4 * ‖off‖ ^ 2)) / 2 ≤ 0 := by
    rw [hsqrt_disc]
    have ha_nonpos : a ≤ 0 := by dsimp [a]; linarith
    have hq_nonneg : 0 ≤ √(1 + γ ^ 2 - 2 * γ * Real.cos (t * (θ₁ - θ₁'))) / (1 + b ^ 2 * t ^ 2) :=
      div_nonneg (Real.sqrt_nonneg _) hden_pos.le
    linarith
  calc (Matrix.of fun i j : Fin 2 ↦
          if i = 0 then if j = 0 then (a : ℂ) else off
          else if j = 0 then star off else (a : ℂ)).posPartTrace
    _ = max 0 (((a + a) + √((a - a) ^ 2 + 4 * ‖off‖ ^ 2)) / 2) +
          max 0 (((a + a) - √((a - a) ^ 2 + 4 * ‖off‖ ^ 2)) / 2) := hpos
    _ = max 0 ((1 - γ) / 2 +
          √(1 + γ ^ 2 - 2 * γ * Real.cos (t * (θ₁ - θ₁'))) / (2 * (1 + b ^ 2 * t ^ 2))) := by
        rw [max_eq_left hneg_branch, add_zero, hsqrt_disc]
        congr 1; dsimp [a]; field_simp [hden_pos.ne']; ring

/-- Worst-case upper bound $\frac{2 + (1 - e^\varepsilon) b^2 t^2}{2(1 + b^2 t^2)}$ on the top
eigenvalue $\lambda_+$ in the $K = 1, \nu = 1$ analysis (`main.tex:1497`). -/
noncomputable def k1MaxPositiveEigenvalue (ε b t : ℝ) : ℝ :=
  (2 + (1 - Real.exp ε) * b ^ 2 * t ^ 2) / (2 * (1 + b ^ 2 * t ^ 2))

/-- For $\varepsilon \ge 0$, `posPartTrace (averagedTwoDimDifference (Real.exp ε) b t θ₁ θ₁')` is
bounded above by `max 0 (k1MaxPositiveEigenvalue ε b t)` (`main.tex:1494-1497`). -/
theorem posPartTrace_averagedTwoDimDifference_le {ε : ℝ} (hε : 0 ≤ ε) (b t θ₁ θ₁' : ℝ) :
    Matrix.posPartTrace (averagedTwoDimDifference (Real.exp ε) b t θ₁ θ₁') ≤
      max 0 (k1MaxPositiveEigenvalue ε b t) := by
  rw [posPartTrace_averagedTwoDimDifference (Real.one_le_exp hε)]
  refine max_le_max_left 0 ?_
  have hden_pos : 0 < 2 * (1 + b ^ 2 * t ^ 2) := by positivity
  have hsqrt : √(1 + Real.exp ε ^ 2 - 2 * Real.exp ε * Real.cos (t * (θ₁ - θ₁'))) ≤
      1 + Real.exp ε := by
    calc √(1 + Real.exp ε ^ 2 - 2 * Real.exp ε * Real.cos (t * (θ₁ - θ₁')))
      _ ≤ √((1 + Real.exp ε) ^ 2) := Real.sqrt_le_sqrt
            (by nlinarith [Real.exp_pos ε, Real.neg_one_le_cos (t * (θ₁ - θ₁'))])
      _ = 1 + Real.exp ε := Real.sqrt_sq (by linarith [Real.exp_pos ε])
  have hdiv := div_le_div_of_nonneg_right hsqrt hden_pos.le
  have hcomb : (1 - Real.exp ε) / 2 + (1 + Real.exp ε) / (2 * (1 + b ^ 2 * t ^ 2)) =
      k1MaxPositiveEigenvalue ε b t := by
    rw [k1MaxPositiveEigenvalue]; field_simp [hden_pos.ne']; ring
  linarith

/-- **Pure $\varepsilon$-DP ($\delta = 0$) threshold equivalence for $K = 1, \nu = 1$**
(`main.tex:1497-1501`): for $b > 0$, $t > 0$, and $\varepsilon > 0$,
$\lambda_+^{\max} \le 0 \iff \varepsilon \ge \ln(1 + \frac{2}{b^2 t^2})$. -/
theorem k1_pure_dp_threshold_iff {b t ε : ℝ} (hb : 0 < b) (ht : 0 < t) (_hε : 0 < ε) :
    k1MaxPositiveEigenvalue ε b t ≤ 0 ↔
      Real.log (1 + 2 / (b ^ 2 * t ^ 2)) ≤ ε := by
  have hden_pos : 0 < 2 * (1 + b ^ 2 * t ^ 2) := by positivity
  have hbt_pos : 0 < b ^ 2 * t ^ 2 := by positivity
  rw [k1MaxPositiveEigenvalue, div_le_iff₀ hden_pos, zero_mul,
    Real.log_le_iff_le_exp (by positivity)]
  constructor
  · intro h
    linarith [(div_le_iff₀ hbt_pos).mpr (by nlinarith : 2 ≤ (Real.exp ε - 1) * (b ^ 2 * t ^ 2))]
  · intro h
    have := (div_le_iff₀ hbt_pos).mp (by linarith : 2 / (b ^ 2 * t ^ 2) ≤ Real.exp ε - 1)
    nlinarith

/-- Equivalent lower bound $b \ge \frac{1}{t}\sqrt{\frac{2}{e^\varepsilon - 1}}$ on the Laplace
scale parameter $b$ for achieving $\delta = 0$ at $K = 1, \nu = 1$ (`main.tex:1505`). -/
theorem k1_pure_dp_scale_threshold_iff {b t ε : ℝ} (hb : 0 < b) (ht : 0 < t) (hε : 0 < ε) :
    k1MaxPositiveEigenvalue ε b t ≤ 0 ↔
      (1 / t) * √(2 / (Real.exp ε - 1)) ≤ b := by
  have hexp_sub : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hden_pos : 0 < 2 * (1 + b ^ 2 * t ^ 2) := by positivity
  have hte_pos : 0 < t ^ 2 * (Real.exp ε - 1) := by positivity
  have hsq_eq : ((1 / t) * √(2 / (Real.exp ε - 1))) ^ 2 = 2 / (t ^ 2 * (Real.exp ε - 1)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), one_div_pow]
    field_simp [ht.ne', hexp_sub.ne']
  rw [k1MaxPositiveEigenvalue, div_le_iff₀ hden_pos, zero_mul]
  constructor
  · intro h
    have hsq : ((1 / t) * √(2 / (Real.exp ε - 1))) ^ 2 ≤ b ^ 2 := by
      rw [hsq_eq, div_le_iff₀ hte_pos]; nlinarith
    nlinarith
  · intro h
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (1 / t) * √(2 / (Real.exp ε - 1))) h 2
    rw [hsq_eq, div_le_iff₀ hte_pos] at hsq; nlinarith

/-- **Logarithmic privacy scaling under quantum hockey-stick analysis (`main.tex:1521`)**:
when $b = c n^{-(\alpha - 1)/2}$ ($c > 0$, $n \ge 1$), achieving $\delta = 0$ at $K = 1, \nu = 1$
requires $\varepsilon \ge \ln\bigl(1 + \frac{2}{c^2 t^2} n^{\alpha - 1}\bigr) =
\Theta((\alpha - 1)\ln n)$. -/
theorem k1_logarithmic_privacy_scaling_iff {n : ℕ} (hn : 0 < n) {c t ε : ℝ}
    (hc : 0 < c) (ht : 0 < t) (hε : 0 < ε) (α : ℝ) :
    k1MaxPositiveEigenvalue ε (c * (n : ℝ) ^ (-(α - 1) / 2)) t ≤ 0 ↔
      Real.log (1 + 2 * (n : ℝ) ^ (α - 1) / (c ^ 2 * t ^ 2)) ≤ ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hb_pos : 0 < c * (n : ℝ) ^ (-(α - 1) / 2) := mul_pos hc (Real.rpow_pos_of_pos hn_pos _)
  rw [k1_pure_dp_threshold_iff hb_pos ht hε]
  have hrpow_sq : ((n : ℝ) ^ (-(α - 1) / 2)) ^ 2 = (n : ℝ) ^ (-(α - 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
  have hrpow_inv : ((n : ℝ) ^ (-(α - 1)))⁻¹ = (n : ℝ) ^ (α - 1) := by
    rw [← Real.rpow_neg hn_pos.le, neg_neg]
  have hfrac : 2 / ((c * (n : ℝ) ^ (-(α - 1) / 2)) ^ 2 * t ^ 2) =
      2 * (n : ℝ) ^ (α - 1) / (c ^ 2 * t ^ 2) := by
    calc 2 / ((c * (n : ℝ) ^ (-(α - 1) / 2)) ^ 2 * t ^ 2)
      _ = 2 * ((n : ℝ) ^ (-(α - 1)))⁻¹ / (c ^ 2 * t ^ 2) := by
          rw [mul_pow, hrpow_sq]
          field_simp [hc.ne', ht.ne', (Real.rpow_pos_of_pos hn_pos _).ne']
      _ = 2 * (n : ℝ) ^ (α - 1) / (c ^ 2 * t ^ 2) := by rw [hrpow_inv]
  rw [hfrac]

end HockeyStickPrivacyK1

/-! ### Appendix B.2 & B.3: Resampled Noise Blowup and Unentangled SQL Equivalence -/

section ResampledNoiseAndUnentangledSQL

/-- Probability density function $f(x; b) = \frac{1}{b} e^{-x/b} \mathbf{1}_{x \ge 0}$ of the
exponential distribution with scale parameter $b > 0$
(Definition 18, `main.tex:1549-1559`). -/
noncomputable def exponentialPDF (b x : ℝ) : ℝ :=
  if 0 ≤ x then (1 / b) * Real.exp (-x / b) else 0

/-- Probability density function $f(x; \alpha, b) = \frac{x^{\alpha - 1} e^{-x/b}}{b^\alpha
\Gamma(\alpha)} \mathbf{1}_{x > 0}$ of the gamma distribution with shape parameter $\alpha > 0$
and scale parameter $b > 0$ (Definition 19, `main.tex:1563-1576`). -/
noncomputable def gammaPDF (α b x : ℝ) : ℝ :=
  if 0 < x then x ^ (α - 1) * Real.exp (-x / b) / (b ^ α * Real.Gamma α) else 0

/-- `exponentialPDF b x` is nonnegative whenever $0 \le b$. -/
lemma exponentialPDF_nonneg {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : 0 ≤ exponentialPDF b x := by
  rw [exponentialPDF]; split_ifs
  · exact mul_nonneg (one_div_nonneg.mpr hb) (Real.exp_pos _).le
  · exact le_rfl

/-- `gammaPDF α b x` is nonnegative whenever $0 < \alpha$ and $0 < b$. -/
lemma gammaPDF_nonneg {α b : ℝ} (hα : 0 < α) (hb : 0 < b) (x : ℝ) : 0 ≤ gammaPDF α b x := by
  rw [gammaPDF]; split_ifs with hx
  · exact div_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le)
      (mul_nonneg (Real.rpow_nonneg hb.le _) (Real.Gamma_pos_of_pos hα).le)
  · exact le_rfl

/-- At shape $\alpha = 1$ and $x > 0$, `gammaPDF 1 b x` coincides with `exponentialPDF b x`. -/
lemma gammaPDF_one_eq (b : ℝ) {x : ℝ} (hx : 0 < x) :
    gammaPDF 1 b x = exponentialPDF b x := by
  rw [gammaPDF, exponentialPDF, ite_eq_left hx, ite_eq_left hx.le, sub_self, Real.rpow_zero,
    one_mul, Real.rpow_one, Real.Gamma_one, mul_one]
  ring

/-- For $b > 0$ and $x \ne 0$, the zero-mean Laplace density
`TauCeti.Probability.laplacePDFReal 0 b x` equals the symmetric two-sided exponential density
$\frac{1}{2} f_{\mathrm{Exp}(b)}(x) + \frac{1}{2} f_{\mathrm{Exp}(b)}(-x)$ (`main.tex:1612`). -/
lemma laplacePDFReal_zero_eq_exponentialPDF {b x : ℝ} (hb : 0 < b) (hx : x ≠ 0) :
    TauCeti.Probability.laplacePDFReal 0 b x =
      (1 / 2 : ℝ) * exponentialPDF b x + (1 / 2 : ℝ) * exponentialPDF b (-x) := by
  rw [TauCeti.Probability.laplacePDFReal_of_pos hb, sub_zero, exponentialPDF, exponentialPDF]
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [ite_eq_right (not_le.mpr hneg), ite_eq_left (neg_nonneg.mpr hneg.le), abs_of_neg hneg,
      neg_neg]
    field_simp [hb.ne']; ring
  · exact absurd rfl hx
  · rw [ite_eq_left hpos.le, ite_eq_right (not_le.mpr (neg_lt_zero.mpr hpos)), abs_of_pos hpos]
    field_simp [hb.ne']; ring

/-- Noise-averaged parity expectation $\langle P \rangle = \frac{\cos(n q t)}{(1 + b^2 t^2)^n}$
when each of the $n$ sensors resamples independent $\mathrm{Lap}(0, b)$ noise on every shot
(`main.tex:1642`). -/
noncomputable def resampledParityExpectation (n : ℕ) (b t q : ℝ) : ℝ :=
  Real.cos ((n : ℝ) * q * t) / (1 + b ^ 2 * t ^ 2) ^ n

/-- **Laplace-averaged parity expectation identity (`main.tex:1638-1642`)**: integrating the
single-shot GHZ parity expectation $\langle P \rangle(\boldsymbol{\theta} + \boldsymbol{\eta})$
against the $n$-fold i.i.d. product Laplace measure $\mathrm{Lap}(0, b)^{\otimes n}$ yields
$\frac{\cos(n q t)}{(1 + b^2 t^2)^n}$. -/
theorem integral_expectationValue_parityOp_resampledLaplace {n : ℕ} (hn : 0 < n)
    {b : ℝ} (hb : 0 < b) (t : ℝ) (θ : Fin n → ℝ) :
    (∫ η : Fin n → ℝ,
        QuantumInformation.expectationValue (parityOp n)
          (sensingUnitary t (fun i ↦ θ i + η i) (ghzState n))
      ∂Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.laplaceMeasure 0 b)) =
      resampledParityExpectation n b t (avgQuery θ) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 b) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  have hpoint (η : Fin n → ℝ) :
      QuantumInformation.expectationValue (parityOp n)
        (sensingUnitary t (fun i ↦ θ i + η i) (ghzState n)) =
      RCLike.re (Complex.exp (Complex.I * (((n : ℝ) * avgQuery θ * t : ℝ) : ℂ)) *
        ∏ i : Fin n, Complex.exp ((t : ℂ) * (η i : ℂ) * Complex.I)) := by
    rw [expectationValue_parityOp_evolvedGHZ hn t (fun i ↦ θ i + η i)]
    have harg : (n : ℝ) * t * avgQuery (fun i ↦ θ i + η i) =
        (n : ℝ) * avgQuery θ * t + ∑ i : Fin n, t * η i := by
      rw [show (n : ℝ) * t * avgQuery (fun i ↦ θ i + η i) =
          t * ((n : ℝ) * avgQuery (fun i ↦ θ i + η i)) by ring,
        natCast_mul_avgQuery, Finset.sum_add_distrib, ← natCast_mul_avgQuery, mul_add,
        Finset.mul_sum]
      ring
    have hexp_eq : Complex.exp (Complex.I * (((n : ℝ) * avgQuery θ * t : ℝ) : ℂ)) *
        ∏ i : Fin n, Complex.exp ((t : ℂ) * (η i : ℂ) * Complex.I) =
      Complex.exp (((((n : ℝ) * avgQuery θ * t + ∑ i : Fin n, t * η i : ℝ) : ℂ)) * Complex.I) := by
      rw [← Complex.exp_sum, ← Complex.exp_add]
      congr 1
      simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
        add_mul, Finset.sum_mul]
      ring
    rw [harg, hexp_eq, Complex.exp_ofReal_mul_I, RCLike.re_to_complex, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  simp_rw [hpoint]
  have hint_prod :
      Integrable (fun η : Fin n → ℝ ↦
        ∏ i : Fin n, Complex.exp ((t : ℂ) * (η i : ℂ) * Complex.I))
      (Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.laplaceMeasure 0 b)) := by
    refine Integrable.fintype_prod
      (f := fun (_ : Fin n) (x : ℝ) ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) fun _ ↦ ?_
    have hcont : Continuous fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) := by
      fun_prop
    exact MeasureTheory.Integrable.of_bound hcont.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  have hint_mul :
      Integrable (fun η : Fin n → ℝ ↦
        Complex.exp (Complex.I * (((n : ℝ) * avgQuery θ * t : ℝ) : ℂ)) *
          ∏ i : Fin n, Complex.exp ((t : ℂ) * (η i : ℂ) * Complex.I))
      (Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.laplaceMeasure 0 b)) :=
    hint_prod.const_mul _
  rw [integral_re hint_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_fintype_prod_eq_pow
      (f := fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))]
  have hcf := TauCeti.Probability.charFun_laplaceMeasure hb 0 t
  rw [charFun_apply_real] at hcf
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero] at hcf
  rw [hcf, resampledParityExpectation,
    show Complex.I * (((n : ℝ) * avgQuery θ * t : ℝ) : ℂ) =
      (((n : ℝ) * avgQuery θ * t : ℝ) : ℂ) * Complex.I by ring,
    Complex.exp_ofReal_mul_I]
  simp only [Fintype.card_fin, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, ← Complex.ofReal_div]
  rw [RCLike.re_to_complex, Complex.mul_re, Complex.add_re, Complex.mul_re,
    Complex.I_re, Complex.I_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Parity variance $\mathrm{Var}[P] = 1 - \frac{\cos^2(n q t)}{(1 + b^2 t^2)^{2n}}$ under
shot-by-shot noise resampling (`main.tex:1646`). -/
noncomputable def resampledParityVariance (n : ℕ) (b t q : ℝ) : ℝ :=
  1 - resampledParityExpectation n b t q ^ 2

/-- Closed-form expansion of `resampledParityVariance` (`main.tex:1646`). -/
lemma resampledParityVariance_eq (n : ℕ) (b t q : ℝ) :
    resampledParityVariance n b t q =
      1 - Real.cos ((n : ℝ) * q * t) ^ 2 / (1 + b ^ 2 * t ^ 2) ^ (2 * n) := by
  rw [resampledParityVariance, resampledParityExpectation, div_pow, ← pow_mul, mul_comm n 2]

/-- Sensitivity derivative $\frac{\partial \langle P \rangle}{\partial q} =
-\frac{n t \sin(n q t)}{(1 + b^2 t^2)^n}$ under resampled noise (`main.tex:1650`). -/
lemma deriv_resampledParityExpectation (n : ℕ) (b t q : ℝ) :
    deriv (resampledParityExpectation n b t) q =
      -((n : ℝ) * t * Real.sin ((n : ℝ) * q * t)) / (1 + b ^ 2 * t ^ 2) ^ n := by
  have hlin : HasDerivAt (fun x : ℝ ↦ (n : ℝ) * x * t) ((n : ℝ) * t) q := by
    rw [show (fun x : ℝ ↦ (n : ℝ) * x * t) = (fun x : ℝ ↦ ((n : ℝ) * t) * x) by ext x; ring]
    simpa using (hasDerivAt_id q).const_mul ((n : ℝ) * t)
  have hcos : HasDerivAt (Real.cos ∘ fun x : ℝ ↦ (n : ℝ) * x * t)
      (-Real.sin ((n : ℝ) * q * t) * ((n : ℝ) * t)) q :=
    (Real.hasDerivAt_cos ((n : ℝ) * q * t)).comp q hlin
  have hdiv : HasDerivAt (resampledParityExpectation n b t)
      ((-Real.sin ((n : ℝ) * q * t) * ((n : ℝ) * t)) / (1 + b ^ 2 * t ^ 2) ^ n) q :=
    hcos.div_const ((1 + b ^ 2 * t ^ 2) ^ n)
  rw [hdiv.deriv]; ring

/-- Single-shot error-propagation phase variance
$\mathrm{Var}[Q] = \mathrm{Var}[P] / (\partial \langle P \rangle / \partial q)^2$ under
shot-by-shot noise resampling (`main.tex:1654`). -/
noncomputable def resampledPhaseVariance (n : ℕ) (b t q : ℝ) : ℝ :=
  resampledParityVariance n b t q / deriv (resampledParityExpectation n b t) q ^ 2

/-- **Theorem 10 (`main.tex:1580-1585,1655`)**: when noise is
resampled anew on each shot, the single-shot phase estimator variance equals
$\mathrm{Var}[Q] = \frac{(1 + b^2 t^2)^{2n} - \cos^2(n q t)}{n^2 t^2 \sin^2(n q t)}$
whenever $\sin(n q t) \ne 0$. -/
theorem resampledPhaseVariance_eq {n : ℕ} {b t q : ℝ}
    (hsin : Real.sin ((n : ℝ) * q * t) ≠ 0) :
    resampledPhaseVariance n b t q =
      ((1 + b ^ 2 * t ^ 2) ^ (2 * n) - Real.cos ((n : ℝ) * q * t) ^ 2) /
        ((n : ℝ) ^ 2 * t ^ 2 * Real.sin ((n : ℝ) * q * t) ^ 2) := by
  have hden_pos : 0 < (1 + b ^ 2 * t ^ 2) ^ (2 * n) := by positivity
  have hnt_ne : (n : ℝ) ^ 2 * t ^ 2 ≠ 0 := by
    by_cases hn0 : n = 0
    · subst hn0; simp at hsin
    · by_cases ht0 : t = 0
      · subst ht0; simp at hsin
      · positivity
  rw [resampledPhaseVariance, resampledParityVariance_eq, deriv_resampledParityExpectation, div_pow,
    ← pow_mul, mul_comm n 2]
  have hnum : 1 - Real.cos ((n : ℝ) * q * t) ^ 2 / (1 + b ^ 2 * t ^ 2) ^ (2 * n) =
      ((1 + b ^ 2 * t ^ 2) ^ (2 * n) - Real.cos ((n : ℝ) * q * t) ^ 2) /
        (1 + b ^ 2 * t ^ 2) ^ (2 * n) := by
    field_simp [hden_pos.ne']
  have hsq : (-((n : ℝ) * t * Real.sin ((n : ℝ) * q * t))) ^ 2 =
      (n : ℝ) ^ 2 * t ^ 2 * Real.sin ((n : ℝ) * q * t) ^ 2 := by ring
  rw [hnum, hsq]
  field_simp [hden_pos.ne', hnt_ne, hsin]

/-- Lower bound $\mathrm{Var}[Q] \ge \frac{(1 + b^2 t^2)^{2n} - 1}{n^2 t^2}$ showing exponential
blowup in $n$ for any fixed $b > 0$ and $t \ne 0$ (`main.tex:1660`). -/
theorem resampledPhaseVariance_ge_pow_sub_one {n : ℕ} {b t q : ℝ}
    (hsin : Real.sin ((n : ℝ) * q * t) ≠ 0) :
    ((1 + b ^ 2 * t ^ 2) ^ (2 * n) - 1) / ((n : ℝ) ^ 2 * t ^ 2) ≤
      resampledPhaseVariance n b t q := by
  rw [resampledPhaseVariance_eq hsin]
  have hsin_sq_pos : 0 < Real.sin ((n : ℝ) * q * t) ^ 2 := sq_pos_of_ne_zero hsin
  have hnum_nonneg : 0 ≤ (1 + b ^ 2 * t ^ 2) ^ (2 * n) - 1 := by
    have h1 : (1 : ℝ) ≤ (1 + b ^ 2 * t ^ 2) ^ (2 * n) :=
      one_le_pow₀ (by linarith [sq_nonneg (b * t)])
    linarith
  have hnt_pos : 0 < (n : ℝ) ^ 2 * t ^ 2 := by
    by_cases hn0 : n = 0
    · subst hn0; simp at hsin
    · by_cases ht0 : t = 0
      · subst ht0; simp at hsin
      · positivity
  calc ((1 + b ^ 2 * t ^ 2) ^ (2 * n) - 1) / ((n : ℝ) ^ 2 * t ^ 2)
    _ ≤ ((1 + b ^ 2 * t ^ 2) ^ (2 * n) - 1) /
          ((n : ℝ) ^ 2 * t ^ 2 * Real.sin ((n : ℝ) * q * t) ^ 2) := by
        rw [div_le_div_iff₀ hnt_pos (mul_pos hnt_pos hsin_sq_pos)]
        nlinarith [mul_nonneg hnum_nonneg hnt_pos.le, Real.sin_sq_le_one ((n : ℝ) * q * t)]
    _ ≤ ((1 + b ^ 2 * t ^ 2) ^ (2 * n) - Real.cos ((n : ℝ) * q * t) ^ 2) /
          ((n : ℝ) ^ 2 * t ^ 2 * Real.sin ((n : ℝ) * q * t) ^ 2) :=
        div_le_div_of_nonneg_right (by linarith [Real.cos_sq_le_one ((n : ℝ) * q * t)])
          (mul_pos hnt_pos hsin_sq_pos).le

/-- Honest-setting MSE $\varepsilon_{\mathrm{MSE}}^{\mathrm{unent}}(n) = \sigma_{\mathrm{unent}}^2
+ \mathbb{E}[\overline{\eta}^2]$ of an unentangled sensing protocol where each of the $n$ sensors
independently estimates its parameter (aggregate sensing variance $\sigma_{\mathrm{unent}}^2 =
O(1/n)$) and adds local Laplace noise $\eta_i \sim \mathrm{Lap}(b)$ (`main.tex:1674-1677`). -/
noncomputable def unentangledLocalMse (σ_unent b : ℝ) (n : ℕ) : ℝ :=
  σ_unent ^ 2 +
    ∫ η : Fin n → ℝ, (avgQuery η) ^ 2 ∂InformationTheory.laplacePiMeasure (fun _ : Fin n ↦ 0) b

/-- Exact unentangled protocol MSE identity
$\varepsilon_{\mathrm{MSE}}^{\mathrm{unent}} = \sigma_{\mathrm{unent}}^2 + 2 b^2 / n$
(`main.tex:1676`). -/
theorem unentangledLocalMse_eq (σ_unent : ℝ) {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 0 < n) :
    unentangledLocalMse σ_unent b n = σ_unent ^ 2 + 2 * b ^ 2 / (n : ℝ) := by
  rw [unentangledLocalMse, avgQuery_laplaceNoise_second_moment hn hb]

/-- **Theorem 11 (`main.tex:1665-1687`)**: at the standard quantum limit ($\alpha = 1$), taking a
constant local Laplace scale $b > 0$ yields constant privacy budget $\varepsilon =
(\theta_{\max} - \theta_{\min}) / b = \Theta(1)$ for both classical and quantum local differential
privacy, while both the unentangled protocol MSE `unentangledLocalMse` and the entangled noisy
Hamiltonian protocol MSE `noisyHamiltonianMse` achieve `HasMseScaling ... 1` ($O(1/n)$) and the
entangled MSE is lower-bounded by $2 b^2 / n$ (cannot surpass $O(1/n)$ scaling). -/
theorem unentangled_and_entangled_sql_equivalence {σ_unent σ_q : ℕ → ℝ}
    (hUnent : HasMseScaling (fun n ↦ σ_unent n ^ 2) 1)
    (hEnt : HasMseScaling (fun n ↦ σ_q n ^ 2) 2)
    {θmin θmax b : ℝ} (hθ : θmin < θmax) (hb : 0 < b) :
    let ε := (θmax - θmin) / b
    HasMseScaling (fun n ↦ unentangledLocalMse (σ_unent n) b n) 1 ∧
      HasMseScaling (fun n ↦ noisyHamiltonianMse (σ_q n) b n) 1 ∧
      (∀ n : ℕ, 0 < n → 2 * b ^ 2 / (n : ℝ) ≤ noisyHamiltonianMse (σ_q n) b n) ∧
      0 < ε ∧
      IsClassicalLocalDP (fun _ _ : Set.Icc θmin θmax ↦ True)
        (fun x : Set.Icc θmin θmax ↦ TauCeti.Probability.laplaceMeasure x.1 b) ε ∧
      (∀ {d m : Type} [Fintype d] [Fintype m] [DecidableEq m]
          {ρ : ℝ → Matrix d d ℂ}, (∀ i j, Measurable fun u ↦ ρ u i j) →
          (∀ u, (ρ u).IsDensityMatrix) → ∀ {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix m m ℂ},
          Matrix.IsQuantumChannel Φ →
        IsQuantumLocalDP (fun _ _ : Set.Icc θmin θmax ↦ True)
          (fun x : Set.Icc θmin θmax ↦ Φ (laplaceAveragedEncoding ρ b x.1)) ε 0) := by
  intro ε
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hθ) hb
  have hsql := noisyHamiltonian_sql_regime hEnt hθ hb
  have hunent_sum :
      HasMseScaling (fun n : ℕ ↦ σ_unent n ^ 2 + 2 * b ^ 2 / (n : ℝ)) 1 := by
    have hnoise : HasMseScaling (fun n : ℕ ↦ 2 * b ^ 2 / (n : ℝ)) 1 := by
      simpa only [Real.rpow_one] using hasMseScaling_const_div (by positivity : 0 < 2 * b ^ 2) 1
    simpa only [min_self] using hasMseScaling_add hUnent hnoise
  have hunent_mse : HasMseScaling (fun n ↦ unentangledLocalMse (σ_unent n) b n) 1 := by
    rcases hunent_sum with ⟨C, hC_pos, N₀, hbound⟩
    refine ⟨C, hC_pos, max N₀ 1, fun n hn ↦ ?_⟩
    have hn_pos : 0 < n := Nat.succ_le_iff.mp (le_trans (le_max_right _ _) hn)
    dsimp only
    rw [unentangledLocalMse_eq (σ_unent n) hb hn_pos]
    exact hbound n (le_trans (le_max_left _ _) hn)
  refine ⟨hunent_mse, hsql.1, fun n hn ↦ ?_, hε_pos, hsql.2, ?_⟩
  · rw [noisyHamiltonian_mse (σ_q n) hb hn]
    linarith [sq_nonneg (σ_q n)]
  · intro d m _ _ _ ρ hρ_meas hρ Φ hΦ
    have hb_eq : (θmax - θmin) / ε ≤ b := by
      dsimp [ε]
      rw [div_div_cancel₀ (sub_pos.mpr hθ).ne']
    exact noisyHamiltonian_laplaceAveraged_isQuantumLocalDP hρ_meas hρ hθ hε_pos hb_eq hΦ

end ResampledNoiseAndUnentangledSQL

end Papers.arxiv_2607_06521
