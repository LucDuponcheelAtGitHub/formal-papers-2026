module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Komech, E. A. Kopylova, "On
   single-frequency asymptotics for the Maxwell-Bloch equations: mixed states",
   arXiv:2603.18772v5, https://arxiv.org/abs/2603.18772v5. Original paper copyright (c) 2026
   A. I. Komech, E. A. Kopylova, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.ODE.GlobalRay
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.CrossProduct
public import TauCeti.LinearAlgebra.Matrix.CrossProduct
public import TauCeti.LinearAlgebra.Matrix.Pauli

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo

/-!
# Maxwell–Bloch Equations and the Bloch–Feynman Gyroscopic Representation

Formalization of Sections 1–2 of Komech and Kopylova, *On single-frequency asymptotics for the
Maxwell–Bloch equations: mixed states* (`arXiv:2603.18772v5`):

1. **Parameters and quasiperiodic pumping (§1)**: `MBEParams`, derived coupling/scaling
   constants, and `QuasiperiodicPumping` with both the paper's `IsPaperQppCondition`
   ($\Omega_k \neq \Omega$) and the repaired `IsNonResonant` ($|\Omega_k| \neq \Omega$).
2. **Bloch–Feynman representation (§1–§2)**: `blochBall`, `densityMatrixOfBloch`,
   `blochOfDensityMatrix`, `densityMatrixBlochEquiv`, Pauli commutator identity, `thetaVec`,
   `thetaMat`, `vMat`, conservation laws (`trace_const`, `isHermitian_of_initial`,
   `norm_S_const`), and the equivalence `isMBEDensitySol_iff_isBlochMBESol`.

## Main declarations

- `MBEParams`, `QuasiperiodicPumping`, `QuasiperiodicPumping.eval`, `IsPaperQppCondition`,
  `IsNonResonant`, `exists_isPaperQppCondition_not_isNonResonant`.
- `blochBall`, `mbePhaseDomain`, `euclidCross`, `pauliLinearCombo`, `densityMatrixOfBloch`,
  `blochOfDensityMatrix`, `hermitianTraceOneBlochEquiv`, `densityMatrixBlochEquiv`,
  `densityMatrixOfBloch_det_counterexample`.
- `mbeHamiltonian`, `thetaVec`, `thetaMat`, `vMat`,
  `commutator_mbeHamiltonian_densityMatrixOfBloch`.
- `IsVonNeumannMBESol`, `IsMBEDensitySol`, `IsBlochMBESol`, `IsVonNeumannMBESol.trace_const`,
  `IsVonNeumannMBESol.isHermitian_of_initial`, `IsBlochMBESol.norm_S_const`,
  `isMBEDensitySol_iff_isBlochMBESol`.

## Source correspondence

- §1: `MBEParams`, `QuasiperiodicPumping`, `IsMBEDensitySol`, `IsVonNeumannMBESol.trace_const`,
  `maxwellAmp`, `densityMatrixOfBloch`, `vMat`.
- §2: `densityMatrixOfBloch_eq_matrix_of`, `densityMatrixOfBloch_posSemidef_iff`,
  `mbeHamiltonian_eq_pauli`, `pauliLinearCombo_commutator`, `thetaVec`, `thetaMat`,
  `IsBlochMBESol.norm_S_const`, `IsBlochMBESol`, `isMBEDensitySol_iff_isBlochMBESol`.

## Formalization Notes

- §1 (`\eqref{qpp}`): $\Omega_k \neq \Omega$ omits $\Omega_k \neq -\Omega$; see
  `QuasiperiodicPumping.IsNonResonant` and `exists_isPaperQppCondition_not_isNonResonant`.
- §2 (`\eqref{rhob}`–`\eqref{BS}`, line 849): $\det \rho = \frac{1}{4}(1 - |S|^2)$
  (`densityMatrixOfBloch_det`), rather than $1 - |S|^2$ (`densityMatrixOfBloch_det_counterexample`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ComplexOrder Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2603_18772

/-! ### 1. Maxwell–Bloch Parameters and Quasiperiodic Pumping -/

section ParamsAndPumping

/-- Parameters of the damped driven Maxwell–Bloch equations: cavity resonance frequency `Omega > 0`,
atomic transition frequency `omega > 0`, speed of light `c > 0`, Planck constant `hbar > 0`,
dipole moment parameter `p ∈ ℝ`, and cavity dissipation coefficient `gamma > 0`. -/
@[ext]
structure MBEParams where
  /-- Cavity resonance frequency $\Omega > 0$. -/
  Omega : ℝ
  /-- Atomic transition frequency $\omega = \omega_2 - \omega_1 > 0$. -/
  omega : ℝ
  /-- Speed of light $c > 0$. -/
  c : ℝ
  /-- Reduced Planck constant $\hbar > 0$. -/
  hbar : ℝ
  /-- Dipole moment coupling parameter $p \in \mathbb{R}$. -/
  p : ℝ
  /-- Cavity dissipation coefficient $\gamma > 0$. -/
  gamma : ℝ
  Omega_pos : 0 < Omega
  omega_pos : 0 < omega
  c_pos : 0 < c
  hbar_pos : 0 < hbar
  gamma_pos : 0 < gamma

namespace MBEParams

variable (P : MBEParams)

/-- Upper atomic level frequency $\omega_2 = \omega_1 + \omega$ given lower level $\omega_1$. -/
noncomputable def omega2 (omega1 : ℝ) : ℝ := omega1 + P.omega
lemma omega2_def (omega1 : ℝ) : P.omega2 omega1 = omega1 + P.omega := rfl
lemma hbar_mul_omega1_lt (omega1 : ℝ) : P.hbar * omega1 < P.hbar * P.omega2 omega1 := by
  rw [omega2_def, mul_add]; linarith [mul_pos P.hbar_pos P.omega_pos]

/-- Coupling constant $\varkappa = p\omega$. -/
noncomputable def kappa : ℝ := P.p * P.omega
@[simp, grind =] lemma kappa_def : P.kappa = P.p * P.omega := rfl

/-- Rescaled coupling constant $\tilde{\varkappa} = c \varkappa / \Omega$. -/
noncomputable def tildeKappa : ℝ := P.c * P.kappa / P.Omega
lemma tildeKappa_def : P.tildeKappa = P.c * P.kappa / P.Omega := rfl

/-- Ratio $r = p / \gamma$. -/
noncomputable def ratio : ℝ := P.p / P.gamma
@[simp, grind =] lemma ratio_def : P.ratio = P.p / P.gamma := rfl

/-- Unsigned ratio $|p| / \gamma$ used in Appendix A a priori estimates. -/
noncomputable def absRatio : ℝ := |P.p| / P.gamma
@[simp, grind =] lemma absRatio_def : P.absRatio = |P.p| / P.gamma := rfl

/-- Rescaled dissipation $\gamma_1 = \gamma / p$. -/
noncomputable def gamma1 : ℝ := P.gamma / P.p
lemma gamma1_def : P.gamma1 = P.gamma / P.p := rfl

/-- Rescaled coupling $\varkappa_1 = c \omega / \Omega$. -/
noncomputable def kappa1 : ℝ := P.c * P.omega / P.Omega
lemma kappa1_def : P.kappa1 = P.c * P.omega / P.Omega := rfl

/-- Bloch coupling parameter $b = 2 \omega / (c \hbar)$. -/
noncomputable def bParam : ℝ := 2 * P.omega / (P.c * P.hbar)
lemma bParam_def : P.bParam = 2 * P.omega / (P.c * P.hbar) := rfl

/-- Harmonic-state ratio $\alpha_r = \gamma_1 / \varkappa_1$. -/
noncomputable def alphaR : ℝ := P.gamma1 / P.kappa1
lemma alphaR_def : P.alphaR = P.gamma1 / P.kappa1 := rfl

/-- Field-atom coupling amplitude $a = (\varkappa / c)(A + A^e)$. -/
noncomputable def couplingAmp (A Ae : ℝ) : ℝ := (P.kappa / P.c) * (A + Ae)
@[simp, grind =]
lemma couplingAmp_def (A Ae : ℝ) : P.couplingAmp A Ae = (P.kappa / P.c) * (A + Ae) := rfl

/-- Complex Maxwell amplitude $M = A + i B / \Omega$. -/
noncomputable def maxwellAmp (A B : ℝ) : ℂ :=
  (A : ℂ) + (B : ℂ) / (P.Omega : ℂ) * Complex.I
lemma maxwellAmp_def (A B : ℝ) :
    P.maxwellAmp A B = (A : ℂ) + (B : ℂ) / (P.Omega : ℂ) * Complex.I := rfl

/-- Real Maxwell coordinate $A = \mathrm{Re}\,M$. -/
def maxwellA (M : ℂ) : ℝ := M.re
/-- Real Maxwell coordinate $B = \Omega \, \mathrm{Im}\,M$. -/
noncomputable def maxwellB (M : ℂ) : ℝ := P.Omega * M.im
@[simp, grind =] lemma maxwellA_apply (M : ℂ) : maxwellA M = M.re := rfl
@[simp, grind =] lemma maxwellB_apply (M : ℂ) : P.maxwellB M = P.Omega * M.im := rfl
@[simp, grind =] lemma maxwellAmp_re (A B : ℝ) : (P.maxwellAmp A B).re = A := by
  simp [maxwellAmp_def]
@[simp, grind =] lemma maxwellAmp_im (A B : ℝ) : (P.maxwellAmp A B).im = B / P.Omega := by
  simp [maxwellAmp_def]
@[grind =] lemma maxwellB_maxwellAmp (A B : ℝ) : P.maxwellB (P.maxwellAmp A B) = B := by
  rw [maxwellB_apply, maxwellAmp_im, mul_div_cancel₀ _ P.Omega_pos.ne']
@[grind =] lemma maxwellAmp_maxwellA_maxwellB (M : ℂ) :
    P.maxwellAmp (maxwellA M) (P.maxwellB M) = M := by
  apply Complex.ext <;> simp [P.Omega_pos.ne']

/-- Quantum current $j(\rho) = 2 \varkappa \, \mathrm{Im}\,\rho_{21}$ (`\eqref{HMB2}`). -/
noncomputable def densityCurrent (ρ : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := 2 * P.kappa * (ρ 1 0).im
@[simp, grind =] lemma densityCurrent_def (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    P.densityCurrent ρ = 2 * P.kappa * (ρ 1 0).im := rfl

lemma kappa1_pos : 0 < P.kappa1 := div_pos (mul_pos P.c_pos P.omega_pos) P.Omega_pos
lemma bParam_pos : 0 < P.bParam :=
  div_pos (mul_pos two_pos P.omega_pos) (mul_pos P.c_pos P.hbar_pos)
lemma gamma1_pos (hp : 0 < P.p) : 0 < P.gamma1 := div_pos P.gamma_pos hp
lemma alphaR_pos (hp : 0 < P.p) : 0 < P.alphaR := div_pos (P.gamma1_pos hp) P.kappa1_pos
lemma absRatio_nonneg : 0 ≤ P.absRatio := div_nonneg (abs_nonneg P.p) P.gamma_pos.le
lemma tildeKappa_eq_p_mul_kappa1 : P.tildeKappa = P.p * P.kappa1 := by
  rw [tildeKappa_def, kappa_def, kappa1_def]; ring
lemma gamma1_eq_inv_ratio (hp : P.p ≠ 0) : P.gamma1 = 1 / P.ratio := by
  rw [gamma1_def, ratio_def]; field_simp [hp, P.gamma_pos.ne']
lemma bParam_mul_kappa1 : P.bParam * P.kappa1 = 2 * P.omega ^ 2 / (P.Omega * P.hbar) := by
  rw [bParam_def, kappa1_def]; field_simp [P.c_pos.ne', P.Omega_pos.ne', P.hbar_pos.ne']
lemma alphaR_eq_inv_c_mul_ratio (hp : P.p ≠ 0) (hres : P.Omega = P.omega) :
    P.alphaR = 1 / (P.c * P.ratio) := by
  rw [alphaR_def, gamma1_def, kappa1_def, ratio_def, hres, mul_div_cancel_right₀ _ P.omega_pos.ne']
  field_simp [hp, P.c_pos.ne', P.gamma_pos.ne']

end MBEParams

/-- Quasiperiodic external pumping parameters
$(\mathbf{A}^e, (\mathbf{A}^e_k, \Omega_k)_{k=0}^{N-1})$ representing
$A^e(t) = \mathrm{Re}[\mathbf{A}^e e^{-i\Omega t}] +
\mathrm{Re}\sum_k \mathbf{A}^e_k e^{-i\Omega_k t}$. -/
@[ext]
structure QuasiperiodicPumping where
  /-- Number of non-resonant external pumping harmonics. -/
  N : ℕ
  /-- Complex amplitude $\mathbf{A}^e$ of the resonant mode at frequency $\Omega$. -/
  A0 : ℂ
  /-- Complex amplitudes $\mathbf{A}^e_k$ of the additional harmonics. -/
  Ak : Fin N → ℂ
  /-- Frequencies $\Omega_k \in \mathbb{R}$ of the additional harmonics. -/
  Omegak : Fin N → ℝ

namespace QuasiperiodicPumping

/-- Evaluation of the quasiperiodic pumping function $A^e(t)$ at frequency $\Omega$ and time $t$. -/
noncomputable def eval (Ae : QuasiperiodicPumping) (Omega t : ℝ) : ℝ :=
  (Ae.A0 * Complex.exp (-Complex.I * (Omega : ℂ) * (t : ℂ))).re +
    ∑ k : Fin Ae.N, (Ae.Ak k * Complex.exp (-Complex.I * ((Ae.Omegak k : ℂ) * (t : ℂ)))).re

lemma eval_def (Ae : QuasiperiodicPumping) (Omega t : ℝ) :
    Ae.eval Omega t =
      (Ae.A0 * Complex.exp (-Complex.I * (Omega : ℂ) * (t : ℂ))).re +
        ∑ k : Fin Ae.N,
          (Ae.Ak k * Complex.exp (-Complex.I * ((Ae.Omegak k : ℂ) * (t : ℂ)))).re := rfl

private lemma re_mul_exp_neg_I_mul (z : ℂ) (w t : ℝ) :
    (z * Complex.exp (-Complex.I * ((w : ℂ) * (t : ℂ)))).re =
      z.re * Real.cos (w * t) + z.im * Real.sin (w * t) := by
  have h : -Complex.I * ((w : ℂ) * (t : ℂ)) = ((-(w * t) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Real.cos_neg, Real.sin_neg]
  ring

/-- Trigonometric expansion of `QuasiperiodicPumping.eval`. -/
lemma eval_eq_cos_sin (Ae : QuasiperiodicPumping) (Omega t : ℝ) :
    Ae.eval Omega t =
      (Ae.A0.re * Real.cos (Omega * t) + Ae.A0.im * Real.sin (Omega * t)) +
        ∑ k : Fin Ae.N,
          ((Ae.Ak k).re * Real.cos (Ae.Omegak k * t) +
            (Ae.Ak k).im * Real.sin (Ae.Omegak k * t)) := by
  rw [eval_def]; congr 1
  · rw [mul_assoc, re_mul_exp_neg_I_mul]
  · exact Finset.sum_congr rfl fun k _ ↦ re_mul_exp_neg_I_mul (Ae.Ak k) (Ae.Omegak k) t

/-- Amplitude upper bound $\|\mathbf{A}^e\| + \sum_k \|\mathbf{A}^e_k\|$ for `Ae.eval`. -/
noncomputable def ampBound (Ae : QuasiperiodicPumping) : ℝ := ‖Ae.A0‖ + ∑ k : Fin Ae.N, ‖Ae.Ak k‖
lemma ampBound_nonneg (Ae : QuasiperiodicPumping) : 0 ≤ Ae.ampBound :=
  add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Uniform boundedness $|A^e(t)| \le \|\mathbf{A}^e\| + \sum_k \|\mathbf{A}^e_k\|$. -/
lemma abs_eval_le_ampBound (Ae : QuasiperiodicPumping) (Omega t : ℝ) :
    |Ae.eval Omega t| ≤ Ae.ampBound := by
  have hterm (z : ℂ) (w : ℝ) :
      |(z * Complex.exp (-Complex.I * ((w : ℂ) * (t : ℂ)))).re| ≤ ‖z‖ := by
    have hnorm : ‖Complex.exp (-Complex.I * ((w : ℂ) * (t : ℂ)))‖ = 1 := by
      rw [show -Complex.I * ((w : ℂ) * (t : ℂ)) = ((-(w * t) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    calc |(z * Complex.exp (-Complex.I * ((w : ℂ) * (t : ℂ)))).re|
        ≤ ‖z * Complex.exp (-Complex.I * ((w : ℂ) * (t : ℂ)))‖ := Complex.abs_re_le_norm _
      _ = ‖z‖ * ‖Complex.exp (-Complex.I * ((w : ℂ) * (t : ℂ)))‖ := norm_mul _ _
      _ = ‖z‖ := by rw [hnorm, mul_one]
  rw [eval_def, ampBound]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [mul_assoc] using hterm Ae.A0 Omega
  · exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ ↦ hterm (Ae.Ak k) (Ae.Omegak k))

lemma continuous_eval (Ae : QuasiperiodicPumping) (Omega : ℝ) : Continuous (Ae.eval Omega) := by
  rw [show Ae.eval Omega = fun t ↦
      (Ae.A0.re * Real.cos (Omega * t) + Ae.A0.im * Real.sin (Omega * t)) +
        ∑ k : Fin Ae.N,
          ((Ae.Ak k).re * Real.cos (Ae.Omegak k * t) +
            (Ae.Ak k).im * Real.sin (Ae.Omegak k * t)) from funext (Ae.eval_eq_cos_sin Omega)]
  fun_prop

lemma continuousOn_eval (Ae : QuasiperiodicPumping) (Omega : ℝ) :
    ContinuousOn (Ae.eval Omega) (Ici 0) := (Ae.continuous_eval Omega).continuousOn

/-- Verbatim frequency condition $\Omega_k \neq \Omega$ from Section 1 (`\eqref{qpp}`). -/
def IsPaperQppCondition (Ae : QuasiperiodicPumping) (Omega : ℝ) : Prop :=
  ∀ k : Fin Ae.N, Ae.Omegak k ≠ Omega

/-- Repaired non-resonance condition $|\Omega_k| \neq \Omega$ preventing $\Omega_k = \pm \Omega$. -/
def IsNonResonant (Ae : QuasiperiodicPumping) (Omega : ℝ) : Prop :=
  ∀ k : Fin Ae.N, |Ae.Omegak k| ≠ Omega

private lemma abs_ne_iff_ne_and_ne_neg {x a : ℝ} (ha : 0 ≤ a) :
    |x| ≠ a ↔ x ≠ a ∧ x ≠ -a := by
  rw [ne_eq, abs_eq ha, not_or]
@[simp, grind =] lemma isPaperQppCondition_iff (Ae : QuasiperiodicPumping) (Omega : ℝ) :
    Ae.IsPaperQppCondition Omega ↔ ∀ k : Fin Ae.N, Ae.Omegak k ≠ Omega := Iff.rfl
@[simp, grind =] lemma isNonResonant_iff (Ae : QuasiperiodicPumping) (Omega : ℝ) :
    Ae.IsNonResonant Omega ↔ ∀ k : Fin Ae.N, |Ae.Omegak k| ≠ Omega := Iff.rfl
lemma isNonResonant_iff_ne_and_ne_neg (Ae : QuasiperiodicPumping) {Omega : ℝ}
    (hOmega : 0 ≤ Omega) :
    Ae.IsNonResonant Omega ↔ ∀ k : Fin Ae.N, Ae.Omegak k ≠ Omega ∧ Ae.Omegak k ≠ -Omega := by
  simp [abs_ne_iff_ne_and_ne_neg hOmega]
lemma IsNonResonant.imp_isPaperQppCondition {Ae : QuasiperiodicPumping} {Omega : ℝ}
    (hOmega : 0 ≤ Omega) (h : Ae.IsNonResonant Omega) : Ae.IsPaperQppCondition Omega :=
  fun k ↦ ((Ae.isNonResonant_iff_ne_and_ne_neg hOmega).mp h k).1

/-- Counterexample showing `IsPaperQppCondition` does not exclude $\Omega_k = -\Omega$. -/
theorem exists_isPaperQppCondition_not_isNonResonant {Omega : ℝ} (hOmega : 0 < Omega) :
    ∃ Ae : QuasiperiodicPumping,
      Ae.IsPaperQppCondition Omega ∧ ¬ Ae.IsNonResonant Omega ∧
        ∀ t : ℝ, Ae.eval Omega t = Real.cos (Omega * t) := by
  let Ae : QuasiperiodicPumping :=
    { N := 1, A0 := 0, Ak := fun _ ↦ 1, Omegak := fun _ ↦ -Omega }
  refine ⟨Ae, fun _ ↦ by linarith, fun h ↦ h 0 (by simp [Ae, abs_of_pos hOmega]), fun t ↦ ?_⟩
  simp [Ae, eval_eq_cos_sin]

end QuasiperiodicPumping

end ParamsAndPumping

/-! ### 2. Bloch Ball, Pauli Algebra, and Density Matrix Parametrization -/

section BlochAndDensity

/-- The closed Bloch ball $\mathbb{B} = \{S \in \mathbb{R}^3 : \|S\|_2 \le 1\}$. -/
def blochBall : Set (EuclideanSpace ℝ (Fin 3)) := {S | ‖S‖ ≤ 1}

@[simp, grind =]
lemma mem_blochBall_iff {S : EuclideanSpace ℝ (Fin 3)} : S ∈ blochBall ↔ ‖S‖ ≤ 1 := Iff.rfl

lemma blochBall_eq_closedBall :
    blochBall = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  ext S; simp

lemma mem_blochBall_iff_sum_sq {S : EuclideanSpace ℝ (Fin 3)} :
    S ∈ blochBall ↔ S 0 ^ 2 + S 1 ^ 2 + S 2 ^ 2 ≤ 1 := by
  rw [mem_blochBall_iff, ← sq_le_one_iff₀ (norm_nonneg S), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]

lemma isCompact_blochBall : IsCompact blochBall := by
  rw [blochBall_eq_closedBall]; exact isCompact_closedBall _ _

lemma convex_blochBall : Convex ℝ blochBall := by
  rw [blochBall_eq_closedBall]; exact convex_closedBall _ _

/-- The Maxwell–Bloch phase space domain $\mathbb{X} = \mathbb{C} \times \mathbb{B}$. -/
def mbePhaseDomain : Set (ℂ × EuclideanSpace ℝ (Fin 3)) := Set.univ ×ˢ blochBall
@[simp, grind =] lemma mem_mbePhaseDomain_iff {X : ℂ × EuclideanSpace ℝ (Fin 3)} :
    X ∈ mbePhaseDomain ↔ X.2 ∈ blochBall := by simp [mbePhaseDomain]

/-- Cross product on `EuclideanSpace ℝ (Fin 3)` induced by `crossProduct` on `Fin 3 → ℝ`. -/
def euclidCross (a b : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp)
lemma euclidCross_def (a b : EuclideanSpace ℝ (Fin 3)) :
    euclidCross a b = WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp) := rfl
@[simp, grind =] lemma euclidCross_apply_zero (a b : EuclideanSpace ℝ (Fin 3)) :
    euclidCross a b 0 = a 1 * b 2 - a 2 * b 1 := rfl
@[simp, grind =] lemma euclidCross_apply_one (a b : EuclideanSpace ℝ (Fin 3)) :
    euclidCross a b 1 = a 2 * b 0 - a 0 * b 2 := rfl
@[simp, grind =] lemma euclidCross_apply_two (a b : EuclideanSpace ℝ (Fin 3)) :
    euclidCross a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

lemma euclidCross_add_left (a b c : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (a + b) c = euclidCross a c + euclidCross b c := by
  ext i; fin_cases i <;> simp <;> ring
lemma euclidCross_add_right (a b c : EuclideanSpace ℝ (Fin 3)) :
    euclidCross a (b + c) = euclidCross a b + euclidCross a c := by
  ext i; fin_cases i <;> simp <;> ring
lemma euclidCross_sub_left (a b c : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (a - b) c = euclidCross a c - euclidCross b c := by
  ext i; fin_cases i <;> simp <;> ring
lemma euclidCross_sub_right (a b c : EuclideanSpace ℝ (Fin 3)) :
    euclidCross a (b - c) = euclidCross a b - euclidCross a c := by
  ext i; fin_cases i <;> simp <;> ring
lemma euclidCross_smul_left (r : ℝ) (a b : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (r • a) b = r • euclidCross a b := by
  ext i; fin_cases i <;> simp <;> ring
lemma euclidCross_smul_right (r : ℝ) (a b : EuclideanSpace ℝ (Fin 3)) :
    euclidCross a (r • b) = r • euclidCross a b := by
  ext i; fin_cases i <;> simp <;> ring
@[simp] lemma euclidCross_self (a : EuclideanSpace ℝ (Fin 3)) : euclidCross a a = 0 := by
  ext i; fin_cases i <;> simp <;> ring
lemma euclidCross_anticomm (a b : EuclideanSpace ℝ (Fin 3)) :
    -euclidCross a b = euclidCross b a := by ext i; fin_cases i <;> simp <;> ring
@[simp] lemma inner_self_euclidCross (a b : EuclideanSpace ℝ (Fin 3)) :
    ⟪a, euclidCross a b⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three]; ring
@[simp] lemma inner_euclidCross_self (a b : EuclideanSpace ℝ (Fin 3)) :
    ⟪b, euclidCross a b⟫ = 0 := by
  rw [← euclidCross_anticomm, inner_neg_right, inner_self_euclidCross, neg_zero]
@[simp] lemma inner_euclidCross_self_left (a b : EuclideanSpace ℝ (Fin 3)) :
    ⟪euclidCross a b, b⟫ = 0 := by rw [real_inner_comm, inner_euclidCross_self]

/-- Lagrange identity $\|a \times b\|_2^2 + \langle a, b \rangle^2 = \|a\|_2^2 \|b\|_2^2$. -/
lemma norm_euclidCross_sq_add_inner_sq (a b : EuclideanSpace ℝ (Fin 3)) :
    ‖euclidCross a b‖ ^ 2 + ⟪a, b⟫ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Fin.sum_univ_three, euclidCross_apply_zero, euclidCross_apply_one,
    euclidCross_apply_two, dotProduct, star_trivial]
  ring

lemma norm_euclidCross_le (a b : EuclideanSpace ℝ (Fin 3)) :
    ‖euclidCross a b‖ ≤ ‖a‖ * ‖b‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg a) (norm_nonneg b))
  rw [mul_pow, ← norm_euclidCross_sq_add_inner_sq]; linarith [sq_nonneg ⟪a, b⟫]

/-- Pauli linear combination $a \cdot \sigma = a_1 \sigma_1 + a_2 \sigma_2 + a_3 \sigma_3$. -/
noncomputable def pauliLinearCombo (a : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  a 0 • QuantumInformation.pauliXMat.map Complex.ofReal +
    a 1 • QuantumInformation.pauliYMat + a 2 • QuantumInformation.pauliZMat.map Complex.ofReal

lemma pauliLinearCombo_def (a : EuclideanSpace ℝ (Fin 3)) :
    pauliLinearCombo a = a 0 • QuantumInformation.pauliXMat.map Complex.ofReal +
      a 1 • QuantumInformation.pauliYMat +
      a 2 • QuantumInformation.pauliZMat.map Complex.ofReal := rfl

lemma pauliLinearCombo_eq_pauli (a : EuclideanSpace ℝ (Fin 3)) :
    pauliLinearCombo a = TauCeti.pauli a.ofLp := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliLinearCombo_def, TauCeti.pauli_apply, Complex.real_smul, sub_eq_add_neg]

@[simp] lemma pauliLinearCombo_zero : pauliLinearCombo 0 = 0 := by simp [pauliLinearCombo_eq_pauli]
lemma pauliLinearCombo_add (a b : EuclideanSpace ℝ (Fin 3)) :
    pauliLinearCombo (a + b) = pauliLinearCombo a + pauliLinearCombo b := by
  simp [pauliLinearCombo_eq_pauli]
lemma pauliLinearCombo_sub (a b : EuclideanSpace ℝ (Fin 3)) :
    pauliLinearCombo (a - b) = pauliLinearCombo a - pauliLinearCombo b := by
  simp [pauliLinearCombo_eq_pauli]
lemma pauliLinearCombo_smul (r : ℝ) (a : EuclideanSpace ℝ (Fin 3)) :
    pauliLinearCombo (r • a) = r • pauliLinearCombo a := by simp [pauliLinearCombo_eq_pauli]
lemma pauliLinearCombo_isHermitian (a : EuclideanSpace ℝ (Fin 3)) :
    (pauliLinearCombo a).IsHermitian := by
  rw [pauliLinearCombo_eq_pauli]; exact TauCeti.isHermitian_pauli _
@[simp] lemma pauliLinearCombo_trace (a : EuclideanSpace ℝ (Fin 3)) :
    (pauliLinearCombo a).trace = 0 := by
  rw [pauliLinearCombo_eq_pauli]; exact TauCeti.trace_pauli _
lemma pauliLinearCombo_det (a : EuclideanSpace ℝ (Fin 3)) :
    (pauliLinearCombo a).det = -((‖a‖ ^ 2 : ℝ) : ℂ) := by
  rw [pauliLinearCombo_eq_pauli, TauCeti.det_pauli, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, Fin.sum_univ_three, sq]
lemma pauliLinearCombo_injective : Function.Injective pauliLinearCombo := fun a b h ↦ by
  rw [pauliLinearCombo_eq_pauli, pauliLinearCombo_eq_pauli] at h
  exact PiLp.ext fun i ↦ congrFun (TauCeti.pauli_injective h) i

/-- Pauli commutator identity $[a \cdot \sigma, b \cdot \sigma] = 2 i (a \times b) \cdot \sigma$
(`\eqref{vN}`). -/
theorem pauliLinearCombo_commutator (a b : EuclideanSpace ℝ (Fin 3)) :
    pauliLinearCombo a * pauliLinearCombo b - pauliLinearCombo b * pauliLinearCombo a =
      (2 * Complex.I) • pauliLinearCombo (euclidCross a b) := by
  rw [pauliLinearCombo_eq_pauli, pauliLinearCombo_eq_pauli, pauliLinearCombo_eq_pauli]
  simpa [euclidCross_def] using TauCeti.pauli_mul_sub_mul_pauli a.ofLp b.ofLp

/-- Continuous $\mathbb{R}$-linear map realizing `pauliLinearCombo`. -/
noncomputable def pauliLinearComboCLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun := pauliLinearCombo
  map_add' := pauliLinearCombo_add
  map_smul' := pauliLinearCombo_smul
  cont := by
    have hfun : pauliLinearCombo = fun a : EuclideanSpace ℝ (Fin 3) ↦
        (fun i j : Fin 2 ↦ TauCeti.pauli a.ofLp i j) := funext pauliLinearCombo_eq_pauli
    rw [hfun]
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hc (k : Fin 3) : Continuous fun a : EuclideanSpace ℝ (Fin 3) ↦ a.ofLp k :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    fin_cases i <;> fin_cases j <;> simp only [TauCeti.pauli_apply, Matrix.of_apply] <;> fun_prop

@[simp] lemma pauliLinearComboCLM_apply (a : EuclideanSpace ℝ (Fin 3)) :
    pauliLinearComboCLM a = pauliLinearCombo a := rfl

/-- The Bloch representation $\rho(S) = \frac{1}{2}[E + S \cdot \sigma]$ (`\eqref{roS}`,
`\eqref{rhob}`, `\eqref{BS}`). -/
noncomputable def densityMatrixOfBloch (S : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 + pauliLinearCombo S)
lemma densityMatrixOfBloch_def (S : EuclideanSpace ℝ (Fin 3)) :
    densityMatrixOfBloch S = (1 / 2 : ℂ) • (1 + pauliLinearCombo S) := rfl

lemma densityMatrixOfBloch_eq_matrix_of (S : EuclideanSpace ℝ (Fin 3)) :
    densityMatrixOfBloch S = Matrix.of fun
      | 0, 0 => ((1 + S 2 : ℝ) : ℂ) / 2
      | 0, 1 => ((S 0 : ℂ) - Complex.I * (S 1 : ℂ)) / 2
      | 1, 0 => ((S 0 : ℂ) + Complex.I * (S 1 : ℂ)) / 2
      | 1, 1 => ((1 - S 2 : ℝ) : ℂ) / 2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [densityMatrixOfBloch_def, pauliLinearCombo_eq_pauli, TauCeti.pauli_apply] <;> ring

@[simp, grind =] lemma densityMatrixOfBloch_apply_zero_zero (S : EuclideanSpace ℝ (Fin 3)) :
    densityMatrixOfBloch S 0 0 = ((1 + S 2 : ℝ) : ℂ) / 2 := by
  rw [densityMatrixOfBloch_eq_matrix_of]; rfl
@[simp, grind =] lemma densityMatrixOfBloch_apply_zero_one (S : EuclideanSpace ℝ (Fin 3)) :
    densityMatrixOfBloch S 0 1 = ((S 0 : ℂ) - Complex.I * (S 1 : ℂ)) / 2 := by
  rw [densityMatrixOfBloch_eq_matrix_of]; rfl
@[simp, grind =] lemma densityMatrixOfBloch_apply_one_zero (S : EuclideanSpace ℝ (Fin 3)) :
    densityMatrixOfBloch S 1 0 = ((S 0 : ℂ) + Complex.I * (S 1 : ℂ)) / 2 := by
  rw [densityMatrixOfBloch_eq_matrix_of]; rfl
@[simp, grind =] lemma densityMatrixOfBloch_apply_one_one (S : EuclideanSpace ℝ (Fin 3)) :
    densityMatrixOfBloch S 1 1 = ((1 - S 2 : ℝ) : ℂ) / 2 := by
  rw [densityMatrixOfBloch_eq_matrix_of]; rfl

lemma densityMatrixOfBloch_isHermitian (S : EuclideanSpace ℝ (Fin 3)) :
    (densityMatrixOfBloch S).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg]

@[simp] lemma densityMatrixOfBloch_trace (S : EuclideanSpace ℝ (Fin 3)) :
    (densityMatrixOfBloch S).trace = 1 := by
  rw [densityMatrixOfBloch_def, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
    pauliLinearCombo_trace, add_zero, smul_eq_mul]; norm_num

/-- Determinant of $\rho(S)$: $\det \rho(S) = \frac{1}{4}(1 - \|S\|_2^2)$. -/
theorem densityMatrixOfBloch_det (S : EuclideanSpace ℝ (Fin 3)) :
    (densityMatrixOfBloch S).det = (((1 - ‖S‖ ^ 2) / 4 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two, densityMatrixOfBloch_apply_zero_zero, densityMatrixOfBloch_apply_one_one,
    densityMatrixOfBloch_apply_zero_one, densityMatrixOfBloch_apply_one_zero,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  push_cast; linear_combination (S 1 : ℂ) ^ 2 / 4 * Complex.I_sq

/-- Positivity equivalence (`\eqref{roS}`): $\rho(S) \ge 0$ iff $S \in \mathbb{B}$. -/
theorem densityMatrixOfBloch_posSemidef_iff (S : EuclideanSpace ℝ (Fin 3)) :
    (densityMatrixOfBloch S).PosSemidef ↔ S ∈ blochBall := by
  rw [(densityMatrixOfBloch_isHermitian S).posSemidef_iff_trace_nonneg_and_det_nonneg,
    densityMatrixOfBloch_trace, densityMatrixOfBloch_det]
  simp only [zero_le_one, true_and, Complex.zero_le_real, mem_blochBall_iff]
  constructor
  · intro h; exact (abs_le_of_sq_le_sq' (by simpa using (by linarith : ‖S‖ ^ 2 ≤ 1))
      zero_le_one).2
  · intro h; nlinarith [norm_nonneg S]

/-- Counterexample witnessing the missing factor `1 / 4` in line 849 (`\det \rho = 1 - |S|^2`):
at `S = 0 ∈ blochBall`, `densityMatrixOfBloch 0 = (1 / 2) • 1` has determinant `1 / 4 ≠ 1`. -/
theorem densityMatrixOfBloch_det_counterexample :
    ∃ S : EuclideanSpace ℝ (Fin 3), S ∈ blochBall ∧
      (densityMatrixOfBloch S).det ≠ ((1 - S 0 ^ 2 - S 1 ^ 2 - S 2 ^ 2 : ℝ) : ℂ) := by
  refine ⟨0, by simp [mem_blochBall_iff], ?_⟩
  rw [densityMatrixOfBloch_det]
  norm_num

lemma densityMatrixOfBloch_injective : Function.Injective densityMatrixOfBloch := fun _ _ h ↦
  pauliLinearCombo_injective <| by
    have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (2 : ℂ) • M - 1) h
    simpa [densityMatrixOfBloch_def, smul_smul] using h2

/-- Inverse Bloch map $S(\rho) = \mathrm{pauliCoord}(2\rho - I_2)$ on $2\times 2$ matrices. -/
noncomputable def blochOfDensityMatrix (ρ : Matrix (Fin 2) (Fin 2) ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (TauCeti.pauliCoord ((2 : ℂ) • ρ - 1))
lemma blochOfDensityMatrix_def (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    blochOfDensityMatrix ρ = WithLp.toLp 2 (TauCeti.pauliCoord ((2 : ℂ) • ρ - 1)) := rfl

@[simp, grind =] lemma blochOfDensityMatrix_apply_zero (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    blochOfDensityMatrix ρ 0 = 2 * (ρ 1 0).re := by
  simp [blochOfDensityMatrix_def, TauCeti.pauliCoord_apply]
@[simp, grind =] lemma blochOfDensityMatrix_apply_one (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    blochOfDensityMatrix ρ 1 = 2 * (ρ 1 0).im := by
  simp [blochOfDensityMatrix_def, TauCeti.pauliCoord_apply]
@[simp, grind =] lemma blochOfDensityMatrix_apply_two (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    blochOfDensityMatrix ρ 2 = 2 * (ρ 0 0).re - 1 := by
  simp [blochOfDensityMatrix_def, TauCeti.pauliCoord_apply]

@[simp] lemma blochOfDensityMatrix_densityMatrixOfBloch (S : EuclideanSpace ℝ (Fin 3)) :
    blochOfDensityMatrix (densityMatrixOfBloch S) = S := by
  ext i; fin_cases i <;> simp <;> ring

lemma densityMatrixOfBloch_blochOfDensityMatrix {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : ρ.IsHermitian) (htr : ρ.trace = 1) :
    densityMatrixOfBloch (blochOfDensityMatrix ρ) = ρ := by
  have hH' : ((2 : ℂ) • ρ - 1).IsHermitian :=
    (IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) hH).sub Matrix.isHermitian_one
  have htr' : ((2 : ℂ) • ρ - 1).trace = 0 := by simp [Matrix.trace_sub, Matrix.trace_smul, htr]
  have hp := TauCeti.pauli_pauliCoord hH' htr'
  rw [densityMatrixOfBloch_def, pauliLinearCombo_eq_pauli, blochOfDensityMatrix_def]
  change (1 / 2 : ℂ) • (1 + TauCeti.pauli (TauCeti.pauliCoord ((2 : ℂ) • ρ - 1))) = ρ
  rw [hp, add_sub_cancel, smul_smul]; norm_num

lemma blochOfDensityMatrix_mem_blochBall_iff {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : ρ.IsHermitian) (htr : ρ.trace = 1) :
    blochOfDensityMatrix ρ ∈ blochBall ↔ ρ.PosSemidef := by
  rw [← densityMatrixOfBloch_posSemidef_iff, densityMatrixOfBloch_blochOfDensityMatrix hH htr]

/-- Linear part of `blochOfDensityMatrix` as a continuous $\mathbb{R}$-linear map. -/
noncomputable def blochCoordCLM : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun ρ := WithLp.toLp 2 (TauCeti.pauliCoord ((2 : ℂ) • ρ))
  map_add' A B := by ext i; fin_cases i <;> simp [TauCeti.pauliCoord_apply]
  map_smul' r A := by ext i; fin_cases i <;> simp [TauCeti.pauliCoord_apply] <;> ring
  cont := by
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    have h10 : Continuous fun ρ : Matrix (Fin 2) (Fin 2) ℂ ↦ ρ 1 0 := continuous_apply_apply 1 0
    have h00 : Continuous fun ρ : Matrix (Fin 2) (Fin 2) ℂ ↦ ρ 0 0 := continuous_apply_apply 0 0
    fin_cases i <;> simp only [TauCeti.pauliCoord_apply, Matrix.smul_apply, smul_eq_mul] <;>
      fun_prop

lemma blochOfDensityMatrix_eq_clm (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    blochOfDensityMatrix ρ = blochCoordCLM ρ - WithLp.toLp 2 (TauCeti.pauliCoord 1) := by
  ext i; fin_cases i <;> simp [blochCoordCLM, TauCeti.pauliCoord_apply]

lemma continuous_densityMatrixOfBloch : Continuous densityMatrixOfBloch := by
  have heq : densityMatrixOfBloch = fun S ↦ (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (1 / 2 : ℂ) • pauliLinearComboCLM S := funext fun S ↦ by
    rw [densityMatrixOfBloch_def, smul_add, pauliLinearComboCLM_apply]
  rw [heq]; exact continuous_const.add (pauliLinearComboCLM.continuous.const_smul (1 / 2 : ℂ))

lemma continuous_blochOfDensityMatrix : Continuous blochOfDensityMatrix := by
  rw [show blochOfDensityMatrix = fun ρ ↦ blochCoordCLM ρ -
      WithLp.toLp 2 (TauCeti.pauliCoord 1) from funext blochOfDensityMatrix_eq_clm]
  exact blochCoordCLM.continuous.sub continuous_const

/-- Equivalence between `EuclideanSpace ℝ (Fin 3)` and Hermitian trace-1 matrices. -/
noncomputable def hermitianTraceOneBlochEquiv :
    EuclideanSpace ℝ (Fin 3) ≃
      {ρ : Matrix (Fin 2) (Fin 2) ℂ // ρ.IsHermitian ∧ ρ.trace = 1} where
  toFun S := ⟨densityMatrixOfBloch S, densityMatrixOfBloch_isHermitian S,
    densityMatrixOfBloch_trace S⟩
  invFun ρ := blochOfDensityMatrix ρ.1
  left_inv S := blochOfDensityMatrix_densityMatrixOfBloch S
  right_inv ρ := Subtype.ext (densityMatrixOfBloch_blochOfDensityMatrix ρ.2.1 ρ.2.2)

/-- Equivalence between `blochBall` and $2\times 2$ density matrices. -/
noncomputable def densityMatrixBlochEquiv :
    blochBall ≃
      {ρ : Matrix (Fin 2) (Fin 2) ℂ // ρ.IsHermitian ∧ ρ.trace = 1 ∧ ρ.PosSemidef} where
  toFun S := ⟨densityMatrixOfBloch S.1, densityMatrixOfBloch_isHermitian S.1,
    densityMatrixOfBloch_trace S.1, (densityMatrixOfBloch_posSemidef_iff S.1).mpr S.2⟩
  invFun ρ := ⟨blochOfDensityMatrix ρ.1,
    (blochOfDensityMatrix_mem_blochBall_iff ρ.2.1 ρ.2.2.1).mpr ρ.2.2.2⟩
  left_inv S := Subtype.ext (blochOfDensityMatrix_densityMatrixOfBloch S.1)
  right_inv ρ := Subtype.ext (densityMatrixOfBloch_blochOfDensityMatrix ρ.2.1 ρ.2.2.1)

lemma densityCurrent_densityMatrixOfBloch (P : MBEParams) (S : EuclideanSpace ℝ (Fin 3)) :
    P.densityCurrent (densityMatrixOfBloch S) = P.kappa * S 1 := by
  simp [MBEParams.densityCurrent_def]; ring

end BlochAndDensity

/-! ### 3. Hamiltonian, Gyroscopic Equation, and Density–Bloch Equivalence -/

section EquationsAndEquivalence

/-- Two-level dipole Hamiltonian matrix $H(t)$ (`\eqref{Hro}`). -/
noncomputable def mbeHamiltonian (P : MBEParams) (omega1 a : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => ((P.hbar * omega1 : ℝ) : ℂ) | 0, 1 => Complex.I * (a : ℂ)
    | 1, 0 => -(Complex.I * (a : ℂ)) | 1, 1 => ((P.hbar * P.omega2 omega1 : ℝ) : ℂ)

@[simp, grind =] lemma mbeHamiltonian_apply_zero_zero (P : MBEParams) (omega1 a : ℝ) :
    mbeHamiltonian P omega1 a 0 0 = ((P.hbar * omega1 : ℝ) : ℂ) := rfl
@[simp, grind =] lemma mbeHamiltonian_apply_zero_one (P : MBEParams) (omega1 a : ℝ) :
    mbeHamiltonian P omega1 a 0 1 = Complex.I * (a : ℂ) := rfl
@[simp, grind =] lemma mbeHamiltonian_apply_one_zero (P : MBEParams) (omega1 a : ℝ) :
    mbeHamiltonian P omega1 a 1 0 = -(Complex.I * (a : ℂ)) := rfl
@[simp, grind =] lemma mbeHamiltonian_apply_one_one (P : MBEParams) (omega1 a : ℝ) :
    mbeHamiltonian P omega1 a 1 1 = ((P.hbar * P.omega2 omega1 : ℝ) : ℂ) := rfl

lemma mbeHamiltonian_isHermitian (P : MBEParams) (omega1 a : ℝ) :
    (mbeHamiltonian P omega1 a).IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Pauli decomposition `\eqref{Ham2}` of `mbeHamiltonian`. -/
theorem mbeHamiltonian_eq_pauli (P : MBEParams) (omega1 a : ℝ) :
    mbeHamiltonian P omega1 a =
      (((P.hbar / 2 * (omega1 + P.omega2 omega1) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
        pauliLinearCombo (WithLp.toLp 2 ![0, -a, -(P.hbar * P.omega / 2)]) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliLinearCombo_eq_pauli, TauCeti.pauli_apply, MBEParams.omega2_def] <;> ring

/-- Angular velocity vector $\theta = -\omega e_3 - \frac{2a}{\hbar} e_2$ (`\eqref{ome}`). -/
noncomputable def thetaVec (P : MBEParams) (a : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, -(2 * a / P.hbar), -P.omega]
lemma thetaVec_def (P : MBEParams) (a : ℝ) :
    thetaVec P a = WithLp.toLp 2 ![0, -(2 * a / P.hbar), -P.omega] := rfl
@[simp, grind =] lemma thetaVec_apply_zero (P : MBEParams) (a : ℝ) : thetaVec P a 0 = 0 := rfl
@[simp, grind =] lemma thetaVec_apply_one (P : MBEParams) (a : ℝ) :
    thetaVec P a 1 = -(2 * a / P.hbar) := rfl
@[simp, grind =] lemma thetaVec_apply_two (P : MBEParams) (a : ℝ) : thetaVec P a 2 = -P.omega := rfl

/-- Skew-symmetric gyroscopic matrix $\Theta \in \mathfrak{so}(3)$ (`\eqref{vNma}`). -/
noncomputable def thetaMat (P : MBEParams) (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  TauCeti.crossProductMatrix ℝ (thetaVec P a).ofLp
lemma thetaMat_eq_matrix_of (P : MBEParams) (a : ℝ) :
    thetaMat P a = Matrix.of ![![0, P.omega, -(2 * a / P.hbar)],
      ![-P.omega, 0, 0], ![2 * a / P.hbar, 0, 0]] := by
  rw [thetaMat, TauCeti.crossProductMatrix_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] lemma thetaMat_transpose (P : MBEParams) (a : ℝ) : (thetaMat P a)ᵀ = -thetaMat P a :=
  TauCeti.transpose_crossProductMatrix _
lemma thetaMat_mulVec (P : MBEParams) (a : ℝ) (S : EuclideanSpace ℝ (Fin 3)) :
    thetaMat P a *ᵥ S.ofLp = (euclidCross (thetaVec P a) S).ofLp :=
  TauCeti.crossProductMatrix_mulVec (thetaVec P a).ofLp S.ofLp

/-- Unperturbed rotation generator $V_\Omega$ (`\eqref{VOm}`). -/
def vMat (Omega : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  TauCeti.crossProductMatrix ℝ ![0, 0, -Omega]
lemma vMat_eq_matrix_of (Omega : ℝ) :
    vMat Omega = Matrix.of ![![0, Omega, 0], ![-Omega, 0, 0], ![0, 0, 0]] := by
  rw [vMat, TauCeti.crossProductMatrix_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] lemma vMat_transpose (Omega : ℝ) : (vMat Omega)ᵀ = -vMat Omega :=
  TauCeti.transpose_crossProductMatrix _
@[simp] lemma thetaMat_zero (P : MBEParams) : thetaMat P 0 = vMat P.omega := by
  rw [thetaMat_eq_matrix_of, vMat_eq_matrix_of]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Commutator identity `\eqref{vN}`:
$[H, \rho(S)] = \frac{i\hbar}{2} (\theta \times S) \cdot \sigma$. -/
theorem commutator_mbeHamiltonian_densityMatrixOfBloch (P : MBEParams) (omega1 a : ℝ)
    (S : EuclideanSpace ℝ (Fin 3)) :
    mbeHamiltonian P omega1 a * densityMatrixOfBloch S -
        densityMatrixOfBloch S * mbeHamiltonian P omega1 a =
      (Complex.I * (P.hbar : ℂ) / 2) • pauliLinearCombo (euclidCross (thetaVec P a) S) := by
  let h : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -a, -(P.hbar * P.omega / 2)]
  have hcomm : mbeHamiltonian P omega1 a * densityMatrixOfBloch S -
      densityMatrixOfBloch S * mbeHamiltonian P omega1 a =
      (1 / 2 : ℂ) • (pauliLinearCombo h * pauliLinearCombo S -
        pauliLinearCombo S * pauliLinearCombo h) := by
    rw [mbeHamiltonian_eq_pauli P omega1 a, densityMatrixOfBloch_def]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
  rw [hcomm, pauliLinearCombo_commutator]
  have hvec : euclidCross h S = (P.hbar / 2) • euclidCross (thetaVec P a) S := by
    ext i; fin_cases i <;> simp [h, thetaVec_def] <;> field_simp [P.hbar_pos.ne']
  rw [hvec, pauliLinearCombo_smul, smul_smul, ← Complex.coe_smul, smul_smul]
  congr 1; push_cast; ring

private def matrixToFunCLE (ι κ : Type*) : Matrix ι κ ℂ ≃L[ℝ] (ι → κ → ℂ) where
  toFun A := A; invFun A := A; map_add' _ _ := rfl; map_smul' _ _ := rfl
  continuous_toFun := continuous_id; continuous_invFun := continuous_id

theorem hasDerivWithinAt_matrix_iff {ι κ : Type*} {f : ℝ → Matrix ι κ ℂ}
    {f' : Matrix ι κ ℂ} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt f f' s t ↔ ∀ i j, HasDerivWithinAt (fun u ↦ f u i j) (f' i j) s t := by
  let e : Matrix ι κ ℂ ≃L[ℝ] (ι → κ → ℂ) := matrixToFunCLE ι κ
  simp only [HasDerivWithinAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS,
    ContinuousLinearMap.toSpanSingleton_apply]
  have he : (fun x : ℝ × ℝ ↦ f x.1 - f x.2 - (x.1 - x.2) • f') =o[ℝ; 𝓝[s] t ×ˢ pure t]
      (fun x : ℝ × ℝ ↦ x.1 - x.2) ↔
      (fun x : ℝ × ℝ ↦ fun i j ↦ f x.1 i j - f x.2 i j - (x.1 - x.2) • f' i j)
        =o[ℝ; 𝓝[s] t ×ˢ pure t] (fun x : ℝ × ℝ ↦ x.1 - x.2) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · convert (e : Matrix ι κ ℂ →L[ℝ] (ι → κ → ℂ)).isBigOTVS_fun_comp.trans_isLittleOTVS h
        using 1; rfl
    · convert
        (e.symm : (ι → κ → ℂ) →L[ℝ] Matrix ι κ ℂ).isBigOTVS_fun_comp.trans_isLittleOTVS h
        using 1; rfl
  refine he.trans ((Asymptotics.isLittleOTVS_pi (E := fun _ : ι ↦ κ → ℂ)).trans
    (forall_congr' fun _ ↦ Asymptotics.isLittleOTVS_pi (E := fun _ : κ ↦ ℂ)))

private lemma matrix_hasDerivWithinAt_congr {ι κ : Type*} {f g : ℝ → Matrix ι κ ℂ}
    {f' : Matrix ι κ ℂ} {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f f' s t)
    (hfg : EqOn f g s) (ht : f t = g t) : HasDerivWithinAt g f' s t := by
  rw [hasDerivWithinAt_matrix_iff] at hf ⊢
  exact fun i j ↦ (hf i j).congr (fun u hu ↦ (congrFun (congrFun (hfg hu) i) j).symm)
    (congrFun (congrFun ht i) j).symm

private lemma matrix_hasDerivWithinAt_congr_deriv {ι κ : Type*} {f : ℝ → Matrix ι κ ℂ}
    {f' g' : Matrix ι κ ℂ} {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f f' s t)
    (h : f' = g') : HasDerivWithinAt f g' s t := h ▸ hf

theorem hasDerivWithinAt_densityMatrixOfBloch {S : ℝ → EuclideanSpace ℝ (Fin 3)}
    {S' : EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} {t : ℝ} (hS : HasDerivWithinAt S S' s t) :
    HasDerivWithinAt (fun u ↦ densityMatrixOfBloch (S u))
      ((1 / 2 : ℂ) • pauliLinearCombo S') s t := by
  rw [hasDerivWithinAt_matrix_iff]
  have hp (k : Fin 3) : HasDerivWithinAt (fun u ↦ (S u k : ℂ)) (S' k : ℂ) s t :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivWithinAt t hS).ofReal_comp
  intro i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply, smul_eq_mul, pauliLinearCombo_eq_pauli, TauCeti.pauli_apply,
      Matrix.of_apply]
  · simpa [add_div] using (((hasDerivWithinAt_const t s (1 : ℂ)).add (hp 2)).div_const 2
      |>.congr_deriv (by ring))
  · simpa [sub_div] using (((hp 0).sub ((hp 1).const_mul Complex.I)).div_const 2
      |>.congr_deriv (by ring))
  · simpa [add_div] using (((hp 0).add ((hp 1).const_mul Complex.I)).div_const 2
      |>.congr_deriv (by ring))
  · simpa [sub_div] using (((hasDerivWithinAt_const t s (1 : ℂ)).sub (hp 2)).div_const 2
      |>.congr_deriv (by ring))

theorem hasDerivWithinAt_blochOfDensityMatrix {ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {ρ' : Matrix (Fin 2) (Fin 2) ℂ} {s : Set ℝ} {t : ℝ} (hρ : HasDerivWithinAt ρ ρ' s t) :
    HasDerivWithinAt (fun u ↦ blochOfDensityMatrix (ρ u)) (blochCoordCLM ρ') s t := by
  rw [hasDerivWithinAt_matrix_iff] at hρ
  have hpi : HasDerivWithinAt (fun u ↦ (blochOfDensityMatrix (ρ u)).ofLp)
      (blochCoordCLM ρ').ofLp s t := by
    rw [hasDerivWithinAt_pi]; intro i; fin_cases i
    · simpa [blochCoordCLM, TauCeti.pauliCoord_apply] using
        (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hρ 1 0)).const_mul 2
    · simpa [blochCoordCLM, TauCeti.pauliCoord_apply] using
        (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t (hρ 1 0)).const_mul 2
    · simpa [blochCoordCLM, TauCeti.pauliCoord_apply] using
        ((Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hρ 0 0)).const_mul 2).sub_const 1
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivWithinAt t hpi

private lemma eq_of_hasDerivWithinAt_zero_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hf : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f 0 (Ici 0) t) {t : ℝ}
    (ht : t ∈ Ici (0 : ℝ)) : f t = f 0 := by
  have hle := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hf
    (fun _ _ ↦ by simp) (le_rfl : (0 : ℝ) ∈ Ici 0) ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle; exact hle

/-- Solutions $(A, B, \rho)$ on $[0, \infty)$ to the von Neumann–Maxwell ODE (`\eqref{HMB2}`). -/
def IsVonNeumannMBESol (P : MBEParams) (omega1 : ℝ) (Ae : ℝ → ℝ)
    (A B : ℝ → ℝ) (ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ContinuousOn A (Ici 0) ∧ ContinuousOn B (Ici 0) ∧ ContinuousOn ρ (Ici 0) ∧
    ∀ t ∈ Ici 0,
      HasDerivWithinAt A (B t) (Ici 0) t ∧
      HasDerivWithinAt B
        (-P.Omega ^ 2 * A t - P.gamma * B t + P.c * P.densityCurrent (ρ t)) (Ici 0) t ∧
      HasDerivWithinAt ρ
        ((-(Complex.I / (P.hbar : ℂ))) •
          (mbeHamiltonian P omega1 (P.couplingAmp (A t) (Ae t)) * ρ t -
            ρ t * mbeHamiltonian P omega1 (P.couplingAmp (A t) (Ae t)))) (Ici 0) t

lemma isVonNeumannMBESol_def (P : MBEParams) (omega1 : ℝ) (Ae : ℝ → ℝ)
    (A B : ℝ → ℝ) (ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    IsVonNeumannMBESol P omega1 Ae A B ρ =
      (ContinuousOn A (Ici 0) ∧ ContinuousOn B (Ici 0) ∧ ContinuousOn ρ (Ici 0) ∧
        ∀ t ∈ Ici 0, HasDerivWithinAt A (B t) (Ici 0) t ∧
          HasDerivWithinAt B (-P.Omega ^ 2 * A t - P.gamma * B t + P.c * P.densityCurrent (ρ t))
            (Ici 0) t ∧
          HasDerivWithinAt ρ ((-(Complex.I / (P.hbar : ℂ))) •
            (mbeHamiltonian P omega1 (P.couplingAmp (A t) (Ae t)) * ρ t -
              ρ t * mbeHamiltonian P omega1 (P.couplingAmp (A t) (Ae t)))) (Ici 0) t) := rfl

@[grind =]
lemma isVonNeumannMBESol_iff (P : MBEParams) (omega1 : ℝ) (Ae : ℝ → ℝ)
    (A B : ℝ → ℝ) (ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    IsVonNeumannMBESol P omega1 Ae A B ρ ↔
      ContinuousOn A (Ici 0) ∧ ContinuousOn B (Ici 0) ∧ ContinuousOn ρ (Ici 0) ∧
        ∀ t ∈ Ici 0, HasDerivWithinAt A (B t) (Ici 0) t ∧
          HasDerivWithinAt B (-P.Omega ^ 2 * A t - P.gamma * B t + P.c * P.densityCurrent (ρ t))
            (Ici 0) t ∧
          HasDerivWithinAt ρ ((-(Complex.I / (P.hbar : ℂ))) •
            (mbeHamiltonian P omega1 (P.couplingAmp (A t) (Ae t)) * ρ t -
              ρ t * mbeHamiltonian P omega1 (P.couplingAmp (A t) (Ae t)))) (Ici 0) t := Iff.rfl

/-- Density-matrix solutions $(A, B, \rho)$ on $[0, \infty)$ to `\eqref{HMB2}`–`\eqref{Hro}`. -/
def IsMBEDensitySol (P : MBEParams) (omega1 : ℝ) (Ae : ℝ → ℝ)
    (A B : ℝ → ℝ) (ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  IsVonNeumannMBESol P omega1 Ae A B ρ ∧
    ∀ t ∈ Ici 0, (ρ t).IsHermitian ∧ (ρ t).trace = 1 ∧ (ρ t).PosSemidef

lemma isMBEDensitySol_def (P : MBEParams) (omega1 : ℝ) (Ae : ℝ → ℝ)
    (A B : ℝ → ℝ) (ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    IsMBEDensitySol P omega1 Ae A B ρ = (IsVonNeumannMBESol P omega1 Ae A B ρ ∧
      ∀ t ∈ Ici 0, (ρ t).IsHermitian ∧ (ρ t).trace = 1 ∧ (ρ t).PosSemidef) := rfl
@[grind =]
lemma isMBEDensitySol_iff (P : MBEParams) (omega1 : ℝ) (Ae : ℝ → ℝ)
    (A B : ℝ → ℝ) (ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    IsMBEDensitySol P omega1 Ae A B ρ ↔ IsVonNeumannMBESol P omega1 Ae A B ρ ∧
      ∀ t ∈ Ici 0, (ρ t).IsHermitian ∧ (ρ t).trace = 1 ∧ (ρ t).PosSemidef := Iff.rfl

section SolAccessors
variable {P : MBEParams} {omega1 : ℝ} {Ae A B : ℝ → ℝ} {ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ}

lemma IsVonNeumannMBESol.continuousOn_A (h : IsVonNeumannMBESol P omega1 Ae A B ρ) :
    ContinuousOn A (Ici 0) := h.1
lemma IsVonNeumannMBESol.continuousOn_B (h : IsVonNeumannMBESol P omega1 Ae A B ρ) :
    ContinuousOn B (Ici 0) := h.2.1
lemma IsVonNeumannMBESol.continuousOn_rho (h : IsVonNeumannMBESol P omega1 Ae A B ρ) :
    ContinuousOn ρ (Ici 0) := h.2.2.1
lemma IsVonNeumannMBESol.hasDerivWithinAt_A (h : IsVonNeumannMBESol P omega1 Ae A B ρ)
    {t : ℝ} (ht : t ∈ Ici 0) : HasDerivWithinAt A (B t) (Ici 0) t := (h.2.2.2 t ht).1
lemma IsVonNeumannMBESol.hasDerivWithinAt_B (h : IsVonNeumannMBESol P omega1 Ae A B ρ)
    {t : ℝ} (ht : t ∈ Ici 0) : HasDerivWithinAt B
      (-P.Omega ^ 2 * A t - P.gamma * B t + P.c * P.densityCurrent (ρ t)) (Ici 0) t :=
  (h.2.2.2 t ht).2.1
lemma IsVonNeumannMBESol.hasDerivWithinAt_rho (h : IsVonNeumannMBESol P omega1 Ae A B ρ)
    {t : ℝ} (ht : t ∈ Ici 0) : HasDerivWithinAt ρ
      ((-(Complex.I / (P.hbar : ℂ))) •
        (mbeHamiltonian P omega1 (P.couplingAmp (A t) (Ae t)) * ρ t -
          ρ t * mbeHamiltonian P omega1 (P.couplingAmp (A t) (Ae t)))) (Ici 0) t :=
  (h.2.2.2 t ht).2.2

/-- Trace conservation (lines 525–532): $\mathrm{tr}\,\rho(t) = \mathrm{tr}\,\rho(0)$ for
`t ≥ 0`. -/
theorem IsVonNeumannMBESol.trace_const (h : IsVonNeumannMBESol P omega1 Ae A B ρ)
    {t : ℝ} (ht : t ∈ Ici 0) : (ρ t).trace = (ρ 0).trace := by
  refine eq_of_hasDerivWithinAt_zero_Ici (fun u ↦ (ρ u).trace) (fun u hu ↦ ?_) ht
  have hdu := hasDerivWithinAt_matrix_iff.mp (h.hasDerivWithinAt_rho hu)
  have hz : ((-(Complex.I / (P.hbar : ℂ))) •
      (mbeHamiltonian P omega1 (P.couplingAmp (A u) (Ae u)) * ρ u -
        ρ u * mbeHamiltonian P omega1 (P.couplingAmp (A u) (Ae u)))).trace = 0 := by
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, smul_zero]
  have hsum : HasDerivWithinAt (fun s ↦ ρ s 0 0 + ρ s 1 1)
      (((-(Complex.I / (P.hbar : ℂ))) •
        (mbeHamiltonian P omega1 (P.couplingAmp (A u) (Ae u)) * ρ u -
          ρ u * mbeHamiltonian P omega1 (P.couplingAmp (A u) (Ae u)))).trace) (Ici 0) u := by
    rw [Matrix.trace_fin_two]; exact ((hdu 0 0).add (hdu 1 1)).congr (fun _ _ ↦ rfl) rfl
  rw [hz] at hsum
  exact hsum.congr (fun s _ ↦ Matrix.trace_fin_two (ρ s)) (Matrix.trace_fin_two (ρ u))

/-- Hermiticity conservation along `IsVonNeumannMBESol`. -/
theorem IsVonNeumannMBESol.isHermitian_of_initial (h : IsVonNeumannMBESol P omega1 Ae A B ρ)
    (hH0 : (ρ 0).IsHermitian) {t : ℝ} (ht : t ∈ Ici 0) : (ρ t).IsHermitian := by
  let Δ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun u ↦ (ρ u)ᴴ - ρ u
  let F : ℝ → ℝ := fun u ↦ ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ, Complex.normSq (Δ u i j)
  have hFt0 : F t = F 0 := by
    refine eq_of_hasDerivWithinAt_zero_Ici F (fun u hu ↦ ?_) ht
    let H := mbeHamiltonian P omega1 (P.couplingAmp (A u) (Ae u))
    let K : Matrix (Fin 2) (Fin 2) ℂ := (-(Complex.I / (P.hbar : ℂ))) • H
    have hK_skew : Kᴴ = -K := by
      have hstar : star (-(Complex.I / (P.hbar : ℂ))) = Complex.I / (P.hbar : ℂ) := by
        simp only [star_neg, star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
          neg_div, neg_neg]
      change ((-(Complex.I / (P.hbar : ℂ))) • H)ᴴ = -((-(Complex.I / (P.hbar : ℂ))) • H)
      rw [Matrix.conjTranspose_smul, mbeHamiltonian_isHermitian P omega1 _, hstar, neg_smul,
        neg_neg]
    have hρ' := hasDerivWithinAt_matrix_iff.mp (h.hasDerivWithinAt_rho hu)
    have hρ_eq : (-(Complex.I / (P.hbar : ℂ))) • (H * ρ u - ρ u * H) = K * ρ u - ρ u * K := by
      rw [smul_sub, smul_mul_assoc, mul_smul_comm]
    have hΔ' : ∀ i j, HasDerivWithinAt (fun s ↦ Δ s i j) ((K * Δ u - Δ u * K) i j) (Ici 0) u := by
      intro i j; refine ((hρ' j i).star.sub (hρ' i j)).congr_deriv ?_
      have hconj : ((-(Complex.I / (P.hbar : ℂ))) • (H * ρ u - ρ u * H))ᴴ =
          K * (ρ u)ᴴ - (ρ u)ᴴ * K := by
        rw [hρ_eq, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          hK_skew, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add, add_comm, sub_eq_add_neg]
      rw [show star (((-(Complex.I / (P.hbar : ℂ))) • (H * ρ u - ρ u * H)) j i) =
          (K * (ρ u)ᴴ - (ρ u)ᴴ * K) i j by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hconj i) j]
      rw [congrFun (congrFun hρ_eq i) j]
      dsimp only [Δ]; simp only [Matrix.sub_apply, Matrix.mul_sub, Matrix.sub_mul]; abel
    have hterm (i j : Fin 2) : HasDerivWithinAt (fun s ↦ Complex.normSq (Δ s i j))
        (2 * (star (Δ u i j) * (K * Δ u - Δ u * K) i j).re) (Ici 0) u := by
      have hsq : (fun s ↦ Complex.normSq (Δ s i j)) =
          fun s ↦ (star (Δ s i j) * Δ s i j).re := funext fun s ↦ by
        simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def,
          Complex.conj_re, Complex.conj_im]; ring
      rw [hsq]; refine (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt u
        ((hΔ' i j).star.mul (hΔ' i j))).congr_deriv ?_
      simp only [Complex.reCLM_apply, Complex.add_re]
      rw [show (star ((K * Δ u - Δ u * K) i j) * Δ u i j).re =
          (star (Δ u i j) * (K * Δ u - Δ u * K) i j).re by
        rw [show star (Δ u i j) * (K * Δ u - Δ u * K) i j =
          star (star ((K * Δ u - Δ u * K) i j) * Δ u i j) by simp [mul_comm],
          RCLike.star_def, Complex.conj_re]]
      ring
    have hF_sum : HasDerivWithinAt F
        (∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ,
          2 * (star (Δ u i j) * (K * Δ u - Δ u * K) i j).re) (Ici 0) u :=
      HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦ hterm i j
    have hzero : (∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ,
        2 * (star (Δ u i j) * (K * Δ u - Δ u * K) i j).re) = 0 := by
      have htr0 : ((Δ u)ᴴ * (K * Δ u - Δ u * K)).trace = 0 := by
        rw [show (Δ u)ᴴ = -Δ u by simp [Δ], neg_mul, Matrix.trace_neg, Matrix.mul_sub,
          Matrix.trace_sub, ← Matrix.mul_assoc, Matrix.trace_mul_comm (Δ u * K) (Δ u),
          ← Matrix.mul_assoc, sub_self, neg_zero]
      have hsum_eq : (∑ i : Fin 2, ∑ j : Fin 2, (star (Δ u i j) * (K * Δ u - Δ u * K) i j).re) =
          (((Δ u)ᴴ * (K * Δ u - Δ u * K)).trace).re := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum]
        exact Finset.sum_comm
      rw [show (∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ,
          2 * (star (Δ u i j) * (K * Δ u - Δ u * K) i j).re) =
          2 * ∑ i : Fin 2, ∑ j : Fin 2, (star (Δ u i j) * (K * Δ u - Δ u * K) i j).re by
        simp_rw [← Finset.mul_sum], hsum_eq, htr0, Complex.zero_re, mul_zero]
    rwa [hzero] at hF_sum
  have h0 : Δ 0 = 0 := sub_eq_zero.mpr hH0.eq
  rw [show F 0 = 0 by simp [F, h0]] at hFt0
  ext i j
  have hi := Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ Complex.normSq_nonneg _) |>.mp hFt0 i (Finset.mem_univ i)
  have hj := Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ Complex.normSq_nonneg _) |>.mp hi j
    (Finset.mem_univ j)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hj)

lemma IsMBEDensitySol.isVonNeumann (h : IsMBEDensitySol P omega1 Ae A B ρ) :
    IsVonNeumannMBESol P omega1 Ae A B ρ := h.1
lemma IsMBEDensitySol.isHermitian (h : IsMBEDensitySol P omega1 Ae A B ρ)
    {t : ℝ} (ht : t ∈ Ici 0) : (ρ t).IsHermitian := (h.2 t ht).1
lemma IsMBEDensitySol.trace_eq_one (h : IsMBEDensitySol P omega1 Ae A B ρ)
    {t : ℝ} (ht : t ∈ Ici 0) : (ρ t).trace = 1 := (h.2 t ht).2.1
lemma IsMBEDensitySol.posSemidef (h : IsMBEDensitySol P omega1 Ae A B ρ)
    {t : ℝ} (ht : t ∈ Ici 0) : (ρ t).PosSemidef := (h.2 t ht).2.2

end SolAccessors

/-- Complex–Bloch Maxwell–Bloch ODE solutions $(M, S) : [0, \infty) \to \mathbb{C} \times
\mathbb{R}^3$ (`\eqref{HMB2M}`). -/
def IsBlochMBESol (P : MBEParams) (Ae : ℝ → ℝ)
    (M : ℝ → ℂ) (S : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContinuousOn M (Ici 0) ∧ ContinuousOn S (Ici 0) ∧
    ∀ t ∈ Ici 0,
      HasDerivWithinAt M
        (-Complex.I * (P.Omega : ℂ) * M t - Complex.I * (P.gamma : ℂ) * ((M t).im : ℂ) +
          Complex.I * (P.c : ℂ) * (P.kappa : ℂ) * ((S t 1 : ℝ) : ℂ) / (P.Omega : ℂ))
        (Ici 0) t ∧
      HasDerivWithinAt S (euclidCross (thetaVec P (P.couplingAmp (M t).re (Ae t))) (S t))
        (Ici 0) t

lemma isBlochMBESol_def (P : MBEParams) (Ae : ℝ → ℝ)
    (M : ℝ → ℂ) (S : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsBlochMBESol P Ae M S = (ContinuousOn M (Ici 0) ∧ ContinuousOn S (Ici 0) ∧
      ∀ t ∈ Ici 0, HasDerivWithinAt M (-Complex.I * (P.Omega : ℂ) * M t -
          Complex.I * (P.gamma : ℂ) * ((M t).im : ℂ) +
          Complex.I * (P.c : ℂ) * (P.kappa : ℂ) * ((S t 1 : ℝ) : ℂ) / (P.Omega : ℂ))
        (Ici 0) t ∧ HasDerivWithinAt S
          (euclidCross (thetaVec P (P.couplingAmp (M t).re (Ae t))) (S t)) (Ici 0) t) := rfl

@[grind =]
lemma isBlochMBESol_iff (P : MBEParams) (Ae : ℝ → ℝ)
    (M : ℝ → ℂ) (S : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsBlochMBESol P Ae M S ↔ ContinuousOn M (Ici 0) ∧ ContinuousOn S (Ici 0) ∧
      ∀ t ∈ Ici 0, HasDerivWithinAt M (-Complex.I * (P.Omega : ℂ) * M t -
          Complex.I * (P.gamma : ℂ) * ((M t).im : ℂ) +
          Complex.I * (P.c : ℂ) * (P.kappa : ℂ) * ((S t 1 : ℝ) : ℂ) / (P.Omega : ℂ))
        (Ici 0) t ∧ HasDerivWithinAt S
          (euclidCross (thetaVec P (P.couplingAmp (M t).re (Ae t))) (S t)) (Ici 0) t := Iff.rfl

section BlochAccessors
variable {P : MBEParams} {Ae : ℝ → ℝ} {M : ℝ → ℂ} {S : ℝ → EuclideanSpace ℝ (Fin 3)}

lemma IsBlochMBESol.continuousOn_M (h : IsBlochMBESol P Ae M S) : ContinuousOn M (Ici 0) := h.1
lemma IsBlochMBESol.continuousOn_S (h : IsBlochMBESol P Ae M S) : ContinuousOn S (Ici 0) := h.2.1
lemma IsBlochMBESol.hasDerivWithinAt_M (h : IsBlochMBESol P Ae M S) {t : ℝ} (ht : t ∈ Ici 0) :
    HasDerivWithinAt M (-Complex.I * (P.Omega : ℂ) * M t -
      Complex.I * (P.gamma : ℂ) * ((M t).im : ℂ) +
      Complex.I * (P.c : ℂ) * (P.kappa : ℂ) * ((S t 1 : ℝ) : ℂ) / (P.Omega : ℂ)) (Ici 0) t :=
  (h.2.2 t ht).1
lemma IsBlochMBESol.hasDerivWithinAt_S (h : IsBlochMBESol P Ae M S) {t : ℝ} (ht : t ∈ Ici 0) :
    HasDerivWithinAt S (euclidCross (thetaVec P (P.couplingAmp (M t).re (Ae t))) (S t))
      (Ici 0) t := (h.2.2 t ht).2
lemma IsBlochMBESol.hasDerivWithinAt_S_mat (h : IsBlochMBESol P Ae M S)
    {t : ℝ} (ht : t ∈ Ici 0) : HasDerivWithinAt S
      (WithLp.toLp 2 (thetaMat P (P.couplingAmp (M t).re (Ae t)) *ᵥ (S t).ofLp)) (Ici 0) t := by
  simpa only [thetaMat_mulVec] using h.hasDerivWithinAt_S ht

/-- Conservation of the Euclidean norm of the Bloch vector (`\eqref{Sc}`): $\|S(t)\|_2 = \|S(0)\|_2$
for all $t \ge 0$. -/
theorem IsBlochMBESol.norm_S_const (h : IsBlochMBESol P Ae M S) {t : ℝ} (ht : t ∈ Ici 0) :
    ‖S t‖ = ‖S 0‖ := by
  have hsq : ‖S t‖ ^ 2 = ‖S 0‖ ^ 2 := by
    refine eq_of_hasDerivWithinAt_zero_Ici (fun u ↦ ‖S u‖ ^ 2) (fun u hu ↦ ?_) ht
    have hd := HasDerivWithinAt.inner ℝ (h.hasDerivWithinAt_S hu) (h.hasDerivWithinAt_S hu)
    rw [show (fun s ↦ ⟪S s, S s⟫) = fun s ↦ ‖S s‖ ^ 2 from
      funext fun s ↦ real_inner_self_eq_norm_sq _] at hd
    rwa [inner_euclidCross_self, inner_euclidCross_self_left, add_zero] at hd
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

lemma IsBlochMBESol.mem_blochBall_of_initial (h : IsBlochMBESol P Ae M S)
    (h0 : S 0 ∈ blochBall) {t : ℝ} (ht : t ∈ Ici 0) : S t ∈ blochBall := by
  rw [mem_blochBall_iff, h.norm_S_const ht]; exact h0

/-- Real Maxwell equations `(A', B')` from `M(t) = A(t) + i B(t) / \Omega` (`\eqref{Max}`). -/
lemma isBlochMBESol_iff_ab (P : MBEParams) (Ae A B : ℝ → ℝ)
    (S : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsBlochMBESol P Ae (fun t ↦ P.maxwellAmp (A t) (B t)) S ↔
      ContinuousOn A (Ici 0) ∧ ContinuousOn B (Ici 0) ∧ ContinuousOn S (Ici 0) ∧
        ∀ t ∈ Ici 0, HasDerivWithinAt A (B t) (Ici 0) t ∧
          HasDerivWithinAt B (-P.Omega ^ 2 * A t - P.gamma * B t + P.c * (P.kappa * S t 1))
            (Ici 0) t ∧
          HasDerivWithinAt S (euclidCross (thetaVec P (P.couplingAmp (A t) (Ae t))) (S t))
            (Ici 0) t := by
  let M : ℝ → ℂ := fun t ↦ P.maxwellAmp (A t) (B t)
  have hM_re : ∀ t, (M t).re = A t := fun t ↦ P.maxwellAmp_re (A t) (B t)
  have hM_im : ∀ t, (M t).im = B t / P.Omega := fun t ↦ P.maxwellAmp_im (A t) (B t)
  have hcont_iff : ContinuousOn M (Ici 0) ↔ ContinuousOn A (Ici 0) ∧ ContinuousOn B (Ici 0) := by
    refine ⟨fun hM ↦ ⟨(Complex.continuous_re.comp_continuousOn hM).congr
      (fun t _ ↦ (hM_re t).symm), (continuousOn_const.mul
        (Complex.continuous_im.comp_continuousOn hM)).congr (fun t _ ↦ by
        change B t = P.Omega * (M t).im; rw [hM_im, mul_div_cancel₀ _ P.Omega_pos.ne'])⟩,
      fun ⟨hA, hB⟩ ↦ (Complex.continuous_ofReal.comp_continuousOn hA).add
        (((Complex.continuous_ofReal.comp_continuousOn hB).div_const _).mul continuousOn_const)⟩
  have hderiv_iff : ∀ t ∈ Ici 0, HasDerivWithinAt M (-Complex.I * (P.Omega : ℂ) * M t -
      Complex.I * (P.gamma : ℂ) * ((M t).im : ℂ) +
      Complex.I * (P.c : ℂ) * (P.kappa : ℂ) * ((S t 1 : ℝ) : ℂ) / (P.Omega : ℂ)) (Ici 0) t ↔
      HasDerivWithinAt A (B t) (Ici 0) t ∧
      HasDerivWithinAt B (-P.Omega ^ 2 * A t - P.gamma * B t + P.c * (P.kappa * S t 1))
        (Ici 0) t := by
    intro t _
    have hrhs : -Complex.I * (P.Omega : ℂ) * M t - Complex.I * (P.gamma : ℂ) * ((M t).im : ℂ) +
        Complex.I * (P.c : ℂ) * (P.kappa : ℂ) * ((S t 1 : ℝ) : ℂ) / (P.Omega : ℂ) =
        P.maxwellAmp (B t) (-P.Omega ^ 2 * A t - P.gamma * B t + P.c * (P.kappa * S t 1)) := by
      have hO : (P.Omega : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.Omega_pos.ne'
      rw [hM_im t]; simp only [M, MBEParams.maxwellAmp_def]; push_cast
      field_simp [hO, P.Omega_pos.ne']; linear_combination -(P.Omega * B t : ℂ) * Complex.I_sq
    refine ⟨fun hM ↦ ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hM).congr
        (fun u _ ↦ (hM_re u).symm) (hM_re t).symm |>.congr_deriv
        (by rw [hrhs, Complex.reCLM_apply, P.maxwellAmp_re]),
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hM).const_mul P.Omega).congr
        (fun u _ ↦ by
          change B u = P.Omega * (M u).im; rw [hM_im, mul_div_cancel₀ _ P.Omega_pos.ne'])
        (by change B t = P.Omega * (M t).im; rw [hM_im, mul_div_cancel₀ _ P.Omega_pos.ne'])
        |>.congr_deriv
        (by rw [hrhs, Complex.imCLM_apply, P.maxwellAmp_im, mul_div_cancel₀ _ P.Omega_pos.ne'])⟩,
      fun ⟨hA, hB⟩ ↦ by
        rw [hrhs]
        exact (hA.ofReal_comp.add
          (((hB.ofReal_comp).div_const (P.Omega : ℂ)).mul_const Complex.I)).congr
          (fun _ _ ↦ rfl) rfl⟩
  rw [isBlochMBESol_iff, hcont_iff]
  exact ⟨fun ⟨⟨hA, hB⟩, hS, hall⟩ ↦ ⟨hA, hB, hS, fun t ht ↦
      let ⟨hAt, hBt⟩ := (hderiv_iff t ht).mp (hall t ht).1
      ⟨hAt, hBt, by simpa only [MBEParams.maxwellAmp_re] using (hall t ht).2⟩⟩,
    fun ⟨hA, hB, hS, hall⟩ ↦ ⟨⟨hA, hB⟩, hS, fun t ht ↦
      ⟨(hderiv_iff t ht).mpr ⟨(hall t ht).1, (hall t ht).2.1⟩,
        by simpa only [MBEParams.maxwellAmp_re] using (hall t ht).2.2⟩⟩⟩

end BlochAccessors

private lemma isBlochMBESol_ab_of_vonNeumann_bloch {P : MBEParams} {omega1 : ℝ}
    {Ae A B : ℝ → ℝ} {S : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsVonNeumannMBESol P omega1 Ae A B (fun t ↦ densityMatrixOfBloch (S t))) :
    ContinuousOn A (Ici 0) ∧ ContinuousOn B (Ici 0) ∧ ContinuousOn S (Ici 0) ∧
      ∀ t ∈ Ici 0, HasDerivWithinAt A (B t) (Ici 0) t ∧
        HasDerivWithinAt B (-P.Omega ^ 2 * A t - P.gamma * B t + P.c * (P.kappa * S t 1))
          (Ici 0) t ∧
        HasDerivWithinAt S (euclidCross (thetaVec P (P.couplingAmp (A t) (Ae t))) (S t))
          (Ici 0) t := by
  refine ⟨h.continuousOn_A, h.continuousOn_B,
    (continuous_blochOfDensityMatrix.comp_continuousOn h.continuousOn_rho).congr
      (fun u _ ↦ (blochOfDensityMatrix_densityMatrixOfBloch (S u)).symm), fun t ht ↦ ?_⟩
  refine ⟨h.hasDerivWithinAt_A ht,
    by simpa only [densityCurrent_densityMatrixOfBloch] using h.hasDerivWithinAt_B ht, ?_⟩
  have hcomm : (-(Complex.I / (P.hbar : ℂ))) •
      (mbeHamiltonian P omega1 (P.couplingAmp (A t) (Ae t)) * densityMatrixOfBloch (S t) -
        densityMatrixOfBloch (S t) * mbeHamiltonian P omega1 (P.couplingAmp (A t) (Ae t))) =
      (1 / 2 : ℂ) • pauliLinearCombo
        (euclidCross (thetaVec P (P.couplingAmp (A t) (Ae t))) (S t)) := by
    rw [commutator_mbeHamiltonian_densityMatrixOfBloch, smul_smul]
    congr 1; field_simp [P.hbar_pos.ne']; simp [Complex.I_sq]
  have hρ := hasDerivWithinAt_blochOfDensityMatrix
    (matrix_hasDerivWithinAt_congr_deriv (h.hasDerivWithinAt_rho ht) hcomm)
  have hS' : blochCoordCLM ((1 / 2 : ℂ) • pauliLinearCombo
      (euclidCross (thetaVec P (P.couplingAmp (A t) (Ae t))) (S t))) =
      euclidCross (thetaVec P (P.couplingAmp (A t) (Ae t))) (S t) := by
    ext i; fin_cases i <;>
      simp [blochCoordCLM, TauCeti.pauliCoord_apply, pauliLinearCombo_eq_pauli, TauCeti.pauli_apply]
  rw [hS'] at hρ
  exact hρ.congr (fun u _ ↦ (blochOfDensityMatrix_densityMatrixOfBloch (S u)).symm)
    (blochOfDensityMatrix_densityMatrixOfBloch (S t)).symm

/-- Equivalence between `IsMBEDensitySol` and `IsBlochMBESol` when $S(0) \in \mathbb{B}$. -/
theorem isMBEDensitySol_iff_isBlochMBESol (P : MBEParams) (omega1 : ℝ) (Ae A B : ℝ → ℝ)
    (S : ℝ → EuclideanSpace ℝ (Fin 3)) (hS0 : S 0 ∈ blochBall) :
    IsMBEDensitySol P omega1 Ae A B (fun t ↦ densityMatrixOfBloch (S t)) ↔
      IsBlochMBESol P Ae (fun t ↦ P.maxwellAmp (A t) (B t)) S := by
  rw [isBlochMBESol_iff_ab]
  refine ⟨fun h ↦ isBlochMBESol_ab_of_vonNeumann_bloch h.1, fun ⟨hA, hB, hS, hode⟩ ↦ ?_⟩
  have hBloch : IsBlochMBESol P Ae (fun t ↦ P.maxwellAmp (A t) (B t)) S :=
    (isBlochMBESol_iff_ab P Ae A B S).mpr ⟨hA, hB, hS, hode⟩
  refine ⟨⟨hA, hB, continuous_densityMatrixOfBloch.comp_continuousOn hS, fun t ht ↦ ?_⟩,
    fun t ht ↦ ⟨densityMatrixOfBloch_isHermitian (S t), densityMatrixOfBloch_trace (S t),
      (densityMatrixOfBloch_posSemidef_iff (S t)).mpr (hBloch.mem_blochBall_of_initial hS0 ht)⟩⟩
  refine ⟨(hode t ht).1, by simpa only [densityCurrent_densityMatrixOfBloch] using (hode t ht).2.1,
    ?_⟩
  have hcomm : (-(Complex.I / (P.hbar : ℂ))) •
      (mbeHamiltonian P omega1 (P.couplingAmp (A t) (Ae t)) * densityMatrixOfBloch (S t) -
        densityMatrixOfBloch (S t) * mbeHamiltonian P omega1 (P.couplingAmp (A t) (Ae t))) =
      (1 / 2 : ℂ) • pauliLinearCombo
        (euclidCross (thetaVec P (P.couplingAmp (A t) (Ae t))) (S t)) := by
    rw [commutator_mbeHamiltonian_densityMatrixOfBloch, smul_smul]
    congr 1; field_simp [P.hbar_pos.ne']; simp [Complex.I_sq]
  exact matrix_hasDerivWithinAt_congr_deriv
    (hasDerivWithinAt_densityMatrixOfBloch (hode t ht).2.2) hcomm.symm

private lemma isVonNeumannMBESol_congr_rho {P : MBEParams} {omega1 : ℝ} {Ae A B : ℝ → ℝ}
    {ρ₁ ρ₂ : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (h : IsVonNeumannMBESol P omega1 Ae A B ρ₁)
    (heq : ∀ t ∈ Ici 0, ρ₁ t = ρ₂ t) : IsVonNeumannMBESol P omega1 Ae A B ρ₂ := by
  refine ⟨h.continuousOn_A, h.continuousOn_B,
    h.continuousOn_rho.congr (fun t ht ↦ (heq t ht).symm), fun t ht ↦
      ⟨h.hasDerivWithinAt_A ht, by simpa only [heq t ht] using h.hasDerivWithinAt_B ht,
        matrix_hasDerivWithinAt_congr_deriv
          (matrix_hasDerivWithinAt_congr (h.hasDerivWithinAt_rho ht) heq (heq t ht))
          (by rw [heq t ht])⟩⟩

/-- Every `IsVonNeumannMBESol` with density-matrix initial state satisfies `IsMBEDensitySol`. -/
theorem isMBEDensitySol_of_isVonNeumannMBESol_initial {P : MBEParams} {omega1 : ℝ}
    {Ae A B : ℝ → ℝ} {ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsVonNeumannMBESol P omega1 Ae A B ρ)
    (hH0 : (ρ 0).IsHermitian) (htr0 : (ρ 0).trace = 1) (hpos0 : (ρ 0).PosSemidef) :
    IsMBEDensitySol P omega1 Ae A B ρ := by
  let S : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ blochOfDensityMatrix (ρ t)
  have hHerm : ∀ t ∈ Ici 0, (ρ t).IsHermitian := fun _ ht ↦ h.isHermitian_of_initial hH0 ht
  have hTr : ∀ t ∈ Ici 0, (ρ t).trace = 1 := fun _ ht ↦ (h.trace_const ht).trans htr0
  have hρ_eq : ∀ t ∈ Ici 0, ρ t = densityMatrixOfBloch (S t) := fun t ht ↦
    (densityMatrixOfBloch_blochOfDensityMatrix (hHerm t ht) (hTr t ht)).symm
  have hS0 : S 0 ∈ blochBall := (blochOfDensityMatrix_mem_blochBall_iff hH0 htr0).mpr hpos0
  have hBloch : IsBlochMBESol P Ae (fun t ↦ P.maxwellAmp (A t) (B t)) S :=
    (isBlochMBESol_iff_ab P Ae A B S).mpr
      (isBlochMBESol_ab_of_vonNeumann_bloch (isVonNeumannMBESol_congr_rho h hρ_eq))
  refine ⟨h, fun t ht ↦ ⟨hHerm t ht, hTr t ht, ?_⟩⟩
  rw [hρ_eq t ht, densityMatrixOfBloch_posSemidef_iff]
  exact hBloch.mem_blochBall_of_initial hS0 ht

/-- Extract the Bloch representation `(M, S)` from any `IsMBEDensitySol`. -/
theorem IsMBEDensitySol.to_isBlochMBESol {P : MBEParams} {omega1 : ℝ}
    {Ae A B : ℝ → ℝ} {ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsMBEDensitySol P omega1 Ae A B ρ) :
    IsBlochMBESol P Ae (fun t ↦ P.maxwellAmp (A t) (B t)) (fun t ↦ blochOfDensityMatrix (ρ t)) ∧
      (∀ t ∈ Ici 0, blochOfDensityMatrix (ρ t) ∈ blochBall) ∧
      (∀ t ∈ Ici 0, ρ t = densityMatrixOfBloch (blochOfDensityMatrix (ρ t))) := by
  let S : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ blochOfDensityMatrix (ρ t)
  have hS0 : S 0 ∈ blochBall :=
    (blochOfDensityMatrix_mem_blochBall_iff (h.isHermitian le_rfl) (h.trace_eq_one le_rfl)).mpr
      (h.posSemidef le_rfl)
  have hρ_eq : ∀ t ∈ Ici 0, ρ t = densityMatrixOfBloch (S t) := fun t ht ↦
    (densityMatrixOfBloch_blochOfDensityMatrix (h.isHermitian ht) (h.trace_eq_one ht)).symm
  have hBloch : IsBlochMBESol P Ae (fun t ↦ P.maxwellAmp (A t) (B t)) S :=
    (isBlochMBESol_iff_ab P Ae A B S).mpr
      (isBlochMBESol_ab_of_vonNeumann_bloch (isVonNeumannMBESol_congr_rho h.1 hρ_eq))
  exact ⟨hBloch, fun t ht ↦ hBloch.mem_blochBall_of_initial hS0 ht, hρ_eq⟩

/-- Construct an `IsMBEDensitySol` from an `IsBlochMBESol` starting in `blochBall`. -/
theorem IsBlochMBESol.to_isMBEDensitySol {P : MBEParams} (omega1 : ℝ) {Ae : ℝ → ℝ}
    {M : ℝ → ℂ} {S : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsBlochMBESol P Ae M S) (hS0 : S 0 ∈ blochBall) :
    IsMBEDensitySol P omega1 Ae (fun t ↦ MBEParams.maxwellA (M t))
      (fun t ↦ P.maxwellB (M t)) (fun t ↦ densityMatrixOfBloch (S t)) := by
  have hM : (fun t ↦ P.maxwellAmp (MBEParams.maxwellA (M t)) (P.maxwellB (M t))) = M :=
    funext fun t ↦ P.maxwellAmp_maxwellA_maxwellB (M t)
  rw [isMBEDensitySol_iff_isBlochMBESol _ _ _ _ _ _ hS0, hM]; exact h

end EquationsAndEquivalence

end Papers.arxiv_2603_18772
