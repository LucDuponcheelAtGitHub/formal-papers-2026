module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Ferretti, Michel Mehrenberger,
   "Stability of the P_2 semi-Lagrangian scheme", arXiv:2610.19806,
   https://arxiv.org/abs/2610.19806. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Complex.Sqrt

/-!
# Symbol Matrix and Eigenvalue Bounds for the $\mathbb{P}_2$ Semi-Lagrangian Scheme

Formalization of Section 3.1 of Roberto Ferretti and Michel Mehrenberger,
"Stability of the $\mathbb{P}_2$ semi-Lagrangian scheme" (`arXiv:2610.19806`, v6),
covering the local quadratic Lagrange basis $L_0, L_1, L_2$, the circulant blocks
$A_0(\lambda), A_1(\lambda)$, the Fourier symbol matrix $\mathcal{A}_\omega(\lambda)$,
the discriminant bounds (Lemma 1), the eigenvalue separation and perturbation bounds
(Lemma 2), and the Schur–Cohn unit-disk spectral radius bound (Lemma 3), under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_19806

/-! ### Local $\mathbb{P}_2$ Lagrange Basis Polynomials -/

/-- The zeroth local $\mathbb{P}_2$ Lagrange basis polynomial on $[0, 2]$,
$L_0(t) = \frac{1}{2}(t - 1)(t - 2)$. -/
@[expose] noncomputable def lagrangeP2_0 (t : ℝ) : ℝ := (1 / 2 : ℝ) * (t - 1) * (t - 2)

/-- The first local $\mathbb{P}_2$ Lagrange basis polynomial on $[0, 2]$,
$L_1(t) = t(2 - t)$. -/
@[expose] def lagrangeP2_1 (t : ℝ) : ℝ := t * (2 - t)

/-- The second local $\mathbb{P}_2$ Lagrange basis polynomial on $[0, 2]$,
$L_2(t) = \frac{1}{2}t(t - 1)$. -/
@[expose] noncomputable def lagrangeP2_2 (t : ℝ) : ℝ := (1 / 2 : ℝ) * t * (t - 1)

theorem lagrangeP2_0_def : lagrangeP2_0 = fun t ↦ (1 / 2 : ℝ) * (t - 1) * (t - 2) := rfl

@[simp, grind =]
theorem lagrangeP2_0_apply (t : ℝ) : lagrangeP2_0 t = (1 / 2 : ℝ) * (t - 1) * (t - 2) := rfl

theorem lagrangeP2_1_def : lagrangeP2_1 = fun t ↦ t * (2 - t) := rfl

@[simp, grind =]
theorem lagrangeP2_1_apply (t : ℝ) : lagrangeP2_1 t = t * (2 - t) := rfl

theorem lagrangeP2_2_def : lagrangeP2_2 = fun t ↦ (1 / 2 : ℝ) * t * (t - 1) := rfl

@[simp, grind =]
theorem lagrangeP2_2_apply (t : ℝ) : lagrangeP2_2 t = (1 / 2 : ℝ) * t * (t - 1) := rfl

theorem lagrangeP2_0_zero : lagrangeP2_0 0 = 1 := by simp
theorem lagrangeP2_0_one : lagrangeP2_0 1 = 0 := by simp
theorem lagrangeP2_0_two : lagrangeP2_0 2 = 0 := by simp

theorem lagrangeP2_1_zero : lagrangeP2_1 0 = 0 := by simp
theorem lagrangeP2_1_one : lagrangeP2_1 1 = 1 := by simp; norm_num
theorem lagrangeP2_1_two : lagrangeP2_1 2 = 0 := by simp

theorem lagrangeP2_2_zero : lagrangeP2_2 0 = 0 := by simp
theorem lagrangeP2_2_one : lagrangeP2_2 1 = 0 := by simp
theorem lagrangeP2_2_two : lagrangeP2_2 2 = 1 := by simp; norm_num

/-- Partition of unity for the local $\mathbb{P}_2$ Lagrange basis polynomials. -/
theorem lagrangeP2_sum_eq_one (t : ℝ) :
    lagrangeP2_0 t + lagrangeP2_1 t + lagrangeP2_2 t = 1 := by
  simp; ring

/-- Reflection symmetry $L_0(2 - t) = L_2(t)$ on $[0, 2]$. -/
theorem lagrangeP2_0_two_sub (t : ℝ) : lagrangeP2_0 (2 - t) = lagrangeP2_2 t := by
  simp; ring

/-- Reflection symmetry $L_1(2 - t) = L_1(t)$ on $[0, 2]$. -/
theorem lagrangeP2_1_two_sub (t : ℝ) : lagrangeP2_1 (2 - t) = lagrangeP2_1 t := by
  simp; ring

/-- Reflection symmetry $L_2(2 - t) = L_0(t)$ on $[0, 2]$. -/
theorem lagrangeP2_2_two_sub (t : ℝ) : lagrangeP2_2 (2 - t) = lagrangeP2_0 t := by
  simp; ring

/-- Shift symmetry $L_0(1 - \lambda) = L_2(1 + \lambda)$ used for positive advection speed. -/
theorem lagrangeP2_0_one_sub (lam : ℝ) : lagrangeP2_0 (1 - lam) = lagrangeP2_2 (1 + lam) := by
  simp; ring

/-- Shift symmetry $L_1(1 - \lambda) = L_1(1 + \lambda)$ used for positive advection speed. -/
theorem lagrangeP2_1_one_sub (lam : ℝ) : lagrangeP2_1 (1 - lam) = lagrangeP2_1 (1 + lam) := by
  simp; ring

/-- Shift symmetry $L_2(1 - \lambda) = L_0(1 + \lambda)$ used for positive advection speed. -/
theorem lagrangeP2_2_one_sub (lam : ℝ) : lagrangeP2_2 (1 - lam) = lagrangeP2_0 (1 + lam) := by
  simp; ring

/-! ### Circulant Blocks $A_0(\lambda), A_1(\lambda)$ and Symbol Matrix $\mathcal{A}_\omega$ -/

/-- The diagonal $2 \times 2$ circulant block $A_0(\lambda)$ for $a < 0$, $0 \le \lambda \le 1$. -/
@[expose] noncomputable def blockA0 (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(lagrangeP2_0 lam : ℂ), (lagrangeP2_1 lam : ℂ)],
    ![(lagrangeP2_0 (1 + lam) : ℂ), (lagrangeP2_1 (1 + lam) : ℂ)]]

/-- The off-diagonal $2 \times 2$ circulant block $A_1(\lambda)$ for $a < 0$,
$0 \le \lambda \le 1$. -/
@[expose] noncomputable def blockA1 (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(lagrangeP2_2 lam : ℂ), 0], ![(lagrangeP2_2 (1 + lam) : ℂ), 0]]

/-- The Fourier symbol matrix
$\mathcal{A}_\omega(\lambda) = A_0(\lambda) + e^{i\omega} A_1(\lambda)$
of the $\mathbb{P}_2$ semi-Lagrangian scheme for $0 \le \lambda \le 1$. -/
@[expose] noncomputable def symbolMatrix (lam omega : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  blockA0 lam + Complex.exp (Complex.I * (omega : ℂ)) • blockA1 lam

theorem blockA0_def :
    blockA0 = fun lam ↦ Matrix.of ![![(lagrangeP2_0 lam : ℂ), (lagrangeP2_1 lam : ℂ)],
      ![(lagrangeP2_0 (1 + lam) : ℂ), (lagrangeP2_1 (1 + lam) : ℂ)]] := rfl

theorem blockA1_def :
    blockA1 = fun lam ↦ Matrix.of ![![(lagrangeP2_2 lam : ℂ), 0],
      ![(lagrangeP2_2 (1 + lam) : ℂ), 0]] := rfl

theorem symbolMatrix_def :
    symbolMatrix = fun (lam omega : ℝ) ↦
      blockA0 lam + Complex.exp (Complex.I * (omega : ℂ)) • blockA1 lam := rfl

@[simp]
theorem blockA0_apply_zero_zero (lam : ℝ) : blockA0 lam 0 0 = (lagrangeP2_0 lam : ℂ) := rfl

@[simp]
theorem blockA0_apply_zero_one (lam : ℝ) : blockA0 lam 0 1 = (lagrangeP2_1 lam : ℂ) := rfl

@[simp]
theorem blockA0_apply_one_zero (lam : ℝ) : blockA0 lam 1 0 = (lagrangeP2_0 (1 + lam) : ℂ) := rfl

@[simp]
theorem blockA0_apply_one_one (lam : ℝ) : blockA0 lam 1 1 = (lagrangeP2_1 (1 + lam) : ℂ) := rfl

@[simp]
theorem blockA1_apply_zero_zero (lam : ℝ) : blockA1 lam 0 0 = (lagrangeP2_2 lam : ℂ) := rfl

@[simp]
theorem blockA1_apply_zero_one (lam : ℝ) : blockA1 lam 0 1 = 0 := rfl

@[simp]
theorem blockA1_apply_one_zero (lam : ℝ) : blockA1 lam 1 0 = (lagrangeP2_2 (1 + lam) : ℂ) := rfl

@[simp]
theorem blockA1_apply_one_one (lam : ℝ) : blockA1 lam 1 1 = 0 := rfl

@[simp]
theorem symbolMatrix_apply_zero_zero (lam omega : ℝ) :
    symbolMatrix lam omega 0 0 =
      (lagrangeP2_0 lam : ℂ) + Complex.exp (Complex.I * (omega : ℂ)) * (lagrangeP2_2 lam : ℂ) :=
  rfl

@[simp]
theorem symbolMatrix_apply_zero_one (lam omega : ℝ) :
    symbolMatrix lam omega 0 1 = (lagrangeP2_1 lam : ℂ) := by
  simp [symbolMatrix_def]

@[simp]
theorem symbolMatrix_apply_one_zero (lam omega : ℝ) :
    symbolMatrix lam omega 1 0 =
      (lagrangeP2_0 (1 + lam) : ℂ) +
        Complex.exp (Complex.I * (omega : ℂ)) * (lagrangeP2_2 (1 + lam) : ℂ) :=
  rfl

@[simp]
theorem symbolMatrix_apply_one_one (lam omega : ℝ) :
    symbolMatrix lam omega 1 1 = (lagrangeP2_1 (1 + lam) : ℂ) := by
  simp [symbolMatrix_def]

/-- Trace of the symbol matrix $\mathcal{A}_\omega(\lambda)$. -/
@[simp]
theorem symbolMatrix_trace (lam omega : ℝ) :
    Matrix.trace (symbolMatrix lam omega) =
      2 - 2 * (lam : ℂ) +
        (1 - Complex.exp (Complex.I * (omega : ℂ))) * ((lam : ℂ) * (1 - (lam : ℂ)) / 2) := by
  simp only [Matrix.trace_fin_two, symbolMatrix_apply_zero_zero, symbolMatrix_apply_one_one,
    lagrangeP2_0_apply, lagrangeP2_1_apply, lagrangeP2_2_apply]
  push_cast
  ring

/-- Shifted trace $T = \mathrm{Tr}(\mathcal{A}_\omega(\lambda)) - 2 = 2\lambda(tp - 1)$
with $t = (1 - \lambda)/4$ and $p = 1 - e^{i\omega}$. -/
theorem symbolMatrix_trace_sub_two (lam omega : ℝ) :
    Matrix.trace (symbolMatrix lam omega) - 2 =
      2 * (lam : ℂ) *
        (((1 - (lam : ℂ)) / 4) * (1 - Complex.exp (Complex.I * (omega : ℂ))) - 1) := by
  rw [symbolMatrix_trace]
  ring

/-- Determinant of the symbol matrix $\mathcal{A}_\omega(\lambda)$. -/
@[simp]
theorem symbolMatrix_det (lam omega : ℝ) :
    Matrix.det (symbolMatrix lam omega) =
      1 - 2 * (lam : ℂ) +
        (1 - Complex.exp (Complex.I * (omega : ℂ))) / 2 * (lam : ℂ) * ((lam : ℂ) + 1) := by
  simp only [Matrix.det_fin_two, symbolMatrix_apply_zero_zero, symbolMatrix_apply_zero_one,
    symbolMatrix_apply_one_zero, symbolMatrix_apply_one_one, lagrangeP2_0_apply,
    lagrangeP2_1_apply, lagrangeP2_2_apply]
  push_cast
  ring

/-- At Courant number $\lambda = 0$, $\mathcal{A}_\omega(0) = I_2$. -/
@[simp]
theorem symbolMatrix_zero (omega : ℝ) : symbolMatrix 0 omega = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp; norm_num

/-! ### Discriminant $\Delta$ and Lemma 1 -/

/-- Discriminant $\Delta = ((\mathcal{A}_\omega)_{11} - (\mathcal{A}_\omega)_{22})^2 +
4(\mathcal{A}_\omega)_{21}(\mathcal{A}_\omega)_{12}$ of the characteristic polynomial of
$\mathcal{A}_\omega(\lambda)$. -/
@[expose] noncomputable def symbolDiscriminant (lam omega : ℝ) : ℂ :=
  (symbolMatrix lam omega 0 0 - symbolMatrix lam omega 1 1) ^ 2 +
    4 * symbolMatrix lam omega 1 0 * symbolMatrix lam omega 0 1

theorem symbolDiscriminant_def :
    symbolDiscriminant = fun lam omega ↦
      (symbolMatrix lam omega 0 0 - symbolMatrix lam omega 1 1) ^ 2 +
        4 * symbolMatrix lam omega 1 0 * symbolMatrix lam omega 0 1 := rfl

@[simp, grind =]
theorem symbolDiscriminant_apply (lam omega : ℝ) :
    symbolDiscriminant lam omega =
      (symbolMatrix lam omega 0 0 - symbolMatrix lam omega 1 1) ^ 2 +
        4 * symbolMatrix lam omega 1 0 * symbolMatrix lam omega 0 1 := rfl

/-- Canonical compact form of the discriminant $\Delta$:
$\Delta = 4\lambda^2 \left(\left(1 + \frac{\lambda - 1}{4}(1 - e^{i\omega})\right)^2 -
1 + e^{i\omega}\right)$. -/
theorem symbolDiscriminant_eq_compact (lam omega : ℝ) :
    symbolDiscriminant lam omega =
      4 * (lam : ℂ) ^ 2 *
        ((1 + ((lam : ℂ) - 1) / 4 * (1 - Complex.exp (Complex.I * (omega : ℂ)))) ^ 2 -
          1 + Complex.exp (Complex.I * (omega : ℂ))) := by
  simp only [symbolDiscriminant_apply, symbolMatrix_apply_zero_zero, symbolMatrix_apply_zero_one,
    symbolMatrix_apply_one_zero, symbolMatrix_apply_one_one, lagrangeP2_0_apply,
    lagrangeP2_1_apply, lagrangeP2_2_apply]
  push_cast
  ring

private lemma unit_sub_exp_normSq_properties (omega : ℝ) :
    let p : ℂ := 1 - Complex.exp (Complex.I * (omega : ℂ))
    Complex.normSq p = 2 * p.re ∧
      0 ≤ Complex.normSq p ∧ Complex.normSq p ≤ 4 ∧
      p.re = Complex.normSq p / 2 ∧
      p.im ^ 2 = Complex.normSq p - (Complex.normSq p / 2) ^ 2 := by
  intro p
  have h1p : Complex.normSq (1 - p) = 1 := by
    have he : 1 - p = Complex.exp (Complex.I * (omega : ℂ)) := by simp [p]
    rw [he, Complex.normSq_eq_norm_sq, Complex.norm_exp_I_mul_ofReal, one_pow]
  have hns1p : Complex.normSq (1 - p) = 1 - 2 * p.re + Complex.normSq p := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  have hns : Complex.normSq p = 2 * p.re := by linarith
  have hnonneg : 0 ≤ Complex.normSq p := Complex.normSq_nonneg p
  have hsq : p.re ^ 2 ≤ Complex.normSq p := by
    simp only [Complex.normSq_apply]
    nlinarith
  have hle4 : Complex.normSq p ≤ 4 := by nlinarith
  have hre : p.re = Complex.normSq p / 2 := by linarith
  have him : p.im ^ 2 = Complex.normSq p - (Complex.normSq p / 2) ^ 2 := by
    simp only [Complex.normSq_apply] at hre ⊢
    nlinarith
  exact ⟨hns, hnonneg, hle4, hre, him⟩

private lemma discriminant_factor_normSq_sub_one (t : ℝ) (omega : ℝ) :
    let p : ℂ := 1 - Complex.exp (Complex.I * (omega : ℂ))
    let B : ℂ := (1 - (t : ℂ) * p) ^ 2 - p
    let u : ℝ := Complex.normSq p
    Complex.normSq B - 1 = (2 * (t + 1) + (t - 2) * t ^ 2 * u) * t * u := by
  intro p B u
  obtain ⟨_, _, _, hre, him⟩ := unit_sub_exp_normSq_properties omega
  have hre_p : p.re = u / 2 := hre
  have him_p : p.im ^ 2 = u - (u / 2) ^ 2 := him
  have hB : Complex.normSq B - 1 =
      ((1 - t * p.re) ^ 2 - p.re) ^ 2 - 1 +
        ((-2 * (1 - t * p.re) * t - 1) ^ 2 - 2 * ((1 - t * p.re) ^ 2 - p.re) * t ^ 2) *
          p.im ^ 2 +
        t ^ 4 * (p.im ^ 2) ^ 2 := by
    simp only [B, Complex.normSq_apply, sq, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hB, hre_p, him_p]
  ring

private lemma discriminant_factor_normSq_bounds {t u : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) (hu0 : 0 ≤ u) (hu4 : u ≤ 4) :
    0 ≤ (2 * (t + 1) + (t - 2) * t ^ 2 * u) * t * u ∧
      (2 * (t + 1) + (t - 2) * t ^ 2 * u) * t * u ≤ 33 / 16 := by
  refine ⟨?_, ?_⟩
  · have htu : t * u ≤ 1 := by nlinarith
    have ht2u : t ^ 2 * u ≤ 1 / 4 := by
      calc t ^ 2 * u = t * (t * u) := by ring
        _ ≤ (1 / 4) * 1 := by nlinarith
        _ = 1 / 4 := by norm_num
    have hinner : 0 ≤ 2 * (t + 1) + (t - 2) * t ^ 2 * u := by nlinarith
    exact mul_nonneg (mul_nonneg hinner ht0) hu0
  · have h4u : 0 ≤ 4 - u := by linarith
    have ht2_le : t ^ 2 ≤ 1 / 16 := by nlinarith
    have hmono : 0 ≤ 2 * (t + 1) + (t - 2) * t ^ 2 * (4 + u) := by
      have h1 : (2 - t) * t ^ 2 ≤ 2 * (1 / 16) := by nlinarith
      have h2 : (2 - t) * t ^ 2 * (4 + u) ≤ 2 * (1 / 16) * 8 := by nlinarith
      linarith
    have hstep1 :
        (2 * (t + 1) + (t - 2) * t ^ 2 * u) * t * u ≤
          (2 * (t + 1) + (t - 2) * t ^ 2 * 4) * t * 4 := by
      have hdiff :
          (2 * (t + 1) + (t - 2) * t ^ 2 * 4) * t * 4 -
            (2 * (t + 1) + (t - 2) * t ^ 2 * u) * t * u =
          (4 - u) * t * (2 * (t + 1) + (t - 2) * t ^ 2 * (4 + u)) := by ring
      have : 0 ≤ (4 - u) * t * (2 * (t + 1) + (t - 2) * t ^ 2 * (4 + u)) :=
        mul_nonneg (mul_nonneg h4u ht0) hmono
      linarith
    have hstep2 : (2 * (t + 1) + (t - 2) * t ^ 2 * 4) * t * 4 ≤ 33 / 16 := by
      have h14t : 0 ≤ 1 - 4 * t := by linarith
      have hpoly : 0 ≤ 33 + 4 * t - 112 * t ^ 2 + 64 * t ^ 3 := by
        have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
        nlinarith
      have hfac :
          33 / 16 - (2 * (t + 1) + (t - 2) * t ^ 2 * 4) * t * 4 =
            (1 - 4 * t) * (33 + 4 * t - 112 * t ^ 2 + 64 * t ^ 3) / 16 := by ring
      have : 0 ≤ (1 - 4 * t) * (33 + 4 * t - 112 * t ^ 2 + 64 * t ^ 3) / 16 := by
        positivity
      linarith
    linarith

/-- **Lemma 1**: For $\lambda \in [0, 1]$ and $\omega \in \mathbb{R}$,
the discriminant $\Delta$ of $\mathcal{A}_\omega(\lambda)$ satisfies
$4\lambda^2 \le |\Delta| \le 7\lambda^2$. -/
theorem lemma1_discriminant_bounds {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (omega : ℝ) :
    4 * lam ^ 2 ≤ ‖symbolDiscriminant lam omega‖ ∧
      ‖symbolDiscriminant lam omega‖ ≤ 7 * lam ^ 2 := by
  set t : ℝ := (1 - lam) / 4
  set p : ℂ := 1 - Complex.exp (Complex.I * (omega : ℂ))
  set B : ℂ := (1 - (t : ℂ) * p) ^ 2 - p
  have hdelta : symbolDiscriminant lam omega = 4 * (lam : ℂ) ^ 2 * B := by
    rw [symbolDiscriminant_eq_compact]
    simp only [t, p, B]
    push_cast
    ring
  have hnorm_delta : ‖symbolDiscriminant lam omega‖ = 4 * lam ^ 2 * ‖B‖ := by
    rw [hdelta, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hlam.1]
  have ht0 : 0 ≤ t := by simp only [t]; linarith [hlam.2]
  have ht1 : t ≤ 1 / 4 := by simp only [t]; linarith [hlam.1]
  obtain ⟨_, hu0, hu4, _, _⟩ := unit_sub_exp_normSq_properties omega
  have hB_diff := discriminant_factor_normSq_sub_one t omega
  have hB_bnds := discriminant_factor_normSq_bounds ht0 ht1 hu0 hu4
  have hnsB : Complex.normSq B = ‖B‖ ^ 2 := Complex.normSq_eq_norm_sq B
  have hB_sq_lo : 1 ≤ ‖B‖ ^ 2 := by linarith [hB_bnds.1]
  have hB_sq_hi : ‖B‖ ^ 2 ≤ (7 / 4 : ℝ) ^ 2 := by linarith [hB_bnds.2]
  have hB_lo : 1 ≤ ‖B‖ := by nlinarith [norm_nonneg B]
  have hB_hi : ‖B‖ ≤ 7 / 4 := by nlinarith [norm_nonneg B]
  rw [hnorm_delta]
  have hlam2 : 0 ≤ 4 * lam ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · calc 4 * lam ^ 2 = 4 * lam ^ 2 * 1 := by ring
      _ ≤ 4 * lam ^ 2 * ‖B‖ := mul_le_mul_of_nonneg_left hB_lo hlam2
  · calc 4 * lam ^ 2 * ‖B‖ ≤ 4 * lam ^ 2 * (7 / 4) := mul_le_mul_of_nonneg_left hB_hi hlam2
      _ = 7 * lam ^ 2 := by ring

/-! ### Eigenvalues $\rho_1, \rho_2$ of $\mathcal{A}_\omega$ and Lemma 2 -/

/-- Principal complex square root $\delta = \sqrt{\Delta}$ of the discriminant. -/
@[expose] noncomputable def symbolDiscriminantSqrt (lam omega : ℝ) : ℂ :=
  Complex.sqrt (symbolDiscriminant lam omega)

theorem symbolDiscriminantSqrt_def :
    symbolDiscriminantSqrt = fun lam omega ↦ Complex.sqrt (symbolDiscriminant lam omega) := rfl

@[simp]
theorem symbolDiscriminantSqrt_sq (lam omega : ℝ) :
    symbolDiscriminantSqrt lam omega ^ 2 = symbolDiscriminant lam omega :=
  Complex.sq_sqrt (symbolDiscriminant lam omega)

theorem norm_symbolDiscriminantSqrt (lam omega : ℝ) :
    ‖symbolDiscriminantSqrt lam omega‖ = Real.sqrt ‖symbolDiscriminant lam omega‖ := by
  have hsq : ‖symbolDiscriminantSqrt lam omega‖ ^ 2 = ‖symbolDiscriminant lam omega‖ := by
    rw [← norm_pow, symbolDiscriminantSqrt_sq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- First eigenvalue
$\rho_1(\lambda, \omega) = (\mathrm{Tr}(\mathcal{A}_\omega) - \sqrt{\Delta})/2$. -/
@[expose] noncomputable def symbolRoot1 (lam omega : ℝ) : ℂ :=
  (Matrix.trace (symbolMatrix lam omega) - symbolDiscriminantSqrt lam omega) / 2

/-- Second eigenvalue
$\rho_2(\lambda, \omega) = (\mathrm{Tr}(\mathcal{A}_\omega) + \sqrt{\Delta})/2$. -/
@[expose] noncomputable def symbolRoot2 (lam omega : ℝ) : ℂ :=
  (Matrix.trace (symbolMatrix lam omega) + symbolDiscriminantSqrt lam omega) / 2

theorem symbolRoot1_def :
    symbolRoot1 = fun lam omega ↦
      (Matrix.trace (symbolMatrix lam omega) - symbolDiscriminantSqrt lam omega) / 2 := rfl

theorem symbolRoot2_def :
    symbolRoot2 = fun lam omega ↦
      (Matrix.trace (symbolMatrix lam omega) + symbolDiscriminantSqrt lam omega) / 2 := rfl

@[simp]
theorem symbolRoot1_add_symbolRoot2 (lam omega : ℝ) :
    symbolRoot1 lam omega + symbolRoot2 lam omega = Matrix.trace (symbolMatrix lam omega) := by
  simp only [symbolRoot1_def, symbolRoot2_def]
  ring

@[simp]
theorem symbolRoot1_mul_symbolRoot2 (lam omega : ℝ) :
    symbolRoot1 lam omega * symbolRoot2 lam omega = Matrix.det (symbolMatrix lam omega) := by
  simp only [symbolRoot1_def, symbolRoot2_def]
  calc
    (Matrix.trace (symbolMatrix lam omega) - symbolDiscriminantSqrt lam omega) / 2 *
        ((Matrix.trace (symbolMatrix lam omega) + symbolDiscriminantSqrt lam omega) / 2)
      = (Matrix.trace (symbolMatrix lam omega) ^ 2 -
          symbolDiscriminantSqrt lam omega ^ 2) / 4 := by ring
    _ = (Matrix.trace (symbolMatrix lam omega) ^ 2 - symbolDiscriminant lam omega) / 4 := by
        rw [symbolDiscriminantSqrt_sq]
    _ = Matrix.det (symbolMatrix lam omega) := by
        simp only [Matrix.trace_fin_two, Matrix.det_fin_two, symbolDiscriminant_apply]
        ring

@[simp]
theorem symbolRoot2_sub_symbolRoot1 (lam omega : ℝ) :
    symbolRoot2 lam omega - symbolRoot1 lam omega = symbolDiscriminantSqrt lam omega := by
  simp only [symbolRoot1_def, symbolRoot2_def]
  ring

/-- Factorization of the characteristic polynomial of $\mathcal{A}_\omega(\lambda)$
over $\mathbb{C}$. -/
theorem charpoly_symbolMatrix_eval (lam omega : ℝ) (z : ℂ) :
    (symbolMatrix lam omega).charpoly.eval z =
      (z - symbolRoot1 lam omega) * (z - symbolRoot2 lam omega) := by
  rw [Matrix.charpoly_fin_two]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  rw [← symbolRoot1_add_symbolRoot2 lam omega, ← symbolRoot1_mul_symbolRoot2 lam omega]
  ring

/-- Both $\rho_1$ and $\rho_2$ are roots of the characteristic polynomial of $\mathcal{A}_\omega$,
and every root is equal to $\rho_1$ or $\rho_2$. -/
theorem isRoot_charpoly_symbolMatrix (lam omega : ℝ) :
    (symbolMatrix lam omega).charpoly.eval (symbolRoot1 lam omega) = 0 ∧
      (symbolMatrix lam omega).charpoly.eval (symbolRoot2 lam omega) = 0 ∧
      ∀ z : ℂ, (symbolMatrix lam omega).charpoly.eval z = 0 →
        z = symbolRoot1 lam omega ∨ z = symbolRoot2 lam omega := by
  refine ⟨?_, ?_, ?_⟩
  · rw [charpoly_symbolMatrix_eval, sub_self, zero_mul]
  · rw [charpoly_symbolMatrix_eval, sub_self, mul_zero]
  · intro z hz
    rw [charpoly_symbolMatrix_eval, mul_eq_zero] at hz
    rcases hz with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (sub_eq_zero.mp h2)

/-- Eigenvalue separation bounds $2\lambda \le |\rho_2 - \rho_1| \le \sqrt{7}\lambda$. -/
theorem norm_symbolRoot2_sub_symbolRoot1_bounds {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (omega : ℝ) :
    2 * lam ≤ ‖symbolRoot2 lam omega - symbolRoot1 lam omega‖ ∧
      ‖symbolRoot2 lam omega - symbolRoot1 lam omega‖ ≤ Real.sqrt 7 * lam := by
  rw [symbolRoot2_sub_symbolRoot1, norm_symbolDiscriminantSqrt]
  obtain ⟨hlo, hhi⟩ := lemma1_discriminant_bounds hlam omega
  refine ⟨?_, ?_⟩
  · calc 2 * lam = Real.sqrt (4 * lam ^ 2) := by
          rw [show (4 : ℝ) * lam ^ 2 = (2 * lam) ^ 2 by ring, Real.sqrt_sq (by linarith [hlam.1])]
      _ ≤ Real.sqrt ‖symbolDiscriminant lam omega‖ := Real.sqrt_le_sqrt hlo
  · calc Real.sqrt ‖symbolDiscriminant lam omega‖ ≤ Real.sqrt (7 * lam ^ 2) :=
          Real.sqrt_le_sqrt hhi
      _ = Real.sqrt 7 * lam := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hlam.1]

/-- **Lemma 2**: For $\lambda \in [0, 1]$ and $\omega \in \mathbb{R}$,
the eigenvalues $\rho_1, \rho_2$ of $\mathcal{A}_\omega$ are simple when $\lambda \in (0, 1]$ and
satisfy $|\rho_j - 1| \le \frac{2 + \sqrt{7}}{2}\lambda$ for $j = 1, 2$. -/
theorem lemma2_eigenvalues_simple_and_bound {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (omega : ℝ) :
    (0 < lam → symbolRoot1 lam omega ≠ symbolRoot2 lam omega) ∧
      ‖symbolRoot1 lam omega - 1‖ ≤ (2 + Real.sqrt 7) / 2 * lam ∧
      ‖symbolRoot2 lam omega - 1‖ ≤ (2 + Real.sqrt 7) / 2 * lam := by
  obtain ⟨hsep_lo, hsep_hi⟩ := norm_symbolRoot2_sub_symbolRoot1_bounds hlam omega
  rw [symbolRoot2_sub_symbolRoot1] at hsep_lo hsep_hi
  have hsimple : 0 < lam → symbolRoot1 lam omega ≠ symbolRoot2 lam omega := by
    intro hpos heq
    have hzero : ‖symbolDiscriminantSqrt lam omega‖ = 0 := by
      rw [← symbolRoot2_sub_symbolRoot1 lam omega, heq, sub_self, norm_zero]
    linarith
  set t : ℝ := (1 - lam) / 4
  set p : ℂ := 1 - Complex.exp (Complex.I * (omega : ℂ))
  have ht0 : 0 ≤ t := by simp only [t]; linarith [hlam.2]
  have ht1 : t ≤ 1 / 4 := by simp only [t]; linarith [hlam.1]
  obtain ⟨_, hu0, _, hre, him⟩ := unit_sub_exp_normSq_properties omega
  have hre_p : p.re = Complex.normSq p / 2 := hre
  have him_p : p.im ^ 2 = Complex.normSq p - (Complex.normSq p / 2) ^ 2 := him
  have h1tp_ns : Complex.normSq (1 - (t : ℂ) * p) ≤ 1 := by
    have hcalc : Complex.normSq (1 - (t : ℂ) * p) =
        1 - t * (1 - t) * Complex.normSq p := by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
      rw [hre_p]
      calc
        (1 - (t * (Complex.normSq p / 2) - 0 * p.im)) *
            (1 - (t * (Complex.normSq p / 2) - 0 * p.im)) +
          (0 - (t * p.im + 0 * (Complex.normSq p / 2))) *
            (0 - (t * p.im + 0 * (Complex.normSq p / 2)))
          = 1 - t * Complex.normSq p + t ^ 2 * (Complex.normSq p / 2) ^ 2 +
              t ^ 2 * p.im ^ 2 := by ring
        _ = 1 - t * Complex.normSq p + t ^ 2 * (Complex.normSq p / 2) ^ 2 +
              t ^ 2 * (Complex.normSq p - (Complex.normSq p / 2) ^ 2) := by rw [him_p]
        _ = 1 - t * (1 - t) * Complex.normSq p := by ring
    rw [hcalc]
    have hnonneg : 0 ≤ t * (1 - t) * Complex.normSq p := by
      have : 0 ≤ 1 - t := by linarith
      positivity
    linarith
  have h1tp_norm : ‖1 - (t : ℂ) * p‖ ≤ 1 := by
    have hsq : ‖1 - (t : ℂ) * p‖ ^ 2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      exact h1tp_ns
    nlinarith [norm_nonneg (1 - (t : ℂ) * p)]
  have hT_norm : ‖Matrix.trace (symbolMatrix lam omega) - 2‖ ≤ 2 * lam := by
    rw [symbolMatrix_trace_sub_two]
    have hfac :
        2 * (lam : ℂ) *
          (((1 - (lam : ℂ)) / 4) * (1 - Complex.exp (Complex.I * (omega : ℂ))) - 1) =
        -(2 * (lam : ℂ) * (1 - (t : ℂ) * p)) := by
      simp only [t, p]
      push_cast
      ring
    rw [hfac, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hlam.1]
    nlinarith [hlam.1]
  have hroot1 :
      symbolRoot1 lam omega - 1 =
        ((Matrix.trace (symbolMatrix lam omega) - 2) - symbolDiscriminantSqrt lam omega) / 2 := by
    simp only [symbolRoot1_def]
    ring
  have hroot2 :
      symbolRoot2 lam omega - 1 =
        ((Matrix.trace (symbolMatrix lam omega) - 2) + symbolDiscriminantSqrt lam omega) / 2 := by
    simp only [symbolRoot2_def]
    ring
  refine ⟨hsimple, ?_, ?_⟩
  · rw [hroot1, norm_div, Complex.norm_ofNat]
    have htri := norm_sub_le (Matrix.trace (symbolMatrix lam omega) - 2)
      (symbolDiscriminantSqrt lam omega)
    linarith
  · rw [hroot2, norm_div, Complex.norm_ofNat]
    have htri := norm_add_le (Matrix.trace (symbolMatrix lam omega) - 2)
      (symbolDiscriminantSqrt lam omega)
    linarith

/-! ### Quadratic Schur–Cohn Identity and Lemma 3 -/

/-- Algebraic identity underlying the quadratic Schur–Cohn criterion:
$(1 - |ab|^2)^2 - |a + b - (\bar{a} + \bar{b})ab|^2 = (1 - |a|^2)(1 - |b|^2)|1 - \bar{a}b|^2$. -/
theorem schur_cohn_quadratic_identity (a b : ℂ) :
    (1 - Complex.normSq (a * b)) ^ 2 -
        Complex.normSq (a + b - (star a + star b) * (a * b)) =
      (1 - Complex.normSq a) * (1 - Complex.normSq b) * Complex.normSq (1 - star a * b) := by
  simp only [Complex.normSq_apply, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im]
  ring

private lemma schur_cohn_det_and_disc_interior {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (omega : ℝ) (hp_ne : (1 : ℂ) - Complex.exp (Complex.I * (omega : ℂ)) ≠ 0) :
    let a : ℂ := symbolRoot1 lam omega
    let b : ℂ := symbolRoot2 lam omega
    0 < 1 - Complex.normSq (a * b) ∧
      0 < (1 - Complex.normSq (a * b)) ^ 2 -
        Complex.normSq (a + b - (star a + star b) * (a * b)) := by
  intro a b
  set p : ℂ := 1 - Complex.exp (Complex.I * (omega : ℂ))
  set u : ℝ := Complex.normSq p
  obtain ⟨_, _, hu4, hre, him⟩ := unit_sub_exp_normSq_properties omega
  have hu0 : 0 < u := Complex.normSq_pos.mpr hp_ne
  have hre_p : p.re = u / 2 := hre
  have him_p : p.im ^ 2 = u - (u / 2) ^ 2 := him
  have hab_sum : a + b = 2 * (1 - (lam : ℂ)) + p * ((lam : ℂ) * (1 - (lam : ℂ)) / 2) := by
    simp only [a, b, p, symbolRoot1_add_symbolRoot2, symbolMatrix_trace]
    ring
  have hab_prod : a * b = 1 - 2 * (lam : ℂ) + p / 2 * (lam : ℂ) * ((lam : ℂ) + 1) := by
    simp only [a, b, p, symbolRoot1_mul_symbolRoot2, symbolMatrix_det]
  have hdet_id :
      1 - Complex.normSq (a * b) =
        4 * lam * (1 - lam) * (1 - (lam + 1) * (2 - lam) / 16 * u) := by
    have hcalc :
        1 - Complex.normSq (a * b) =
          1 - (1 - 2 * lam + p.re / 2 * lam * (lam + 1)) ^ 2 -
            p.im ^ 2 * (lam ^ 2 * (lam + 1) ^ 2 / 4) := by
      rw [hab_prod]
      simp only [Complex.normSq_apply, sq, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [hcalc, hre_p, him_p]
    ring
  have hY_ns :
      Complex.normSq (a + b - (star a + star b) * (a * b)) =
        lam ^ 2 * (1 - lam) ^ 2 *
          ((4 - u / 4 * (2 + lam * (1 + lam))) ^ 2 + lam ^ 2 * u * (4 - u)) := by
    have hY_eq :
        a + b - (star a + star b) * (a * b) =
          (a + b) - star (a + b) * (a * b) := by
      rw [star_add]
    have hcalc :
        Complex.normSq (a + b - (star a + star b) * (a * b)) =
          lam ^ 2 * (1 - lam) ^ 2 *
            ((4 - p.re - (p.re ^ 2 + p.im ^ 2) * (lam * (1 + lam) / 4)) ^ 2 +
              4 * lam ^ 2 * p.im ^ 2) := by
      rw [hY_eq, hab_sum, hab_prod]
      simp only [Complex.normSq_apply, sq, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re,
        Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [hcalc, hre_p, him_p]
    ring
  refine ⟨?_, ?_⟩
  · rw [hdet_id]
    have hquad : (lam + 1) * (2 - lam) ≤ 3 := by nlinarith
    have hfac : 0 < 1 - (lam + 1) * (2 - lam) / 16 * u := by nlinarith
    have hlam_prod : 0 < 4 * lam * (1 - lam) := by nlinarith
    exact mul_pos hlam_prod hfac
  · rw [hdet_id, hY_ns]
    have hdiff :
        (4 * lam * (1 - lam) * (1 - (lam + 1) * (2 - lam) / 16 * u)) ^ 2 -
          lam ^ 2 * (1 - lam) ^ 2 *
            ((4 - u / 4 * (2 + lam * (1 + lam))) ^ 2 + lam ^ 2 * u * (4 - u)) =
        (1 / 4 : ℝ) * lam ^ 4 * (1 - lam) ^ 2 * (2 - lam) * u ^ 2 := by ring
    rw [hdiff]
    have h2lam : 0 < 2 - lam := by linarith
    positivity

/-- **Lemma 3**: For all $\omega \in \mathbb{R}$ and $\lambda \in [0, 1]$,
the eigenvalues $\rho_1, \rho_2$ of $\mathcal{A}_\omega$ satisfy $|\rho_j| \le 1$ ($j = 1, 2$). -/
theorem lemma3_eigenvalues_modulus_le_one {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (omega : ℝ) :
    ‖symbolRoot1 lam omega‖ ≤ 1 ∧ ‖symbolRoot2 lam omega‖ ≤ 1 := by
  rcases eq_or_lt_of_le hlam.1 with rfl | hlam0
  · have hdisc : symbolDiscriminant 0 omega = 0 := by
      rw [symbolDiscriminant_eq_compact]
      simp
    have hsqrt : symbolDiscriminantSqrt 0 omega = 0 := by
      rw [symbolDiscriminantSqrt_def]
      dsimp only
      rw [hdisc, Complex.sqrt_zero]
    have hr1 : symbolRoot1 0 omega = 1 := by
      simp [symbolRoot1_def, hsqrt]
    have hr2 : symbolRoot2 0 omega = 1 := by
      simp [symbolRoot2_def, hsqrt]
    rw [hr1, hr2, norm_one]
    exact ⟨le_rfl, le_rfl⟩
  rcases eq_or_lt_of_le hlam.2 with rfl | hlam1
  · have htr : Matrix.trace (symbolMatrix 1 omega) = 0 := by simp
    have hdisc : symbolDiscriminant 1 omega = 4 * Complex.exp (Complex.I * (omega : ℂ)) := by
      rw [symbolDiscriminant_eq_compact]
      push_cast
      ring
    have hr1_sq : symbolRoot1 1 omega ^ 2 = Complex.exp (Complex.I * (omega : ℂ)) := by
      simp only [symbolRoot1_def, htr]
      calc ((0 - symbolDiscriminantSqrt 1 omega) / 2) ^ 2
        _ = symbolDiscriminantSqrt 1 omega ^ 2 / 4 := by ring
        _ = symbolDiscriminant 1 omega / 4 := by rw [symbolDiscriminantSqrt_sq]
        _ = Complex.exp (Complex.I * (omega : ℂ)) := by rw [hdisc]; ring
    have hr2_sq : symbolRoot2 1 omega ^ 2 = Complex.exp (Complex.I * (omega : ℂ)) := by
      simp only [symbolRoot2_def, htr]
      calc ((0 + symbolDiscriminantSqrt 1 omega) / 2) ^ 2
        _ = symbolDiscriminantSqrt 1 omega ^ 2 / 4 := by ring
        _ = symbolDiscriminant 1 omega / 4 := by rw [symbolDiscriminantSqrt_sq]
        _ = Complex.exp (Complex.I * (omega : ℂ)) := by rw [hdisc]; ring
    have hn1 : ‖symbolRoot1 1 omega‖ ^ 2 = 1 := by
      rw [← norm_pow, hr1_sq, Complex.norm_exp_I_mul_ofReal]
    have hn2 : ‖symbolRoot2 1 omega‖ ^ 2 = 1 := by
      rw [← norm_pow, hr2_sq, Complex.norm_exp_I_mul_ofReal]
    refine ⟨?_, ?_⟩ <;>
      nlinarith [norm_nonneg (symbolRoot1 1 omega), norm_nonneg (symbolRoot2 1 omega)]
  by_cases hp_eq : (1 : ℂ) - Complex.exp (Complex.I * (omega : ℂ)) = 0
  · have he : Complex.exp (Complex.I * (omega : ℂ)) = 1 := (sub_eq_zero.mp hp_eq).symm
    have htr : Matrix.trace (symbolMatrix lam omega) = 2 - 2 * (lam : ℂ) := by
      rw [symbolMatrix_trace, he]
      ring
    have hdisc : symbolDiscriminant lam omega = 4 * (lam : ℂ) ^ 2 := by
      rw [symbolDiscriminant_eq_compact, he]
      ring
    have hsqrt : symbolDiscriminantSqrt lam omega = 2 * (lam : ℂ) := by
      rw [symbolDiscriminantSqrt_def]
      dsimp only
      rw [hdisc]
      have hcast : (4 : ℂ) * (lam : ℂ) ^ 2 = (((2 * lam) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.sqrt_eq_real_add_ite]
      simp only [Complex.ofReal_re, Complex.ofReal_im, le_refl, ↓reduceIte, sub_self,
        zero_div, Real.sqrt_zero, Complex.ofReal_zero, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg (2 * lam))]
      rw [show ((2 * lam) ^ 2 + (2 * lam) ^ 2) / 2 = (2 * lam) ^ 2 by ring,
        Real.sqrt_sq (by linarith : 0 ≤ 2 * lam)]
      push_cast
      ring
    have hr1 : symbolRoot1 lam omega = 1 - 2 * (lam : ℂ) := by
      simp only [symbolRoot1_def, htr, hsqrt]
      ring
    have hr2 : symbolRoot2 lam omega = 1 := by
      simp only [symbolRoot2_def, htr, hsqrt]
      ring
    refine ⟨?_, ?_⟩
    · rw [hr1]
      have hcast : (1 : ℂ) - 2 * (lam : ℂ) = ((1 - 2 * lam : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hlam.1, hlam.2]
    · rw [hr2, norm_one]
  · set a : ℂ := symbolRoot1 lam omega
    set b : ℂ := symbolRoot2 lam omega
    obtain ⟨hdet_pos, hsc_pos⟩ := schur_cohn_det_and_disc_interior hlam0 hlam1 omega hp_eq
    rw [schur_cohn_quadratic_identity a b] at hsc_pos
    have h1ab_nonneg : 0 ≤ Complex.normSq (1 - star a * b) := Complex.normSq_nonneg _
    have hprod_pos : 0 < (1 - Complex.normSq a) * (1 - Complex.normSq b) := by
      by_contra hle
      push Not at hle
      have : (1 - Complex.normSq a) * (1 - Complex.normSq b) *
          Complex.normSq (1 - star a * b) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle h1ab_nonneg
      linarith
    have hns_prod_lt : Complex.normSq a * Complex.normSq b < 1 := by
      rw [← Complex.normSq_mul]
      linarith
    have ha_lt : Complex.normSq a < 1 := by
      by_contra ha_ge
      push Not at ha_ge
      have hb_lt : Complex.normSq b < 1 := by
        by_contra hb_ge
        push Not at hb_ge
        nlinarith [Complex.normSq_nonneg a, Complex.normSq_nonneg b]
      have : (1 - Complex.normSq a) * (1 - Complex.normSq b) ≤ 0 := by nlinarith
      linarith
    have hb_lt : Complex.normSq b < 1 := by
      by_contra hb_ge
      push Not at hb_ge
      have : (1 - Complex.normSq a) * (1 - Complex.normSq b) ≤ 0 := by nlinarith
      linarith
    rw [Complex.normSq_eq_norm_sq] at ha_lt hb_lt
    refine ⟨?_, ?_⟩
    · nlinarith [norm_nonneg a]
    · nlinarith [norm_nonneg b]

end Papers.arxiv_2610_19806
