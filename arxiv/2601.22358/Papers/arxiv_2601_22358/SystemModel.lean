module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "Capacity of
   Two-User Wireless Systems Aided by Movable Signals", arXiv:2601.22358 (v2),
   https://arxiv.org/abs/2601.22358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring

/-!
# Two-User Movable-Signal Wireless System and LoS ULA Channel Model

This module formalizes the uplink multiple access channel (MAC), downlink broadcast channel (BC),
and far-field line-of-sight (LoS) uniform linear array (ULA) channel model of Nerini and Clerckx
(`arXiv:2601.22358v2`, Section 2).

## Main declarations

- `Papers.arxiv_2601_22358.antennaCoord`: coordinate of the `n`-th ULA antenna element along the
  array axis centered at the origin.
- `Papers.arxiv_2601_22358.userAntennaDistance`: far-field distance from user `k` to antenna `n`.
- `Papers.arxiv_2601_22358.uplinkChannel` and `Papers.arxiv_2601_22358.downlinkChannel`:
  frequency-dependent LoS channel vectors under uplink-downlink reciprocity.
- `Papers.arxiv_2601_22358.uplinkChannelMatrix` and
  `Papers.arxiv_2601_22358.downlinkChannelMatrix`: two-user stacked channel matrices.
- `Papers.arxiv_2601_22358.uplinkReceivedSignal` and
  `Papers.arxiv_2601_22358.downlinkReceivedSignal`: linear additive-noise input-output relations.
- `Papers.arxiv_2601_22358.uplinkChannel_conjTranspose_mul_self`: unit-modulus norm identity
  `\mathbf{h}_{ul,k}^H \mathbf{h}_{ul,k} = N`.
- `Papers.arxiv_2601_22358.uplinkChannel_inner_factorization`: exponential sum factorization of
  `\mathbf{h}_{ul,2}^H \mathbf{h}_{ul,1}`.

## Source correspondence

- `main.tex`, Section `\label{sec:model}` and Figure
  `\label{fig:system}` (`arXiv:2601.22358v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_22358

open Complex Real Matrix Finset

/-- Coordinate along the array axis of the `n`-th antenna (`0`-indexed `n : Fin N`, corresponding
to 1-based index `n + 1`) in an `N`-element uniform linear array centered at the origin with
element spacing `dA`. -/
noncomputable def antennaCoord (N : ℕ) (dA : ℝ) (n : Fin N) : ℝ :=
  (((n : ℕ) + 1 : ℝ) - ((N : ℝ) + 1) / 2) * dA

/-- Unapplied definitional equality for `antennaCoord`. -/
theorem antennaCoord_def :
    antennaCoord = fun N dA (n : Fin N) ↦ (((n : ℕ) + 1 : ℝ) - ((N : ℝ) + 1) / 2) * dA := by
  unfold antennaCoord
  rfl

/-- Evaluation lemma for `antennaCoord`. -/
@[simp]
theorem antennaCoord_apply (N : ℕ) (dA : ℝ) (n : Fin N) :
    antennaCoord N dA n = (((n : ℕ) + 1 : ℝ) - ((N : ℝ) + 1) / 2) * dA := by
  unfold antennaCoord
  rfl

/-- Far-field distance from a user at center distance `d` and boresight angle `θ` to the `n`-th
antenna of an `N`-element uniform linear array with spacing `dA`. -/
noncomputable def userAntennaDistance (N : ℕ) (dA d θ : ℝ) (n : Fin N) : ℝ :=
  d - antennaCoord N dA n * Real.sin θ

/-- Unapplied definitional equality for `userAntennaDistance`. -/
theorem userAntennaDistance_def :
    userAntennaDistance =
      fun N dA d θ (n : Fin N) ↦ d - antennaCoord N dA n * Real.sin θ := by
  unfold userAntennaDistance
  rfl

/-- Evaluation lemma for `userAntennaDistance`. -/
@[simp]
theorem userAntennaDistance_apply (N : ℕ) (dA d θ : ℝ) (n : Fin N) :
    userAntennaDistance N dA d θ n = d - antennaCoord N dA n * Real.sin θ := by
  unfold userAntennaDistance
  rfl

/-- Carrier wavelength `\lambda = c / f` associated with propagation speed `c` and operating
frequency `f`. -/
noncomputable def wavelength (c f : ℝ) : ℝ :=
  c / f

/-- Unapplied definitional equality for `wavelength`. -/
theorem wavelength_def : wavelength = fun c f ↦ c / f := by
  unfold wavelength
  rfl

/-- Evaluation lemma for `wavelength`. -/
@[simp]
theorem wavelength_apply (c f : ℝ) : wavelength c f = c / f := by
  unfold wavelength
  rfl

/-- Uplink line-of-sight channel vector `\mathbf{h}_{ul,k} \in \mathbb{C}^{N \times 1}` between
a single-antenna user at distance `d` and angle `θ` and an `N`-antenna uniform linear array with
spacing `dA` at carrier frequency `f` and propagation speed `c`. -/
noncomputable def uplinkChannel (N : ℕ) (c f dA d θ : ℝ) : Matrix (Fin N) (Fin 1) ℂ :=
  Matrix.of fun n _ ↦
    Complex.exp (-(Complex.I * (((2 * Real.pi / wavelength c f) *
      userAntennaDistance N dA d θ n : ℝ) : ℂ)))

/-- Entry evaluation lemma for `uplinkChannel`. -/
@[simp]
theorem uplinkChannel_apply (N : ℕ) (c f dA d θ : ℝ) (n : Fin N) :
    uplinkChannel N c f dA d θ n 0 =
      Complex.exp (-(Complex.I * (((2 * Real.pi / wavelength c f) *
        userAntennaDistance N dA d θ n : ℝ) : ℂ))) := by
  unfold uplinkChannel
  rfl

/-- Downlink line-of-sight channel row vector `\mathbf{h}_{dl,k} \in \mathbb{C}^{1 \times N}`
obtained from the uplink channel by channel reciprocity `\mathbf{h}_{dl,k} = \mathbf{h}_{ul,k}^T`.
-/
noncomputable def downlinkChannel (N : ℕ) (c f dA d θ : ℝ) : Matrix (Fin 1) (Fin N) ℂ :=
  (uplinkChannel N c f dA d θ)ᵀ

/-- Definitional equality for `downlinkChannel` via uplink-downlink reciprocity. -/
theorem downlinkChannel_def (N : ℕ) (c f dA d θ : ℝ) :
    downlinkChannel N c f dA d θ = (uplinkChannel N c f dA d θ)ᵀ := by
  unfold downlinkChannel
  rfl

/-- Two-user stacked uplink channel matrix `\mathbf{H}_{ul} = [\mathbf{h}_{ul,1}, \mathbf{h}_{ul,2}]
\in \mathbb{C}^{N \times 2}`. -/
noncomputable def uplinkChannelMatrix
    (N : ℕ) (c f dA d₁ θ₁ d₂ θ₂ : ℝ) : Matrix (Fin N) (Fin 2) ℂ :=
  Matrix.of fun n k ↦
    if k = 0 then uplinkChannel N c f dA d₁ θ₁ n 0 else uplinkChannel N c f dA d₂ θ₂ n 0

/-- Entry evaluation lemma for `uplinkChannelMatrix` on user 1 (`k = 0`). -/
@[simp]
theorem uplinkChannelMatrix_apply_zero (N : ℕ) (c f dA d₁ θ₁ d₂ θ₂ : ℝ) (n : Fin N) :
    uplinkChannelMatrix N c f dA d₁ θ₁ d₂ θ₂ n 0 = uplinkChannel N c f dA d₁ θ₁ n 0 := by
  unfold uplinkChannelMatrix
  rfl

/-- Entry evaluation lemma for `uplinkChannelMatrix` on user 2 (`k = 1`). -/
@[simp]
theorem uplinkChannelMatrix_apply_one (N : ℕ) (c f dA d₁ θ₁ d₂ θ₂ : ℝ) (n : Fin N) :
    uplinkChannelMatrix N c f dA d₁ θ₁ d₂ θ₂ n 1 = uplinkChannel N c f dA d₂ θ₂ n 0 := by
  unfold uplinkChannelMatrix
  rfl

/-- Two-user stacked downlink channel matrix
`\mathbf{H}_{dl} = [\mathbf{h}_{dl,1}^T, \mathbf{h}_{dl,2}^T]^T \in \mathbb{C}^{2 \times N}`. -/
noncomputable def downlinkChannelMatrix
    (N : ℕ) (c f dA d₁ θ₁ d₂ θ₂ : ℝ) : Matrix (Fin 2) (Fin N) ℂ :=
  Matrix.of fun k n ↦
    if k = 0 then downlinkChannel N c f dA d₁ θ₁ 0 n else downlinkChannel N c f dA d₂ θ₂ 0 n

/-- Entry evaluation lemma for `downlinkChannelMatrix` on user 1 (`k = 0`). -/
@[simp]
theorem downlinkChannelMatrix_apply_zero (N : ℕ) (c f dA d₁ θ₁ d₂ θ₂ : ℝ) (n : Fin N) :
    downlinkChannelMatrix N c f dA d₁ θ₁ d₂ θ₂ 0 n = downlinkChannel N c f dA d₁ θ₁ 0 n := by
  unfold downlinkChannelMatrix
  rfl

/-- Entry evaluation lemma for `downlinkChannelMatrix` on user 2 (`k = 1`). -/
@[simp]
theorem downlinkChannelMatrix_apply_one (N : ℕ) (c f dA d₁ θ₁ d₂ θ₂ : ℝ) (n : Fin N) :
    downlinkChannelMatrix N c f dA d₁ θ₁ d₂ θ₂ 1 n = downlinkChannel N c f dA d₂ θ₂ 0 n := by
  unfold downlinkChannelMatrix
  rfl

/-- Uplink multiple access channel received signal vector
`\mathbf{y}_{ul} = \mathbf{h}_{ul,1} x_{ul,1} + \mathbf{h}_{ul,2} x_{ul,2} + \mathbf{n}_{ul}`. -/
noncomputable def uplinkReceivedSignal
    (N : ℕ) (c f dA d₁ θ₁ d₂ θ₂ : ℝ) (x₁ x₂ : ℂ) (nVec : Matrix (Fin N) (Fin 1) ℂ) :
    Matrix (Fin N) (Fin 1) ℂ :=
  x₁ • uplinkChannel N c f dA d₁ θ₁ + x₂ • uplinkChannel N c f dA d₂ θ₂ + nVec

/-- Unapplied definitional equality for `uplinkReceivedSignal`. -/
theorem uplinkReceivedSignal_def :
    uplinkReceivedSignal = fun N c f dA d₁ θ₁ d₂ θ₂ x₁ x₂ nVec ↦
      x₁ • uplinkChannel N c f dA d₁ θ₁ + x₂ • uplinkChannel N c f dA d₂ θ₂ + nVec := by
  unfold uplinkReceivedSignal
  rfl

/-- Downlink broadcast channel received scalar signal `y_{dl,k} = \mathbf{h}_{dl,k} \mathbf{x}_{dl}
+ n_{dl,k}` at a single-antenna user. -/
noncomputable def downlinkReceivedSignal
    (N : ℕ) (c f dA d θ : ℝ) (xVec : Matrix (Fin N) (Fin 1) ℂ) (noise : ℂ) : ℂ :=
  (downlinkChannel N c f dA d θ * xVec) 0 0 + noise

/-- Unapplied definitional equality for `downlinkReceivedSignal`. -/
theorem downlinkReceivedSignal_def :
    downlinkReceivedSignal = fun N c f dA d θ xVec noise ↦
      (downlinkChannel N c f dA d θ * xVec) 0 0 + noise := by
  unfold downlinkReceivedSignal
  rfl

/-- Each entry of `uplinkChannel` lies on the unit circle. -/
theorem norm_uplinkChannel_apply (N : ℕ) (c f dA d θ : ℝ) (n : Fin N) :
    ‖uplinkChannel N c f dA d θ n 0‖ = 1 := by
  simp only [uplinkChannel_apply]
  have h : -(Complex.I * (((2 * Real.pi / wavelength c f) *
      userAntennaDistance N dA d θ n : ℝ) : ℂ)) =
      (((-(2 * Real.pi / wavelength c f * userAntennaDistance N dA d θ n)) : ℝ) : ℂ) *
        Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Conjugate-transpose inner product of a single user's uplink channel vector equals `N`, i.e.,
`\mathbf{h}_{ul,k}^H \mathbf{h}_{ul,k} = N \mathbf{I}_1`. -/
theorem uplinkChannel_conjTranspose_mul_self (N : ℕ) (c f dA d θ : ℝ) :
    (uplinkChannel N c f dA d θ)ᴴ * uplinkChannel N c f dA d θ =
      (N : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  fin_cases i
  fin_cases j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, Fin.zero_eta]
  have hterm : ∀ n : Fin N,
      star (uplinkChannel N c f dA d θ n 0) * uplinkChannel N c f dA d θ n 0 = 1 := by
    intro n
    rw [star_def, Complex.conj_mul', norm_uplinkChannel_apply]
    norm_num
  rw [Finset.sum_congr rfl fun n _ ↦ hterm n]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Downlink channel squared norm identity `\mathbf{h}_{dl,k} \mathbf{h}_{dl,k}^H = N \mathbf{I}_1`
by uplink-downlink reciprocity. -/
theorem downlinkChannel_mul_conjTranspose_self (N : ℕ) (c f dA d θ : ℝ) :
    downlinkChannel N c f dA d θ * (downlinkChannel N c f dA d θ)ᴴ =
      (N : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  fin_cases i
  fin_cases j
  have h := congrFun (congrFun (uplinkChannel_conjTranspose_mul_self N c f dA d θ) 0) 0
  rw [downlinkChannel_def]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h ⊢
  simpa [mul_comm] using h

/-- Reciprocity identity relating the downlink and uplink cross-channel inner products:
`\mathbf{h}_{dl,1} \mathbf{h}_{dl,2}^H = \mathbf{h}_{ul,2}^H \mathbf{h}_{ul,1}`. -/
theorem downlinkChannel_mul_conjTranspose_eq (N : ℕ) (c f dA d₁ θ₁ d₂ θ₂ : ℝ) :
    downlinkChannel N c f dA d₁ θ₁ * (downlinkChannel N c f dA d₂ θ₂)ᴴ =
      (uplinkChannel N c f dA d₂ θ₂)ᴴ * uplinkChannel N c f dA d₁ θ₁ := by
  ext i j
  fin_cases i
  fin_cases j
  rw [downlinkChannel_def, downlinkChannel_def]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, mul_comm]

/-- Exponential-sum factorization of the uplink cross-channel inner product
`\mathbf{h}_{ul,2}^H \mathbf{h}_{ul,1}`: factoring out a nonzero unit-modulus phase prefactor leaves
`\sum_{n=0}^{N-1} \exp(j (2\pi / \lambda) n d_A (\sin \theta_1 - \sin \theta_2))`. -/
theorem uplinkChannel_inner_factorization (N : ℕ) (c f dA d₁ θ₁ d₂ θ₂ : ℝ) :
    ∃ α : ℝ,
      ((uplinkChannel N c f dA d₂ θ₂)ᴴ * uplinkChannel N c f dA d₁ θ₁) 0 0 =
        Complex.exp (Complex.I * (α : ℂ)) *
          ∑ n ∈ Finset.range N,
            Complex.exp (Complex.I *
              (((2 * Real.pi / wavelength c f) * (n : ℝ) * dA *
                (Real.sin θ₁ - Real.sin θ₂) : ℝ) : ℂ)) := by
  let k : ℝ := 2 * Real.pi / wavelength c f
  let shift : ℝ := ((N : ℝ) + 1) / 2
  refine ⟨k * (d₂ - d₁ + shift * dA * (Real.sin θ₂ - Real.sin θ₁) +
    dA * (Real.sin θ₁ - Real.sin θ₂)), ?_⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_def, uplinkChannel_apply,
    userAntennaDistance_apply, antennaCoord_apply]
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  have hconj : ∀ x : ℝ,
      (starRingEnd ℂ) (Complex.exp (-(Complex.I * (x : ℂ)))) =
        Complex.exp (Complex.I * (x : ℂ)) := by
    intro x
    rw [← Complex.exp_conj]
    simp [Complex.conj_I]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hconj, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hreal :
      k * (d₂ - (((n : ℕ) + 1 : ℝ) - shift) * dA * Real.sin θ₂) +
        -(2 * Real.pi / wavelength c f *
          (d₁ - (((n : ℕ) + 1 : ℝ) - ((N : ℝ) + 1) / 2) * dA * Real.sin θ₁)) =
      k * (d₂ - d₁ + shift * dA * (Real.sin θ₂ - Real.sin θ₁) +
        dA * (Real.sin θ₁ - Real.sin θ₂)) +
        2 * Real.pi / wavelength c f * (n : ℝ) * dA * (Real.sin θ₁ - Real.sin θ₂) := by
    dsimp only [k, shift]
    ring
  calc
    Complex.I * ↑(k * (d₂ - (((n : ℕ) + 1 : ℝ) - shift) * dA * Real.sin θ₂)) +
        -(Complex.I * ↑(2 * Real.pi / wavelength c f *
          (d₁ - (((n : ℕ) + 1 : ℝ) - ((N : ℝ) + 1) / 2) * dA * Real.sin θ₁))) =
      Complex.I * ↑(k * (d₂ - (((n : ℕ) + 1 : ℝ) - shift) * dA * Real.sin θ₂) +
        -(2 * Real.pi / wavelength c f *
          (d₁ - (((n : ℕ) + 1 : ℝ) - ((N : ℝ) + 1) / 2) * dA * Real.sin θ₁))) := by
      push_cast
      ring
    _ = Complex.I * ↑(k * (d₂ - d₁ + shift * dA * (Real.sin θ₂ - Real.sin θ₁) +
          dA * (Real.sin θ₁ - Real.sin θ₂)) +
          2 * Real.pi / wavelength c f * (n : ℝ) * dA * (Real.sin θ₁ - Real.sin θ₂)) := by
      rw [hreal]
    _ = Complex.I * ↑(k * (d₂ - d₁ + shift * dA * (Real.sin θ₂ - Real.sin θ₁) +
          dA * (Real.sin θ₁ - Real.sin θ₂))) +
        Complex.I * ↑(2 * Real.pi / wavelength c f * (n : ℝ) * dA *
          (Real.sin θ₁ - Real.sin θ₂)) := by
      push_cast
      ring

end Papers.arxiv_2601_22358
