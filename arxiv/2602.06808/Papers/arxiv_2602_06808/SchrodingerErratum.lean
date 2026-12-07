module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Liu Liu, Limin Xu, and Zhenyi Zhu,
"Dynamical low-rank approximation for the semiclassical Schrödinger equation with uncertainties",
arXiv:2602.06808 (v2), https://arxiv.org/abs/2602.06808.
Original paper copyright (c) 2026 Liu Liu, Limin Xu, and Zhenyi Zhu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2602_06808.SchrodingerKStepUniq
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Erratum 3 Witness: Sign Discrepancy in Algorithm 2 on the 1D Quantum Harmonic Oscillator

This module completes the continuous quantum harmonic oscillator (QHO) witness for the $S$-step
sign discrepancy in Algorithm 2 (`DLR.tex`, line 451) of `arXiv:2602.06808v2`. Combining the
finite-energy $K$-step PDE uniqueness and scalar ODE uniqueness theorems from
`Papers.«arxiv-2602.06808».SchrodingerKStepUniq` with the QHO ground-state data from
`Papers.«arxiv-2602.06808».SchrodingerQHO`, we prove:

1. Existence of valid finite-energy printed (`sgn = -1`) and repaired (`sgn = 1`) Algorithm 2
   steps starting from `(qhoGroundX, 1, qhoGroundW)` for every `dt ≥ 0`.
2. Gauge-invariant characterization of **every** finite-energy step output `(X₁, S₁, W₁)`
   regardless of the Gram–Schmidt phase choices: the printed Algorithm 2 yields
   $e^{+i \Delta t / 2} \psi_0$ (propagating backward in time and strictly disagreeing with
   `qhoExactSol dt` for all $\Delta t \in (0, 2\pi)$), whereas the repaired sign reproduces
   `qhoExactSol dt`.
3. As $\Delta t \to 0^+$, any finite-energy printed step family has first-order slope
   $-F(\psi_0) \neq \mathcal{P}(\psi_0) F(\psi_0)$ at $(0, 0)$.

All statements are proved in Lean under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.06808».schrodingerUnconvPrinted_qho_step_exists`,
  `Papers.«arxiv-2602.06808».schrodingerUnconvRepaired_qho_step_exists`: existence of valid
  finite-energy printed and repaired Algorithm 2 steps from `(qhoGroundX, 1, qhoGroundW)`.
* `Papers.«arxiv-2602.06808».schrodingerUnconv_erratum_qho`: full Erratum 3 theorem combining
  exactness, existence, gauge-invariant finite-energy uniqueness, strict disagreement on `(0, 2π)`,
  and wrong-sign `Δt → 0⁺` slope.

## Source correspondence

* `DLR.tex`, Algorithm 2 (`\label{alg: UI_integrator_Schrodinger}`,
  line 451): `IsSchrodingerUnconvPrintedStep` vs. `IsSchrodingerUnconvRepairedStep` analyzed via
  `schrodingerUnconv_erratum_qho`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal ComplexConjugate Topology InnerProductSpace

namespace Papers.arxiv_2602_06808

/-! ### 1. Gauge-invariant step characterization for signed Algorithm 2 on the 1D QHO -/

private lemma qho_unconv_step_characterization (sgn : ℝ) {dt : ℝ} (hdt : 0 ≤ dt)
    {X_n1 : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ} {S_n1 : Matrix (Fin 1) (Fin 1) ℂ}
    {W_n1 : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ}
    {K : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ} {S_hat S_tilde : Matrix (Fin 1) (Fin 1) ℂ}
    {L : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ} {S : ℝ → Matrix (Fin 1) (Fin 1) ℂ}
    (hK0 : ∀ j x, K 0 j x = ∑ i : Fin 1, qhoGroundX i x * (1 : Matrix (Fin 1) (Fin 1) ℂ) i j)
    (hK_cd : ∀ t ∈ Set.Icc 0 dt, ∀ j, ContDiff ℝ 2 (K t j))
    (hK_ode : ∀ t ∈ Set.Icc 0 dt, ∀ j x, HasDerivAt (fun s ↦ K s j x)
      ((1 / (Complex.I * (1 : ℂ))) * ∑ l : Fin 1,
        (-(((1 ^ 2 / 2 : ℝ) : ℂ) * (if j = l then 1 else 0) * Laplacian.laplacian (K t l) x) +
          schrodingerKCoeff gaussDensity1D qhoPotential qhoGroundW x j l * K t l x)) t)
    (hX_orth : IsSpatialOrthonormal X_n1)
    (hK1 : ∀ j x, K dt j x = ∑ i : Fin 1, X_n1 i x * S_hat i j)
    (hL0 : ∀ i ξ, L 0 i ξ = ∑ j : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℂ) i j * qhoGroundW j ξ)
    (hL_ode : ∀ t ∈ Set.Icc 0 dt, ∀ i ξ, HasDerivAt (fun s ↦ L s i ξ)
      ((1 / (Complex.I * (1 : ℂ))) * ∑ l : Fin 1,
        (-(((1 ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff qhoGroundX i l) +
          schrodingerLCoeff qhoPotential qhoGroundX ξ i l) * L t l ξ) t)
    (hW_orth : IsRandomOrthonormal gaussDensity1D W_n1)
    (hL1 : ∀ i ξ, L dt i ξ = ∑ j : Fin 1, S_tilde i j * W_n1 j ξ)
    (hS0 : ∀ i j, S 0 i j = ∑ k : Fin 1, ∑ l : Fin 1,
      spatialInner (qhoGroundX k) (X_n1 i) * (1 : Matrix (Fin 1) (Fin 1) ℂ) k l *
        randomInner gaussDensity1D (qhoGroundW l) (W_n1 j))
    (hS_ode : ∀ t ∈ Set.Icc 0 dt, ∀ i j, HasDerivAt (fun s ↦ S s i j)
      ((sgn : ℂ) * (1 / (Complex.I * (1 : ℂ))) * ∑ l : Fin 1, ∑ k : Fin 1,
        (-(((1 ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff X_n1 i l *
            (if k = j then 1 else 0)) +
          schrodingerPotentialTensor gaussDensity1D qhoPotential X_n1 W_n1 i l j k) *
        S t l k) t)
    (hSn1 : S_n1 = S dt)
    (hK_fe : IsFiniteEnergyQHO_KStep 0 dt (fun t x ↦ K t 0 x)) :
    lowRankEval X_n1 S_n1 W_n1 =
      fun x ξ ↦ Complex.exp (-(sgn : ℂ) * Complex.I * (dt : ℂ) / 2) *
        lowRankEval qhoGroundX 1 qhoGroundW x ξ := by
  have hK_eq := schrodingerKStep_qho_unique_of_energy hdt 1 (K := fun t x ↦ K t 0 x)
    (fun x ↦ by simpa using hK0 0 x) (fun t ht ↦ hK_cd t ht 0)
    (fun t ht x ↦ by
      have hk := hK_ode t ht 0 x
      simpa only [Fin.sum_univ_one, ↓reduceIte, mul_one, schrodingerKCoeff_qhoGroundW] using hk)
    hK_fe
  have hKdt : ∀ x, K dt 0 x = Complex.exp (-Complex.I * (dt : ℂ) / 2) * qhoGroundX 0 x :=
    fun x ↦ by simpa using hK_eq dt ⟨hdt, le_rfl⟩ x
  have hK1_pt : ∀ x, X_n1 0 x * S_hat 0 0 =
      Complex.exp (-Complex.I * (dt : ℂ) / 2) * qhoGroundX 0 x := fun x ↦ by
    have h := hK1 0 x
    simp only [Fin.sum_univ_one] at h
    exact h.symm.trans (hKdt x)
  have hShat_unit : S_hat 0 0 * star (S_hat 0 0) = 1 := by
    have hs1 : spatialInner (fun x ↦ X_n1 0 x * S_hat 0 0) (fun x ↦ X_n1 0 x * S_hat 0 0) =
        S_hat 0 0 * star (S_hat 0 0) := by
      have heq : (fun x ↦ X_n1 0 x * S_hat 0 0) = S_hat 0 0 • X_n1 0 := by
        ext x; simp [smul_eq_mul, mul_comm]
      rw [heq, spatialInner_smul_left, spatialInner_smul_right, hX_orth.2 0 0]
      simp
    have hs2 : spatialInner (fun x ↦ Complex.exp (-Complex.I * (dt : ℂ) / 2) * qhoGroundX 0 x)
        (fun x ↦ Complex.exp (-Complex.I * (dt : ℂ) / 2) * qhoGroundX 0 x) = 1 := by
      have heq : (fun x ↦ Complex.exp (-Complex.I * (dt : ℂ) / 2) * qhoGroundX 0 x) =
          Complex.exp (-Complex.I * (dt : ℂ) / 2) • qhoGroundX 0 := rfl
      have harg : -Complex.I * (dt : ℂ) / 2 = ((-dt / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hnorm : Complex.exp (-Complex.I * (dt : ℂ) / 2) *
          star (Complex.exp (-Complex.I * (dt : ℂ) / 2)) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, harg,
          Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
      rw [heq, spatialInner_smul_left, spatialInner_smul_right]
      simp only [isSpatialOrthonormal_qhoGroundX.2 0 0, ↓reduceIte, mul_one]
      exact hnorm
    rw [funext hK1_pt] at hs1; exact hs1.symm.trans hs2
  have hShat_ne : S_hat 0 0 ≠ 0 := fun h0 ↦ by simp [h0] at hShat_unit
  let α₁ : ℂ := Complex.exp (-Complex.I * (dt : ℂ) / 2) * (S_hat 0 0)⁻¹
  have hX_eq : X_n1 = fun _ ↦ α₁ • qhoGroundX 0 := by
    ext i x; fin_cases i
    change X_n1 0 x = α₁ * qhoGroundX 0 x
    have hk := congrArg (· * (S_hat 0 0)⁻¹) (hK1_pt x)
    rw [mul_assoc, mul_inv_cancel₀ hShat_ne, mul_one] at hk
    rw [hk]; simp only [α₁]; ring
  have hα₁ : α₁ * star α₁ = 1 := by
    have hsp : spatialInner (X_n1 0) (X_n1 0) = α₁ * star α₁ := by
      rw [hX_eq]; change spatialInner (α₁ • qhoGroundX 0) (α₁ • qhoGroundX 0) = _
      rw [spatialInner_smul_left, spatialInner_smul_right,
        isSpatialOrthonormal_qhoGroundX.2 0 0]
      simp
    exact hsp.symm.trans (by simpa using hX_orth.2 0 0)
  have hL_eq : ∀ ξ, L dt 0 ξ = Complex.exp (-Complex.I * (dt : ℂ) / 2) := fun ξ ↦ by
    have hham0 := (hamiltonian_coeff_phase (α := 1) (β := 1) (by simp) (by simp)).2 ξ
    have hX1_eq : (fun _ : Fin 1 ↦ (1 : ℂ) • qhoGroundX 0) = qhoGroundX := by
      ext i x; fin_cases i; simp
    rw [hX1_eq] at hham0
    have hL_sol := ode_scalar_exp_unique (t₀ := 0) (t₁ := dt) (a := -Complex.I / 2)
      (S := fun t ↦ L t 0 ξ) fun t ht ↦ by
        have hl := hL_ode t ht 0 ξ
        simp only [Fin.sum_univ_one, mul_one] at hl
        have hi : (1 : ℂ) / Complex.I = -Complex.I := by simp
        rw [hham0, hi] at hl
        refine hl.congr_deriv ?_; ring
    have hLdt := hL_sol dt ⟨hdt, le_rfl⟩
    have h0 : L 0 0 ξ = 1 := by simpa [qhoGroundW_def] using hL0 0 ξ
    rw [hLdt, h0]
    push_cast; ring
  have hL1_pt : ∀ ξ, S_tilde 0 0 * W_n1 0 ξ = Complex.exp (-Complex.I * (dt : ℂ) / 2) :=
    fun ξ ↦ by
      have h := hL1 0 ξ
      simp only [Fin.sum_univ_one] at h
      exact h.symm.trans (hL_eq ξ)
  have hStilde_unit : S_tilde 0 0 * star (S_tilde 0 0) = 1 := by
    have hr1 : randomInner gaussDensity1D (fun ξ ↦ S_tilde 0 0 * W_n1 0 ξ)
        (fun ξ ↦ S_tilde 0 0 * W_n1 0 ξ) = S_tilde 0 0 * star (S_tilde 0 0) := by
      change randomInner gaussDensity1D (S_tilde 0 0 • W_n1 0) (S_tilde 0 0 • W_n1 0) = _
      rw [randomInner_smul_left, randomInner_smul_right, hW_orth.2 0 0]
      simp
    have hr2 : randomInner gaussDensity1D
        (fun _ ↦ Complex.exp (-Complex.I * (dt : ℂ) / 2))
        (fun _ ↦ Complex.exp (-Complex.I * (dt : ℂ) / 2)) = 1 := by
      have heq : (fun _ : EuclideanSpace ℝ (Fin 1) ↦ Complex.exp (-Complex.I * (dt : ℂ) / 2)) =
          Complex.exp (-Complex.I * (dt : ℂ) / 2) • qhoGroundW 0 := by
        ext ξ; simp [qhoGroundW_def]
      have harg : -Complex.I * (dt : ℂ) / 2 = ((-dt / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hnorm : Complex.exp (-Complex.I * (dt : ℂ) / 2) *
          star (Complex.exp (-Complex.I * (dt : ℂ) / 2)) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, harg,
          Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
      rw [heq, randomInner_smul_left, randomInner_smul_right]
      simp only [isRandomOrthonormal_qhoGroundW.2 0 0, ↓reduceIte, mul_one]
      exact hnorm
    rw [funext hL1_pt] at hr1; exact hr1.symm.trans hr2
  have hStilde_ne : S_tilde 0 0 ≠ 0 := fun h0 ↦ by simp [h0] at hStilde_unit
  let β₁ : ℂ := (S_tilde 0 0)⁻¹ * Complex.exp (-Complex.I * (dt : ℂ) / 2)
  have hW_eq : W_n1 = fun _ ↦ β₁ • qhoGroundW 0 := by
    ext j ξ; fin_cases j
    change W_n1 0 ξ = β₁ * qhoGroundW 0 ξ
    have hl := congrArg ((S_tilde 0 0)⁻¹ * ·) (hL1_pt ξ)
    rw [← mul_assoc, inv_mul_cancel₀ hStilde_ne, one_mul] at hl
    rw [hl]; simp only [β₁, qhoGroundW_def, mul_one]
  have hβ₁ : β₁ * star β₁ = 1 := by
    have hr : randomInner gaussDensity1D (W_n1 0) (W_n1 0) = β₁ * star β₁ := by
      rw [hW_eq]; change randomInner gaussDensity1D (β₁ • qhoGroundW 0) (β₁ • qhoGroundW 0) = _
      rw [randomInner_smul_left, randomInner_smul_right,
        isRandomOrthonormal_qhoGroundW.2 0 0]
      simp
    exact hr.symm.trans (by simpa using hW_orth.2 0 0)
  have hham1 := (hamiltonian_coeff_phase hα₁ hβ₁).1
  rw [← hX_eq, ← hW_eq, mul_one] at hham1
  have hS_sol := ode_scalar_exp_unique (t₀ := 0) (t₁ := dt) (a := -(sgn : ℂ) * Complex.I / 2)
    (S := fun t ↦ S t 0 0) fun t ht ↦ by
      have hs := hS_ode t ht 0 0
      simp only [Fin.sum_univ_one, ↓reduceIte, mul_one] at hs
      have hi : (1 : ℂ) / Complex.I = -Complex.I := by simp
      rw [hham1, hi] at hs
      refine hs.congr_deriv ?_; ring
  have hS0_val : S 0 0 0 = star α₁ * star β₁ := by
    have h0 := hS0 0 0
    simp only [Fin.sum_univ_one, Matrix.one_apply_eq, mul_one] at h0
    rw [h0, hX_eq, hW_eq]
    change spatialInner (qhoGroundX 0) (α₁ • qhoGroundX 0) *
        randomInner gaussDensity1D (qhoGroundW 0) (β₁ • qhoGroundW 0) = _
    rw [spatialInner_smul_right, randomInner_smul_right,
      isSpatialOrthonormal_qhoGroundX.2 0 0, isRandomOrthonormal_qhoGroundW.2 0 0]
    simp
  have hSdt : S_n1 0 0 =
      Complex.exp (-(sgn : ℂ) * Complex.I * (dt : ℂ) / 2) * star α₁ * star β₁ := by
    rw [hSn1, hS_sol dt ⟨hdt, le_rfl⟩, hS0_val]
    have hexp_eq : Complex.exp (-(sgn : ℂ) * Complex.I / 2 * ((dt - 0 : ℝ) : ℂ)) =
        Complex.exp (-(sgn : ℂ) * Complex.I * (dt : ℂ) / 2) := by
      congr 1; push_cast; ring
    rw [hexp_eq, ← mul_assoc]
  ext x ξ
  rw [lowRankEval_def, Fin.sum_univ_one, Fin.sum_univ_one, hX_eq, hW_eq, hSdt,
    lowRankEval_qhoGround]
  simp only [Pi.smul_apply, smul_eq_mul, qhoGroundW_def, mul_one]
  calc α₁ * qhoGroundX 0 x *
        (Complex.exp (-(sgn : ℂ) * Complex.I * (dt : ℂ) / 2) * star α₁ * star β₁) * β₁
      = (α₁ * star α₁) * (β₁ * star β₁) *
          (Complex.exp (-(sgn : ℂ) * Complex.I * (dt : ℂ) / 2) * qhoGroundX 0 x) := by ring
    _ = Complex.exp (-(sgn : ℂ) * Complex.I * (dt : ℂ) / 2) * qhoGroundX 0 x := by
          rw [hα₁, hβ₁]; ring

/-! ### 2. Existence of valid finite-energy steps for both signs -/

private lemma qho_unconv_step_exists (sgn : ℝ) (dt : ℝ) :
    ∃ (S_n1 : Matrix (Fin 1) (Fin 1) ℂ)
      (K : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ) (S_hat S_tilde : Matrix (Fin 1) (Fin 1) ℂ)
      (L : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ) (S : ℝ → Matrix (Fin 1) (Fin 1) ℂ),
      IsFiniteEnergyQHO_KStep 0 dt (fun t x ↦ K t 0 x) ∧
      (∀ j x, K 0 j x = ∑ i : Fin 1, qhoGroundX i x * (1 : Matrix (Fin 1) (Fin 1) ℂ) i j) ∧
      (∀ t ∈ Set.Icc 0 dt, ∀ j, ContDiff ℝ 2 (K t j)) ∧
      (∀ t ∈ Set.Icc 0 dt, ∀ j x, HasDerivAt (fun s ↦ K s j x)
        ((1 / (Complex.I * (1 : ℂ))) * ∑ l : Fin 1,
          (-(((1 ^ 2 / 2 : ℝ) : ℂ) * (if j = l then 1 else 0) * Laplacian.laplacian (K t l) x) +
            schrodingerKCoeff gaussDensity1D qhoPotential qhoGroundW x j l * K t l x)) t) ∧
      IsSpatialOrthonormal qhoGroundX ∧
      (∀ j x, K dt j x = ∑ i : Fin 1, qhoGroundX i x * S_hat i j) ∧
      (∀ i ξ, L 0 i ξ = ∑ j : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℂ) i j * qhoGroundW j ξ) ∧
      (∀ t ∈ Set.Icc 0 dt, ∀ i ξ, HasDerivAt (fun s ↦ L s i ξ)
        ((1 / (Complex.I * (1 : ℂ))) * ∑ l : Fin 1,
          (-(((1 ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff qhoGroundX i l) +
            schrodingerLCoeff qhoPotential qhoGroundX ξ i l) * L t l ξ) t) ∧
      IsRandomOrthonormal gaussDensity1D qhoGroundW ∧
      (∀ i ξ, L dt i ξ = ∑ j : Fin 1, S_tilde i j * qhoGroundW j ξ) ∧
      (∀ i j, S 0 i j = ∑ k : Fin 1, ∑ l : Fin 1,
        spatialInner (qhoGroundX k) (qhoGroundX i) * (1 : Matrix (Fin 1) (Fin 1) ℂ) k l *
          randomInner gaussDensity1D (qhoGroundW l) (qhoGroundW j)) ∧
      (∀ t ∈ Set.Icc 0 dt, ∀ i j, HasDerivAt (fun s ↦ S s i j)
        ((sgn : ℂ) * (1 / (Complex.I * (1 : ℂ))) * ∑ l : Fin 1, ∑ k : Fin 1,
          (-(((1 ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff qhoGroundX i l *
              (if k = j then 1 else 0)) +
            schrodingerPotentialTensor gaussDensity1D qhoPotential qhoGroundX qhoGroundW i l j k) *
          S t l k) t) ∧
      S_n1 = S dt := by
  let K : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ :=
    fun t _ x ↦ 1 * Complex.exp (-Complex.I * ((t - 0 : ℝ) : ℂ) / 2) * qhoGroundX 0 x
  let S_hat : Matrix (Fin 1) (Fin 1) ℂ := Complex.exp (-Complex.I * (dt : ℂ) / 2) • 1
  let L : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ :=
    fun t _ ξ ↦ Complex.exp (-Complex.I * (t : ℂ) / 2) * qhoGroundW 0 ξ
  let S_tilde : Matrix (Fin 1) (Fin 1) ℂ := Complex.exp (-Complex.I * (dt : ℂ) / 2) • 1
  let S : ℝ → Matrix (Fin 1) (Fin 1) ℂ :=
    fun t ↦ Complex.exp (-(sgn : ℂ) * Complex.I * (t : ℂ) / 2) • 1
  let S_n1 : Matrix (Fin 1) (Fin 1) ℂ := S dt
  have hofReal (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
    have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)
    refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]
  have hhexp_neg (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ) / 2))
      ((-Complex.I / 2) * Complex.exp (-Complex.I * (t : ℂ) / 2)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -Complex.I * (s : ℂ) / 2) (-Complex.I / 2) t :=
      (((hofReal t).const_mul (-Complex.I)).div_const 2).congr_deriv (by ring)
    exact hlin.cexp.congr_deriv (by ring)
  have hhexp_sgn (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ Complex.exp (-(sgn : ℂ) * Complex.I * (s : ℂ) / 2))
        ((-(sgn : ℂ) * Complex.I / 2) *
          Complex.exp (-(sgn : ℂ) * Complex.I * (t : ℂ) / 2)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -(sgn : ℂ) * Complex.I * (s : ℂ) / 2)
        (-(sgn : ℂ) * Complex.I / 2) t :=
      (((hofReal t).const_mul (-(sgn : ℂ) * Complex.I)).div_const 2).congr_deriv (by ring)
    exact hlin.cexp.congr_deriv (by ring)
  have hK_cd : ∀ t ∈ Set.Icc 0 dt, ∀ j, ContDiff ℝ 2 (K t j) := fun t _ j ↦ by
    have hsm : K t j = fun x ↦ Complex.exp (-Complex.I * (t : ℂ) / 2) * qhoGroundX 0 x := by
      ext x; simp [K]
    rw [hsm]; exact contDiff_const.mul (contDiff_qhoGroundX 0)
  have hK_ode : ∀ t ∈ Set.Icc 0 dt, ∀ j x, HasDerivAt (fun s ↦ K s j x)
      ((1 / (Complex.I * (1 : ℂ))) * ∑ l : Fin 1,
        (-(((1 ^ 2 / 2 : ℝ) : ℂ) * (if j = l then 1 else 0) * Laplacian.laplacian (K t l) x) +
          schrodingerKCoeff gaussDensity1D qhoPotential qhoGroundW x j l * K t l x)) t := by
    intro t _ j x; fin_cases j
    have hd := ((hhexp_neg t).const_mul 1).mul_const (qhoGroundX 0 x)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp [K])).congr_deriv ?_
    simp only [Fin.sum_univ_one, Fin.zero_eta, ↓reduceIte, mul_one, schrodingerKCoeff_qhoGroundW]
    have hlapK : Laplacian.laplacian (K t 0) x =
        Complex.exp (-Complex.I * (t : ℂ) / 2) * Laplacian.laplacian (qhoGroundX 0) x := by
      have hsm : (fun z ↦ K t 0 z) = Complex.exp (-Complex.I * (t : ℂ) / 2) • qhoGroundX 0 := by
        ext z; simp [K, smul_eq_mul]
      change Laplacian.laplacian (fun z ↦ K t 0 z) x = _
      rw [hsm, InnerProductSpace.laplacian_smul (𝕜 := ℂ) _ (contDiff_qhoGroundX 0).contDiffAt]
      rfl
    rw [hlapK]
    have hham := congrArg (Complex.exp (-Complex.I * (t : ℂ) / 2) * ·)
      (hamiltonian_qhoGroundX x 0)
    have hi : (1 : ℂ) / Complex.I = -Complex.I := by simp
    calc 1 * ((-Complex.I / 2) * Complex.exp (-Complex.I * (t : ℂ) / 2)) * qhoGroundX 0 x
        = (-Complex.I) * (Complex.exp (-Complex.I * (t : ℂ) / 2) *
            (((1 / 2 : ℝ) : ℂ) * qhoGroundX 0 x)) := by push_cast; ring
      _ = (1 / Complex.I) * (Complex.exp (-Complex.I * (t : ℂ) / 2) *
            (-(((1 ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (qhoGroundX 0) x) +
              (qhoPotential x 0 : ℂ) * qhoGroundX 0 x)) := by rw [← hham, hi]
      _ = _ := by dsimp only [K]; ring
  have hL_ode : ∀ t ∈ Set.Icc 0 dt, ∀ i ξ, HasDerivAt (fun s ↦ L s i ξ)
      ((1 / (Complex.I * (1 : ℂ))) * ∑ l : Fin 1,
        (-(((1 ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff qhoGroundX i l) +
          schrodingerLCoeff qhoPotential qhoGroundX ξ i l) * L t l ξ) t := by
    intro t _ i ξ; fin_cases i
    have hham := (hamiltonian_coeff_phase (α := 1) (β := 1) (by simp) (by simp)).2 ξ
    have hX1 : (fun _ : Fin 1 ↦ (1 : ℂ) • qhoGroundX 0) = qhoGroundX := by
      ext k x; fin_cases k; simp
    rw [hX1] at hham
    refine ((hhexp_neg t).mul_const (qhoGroundW 0 ξ)).congr_deriv ?_
    simp only [Fin.sum_univ_one, Fin.zero_eta, mul_one]
    have hi : (1 : ℂ) / Complex.I = -Complex.I := by simp
    rw [hham, hi]; dsimp only [L]; ring
  have hS_ode : ∀ t ∈ Set.Icc 0 dt, ∀ i j, HasDerivAt (fun s ↦ S s i j)
      ((sgn : ℂ) * (1 / (Complex.I * (1 : ℂ))) * ∑ l : Fin 1, ∑ k : Fin 1,
        (-(((1 ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff qhoGroundX i l *
            (if k = j then 1 else 0)) +
          schrodingerPotentialTensor gaussDensity1D qhoPotential qhoGroundX qhoGroundW i l j k) *
        S t l k) t := by
    intro t _ i j; fin_cases i; fin_cases j
    have hham := (hamiltonian_coeff_phase (α := 1) (β := 1) (by simp) (by simp)).1
    have hX1 : (fun _ : Fin 1 ↦ (1 : ℂ) • qhoGroundX 0) = qhoGroundX := by
      ext k x; fin_cases k; simp
    have hW1 : (fun _ : Fin 1 ↦ (1 : ℂ) • qhoGroundW 0) = qhoGroundW := by
      ext k ξ; fin_cases k; simp
    rw [hX1, hW1] at hham
    simp only [mul_one] at hham
    have hS_fn : (fun s : ℝ ↦ S s ((fun i ↦ i) ⟨0, by decide⟩) ((fun i ↦ i) ⟨0, by decide⟩)) =
        fun s : ℝ ↦ Complex.exp (-(sgn : ℂ) * Complex.I * (s : ℂ) / 2) := funext fun s ↦ by
      simp [S]
    rw [hS_fn]
    refine (hhexp_sgn t).congr_deriv ?_
    simp only [Fin.sum_univ_one, Fin.zero_eta, ↓reduceIte, mul_one]
    have hi : (1 : ℂ) / Complex.I = -Complex.I := by simp
    rw [hham, hi]; dsimp only [S]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; ring
  exact ⟨S_n1, K, S_hat, S_tilde, L, S, isFiniteEnergyQHO_KStep_const_mul 0 dt 1,
    fun j x ↦ by fin_cases j; simp [K, Matrix.one_apply], hK_cd, hK_ode,
    isSpatialOrthonormal_qhoGroundX,
    fun j x ↦ by fin_cases j; simp [K, S_hat, mul_comm],
    fun i ξ ↦ by fin_cases i; simp [L, Matrix.one_apply], hL_ode,
    isRandomOrthonormal_qhoGroundW,
    fun i ξ ↦ by fin_cases i; simp [L, S_tilde],
    fun i j ↦ by
      fin_cases i; fin_cases j
      simp [S, isSpatialOrthonormal_qhoGroundX.2 0 0, isRandomOrthonormal_qhoGroundW.2 0 0],
    hS_ode, rfl⟩

/-- Existence of a finite-energy printed unconventional-integrator step starting from
`(qhoGroundX, 1, qhoGroundW)` on `[0, dt]`, jointly witnessing `IsFiniteEnergyQHO_KStep` and all
step equations of `IsSchrodingerUnconvPrintedStep`. -/
theorem schrodingerUnconvPrinted_qho_step_exists (dt : ℝ) :
    ∃ (S_n1 : Matrix (Fin 1) (Fin 1) ℂ)
      (K : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ) (S_hat : Matrix (Fin 1) (Fin 1) ℂ)
      (L : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ) (S_tilde : Matrix (Fin 1) (Fin 1) ℂ)
      (S : ℝ → Matrix (Fin 1) (Fin 1) ℂ),
      IsFiniteEnergyQHO_KStep 0 dt (fun t x ↦ K t 0 x) ∧
      (∀ j x, K 0 j x = ∑ i : Fin 1, qhoGroundX i x * (1 : Matrix (Fin 1) (Fin 1) ℂ) i j) ∧
      (∀ t ∈ Set.Icc 0 dt, ∀ j, ContDiff ℝ 2 (K t j)) ∧
      (∀ t ∈ Set.Icc 0 dt, ∀ j x, HasDerivAt (fun s ↦ K s j x)
        ((1 / (Complex.I * (1 : ℂ))) * ∑ l : Fin 1,
          (-(((1 ^ 2 / 2 : ℝ) : ℂ) * (if j = l then 1 else 0) * Laplacian.laplacian (K t l) x) +
            schrodingerKCoeff gaussDensity1D qhoPotential qhoGroundW x j l * K t l x)) t) ∧
      IsSpatialOrthonormal qhoGroundX ∧
      (∀ j x, K dt j x = ∑ i : Fin 1, qhoGroundX i x * S_hat i j) ∧
      (∀ i ξ, L 0 i ξ = ∑ j : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℂ) i j * qhoGroundW j ξ) ∧
      (∀ t ∈ Set.Icc 0 dt, ∀ i ξ, HasDerivAt (fun s ↦ L s i ξ)
        ((1 / (Complex.I * (1 : ℂ))) * ∑ l : Fin 1,
          (-(((1 ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff qhoGroundX i l) +
            schrodingerLCoeff qhoPotential qhoGroundX ξ i l) * L t l ξ) t) ∧
      IsRandomOrthonormal gaussDensity1D qhoGroundW ∧
      (∀ i ξ, L dt i ξ = ∑ j : Fin 1, S_tilde i j * qhoGroundW j ξ) ∧
      (∀ i j, S 0 i j = ∑ k : Fin 1, ∑ l : Fin 1,
        spatialInner (qhoGroundX k) (qhoGroundX i) * (1 : Matrix (Fin 1) (Fin 1) ℂ) k l *
          randomInner gaussDensity1D (qhoGroundW l) (qhoGroundW j)) ∧
      (∀ t ∈ Set.Icc 0 dt, ∀ i j, HasDerivAt (fun s ↦ S s i j)
        (-(1 / (Complex.I * (1 : ℂ))) * ∑ l : Fin 1, ∑ k : Fin 1,
          (-(((1 ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff qhoGroundX i l *
              (if k = j then 1 else 0)) +
            schrodingerPotentialTensor gaussDensity1D qhoPotential qhoGroundX qhoGroundW i l j k) *
          S t l k) t) ∧
      S_n1 = S dt ∧
      IsSchrodingerUnconvPrintedStep 1 gaussDensity1D qhoPotential 0 dt
        qhoGroundX 1 qhoGroundW qhoGroundX S_n1 qhoGroundW := by
  obtain ⟨S_n1, K, S_hat, S_tilde, L, S, hfe, hK0, hK_cd, hK_ode, hX, hK1,
    hL0, hL_ode, hW, hL1, hS0, hS_ode, hSn1⟩ := qho_unconv_step_exists (-1) dt
  have hS_ode' : ∀ t ∈ Set.Icc 0 dt, ∀ i j, HasDerivAt (fun s ↦ S s i j)
      (-(1 / (Complex.I * (1 : ℂ))) * ∑ l : Fin 1, ∑ k : Fin 1,
        (-(((1 ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff qhoGroundX i l *
            (if k = j then 1 else 0)) +
          schrodingerPotentialTensor gaussDensity1D qhoPotential qhoGroundX qhoGroundW i l j k) *
        S t l k) t := fun t ht i j ↦
    (hS_ode t ht i j).congr_deriv (by push_cast; ring)
  exact ⟨S_n1, K, S_hat, L, S_tilde, S, hfe, hK0, hK_cd, hK_ode, hX, hK1, hL0, hL_ode, hW, hL1,
    hS0, hS_ode', hSn1, K, S_hat, L, S_tilde, S, hK0, hK_cd, hK_ode, hX, hK1, hL0, hL_ode, hW,
    hL1, hS0, hS_ode', hSn1⟩

/-- Existence of a finite-energy repaired unconventional-integrator step starting from
`(qhoGroundX, 1, qhoGroundW)` on `[0, dt]`, jointly witnessing `IsFiniteEnergyQHO_KStep` and all
step equations of `IsSchrodingerUnconvRepairedStep`. -/
theorem schrodingerUnconvRepaired_qho_step_exists (dt : ℝ) :
    ∃ (S_n1 : Matrix (Fin 1) (Fin 1) ℂ)
      (K : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ) (S_hat : Matrix (Fin 1) (Fin 1) ℂ)
      (L : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ) (S_tilde : Matrix (Fin 1) (Fin 1) ℂ)
      (S : ℝ → Matrix (Fin 1) (Fin 1) ℂ),
      IsFiniteEnergyQHO_KStep 0 dt (fun t x ↦ K t 0 x) ∧
      (∀ j x, K 0 j x = ∑ i : Fin 1, qhoGroundX i x * (1 : Matrix (Fin 1) (Fin 1) ℂ) i j) ∧
      (∀ t ∈ Set.Icc 0 dt, ∀ j, ContDiff ℝ 2 (K t j)) ∧
      (∀ t ∈ Set.Icc 0 dt, ∀ j x, HasDerivAt (fun s ↦ K s j x)
        ((1 / (Complex.I * (1 : ℂ))) * ∑ l : Fin 1,
          (-(((1 ^ 2 / 2 : ℝ) : ℂ) * (if j = l then 1 else 0) * Laplacian.laplacian (K t l) x) +
            schrodingerKCoeff gaussDensity1D qhoPotential qhoGroundW x j l * K t l x)) t) ∧
      IsSpatialOrthonormal qhoGroundX ∧
      (∀ j x, K dt j x = ∑ i : Fin 1, qhoGroundX i x * S_hat i j) ∧
      (∀ i ξ, L 0 i ξ = ∑ j : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℂ) i j * qhoGroundW j ξ) ∧
      (∀ t ∈ Set.Icc 0 dt, ∀ i ξ, HasDerivAt (fun s ↦ L s i ξ)
        ((1 / (Complex.I * (1 : ℂ))) * ∑ l : Fin 1,
          (-(((1 ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff qhoGroundX i l) +
            schrodingerLCoeff qhoPotential qhoGroundX ξ i l) * L t l ξ) t) ∧
      IsRandomOrthonormal gaussDensity1D qhoGroundW ∧
      (∀ i ξ, L dt i ξ = ∑ j : Fin 1, S_tilde i j * qhoGroundW j ξ) ∧
      (∀ i j, S 0 i j = ∑ k : Fin 1, ∑ l : Fin 1,
        spatialInner (qhoGroundX k) (qhoGroundX i) * (1 : Matrix (Fin 1) (Fin 1) ℂ) k l *
          randomInner gaussDensity1D (qhoGroundW l) (qhoGroundW j)) ∧
      (∀ t ∈ Set.Icc 0 dt, ∀ i j, HasDerivAt (fun s ↦ S s i j)
        ((1 / (Complex.I * (1 : ℂ))) * ∑ l : Fin 1, ∑ k : Fin 1,
          (-(((1 ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff qhoGroundX i l *
              (if k = j then 1 else 0)) +
            schrodingerPotentialTensor gaussDensity1D qhoPotential qhoGroundX qhoGroundW i l j k) *
          S t l k) t) ∧
      S_n1 = S dt ∧
      IsSchrodingerUnconvRepairedStep 1 gaussDensity1D qhoPotential 0 dt
        qhoGroundX 1 qhoGroundW qhoGroundX S_n1 qhoGroundW := by
  obtain ⟨S_n1, K, S_hat, S_tilde, L, S, hfe, hK0, hK_cd, hK_ode, hX, hK1,
    hL0, hL_ode, hW, hL1, hS0, hS_ode, hSn1⟩ := qho_unconv_step_exists 1 dt
  have hS_ode' : ∀ t ∈ Set.Icc 0 dt, ∀ i j, HasDerivAt (fun s ↦ S s i j)
      ((1 / (Complex.I * (1 : ℂ))) * ∑ l : Fin 1, ∑ k : Fin 1,
        (-(((1 ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff qhoGroundX i l *
            (if k = j then 1 else 0)) +
          schrodingerPotentialTensor gaussDensity1D qhoPotential qhoGroundX qhoGroundW i l j k) *
        S t l k) t := fun t ht i j ↦
    (hS_ode t ht i j).congr_deriv (by push_cast; ring)
  exact ⟨S_n1, K, S_hat, L, S_tilde, S, hfe, hK0, hK_cd, hK_ode, hX, hK1, hL0, hL_ode, hW, hL1,
    hS0, hS_ode', hSn1, K, S_hat, L, S_tilde, S, hK0, hK_cd, hK_ode, hX, hK1, hL0, hL_ode, hW,
    hL1, hS0, hS_ode', hSn1⟩

/-! ### 3. Main Erratum 3 theorem on the 1D quantum harmonic oscillator -/

/-- **1D quantum harmonic oscillator sign-comparison theorem** for the printed vs. repaired
unconventional Schrödinger integrator:
For the 1D quantum harmonic oscillator ground state (`ε = 1`, `qhoPotential`, `gaussDensity1D`,
`qhoGroundX`, `1`, `qhoGroundW`):
1. `qhoExactSol t = e^{-i t / 2} ψ₀` solves `IsUncertainSchrodingerSol 1 qhoPotential ψ₀` on
   `lowRankManifold gaussDensity1D 1`.
2. For every `dt ≥ 0`, both `IsSchrodingerUnconvPrintedStep` and `IsSchrodingerUnconvRepairedStep`
   admit valid finite-energy steps starting from `(qhoGroundX, 1, qhoGroundW)`.
3. For every `dt ≥ 0` and every finite-energy output `(X₁, S₁, W₁)` (regardless of the
   Gram–Schmidt gauge choice), the printed negative-sign core ODE produces `e^{+i dt / 2} ψ₀`
   (strictly disagreeing with `qhoExactSol dt` for all `dt ∈ (0, 2π)`), whereas the repaired
   positive-sign core ODE reproduces `qhoExactSol dt`.
4. As `dt → 0⁺`, any finite-energy printed step family has first-order slope
   `-schrodingerRHS 1 qhoPotential ψ₀ ≠ tangentProj ... (schrodingerRHS 1 qhoPotential ψ₀)` at
   `(0, 0)`. -/
theorem schrodingerUnconv_erratum_qho :
    (IsUncertainSchrodingerSol 1 qhoPotential (lowRankEval qhoGroundX 1 qhoGroundW) qhoExactSol ∧
      ∀ t : ℝ, qhoExactSol t ∈ lowRankManifold gaussDensity1D 1) ∧
    (∀ dt : ℝ, 0 ≤ dt →
      (∃ (X_p : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ) (S_p : Matrix (Fin 1) (Fin 1) ℂ)
        (W_p : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ),
        IsSchrodingerUnconvPrintedStep 1 gaussDensity1D qhoPotential 0 dt
          qhoGroundX 1 qhoGroundW X_p S_p W_p ∧
        lowRankEval X_p S_p W_p = fun x ξ ↦
          Complex.exp (Complex.I * (dt : ℂ) / 2) * lowRankEval qhoGroundX 1 qhoGroundW x ξ) ∧
      (∃ (X_r : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ) (S_r : Matrix (Fin 1) (Fin 1) ℂ)
        (W_r : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ),
        IsSchrodingerUnconvRepairedStep 1 gaussDensity1D qhoPotential 0 dt
          qhoGroundX 1 qhoGroundW X_r S_r W_r ∧
        lowRankEval X_r S_r W_r = qhoExactSol dt)) ∧
    (∀ dt : ℝ, 0 ≤ dt → ∀ {X₁ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ}
      {S₁ : Matrix (Fin 1) (Fin 1) ℂ} {W₁ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ}
      {K : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ} {S_hat S_tilde : Matrix (Fin 1) (Fin 1) ℂ}
      {L : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ} {S : ℝ → Matrix (Fin 1) (Fin 1) ℂ},
      IsFiniteEnergyQHO_KStep 0 dt (fun t x ↦ K t 0 x) →
      (∀ j x, K 0 j x = ∑ i : Fin 1, qhoGroundX i x * (1 : Matrix (Fin 1) (Fin 1) ℂ) i j) →
      (∀ t ∈ Set.Icc 0 dt, ∀ j, ContDiff ℝ 2 (K t j)) →
      (∀ t ∈ Set.Icc 0 dt, ∀ j x, HasDerivAt (fun s ↦ K s j x)
        ((1 / (Complex.I * (1 : ℂ))) * ∑ l : Fin 1,
          (-(((1 ^ 2 / 2 : ℝ) : ℂ) * (if j = l then 1 else 0) * Laplacian.laplacian (K t l) x) +
            schrodingerKCoeff gaussDensity1D qhoPotential qhoGroundW x j l * K t l x)) t) →
      IsSpatialOrthonormal X₁ →
      (∀ j x, K dt j x = ∑ i : Fin 1, X₁ i x * S_hat i j) →
      (∀ i ξ, L 0 i ξ = ∑ j : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℂ) i j * qhoGroundW j ξ) →
      (∀ t ∈ Set.Icc 0 dt, ∀ i ξ, HasDerivAt (fun s ↦ L s i ξ)
        ((1 / (Complex.I * (1 : ℂ))) * ∑ l : Fin 1,
          (-(((1 ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff qhoGroundX i l) +
            schrodingerLCoeff qhoPotential qhoGroundX ξ i l) * L t l ξ) t) →
      IsRandomOrthonormal gaussDensity1D W₁ →
      (∀ i ξ, L dt i ξ = ∑ j : Fin 1, S_tilde i j * W₁ j ξ) →
      (∀ i j, S 0 i j = ∑ k : Fin 1, ∑ l : Fin 1,
        spatialInner (qhoGroundX k) (X₁ i) * (1 : Matrix (Fin 1) (Fin 1) ℂ) k l *
          randomInner gaussDensity1D (qhoGroundW l) (W₁ j)) →
      ((∀ t ∈ Set.Icc 0 dt, ∀ i j, HasDerivAt (fun s ↦ S s i j)
        (-(1 / (Complex.I * (1 : ℂ))) * ∑ l : Fin 1, ∑ k : Fin 1,
          (-(((1 ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff X₁ i l *
              (if k = j then 1 else 0)) +
            schrodingerPotentialTensor gaussDensity1D qhoPotential X₁ W₁ i l j k) *
          S t l k) t) ∧ S₁ = S dt →
        lowRankEval X₁ S₁ W₁ = (fun x ξ ↦
          Complex.exp (Complex.I * (dt : ℂ) / 2) * lowRankEval qhoGroundX 1 qhoGroundW x ξ) ∧
        (dt ∈ Set.Ioo 0 (2 * Real.pi) → lowRankEval X₁ S₁ W₁ ≠ qhoExactSol dt)) ∧
      ((∀ t ∈ Set.Icc 0 dt, ∀ i j, HasDerivAt (fun s ↦ S s i j)
        ((1 / (Complex.I * (1 : ℂ))) * ∑ l : Fin 1, ∑ k : Fin 1,
          (-(((1 ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff X₁ i l *
              (if k = j then 1 else 0)) +
            schrodingerPotentialTensor gaussDensity1D qhoPotential X₁ W₁ i l j k) *
          S t l k) t) ∧ S₁ = S dt →
        lowRankEval X₁ S₁ W₁ = qhoExactSol dt)) ∧
    (∀ (X₁ : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ) (S₁ : ℝ → Matrix (Fin 1) (Fin 1) ℂ)
      (W₁ : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ),
      (∀ dt : ℝ, 0 < dt →
        lowRankEval (X₁ dt) (S₁ dt) (W₁ dt) = fun x ξ ↦
          Complex.exp (Complex.I * (dt : ℂ) / 2) * lowRankEval qhoGroundX 1 qhoGroundW x ξ) →
      (∀ x ξ, Tendsto (fun dt : ℝ ↦
        dt⁻¹ • (lowRankEval (X₁ dt) (S₁ dt) (W₁ dt) x ξ -
          lowRankEval qhoGroundX 1 qhoGroundW x ξ))
        (𝓝[>] 0) (𝓝 (-schrodingerRHS 1 qhoPotential
          (lowRankEval qhoGroundX 1 qhoGroundW) x ξ))) ∧
      -schrodingerRHS 1 qhoPotential (lowRankEval qhoGroundX 1 qhoGroundW) 0 0 ≠
        tangentProj gaussDensity1D qhoGroundX qhoGroundW
          (schrodingerRHS 1 qhoPotential (lowRankEval qhoGroundX 1 qhoGroundW)) 0 0) := by
  refine ⟨isUncertainSchrodingerSol_qhoExact, fun dt hdt ↦ ?_,
    fun dt hdt {X₁ S₁ W₁ K S_hat S_tilde L S}
      hfe hK0 hKcd hKde hX hK1 hL0 hLde hW hL1 hS0 ↦ ?_,
    fun X₁ S₁ W₁ hprinted ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · obtain ⟨S_p, K_p, S_hat_p, S_tilde_p, L_p, S_step_p, hfe, hK0, hKcd, hKde, hX, hK1,
        hL0, hLde, hW, hL1, hS0, hSde, hSn1⟩ := qho_unconv_step_exists (-1) dt
      have hstep : IsSchrodingerUnconvPrintedStep 1 gaussDensity1D qhoPotential 0 dt
          qhoGroundX 1 qhoGroundW qhoGroundX S_p qhoGroundW :=
        ⟨K_p, S_hat_p, L_p, S_tilde_p, S_step_p, hK0, hKcd, hKde, hX, hK1, hL0, hLde, hW, hL1,
          hS0, fun t ht i j ↦ (hSde t ht i j).congr_deriv (by push_cast; ring), hSn1⟩
      have heval := qho_unconv_step_characterization (-1) hdt hK0 hKcd hKde hX hK1 hL0 hLde hW
        hL1 hS0 (fun t ht i j ↦ (hSde t ht i j).congr_deriv (by push_cast; ring)) hSn1 hfe
      exact ⟨qhoGroundX, S_p, qhoGroundW, hstep, heval.trans (by
        ext x ξ; congr 1; congr 1; push_cast; ring)⟩
    · obtain ⟨S_r, K_r, S_hat_r, S_tilde_r, L_r, S_step_r, hfe, hK0, hKcd, hKde, hX, hK1,
        hL0, hLde, hW, hL1, hS0, hSde, hSn1⟩ := qho_unconv_step_exists 1 dt
      have hstep : IsSchrodingerUnconvRepairedStep 1 gaussDensity1D qhoPotential 0 dt
          qhoGroundX 1 qhoGroundW qhoGroundX S_r qhoGroundW :=
        ⟨K_r, S_hat_r, L_r, S_tilde_r, S_step_r, hK0, hKcd, hKde, hX, hK1, hL0, hLde, hW, hL1,
          hS0, fun t ht i j ↦ (hSde t ht i j).congr_deriv (by push_cast; ring), hSn1⟩
      have heval := qho_unconv_step_characterization 1 hdt hK0 hKcd hKde hX hK1 hL0 hLde hW
        hL1 hS0 (fun t ht i j ↦ (hSde t ht i j).congr_deriv (by push_cast; ring)) hSn1 hfe
      exact ⟨qhoGroundX, S_r, qhoGroundW, hstep, heval.trans (by
        ext x ξ; rw [qhoExactSol_def]; push_cast; ring)⟩
  · refine ⟨fun ⟨hSde, hSn1⟩ ↦ ?_, fun ⟨hSde, hSn1⟩ ↦ ?_⟩
    · have heval0 := qho_unconv_step_characterization (-1) hdt hK0 hKcd hKde hX hK1 hL0 hLde hW
        hL1 hS0 (fun t ht i j ↦ (hSde t ht i j).congr_deriv (by push_cast; ring)) hSn1 hfe
      have heval : lowRankEval X₁ S₁ W₁ = fun x ξ ↦
          Complex.exp (Complex.I * (dt : ℂ) / 2) * lowRankEval qhoGroundX 1 qhoGroundW x ξ :=
        heval0.trans (by ext x ξ; congr 1; congr 1; push_cast; ring)
      refine ⟨heval, fun hdt_oo heq ↦ ?_⟩
      have h00 := congrArg (fun f ↦ f 0 0) (heval.symm.trans heq)
      simp only [qhoExactSol_def, lowRankEval_qhoGround] at h00
      have hne : qhoGroundX 0 0 ≠ 0 := by
        simp only [qhoGroundX_def, norm_zero, ne_eq, zero_pow two_ne_zero, neg_zero, zero_div,
          Real.exp_zero, mul_one, Complex.ofReal_eq_zero]
        exact (Real.rpow_pos_of_pos Real.pi_pos _).ne'
      have hexp := mul_right_cancel₀ hne h00
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      have him : dt / 2 = -dt / 2 + (k : ℝ) * (2 * Real.pi) := by
        have h := congrArg Complex.im hk
        simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
          Complex.neg_im, Complex.neg_re, Complex.div_ofNat_im, Complex.mul_re,
          Complex.re_ofNat, Complex.im_ofNat] at h
        linarith
      have hk_pos : (0 : ℤ) < k := by
        have hk_r : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos, hdt_oo.1]
        exact Int.cast_pos.mp hk_r
      have hk_lt : k < 1 := by
        have hk_r : (k : ℝ) < (1 : ℤ) := by
          push_cast; nlinarith [Real.pi_pos, hdt_oo.2]
        exact Int.cast_lt.mp hk_r
      omega
    · have heval0 := qho_unconv_step_characterization 1 hdt hK0 hKcd hKde hX hK1 hL0 hLde hW
        hL1 hS0 (fun t ht i j ↦ (hSde t ht i j).congr_deriv (by push_cast; ring)) hSn1 hfe
      exact heval0.trans (by ext x ξ; rw [qhoExactSol_def]; push_cast; ring)
  · refine ⟨fun x ξ ↦ ?_, ?_⟩
    · have hd0 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 0 := by
        have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id' 0)
        refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]
      have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ) / 2))
          (Complex.I / 2) 0 := by
        have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ) / 2) (Complex.I / 2) 0 :=
          ((hd0.const_mul Complex.I).div_const 2).congr_deriv (by ring)
        simpa only [Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero, one_mul] using
          hlin.cexp
      have hmul : HasDerivAt (fun s : ℝ ↦
          Complex.exp (Complex.I * (s : ℂ) / 2) * lowRankEval qhoGroundX 1 qhoGroundW x ξ)
          ((Complex.I / 2) * lowRankEval qhoGroundX 1 qhoGroundW x ξ) 0 :=
        hexp.mul_const (lowRankEval qhoGroundX 1 qhoGroundW x ξ)
      have hslope : Tendsto (fun dt : ℝ ↦
          dt⁻¹ • (lowRankEval (X₁ dt) (S₁ dt) (W₁ dt) x ξ -
            lowRankEval qhoGroundX 1 qhoGroundW x ξ))
          (𝓝[>] 0) (𝓝 ((Complex.I / 2) * lowRankEval qhoGroundX 1 qhoGroundW x ξ)) := by
        refine (hmul.tendsto_slope_zero_right).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with dt hdt
        have hdt_pos : 0 < dt := hdt
        rw [hprinted dt hdt_pos]
        simp [zero_add]
      have hrhs_val : -schrodingerRHS 1 qhoPotential (lowRankEval qhoGroundX 1 qhoGroundW) x ξ =
          (Complex.I / 2) * lowRankEval qhoGroundX 1 qhoGroundW x ξ := by
        rw [schrodingerRHS_qhoGround]; ring
      rwa [hrhs_val]
    · have htan : lowRankEval qhoGroundX 1 qhoGroundW ∈
          tangentSpace gaussDensity1D qhoGroundX 1 qhoGroundW := by
        refine ⟨0, 1, 0, isOrthogonalGauge_zero _ _ _, ?_⟩
        ext x ξ; simp [tangentEval_def, lowRankEval_def]
      have hproj := tangentProj_eq_of_mem_tangentSpace isProbDensity_gaussDensity1D
        isSpatialOrthonormal_qhoGroundX isRandomOrthonormal_qhoGroundW htan
      have hrhs_eq : schrodingerRHS 1 qhoPotential (lowRankEval qhoGroundX 1 qhoGroundW) =
          (-Complex.I / 2) • lowRankEval qhoGroundX 1 qhoGroundW := by
        ext x ξ; exact schrodingerRHS_qhoGround x ξ
      have hsm : tangentProj gaussDensity1D qhoGroundX qhoGroundW
          ((-Complex.I / 2) • lowRankEval qhoGroundX 1 qhoGroundW) 0 0 =
          (-Complex.I / 2) * lowRankEval qhoGroundX 1 qhoGroundW 0 0 := by
        rw [tangentProj_def, projRandom_smul_apply, projSpatial_smul_apply]
        have heq_p : projRandom gaussDensity1D qhoGroundW
            (projSpatial qhoGroundX ((-Complex.I / 2) • lowRankEval qhoGroundX 1 qhoGroundW)) 0 0 =
            (-Complex.I / 2) * projRandom gaussDensity1D qhoGroundW
              (projSpatial qhoGroundX (lowRankEval qhoGroundX 1 qhoGroundW)) 0 0 := by
          have hs : projSpatial qhoGroundX
              ((-Complex.I / 2) • lowRankEval qhoGroundX 1 qhoGroundW) =
              (-Complex.I / 2) • projSpatial qhoGroundX (lowRankEval qhoGroundX 1 qhoGroundW) := by
            ext x ξ; exact projSpatial_smul_apply _ _ _ _ _
          rw [hs, projRandom_smul_apply]
        have h0 := congrArg (fun f ↦ f 0 0) hproj
        rw [heq_p, tangentProj_def] at *; rw [← mul_sub, ← mul_add, h0]
      rw [hrhs_eq, hsm]
      simp only [Pi.smul_apply, smul_eq_mul, lowRankEval_qhoGround]
      have hne : qhoGroundX 0 0 ≠ 0 := by
        simp only [qhoGroundX_def, norm_zero, ne_eq, zero_pow two_ne_zero, neg_zero, zero_div,
          Real.exp_zero, mul_one, Complex.ofReal_eq_zero]
        exact (Real.rpow_pos_of_pos Real.pi_pos _).ne'
      intro hbad
      have hprod : -(-Complex.I / 2) * qhoGroundX 0 0 = (-Complex.I / 2) * qhoGroundX 0 0 := by
        calc -(-Complex.I / 2) * qhoGroundX 0 0
            = -(-Complex.I / 2 * qhoGroundX 0 0) := by ring
          _ = (-Complex.I / 2) * qhoGroundX 0 0 := hbad
      have hc := mul_right_cancel₀ hne hprod
      have him := congrArg Complex.im hc
      norm_num at him

end Papers.arxiv_2602_06808
