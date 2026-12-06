module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. Escobedo, J. J. L. Velázquez, "On the onset of correlations in Wave Turbulence close to
singularities", arXiv:2605.02540 (v1), https://arxiv.org/abs/2605.02540. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2605_02540.FourierTransform

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Group.Integral

/-!
# Fourier-Space Correlation Hierarchy and Derivation from Cubic NLS

Formalizes the Fourier-space correlation hierarchy of Section 2.2
(`\label{T1E1}`–`\label{T1E5}`, lines 564–753) and the off-diagonal invariance of Section 3
(`\label{S2E4}`,
lines 891–902) in M. Escobedo and J. J. L. Velázquez, *On the onset of correlations in Wave
Turbulence close to singularities* (`arXiv:2605.02540v1`), re-exporting `FourierTransform`:
- the linear dispersion phase `dispersionPhase`, left/right cubic momentum-contraction operators
  `fourierCorrStepLeft` and `fourierCorrStepRight`, and the
  Fourier-space correlation hierarchy PDE `SatisfiesFourierHierarchy`;
- diagonal-to-full extension `satisfiesFourierHierarchy_of_diag`, showing that
  setting off-diagonal correlations `F̂_{L,M} ≡ 0` (`L ≠ M`) is exact for the coupled hierarchy;
- physical-to-Fourier derivation of the Laplacian dispersion symbol, left/right
  diagonal-insertion contractions, and the full PDE on smooth Schwartz solutions of
  `IsCubicNLSSolution`, together with non-zero
  solution witnesses (`dispersiveGaussianPacket_satisfiesFourierHierarchy`,
  `singlePairGaussianPacket_satisfiesFourierHierarchy`).

## Main declarations

- `Papers.arxiv_2605_02540.dispersionPhase`,
  `Papers.arxiv_2605_02540.fourierCorrStepLeft`,
  `Papers.arxiv_2605_02540.fourierCorrStepRight`,
  `Papers.arxiv_2605_02540.SatisfiesFourierHierarchy`,
  `Papers.arxiv_2605_02540.satisfiesFourierHierarchy_of_diag`
- `Papers.arxiv_2605_02540.bochnerFourier_laplacian_schwartz`,
  `Papers.arxiv_2605_02540.bochnerFourierInv_laplacian_schwartz`,
  `Papers.arxiv_2605_02540.corrFourier_laplacian_schwartz`
- `Papers.arxiv_2605_02540.corrFourier_diagInsert_left_schwartz`,
  `Papers.arxiv_2605_02540.corrFourier_diagInsert_right_schwartz`,
  `Papers.arxiv_2605_02540.corrFourier_diagInsert_prodCorr_left_schwartz`,
  `Papers.arxiv_2605_02540.corrFourier_diagInsert_prodCorr_right_schwartz`
- `Papers.arxiv_2605_02540.corrFourier_prodCorr_satisfiesFourierHierarchy`,
  `Papers.arxiv_2605_02540.dispersiveGaussianPacket_satisfiesFourierHierarchy`,
  `Papers.arxiv_2605_02540.singlePairGaussianPacket_satisfiesFourierHierarchy`

## Source correspondence & errata

- `PaperHierarchies4CC_copia_5.tex`:
  - `\label{T1E1}` (lines 567–582): `dispersionPhase`, `bochnerFourier_laplacian_schwartz`,
    `bochnerFourierInv_laplacian_schwartz`, `corrFourier_laplacian_schwartz`.
  - `\label{T1E4}`–`\label{T1E5}` (lines 600–729): `fourierCorrStepLeft`, `fourierCorrStepRight`,
    `corrFourier_diagInsert_left_schwartz`, `corrFourier_diagInsert_right_schwartz`.
  - `\label{S2E3}` (lines 733–752): `SatisfiesFourierHierarchy`,
    `corrFourier_prodCorr_satisfiesFourierHierarchy`.
  - `\label{S2E4}` (lines 891–901): `satisfiesFourierHierarchy_of_diag`.
- Errata noted: line 593 prints `F^{\{x_j\}}_{L,M}` in the second sum where
  `F^{\{y_j\}}_{L,M}` is intended; line 607 prints `(\mathbb{R}^3)^M + 1` for
  `(\mathbb{R}^3)^{M+1}`.
-/

public section

namespace Papers.arxiv_2605_02540

open MeasureTheory Complex
open scoped BigOperators Laplacian InnerProductSpace FourierTransform LineDeriv

/-! ### Internal helpers for 3D Bochner–Fourier algebra and differentiation -/

section Helpers

private lemma norm_cexp_neg_real_mul_I (r : ℝ) : ‖Complex.exp (-(r : ℂ) * Complex.I)‖ = 1 := by
  rw [show -(r : ℂ) * Complex.I = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-r)

private lemma bochnerFourier_vec3_eq (f : Vec3 → ℂ) (k : Vec3) :
    MeasureTheory.bochnerFourier f k = (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
      ∫ x : Vec3, Complex.exp (-(⟪x, k⟫_ℝ : ℂ) * Complex.I) * f x := by
  rw [MeasureTheory.bochnerFourier_def, finrank_vec3, Complex.real_smul]
  simp only [Nat.cast_ofNat, smul_eq_mul]

private lemma two_pi_rpow_half_mul_neg :
    (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]; norm_num

private noncomputable def schwartzConj (g : SchwartzMap Vec3 ℂ) : SchwartzMap Vec3 ℂ :=
  g.postcompCLM Complex.conjCLE.toContinuousLinearMap

private lemma schwartzConj_apply (g : SchwartzMap Vec3 ℂ) (x : Vec3) :
    schwartzConj g x = starRingEnd ℂ (g x) := rfl

private lemma prod_ite_update_apply {n : ℕ} (f : Fin n → ℂ) (j : Fin n) (c : ℂ) :
    (∏ r : Fin n, if r = j then c else f r) = c * ∏ r ∈ Finset.univ.erase j, f r := by
  rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ if r = j then c else f r) (Finset.mem_univ j),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  exact congrArg (c * ·) (Finset.prod_congr rfl fun r hr ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hr))

private lemma prod_update_fn {n : ℕ} (F : (Vec3 → ℂ) → Vec3 → ℂ)
    (a : Fin n → Vec3 → ℂ) (g : Vec3 → ℂ) (j : Fin n) (x : Fin n → Vec3) :
    (∏ r : Fin n, F (if r = j then g else a r) (x r)) =
      F g (x j) * ∏ r ∈ Finset.univ.erase j, F (a r) (x r) := by
  rw [Finset.prod_congr rfl fun r _ ↦ (by split_ifs with h <;> subst_vars <;> rfl :
    F (if r = j then g else a r) (x r) = if r = j then F g (x j) else F (a r) (x r)),
    prod_ite_update_apply]

end Helpers

/-! ### Fourier hierarchy step operators, dispersion phase, and PDE derivation -/

section FourierHierarchyPDE

/-- Linear dispersion phase `(1 / 2) (-∑_{j=1}^L |k_j|² + ∑_{ℓ=1}^M |ξ_ℓ|²)`. -/
noncomputable def dispersionPhase {L M : ℕ} (k : Fin L → Vec3) (ξ : Fin M → Vec3) : ℝ :=
  (1 / 2 : ℝ) * (-(∑ j : Fin L, ‖k j‖ ^ 2) + (∑ ℓ : Fin M, ‖ξ ℓ‖ ^ 2))

/-- Unfolding lemma for `dispersionPhase`. -/
theorem dispersionPhase_def {L M : ℕ} (k : Fin L → Vec3) (ξ : Fin M → Vec3) :
    dispersionPhase k ξ = (1 / 2 : ℝ) * (-(∑ j : Fin L, ‖k j‖ ^ 2) + (∑ ℓ : Fin M, ‖ξ ℓ‖ ^ 2)) := by
  rw [dispersionPhase]

/-- Evaluation formula for `dispersionPhase`. -/
@[simp, grind =]
theorem dispersionPhase_apply {L M : ℕ} (k : Fin L → Vec3) (ξ : Fin M → Vec3) :
    dispersionPhase k ξ = (1 / 2 : ℝ) * (-(∑ j : Fin L, ‖k j‖ ^ 2) + (∑ ℓ : Fin M, ‖ξ ℓ‖ ^ 2)) := by
  rw [dispersionPhase]

/-- Vanishing of `dispersionPhase` on the diagonal `k = ξ`. -/
theorem dispersionPhase_self_zero {L : ℕ} (k : Fin L → Vec3) : dispersionPhase k k = 0 := by simp

/-- Left Fourier cubic momentum-contraction operator:
`(2π)⁻³ ∫ d k̄ ∫ d ξ̄ F̂_{L+1,M+1}(k_1,…,k_j - k̄ + ξ̄,…,k_L, k̄; ξ_1,…,ξ_M, ξ̄)`. -/
noncomputable def fourierCorrStepLeft {L M : ℕ}
    (Fnext : (Fin (L + 1) → Vec3) → (Fin (M + 1) → Vec3) → ℂ)
    (j : Fin L) (k : Fin L → Vec3) (ξ : Fin M → Vec3) : ℂ :=
  ((1 / (2 * Real.pi) ^ (3 : ℕ) : ℝ) : ℂ) * ∫ kbar : Vec3, ∫ xibar : Vec3,
    Fnext (Fin.snoc (Function.update k j (k j - kbar + xibar)) kbar) (Fin.snoc ξ xibar)

/-- Unfolding lemma for `fourierCorrStepLeft`. -/
theorem fourierCorrStepLeft_def {L M : ℕ}
    (Fnext : (Fin (L + 1) → Vec3) → (Fin (M + 1) → Vec3) → ℂ)
    (j : Fin L) (k : Fin L → Vec3) (ξ : Fin M → Vec3) :
    fourierCorrStepLeft Fnext j k ξ =
      ((1 / (2 * Real.pi) ^ (3 : ℕ) : ℝ) : ℂ) * ∫ kbar : Vec3, ∫ xibar : Vec3,
        Fnext (Fin.snoc (Function.update k j (k j - kbar + xibar)) kbar) (Fin.snoc ξ xibar) := by
  rw [fourierCorrStepLeft]

/-- Evaluation formula for `fourierCorrStepLeft`. -/
@[simp, grind =]
theorem fourierCorrStepLeft_apply {L M : ℕ}
    (Fnext : (Fin (L + 1) → Vec3) → (Fin (M + 1) → Vec3) → ℂ)
    (j : Fin L) (k : Fin L → Vec3) (ξ : Fin M → Vec3) :
    fourierCorrStepLeft Fnext j k ξ =
      ((1 / (2 * Real.pi) ^ (3 : ℕ) : ℝ) : ℂ) * ∫ kbar : Vec3, ∫ xibar : Vec3,
        Fnext (Fin.snoc (Function.update k j (k j - kbar + xibar)) kbar) (Fin.snoc ξ xibar) := by
  rw [fourierCorrStepLeft]

/-- Right Fourier cubic momentum-contraction operator:
`(2π)⁻³ ∫ d k̄ ∫ d ξ̄ F̂_{L+1,M+1}(k_1,…,k_L, k̄; ξ_1,…,ξ_ℓ + k̄ - ξ̄,…,ξ_M, ξ̄)`. -/
noncomputable def fourierCorrStepRight {L M : ℕ}
    (Fnext : (Fin (L + 1) → Vec3) → (Fin (M + 1) → Vec3) → ℂ)
    (ℓ : Fin M) (k : Fin L → Vec3) (ξ : Fin M → Vec3) : ℂ :=
  ((1 / (2 * Real.pi) ^ (3 : ℕ) : ℝ) : ℂ) * ∫ kbar : Vec3, ∫ xibar : Vec3,
    Fnext (Fin.snoc k kbar) (Fin.snoc (Function.update ξ ℓ (ξ ℓ + kbar - xibar)) xibar)

/-- Unfolding lemma for `fourierCorrStepRight`. -/
theorem fourierCorrStepRight_def {L M : ℕ}
    (Fnext : (Fin (L + 1) → Vec3) → (Fin (M + 1) → Vec3) → ℂ)
    (ℓ : Fin M) (k : Fin L → Vec3) (ξ : Fin M → Vec3) :
    fourierCorrStepRight Fnext ℓ k ξ =
      ((1 / (2 * Real.pi) ^ (3 : ℕ) : ℝ) : ℂ) * ∫ kbar : Vec3, ∫ xibar : Vec3,
        Fnext (Fin.snoc k kbar) (Fin.snoc (Function.update ξ ℓ (ξ ℓ + kbar - xibar)) xibar) := by
  rw [fourierCorrStepRight]

/-- Evaluation formula for `fourierCorrStepRight`. -/
@[simp, grind =]
theorem fourierCorrStepRight_apply {L M : ℕ}
    (Fnext : (Fin (L + 1) → Vec3) → (Fin (M + 1) → Vec3) → ℂ)
    (ℓ : Fin M) (k : Fin L → Vec3) (ξ : Fin M → Vec3) :
    fourierCorrStepRight Fnext ℓ k ξ =
      ((1 / (2 * Real.pi) ^ (3 : ℕ) : ℝ) : ℂ) * ∫ kbar : Vec3, ∫ xibar : Vec3,
        Fnext (Fin.snoc k kbar) (Fin.snoc (Function.update ξ ℓ (ξ ℓ + kbar - xibar)) xibar) := by
  rw [fourierCorrStepRight]

/-- The Fourier-space correlation hierarchy PDE: `Fhat L M` is differentiable in `t` and satisfies
`i ∂_t Fhat L M t k ξ = dispersionPhase(k, ξ) Fhat L M t k ξ
  - ε ∑_j fourierCorrStepLeft + ε ∑_ℓ fourierCorrStepRight`. -/
def SatisfiesFourierHierarchy (ε : ℝ)
    (Fhat : ∀ L M : ℕ, ℝ → (Fin L → Vec3) → (Fin M → Vec3) → ℂ) : Prop :=
  ∀ (L M : ℕ) (t : ℝ) (k : Fin L → Vec3) (ξ : Fin M → Vec3),
    DifferentiableAt ℝ (fun s ↦ Fhat L M s k ξ) t ∧
    Complex.I * deriv (fun s ↦ Fhat L M s k ξ) t =
      (dispersionPhase k ξ : ℂ) * Fhat L M t k ξ -
      (ε : ℂ) * (∑ j : Fin L, fourierCorrStepLeft (Fhat (L + 1) (M + 1) t) j k ξ) +
      (ε : ℂ) * (∑ ℓ : Fin M, fourierCorrStepRight (Fhat (L + 1) (M + 1) t) ℓ k ξ)

/-- Unfolding equivalence for `SatisfiesFourierHierarchy`. -/
theorem satisfiesFourierHierarchy_iff (ε : ℝ)
    (Fhat : ∀ L M : ℕ, ℝ → (Fin L → Vec3) → (Fin M → Vec3) → ℂ) :
    SatisfiesFourierHierarchy ε Fhat ↔
      ∀ (L M : ℕ) (t : ℝ) (k : Fin L → Vec3) (ξ : Fin M → Vec3),
        DifferentiableAt ℝ (fun s ↦ Fhat L M s k ξ) t ∧
        Complex.I * deriv (fun s ↦ Fhat L M s k ξ) t =
          (dispersionPhase k ξ : ℂ) * Fhat L M t k ξ -
          (ε : ℂ) * (∑ j : Fin L, fourierCorrStepLeft (Fhat (L + 1) (M + 1) t) j k ξ) +
          (ε : ℂ) * (∑ ℓ : Fin M, fourierCorrStepRight (Fhat (L + 1) (M + 1) t) ℓ k ξ) := by
  rw [SatisfiesFourierHierarchy]

/-- **Off-diagonal vanishing consistency**:
extending a time-differentiable diagonal solution `Fdiag` by `0` off `L = M` solves
`SatisfiesFourierHierarchy ε`. -/
theorem satisfiesFourierHierarchy_of_diag (ε : ℝ)
    (Fdiag : ∀ L : ℕ, ℝ → (Fin L → Vec3) → (Fin L → Vec3) → ℂ)
    (hdiag : ∀ (L : ℕ) (t : ℝ) (k ξ : Fin L → Vec3),
      DifferentiableAt ℝ (fun s ↦ Fdiag L s k ξ) t ∧
      Complex.I * deriv (fun s ↦ Fdiag L s k ξ) t =
        (dispersionPhase k ξ : ℂ) * Fdiag L t k ξ -
        (ε : ℂ) * (∑ j : Fin L, fourierCorrStepLeft (Fdiag (L + 1) t) j k ξ) +
        (ε : ℂ) * (∑ ℓ : Fin L, fourierCorrStepRight (Fdiag (L + 1) t) ℓ k ξ)) :
    SatisfiesFourierHierarchy ε
      (fun L M t k ξ ↦ if h : L = M then Fdiag L t k (fun ℓ ↦ ξ (h ▸ ℓ)) else 0) := by
  intro L M t k ξ
  by_cases hLM : L = M
  · subst hLM; simpa using hdiag L t k ξ
  · simp [hLM]

/-- Forward Bochner–Fourier transform of the spatial Laplacian on `SchwartzMap Vec3 ℂ`:
`bochnerFourier (Δ g) k = -|k|² bochnerFourier g k`. -/
theorem bochnerFourier_laplacian_schwartz (g : SchwartzMap Vec3 ℂ) (k : Vec3) :
    MeasureTheory.bochnerFourier (Δ (g : Vec3 → ℂ)) k =
      -((‖k‖ ^ 2 : ℝ) : ℂ) * MeasureTheory.bochnerFourier (g : Vec3 → ℂ) k := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hcoe : Δ (g : Vec3 → ℂ) = ⇑(Δ g : SchwartzMap Vec3 ℂ) :=
    funext fun x ↦ (SchwartzMap.laplacian_apply g x).symm
  rw [hcoe, MeasureTheory.bochnerFourier_eq_smul_fourier,
    ← SchwartzMap.fourier_coe (Δ g : SchwartzMap Vec3 ℂ), SchwartzMap.laplacian_eq_sum b g,
    show 𝓕 (∑ i : Fin 3, ∂_{b i} (∂_{b i} g)) = ∑ i : Fin 3, 𝓕 (∂_{b i} (∂_{b i} g)) from
      map_sum (SchwartzMap.fourierTransformCLM ℂ) _ _,
    sum_apply]
  have hdir : ∀ (h : SchwartzMap Vec3 ℂ) (d : Fin 3) (w : Vec3),
      (𝓕 (∂_{b d} h)) w = (2 * Real.pi * Complex.I * (⟪w, b d⟫_ℝ : ℂ)) * (𝓕 h) w := fun h d w ↦ by
    have htemp : (fun u : Vec3 ↦ ⟪u, b d⟫_ℝ).HasTemperateGrowth :=
      ((innerSL ℝ).flip (b d)).hasTemperateGrowth
    simpa [SchwartzMap.smulLeftCLM_apply_apply htemp, Algebra.smul_def, mul_assoc, mul_left_comm,
      mul_comm] using congrArg (fun φ : SchwartzMap Vec3 ℂ ↦ φ w)
        (SchwartzMap.fourier_lineDerivOp_eq h (b d))
  have hterm : ∀ d : Fin 3, (𝓕 (∂_{b d} (∂_{b d} g))) ((2 * Real.pi)⁻¹ • k) =
      (Complex.I * (⟪k, b d⟫_ℝ : ℂ)) ^ 2 * (𝓕 (g : Vec3 → ℂ)) ((2 * Real.pi)⁻¹ • k) := fun d ↦ by
    rw [hdir _ d, hdir _ d, SchwartzMap.fourier_coe, real_inner_smul_left]
    have hpi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    push_cast; field_simp [hpi]
  simp_rw [hterm, ← Finset.sum_mul]
  have hparseval : ∑ d : Fin 3, ((⟪k, b d⟫_ℝ : ℝ) : ℂ) ^ 2 = ((‖k‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast (by simpa [real_inner_comm, Real.norm_eq_abs, sq_abs] using
      b.sum_sq_norm_inner_right k : ∑ d : Fin 3, (⟪k, b d⟫_ℝ) ^ 2 = ‖k‖ ^ 2)
  have hsq : ∑ d : Fin 3, (Complex.I * (⟪k, b d⟫_ℝ : ℂ)) ^ 2 = -((‖k‖ ^ 2 : ℝ) : ℂ) := by
    rw [show ∑ d : Fin 3, (Complex.I * (⟪k, b d⟫_ℝ : ℂ)) ^ 2 =
        Complex.I ^ 2 * ∑ d : Fin 3, ((⟪k, b d⟫_ℝ : ℝ) : ℂ) ^ 2 by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      hparseval, Complex.I_sq]; ring
  rw [hsq, MeasureTheory.bochnerFourier_eq_smul_fourier, Complex.real_smul, Complex.real_smul]
  ring

/-- Inverse Bochner–Fourier transform of the spatial Laplacian on `SchwartzMap Vec3 ℂ`:
`bochnerFourierInv (Δ g) ξ = -|ξ|² bochnerFourierInv g ξ`. -/
theorem bochnerFourierInv_laplacian_schwartz (g : SchwartzMap Vec3 ℂ) (ξ : Vec3) :
    MeasureTheory.bochnerFourierInv (Δ (g : Vec3 → ℂ)) ξ =
      -((‖ξ‖ ^ 2 : ℝ) : ℂ) * MeasureTheory.bochnerFourierInv (g : Vec3 → ℂ) ξ := by
  rw [MeasureTheory.bochnerFourierInv_eq_bochnerFourier_neg,
    bochnerFourier_laplacian_schwartz g (-ξ), norm_neg,
    ← MeasureTheory.bochnerFourierInv_eq_bochnerFourier_neg]

private lemma laplacian_prod_update {n : ℕ} (a : Fin n → Vec3 → ℂ) (C : ℂ) (j : Fin n)
    (x : Fin n → Vec3) :
    Δ (fun z : Vec3 ↦ (∏ r : Fin n, a r (Function.update x j z r)) * C) (x j) =
      (∏ r : Fin n, (if r = j then Δ (a j) else a r) (x r)) * C := by
  have hupd : (fun z : Vec3 ↦ (∏ r : Fin n, a r (Function.update x j z r)) * C) =
      fun z ↦ ((∏ r ∈ Finset.univ.erase j, a r (x r)) * C) * a j z := by
    ext z
    rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ a r (Function.update x j z r))
      (Finset.mem_univ j), Function.update_self,
      Finset.prod_congr rfl fun r hr ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]]
    ring
  rw [hupd, laplacian_const_mul, prod_update_fn (fun f v ↦ f v)]; ring

/-- **Multi-point Laplacian-to-dispersion identity**:
on any factorized Schwartz correlation `F(x; y) = (∏_j a_j(x_j)) (∏_ℓ b_ℓ(y_ℓ))`, the Fourier
transform of `(1/2)(∑_j Δ_{x_j} - ∑_ℓ Δ_{y_ℓ}) F` equals
`dispersionPhase(k, ξ) * corrFourier F k ξ`. -/
theorem corrFourier_laplacian_schwartz {L M : ℕ}
    (a : Fin L → SchwartzMap Vec3 ℂ) (b : Fin M → SchwartzMap Vec3 ℂ)
    (k : Fin L → Vec3) (ξ : Fin M → Vec3) :
    let F : (Fin L → Vec3) → (Fin M → Vec3) → ℂ :=
      fun x y ↦ (∏ j : Fin L, a j (x j)) * (∏ ℓ : Fin M, b ℓ (y ℓ))
    (1 / 2 : ℂ) *
        ((∑ j : Fin L, corrFourier (fun x y ↦ Δ (fun z ↦ F (Function.update x j z) y) (x j)) k ξ) -
         (∑ ℓ : Fin M, corrFourier (fun x y ↦ Δ (fun z ↦ F x (Function.update y ℓ z)) (y ℓ)) k ξ)) =
      (dispersionPhase k ξ : ℂ) * corrFourier F k ξ := by
  intro F
  have hL : ∀ j : Fin L,
      corrFourier (fun x y ↦ Δ (fun z ↦ F (Function.update x j z) y) (x j)) k ξ =
        -((‖k j‖ ^ 2 : ℝ) : ℂ) * corrFourier F k ξ := fun j ↦ by
    rw [funext fun x ↦ funext fun y ↦ laplacian_prod_update (fun r ↦ (a r : Vec3 → ℂ)) _ j x,
      corrFourier_mul_prod, corrFourier_mul_prod, prod_update_fn MeasureTheory.bochnerFourier,
      bochnerFourier_laplacian_schwartz (a j) (k j),
      ← Finset.mul_prod_erase Finset.univ
        (fun r ↦ MeasureTheory.bochnerFourier (a r : Vec3 → ℂ) (k r)) (Finset.mem_univ j)]; ring
  have hR : ∀ ℓ : Fin M,
      corrFourier (fun x y ↦ Δ (fun z ↦ F x (Function.update y ℓ z)) (y ℓ)) k ξ =
        -((‖ξ ℓ‖ ^ 2 : ℝ) : ℂ) * corrFourier F k ξ := fun ℓ ↦ by
    have hfun : (fun x y ↦ Δ (fun z ↦ F x (Function.update y ℓ z)) (y ℓ)) =
        fun x y ↦ (∏ r : Fin L, (a r : Vec3 → ℂ) (x r)) *
          (∏ s : Fin M, (if s = ℓ then Δ (b ℓ : Vec3 → ℂ) else (b s : Vec3 → ℂ)) (y s)) := by
      ext x y
      rw [show (fun z ↦ F x (Function.update y ℓ z)) =
          fun z ↦ (∏ s, (b s : Vec3 → ℂ) (Function.update y ℓ z s)) * (∏ r, (a r : Vec3 → ℂ) (x r))
          from funext fun _ ↦ mul_comm _ _,
        laplacian_prod_update (fun s ↦ (b s : Vec3 → ℂ)) _ ℓ y, mul_comm]
    rw [hfun, corrFourier_mul_prod, corrFourier_mul_prod,
      prod_update_fn MeasureTheory.bochnerFourierInv,
      bochnerFourierInv_laplacian_schwartz (b ℓ) (ξ ℓ),
      ← Finset.mul_prod_erase Finset.univ
        (fun s ↦ MeasureTheory.bochnerFourierInv (b s : Vec3 → ℂ) (ξ s)) (Finset.mem_univ ℓ)]; ring
  simp_rw [hL, hR, ← Finset.sum_mul, Finset.sum_neg_distrib, dispersionPhase_def]; push_cast; ring

private lemma bochnerFourier_mul_three_schwartz (f g h : SchwartzMap Vec3 ℂ) (p : Vec3) :
    MeasureTheory.bochnerFourier (fun z : Vec3 ↦ f z * g z * h z) p =
      ((1 / (2 * Real.pi) ^ (3 : ℕ) : ℝ) : ℂ) * ∫ kbar : Vec3, ∫ xibar : Vec3,
        MeasureTheory.bochnerFourier (f : Vec3 → ℂ) (p - kbar + xibar) *
          MeasureTheory.bochnerFourier (g : Vec3 → ℂ) kbar *
          MeasureTheory.bochnerFourierInv (h : Vec3 → ℂ) xibar := by
  let fh : SchwartzMap Vec3 ℂ := SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f h
  have hinner : ∀ kbar : Vec3,
      (∫ xibar : Vec3, MeasureTheory.bochnerFourier (f : Vec3 → ℂ) (p - kbar + xibar) *
          MeasureTheory.bochnerFourier (g : Vec3 → ℂ) kbar *
          MeasureTheory.bochnerFourierInv (h : Vec3 → ℂ) xibar) =
        (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
          (MeasureTheory.bochnerFourier (fh : Vec3 → ℂ) (p - kbar) *
            MeasureTheory.bochnerFourier (g : Vec3 → ℂ) kbar) := by
    intro kbar
    have hpull : (fun xibar ↦ MeasureTheory.bochnerFourier (f : Vec3 → ℂ) (p - kbar + xibar) *
          MeasureTheory.bochnerFourier (g : Vec3 → ℂ) kbar *
          MeasureTheory.bochnerFourierInv (h : Vec3 → ℂ) xibar) =
        fun xibar ↦ MeasureTheory.bochnerFourier (g : Vec3 → ℂ) kbar *
          (MeasureTheory.bochnerFourier (f : Vec3 → ℂ) ((p - kbar) + xibar) *
            MeasureTheory.bochnerFourierInv (h : Vec3 → ℂ) xibar) := funext fun _ ↦ by ring
    rw [hpull, integral_const_mul, integral_bochnerFourier_add_mul_inv f h (p - kbar),
      bochnerFourier_vec3_eq (fh : Vec3 → ℂ) (p - kbar)]
    have heq : (∫ z : Vec3, Complex.exp (-(⟪p - kbar, z⟫_ℝ : ℂ) * Complex.I) * (f z * h z)) =
        ∫ z : Vec3, Complex.exp (-(⟪z, p - kbar⟫_ℝ : ℂ) * Complex.I) * fh z :=
      integral_congr_ae (.of_forall fun z ↦ by
        dsimp only [fh, SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply']
        rw [real_inner_comm])
    rw [heq, ← mul_assoc (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ),
      ← mul_assoc (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ), two_pi_rpow_half_mul_neg, one_mul,
      mul_comm]
  simp_rw [hinner, integral_const_mul]
  rw [← MeasureTheory.integral_neg_eq_self]
  have hneg : (fun kbar : Vec3 ↦ MeasureTheory.bochnerFourier (fh : Vec3 → ℂ) (p - -kbar) *
        MeasureTheory.bochnerFourier (g : Vec3 → ℂ) (-kbar)) =
      fun kbar ↦ MeasureTheory.bochnerFourier (fh : Vec3 → ℂ) (p + kbar) *
        MeasureTheory.bochnerFourierInv (g : Vec3 → ℂ) kbar := funext fun kbar ↦ by
    rw [sub_neg_eq_add, MeasureTheory.bochnerFourierInv_eq_bochnerFourier_neg]
  rw [hneg, integral_bochnerFourier_add_mul_inv fh g p, ← mul_assoc, bochnerFourier_vec3_eq]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpow : ((1 / (2 * Real.pi) ^ (3 : ℕ) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) =
      (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    rw [one_div, ← Real.rpow_natCast (2 * Real.pi) 3, ← Real.rpow_neg hpi.le, ← Real.rpow_add hpi]
    congr 1; norm_num
  rw [hpow]; congr 1
  exact integral_congr_ae (.of_forall fun z ↦ by
    dsimp only [fh, SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply']
    rw [real_inner_comm]; ring)

private lemma bochnerFourierInv_mul_three_schwartz (f g h : SchwartzMap Vec3 ℂ) (q : Vec3) :
    MeasureTheory.bochnerFourierInv (fun z : Vec3 ↦ f z * g z * h z) q =
      ((1 / (2 * Real.pi) ^ (3 : ℕ) : ℝ) : ℂ) * ∫ kbar : Vec3, ∫ xibar : Vec3,
        MeasureTheory.bochnerFourier (f : Vec3 → ℂ) kbar *
          MeasureTheory.bochnerFourierInv (g : Vec3 → ℂ) (q + kbar - xibar) *
          MeasureTheory.bochnerFourierInv (h : Vec3 → ℂ) xibar := by
  rw [MeasureTheory.bochnerFourierInv_eq_bochnerFourier_neg,
    show (fun z : Vec3 ↦ f z * g z * h z) = fun z ↦ g z * f z * h z from funext fun _ ↦ by ring,
    bochnerFourier_mul_three_schwartz g f h (-q)]
  congr 1
  refine integral_congr_ae (.of_forall fun kbar ↦ integral_congr_ae (.of_forall fun xibar ↦ ?_))
  dsimp only
  rw [show -q - kbar + xibar = -(q + kbar - xibar) by abel,
    ← MeasureTheory.bochnerFourierInv_eq_bochnerFourier_neg]; ring

private lemma corrFourier_diagInsert_left_eval {L M : ℕ}
    (a : Fin (L + 1) → Vec3 → ℂ) (b : Fin (M + 1) → Vec3 → ℂ)
    (j : Fin L) (k : Fin L → Vec3) (ξ : Fin M → Vec3) :
    corrFourier (fun x y ↦ diagInsert
        (fun x' y' ↦ (∏ r : Fin (L + 1), a r (x' r)) * (∏ s : Fin (M + 1), b s (y' s)))
        (x j) x y) k ξ =
      ((∏ r ∈ Finset.univ.erase j, MeasureTheory.bochnerFourier (a r.castSucc) (k r)) *
        (∏ s : Fin M, MeasureTheory.bochnerFourierInv (b s.castSucc) (ξ s))) *
        MeasureTheory.bochnerFourier
          (fun z ↦ a j.castSucc z * a (Fin.last L) z * b (Fin.last M) z) (k j) := by
  let aj : Vec3 → ℂ := fun z ↦ a j.castSucc z * a (Fin.last L) z * b (Fin.last M) z
  have hdiag : (fun (x : Fin L → Vec3) (y : Fin M → Vec3) ↦ diagInsert
        (fun x' y' ↦ (∏ r : Fin (L + 1), a r (x' r)) * (∏ s : Fin (M + 1), b s (y' s)))
        (x j) x y) =
      fun x y ↦ (∏ r : Fin L, (if r = j then aj else a r.castSucc) (x r)) *
        (∏ s : Fin M, b s.castSucc (y s)) := by
    ext x y
    simp only [diagInsert_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    rw [← Finset.mul_prod_erase Finset.univ (fun r : Fin L ↦ a r.castSucc (x r))
      (Finset.mem_univ j), prod_update_fn (fun f v ↦ f v)]; dsimp only [aj]; ring
  rw [hdiag, corrFourier_mul_prod, prod_update_fn MeasureTheory.bochnerFourier]
  dsimp only [aj]; ring

private lemma corrFourier_diagInsert_right_eval {L M : ℕ}
    (a : Fin (L + 1) → Vec3 → ℂ) (b : Fin (M + 1) → Vec3 → ℂ)
    (ℓ : Fin M) (k : Fin L → Vec3) (ξ : Fin M → Vec3) :
    corrFourier (fun x y ↦ diagInsert
        (fun x' y' ↦ (∏ r : Fin (L + 1), a r (x' r)) * (∏ s : Fin (M + 1), b s (y' s)))
        (y ℓ) x y) k ξ =
      ((∏ r : Fin L, MeasureTheory.bochnerFourier (a r.castSucc) (k r)) *
        (∏ s ∈ Finset.univ.erase ℓ, MeasureTheory.bochnerFourierInv (b s.castSucc) (ξ s))) *
        MeasureTheory.bochnerFourierInv
          (fun z ↦ a (Fin.last L) z * b ℓ.castSucc z * b (Fin.last M) z) (ξ ℓ) := by
  let bℓ : Vec3 → ℂ := fun z ↦ a (Fin.last L) z * b ℓ.castSucc z * b (Fin.last M) z
  have hdiag : (fun (x : Fin L → Vec3) (y : Fin M → Vec3) ↦ diagInsert
        (fun x' y' ↦ (∏ r : Fin (L + 1), a r (x' r)) * (∏ s : Fin (M + 1), b s (y' s)))
        (y ℓ) x y) =
      fun x y ↦ (∏ r : Fin L, a r.castSucc (x r)) *
        (∏ s : Fin M, (if s = ℓ then bℓ else b s.castSucc) (y s)) := by
    ext x y
    simp only [diagInsert_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    rw [← Finset.mul_prod_erase Finset.univ (fun s : Fin M ↦ b s.castSucc (y s))
      (Finset.mem_univ ℓ), prod_update_fn (fun f v ↦ f v)]; dsimp only [bℓ]; ring
  rw [hdiag, corrFourier_mul_prod, prod_update_fn MeasureTheory.bochnerFourierInv]
  dsimp only [bℓ]; ring

/-- **Left diagonal-insertion Fourier identity**:
for any factorized `(L + 1, M + 1)` Schwartz correlation `Fnext`, the Fourier transform of the
left diagonal insertion `x ↦ diagInsert Fnext (x j) x y` equals `fourierCorrStepLeft` applied to
`corrFourier Fnext`. -/
theorem corrFourier_diagInsert_left_schwartz {L M : ℕ}
    (a : Fin (L + 1) → SchwartzMap Vec3 ℂ) (b : Fin (M + 1) → SchwartzMap Vec3 ℂ)
    (j : Fin L) (k : Fin L → Vec3) (ξ : Fin M → Vec3) :
    let Fnext : (Fin (L + 1) → Vec3) → (Fin (M + 1) → Vec3) → ℂ :=
      fun x y ↦ (∏ r : Fin (L + 1), a r (x r)) * (∏ s : Fin (M + 1), b s (y s))
    corrFourier (fun x y ↦ diagInsert Fnext (x j) x y) k ξ =
      fourierCorrStepLeft (corrFourier Fnext) j k ξ := by
  intro Fnext
  let C : ℂ := (∏ r ∈ Finset.univ.erase j,
      MeasureTheory.bochnerFourier (a r.castSucc : Vec3 → ℂ) (k r)) *
    (∏ s : Fin M, MeasureTheory.bochnerFourierInv (b s.castSucc : Vec3 → ℂ) (ξ s))
  have hRHS : ∀ kbar xibar : Vec3,
      corrFourier Fnext
          (Fin.snoc (Function.update k j (k j - kbar + xibar)) kbar) (Fin.snoc ξ xibar) =
        C * (MeasureTheory.bochnerFourier (a j.castSucc : Vec3 → ℂ) (k j - kbar + xibar) *
          MeasureTheory.bochnerFourier (a (Fin.last L) : Vec3 → ℂ) kbar *
          MeasureTheory.bochnerFourierInv (b (Fin.last M) : Vec3 → ℂ) xibar) := by
    intro kbar xibar
    dsimp only [Fnext]; rw [corrFourier_mul_prod, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have herase : ∏ r ∈ Finset.univ.erase j,
          MeasureTheory.bochnerFourier (a r.castSucc : Vec3 → ℂ)
            (Function.update k j (k j - kbar + xibar) r) =
        ∏ r ∈ Finset.univ.erase j,
          MeasureTheory.bochnerFourier (a r.castSucc : Vec3 → ℂ) (k r) :=
      Finset.prod_congr rfl fun r hr ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
    rw [← Finset.mul_prod_erase Finset.univ
        (fun r : Fin L ↦ MeasureTheory.bochnerFourier (a r.castSucc : Vec3 → ℂ)
          (Function.update k j (k j - kbar + xibar) r)) (Finset.mem_univ j),
      Function.update_self, herase]; dsimp only [C]; ring
  rw [corrFourier_diagInsert_left_eval (fun r ↦ (a r : Vec3 → ℂ)) (fun s ↦ (b s : Vec3 → ℂ)),
    fourierCorrStepLeft_def]
  simp_rw [hRHS, integral_const_mul]
  rw [bochnerFourier_mul_three_schwartz (a j.castSucc) (a (Fin.last L)) (b (Fin.last M)) (k j)]
  dsimp only [C]; ring

/-- **Right diagonal-insertion Fourier identity**:
for any factorized `(L + 1, M + 1)` Schwartz correlation `Fnext`, the Fourier transform of the
right diagonal insertion `y ↦ diagInsert Fnext (y ℓ) x y` equals `fourierCorrStepRight` applied to
`corrFourier Fnext`. -/
theorem corrFourier_diagInsert_right_schwartz {L M : ℕ}
    (a : Fin (L + 1) → SchwartzMap Vec3 ℂ) (b : Fin (M + 1) → SchwartzMap Vec3 ℂ)
    (ℓ : Fin M) (k : Fin L → Vec3) (ξ : Fin M → Vec3) :
    let Fnext : (Fin (L + 1) → Vec3) → (Fin (M + 1) → Vec3) → ℂ :=
      fun x y ↦ (∏ r : Fin (L + 1), a r (x r)) * (∏ s : Fin (M + 1), b s (y s))
    corrFourier (fun x y ↦ diagInsert Fnext (y ℓ) x y) k ξ =
      fourierCorrStepRight (corrFourier Fnext) ℓ k ξ := by
  intro Fnext
  let C : ℂ := (∏ r : Fin L, MeasureTheory.bochnerFourier (a r.castSucc : Vec3 → ℂ) (k r)) *
    (∏ s ∈ Finset.univ.erase ℓ, MeasureTheory.bochnerFourierInv (b s.castSucc : Vec3 → ℂ) (ξ s))
  have hRHS : ∀ kbar xibar : Vec3,
      corrFourier Fnext (Fin.snoc k kbar)
          (Fin.snoc (Function.update ξ ℓ (ξ ℓ + kbar - xibar)) xibar) =
        C * (MeasureTheory.bochnerFourier (a (Fin.last L) : Vec3 → ℂ) kbar *
          MeasureTheory.bochnerFourierInv (b ℓ.castSucc : Vec3 → ℂ) (ξ ℓ + kbar - xibar) *
          MeasureTheory.bochnerFourierInv (b (Fin.last M) : Vec3 → ℂ) xibar) := by
    intro kbar xibar
    dsimp only [Fnext]; rw [corrFourier_mul_prod, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have herase : ∏ s ∈ Finset.univ.erase ℓ,
          MeasureTheory.bochnerFourierInv (b s.castSucc : Vec3 → ℂ)
            (Function.update ξ ℓ (ξ ℓ + kbar - xibar) s) =
        ∏ s ∈ Finset.univ.erase ℓ,
          MeasureTheory.bochnerFourierInv (b s.castSucc : Vec3 → ℂ) (ξ s) :=
      Finset.prod_congr rfl fun s hs ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
    rw [← Finset.mul_prod_erase Finset.univ
        (fun s : Fin M ↦ MeasureTheory.bochnerFourierInv (b s.castSucc : Vec3 → ℂ)
          (Function.update ξ ℓ (ξ ℓ + kbar - xibar) s)) (Finset.mem_univ ℓ),
      Function.update_self, herase]; dsimp only [C]; ring
  rw [corrFourier_diagInsert_right_eval (fun r ↦ (a r : Vec3 → ℂ)) (fun s ↦ (b s : Vec3 → ℂ)),
    fourierCorrStepRight_def]
  simp_rw [hRHS, integral_const_mul]
  rw [bochnerFourierInv_mul_three_schwartz (a (Fin.last L)) (b ℓ.castSucc) (b (Fin.last M)) (ξ ℓ)]
  dsimp only [C]; ring

/-- Left diagonal-insertion Fourier identity on `prodCorr u (L + 1) (M + 1) t`. -/
theorem corrFourier_diagInsert_prodCorr_left_schwartz (u : ℝ → SchwartzMap Vec3 ℂ)
    (L M : ℕ) (t : ℝ) (j : Fin L) (k : Fin L → Vec3) (ξ : Fin M → Vec3) :
    corrFourier
        (fun x y ↦ diagInsert (prodCorr (fun s z ↦ u s z) (L + 1) (M + 1) t) (x j) x y) k ξ =
      fourierCorrStepLeft (corrFourier (prodCorr (fun s z ↦ u s z) (L + 1) (M + 1) t)) j k ξ := by
  have hfun : prodCorr (fun s z ↦ u s z) (L + 1) (M + 1) t =
      fun x y ↦ (∏ r : Fin (L + 1), schwartzConj (u t) (x r)) * (∏ s : Fin (M + 1), u t (y s)) :=
    funext fun x ↦ funext fun y ↦ prodCorr_def (fun s z ↦ u s z) (L + 1) (M + 1) t x y
  rw [hfun]
  exact corrFourier_diagInsert_left_schwartz (fun _ ↦ schwartzConj (u t)) (fun _ ↦ u t) j k ξ

/-- Right diagonal-insertion Fourier identity on `prodCorr u (L + 1) (M + 1) t`. -/
theorem corrFourier_diagInsert_prodCorr_right_schwartz (u : ℝ → SchwartzMap Vec3 ℂ)
    (L M : ℕ) (t : ℝ) (ℓ : Fin M) (k : Fin L → Vec3) (ξ : Fin M → Vec3) :
    corrFourier
        (fun x y ↦ diagInsert (prodCorr (fun s z ↦ u s z) (L + 1) (M + 1) t) (y ℓ) x y) k ξ =
      fourierCorrStepRight (corrFourier (prodCorr (fun s z ↦ u s z) (L + 1) (M + 1) t)) ℓ k ξ := by
  have hfun : prodCorr (fun s z ↦ u s z) (L + 1) (M + 1) t =
      fun x y ↦ (∏ r : Fin (L + 1), schwartzConj (u t) (x r)) * (∏ s : Fin (M + 1), u t (y s)) :=
    funext fun x ↦ funext fun y ↦ prodCorr_def (fun s z ↦ u s z) (L + 1) (M + 1) t x y
  rw [hfun]
  exact corrFourier_diagInsert_right_schwartz (fun _ ↦ schwartzConj (u t)) (fun _ ↦ u t) ℓ k ξ

private lemma hasDerivAt_bochnerFourier_time {v : ℝ → SchwartzMap Vec3 ℂ} {t : ℝ}
    {s : Set ℝ} (hs : s ∈ nhds t) {bound : Vec3 → ℝ} (hbound_int : Integrable bound)
    (hdiff : ∀ r ∈ s, ∀ x : Vec3, DifferentiableAt ℝ (fun a ↦ (v a : Vec3 → ℂ) x) r)
    (hbound : ∀ r ∈ s, ∀ x : Vec3, ‖deriv (fun a ↦ (v a : Vec3 → ℂ) x) r‖ ≤ bound x)
    (hmeas : AEStronglyMeasurable (fun x : Vec3 ↦ deriv (fun a ↦ (v a : Vec3 → ℂ) x) t))
    (p : Vec3) :
    HasDerivAt (fun r ↦ MeasureTheory.bochnerFourier (fun x ↦ (v r : Vec3 → ℂ) x) p)
      (MeasureTheory.bochnerFourier (fun x ↦ deriv (fun a ↦ (v a : Vec3 → ℂ) x) t) p) t := by
  obtain ⟨_, hderiv⟩ := _root_.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Filter.Eventually.of_forall fun r ↦ Continuous.aestronglyMeasurable
      (f := fun x : Vec3 ↦ Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) * (v r : Vec3 → ℂ) x)
      (by fun_prop))
    ((v t).integrable.norm.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun x ↦ by rw [norm_mul, norm_cexp_neg_real_mul_I, one_mul]))
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul hmeas)
    (.of_forall fun x r hr ↦ by
      rw [norm_mul, norm_cexp_neg_real_mul_I, one_mul]; exact hbound r hr x)
    hbound_int
    (.of_forall fun x r hr ↦ (hdiff r hr x).hasDerivAt.const_mul _)
  rw [funext fun r ↦ bochnerFourier_vec3_eq (fun x ↦ (v r : Vec3 → ℂ) x) p, bochnerFourier_vec3_eq]
  exact hderiv.const_mul _

private lemma bochnerFourier_linear_comb_schwartz {f g : SchwartzMap Vec3 ℂ} (a b : ℂ) (p : Vec3) :
    MeasureTheory.bochnerFourier (fun x : Vec3 ↦ a * f x + b * g x) p =
      a * MeasureTheory.bochnerFourier (f : Vec3 → ℂ) p +
        b * MeasureTheory.bochnerFourier (g : Vec3 → ℂ) p := by
  have hint : ∀ h : SchwartzMap Vec3 ℂ, Integrable
      (fun x : Vec3 ↦ Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) * h x) := fun h ↦
    h.integrable.norm.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun x ↦ by rw [norm_mul, norm_cexp_neg_real_mul_I, one_mul])
  rw [bochnerFourier_vec3_eq, bochnerFourier_vec3_eq, bochnerFourier_vec3_eq,
    show (fun x : Vec3 ↦ Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) * (a * f x + b * g x)) =
      fun x ↦ a * (Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) * f x) +
        b * (Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) * g x) from funext fun _ ↦ by ring,
    integral_add ((hint f).const_mul a) ((hint g).const_mul b),
    integral_const_mul, integral_const_mul]; ring

private lemma hasDerivAt_bochnerFourier_nls_modes {ε : ℝ} {u : ℝ → SchwartzMap Vec3 ℂ}
    (hu : IsCubicNLSSolution ε (fun t x ↦ u t x)) {t : ℝ} {s_nhds : Set ℝ}
    (hs_nhds : s_nhds ∈ nhds t) {bound : Vec3 → ℝ} (hbound_int : Integrable bound)
    (hbound_le : ∀ r ∈ s_nhds, ∀ x : Vec3, ‖deriv (fun a ↦ (u a : Vec3 → ℂ) x) r‖ ≤ bound x) :
    (∀ p : Vec3, HasDerivAt
      (fun r ↦ MeasureTheory.bochnerFourier (fun x ↦ starRingEnd ℂ (u r x)) p)
      ((-Complex.I) *
        ((1 / 2 : ℂ) * MeasureTheory.bochnerFourier (Δ (schwartzConj (u t) : Vec3 → ℂ)) p -
         (ε : ℂ) * MeasureTheory.bochnerFourier
          (fun x ↦ starRingEnd ℂ (u t x) * starRingEnd ℂ (u t x) * u t x) p)) t) ∧
    (∀ q : Vec3, HasDerivAt
      (fun r ↦ MeasureTheory.bochnerFourierInv (fun x ↦ (u r : Vec3 → ℂ) x) q)
      ((-Complex.I) * (-(1 / 2 : ℂ) * MeasureTheory.bochnerFourierInv (Δ (u t : Vec3 → ℂ)) q +
        (ε : ℂ) * MeasureTheory.bochnerFourierInv
          (fun x ↦ starRingEnd ℂ (u t x) * u t x * u t x) q)) t) := by
  have hu' := (isCubicNLSSolution_iff ε (fun t x ↦ u t x)).mp hu
  let mul3 : SchwartzMap Vec3 ℂ → SchwartzMap Vec3 ℂ → SchwartzMap Vec3 ℂ → SchwartzMap Vec3 ℂ :=
    fun f g h ↦ SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
      (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g) h
  have hdt_u : (fun x : Vec3 ↦ deriv (fun a ↦ (u a : Vec3 → ℂ) x) t) =
      fun x ↦ (-Complex.I * -(1 / 2 : ℂ)) * (Δ (u t) : SchwartzMap Vec3 ℂ) x +
        (-Complex.I * (ε : ℂ)) * (mul3 (schwartzConj (u t)) (u t) (u t)) x := by
    ext x; have heq := (hu' t x).2; rw [← SchwartzMap.laplacian_apply (u t) x] at heq
    rw [show deriv (fun a ↦ (u a : Vec3 → ℂ) x) t =
      (-Complex.I) * (Complex.I * deriv (fun a ↦ (u a : Vec3 → ℂ) x) t) by
        rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul], heq]
    dsimp only [mul3, SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply',
      schwartzConj_apply]; ring
  have hdt_c : (fun x : Vec3 ↦ deriv (fun a ↦ (schwartzConj (u a) : Vec3 → ℂ) x) t) =
      fun x ↦ (-Complex.I * (1 / 2 : ℂ)) * (Δ (schwartzConj (u t)) : SchwartzMap Vec3 ℂ) x +
        (-Complex.I * -(ε : ℂ)) * (mul3 (schwartzConj (u t)) (schwartzConj (u t)) (u t)) x := by
    ext x; dsimp only [schwartzConj_apply]
    have hlap : Δ (fun y ↦ starRingEnd ℂ (u t y)) x =
        (Δ (schwartzConj (u t)) : SchwartzMap Vec3 ℂ) x :=
      (SchwartzMap.laplacian_apply (schwartzConj (u t)) x).symm
    rw [show deriv (fun a ↦ starRingEnd ℂ (u a x)) t =
      (-Complex.I) * (Complex.I * deriv (fun a ↦ starRingEnd ℂ (u a x)) t) by
        rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul],
      (hu.conj_evol t x).2, hlap]
    dsimp only [mul3, SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply',
      schwartzConj_apply]; ring
  refine ⟨fun p ↦ ?_, fun q ↦ ?_⟩
  · have hd := hasDerivAt_bochnerFourier_time (v := fun r ↦ schwartzConj (u r)) hs_nhds hbound_int
      (fun r _ x ↦ (hu.conj_evol r x).1)
      (fun r hr x ↦ by
        dsimp only [schwartzConj_apply]
        have hst : deriv (fun a ↦ starRingEnd ℂ (u a x)) r =
            starRingEnd ℂ (deriv (fun a ↦ (u a : Vec3 → ℂ) x) r) :=
          (hu' r x).1.hasDerivAt.star.deriv
        rw [hst, RCLike.norm_conj]; exact hbound_le r hr x)
      (by rw [hdt_c]; exact Continuous.aestronglyMeasurable (by fun_prop)) p
    rw [hdt_c, bochnerFourier_linear_comb_schwartz,
      funext fun x ↦ SchwartzMap.laplacian_apply (schwartzConj (u t)) x,
      show ⇑(mul3 (schwartzConj (u t)) (schwartzConj (u t)) (u t)) =
        fun x ↦ starRingEnd ℂ (u t x) * starRingEnd ℂ (u t x) * u t x from rfl] at hd
    have hfun : (fun r ↦ MeasureTheory.bochnerFourier (fun x ↦ starRingEnd ℂ (u r x)) p) =
        fun r ↦ MeasureTheory.bochnerFourier (fun x ↦ (schwartzConj (u r) : Vec3 → ℂ) x) p := rfl
    rw [hfun]; convert hd using 1; ring
  · have hd := hasDerivAt_bochnerFourier_time (v := u) hs_nhds hbound_int
      (fun r _ x ↦ (hu' r x).1) hbound_le
      (by rw [hdt_u]; exact Continuous.aestronglyMeasurable (by fun_prop)) (-q)
    rw [hdt_u, bochnerFourier_linear_comb_schwartz,
      funext fun x ↦ SchwartzMap.laplacian_apply (u t) x,
      show ⇑(mul3 (schwartzConj (u t)) (u t) (u t)) =
        fun x ↦ starRingEnd ℂ (u t x) * u t x * u t x from rfl] at hd
    rw [funext fun r ↦ MeasureTheory.bochnerFourierInv_eq_bochnerFourier_neg
      (fun x ↦ (u r : Vec3 → ℂ) x) q]
    convert hd using 1
    rw [MeasureTheory.bochnerFourierInv_eq_bochnerFourier_neg,
      MeasureTheory.bochnerFourierInv_eq_bochnerFourier_neg]; ring

/-- **Derivation of the Fourier hierarchy PDE from cubic NLS on Schwartz fields**:
if `u : ℝ → SchwartzMap Vec3 ℂ` solves `IsCubicNLSSolution ε` with locally dominated time
derivative in `L¹(Vec3)`, then `F̂_{L,M}(t) := corrFourier (prodCorr u L M t)` satisfies
`SatisfiesFourierHierarchy ε F̂`. -/
theorem corrFourier_prodCorr_satisfiesFourierHierarchy {ε : ℝ} {u : ℝ → SchwartzMap Vec3 ℂ}
    (hu : IsCubicNLSSolution ε (fun t x ↦ u t x))
    (hdom : ∀ t : ℝ, ∃ s ∈ nhds t, ∃ bound : Vec3 → ℝ, Integrable bound ∧
      ∀ r ∈ s, ∀ x : Vec3, ‖deriv (fun a ↦ (u a : Vec3 → ℂ) x) r‖ ≤ bound x) :
    SatisfiesFourierHierarchy ε
      (fun L M t ↦ corrFourier (prodCorr (fun s x ↦ u s x) L M t)) := by
  intro L M t k ξ
  obtain ⟨s_nhds, hs_nhds, bound, hbound_int, hbound_le⟩ := hdom t
  obtain ⟨hF_left, hF_right⟩ :=
    hasDerivAt_bochnerFourier_nls_modes hu hs_nhds hbound_int hbound_le
  have hL_prod := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin L)))
    fun j _ ↦ hF_left (k j)
  have hR_prod := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin M)))
    fun ℓ _ ↦ hF_right (ξ ℓ)
  have hfun_prod : (fun r ↦ corrFourier (prodCorr (fun s x ↦ u s x) L M r) k ξ) =
      (fun r ↦ ∏ j : Fin L, MeasureTheory.bochnerFourier (fun x ↦ starRingEnd ℂ (u r x)) (k j)) *
      (fun r ↦ ∏ ℓ : Fin M, MeasureTheory.bochnerFourierInv (fun x ↦ (u r : Vec3 → ℂ) x) (ξ ℓ)) :=
    funext fun r ↦ corrFourier_prodCorr (fun s x ↦ u s x) L M r k ξ
  refine ⟨by rw [hfun_prod]; exact (hL_prod.mul hR_prod).differentiableAt, ?_⟩
  rw [hfun_prod, (hL_prod.mul hR_prod).deriv]
  simp only [smul_eq_mul]
  have hprod_eq : prodCorr (fun s z ↦ u s z) (L + 1) (M + 1) t =
      fun x y ↦ (∏ r : Fin (L + 1), starRingEnd ℂ (u t (x r))) * (∏ s : Fin (M + 1), u t (y s)) :=
    funext fun x ↦ funext fun y ↦ prodCorr_def _ _ _ _ x y
  have hleft_step : ∀ j : Fin L,
      Complex.I * (((∏ r ∈ Finset.univ.erase j,
          MeasureTheory.bochnerFourier (fun x ↦ starRingEnd ℂ (u t x)) (k r)) *
        ((-Complex.I) * ((1 / 2 : ℂ) *
            MeasureTheory.bochnerFourier (Δ (schwartzConj (u t) : Vec3 → ℂ)) (k j) -
          (ε : ℂ) * MeasureTheory.bochnerFourier
            (fun x ↦ starRingEnd ℂ (u t x) * starRingEnd ℂ (u t x) * u t x) (k j)))) *
        (∏ ℓ : Fin M, MeasureTheory.bochnerFourierInv (fun x ↦ (u t : Vec3 → ℂ) x) (ξ ℓ))) =
      (1 / 2 : ℂ) * (-((‖k j‖ ^ 2 : ℝ) : ℂ) * corrFourier (prodCorr (fun s x ↦ u s x) L M t) k ξ) -
      (ε : ℂ) * fourierCorrStepLeft
        (corrFourier (prodCorr (fun s x ↦ u s x) (L + 1) (M + 1) t)) j k ξ := by
    intro j
    rw [bochnerFourier_laplacian_schwartz (schwartzConj (u t)) (k j),
      ← corrFourier_diagInsert_prodCorr_left_schwartz u L M t j k ξ, hprod_eq,
      corrFourier_diagInsert_left_eval (fun _ x ↦ starRingEnd ℂ (u t x)) (fun _ y ↦ u t y) j k ξ,
      corrFourier_prodCorr,
      ← Finset.mul_prod_erase Finset.univ
        (fun r ↦ MeasureTheory.bochnerFourier (fun x ↦ starRingEnd ℂ (u t x)) (k r))
        (Finset.mem_univ j),
      show MeasureTheory.bochnerFourier (schwartzConj (u t) : Vec3 → ℂ) (k j) =
        MeasureTheory.bochnerFourier (fun x ↦ starRingEnd ℂ (u t x)) (k j) from rfl]
    calc
      _ = (Complex.I * -Complex.I) * ((1 / 2 : ℂ) * (-((‖k j‖ ^ 2 : ℝ) : ℂ) *
            (MeasureTheory.bochnerFourier (fun x ↦ starRingEnd ℂ (u t x)) (k j) *
              (∏ r ∈ Finset.univ.erase j,
                MeasureTheory.bochnerFourier (fun x ↦ starRingEnd ℂ (u t x)) (k r)) *
              ∏ ℓ : Fin M, MeasureTheory.bochnerFourierInv (fun x ↦ (u t : Vec3 → ℂ) x) (ξ ℓ))) -
          (ε : ℂ) * (((∏ r ∈ Finset.univ.erase j,
              MeasureTheory.bochnerFourier (fun x ↦ starRingEnd ℂ (u t x)) (k r)) *
            ∏ s : Fin M, MeasureTheory.bochnerFourierInv (fun y ↦ (u t : Vec3 → ℂ) y) (ξ s)) *
            MeasureTheory.bochnerFourier
              (fun z ↦ starRingEnd ℂ (u t z) * starRingEnd ℂ (u t z) * u t z) (k j))) := by ring
      _ = _ := by rw [mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have hright_step : ∀ ℓ : Fin M,
      Complex.I * ((∏ j : Fin L,
          MeasureTheory.bochnerFourier (fun x ↦ starRingEnd ℂ (u t x)) (k j)) *
        ((∏ s ∈ Finset.univ.erase ℓ,
          MeasureTheory.bochnerFourierInv (fun x ↦ (u t : Vec3 → ℂ) x) (ξ s)) *
        ((-Complex.I) * (-(1 / 2 : ℂ) * MeasureTheory.bochnerFourierInv (Δ (u t : Vec3 → ℂ)) (ξ ℓ) +
          (ε : ℂ) * MeasureTheory.bochnerFourierInv
            (fun x ↦ starRingEnd ℂ (u t x) * u t x * u t x) (ξ ℓ))))) =
      (1 / 2 : ℂ) * (((‖ξ ℓ‖ ^ 2 : ℝ) : ℂ) * corrFourier (prodCorr (fun s x ↦ u s x) L M t) k ξ) +
      (ε : ℂ) * fourierCorrStepRight
        (corrFourier (prodCorr (fun s x ↦ u s x) (L + 1) (M + 1) t)) ℓ k ξ := by
    intro ℓ
    rw [bochnerFourierInv_laplacian_schwartz (u t) (ξ ℓ),
      ← corrFourier_diagInsert_prodCorr_right_schwartz u L M t ℓ k ξ, hprod_eq,
      corrFourier_diagInsert_right_eval (fun _ x ↦ starRingEnd ℂ (u t x)) (fun _ y ↦ u t y) ℓ k ξ,
      corrFourier_prodCorr,
      ← Finset.mul_prod_erase Finset.univ
        (fun s ↦ MeasureTheory.bochnerFourierInv (fun x ↦ (u t : Vec3 → ℂ) x) (ξ s))
        (Finset.mem_univ ℓ)]
    calc
      _ = (Complex.I * -Complex.I) * ((1 / 2 : ℂ) * (((‖ξ ℓ‖ ^ 2 : ℝ) : ℂ) *
            ((∏ j : Fin L, MeasureTheory.bochnerFourier (fun x ↦ starRingEnd ℂ (u t x)) (k j)) *
              (MeasureTheory.bochnerFourierInv (fun x ↦ (u t : Vec3 → ℂ) x) (ξ ℓ) *
                ∏ s ∈ Finset.univ.erase ℓ,
                  MeasureTheory.bochnerFourierInv (fun x ↦ (u t : Vec3 → ℂ) x) (ξ s)))) +
          (ε : ℂ) * (((∏ r : Fin L,
              MeasureTheory.bochnerFourier (fun x ↦ starRingEnd ℂ (u t x)) (k r)) *
            ∏ s ∈ Finset.univ.erase ℓ,
              MeasureTheory.bochnerFourierInv (fun y ↦ (u t : Vec3 → ℂ) y) (ξ s)) *
            MeasureTheory.bochnerFourierInv
              (fun z ↦ starRingEnd ℂ (u t z) * u t z * u t z) (ξ ℓ))) := by ring
      _ = _ := by rw [mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  rw [mul_add, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  simp_rw [hleft_step, hright_step, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_neg_distrib, dispersionPhase_def]
  push_cast; ring

private lemma hasDerivAt_dispersive_phase (ω : ℝ) (A : ℂ) (t : ℝ) :
    DifferentiableAt ℝ (fun s : ℝ ↦ Complex.exp (-Complex.I * ((s * ω : ℝ) : ℂ)) * A) t ∧
    Complex.I * deriv (fun s : ℝ ↦ Complex.exp (-Complex.I * ((s * ω : ℝ) : ℂ)) * A) t =
      (ω : ℂ) * (Complex.exp (-Complex.I * ((t * ω : ℝ) : ℂ)) * A) := by
  have hr : HasDerivAt (fun s : ℝ ↦ s * ω) ω t := by simpa using (hasDerivAt_id t).mul_const ω
  have hF : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * ((s * ω : ℝ) : ℂ)) * A)
      (Complex.exp (-Complex.I * ((t * ω : ℝ) : ℂ)) * A * (-Complex.I * (ω : ℂ))) t := by
    convert (hr.ofReal_comp.const_mul (-Complex.I)).cexp.mul_const A using 1; ring
  refine ⟨hF.differentiableAt, ?_⟩
  rw [hF.deriv]
  calc
    _ = (Complex.I * -Complex.I) * (ω : ℂ) *
          (Complex.exp (-Complex.I * ((t * ω : ℝ) : ℂ)) * A) := by ring
    _ = _ := by rw [mul_neg, Complex.I_mul_I, neg_neg, one_mul]

/-- **Non-trivial dispersive Gaussian packet witness for `SatisfiesFourierHierarchy 0`**. -/
theorem dispersiveGaussianPacket_satisfiesFourierHierarchy :
    let Fhat : ∀ L M : ℕ, ℝ → (Fin L → Vec3) → (Fin M → Vec3) → ℂ :=
      fun L M t k ξ ↦
        Complex.exp (-Complex.I * ((t * dispersionPhase k ξ : ℝ) : ℂ)) *
          Complex.exp (-(((∑ j : Fin L, ‖k j‖ ^ 2) + (∑ ℓ : Fin M, ‖ξ ℓ‖ ^ 2) : ℝ) : ℂ) / 2)
    SatisfiesFourierHierarchy 0 Fhat ∧ ∀ L : ℕ, Fhat L L 0 (fun _ ↦ 0) (fun _ ↦ 0) = 1 := by
  intro Fhat
  refine ⟨fun L M t k ξ ↦ ?_, fun L ↦ by simp [Fhat]⟩
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, add_zero]
  exact hasDerivAt_dispersive_phase (dispersionPhase k ξ) _ t

/-- **Non-trivial nonzero-coupling witness for `SatisfiesFourierHierarchy ε` (`∀ ε : ℝ`)**. -/
theorem singlePairGaussianPacket_satisfiesFourierHierarchy (ε : ℝ) :
    let Fhat : ∀ L M : ℕ, ℝ → (Fin L → Vec3) → (Fin M → Vec3) → ℂ :=
      fun L M t k ξ ↦
        if L = 1 ∧ M = 1 then
          Complex.exp (-Complex.I * ((t * dispersionPhase k ξ : ℝ) : ℂ)) *
            Complex.exp (-(((∑ j : Fin L, ‖k j‖ ^ 2) + (∑ ℓ : Fin M, ‖ξ ℓ‖ ^ 2) : ℝ) : ℂ) / 2)
        else 0
    SatisfiesFourierHierarchy ε Fhat ∧ Fhat 1 1 0 (fun _ ↦ 0) (fun _ ↦ 0) = 1 := by
  intro Fhat
  refine ⟨fun L M t k ξ ↦ ?_, by simp [Fhat]⟩
  have hstepL : ∀ j : Fin L, fourierCorrStepLeft (Fhat (L + 1) (M + 1) t) j k ξ = 0 := fun j ↦ by
    simp [Fhat, (Fin.pos j).ne']
  have hstepR : ∀ ℓ : Fin M, fourierCorrStepRight (Fhat (L + 1) (M + 1) t) ℓ k ξ = 0 := fun ℓ ↦ by
    simp [Fhat, (Fin.pos ℓ).ne']
  simp_rw [hstepL, hstepR, Finset.sum_const_zero, mul_zero, sub_zero, add_zero]
  by_cases h11 : L = 1 ∧ M = 1
  · rcases h11 with ⟨rfl, rfl⟩
    rw [show (fun s ↦ Fhat 1 1 s k ξ) = fun s ↦
      Complex.exp (-Complex.I * ((s * dispersionPhase k ξ : ℝ) : ℂ)) *
        Complex.exp (-(((∑ j : Fin 1, ‖k j‖ ^ 2) + (∑ ℓ : Fin 1, ‖ξ ℓ‖ ^ 2) : ℝ) : ℂ) / 2)
      from funext fun s ↦ by simp [Fhat]]
    exact hasDerivAt_dispersive_phase (dispersionPhase k ξ) _ t
  · simp [Fhat, h11]

end FourierHierarchyPDE

end Papers.arxiv_2605_02540
