module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirza Karamehmedović, Faouzi Triki,
   "Accelerated Born series for high-frequency strong scattering by weakly non-radial media",
   arXiv:2610.23428, https://arxiv.org/abs/2610.23428. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23428.VolumePotential

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Complex-Bilinear Pairing, Transpose Eigenpairs, and Spectral Evolution

This module formalizes the complex-bilinear $L^2(D)$ pairing, bounded multiplication operators,
kernel symmetry and transpose eigenpair theorems for the radiating Helmholtz volume potentials
$V_a(k)$ in dimensions $d = 1, 2, 3$, the exact Hellmann–Feynman spectral evolution differential
equation along the affine homotopy $q_t = (1 - t) q_0 + t q_{\mathrm{rad}}$, and the first-order
non-radial perturbation equation and spectral correction formula $\mu$, proved in Lean with standard
axioms.

## Main declarations

- **Complex-bilinear pairing and multiplication operators**: `bilinearPairing`,
  `norm_bilinearPairing_le`, `continuous_bilinearPairing`, `mulBoundedCLM`,
  `coeFn_mulBoundedCLM`, `bilinearPairing_mulBoundedCLM_symm`.
- **Unweighted potentials, kernel symmetry, and transpose eigenpairs**:
  `unweightedPotential1D`, `unweightedPotential2D`, `unweightedPotential3D`,
  `volumePotential1D_eq_comp_mulBoundedCLM`, `volumePotential2D_eq_comp_mulBoundedCLM`,
  `volumePotential3D_eq_comp_mulBoundedCLM`, `bilinearPairing_unweightedPotential1D_symm`,
  `bilinearPairing_unweightedPotential2D_symm`, `bilinearPairing_unweightedPotential3D_symm`,
  `transposePotential1D`, `transposePotential2D`, `transposePotential3D`,
  `bilinearPairing_smul_volumePotential1D_left`, `bilinearPairing_smul_volumePotential2D_left`,
  `bilinearPairing_smul_volumePotential3D_left`, `transposePotential1D_mulBoundedCLM_eigen`,
  `transposePotential2D_mulBoundedCLM_eigen`, `transposePotential3D_mulBoundedCLM_eigen`.
- **Exact spectral evolution ODE (Eq. (7))**: `homotopyProfile1D`,
  `homotopyProfileRadial`, `volumePotential1D_homotopy_affine`, `volumePotential2D_homotopy_affine`,
  `volumePotential3D_homotopy_affine`, `spectral_evolution_pairing_1D`,
  `spectral_evolution_pairing_2D`, `spectral_evolution_pairing_3D`, `spectral_evolution_ode_1D`,
  `spectral_evolution_ode_2D`, `spectral_evolution_ode_3D`,
  `complexLog_spectral_evolution_ode_1D`, `complexLog_spectral_evolution_ode_2D`,
  `complexLog_spectral_evolution_ode_3D`.
- **Non-radial perturbation (Eq. (14)) and spectral correction (Eq. (15))**:
  `volumePotential2D_weaklyNonRadial_decomp`, `volumePotential3D_weaklyNonRadial_decomp`,
  `SatisfiesFirstOrderPerturbation2D`, `SatisfiesFirstOrderPerturbation3D`,
  `firstOrder_correction_pairing_2D`, `firstOrder_correction_pairing_3D`,
  `firstOrder_spectral_correction_2D`, `firstOrder_spectral_correction_3D`,
  `hasDerivAt_eigen_satisfiesFirstOrderPerturbation_2D`,
  `hasDerivAt_eigen_satisfiesFirstOrderPerturbation_3D`.

## Source correspondence

- `main.tex` (Section 2.1, lines 160–190, and
  Section 2.2 ("Spectral correction"), lines 354–375):
  - Complex-bilinear pairing $\langle u, v \rangle = \int_D u(x) v(x)\,dx$, multiplication
    operator $Q_a$, kernel symmetry $K(k)^T = K(k)$, and transpose eigenpairs
    $(k^2 V_a(k))^T (a \varphi) = \lambda (a \varphi)$ (lines 175–178, 365):
    `bilinearPairing`, `mulBoundedCLM`, `bilinearPairing_unweightedPotential1D_symm`,
    `bilinearPairing_unweightedPotential2D_symm`, `bilinearPairing_unweightedPotential3D_symm`,
    `transposePotential1D_mulBoundedCLM_eigen`, `transposePotential2D_mulBoundedCLM_eigen`,
    `transposePotential3D_mulBoundedCLM_eigen`.
  - Affine operator homotopy $V_{q_t}(k) = V_{q_0}(k) + t V_{q_{\mathrm{rad}} - q_0}(k)$ and exact
    spectral evolution ODE Eq. (7) (lines 161, 179–190): `homotopyProfile1D`,
    `homotopyProfileRadial`, `volumePotential1D_homotopy_affine`,
    `volumePotential2D_homotopy_affine`, `volumePotential3D_homotopy_affine`,
    `spectral_evolution_pairing_1D`, `spectral_evolution_pairing_2D`,
    `spectral_evolution_pairing_3D`, `spectral_evolution_ode_1D`, `spectral_evolution_ode_2D`,
    `spectral_evolution_ode_3D`, `complexLog_spectral_evolution_ode_1D`,
    `complexLog_spectral_evolution_ode_2D`, `complexLog_spectral_evolution_ode_3D`.
  - Non-radial perturbation equation Eq. (14) and first-order spectral correction
    Eq. (15) (lines 354–375): `SatisfiesFirstOrderPerturbation2D`,
    `SatisfiesFirstOrderPerturbation3D`, `firstOrder_correction_pairing_2D`,
    `firstOrder_correction_pairing_3D`, `firstOrder_spectral_correction_2D`,
    `firstOrder_spectral_correction_3D`, `hasDerivAt_eigen_satisfiesFirstOrderPerturbation_2D`,
    `hasDerivAt_eigen_satisfiesFirstOrderPerturbation_3D`.
  - Vanishing of $\mu$ on radial modes under zero-mean angular perturbations is proved in
    `Papers.arxiv_2610_23428.NonRadialCorrection`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2610_23428

/-! ### Section 1: Complex-Bilinear Pairing on $L^2(\mu; \mathbb{C})$ -/

/-- Complex-bilinear pairing $\langle u, v \rangle = \int_X u(x) v(x)\,d\mu(x)$ on
$L^2(\mu; \mathbb{C})$. -/
def bilinearPairing {α : Type*} [MeasurableSpace α] (μ : Measure α) (u v : Lp ℂ 2 μ) : ℂ :=
  ∫ x, u x * v x ∂μ

/-- Unfolding identity for `bilinearPairing`. -/
theorem bilinearPairing_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (u v : Lp ℂ 2 μ) :
    bilinearPairing μ u v = ∫ x, u x * v x ∂μ := by rw [bilinearPairing]

private theorem integrable_mul_of_memLp_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u v : Lp ℂ 2 μ) : Integrable (fun x ↦ u x * v x) μ :=
  (Lp.memLp u).integrable_mul (Lp.memLp v)

/-- Symmetry of the complex-bilinear pairing: $\langle u, v \rangle = \langle v, u \rangle$. -/
theorem bilinearPairing_comm {α : Type*} [MeasurableSpace α] (μ : Measure α) (u v : Lp ℂ 2 μ) :
    bilinearPairing μ u v = bilinearPairing μ v u := by
  simp only [bilinearPairing_def, mul_comm]

@[simp, grind =]
theorem bilinearPairing_zero_left {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (v : Lp ℂ 2 μ) : bilinearPairing μ 0 v = 0 := by
  rw [bilinearPairing_def, integral_congr_ae (Lp.coeFn_zero ℂ 2 μ |>.mono fun x hx ↦ by
    rw [hx, Pi.zero_apply, zero_mul]), integral_zero]

@[simp, grind =]
theorem bilinearPairing_zero_right {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (u : Lp ℂ 2 μ) : bilinearPairing μ u 0 = 0 := by
  rw [bilinearPairing_comm, bilinearPairing_zero_left]

theorem bilinearPairing_add_left {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (u₁ u₂ v : Lp ℂ 2 μ) :
    bilinearPairing μ (u₁ + u₂) v = bilinearPairing μ u₁ v + bilinearPairing μ u₂ v := by
  rw [bilinearPairing_def, bilinearPairing_def, bilinearPairing_def,
    integral_congr_ae (Lp.coeFn_add u₁ u₂ |>.mono fun x hx ↦ by rw [hx, Pi.add_apply, add_mul]),
    integral_add (integrable_mul_of_memLp_two u₁ v) (integrable_mul_of_memLp_two u₂ v)]

theorem bilinearPairing_add_right {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (u v₁ v₂ : Lp ℂ 2 μ) :
    bilinearPairing μ u (v₁ + v₂) = bilinearPairing μ u v₁ + bilinearPairing μ u v₂ := by
  rw [bilinearPairing_comm, bilinearPairing_add_left, bilinearPairing_comm μ v₁ u,
    bilinearPairing_comm μ v₂ u]

theorem bilinearPairing_smul_left {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c : ℂ) (u v : Lp ℂ 2 μ) :
    bilinearPairing μ (c • u) v = c * bilinearPairing μ u v := by
  rw [bilinearPairing_def, bilinearPairing_def, ← integral_const_mul]
  exact integral_congr_ae (Lp.coeFn_smul c u |>.mono fun x hx ↦ by
    dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc])

theorem bilinearPairing_smul_right {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c : ℂ) (u v : Lp ℂ 2 μ) :
    bilinearPairing μ u (c • v) = c * bilinearPairing μ u v := by
  rw [bilinearPairing_comm, bilinearPairing_smul_left, bilinearPairing_comm]

theorem bilinearPairing_sub_left {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (u₁ u₂ v : Lp ℂ 2 μ) :
    bilinearPairing μ (u₁ - u₂) v = bilinearPairing μ u₁ v - bilinearPairing μ u₂ v := by
  rw [sub_eq_add_neg, bilinearPairing_add_left, ← neg_one_smul ℂ u₂, bilinearPairing_smul_left]
  ring

theorem bilinearPairing_sub_right {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (u v₁ v₂ : Lp ℂ 2 μ) :
    bilinearPairing μ u (v₁ - v₂) = bilinearPairing μ u v₁ - bilinearPairing μ u v₂ := by
  rw [bilinearPairing_comm, bilinearPairing_sub_left, bilinearPairing_comm μ v₁ u,
    bilinearPairing_comm μ v₂ u]

/-- Cauchy–Schwarz bound for the complex-bilinear pairing:
$\|\langle u, v \rangle\| \le \|u\|_{L^2} \|v\|_{L^2}$. -/
theorem norm_bilinearPairing_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (u v : Lp ℂ 2 μ) : ‖bilinearPairing μ u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [bilinearPairing_def]
  have h1 : ‖∫ x, u x * v x ∂μ‖ ≤ ∫ x, ‖u x‖ * ‖v x‖ ∂μ := by
    simpa only [norm_mul] using norm_integral_le_integral_norm (fun x ↦ u x * v x)
  have hu_norm : MemLp (fun x ↦ ‖u x‖) 2 μ := (Lp.memLp u).norm
  have hv_norm : MemLp (fun x ↦ ‖v x‖) 2 μ := (Lp.memLp v).norm
  let uR : Lp ℝ 2 μ := hu_norm.toLp (fun x ↦ ‖u x‖)
  let vR : Lp ℝ 2 μ := hv_norm.toLp (fun x ↦ ‖v x‖)
  have hinner : ∫ x, ‖u x‖ * ‖v x‖ ∂μ = ⟪uR, vR⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu_norm.coeFn_toLp, hv_norm.coeFn_toLp] with x hux hvx
    rw [hux, hvx, RCLike.inner_apply, conj_trivial, mul_comm]
  have huR_norm : ‖uR‖ = ‖u‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable u)]
  have hvR_norm : ‖vR‖ = ‖v‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable v)]
  calc ‖∫ x, u x * v x ∂μ‖ ≤ ∫ x, ‖u x‖ * ‖v x‖ ∂μ := h1
    _ = ⟪uR, vR⟫_ℝ := hinner
    _ ≤ ‖uR‖ * ‖vR‖ := real_inner_le_norm uR vR
    _ = ‖u‖ * ‖v‖ := by rw [huR_norm, hvR_norm]

/-- The complex-bilinear pairing is bounded bilinear on $L^2(\mu; \mathbb{C}) \times
L^2(\mu; \mathbb{C})$. -/
theorem isBoundedBilinearMap_bilinearPairing {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    IsBoundedBilinearMap ℂ (fun p : Lp ℂ 2 μ × Lp ℂ 2 μ ↦ bilinearPairing μ p.1 p.2) where
  add_left := bilinearPairing_add_left μ
  smul_left := bilinearPairing_smul_left μ
  add_right := bilinearPairing_add_right μ
  smul_right := bilinearPairing_smul_right μ
  bound := ⟨1, zero_lt_one, fun u v ↦ by simpa using norm_bilinearPairing_le μ u v⟩

/-- Joint continuity of `bilinearPairing μ` on
$L^2(\mu; \mathbb{C}) \times L^2(\mu; \mathbb{C})$. -/
theorem continuous_bilinearPairing {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    Continuous (fun p : Lp ℂ 2 μ × Lp ℂ 2 μ ↦ bilinearPairing μ p.1 p.2) :=
  (isBoundedBilinearMap_bilinearPairing μ).continuous

/-! ### Section 2: Multiplication Operators, Kernel Symmetry, and Transpose Eigenpairs -/

private theorem ae_norm_le_eLpNorm_top' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a : α → ℂ} (ha : MemLp a ⊤ μ) : ∀ᵐ x ∂μ, ‖a x‖ ≤ (eLpNorm a ⊤ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := a) (μ := μ)] with x hx
  rw [← eLpNorm_exponent_top ha.aestronglyMeasurable] at hx
  exact ENNReal.toReal_mono ha.eLpNorm_ne_top (by simpa [ofReal_norm] using hx)

private theorem memLp_two_mul_of_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a : α → ℂ} (ha : MemLp a ⊤ μ) (u : Lp ℂ 2 μ) :
    MemLp (fun x ↦ a x * u x) 2 μ := by
  refine MemLp.of_le_mul (Lp.memLp u)
    (ha.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
    (c := (eLpNorm a ⊤ μ).toReal) ?_
  filter_upwards [ae_norm_le_eLpNorm_top' ha] with x hx
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg (u x))

/-- Multiplication operator $Q_a u = a u$ on $L^2(\mu; \mathbb{C})$ induced by an essentially
bounded contrast $a \in L^\infty(\mu; \mathbb{C})$. -/
def mulBoundedCLM {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a : α → ℂ) (ha : MemLp a ⊤ μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_two_mul_of_top ha u).toLp (fun x ↦ a x * u x)
      map_add' := fun u v ↦ by
        rw [Lp.ext_iff]
        filter_upwards [MemLp.coeFn_toLp (memLp_two_mul_of_top ha (u + v)),
          MemLp.coeFn_toLp (memLp_two_mul_of_top ha u),
          MemLp.coeFn_toLp (memLp_two_mul_of_top ha v),
          Lp.coeFn_add u v,
          Lp.coeFn_add ((memLp_two_mul_of_top ha u).toLp (fun x ↦ a x * u x))
            ((memLp_two_mul_of_top ha v).toLp (fun x ↦ a x * v x))] with x huv hu hv h1 h2
        rw [huv, h2, Pi.add_apply, hu, hv, h1, Pi.add_apply, mul_add]
      map_smul' := fun c u ↦ by
        rw [Lp.ext_iff, RingHom.id_apply]
        filter_upwards [MemLp.coeFn_toLp (memLp_two_mul_of_top ha (c • u)),
          MemLp.coeFn_toLp (memLp_two_mul_of_top ha u),
          Lp.coeFn_smul c u,
          Lp.coeFn_smul c ((memLp_two_mul_of_top ha u).toLp (fun x ↦ a x * u x))]
          with x hcu hu h1 h2
        rw [hcu, h2, Pi.smul_apply, smul_eq_mul, hu, h1, Pi.smul_apply, smul_eq_mul]; ring }
    (eLpNorm a ⊤ μ).toReal
    (fun u ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
      have hle : eLpNorm (fun x ↦ a x * u x) 2 μ ≤
          ENNReal.ofReal (eLpNorm a ⊤ μ).toReal * eLpNorm u 2 μ := by
        have h1 := (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          (g := fun x ↦ ‖u x‖) (c := (eLpNorm a ⊤ μ).toReal)
          (ha.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
          ((ae_norm_le_eLpNorm_top' ha).mono fun x hx ↦ by
            rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (norm_nonneg (u x))]
            exact mul_le_mul_of_nonneg_right hx (norm_nonneg (u x)))) 2
        rwa [eLpNorm_norm _ (Lp.aestronglyMeasurable u)] at h1
      calc (eLpNorm (fun x ↦ a x * u x) 2 μ).toReal
          ≤ (ENNReal.ofReal (eLpNorm a ⊤ μ).toReal * eLpNorm u 2 μ).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)) hle
        _ = (eLpNorm a ⊤ μ).toReal * ‖u‖ := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ENNReal.toReal_nonneg, Lp.norm_def])

/-- Almost-everywhere pointwise representation of `mulBoundedCLM`. -/
theorem coeFn_mulBoundedCLM {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {a : α → ℂ} (ha : MemLp a ⊤ μ) (u : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, mulBoundedCLM μ a ha u x = a x * u x :=
  MemLp.coeFn_toLp (memLp_two_mul_of_top ha u)

@[simp, grind =]
theorem mulBoundedCLM_zero {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (h0 : MemLp (0 : α → ℂ) ⊤ μ := memLp_top_const 0) : mulBoundedCLM μ 0 h0 = 0 := by
  ext u : 1; rw [zero_apply, Lp.ext_iff]
  filter_upwards [coeFn_mulBoundedCLM μ h0 u, Lp.coeFn_zero ℂ 2 μ] with x h1 h2
  rw [h1, h2, Pi.zero_apply, zero_mul]

@[simp, grind =]
theorem mulBoundedCLM_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (h1 : MemLp (1 : α → ℂ) ⊤ μ := memLp_top_const 1) :
    mulBoundedCLM μ 1 h1 = ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) := by
  ext u : 1; rw [ContinuousLinearMap.id_apply, Lp.ext_iff]
  filter_upwards [coeFn_mulBoundedCLM μ h1 u] with x hx; simp [hx]

theorem mulBoundedCLM_add {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {a b : α → ℂ} (ha : MemLp a ⊤ μ) (hb : MemLp b ⊤ μ) (hab : MemLp (a + b) ⊤ μ := ha.add hb) :
    mulBoundedCLM μ (a + b) hab = mulBoundedCLM μ a ha + mulBoundedCLM μ b hb := by
  ext u : 1; rw [add_apply, Lp.ext_iff]
  filter_upwards [coeFn_mulBoundedCLM μ hab u, coeFn_mulBoundedCLM μ ha u,
    coeFn_mulBoundedCLM μ hb u,
    Lp.coeFn_add (mulBoundedCLM μ a ha u) (mulBoundedCLM μ b hb u)] with x h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, Pi.add_apply, h2, h3, add_mul]

theorem mulBoundedCLM_smul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c : ℂ) {a : α → ℂ} (ha : MemLp a ⊤ μ) (hca : MemLp (c • a) ⊤ μ := ha.const_smul c) :
    mulBoundedCLM μ (c • a) hca = c • mulBoundedCLM μ a ha := by
  ext u : 1; rw [smul_apply, Lp.ext_iff]
  filter_upwards [coeFn_mulBoundedCLM μ hca u, coeFn_mulBoundedCLM μ ha u,
    Lp.coeFn_smul c (mulBoundedCLM μ a ha u)] with x h1 h2 h3
  rw [h1, h3, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, h2]; ring

theorem mulBoundedCLM_sub {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {a b : α → ℂ} (ha : MemLp a ⊤ μ) (hb : MemLp b ⊤ μ) (hab : MemLp (a - b) ⊤ μ := ha.sub hb) :
    mulBoundedCLM μ (a - b) hab = mulBoundedCLM μ a ha - mulBoundedCLM μ b hb := by
  ext u : 1; rw [sub_apply, Lp.ext_iff]
  filter_upwards [coeFn_mulBoundedCLM μ hab u, coeFn_mulBoundedCLM μ ha u,
    coeFn_mulBoundedCLM μ hb u,
    Lp.coeFn_sub (mulBoundedCLM μ a ha u) (mulBoundedCLM μ b hb u)] with x h1 h2 h3 h4
  rw [h1, h4, Pi.sub_apply, Pi.sub_apply, h2, h3, sub_mul]

/-- Integral representation of $\langle Q_a u, v \rangle$. -/
theorem bilinearPairing_mulBoundedCLM_left {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {a : α → ℂ} (ha : MemLp a ⊤ μ) (u v : Lp ℂ 2 μ) :
    bilinearPairing μ (mulBoundedCLM μ a ha u) v = ∫ x, a x * u x * v x ∂μ := by
  rw [bilinearPairing_def]
  exact integral_congr_ae (coeFn_mulBoundedCLM μ ha u |>.mono fun x hx ↦ by dsimp only; rw [hx])

/-- Symmetry of multiplication operators under the complex-bilinear pairing ($Q_a^T = Q_a$):
$\langle Q_a u, v \rangle = \langle u, Q_a v \rangle$. -/
theorem bilinearPairing_mulBoundedCLM_symm {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {a : α → ℂ} (ha : MemLp a ⊤ μ) (u v : Lp ℂ 2 μ) :
    bilinearPairing μ (mulBoundedCLM μ a ha u) v =
      bilinearPairing μ u (mulBoundedCLM μ a ha v) := by
  rw [bilinearPairing_mulBoundedCLM_left, bilinearPairing_comm,
    bilinearPairing_mulBoundedCLM_left]
  exact integral_congr_ae (.of_forall fun x ↦ by ring)

private theorem bilinearPairing_mulBoundedCLM_self_eq_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {a : α → ℂ} (ha : MemLp a ⊤ μ) (u : Lp ℂ 2 μ) :
    bilinearPairing μ u (mulBoundedCLM μ a ha u) = ∫ x, a x * u x ^ 2 ∂μ := by
  rw [← bilinearPairing_mulBoundedCLM_symm, bilinearPairing_mulBoundedCLM_left]
  exact integral_congr_ae (.of_forall fun x ↦ by ring)

/-- Unweighted radiating Helmholtz volume potential $V_1(k) \colon L^2(0, L) \to L^2(0, L)$
in $d = 1$. -/
def unweightedPotential1D (k L : ℝ) (hk : 0 < k) (hL : 0 < L) :
    Lp ℂ 2 (measure1D L) →L[ℂ] Lp ℂ 2 (measure1D L) :=
  volumePotential1D k L hk hL (fun _ ↦ (1 : ℂ)) (memLp_top_const (1 : ℂ))

/-- Unfolding identity for `unweightedPotential1D`. -/
theorem unweightedPotential1D_def (k L : ℝ) (hk : 0 < k) (hL : 0 < L) :
    unweightedPotential1D k L hk hL =
      volumePotential1D k L hk hL (fun _ ↦ (1 : ℂ)) (memLp_top_const (1 : ℂ)) := by
  rw [unweightedPotential1D]

/-- Almost-everywhere integral representation of `unweightedPotential1D`. -/
theorem coeFn_unweightedPotential1D {k L : ℝ} (hk : 0 < k) (hL : 0 < L)
    (u : Lp ℂ 2 (measure1D L)) :
    ∀ᵐ x ∂measure1D L, unweightedPotential1D k L hk hL u x =
      ∫ y, helmholtzFundSol1D k (x - y) * u y ∂measure1D L := by
  rw [unweightedPotential1D_def]
  filter_upwards [coeFn_volumePotential1D hk hL (memLp_top_const (1 : ℂ)) u] with x hx
  simpa only [one_mul] using hx

/-- Unweighted radiating Helmholtz volume potential $V_1(k) \colon L^2(B_R) \to L^2(B_R)$
in $d = 2$. -/
def unweightedPotential2D (k R : ℝ) (hk : 0 < k) (hR : 0 < R) :
    Lp ℂ 2 (measureBall 2 R) →L[ℂ] Lp ℂ 2 (measureBall 2 R) :=
  volumePotential2D k R hk hR (fun _ ↦ (1 : ℂ)) (memLp_top_const (1 : ℂ))

/-- Unfolding identity for `unweightedPotential2D`. -/
theorem unweightedPotential2D_def (k R : ℝ) (hk : 0 < k) (hR : 0 < R) :
    unweightedPotential2D k R hk hR =
      volumePotential2D k R hk hR (fun _ ↦ (1 : ℂ)) (memLp_top_const (1 : ℂ)) := by
  rw [unweightedPotential2D]

/-- Almost-everywhere integral representation of `unweightedPotential2D`. -/
theorem coeFn_unweightedPotential2D {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    (u : Lp ℂ 2 (measureBall 2 R)) :
    ∀ᵐ x ∂measureBall 2 R, unweightedPotential2D k R hk hR u x =
      ∫ y, helmholtzFundSol2D k (x - y) * u y ∂measureBall 2 R := by
  rw [unweightedPotential2D_def]
  filter_upwards [coeFn_volumePotential2D hk hR (memLp_top_const (1 : ℂ)) u] with x hx
  simpa only [one_mul] using hx

/-- Unweighted radiating Helmholtz volume potential $V_1(k) \colon L^2(B_R) \to L^2(B_R)$
in $d = 3$. -/
def unweightedPotential3D (k R : ℝ) (hk : 0 < k) (hR : 0 < R) :
    Lp ℂ 2 (measureBall 3 R) →L[ℂ] Lp ℂ 2 (measureBall 3 R) :=
  volumePotential3D k R hk hR (fun _ ↦ (1 : ℂ)) (memLp_top_const (1 : ℂ))

/-- Unfolding identity for `unweightedPotential3D`. -/
theorem unweightedPotential3D_def (k R : ℝ) (hk : 0 < k) (hR : 0 < R) :
    unweightedPotential3D k R hk hR =
      volumePotential3D k R hk hR (fun _ ↦ (1 : ℂ)) (memLp_top_const (1 : ℂ)) := by
  rw [unweightedPotential3D]

/-- Almost-everywhere integral representation of `unweightedPotential3D`. -/
theorem coeFn_unweightedPotential3D {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    (u : Lp ℂ 2 (measureBall 3 R)) :
    ∀ᵐ x ∂measureBall 3 R, unweightedPotential3D k R hk hR u x =
      ∫ y, helmholtzFundSol3D k (x - y) * u y ∂measureBall 3 R := by
  rw [unweightedPotential3D_def]
  filter_upwards [coeFn_volumePotential3D hk hR (memLp_top_const (1 : ℂ)) u] with x hx
  simpa only [one_mul] using hx

/-- Factorization $V_a(k) = V_1(k) \circ Q_a$ in $d = 1$. -/
theorem volumePotential1D_eq_comp_mulBoundedCLM {k L : ℝ} (hk : 0 < k) (hL : 0 < L)
    {a : ℝ → ℂ} (ha : MemLp a ⊤ (measure1D L)) :
    volumePotential1D k L hk hL a ha =
      (unweightedPotential1D k L hk hL).comp (mulBoundedCLM (measure1D L) a ha) := by
  ext u : 1; rw [ContinuousLinearMap.comp_apply, Lp.ext_iff]
  filter_upwards [coeFn_volumePotential1D hk hL ha u,
    coeFn_unweightedPotential1D hk hL (mulBoundedCLM (measure1D L) a ha u)] with x h1 h2
  rw [h1, h2]
  exact integral_congr_ae ((coeFn_mulBoundedCLM (measure1D L) ha u).mono fun y hy ↦ by
    dsimp only; rw [hy])

/-- Factorization $V_a(k) = V_1(k) \circ Q_a$ in $d = 2$. -/
theorem volumePotential2D_eq_comp_mulBoundedCLM {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {a : EuclideanSpace ℝ (Fin 2) → ℂ} (ha : MemLp a ⊤ (measureBall 2 R)) :
    volumePotential2D k R hk hR a ha =
      (unweightedPotential2D k R hk hR).comp (mulBoundedCLM (measureBall 2 R) a ha) := by
  ext u : 1; rw [ContinuousLinearMap.comp_apply, Lp.ext_iff]
  filter_upwards [coeFn_volumePotential2D hk hR ha u,
    coeFn_unweightedPotential2D hk hR (mulBoundedCLM (measureBall 2 R) a ha u)] with x h1 h2
  rw [h1, h2]
  exact integral_congr_ae ((coeFn_mulBoundedCLM (measureBall 2 R) ha u).mono fun y hy ↦ by
    dsimp only; rw [hy])

/-- Factorization $V_a(k) = V_1(k) \circ Q_a$ in $d = 3$. -/
theorem volumePotential3D_eq_comp_mulBoundedCLM {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {a : EuclideanSpace ℝ (Fin 3) → ℂ} (ha : MemLp a ⊤ (measureBall 3 R)) :
    volumePotential3D k R hk hR a ha =
      (unweightedPotential3D k R hk hR).comp (mulBoundedCLM (measureBall 3 R) a ha) := by
  ext u : 1; rw [ContinuousLinearMap.comp_apply, Lp.ext_iff]
  filter_upwards [coeFn_volumePotential3D hk hR ha u,
    coeFn_unweightedPotential3D hk hR (mulBoundedCLM (measureBall 3 R) a ha u)] with x h1 h2
  rw [h1, h2]
  exact integral_congr_ae ((coeFn_mulBoundedCLM (measureBall 3 R) ha u).mono fun y hy ↦ by
    dsimp only; rw [hy])

private theorem memLp_two_prod_swap_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u v : Lp ℂ 2 μ) :
    MemLp (fun p : α × α ↦ u p.2 * v p.1) 2 (μ.prod μ) := by
  change MemLp ((fun p : α × α ↦ u p.2) * (fun p : α × α ↦ v p.1)) 2 (μ.prod μ)
  rw [memLp_two_iff_integrable_sq_norm
    ((Lp.aestronglyMeasurable u).comp_snd.mul (Lp.aestronglyMeasurable v).comp_fst)]
  have hnorm : (fun p : α × α ↦ ‖((fun q : α × α ↦ u q.2) * (fun q : α × α ↦ v q.1)) p‖ ^ 2) =
      fun p : α × α ↦ (‖v p.1‖ ^ 2) * (‖u p.2‖ ^ 2) := by
    ext p; simp [mul_pow, mul_comm]
  rw [hnorm]
  exact ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)).mul_prod
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u))

private theorem bilinearPairing_symm_kernel_of_ae_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {Φ : α × α → ℂ}
    (hΦ_symm : ∀ x y, Φ (x, y) = Φ (y, x)) (hΦ : MemLp Φ 2 (μ.prod μ))
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT : ∀ w : Lp ℂ 2 μ, ∀ᵐ x ∂μ, T w x = ∫ y, Φ (x, y) * w y ∂μ)
    (u v : Lp ℂ 2 μ) :
    bilinearPairing μ (T u) v = bilinearPairing μ u (T v) := by
  have hint_prod : Integrable (fun p : α × α ↦ Φ p * (u p.2 * v p.1)) (μ.prod μ) :=
    hΦ.integrable_mul (memLp_two_prod_swap_mul u v)
  have hleft : bilinearPairing μ (T u) v = ∫ x, ∫ y, Φ (x, y) * (u y * v x) ∂μ ∂μ := by
    rw [bilinearPairing_def]
    refine integral_congr_ae ?_
    filter_upwards [hT u] with x hx
    rw [hx, ← integral_mul_const]; exact integral_congr_ae (.of_forall fun y ↦ by ring)
  have hright : bilinearPairing μ u (T v) = ∫ y, ∫ x, Φ (x, y) * (u y * v x) ∂μ ∂μ := by
    rw [bilinearPairing_def]
    refine integral_congr_ae ?_
    filter_upwards [hT v] with y hy
    rw [hy, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hΦ_symm y x]; ring)
  rw [hleft, hright, integral_integral_swap hint_prod]

/-- Kernel symmetry of $V_1(k)$ in $d = 1$: $\langle V_1(k) u, v \rangle =
\langle u, V_1(k) v \rangle$. -/
theorem bilinearPairing_unweightedPotential1D_symm {k L : ℝ} (hk : 0 < k) (hL : 0 < L)
    (u v : Lp ℂ 2 (measure1D L)) :
    bilinearPairing (measure1D L) (unweightedPotential1D k L hk hL u) v =
      bilinearPairing (measure1D L) u (unweightedPotential1D k L hk hL v) :=
  bilinearPairing_symm_kernel_of_ae_eq (fun x y ↦ helmholtzFundSol1D_sub_comm k x y)
    (by simpa only [Pi.one_apply, mul_one] using
      memLp_helmholtzKernel1D hk hL (memLp_top_const (1 : ℂ)))
    (coeFn_unweightedPotential1D hk hL) u v

/-- Kernel symmetry of $V_1(k)$ in $d = 2$: $\langle V_1(k) u, v \rangle =
\langle u, V_1(k) v \rangle$. -/
theorem bilinearPairing_unweightedPotential2D_symm {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    (u v : Lp ℂ 2 (measureBall 2 R)) :
    bilinearPairing (measureBall 2 R) (unweightedPotential2D k R hk hR u) v =
      bilinearPairing (measureBall 2 R) u (unweightedPotential2D k R hk hR v) :=
  bilinearPairing_symm_kernel_of_ae_eq (fun x y ↦ helmholtzFundSol2D_sub_comm k x y)
    (by simpa only [Pi.one_apply, mul_one] using
      memLp_helmholtzKernel2D hk hR (memLp_top_const (1 : ℂ)))
    (coeFn_unweightedPotential2D hk hR) u v

/-- Kernel symmetry of $V_1(k)$ in $d = 3$: $\langle V_1(k) u, v \rangle =
\langle u, V_1(k) v \rangle$. -/
theorem bilinearPairing_unweightedPotential3D_symm {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    (u v : Lp ℂ 2 (measureBall 3 R)) :
    bilinearPairing (measureBall 3 R) (unweightedPotential3D k R hk hR u) v =
      bilinearPairing (measureBall 3 R) u (unweightedPotential3D k R hk hR v) :=
  bilinearPairing_symm_kernel_of_ae_eq (fun x y ↦ helmholtzFundSol3D_sub_comm k x y)
    (by simpa only [Pi.one_apply, mul_one] using
      memLp_helmholtzKernel3D hk hR (memLp_top_const (1 : ℂ)))
    (coeFn_unweightedPotential3D hk hR) u v

/-- Bilinear transpose $(k^2 V_a(k))^T = Q_a (k^2 V_1(k))$ in $d = 1$. -/
def transposePotential1D (k L : ℝ) (hk : 0 < k) (hL : 0 < L)
    (a : ℝ → ℂ) (ha : MemLp a ⊤ (measure1D L)) :
    Lp ℂ 2 (measure1D L) →L[ℂ] Lp ℂ 2 (measure1D L) :=
  (mulBoundedCLM (measure1D L) a ha).comp ((k : ℂ) ^ 2 • unweightedPotential1D k L hk hL)

/-- Unfolding identity for `transposePotential1D`. -/
theorem transposePotential1D_def (k L : ℝ) (hk : 0 < k) (hL : 0 < L)
    (a : ℝ → ℂ) (ha : MemLp a ⊤ (measure1D L)) :
    transposePotential1D k L hk hL a ha =
      (mulBoundedCLM (measure1D L) a ha).comp ((k : ℂ) ^ 2 • unweightedPotential1D k L hk hL) := by
  rw [transposePotential1D]

/-- Bilinear transpose $(k^2 V_a(k))^T = Q_a (k^2 V_1(k))$ in $d = 2$. -/
def transposePotential2D (k R : ℝ) (hk : 0 < k) (hR : 0 < R)
    (a : EuclideanSpace ℝ (Fin 2) → ℂ) (ha : MemLp a ⊤ (measureBall 2 R)) :
    Lp ℂ 2 (measureBall 2 R) →L[ℂ] Lp ℂ 2 (measureBall 2 R) :=
  (mulBoundedCLM (measureBall 2 R) a ha).comp ((k : ℂ) ^ 2 • unweightedPotential2D k R hk hR)

/-- Unfolding identity for `transposePotential2D`. -/
theorem transposePotential2D_def (k R : ℝ) (hk : 0 < k) (hR : 0 < R)
    (a : EuclideanSpace ℝ (Fin 2) → ℂ) (ha : MemLp a ⊤ (measureBall 2 R)) :
    transposePotential2D k R hk hR a ha =
      (mulBoundedCLM (measureBall 2 R) a ha).comp
        ((k : ℂ) ^ 2 • unweightedPotential2D k R hk hR) := by
  rw [transposePotential2D]

/-- Bilinear transpose $(k^2 V_a(k))^T = Q_a (k^2 V_1(k))$ in $d = 3$. -/
def transposePotential3D (k R : ℝ) (hk : 0 < k) (hR : 0 < R)
    (a : EuclideanSpace ℝ (Fin 3) → ℂ) (ha : MemLp a ⊤ (measureBall 3 R)) :
    Lp ℂ 2 (measureBall 3 R) →L[ℂ] Lp ℂ 2 (measureBall 3 R) :=
  (mulBoundedCLM (measureBall 3 R) a ha).comp ((k : ℂ) ^ 2 • unweightedPotential3D k R hk hR)

/-- Unfolding identity for `transposePotential3D`. -/
theorem transposePotential3D_def (k R : ℝ) (hk : 0 < k) (hR : 0 < R)
    (a : EuclideanSpace ℝ (Fin 3) → ℂ) (ha : MemLp a ⊤ (measureBall 3 R)) :
    transposePotential3D k R hk hR a ha =
      (mulBoundedCLM (measureBall 3 R) a ha).comp
        ((k : ℂ) ^ 2 • unweightedPotential3D k R hk hR) := by
  rw [transposePotential3D]

private theorem bilinearPairing_smul_comp_mulBoundedCLM_left {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (c : ℂ) {V₁ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hV₁ : ∀ u v, bilinearPairing μ (V₁ u) v = bilinearPairing μ u (V₁ v))
    {a : α → ℂ} (ha : MemLp a ⊤ μ) (u v : Lp ℂ 2 μ) :
    bilinearPairing μ ((c • (V₁.comp (mulBoundedCLM μ a ha))) u) v =
      bilinearPairing μ u (((mulBoundedCLM μ a ha).comp (c • V₁)) v) := by
  rw [smul_apply, bilinearPairing_smul_left, ContinuousLinearMap.comp_apply,
    hV₁, bilinearPairing_mulBoundedCLM_symm, ← bilinearPairing_smul_right,
    ContinuousLinearMap.comp_apply, smul_apply, map_smul]

private theorem comp_mulBoundedCLM_transpose_eigen {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (c : ℂ) (V₁ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    {a : α → ℂ} (ha : MemLp a ⊤ μ) {lam : ℂ} {φ : Lp ℂ 2 μ}
    (hφ : (c • (V₁.comp (mulBoundedCLM μ a ha))) φ = lam • φ) :
    ((mulBoundedCLM μ a ha).comp (c • V₁)) (mulBoundedCLM μ a ha φ) =
      lam • mulBoundedCLM μ a ha φ := by
  rw [ContinuousLinearMap.comp_apply, smul_apply, ← ContinuousLinearMap.comp_apply,
    ← smul_apply, hφ, map_smul]

/-- Exact bilinear transpose identity $\langle k^2 V_a(k) u, v \rangle =
\langle u, (k^2 V_a(k))^T v \rangle$ in $d = 1$. -/
theorem bilinearPairing_smul_volumePotential1D_left {k L : ℝ} (hk : 0 < k) (hL : 0 < L)
    {a : ℝ → ℂ} (ha : MemLp a ⊤ (measure1D L)) (u v : Lp ℂ 2 (measure1D L)) :
    bilinearPairing (measure1D L) (((k : ℂ) ^ 2 • volumePotential1D k L hk hL a ha) u) v =
      bilinearPairing (measure1D L) u (transposePotential1D k L hk hL a ha v) := by
  rw [volumePotential1D_eq_comp_mulBoundedCLM, transposePotential1D_def]
  exact bilinearPairing_smul_comp_mulBoundedCLM_left (measure1D L) ((k : ℂ) ^ 2)
    (bilinearPairing_unweightedPotential1D_symm hk hL) ha u v

/-- Exact bilinear transpose identity $\langle k^2 V_a(k) u, v \rangle =
\langle u, (k^2 V_a(k))^T v \rangle$ in $d = 2$. -/
theorem bilinearPairing_smul_volumePotential2D_left {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {a : EuclideanSpace ℝ (Fin 2) → ℂ} (ha : MemLp a ⊤ (measureBall 2 R))
    (u v : Lp ℂ 2 (measureBall 2 R)) :
    bilinearPairing (measureBall 2 R) (((k : ℂ) ^ 2 • volumePotential2D k R hk hR a ha) u) v =
      bilinearPairing (measureBall 2 R) u (transposePotential2D k R hk hR a ha v) := by
  rw [volumePotential2D_eq_comp_mulBoundedCLM, transposePotential2D_def]
  exact bilinearPairing_smul_comp_mulBoundedCLM_left (measureBall 2 R) ((k : ℂ) ^ 2)
    (bilinearPairing_unweightedPotential2D_symm hk hR) ha u v

/-- Exact bilinear transpose identity $\langle k^2 V_a(k) u, v \rangle =
\langle u, (k^2 V_a(k))^T v \rangle$ in $d = 3$. -/
theorem bilinearPairing_smul_volumePotential3D_left {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {a : EuclideanSpace ℝ (Fin 3) → ℂ} (ha : MemLp a ⊤ (measureBall 3 R))
    (u v : Lp ℂ 2 (measureBall 3 R)) :
    bilinearPairing (measureBall 3 R) (((k : ℂ) ^ 2 • volumePotential3D k R hk hR a ha) u) v =
      bilinearPairing (measureBall 3 R) u (transposePotential3D k R hk hR a ha v) := by
  rw [volumePotential3D_eq_comp_mulBoundedCLM, transposePotential3D_def]
  exact bilinearPairing_smul_comp_mulBoundedCLM_left (measureBall 3 R) ((k : ℂ) ^ 2)
    (bilinearPairing_unweightedPotential3D_symm hk hR) ha u v

/-- Transpose eigenpair theorem in $d = 1$: if $k^2 V_a(k) \varphi = \lambda \varphi$, then
$(k^2 V_a(k))^T (a \varphi) = \lambda (a \varphi)$. -/
theorem transposePotential1D_mulBoundedCLM_eigen {k L : ℝ} (hk : 0 < k) (hL : 0 < L)
    {a : ℝ → ℂ} (ha : MemLp a ⊤ (measure1D L)) {lam : ℂ} {φ : Lp ℂ 2 (measure1D L)}
    (hφ : ((k : ℂ) ^ 2 • volumePotential1D k L hk hL a ha) φ = lam • φ) :
    transposePotential1D k L hk hL a ha (mulBoundedCLM (measure1D L) a ha φ) =
      lam • mulBoundedCLM (measure1D L) a ha φ := by
  rw [volumePotential1D_eq_comp_mulBoundedCLM] at hφ; rw [transposePotential1D_def]
  exact comp_mulBoundedCLM_transpose_eigen (measure1D L) ((k : ℂ) ^ 2)
    (unweightedPotential1D k L hk hL) ha hφ

/-- Transpose eigenpair theorem in $d = 2$: if $k^2 V_a(k) \varphi = \lambda \varphi$, then
$(k^2 V_a(k))^T (a \varphi) = \lambda (a \varphi)$. -/
theorem transposePotential2D_mulBoundedCLM_eigen {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {a : EuclideanSpace ℝ (Fin 2) → ℂ} (ha : MemLp a ⊤ (measureBall 2 R))
    {lam : ℂ} {φ : Lp ℂ 2 (measureBall 2 R)}
    (hφ : ((k : ℂ) ^ 2 • volumePotential2D k R hk hR a ha) φ = lam • φ) :
    transposePotential2D k R hk hR a ha (mulBoundedCLM (measureBall 2 R) a ha φ) =
      lam • mulBoundedCLM (measureBall 2 R) a ha φ := by
  rw [volumePotential2D_eq_comp_mulBoundedCLM] at hφ; rw [transposePotential2D_def]
  exact comp_mulBoundedCLM_transpose_eigen (measureBall 2 R) ((k : ℂ) ^ 2)
    (unweightedPotential2D k R hk hR) ha hφ

/-- Transpose eigenpair theorem in $d = 3$: if $k^2 V_a(k) \varphi = \lambda \varphi$, then
$(k^2 V_a(k))^T (a \varphi) = \lambda (a \varphi)$. -/
theorem transposePotential3D_mulBoundedCLM_eigen {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {a : EuclideanSpace ℝ (Fin 3) → ℂ} (ha : MemLp a ⊤ (measureBall 3 R))
    {lam : ℂ} {φ : Lp ℂ 2 (measureBall 3 R)}
    (hφ : ((k : ℂ) ^ 2 • volumePotential3D k R hk hR a ha) φ = lam • φ) :
    transposePotential3D k R hk hR a ha (mulBoundedCLM (measureBall 3 R) a ha φ) =
      lam • mulBoundedCLM (measureBall 3 R) a ha φ := by
  rw [volumePotential3D_eq_comp_mulBoundedCLM] at hφ; rw [transposePotential3D_def]
  exact comp_mulBoundedCLM_transpose_eigen (measureBall 3 R) ((k : ℂ) ^ 2)
    (unweightedPotential3D k R hk hR) ha hφ

/-! ### Section 3: Affine Homotopy and Exact Spectral Evolution ODE (Eq. (7)) -/

/-- One-dimensional affine contrast homotopy $q_t(x) = (1 - t) q_0 + t q_{\mathrm{rad}}(x)$. -/
def homotopyProfile1D (q₀ : ℝ) (qRad : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (1 - t) * q₀ + t * qRad x

/-- Unfolding identity for `homotopyProfile1D`. -/
theorem homotopyProfile1D_def (q₀ : ℝ) (qRad : ℝ → ℝ) (t x : ℝ) :
    homotopyProfile1D q₀ qRad t x = (1 - t) * q₀ + t * qRad x := by rw [homotopyProfile1D]

@[simp, grind =]
theorem homotopyProfile1D_apply (q₀ : ℝ) (qRad : ℝ → ℝ) (t x : ℝ) :
    homotopyProfile1D q₀ qRad t x = (1 - t) * q₀ + t * qRad x := by rw [homotopyProfile1D_def]

/-- Radial affine contrast homotopy $q_t(x) = (1 - t) q_0 + t q_{\mathrm{rad}}(\|x\|)$ on
$\mathbb{R}^d$. -/
def homotopyProfileRadial (q₀ : ℝ) (qRad : ℝ → ℝ) (t : ℝ) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 - t) * q₀ + t * qRad ‖x‖

/-- Unfolding identity for `homotopyProfileRadial`. -/
theorem homotopyProfileRadial_def (q₀ : ℝ) (qRad : ℝ → ℝ) (t : ℝ) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) :
    homotopyProfileRadial q₀ qRad t x = (1 - t) * q₀ + t * qRad ‖x‖ := by
  rw [homotopyProfileRadial]

@[simp, grind =]
theorem homotopyProfileRadial_apply (q₀ : ℝ) (qRad : ℝ → ℝ) (t : ℝ) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) :
    homotopyProfileRadial q₀ qRad t x = (1 - t) * q₀ + t * qRad ‖x‖ := by
  rw [homotopyProfileRadial_def]

private theorem homotopyProfile1D_complex_eq (q₀ : ℝ) (qRad : ℝ → ℝ) (t : ℝ) :
    (fun x : ℝ ↦ (homotopyProfile1D q₀ qRad t x : ℂ)) =
      (fun _ : ℝ ↦ (q₀ : ℂ)) + (t : ℂ) • (fun x : ℝ ↦ ((qRad x - q₀ : ℝ) : ℂ)) := by
  ext x
  simp only [homotopyProfile1D_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast; ring

private theorem homotopyProfileRadial_complex_eq (q₀ : ℝ) (qRad : ℝ → ℝ) (t : ℝ) {d : ℕ} :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ (homotopyProfileRadial q₀ qRad t x : ℂ)) =
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ (q₀ : ℂ)) +
        (t : ℂ) • (fun x : EuclideanSpace ℝ (Fin d) ↦ ((qRad ‖x‖ - q₀ : ℝ) : ℂ)) := by
  ext x
  simp only [homotopyProfileRadial_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast; ring

private theorem memLp_ofReal_complex {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f ⊤ μ) : MemLp (fun x ↦ (f x : ℂ)) ⊤ μ :=
  hf.ofReal

/-- Affine operator homotopy in $d = 1$ (line 161 of `main.tex`):
$V_{q_t}(k) = V_{q_0}(k) + t V_{q_{\mathrm{rad}} - q_0}(k)$. -/
theorem volumePotential1D_homotopy_affine {k L q₀ t : ℝ} (hk : 0 < k) (hL : 0 < L)
    {qRad : ℝ → ℝ} (hqRad : MemLp qRad ⊤ (measure1D L))
    (hqt : MemLp (fun x ↦ (homotopyProfile1D q₀ qRad t x : ℂ)) ⊤ (measure1D L)) :
    volumePotential1D k L hk hL (fun x ↦ (homotopyProfile1D q₀ qRad t x : ℂ)) hqt =
      volumePotential1D k L hk hL (fun _ ↦ (q₀ : ℂ)) (memLp_top_const (q₀ : ℂ)) +
        (t : ℂ) • volumePotential1D k L hk hL
          (fun x ↦ ((qRad x - q₀ : ℝ) : ℂ))
          (hqRad.sub (memLp_top_const q₀)).ofReal := by
  have hdiff : MemLp (fun x ↦ ((qRad x - q₀ : ℝ) : ℂ)) ⊤ (measure1D L) :=
    memLp_ofReal_complex (hqRad.sub (memLp_top_const q₀))
  have hq₀ := memLp_top_const (α := ℝ) (μ := measure1D L) (q₀ : ℂ)
  have hsmul := hdiff.const_smul (t : ℂ)
  have heq := homotopyProfile1D_complex_eq q₀ qRad t
  generalize ha : (fun x ↦ (homotopyProfile1D q₀ qRad t x : ℂ)) = a at heq hqt ⊢
  subst heq
  rw [volumePotential1D_add hk hL hq₀ hsmul hqt, volumePotential1D_smul hk hL (t : ℂ) hdiff hsmul]

/-- Affine operator homotopy in $d = 2$ (line 161 of `main.tex`):
$V_{q_t}(k) = V_{q_0}(k) + t V_{q_{\mathrm{rad}} - q_0}(k)$. -/
theorem volumePotential2D_homotopy_affine {k R q₀ t : ℝ} (hk : 0 < k) (hR : 0 < R)
    {qRad : ℝ → ℝ}
    (hqRad : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ qRad ‖x‖) ⊤ (measureBall 2 R))
    (hqt : MemLp (fun x ↦ (homotopyProfileRadial q₀ qRad t x : ℂ)) ⊤ (measureBall 2 R)) :
    volumePotential2D k R hk hR (fun x ↦ (homotopyProfileRadial q₀ qRad t x : ℂ)) hqt =
      volumePotential2D k R hk hR (fun _ ↦ (q₀ : ℂ)) (memLp_top_const (q₀ : ℂ)) +
        (t : ℂ) • volumePotential2D k R hk hR
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((qRad ‖x‖ - q₀ : ℝ) : ℂ))
          (hqRad.sub (memLp_top_const q₀)).ofReal := by
  have hdiff : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((qRad ‖x‖ - q₀ : ℝ) : ℂ)) ⊤
      (measureBall 2 R) := memLp_ofReal_complex (hqRad.sub (memLp_top_const q₀))
  have hq₀ := memLp_top_const (α := EuclideanSpace ℝ (Fin 2)) (μ := measureBall 2 R) (q₀ : ℂ)
  have hsmul := hdiff.const_smul (t : ℂ)
  have heq := homotopyProfileRadial_complex_eq (d := 2) q₀ qRad t
  generalize ha : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (homotopyProfileRadial q₀ qRad t x : ℂ)) =
    a at heq hqt ⊢
  subst heq
  rw [volumePotential2D_add hk hR hq₀ hsmul hqt, volumePotential2D_smul hk hR (t : ℂ) hdiff hsmul]

/-- Affine operator homotopy in $d = 3$ (line 161 of `main.tex`):
$V_{q_t}(k) = V_{q_0}(k) + t V_{q_{\mathrm{rad}} - q_0}(k)$. -/
theorem volumePotential3D_homotopy_affine {k R q₀ t : ℝ} (hk : 0 < k) (hR : 0 < R)
    {qRad : ℝ → ℝ}
    (hqRad : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ qRad ‖x‖) ⊤ (measureBall 3 R))
    (hqt : MemLp (fun x ↦ (homotopyProfileRadial q₀ qRad t x : ℂ)) ⊤ (measureBall 3 R)) :
    volumePotential3D k R hk hR (fun x ↦ (homotopyProfileRadial q₀ qRad t x : ℂ)) hqt =
      volumePotential3D k R hk hR (fun _ ↦ (q₀ : ℂ)) (memLp_top_const (q₀ : ℂ)) +
        (t : ℂ) • volumePotential3D k R hk hR
          (fun x : EuclideanSpace ℝ (Fin 3) ↦ ((qRad ‖x‖ - q₀ : ℝ) : ℂ))
          (hqRad.sub (memLp_top_const q₀)).ofReal := by
  have hdiff : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ ((qRad ‖x‖ - q₀ : ℝ) : ℂ)) ⊤
      (measureBall 3 R) := memLp_ofReal_complex (hqRad.sub (memLp_top_const q₀))
  have hq₀ := memLp_top_const (α := EuclideanSpace ℝ (Fin 3)) (μ := measureBall 3 R) (q₀ : ℂ)
  have hsmul := hdiff.const_smul (t : ℂ)
  have heq := homotopyProfileRadial_complex_eq (d := 3) q₀ qRad t
  generalize ha : (fun x : EuclideanSpace ℝ (Fin 3) ↦ (homotopyProfileRadial q₀ qRad t x : ℂ)) =
    a at heq hqt ⊢
  subst heq
  rw [volumePotential3D_add hk hR hq₀ hsmul hqt, volumePotential3D_smul hk hR (t : ℂ) hdiff hsmul]

private theorem hasDerivAt_affine_clm_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (A₀ A₁ : E →L[ℂ] E) {φ : ℝ → E} {t : ℝ}
    (hφ : HasDerivAt φ (deriv φ t) t) :
    HasDerivAt (fun s : ℝ ↦ (A₀ + (s : ℂ) • A₁) (φ s))
      (A₁ (φ t) + (A₀ + (t : ℂ) • A₁) (deriv φ t)) t := by
  have h0 : HasDerivAt (fun s : ℝ ↦ A₀ (φ s)) (A₀ (deriv φ t)) t := by
    change HasDerivAt ((A₀.restrictScalars ℝ) ∘ φ) ((A₀.restrictScalars ℝ) (deriv φ t)) t
    exact (A₀.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hφ
  have h1 : HasDerivAt (fun s : ℝ ↦ A₁ (φ s)) (A₁ (deriv φ t)) t := by
    change HasDerivAt ((A₁.restrictScalars ℝ) ∘ φ) ((A₁.restrictScalars ℝ) (deriv φ t)) t
    exact (A₁.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hφ
  have h2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) • A₁ (φ s))
      ((1 : ℂ) • A₁ (φ t) + (t : ℂ) • A₁ (deriv φ t)) t := by
    refine ((Complex.ofRealCLM.hasDerivAt (x := t)).smul h1).congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul]; abel
  have hsum : (fun s : ℝ ↦ (A₀ + (s : ℂ) • A₁) (φ s)) =
      fun s : ℝ ↦ A₀ (φ s) + (s : ℂ) • A₁ (φ s) := by ext s; simp [add_apply, smul_apply]
  rw [hsum]; refine (h0.add h2).congr_deriv ?_; simp only [add_apply, smul_apply, one_smul]; abel

private theorem deriv_eigen_variation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (A₀ A₁ : E →L[ℂ] E) {lam : ℝ → ℂ} {φ : ℝ → E} {t : ℝ}
    (hlam : DifferentiableAt ℝ lam t) (hφ : DifferentiableAt ℝ φ t)
    (heig : ∀ᶠ (s : ℝ) in 𝓝 t, (A₀ + (s : ℂ) • A₁) (φ s) = lam s • φ s) :
    (A₀ + (t : ℂ) • A₁) (deriv φ t) + A₁ (φ t) =
      lam t • deriv φ t + deriv lam t • φ t := by
  have h1 := hasDerivAt_affine_clm_apply A₀ A₁ hφ.hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ ↦ lam s • φ s)
      (lam t • deriv φ t + deriv lam t • φ t) t := hlam.hasDerivAt.smul hφ.hasDerivAt
  have heq : deriv (fun s : ℝ ↦ (A₀ + (s : ℂ) • A₁) (φ s)) t =
      deriv (fun s : ℝ ↦ lam s • φ s) t := Filter.EventuallyEq.deriv_eq heig
  rw [h1.deriv, h2.deriv] at heq
  calc (A₀ + (t : ℂ) • A₁) (deriv φ t) + A₁ (φ t)
      = A₁ (φ t) + (A₀ + (t : ℂ) • A₁) (deriv φ t) := add_comm _ _
    _ = lam t • deriv φ t + deriv lam t • φ t := heq

private theorem spectral_evolution_pairing_general {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (c : ℂ) (V₁ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hV₁ : ∀ u v, bilinearPairing μ (V₁ u) v = bilinearPairing μ u (V₁ v))
    {a₀ δ : α → ℂ} (ha₀ : MemLp a₀ ⊤ μ) (hδ : MemLp δ ⊤ μ) {t : ℝ}
    {lam : ℝ → ℂ} {φ : ℝ → Lp ℂ 2 μ}
    (hlam : DifferentiableAt ℝ lam t) (hφ : DifferentiableAt ℝ φ t)
    (heig : ∀ᶠ (s : ℝ) in 𝓝 t, ∀ hqs : MemLp (a₀ + (s : ℂ) • δ) ⊤ μ,
      (c • (V₁.comp (mulBoundedCLM μ (a₀ + (s : ℂ) • δ) hqs))) (φ s) = lam s • φ s)
    (hqt : MemLp (a₀ + (t : ℂ) • δ) ⊤ μ) :
    deriv lam t * bilinearPairing μ (φ t) (mulBoundedCLM μ (a₀ + (t : ℂ) • δ) hqt (φ t)) =
      lam t * bilinearPairing μ (φ t) (mulBoundedCLM μ δ hδ (φ t)) := by
  let A₀ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := c • (V₁.comp (mulBoundedCLM μ a₀ ha₀))
  let A₁ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := c • (V₁.comp (mulBoundedCLM μ δ hδ))
  have hAt : ∀ (s : ℝ) (hqs : MemLp (a₀ + (s : ℂ) • δ) ⊤ μ),
      c • (V₁.comp (mulBoundedCLM μ (a₀ + (s : ℂ) • δ) hqs)) = A₀ + (s : ℂ) • A₁ := by
    intro s hqs
    rw [mulBoundedCLM_add μ ha₀ (hδ.const_smul (s : ℂ)) hqs,
      mulBoundedCLM_smul μ (s : ℂ) hδ (hδ.const_smul (s : ℂ)),
      ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, smul_add, smul_comm]
  have heig_aff : ∀ᶠ (s : ℝ) in 𝓝 t, (A₀ + (s : ℂ) • A₁) (φ s) = lam s • φ s := by
    filter_upwards [heig] with s hs
    have hqs := ha₀.add (hδ.const_smul (s : ℂ))
    rw [← hAt s hqs]; exact hs hqs
  have hvar := deriv_eigen_variation A₀ A₁ hlam hφ heig_aff
  rw [← hAt t hqt] at hvar
  let w : Lp ℂ 2 μ := mulBoundedCLM μ (a₀ + (t : ℂ) • δ) hqt (φ t)
  have hpair := congrArg (fun u ↦ bilinearPairing μ u w) hvar
  rw [bilinearPairing_add_left, bilinearPairing_add_left, bilinearPairing_smul_left,
    bilinearPairing_smul_left] at hpair
  have heig_t : (c • (V₁.comp (mulBoundedCLM μ (a₀ + (t : ℂ) • δ) hqt))) (φ t) = lam t • φ t := by
    have h0 := heig_aff.self_of_nhds; rwa [← hAt t hqt] at h0
  have hcancel : bilinearPairing μ ((c • (V₁.comp (mulBoundedCLM μ (a₀ + (t : ℂ) • δ) hqt)))
      (deriv φ t)) w - lam t * bilinearPairing μ (deriv φ t) w = 0 := by
    rw [bilinearPairing_smul_comp_mulBoundedCLM_left μ c hV₁ hqt,
      comp_mulBoundedCLM_transpose_eigen μ c V₁ hqt heig_t, bilinearPairing_smul_right, sub_self]
  have hA1_pair : bilinearPairing μ (A₁ (φ t)) w =
      lam t * bilinearPairing μ (φ t) (mulBoundedCLM μ δ hδ (φ t)) := by
    dsimp only [A₁, w]
    rw [smul_apply, bilinearPairing_smul_left, ContinuousLinearMap.comp_apply,
      hV₁, bilinearPairing_mulBoundedCLM_symm,
      ← ContinuousLinearMap.comp_apply (g := V₁) (f := mulBoundedCLM μ (a₀ + (t : ℂ) • δ) hqt),
      ← bilinearPairing_smul_right (c := c), ← map_smul (mulBoundedCLM μ δ hδ) c,
      ← smul_apply, heig_t, map_smul, bilinearPairing_smul_right]
  rw [hA1_pair] at hpair
  have hdiff_eq : bilinearPairing μ ((c • (V₁.comp (mulBoundedCLM μ (a₀ + (t : ℂ) • δ) hqt)))
      (deriv φ t)) w + lam t * bilinearPairing μ (φ t) (mulBoundedCLM μ δ hδ (φ t)) -
      (lam t * bilinearPairing μ (deriv φ t) w +
        deriv lam t * bilinearPairing μ (φ t) w) = 0 := sub_eq_zero.mpr hpair
  linear_combination hcancel - hdiff_eq

/-- Exact spectral evolution pairing identity along the 1D affine homotopy
$q_t = (1 - t) q_0 + t q_{\mathrm{rad}}$ (line 181 of `main.tex`):
$\lambda'(t) \langle \varphi_t, q_t \varphi_t \rangle =
\lambda(t) \langle \varphi_t, (q_{\mathrm{rad}} - q_0) \varphi_t \rangle$. -/
theorem spectral_evolution_pairing_1D {k L q₀ t : ℝ} (hk : 0 < k) (hL : 0 < L)
    {qRad : ℝ → ℝ} (hqRad : MemLp qRad ⊤ (measure1D L))
    {lam : ℝ → ℂ} {φ : ℝ → Lp ℂ 2 (measure1D L)}
    (hlam : DifferentiableAt ℝ lam t) (hφ : DifferentiableAt ℝ φ t)
    (heig : ∀ᶠ (s : ℝ) in 𝓝 t,
      ∀ hqs : MemLp (fun x ↦ (homotopyProfile1D q₀ qRad s x : ℂ)) ⊤ (measure1D L),
        ((k : ℂ) ^ 2 • volumePotential1D k L hk hL
          (fun x ↦ (homotopyProfile1D q₀ qRad s x : ℂ)) hqs) (φ s) = lam s • φ s) :
    deriv lam t * (∫ x, (homotopyProfile1D q₀ qRad t x : ℂ) * φ t x ^ 2 ∂measure1D L) =
      lam t * (∫ x, ((qRad x - q₀ : ℝ) : ℂ) * φ t x ^ 2 ∂measure1D L) := by
  have hdiff : MemLp (fun x ↦ ((qRad x - q₀ : ℝ) : ℂ)) ⊤ (measure1D L) :=
    memLp_ofReal_complex (hqRad.sub (memLp_top_const q₀))
  have heig' : ∀ᶠ (s : ℝ) in 𝓝 t,
      ∀ hqs : MemLp ((fun _ : ℝ ↦ (q₀ : ℂ)) +
          (s : ℂ) • (fun x : ℝ ↦ ((qRad x - q₀ : ℝ) : ℂ))) ⊤ (measure1D L),
        ((k : ℂ) ^ 2 • ((unweightedPotential1D k L hk hL).comp (mulBoundedCLM (measure1D L)
          ((fun _ : ℝ ↦ (q₀ : ℂ)) + (s : ℂ) • (fun x : ℝ ↦ ((qRad x - q₀ : ℝ) : ℂ))) hqs)))
          (φ s) = lam s • φ s := by
    filter_upwards [heig] with s hs
    rw [← homotopyProfile1D_complex_eq]
    intro hqs
    rw [← volumePotential1D_eq_comp_mulBoundedCLM]
    exact hs hqs
  have hqt' : MemLp ((fun _ : ℝ ↦ (q₀ : ℂ)) +
      (t : ℂ) • (fun x : ℝ ↦ ((qRad x - q₀ : ℝ) : ℂ))) ⊤ (measure1D L) :=
    (memLp_top_const (q₀ : ℂ)).add (hdiff.const_smul (t : ℂ))
  have hres := spectral_evolution_pairing_general (measure1D L) ((k : ℂ) ^ 2)
    (unweightedPotential1D k L hk hL) (bilinearPairing_unweightedPotential1D_symm hk hL)
    (memLp_top_const (q₀ : ℂ)) hdiff hlam hφ heig' hqt'
  rw [bilinearPairing_mulBoundedCLM_self_eq_integral,
    bilinearPairing_mulBoundedCLM_self_eq_integral] at hres
  rw [← homotopyProfile1D_complex_eq] at hres
  exact hres

/-- Exact spectral evolution pairing identity along the 2D radial affine homotopy
$q_t = (1 - t) q_0 + t q_{\mathrm{rad}}(\|x\|)$ (line 181 of `main.tex`). -/
theorem spectral_evolution_pairing_2D {k R q₀ t : ℝ} (hk : 0 < k) (hR : 0 < R)
    {qRad : ℝ → ℝ} (hqRad : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ qRad ‖x‖) ⊤ (measureBall 2 R))
    {lam : ℝ → ℂ} {φ : ℝ → Lp ℂ 2 (measureBall 2 R)}
    (hlam : DifferentiableAt ℝ lam t) (hφ : DifferentiableAt ℝ φ t)
    (heig : ∀ᶠ (s : ℝ) in 𝓝 t,
      ∀ hqs : MemLp (fun x ↦ (homotopyProfileRadial q₀ qRad s x : ℂ)) ⊤ (measureBall 2 R),
        ((k : ℂ) ^ 2 • volumePotential2D k R hk hR
          (fun x ↦ (homotopyProfileRadial q₀ qRad s x : ℂ)) hqs) (φ s) = lam s • φ s) :
    deriv lam t * (∫ x, (homotopyProfileRadial q₀ qRad t x : ℂ) * φ t x ^ 2 ∂measureBall 2 R) =
      lam t * (∫ x, ((qRad ‖x‖ - q₀ : ℝ) : ℂ) * φ t x ^ 2 ∂measureBall 2 R) := by
  have hdiff : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((qRad ‖x‖ - q₀ : ℝ) : ℂ)) ⊤
      (measureBall 2 R) := memLp_ofReal_complex (hqRad.sub (memLp_top_const q₀))
  have heig' : ∀ᶠ (s : ℝ) in 𝓝 t,
      ∀ hqs : MemLp ((fun _ : EuclideanSpace ℝ (Fin 2) ↦ (q₀ : ℂ)) +
          (s : ℂ) • (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((qRad ‖x‖ - q₀ : ℝ) : ℂ))) ⊤
          (measureBall 2 R),
        ((k : ℂ) ^ 2 • ((unweightedPotential2D k R hk hR).comp (mulBoundedCLM (measureBall 2 R)
          ((fun _ : EuclideanSpace ℝ (Fin 2) ↦ (q₀ : ℂ)) +
            (s : ℂ) • (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((qRad ‖x‖ - q₀ : ℝ) : ℂ))) hqs)))
          (φ s) = lam s • φ s := by
    filter_upwards [heig] with s hs
    rw [← homotopyProfileRadial_complex_eq]
    intro hqs
    rw [← volumePotential2D_eq_comp_mulBoundedCLM]
    exact hs hqs
  have hqt' : MemLp ((fun _ : EuclideanSpace ℝ (Fin 2) ↦ (q₀ : ℂ)) +
      (t : ℂ) • (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((qRad ‖x‖ - q₀ : ℝ) : ℂ))) ⊤
      (measureBall 2 R) :=
    (memLp_top_const (q₀ : ℂ)).add (hdiff.const_smul (t : ℂ))
  have hres := spectral_evolution_pairing_general (measureBall 2 R) ((k : ℂ) ^ 2)
    (unweightedPotential2D k R hk hR) (bilinearPairing_unweightedPotential2D_symm hk hR)
    (memLp_top_const (q₀ : ℂ)) hdiff hlam hφ heig' hqt'
  rw [bilinearPairing_mulBoundedCLM_self_eq_integral,
    bilinearPairing_mulBoundedCLM_self_eq_integral] at hres
  rw [← homotopyProfileRadial_complex_eq] at hres
  exact hres

/-- Exact spectral evolution pairing identity along the 3D radial affine homotopy
$q_t = (1 - t) q_0 + t q_{\mathrm{rad}}(\|x\|)$ (line 181 of `main.tex`). -/
theorem spectral_evolution_pairing_3D {k R q₀ t : ℝ} (hk : 0 < k) (hR : 0 < R)
    {qRad : ℝ → ℝ} (hqRad : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ qRad ‖x‖) ⊤ (measureBall 3 R))
    {lam : ℝ → ℂ} {φ : ℝ → Lp ℂ 2 (measureBall 3 R)}
    (hlam : DifferentiableAt ℝ lam t) (hφ : DifferentiableAt ℝ φ t)
    (heig : ∀ᶠ (s : ℝ) in 𝓝 t,
      ∀ hqs : MemLp (fun x ↦ (homotopyProfileRadial q₀ qRad s x : ℂ)) ⊤ (measureBall 3 R),
        ((k : ℂ) ^ 2 • volumePotential3D k R hk hR
          (fun x ↦ (homotopyProfileRadial q₀ qRad s x : ℂ)) hqs) (φ s) = lam s • φ s) :
    deriv lam t * (∫ x, (homotopyProfileRadial q₀ qRad t x : ℂ) * φ t x ^ 2 ∂measureBall 3 R) =
      lam t * (∫ x, ((qRad ‖x‖ - q₀ : ℝ) : ℂ) * φ t x ^ 2 ∂measureBall 3 R) := by
  have hdiff : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ ((qRad ‖x‖ - q₀ : ℝ) : ℂ)) ⊤
      (measureBall 3 R) := memLp_ofReal_complex (hqRad.sub (memLp_top_const q₀))
  have heig' : ∀ᶠ (s : ℝ) in 𝓝 t,
      ∀ hqs : MemLp ((fun _ : EuclideanSpace ℝ (Fin 3) ↦ (q₀ : ℂ)) +
          (s : ℂ) • (fun x : EuclideanSpace ℝ (Fin 3) ↦ ((qRad ‖x‖ - q₀ : ℝ) : ℂ))) ⊤
          (measureBall 3 R),
        ((k : ℂ) ^ 2 • ((unweightedPotential3D k R hk hR).comp (mulBoundedCLM (measureBall 3 R)
          ((fun _ : EuclideanSpace ℝ (Fin 3) ↦ (q₀ : ℂ)) +
            (s : ℂ) • (fun x : EuclideanSpace ℝ (Fin 3) ↦ ((qRad ‖x‖ - q₀ : ℝ) : ℂ))) hqs)))
          (φ s) = lam s • φ s := by
    filter_upwards [heig] with s hs
    rw [← homotopyProfileRadial_complex_eq]
    intro hqs
    rw [← volumePotential3D_eq_comp_mulBoundedCLM]
    exact hs hqs
  have hqt' : MemLp ((fun _ : EuclideanSpace ℝ (Fin 3) ↦ (q₀ : ℂ)) +
      (t : ℂ) • (fun x : EuclideanSpace ℝ (Fin 3) ↦ ((qRad ‖x‖ - q₀ : ℝ) : ℂ))) ⊤
      (measureBall 3 R) :=
    (memLp_top_const (q₀ : ℂ)).add (hdiff.const_smul (t : ℂ))
  have hres := spectral_evolution_pairing_general (measureBall 3 R) ((k : ℂ) ^ 2)
    (unweightedPotential3D k R hk hR) (bilinearPairing_unweightedPotential3D_symm hk hR)
    (memLp_top_const (q₀ : ℂ)) hdiff hlam hφ heig' hqt'
  rw [bilinearPairing_mulBoundedCLM_self_eq_integral,
    bilinearPairing_mulBoundedCLM_self_eq_integral] at hres
  rw [← homotopyProfileRadial_complex_eq] at hres
  exact hres

/-- Exact logarithmic spectral evolution ODE Eq. (7) in $d = 1$ (line 189 of
`main.tex`):
$\lambda'(t) / \lambda(t) =
(\int_0^L (q_{\mathrm{rad}}(x) - q_0) \varphi_t(x)^2\,dx) /
(\int_0^L q_t(x) \varphi_t(x)^2\,dx)$. -/
theorem spectral_evolution_ode_1D {k L q₀ t : ℝ} (hk : 0 < k) (hL : 0 < L)
    {qRad : ℝ → ℝ} (hqRad : MemLp qRad ⊤ (measure1D L))
    {lam : ℝ → ℂ} {φ : ℝ → Lp ℂ 2 (measure1D L)}
    (hlam : DifferentiableAt ℝ lam t) (hφ : DifferentiableAt ℝ φ t)
    (heig : ∀ᶠ (s : ℝ) in 𝓝 t,
      ∀ hqs : MemLp (fun x ↦ (homotopyProfile1D q₀ qRad s x : ℂ)) ⊤ (measure1D L),
        ((k : ℂ) ^ 2 • volumePotential1D k L hk hL
          (fun x ↦ (homotopyProfile1D q₀ qRad s x : ℂ)) hqs) (φ s) = lam s • φ s)
    (hlam_ne : lam t ≠ 0)
    (hden_ne : (∫ x, (homotopyProfile1D q₀ qRad t x : ℂ) * φ t x ^ 2 ∂measure1D L) ≠ 0) :
    deriv lam t / lam t =
      (∫ x, ((qRad x - q₀ : ℝ) : ℂ) * φ t x ^ 2 ∂measure1D L) /
        (∫ x, (homotopyProfile1D q₀ qRad t x : ℂ) * φ t x ^ 2 ∂measure1D L) := by
  have hp := spectral_evolution_pairing_1D hk hL hqRad hlam hφ heig
  rw [div_eq_div_iff hlam_ne hden_ne]; linear_combination hp

/-- Exact logarithmic spectral evolution ODE Eq. (7) in $d = 2$ (line 189 of
`main.tex`). -/
theorem spectral_evolution_ode_2D {k R q₀ t : ℝ} (hk : 0 < k) (hR : 0 < R)
    {qRad : ℝ → ℝ} (hqRad : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ qRad ‖x‖) ⊤ (measureBall 2 R))
    {lam : ℝ → ℂ} {φ : ℝ → Lp ℂ 2 (measureBall 2 R)}
    (hlam : DifferentiableAt ℝ lam t) (hφ : DifferentiableAt ℝ φ t)
    (heig : ∀ᶠ (s : ℝ) in 𝓝 t,
      ∀ hqs : MemLp (fun x ↦ (homotopyProfileRadial q₀ qRad s x : ℂ)) ⊤ (measureBall 2 R),
        ((k : ℂ) ^ 2 • volumePotential2D k R hk hR
          (fun x ↦ (homotopyProfileRadial q₀ qRad s x : ℂ)) hqs) (φ s) = lam s • φ s)
    (hlam_ne : lam t ≠ 0)
    (hden_ne : (∫ x, (homotopyProfileRadial q₀ qRad t x : ℂ) * φ t x ^ 2 ∂measureBall 2 R) ≠ 0) :
    deriv lam t / lam t =
      (∫ x, ((qRad ‖x‖ - q₀ : ℝ) : ℂ) * φ t x ^ 2 ∂measureBall 2 R) /
        (∫ x, (homotopyProfileRadial q₀ qRad t x : ℂ) * φ t x ^ 2 ∂measureBall 2 R) := by
  have hp := spectral_evolution_pairing_2D hk hR hqRad hlam hφ heig
  rw [div_eq_div_iff hlam_ne hden_ne]; linear_combination hp

/-- Exact logarithmic spectral evolution ODE Eq. (7) in $d = 3$ (line 189 of
`main.tex`). -/
theorem spectral_evolution_ode_3D {k R q₀ t : ℝ} (hk : 0 < k) (hR : 0 < R)
    {qRad : ℝ → ℝ} (hqRad : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ qRad ‖x‖) ⊤ (measureBall 3 R))
    {lam : ℝ → ℂ} {φ : ℝ → Lp ℂ 2 (measureBall 3 R)}
    (hlam : DifferentiableAt ℝ lam t) (hφ : DifferentiableAt ℝ φ t)
    (heig : ∀ᶠ (s : ℝ) in 𝓝 t,
      ∀ hqs : MemLp (fun x ↦ (homotopyProfileRadial q₀ qRad s x : ℂ)) ⊤ (measureBall 3 R),
        ((k : ℂ) ^ 2 • volumePotential3D k R hk hR
          (fun x ↦ (homotopyProfileRadial q₀ qRad s x : ℂ)) hqs) (φ s) = lam s • φ s)
    (hlam_ne : lam t ≠ 0)
    (hden_ne : (∫ x, (homotopyProfileRadial q₀ qRad t x : ℂ) * φ t x ^ 2 ∂measureBall 3 R) ≠ 0) :
    deriv lam t / lam t =
      (∫ x, ((qRad ‖x‖ - q₀ : ℝ) : ℂ) * φ t x ^ 2 ∂measureBall 3 R) /
        (∫ x, (homotopyProfileRadial q₀ qRad t x : ℂ) * φ t x ^ 2 ∂measureBall 3 R) := by
  have hp := spectral_evolution_pairing_3D hk hR hqRad hlam hφ heig
  rw [div_eq_div_iff hlam_ne hden_ne]; linear_combination hp

/-- Exact logarithmic derivative form Eq. (7) in $d = 1$ (line 189 of `main.tex`):
$\frac{d}{dt} \log \lambda(t) =
(\int_0^L (q_{\mathrm{rad}}(x) - q_0) \varphi_t(x)^2\,dx) /
(\int_0^L q_t(x) \varphi_t(x)^2\,dx)$ whenever $\lambda(t) \in \mathbb{C} \setminus (-\infty, 0]$
(in particular whenever $0 < \mathrm{Im}\,\lambda(t)$). -/
theorem complexLog_spectral_evolution_ode_1D {k L q₀ t : ℝ} (hk : 0 < k) (hL : 0 < L)
    {qRad : ℝ → ℝ} (hqRad : MemLp qRad ⊤ (measure1D L))
    {lam : ℝ → ℂ} {φ : ℝ → Lp ℂ 2 (measure1D L)}
    (hlam : DifferentiableAt ℝ lam t) (hφ : DifferentiableAt ℝ φ t)
    (heig : ∀ᶠ (s : ℝ) in 𝓝 t,
      ∀ hqs : MemLp (fun x ↦ (homotopyProfile1D q₀ qRad s x : ℂ)) ⊤ (measure1D L),
        ((k : ℂ) ^ 2 • volumePotential1D k L hk hL
          (fun x ↦ (homotopyProfile1D q₀ qRad s x : ℂ)) hqs) (φ s) = lam s • φ s)
    (hlam_slit : lam t ∈ Complex.slitPlane)
    (hden_ne : (∫ x, (homotopyProfile1D q₀ qRad t x : ℂ) * φ t x ^ 2 ∂measure1D L) ≠ 0) :
    HasDerivAt (fun s ↦ Complex.log (lam s))
      ((∫ x, ((qRad x - q₀ : ℝ) : ℂ) * φ t x ^ 2 ∂measure1D L) /
        (∫ x, (homotopyProfile1D q₀ qRad t x : ℂ) * φ t x ^ 2 ∂measure1D L)) t := by
  have hlam_ne : lam t ≠ 0 := Complex.slitPlane_ne_zero hlam_slit
  have hode := spectral_evolution_ode_1D hk hL hqRad hlam hφ heig hlam_ne hden_ne
  have hclog := (hlam.hasDerivAt).clog_real hlam_slit
  rwa [hode] at hclog

/-- Exact logarithmic derivative form Eq. (7) in $d = 2$ (line 189 of `main.tex`). -/
theorem complexLog_spectral_evolution_ode_2D {k R q₀ t : ℝ} (hk : 0 < k) (hR : 0 < R)
    {qRad : ℝ → ℝ} (hqRad : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ qRad ‖x‖) ⊤ (measureBall 2 R))
    {lam : ℝ → ℂ} {φ : ℝ → Lp ℂ 2 (measureBall 2 R)}
    (hlam : DifferentiableAt ℝ lam t) (hφ : DifferentiableAt ℝ φ t)
    (heig : ∀ᶠ (s : ℝ) in 𝓝 t,
      ∀ hqs : MemLp (fun x ↦ (homotopyProfileRadial q₀ qRad s x : ℂ)) ⊤ (measureBall 2 R),
        ((k : ℂ) ^ 2 • volumePotential2D k R hk hR
          (fun x ↦ (homotopyProfileRadial q₀ qRad s x : ℂ)) hqs) (φ s) = lam s • φ s)
    (hlam_slit : lam t ∈ Complex.slitPlane)
    (hden_ne : (∫ x, (homotopyProfileRadial q₀ qRad t x : ℂ) * φ t x ^ 2 ∂measureBall 2 R) ≠ 0) :
    HasDerivAt (fun s ↦ Complex.log (lam s))
      ((∫ x, ((qRad ‖x‖ - q₀ : ℝ) : ℂ) * φ t x ^ 2 ∂measureBall 2 R) /
        (∫ x, (homotopyProfileRadial q₀ qRad t x : ℂ) * φ t x ^ 2 ∂measureBall 2 R)) t := by
  have hlam_ne : lam t ≠ 0 := Complex.slitPlane_ne_zero hlam_slit
  have hode := spectral_evolution_ode_2D hk hR hqRad hlam hφ heig hlam_ne hden_ne
  have hclog := (hlam.hasDerivAt).clog_real hlam_slit
  rwa [hode] at hclog

/-- Exact logarithmic derivative form Eq. (7) in $d = 3$ (line 189 of `main.tex`). -/
theorem complexLog_spectral_evolution_ode_3D {k R q₀ t : ℝ} (hk : 0 < k) (hR : 0 < R)
    {qRad : ℝ → ℝ} (hqRad : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ qRad ‖x‖) ⊤ (measureBall 3 R))
    {lam : ℝ → ℂ} {φ : ℝ → Lp ℂ 2 (measureBall 3 R)}
    (hlam : DifferentiableAt ℝ lam t) (hφ : DifferentiableAt ℝ φ t)
    (heig : ∀ᶠ (s : ℝ) in 𝓝 t,
      ∀ hqs : MemLp (fun x ↦ (homotopyProfileRadial q₀ qRad s x : ℂ)) ⊤ (measureBall 3 R),
        ((k : ℂ) ^ 2 • volumePotential3D k R hk hR
          (fun x ↦ (homotopyProfileRadial q₀ qRad s x : ℂ)) hqs) (φ s) = lam s • φ s)
    (hlam_slit : lam t ∈ Complex.slitPlane)
    (hden_ne : (∫ x, (homotopyProfileRadial q₀ qRad t x : ℂ) * φ t x ^ 2 ∂measureBall 3 R) ≠ 0) :
    HasDerivAt (fun s ↦ Complex.log (lam s))
      ((∫ x, ((qRad ‖x‖ - q₀ : ℝ) : ℂ) * φ t x ^ 2 ∂measureBall 3 R) /
        (∫ x, (homotopyProfileRadial q₀ qRad t x : ℂ) * φ t x ^ 2 ∂measureBall 3 R)) t := by
  have hlam_ne : lam t ≠ 0 := Complex.slitPlane_ne_zero hlam_slit
  have hode := spectral_evolution_ode_3D hk hR hqRad hlam hφ heig hlam_ne hden_ne
  have hclog := (hlam.hasDerivAt).clog_real hlam_slit
  rwa [hode] at hclog

/-! ### Section 4: Non-Radial Perturbation (Eq. (14)) and Spectral Correction
(Eq. (15)) -/

private theorem volumePotential2D_congr_ae {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {a b : EuclideanSpace ℝ (Fin 2) → ℂ}
    (ha : MemLp a ⊤ (measureBall 2 R)) (hb : MemLp b ⊤ (measureBall 2 R))
    (hab : a =ᵐ[measureBall 2 R] b) :
    volumePotential2D k R hk hR a ha = volumePotential2D k R hk hR b hb := by
  ext u : 1; rw [Lp.ext_iff]
  filter_upwards [coeFn_volumePotential2D hk hR ha u,
    coeFn_volumePotential2D hk hR hb u] with x h1 h2
  rw [h1, h2]; exact integral_congr_ae (hab.mono fun y hy ↦ by dsimp only; rw [hy])

private theorem volumePotential3D_congr_ae {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {a b : EuclideanSpace ℝ (Fin 3) → ℂ}
    (ha : MemLp a ⊤ (measureBall 3 R)) (hb : MemLp b ⊤ (measureBall 3 R))
    (hab : a =ᵐ[measureBall 3 R] b) :
    volumePotential3D k R hk hR a ha = volumePotential3D k R hk hR b hb := by
  ext u : 1; rw [Lp.ext_iff]
  filter_upwards [coeFn_volumePotential3D hk hR ha u,
    coeFn_volumePotential3D hk hR hb u] with x h1 h2
  rw [h1, h2]; exact integral_congr_ae (hab.mono fun y hy ↦ by dsimp only; rw [hy])

/-- Operator decomposition $V_q(k) = V_{q_{\mathrm{rad}}}(k) + \eta V_Q(k)$ for a weakly
non-radial medium $q(x) = q_{\mathrm{rad}}(\|x\|) + \eta Q(x)$ on $B_R \subset \mathbb{R}^2$
(line 361 of `main.tex`). -/
theorem volumePotential2D_weaklyNonRadial_decomp {k R η : ℝ} (hk : 0 < k) (hR : 0 < R)
    {q Q : EuclideanSpace ℝ (Fin 2) → ℝ} {qRad : ℝ → ℝ}
    (hq : MemLp (fun x ↦ (q x : ℂ)) ⊤ (measureBall 2 R))
    (hqRad : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ (qRad ‖x‖ : ℂ)) ⊤ (measureBall 2 R))
    (hQ : MemLp (fun x ↦ (Q x : ℂ)) ⊤ (measureBall 2 R))
    (hdecomp : ∀ x ∈ domainBall 2 R, q x = qRad ‖x‖ + η * Q x) :
    volumePotential2D k R hk hR (fun x ↦ (q x : ℂ)) hq =
      volumePotential2D k R hk hR (fun x ↦ (qRad ‖x‖ : ℂ)) hqRad +
        (η : ℂ) • volumePotential2D k R hk hR (fun x ↦ (Q x : ℂ)) hQ := by
  have hae : (fun x ↦ (q x : ℂ)) =ᵐ[measureBall 2 R]
      (fun x ↦ (qRad ‖x‖ : ℂ)) + (η : ℂ) • (fun x ↦ (Q x : ℂ)) := by
    rw [measureBall_def]
    filter_upwards [ae_restrict_mem (measurableSet_domainBall 2 R)] with x hx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [hdecomp x hx]; push_cast; ring
  rw [volumePotential2D_congr_ae hk hR hq (hqRad.add (hQ.const_smul (η : ℂ))) hae,
    volumePotential2D_add hk hR hqRad (hQ.const_smul (η : ℂ)),
    volumePotential2D_smul hk hR (η : ℂ) hQ]

/-- Operator decomposition $V_q(k) = V_{q_{\mathrm{rad}}}(k) + \eta V_Q(k)$ for a weakly
non-radial medium $q(x) = q_{\mathrm{rad}}(\|x\|) + \eta Q(x)$ on $B_R \subset \mathbb{R}^3$
(line 361 of `main.tex`). -/
theorem volumePotential3D_weaklyNonRadial_decomp {k R η : ℝ} (hk : 0 < k) (hR : 0 < R)
    {q Q : EuclideanSpace ℝ (Fin 3) → ℝ} {qRad : ℝ → ℝ}
    (hq : MemLp (fun x ↦ (q x : ℂ)) ⊤ (measureBall 3 R))
    (hqRad : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ (qRad ‖x‖ : ℂ)) ⊤ (measureBall 3 R))
    (hQ : MemLp (fun x ↦ (Q x : ℂ)) ⊤ (measureBall 3 R))
    (hdecomp : ∀ x ∈ domainBall 3 R, q x = qRad ‖x‖ + η * Q x) :
    volumePotential3D k R hk hR (fun x ↦ (q x : ℂ)) hq =
      volumePotential3D k R hk hR (fun x ↦ (qRad ‖x‖ : ℂ)) hqRad +
        (η : ℂ) • volumePotential3D k R hk hR (fun x ↦ (Q x : ℂ)) hQ := by
  have hae : (fun x ↦ (q x : ℂ)) =ᵐ[measureBall 3 R]
      (fun x ↦ (qRad ‖x‖ : ℂ)) + (η : ℂ) • (fun x ↦ (Q x : ℂ)) := by
    rw [measureBall_def]
    filter_upwards [ae_restrict_mem (measurableSet_domainBall 3 R)] with x hx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [hdecomp x hx]; push_cast; ring
  rw [volumePotential3D_congr_ae hk hR hq (hqRad.add (hQ.const_smul (η : ℂ))) hae,
    volumePotential3D_add hk hR hqRad (hQ.const_smul (η : ℂ)),
    volumePotential3D_smul hk hR (η : ℂ) hQ]

/-- First-order non-radial perturbation equation Eq. (14) in $d = 2$ (line 363 of
`main.tex`): $(k^2 V_{q_{\mathrm{rad}}}(k) - \lambda I)\psi = (\mu I - k^2 V_Q(k))\varphi$. -/
def SatisfiesFirstOrderPerturbation2D (k R : ℝ) (hk : 0 < k) (hR : 0 < R)
    (qRad : ℝ → ℝ)
    (hqRad : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ (qRad ‖x‖ : ℂ)) ⊤ (measureBall 2 R))
    (Q : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hQ : MemLp (fun x ↦ (Q x : ℂ)) ⊤ (measureBall 2 R))
    (lam μ : ℂ) (φ ψ : Lp ℂ 2 (measureBall 2 R)) : Prop :=
  ((k : ℂ) ^ 2 • volumePotential2D k R hk hR (fun x ↦ (qRad ‖x‖ : ℂ)) hqRad -
      lam • ContinuousLinearMap.id ℂ (Lp ℂ 2 (measureBall 2 R))) ψ =
    (μ • ContinuousLinearMap.id ℂ (Lp ℂ 2 (measureBall 2 R)) -
      (k : ℂ) ^ 2 • volumePotential2D k R hk hR (fun x ↦ (Q x : ℂ)) hQ) φ

/-- Unfolding identity for `SatisfiesFirstOrderPerturbation2D`. -/
theorem satisfiesFirstOrderPerturbation2D_def (k R : ℝ) (hk : 0 < k) (hR : 0 < R)
    (qRad : ℝ → ℝ)
    (hqRad : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ (qRad ‖x‖ : ℂ)) ⊤ (measureBall 2 R))
    (Q : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hQ : MemLp (fun x ↦ (Q x : ℂ)) ⊤ (measureBall 2 R))
    (lam μ : ℂ) (φ ψ : Lp ℂ 2 (measureBall 2 R)) :
    SatisfiesFirstOrderPerturbation2D k R hk hR qRad hqRad Q hQ lam μ φ ψ ↔
      ((k : ℂ) ^ 2 • volumePotential2D k R hk hR (fun x ↦ (qRad ‖x‖ : ℂ)) hqRad -
          lam • ContinuousLinearMap.id ℂ (Lp ℂ 2 (measureBall 2 R))) ψ =
        (μ • ContinuousLinearMap.id ℂ (Lp ℂ 2 (measureBall 2 R)) -
          (k : ℂ) ^ 2 • volumePotential2D k R hk hR (fun x ↦ (Q x : ℂ)) hQ) φ := by
  rw [SatisfiesFirstOrderPerturbation2D]

/-- First-order non-radial perturbation equation Eq. (14) in $d = 3$ (line 363 of
`main.tex`): $(k^2 V_{q_{\mathrm{rad}}}(k) - \lambda I)\psi = (\mu I - k^2 V_Q(k))\varphi$. -/
def SatisfiesFirstOrderPerturbation3D (k R : ℝ) (hk : 0 < k) (hR : 0 < R)
    (qRad : ℝ → ℝ)
    (hqRad : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ (qRad ‖x‖ : ℂ)) ⊤ (measureBall 3 R))
    (Q : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hQ : MemLp (fun x ↦ (Q x : ℂ)) ⊤ (measureBall 3 R))
    (lam μ : ℂ) (φ ψ : Lp ℂ 2 (measureBall 3 R)) : Prop :=
  ((k : ℂ) ^ 2 • volumePotential3D k R hk hR (fun x ↦ (qRad ‖x‖ : ℂ)) hqRad -
      lam • ContinuousLinearMap.id ℂ (Lp ℂ 2 (measureBall 3 R))) ψ =
    (μ • ContinuousLinearMap.id ℂ (Lp ℂ 2 (measureBall 3 R)) -
      (k : ℂ) ^ 2 • volumePotential3D k R hk hR (fun x ↦ (Q x : ℂ)) hQ) φ

/-- Unfolding identity for `SatisfiesFirstOrderPerturbation3D`. -/
theorem satisfiesFirstOrderPerturbation3D_def (k R : ℝ) (hk : 0 < k) (hR : 0 < R)
    (qRad : ℝ → ℝ)
    (hqRad : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ (qRad ‖x‖ : ℂ)) ⊤ (measureBall 3 R))
    (Q : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hQ : MemLp (fun x ↦ (Q x : ℂ)) ⊤ (measureBall 3 R))
    (lam μ : ℂ) (φ ψ : Lp ℂ 2 (measureBall 3 R)) :
    SatisfiesFirstOrderPerturbation3D k R hk hR qRad hqRad Q hQ lam μ φ ψ ↔
      ((k : ℂ) ^ 2 • volumePotential3D k R hk hR (fun x ↦ (qRad ‖x‖ : ℂ)) hqRad -
          lam • ContinuousLinearMap.id ℂ (Lp ℂ 2 (measureBall 3 R))) ψ =
        (μ • ContinuousLinearMap.id ℂ (Lp ℂ 2 (measureBall 3 R)) -
          (k : ℂ) ^ 2 • volumePotential3D k R hk hR (fun x ↦ (Q x : ℂ)) hQ) φ := by
  rw [SatisfiesFirstOrderPerturbation3D]

private theorem firstOrder_correction_pairing_general {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (c : ℂ) (V₁ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hV₁ : ∀ u v, bilinearPairing μ (V₁ u) v = bilinearPairing μ u (V₁ v))
    {a₀ a₁ : α → ℂ} (ha₀ : MemLp a₀ ⊤ μ) (ha₁ : MemLp a₁ ⊤ μ)
    {lam corr : ℂ} {φ ψ : Lp ℂ 2 μ}
    (hφ : (c • (V₁.comp (mulBoundedCLM μ a₀ ha₀))) φ = lam • φ)
    (habc : (c • (V₁.comp (mulBoundedCLM μ a₀ ha₀)) -
        lam • ContinuousLinearMap.id ℂ (Lp ℂ 2 μ)) ψ =
      (corr • ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) -
        c • (V₁.comp (mulBoundedCLM μ a₁ ha₁))) φ) :
    corr * (∫ x, a₀ x * φ x ^ 2 ∂μ) = lam * (∫ x, a₁ x * φ x ^ 2 ∂μ) := by
  rw [sub_apply, sub_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply] at habc
  let w : Lp ℂ 2 μ := mulBoundedCLM μ a₀ ha₀ φ
  have hpair := congrArg (fun u ↦ bilinearPairing μ u w) habc
  rw [bilinearPairing_sub_left, bilinearPairing_sub_left, bilinearPairing_smul_left,
    bilinearPairing_smul_left] at hpair
  have hzero : c * bilinearPairing μ ((V₁.comp (mulBoundedCLM μ a₀ ha₀)) ψ) w -
      lam * bilinearPairing μ ψ w = 0 := by
    rw [← bilinearPairing_smul_left, ← smul_apply,
      bilinearPairing_smul_comp_mulBoundedCLM_left μ c hV₁ ha₀,
      comp_mulBoundedCLM_transpose_eigen μ c V₁ ha₀ hφ, bilinearPairing_smul_right, sub_self]
  have hQpair : bilinearPairing μ ((c • (V₁.comp (mulBoundedCLM μ a₁ ha₁))) φ) w =
      lam * bilinearPairing μ φ (mulBoundedCLM μ a₁ ha₁ φ) := by
    dsimp only [w]
    rw [smul_apply, bilinearPairing_smul_left, ContinuousLinearMap.comp_apply,
      hV₁, bilinearPairing_mulBoundedCLM_symm,
      ← ContinuousLinearMap.comp_apply (g := V₁) (f := mulBoundedCLM μ a₀ ha₀),
      ← bilinearPairing_smul_right (c := c), ← map_smul (mulBoundedCLM μ a₁ ha₁) c,
      ← smul_apply, hφ, map_smul, bilinearPairing_smul_right]
  have hIdpair : bilinearPairing μ ((corr • ContinuousLinearMap.id ℂ (Lp ℂ 2 μ)) φ) w =
      corr * bilinearPairing μ φ w := by
    rw [smul_apply, ContinuousLinearMap.id_apply, bilinearPairing_smul_left]
  rw [hQpair, hIdpair] at hpair
  have hmul : corr * bilinearPairing μ φ w =
      lam * bilinearPairing μ φ (mulBoundedCLM μ a₁ ha₁ φ) := by
    linear_combination hzero - hpair
  dsimp only [w] at hmul
  rwa [bilinearPairing_mulBoundedCLM_self_eq_integral,
    bilinearPairing_mulBoundedCLM_self_eq_integral] at hmul

/-- Pairing identity for the first-order non-radial spectral correction in $d = 2$ (line 367
of `main.tex`):
$\mu \int_{B_R} q_{\mathrm{rad}}(\|x\|) \varphi(x)^2\,dx =
\lambda \int_{B_R} Q(x) \varphi(x)^2\,dx$. -/
theorem firstOrder_correction_pairing_2D {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {qRad : ℝ → ℝ}
    {hqRad : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ (qRad ‖x‖ : ℂ)) ⊤ (measureBall 2 R)}
    {Q : EuclideanSpace ℝ (Fin 2) → ℝ}
    {hQ : MemLp (fun x ↦ (Q x : ℂ)) ⊤ (measureBall 2 R)}
    {lam μ : ℂ} {φ ψ : Lp ℂ 2 (measureBall 2 R)}
    (hφ : ((k : ℂ) ^ 2 • volumePotential2D k R hk hR (fun x ↦ (qRad ‖x‖ : ℂ)) hqRad) φ =
      lam • φ)
    (habc : SatisfiesFirstOrderPerturbation2D k R hk hR qRad hqRad Q hQ lam μ φ ψ) :
    μ * (∫ x, (qRad ‖x‖ : ℂ) * φ x ^ 2 ∂measureBall 2 R) =
      lam * (∫ x, (Q x : ℂ) * φ x ^ 2 ∂measureBall 2 R) := by
  rw [volumePotential2D_eq_comp_mulBoundedCLM] at hφ
  rw [satisfiesFirstOrderPerturbation2D_def, volumePotential2D_eq_comp_mulBoundedCLM,
    volumePotential2D_eq_comp_mulBoundedCLM] at habc
  exact firstOrder_correction_pairing_general (measureBall 2 R) ((k : ℂ) ^ 2)
    (unweightedPotential2D k R hk hR) (bilinearPairing_unweightedPotential2D_symm hk hR)
    hqRad hQ hφ habc

/-- First-order spectral correction formula Eq. (15) in $d = 2$ (line 371 of
`main.tex`):
$\mu = \lambda \frac{\int_{B_R} Q(x) \varphi(x)^2\,dx}{\int_{B_R} q_{\mathrm{rad}}(\|x\|)
\varphi(x)^2\,dx}$. -/
theorem firstOrder_spectral_correction_2D {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {qRad : ℝ → ℝ}
    {hqRad : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ (qRad ‖x‖ : ℂ)) ⊤ (measureBall 2 R)}
    {Q : EuclideanSpace ℝ (Fin 2) → ℝ}
    {hQ : MemLp (fun x ↦ (Q x : ℂ)) ⊤ (measureBall 2 R)}
    {lam μ : ℂ} {φ ψ : Lp ℂ 2 (measureBall 2 R)}
    (hφ : ((k : ℂ) ^ 2 • volumePotential2D k R hk hR (fun x ↦ (qRad ‖x‖ : ℂ)) hqRad) φ =
      lam • φ)
    (habc : SatisfiesFirstOrderPerturbation2D k R hk hR qRad hqRad Q hQ lam μ φ ψ)
    (hden : (∫ x, (qRad ‖x‖ : ℂ) * φ x ^ 2 ∂measureBall 2 R) ≠ 0) :
    μ = lam * ((∫ x, (Q x : ℂ) * φ x ^ 2 ∂measureBall 2 R) /
      (∫ x, (qRad ‖x‖ : ℂ) * φ x ^ 2 ∂measureBall 2 R)) := by
  have hp := firstOrder_correction_pairing_2D hk hR hφ habc
  rw [← mul_div_assoc, eq_div_iff hden]; exact hp

/-- Pairing identity for the first-order non-radial spectral correction in $d = 3$ (line 367
of `main.tex`). -/
theorem firstOrder_correction_pairing_3D {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {qRad : ℝ → ℝ}
    {hqRad : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ (qRad ‖x‖ : ℂ)) ⊤ (measureBall 3 R)}
    {Q : EuclideanSpace ℝ (Fin 3) → ℝ}
    {hQ : MemLp (fun x ↦ (Q x : ℂ)) ⊤ (measureBall 3 R)}
    {lam μ : ℂ} {φ ψ : Lp ℂ 2 (measureBall 3 R)}
    (hφ : ((k : ℂ) ^ 2 • volumePotential3D k R hk hR (fun x ↦ (qRad ‖x‖ : ℂ)) hqRad) φ =
      lam • φ)
    (habc : SatisfiesFirstOrderPerturbation3D k R hk hR qRad hqRad Q hQ lam μ φ ψ) :
    μ * (∫ x, (qRad ‖x‖ : ℂ) * φ x ^ 2 ∂measureBall 3 R) =
      lam * (∫ x, (Q x : ℂ) * φ x ^ 2 ∂measureBall 3 R) := by
  rw [volumePotential3D_eq_comp_mulBoundedCLM] at hφ
  rw [satisfiesFirstOrderPerturbation3D_def, volumePotential3D_eq_comp_mulBoundedCLM,
    volumePotential3D_eq_comp_mulBoundedCLM] at habc
  exact firstOrder_correction_pairing_general (measureBall 3 R) ((k : ℂ) ^ 2)
    (unweightedPotential3D k R hk hR) (bilinearPairing_unweightedPotential3D_symm hk hR)
    hqRad hQ hφ habc

/-- First-order spectral correction formula Eq. (15) in $d = 3$ (line 371 of
`main.tex`). -/
theorem firstOrder_spectral_correction_3D {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {qRad : ℝ → ℝ}
    {hqRad : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ (qRad ‖x‖ : ℂ)) ⊤ (measureBall 3 R)}
    {Q : EuclideanSpace ℝ (Fin 3) → ℝ}
    {hQ : MemLp (fun x ↦ (Q x : ℂ)) ⊤ (measureBall 3 R)}
    {lam μ : ℂ} {φ ψ : Lp ℂ 2 (measureBall 3 R)}
    (hφ : ((k : ℂ) ^ 2 • volumePotential3D k R hk hR (fun x ↦ (qRad ‖x‖ : ℂ)) hqRad) φ =
      lam • φ)
    (habc : SatisfiesFirstOrderPerturbation3D k R hk hR qRad hqRad Q hQ lam μ φ ψ)
    (hden : (∫ x, (qRad ‖x‖ : ℂ) * φ x ^ 2 ∂measureBall 3 R) ≠ 0) :
    μ = lam * ((∫ x, (Q x : ℂ) * φ x ^ 2 ∂measureBall 3 R) /
      (∫ x, (qRad ‖x‖ : ℂ) * φ x ^ 2 ∂measureBall 3 R)) := by
  have hp := firstOrder_correction_pairing_3D hk hR hφ habc
  rw [← mul_div_assoc, eq_div_iff hden]; exact hp

private theorem hasDerivAt_eigen_perturbation_general {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (c : ℂ) (V₁ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    {a₀ a₁ : α → ℂ} (ha₀ : MemLp a₀ ⊤ μ) (ha₁ : MemLp a₁ ⊤ μ)
    {lam : ℝ → ℂ} {φ : ℝ → Lp ℂ 2 μ}
    (hlam : DifferentiableAt ℝ lam 0) (hφ : DifferentiableAt ℝ φ 0)
    (heig : ∀ᶠ (η : ℝ) in 𝓝 (0 : ℝ), ∀ hqη : MemLp (a₀ + (η : ℂ) • a₁) ⊤ μ,
      (c • (V₁.comp (mulBoundedCLM μ (a₀ + (η : ℂ) • a₁) hqη))) (φ η) = lam η • φ η) :
    (c • (V₁.comp (mulBoundedCLM μ a₀ ha₀)) -
        lam 0 • ContinuousLinearMap.id ℂ (Lp ℂ 2 μ)) (deriv φ 0) =
      (deriv lam 0 • ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) -
        c • (V₁.comp (mulBoundedCLM μ a₁ ha₁))) (φ 0) := by
  let A₀ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := c • (V₁.comp (mulBoundedCLM μ a₀ ha₀))
  let A₁ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := c • (V₁.comp (mulBoundedCLM μ a₁ ha₁))
  have heig_aff : ∀ᶠ (η : ℝ) in 𝓝 (0 : ℝ), (A₀ + (η : ℂ) • A₁) (φ η) = lam η • φ η := by
    filter_upwards [heig] with η hη
    have hqη := ha₀.add (ha₁.const_smul (η : ℂ))
    have hAt : c • (V₁.comp (mulBoundedCLM μ (a₀ + (η : ℂ) • a₁) hqη)) = A₀ + (η : ℂ) • A₁ := by
      rw [mulBoundedCLM_add μ ha₀ (ha₁.const_smul (η : ℂ)) hqη,
        mulBoundedCLM_smul μ (η : ℂ) ha₁ (ha₁.const_smul (η : ℂ)),
        ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, smul_add, smul_comm]
    rw [← hAt]; exact hη hqη
  have hvar := deriv_eigen_variation A₀ A₁ hlam hφ heig_aff
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at hvar
  rw [sub_apply, sub_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply]
  exact sub_eq_sub_iff_add_eq_add.mpr (by
    calc A₀ (deriv φ 0) + A₁ (φ 0) = lam 0 • deriv φ 0 + deriv lam 0 • φ 0 := hvar
      _ = deriv lam 0 • φ 0 + lam 0 • deriv φ 0 := add_comm _ _)

/-- Differentiating an eigenpair branch $(\lambda_\eta, \varphi_\eta)$ of
$k^2 V_{q_{\mathrm{rad}} + \eta Q}(k)$ at $\eta = 0$ yields the first-order non-radial
perturbation equation Eq. (14) in $d = 2$ with $\mu = \lambda'(0)$ and
$\psi = \varphi'(0)$ (lines 354–363 of `main.tex`). -/
theorem hasDerivAt_eigen_satisfiesFirstOrderPerturbation_2D {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {qRad : ℝ → ℝ}
    (hqRad : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ (qRad ‖x‖ : ℂ)) ⊤ (measureBall 2 R))
    {Q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hQ : MemLp (fun x ↦ (Q x : ℂ)) ⊤ (measureBall 2 R))
    {lam : ℝ → ℂ} {φ : ℝ → Lp ℂ 2 (measureBall 2 R)}
    (hlam : DifferentiableAt ℝ lam 0) (hφ : DifferentiableAt ℝ φ 0)
    (heig : ∀ᶠ (η : ℝ) in 𝓝 (0 : ℝ),
      ∀ hqη : MemLp (fun x ↦ ((qRad ‖x‖ + η * Q x : ℝ) : ℂ)) ⊤ (measureBall 2 R),
        ((k : ℂ) ^ 2 • volumePotential2D k R hk hR
          (fun x ↦ ((qRad ‖x‖ + η * Q x : ℝ) : ℂ)) hqη) (φ η) = lam η • φ η) :
    SatisfiesFirstOrderPerturbation2D k R hk hR qRad hqRad Q hQ
      (lam 0) (deriv lam 0) (φ 0) (deriv φ 0) := by
  have heig' : ∀ᶠ (η : ℝ) in 𝓝 (0 : ℝ),
      ∀ hqη : MemLp ((fun x : EuclideanSpace ℝ (Fin 2) ↦ (qRad ‖x‖ : ℂ)) +
          (η : ℂ) • (fun x ↦ (Q x : ℂ))) ⊤ (measureBall 2 R),
        ((k : ℂ) ^ 2 • ((unweightedPotential2D k R hk hR).comp (mulBoundedCLM (measureBall 2 R)
          ((fun x : EuclideanSpace ℝ (Fin 2) ↦ (qRad ‖x‖ : ℂ)) +
            (η : ℂ) • (fun x ↦ (Q x : ℂ))) hqη))) (φ η) = lam η • φ η := by
    filter_upwards [heig] with η hη
    have hcast : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((qRad ‖x‖ + η * Q x : ℝ) : ℂ)) =
        (fun x ↦ (qRad ‖x‖ : ℂ)) + (η : ℂ) • (fun x ↦ (Q x : ℂ)) := by
      ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [← hcast]
    intro hqη
    rw [← volumePotential2D_eq_comp_mulBoundedCLM]
    exact hη hqη
  rw [satisfiesFirstOrderPerturbation2D_def, volumePotential2D_eq_comp_mulBoundedCLM,
    volumePotential2D_eq_comp_mulBoundedCLM]
  exact hasDerivAt_eigen_perturbation_general (measureBall 2 R) ((k : ℂ) ^ 2)
    (unweightedPotential2D k R hk hR) hqRad hQ hlam hφ heig'

/-- Differentiating an eigenpair branch $(\lambda_\eta, \varphi_\eta)$ of
$k^2 V_{q_{\mathrm{rad}} + \eta Q}(k)$ at $\eta = 0$ yields the first-order non-radial
perturbation equation Eq. (14) in $d = 3$ with $\mu = \lambda'(0)$ and
$\psi = \varphi'(0)$ (lines 354–363 of `main.tex`). -/
theorem hasDerivAt_eigen_satisfiesFirstOrderPerturbation_3D {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {qRad : ℝ → ℝ}
    (hqRad : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ (qRad ‖x‖ : ℂ)) ⊤ (measureBall 3 R))
    {Q : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hQ : MemLp (fun x ↦ (Q x : ℂ)) ⊤ (measureBall 3 R))
    {lam : ℝ → ℂ} {φ : ℝ → Lp ℂ 2 (measureBall 3 R)}
    (hlam : DifferentiableAt ℝ lam 0) (hφ : DifferentiableAt ℝ φ 0)
    (heig : ∀ᶠ (η : ℝ) in 𝓝 (0 : ℝ),
      ∀ hqη : MemLp (fun x ↦ ((qRad ‖x‖ + η * Q x : ℝ) : ℂ)) ⊤ (measureBall 3 R),
        ((k : ℂ) ^ 2 • volumePotential3D k R hk hR
          (fun x ↦ ((qRad ‖x‖ + η * Q x : ℝ) : ℂ)) hqη) (φ η) = lam η • φ η) :
    SatisfiesFirstOrderPerturbation3D k R hk hR qRad hqRad Q hQ
      (lam 0) (deriv lam 0) (φ 0) (deriv φ 0) := by
  have heig' : ∀ᶠ (η : ℝ) in 𝓝 (0 : ℝ),
      ∀ hqη : MemLp ((fun x : EuclideanSpace ℝ (Fin 3) ↦ (qRad ‖x‖ : ℂ)) +
          (η : ℂ) • (fun x ↦ (Q x : ℂ))) ⊤ (measureBall 3 R),
        ((k : ℂ) ^ 2 • ((unweightedPotential3D k R hk hR).comp (mulBoundedCLM (measureBall 3 R)
          ((fun x : EuclideanSpace ℝ (Fin 3) ↦ (qRad ‖x‖ : ℂ)) +
            (η : ℂ) • (fun x ↦ (Q x : ℂ))) hqη))) (φ η) = lam η • φ η := by
    filter_upwards [heig] with η hη
    have hcast : (fun x : EuclideanSpace ℝ (Fin 3) ↦ ((qRad ‖x‖ + η * Q x : ℝ) : ℂ)) =
        (fun x ↦ (qRad ‖x‖ : ℂ)) + (η : ℂ) • (fun x ↦ (Q x : ℂ)) := by
      ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [← hcast]
    intro hqη
    rw [← volumePotential3D_eq_comp_mulBoundedCLM]
    exact hη hqη
  rw [satisfiesFirstOrderPerturbation3D_def, volumePotential3D_eq_comp_mulBoundedCLM,
    volumePotential3D_eq_comp_mulBoundedCLM]
  exact hasDerivAt_eigen_perturbation_general (measureBall 3 R) ((k : ℂ) ^ 2)
    (unweightedPotential3D k R hk hR) hqRad hQ hlam hφ heig'

end Papers.arxiv_2610_23428
