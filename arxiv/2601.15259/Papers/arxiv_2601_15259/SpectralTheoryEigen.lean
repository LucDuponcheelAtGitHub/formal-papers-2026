module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, "Non-Hydrodynamic
   Solutions to the linear Density-dependent BGK equation", arXiv:2601.15259v1,
   https://arxiv.org/abs/2601.15259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15259.SpectralTheoryEssential

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Coordinate Change, Hydrodynamic Eigenfunction, and Absence of Embedded Eigenvalues

Complex coordinate change $s \leftrightarrow \zeta$ (`bgkZetaCoord`, `bgkSCoord`), the normalized
hydrodynamic eigenfunction $\hat{e}(k, v)$ with $\rho[\hat{e}] = 1$ in the subcritical regime
$\|k\| < k_c(\tau)$, verification of the eigenvalue equation $\mathcal{L}_k \hat{e} =
\lambda(\|k\|, \tau)\hat{e}$, and non-existence of eigenvalues on the essential spectral line
$\mathrm{Re}\,z = -\tau^{-1}$ for $k \neq 0$ in `arXiv:2601.15259v1`.

## Main declarations

* `Papers.arxiv_2601_15259.bgkZetaCoord`, `Papers.arxiv_2601_15259.bgkSCoord`: mutually
  inverse complex coordinate transforms between Laplace variable $s$ and plasma-dispersion
  variable $\zeta$.
* `Papers.arxiv_2601_15259.bgkEigenfunction`, `Papers.arxiv_2601_15259.bgkEigenfunctionLp`,
  `Papers.arxiv_2601_15259.velMassDensity_bgkEigenfunction`,
  `Papers.arxiv_2601_15259.bgkOp_bgkEigenfunctionLp`: explicit hydrodynamic eigenfunction
  $\hat{e}(k, \cdot) \in \mathcal{D}(\mathcal{L}_k)$ for $\|k\| < k_c(\tau)$.
* `Papers.arxiv_2601_15259.not_mem_pointSpectrum_bgkOp_of_re_eq`: absence of eigenvalues on
  $\mathrm{Re}\,z = -\tau^{-1}$ for $k \neq 0$.

## Source correspondence

* `main.tex` (`arXiv:2601.15259v1`): Section 4.1
  (`\label{defhate}`, lines 313--358).

## Formalization Notes

* None in this module.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Real Set Topology
open scoped ENNReal InnerProductSpace LinearPMap NNReal

namespace Papers.arxiv_2601_15259

local notation:max "VelSpace " d:max => EuclideanSpace ℝ (Fin d)

/-! ### 1. Complex Coordinate Change $s \leftrightarrow \zeta$ -/

/-- Complex coordinate transform $\zeta(s) = \mathrm{i}(\tau s + 1)/(\tau r)$. -/
def bgkZetaCoord (r τ : ℝ) (s : ℂ) : ℂ :=
  Complex.I * ((τ : ℂ) * s + 1) / ((τ * r : ℝ) : ℂ)

theorem bgkZetaCoord_def (r τ : ℝ) (s : ℂ) :
    bgkZetaCoord r τ s = Complex.I * ((τ : ℂ) * s + 1) / ((τ * r : ℝ) : ℂ) := (rfl)

theorem bgkZetaCoord_apply (r τ : ℝ) (s : ℂ) :
    bgkZetaCoord r τ s = Complex.I * ((τ : ℂ) * s + 1) / ((τ * r : ℝ) : ℂ) := (rfl)

/-- Inverse complex coordinate transform $s(\zeta) = -(\tau r \zeta \mathrm{i} + 1)/\tau$. -/
def bgkSCoord (r τ : ℝ) (ζ : ℂ) : ℂ :=
  -(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) / (τ : ℂ)

theorem bgkSCoord_def (r τ : ℝ) (ζ : ℂ) :
    bgkSCoord r τ ζ = -(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) / (τ : ℂ) := (rfl)

theorem bgkSCoord_apply (r τ : ℝ) (ζ : ℂ) :
    bgkSCoord r τ ζ = -(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) / (τ : ℂ) := (rfl)

/-- Left inverse `bgkSCoord r τ (bgkZetaCoord r τ s) = s` for `r ≠ 0`, `τ ≠ 0`. -/
theorem bgkSCoord_bgkZetaCoord {r τ : ℝ} (hr : r ≠ 0) (hτ : τ ≠ 0) (s : ℂ) :
    bgkSCoord r τ (bgkZetaCoord r τ s) = s := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  rw [bgkSCoord_apply, bgkZetaCoord_apply]
  push_cast
  field_simp [hrc, hτc]
  rw [Complex.I_sq]
  ring

/-- Right inverse `bgkZetaCoord r τ (bgkSCoord r τ ζ) = ζ` for `r ≠ 0`, `τ ≠ 0`. -/
theorem bgkZetaCoord_bgkSCoord {r τ : ℝ} (hr : r ≠ 0) (hτ : τ ≠ 0) (ζ : ℂ) :
    bgkZetaCoord r τ (bgkSCoord r τ ζ) = ζ := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  rw [bgkZetaCoord_apply, bgkSCoord_apply]
  push_cast
  field_simp [hrc, hτc]
  rw [show Complex.I * (-(Complex.I * (τ : ℂ) * (r : ℂ) * ζ + 1) + 1) =
      -(Complex.I ^ 2) * ((τ : ℂ) * (r : ℂ) * ζ) by ring, Complex.I_sq]
  ring

/-- Imaginary part identity $\mathrm{Im}\,\zeta(s) = (\tau\,\mathrm{Re}\,s + 1)/(\tau r)$. -/
theorem bgkZetaCoord_im (r τ : ℝ) (s : ℂ) :
    (bgkZetaCoord r τ s).im = (τ * s.re + 1) / (τ * r) := by
  rw [bgkZetaCoord_apply, Complex.div_ofReal_im]
  simp [Complex.mul_im, Complex.add_re]

/-- Half-plane correspondence $\mathrm{Re}\,s(\zeta) < 0 \iff \mathrm{Im}\,\zeta < (\tau r)^{-1}$
for $r > 0$, $\tau > 0$. -/
theorem bgkSCoord_re_lt_zero_iff {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) (ζ : ℂ) :
    (bgkSCoord r τ ζ).re < 0 ↔ ζ.im < (τ * r)⁻¹ := by
  rw [bgkSCoord_apply, neg_div, Complex.neg_re, Complex.div_ofReal_re]
  have hnum : (((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1).re = -(τ * r) * ζ.im + 1 := by
    simp [mul_assoc, Complex.mul_re]
  rw [hnum, neg_lt_zero, div_pos_iff_of_pos_right hτ]
  have htr : 0 < τ * r := mul_pos hτ hr
  rw [← one_div, lt_div_iff₀ htr]
  constructor <;> intro h <;> linarith

/-- Derivative $ds/d\zeta = -\mathrm{i} r$ for $\tau \neq 0$. -/
theorem hasDerivAt_bgkSCoord (r : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (ζ : ℂ) :
    HasDerivAt (bgkSCoord r τ) (-(r : ℂ) * Complex.I) ζ := by
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  have heq : bgkSCoord r τ = fun z ↦ (-(r : ℂ) * Complex.I) * z - (τ : ℂ)⁻¹ := by
    ext z
    rw [bgkSCoord_apply]
    push_cast
    field_simp [hτc]
    ring
  rw [heq]
  simpa using (((hasDerivAt_id ζ).const_mul (-(r : ℂ) * Complex.I)).sub_const (τ : ℂ)⁻¹)

/-- Evaluation at $\lambda(r, \tau)$: $\zeta(\lambda(r, \tau)) = \hat{\zeta}_{\tau r}$. -/
theorem bgkZetaCoord_bgkEigenvalue {r τ : ℝ} (hr : r ≠ 0) (hτ : τ ≠ 0) :
    bgkZetaCoord r τ (bgkEigenvalue r τ : ℂ) = plasmaDispersionRoot (τ * r) := by
  rw [bgkZetaCoord_apply]
  have h := plasmaDispersionRoot_mul_eq_bgk_coord hr hτ
  push_cast at h ⊢
  simpa [mul_comm] using h

/-- Evaluation at $\hat{\zeta}_{\tau r}$: $s(\hat{\zeta}_{\tau r}) = \lambda(r, \tau)$. -/
theorem bgkSCoord_plasmaDispersionRoot (r : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    bgkSCoord r τ (plasmaDispersionRoot (τ * r)) = (bgkEigenvalue r τ : ℂ) := by
  rw [bgkSCoord_apply, bgkEigenvalue_eq_of_plasmaDispersionRoot r hτ]
  push_cast; ring_nf

/-! ### 2. Hydrodynamic Eigenfunction $\hat{e}(k, v)$ -/

/-- The hydrodynamic eigenfunction
$\hat{e}(k, v) = \phi(v) / (1 + \tau\lambda(\|k\|, \tau) + \mathrm{i}\tau\langle k, v\rangle)$. -/
def bgkEigenfunction (d : ℕ) (τ : ℝ) (k : Fin d → ℤ) (v : VelSpace d) : ℂ :=
  (standardMaxwellian d v : ℂ) /
    (1 + (τ : ℂ) * (bgkEigenvalue ‖intModeToEuclid k‖ τ : ℂ) +
      Complex.I * (τ : ℂ) * (⟪intModeToEuclid k, v⟫_ℝ : ℂ))

theorem bgkEigenfunction_def (d : ℕ) (τ : ℝ) (k : Fin d → ℤ) :
    bgkEigenfunction d τ k = fun v : VelSpace d ↦
      (standardMaxwellian d v : ℂ) /
        (1 + (τ : ℂ) * (bgkEigenvalue ‖intModeToEuclid k‖ τ : ℂ) +
          Complex.I * (τ : ℂ) * (⟪intModeToEuclid k, v⟫_ℝ : ℂ)) := (rfl)

theorem bgkEigenfunction_apply (d : ℕ) (τ : ℝ) (k : Fin d → ℤ) (v : VelSpace d) :
    bgkEigenfunction d τ k v =
      (standardMaxwellian d v : ℂ) /
        (1 + (τ : ℂ) * (bgkEigenvalue ‖intModeToEuclid k‖ τ : ℂ) +
          Complex.I * (τ : ℂ) * (⟪intModeToEuclid k, v⟫_ℝ : ℂ)) := (rfl)

private lemma one_add_tau_mul_bgkEigenvalue_pos {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {k : Fin d → ℤ} (hk : k ≠ 0) (hkc : ‖intModeToEuclid k‖ < criticalWaveNumber τ) :
    0 < 1 + τ * bgkEigenvalue ‖intModeToEuclid k‖ τ := by
  have hr : 0 < ‖intModeToEuclid k‖ := norm_pos_iff.mpr (mt intModeToEuclid_eq_zero_iff.mp hk)
  have hlt := (bgkEigenvalue_mem_Ioo hτ hr hkc).1
  have hmul : -1 < τ * bgkEigenvalue ‖intModeToEuclid k‖ τ := by
    calc -1 = τ * (-τ⁻¹) := by field_simp [hτ.ne']
      _ < τ * bgkEigenvalue ‖intModeToEuclid k‖ τ := mul_lt_mul_of_pos_left hlt hτ
  linarith

private lemma bgkEigenfunction_denom_re {d : ℕ} (τ : ℝ) (k : Fin d → ℤ) (v : VelSpace d) :
    (1 + (τ : ℂ) * (bgkEigenvalue ‖intModeToEuclid k‖ τ : ℂ) +
        Complex.I * (τ : ℂ) * (⟪intModeToEuclid k, v⟫_ℝ : ℂ)).re =
      1 + τ * bgkEigenvalue ‖intModeToEuclid k‖ τ := by
  simp [Complex.mul_re]

private lemma bgkEigenfunction_denom_im {d : ℕ} (τ : ℝ) (k : Fin d → ℤ) (v : VelSpace d) :
    (1 + (τ : ℂ) * (bgkEigenvalue ‖intModeToEuclid k‖ τ : ℂ) +
        Complex.I * (τ : ℂ) * (⟪intModeToEuclid k, v⟫_ℝ : ℂ)).im =
      τ * ⟪intModeToEuclid k, v⟫_ℝ := by
  simp [Complex.mul_im]

private lemma bgkEigenfunction_denom_ne_zero {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {k : Fin d → ℤ} (hk : k ≠ 0) (hkc : ‖intModeToEuclid k‖ < criticalWaveNumber τ)
    (v : VelSpace d) :
    1 + (τ : ℂ) * (bgkEigenvalue ‖intModeToEuclid k‖ τ : ℂ) +
      Complex.I * (τ : ℂ) * (⟪intModeToEuclid k, v⟫_ℝ : ℂ) ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  rw [bgkEigenfunction_denom_re, Complex.zero_re] at hre
  linarith [one_add_tau_mul_bgkEigenvalue_pos hτ hk hkc]

/-- Square-integrability `MemLp (bgkEigenfunction d τ k) 2 (maxwellianWeightedVelMeasure d)`
in the subcritical regime $\|k\| < k_c(\tau)$. -/
theorem memLp_bgkEigenfunction {d : ℕ} {τ : ℝ} (hτ : 0 < τ) {k : Fin d → ℤ} (hk : k ≠ 0)
    (hkc : ‖intModeToEuclid k‖ < criticalWaveNumber τ) :
    MeasureTheory.MemLp (bgkEigenfunction d τ k) 2 (maxwellianWeightedVelMeasure d) := by
  set a : ℝ := 1 + τ * bgkEigenvalue ‖intModeToEuclid k‖ τ
  have ha : 0 < a := one_add_tau_mul_bgkEigenvalue_pos hτ hk hkc
  have hcont : Continuous (bgkEigenfunction d τ k) := by
    rw [bgkEigenfunction_def]
    refine (Complex.continuous_ofReal.comp (contDiff_standardMaxwellian d).continuous).div ?_
      (bgkEigenfunction_denom_ne_zero hτ hk hkc)
    exact continuous_const.add (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
  refine ((memLp_standardMaxwellian_two_weighted d).norm.const_mul a⁻¹).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
  have hre : a ≤ ‖1 + (τ : ℂ) * (bgkEigenvalue ‖intModeToEuclid k‖ τ : ℂ) +
      Complex.I * (τ : ℂ) * (⟪intModeToEuclid k, v⟫_ℝ : ℂ)‖ := by
    simpa [a, bgkEigenfunction_denom_re] using Complex.re_le_norm
      (1 + (τ : ℂ) * (bgkEigenvalue ‖intModeToEuclid k‖ τ : ℂ) +
        Complex.I * (τ : ℂ) * (⟪intModeToEuclid k, v⟫_ℝ : ℂ))
  rw [bgkEigenfunction_apply, norm_div]
  exact (mul_le_mul_of_nonneg_left (inv_anti₀ ha hre) (norm_nonneg _)).trans_eq (mul_comm _ _)

/-- The hydrodynamic eigenfunction viewed in `MaxwellianVelHilbert d`. -/
def bgkEigenfunctionLp {d : ℕ} {τ : ℝ} (hτ : 0 < τ) {k : Fin d → ℤ} (hk : k ≠ 0)
    (hkc : ‖intModeToEuclid k‖ < criticalWaveNumber τ) : MaxwellianVelHilbert d :=
  (memLp_bgkEigenfunction hτ hk hkc).toLp (bgkEigenfunction d τ k)

theorem coeFn_bgkEigenfunctionLp {d : ℕ} {τ : ℝ} (hτ : 0 < τ) {k : Fin d → ℤ} (hk : k ≠ 0)
    (hkc : ‖intModeToEuclid k‖ < criticalWaveNumber τ) :
    (bgkEigenfunctionLp hτ hk hkc : VelSpace d → ℂ) =ᵐ[maxwellianWeightedVelMeasure d]
      bgkEigenfunction d τ k :=
  (memLp_bgkEigenfunction hτ hk hkc).coeFn_toLp

theorem coeFn_bgkEigenfunctionLp_volume {d : ℕ} {τ : ℝ} (hτ : 0 < τ) {k : Fin d → ℤ}
    (hk : k ≠ 0) (hkc : ‖intModeToEuclid k‖ < criticalWaveNumber τ) :
    (bgkEigenfunctionLp hτ hk hkc : VelSpace d → ℂ) =ᵐ[volume] bgkEigenfunction d τ k :=
  (coeFn_bgkEigenfunctionLp hτ hk hkc).filter_mono
    (volume_absolutelyContinuous_maxwellianWeightedVelMeasure d).ae_le

/-- Domain membership `bgkEigenfunctionLp hτ hk hkc ∈ (bgkOp d τ k).domain`. -/
theorem mem_domain_bgkEigenfunctionLp {d : ℕ} {τ : ℝ} (hτ : 0 < τ) {k : Fin d → ℤ} (hk : k ≠ 0)
    (hkc : ‖intModeToEuclid k‖ < criticalWaveNumber τ) :
    bgkEigenfunctionLp hτ hk hkc ∈ (bgkOp d τ k).domain := by
  rw [mem_bgkOp_domain_iff]
  have ha : 0 < 1 + τ * bgkEigenvalue ‖intModeToEuclid k‖ τ :=
    one_add_tau_mul_bgkEigenvalue_pos hτ hk hkc
  have hm : AEStronglyMeasurable
      (fun v ↦ (⟪intModeToEuclid k, v⟫_ℝ : ℂ) * bgkEigenfunctionLp hτ hk hkc v)
      (maxwellianWeightedVelMeasure d) :=
    (Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable _)
  refine ((memLp_standardMaxwellian_two_weighted d).norm.const_mul τ⁻¹).mono' hm ?_
  filter_upwards [coeFn_bgkEigenfunctionLp hτ hk hkc] with v hv
  rw [hv, bgkEigenfunction_apply, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
  set D : ℂ := 1 + (τ : ℂ) * (bgkEigenvalue ‖intModeToEuclid k‖ τ : ℂ) +
    Complex.I * (τ : ℂ) * (⟪intModeToEuclid k, v⟫_ℝ : ℂ)
  have hDpos : 0 < ‖D‖ := norm_pos_iff.mpr (bgkEigenfunction_denom_ne_zero hτ hk hkc v)
  have him : |τ * ⟪intModeToEuclid k, v⟫_ℝ| ≤ ‖D‖ := by
    simpa [D, bgkEigenfunction_denom_im] using Complex.abs_im_le_norm D
  have hdiv : |⟪intModeToEuclid k, v⟫_ℝ| / ‖D‖ ≤ τ⁻¹ := by
    rw [div_le_iff₀ hDpos]
    calc |⟪intModeToEuclid k, v⟫_ℝ| = τ⁻¹ * |τ * ⟪intModeToEuclid k, v⟫_ℝ| := by
          rw [abs_mul, abs_of_pos hτ, inv_mul_cancel_left₀ hτ.ne']
      _ ≤ τ⁻¹ * ‖D‖ := mul_le_mul_of_nonneg_left him (inv_nonneg.mpr hτ.le)
  calc |⟪intModeToEuclid k, v⟫_ℝ| * (‖(standardMaxwellian d v : ℂ)‖ / ‖D‖)
      = (|⟪intModeToEuclid k, v⟫_ℝ| / ‖D‖) * ‖(standardMaxwellian d v : ℂ)‖ := by ring
    _ ≤ τ⁻¹ * ‖(standardMaxwellian d v : ℂ)‖ := mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)

/-- Unit mass normalization $\rho[\hat{e}(k, \cdot)] = 1$. -/
theorem velMassDensity_bgkEigenfunction {d : ℕ} {τ : ℝ} (hτ : 0 < τ) {k : Fin d → ℤ} (hk : k ≠ 0)
    (hkc : ‖intModeToEuclid k‖ < criticalWaveNumber τ) :
    velMassDensity (bgkEigenfunction d τ k) = 1 := by
  let ξ : VelSpace d := intModeToEuclid k
  have hξ : ξ ≠ 0 := mt intModeToEuclid_eq_zero_iff.mp hk
  have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let lam0 : ℝ := bgkEigenvalue ‖ξ‖ τ
  let ζ₀ : ℂ := bgkZetaCoord ‖ξ‖ τ (lam0 : ℂ)
  have hζ₀_eq : ζ₀ = plasmaDispersionRoot (τ * ‖ξ‖) := bgkZetaCoord_bgkEigenvalue hr.ne' hτ.ne'
  have hζ₀_im : 0 < ζ₀.im := by
    rw [hζ₀_eq, plasmaDispersionRoot_im_pos_iff (mul_pos hτ hr)]
    exact (lt_criticalWaveNumber_iff hτ).mp hkc
  let g : ℝ → ℂ := fun s ↦ (1 + (τ : ℂ) * (lam0 : ℂ) + Complex.I * (τ : ℂ) * (s : ℂ))⁻¹
  have hg_slice : ∀ w : ℝ, (Real.exp (-(w ^ 2 / 2)) : ℂ) * g (‖ξ‖ * w) =
      (Complex.I * ((τ * ‖ξ‖ : ℝ) : ℂ))⁻¹ *
        ((Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ₀)) := fun w ↦ by
    have hden : 1 + (τ : ℂ) * (lam0 : ℂ) + Complex.I * (τ : ℂ) * ((‖ξ‖ * w : ℝ) : ℂ) =
        Complex.I * ((τ * ‖ξ‖ : ℝ) : ℂ) * ((w : ℂ) - ζ₀) := by
      have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
      have hrc : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      calc 1 + (τ : ℂ) * (lam0 : ℂ) + Complex.I * (τ : ℂ) * ((‖ξ‖ * w : ℝ) : ℂ)
          = Complex.I * ((τ * ‖ξ‖ : ℝ) : ℂ) * (w : ℂ) -
              Complex.I ^ 2 * ((τ : ℂ) * (lam0 : ℂ) + 1) := by
            rw [Complex.I_sq]; push_cast; ring
        _ = Complex.I * ((τ * ‖ξ‖ : ℝ) : ℂ) * ((w : ℂ) - ζ₀) := by
            dsimp only [ζ₀, bgkZetaCoord]; push_cast; field_simp [hτc, hrc]
    dsimp only [g]
    rw [show -(w ^ 2 / 2) = -w ^ 2 / 2 by ring, hden, mul_inv, div_eq_mul_inv]
    ring
  have hg_int : Integrable (fun w : ℝ ↦ (Real.exp (-(w ^ 2 / 2)) : ℂ) * g (‖ξ‖ * w)) := by
    simp_rw [hg_slice]
    exact (integrable_cexp_neg_half_sq_div hζ₀_im.ne').const_mul _
  have he_eq : bgkEigenfunction d τ k = fun v ↦ (standardMaxwellian d v : ℂ) * g ⟪ξ, v⟫_ℝ := by
    ext v; rw [bgkEigenfunction_apply, div_eq_mul_inv]
  have hIτr : Complex.I * ((τ * ‖ξ‖ : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hτ hr).ne')
  rw [velMassDensity_def, he_eq, integral_standardMaxwellian_comp_inner hξ hg_int]
  simp_rw [hg_slice]
  rw [integral_const_mul, mul_left_comm, ← plasmaDispersionIntegral_apply,
    ← plasmaDispersion_eq_integral hζ₀_im.ne', hζ₀_eq,
    plasmaDispersion_plasmaDispersionRoot (mul_pos hτ hr) ((lt_criticalWaveNumber_iff hτ).mp hkc),
    inv_mul_cancel₀ hIτr]

/-- Unit mass normalization `velMassDensity (bgkEigenfunctionLp hτ hk hkc : VelSpace d → ℂ) = 1`.
-/
theorem velMassDensity_bgkEigenfunctionLp {d : ℕ} {τ : ℝ} (hτ : 0 < τ) {k : Fin d → ℤ}
    (hk : k ≠ 0) (hkc : ‖intModeToEuclid k‖ < criticalWaveNumber τ) :
    velMassDensity (bgkEigenfunctionLp hτ hk hkc : VelSpace d → ℂ) = 1 := by
  rw [velMassDensity_def, integral_congr_ae (coeFn_bgkEigenfunctionLp_volume hτ hk hkc),
    ← velMassDensity_def, velMassDensity_bgkEigenfunction hτ hk hkc]

theorem bgkEigenfunctionLp_ne_zero {d : ℕ} {τ : ℝ} (hτ : 0 < τ) {k : Fin d → ℤ} (hk : k ≠ 0)
    (hkc : ‖intModeToEuclid k‖ < criticalWaveNumber τ) :
    bgkEigenfunctionLp hτ hk hkc ≠ 0 := by
  intro h0
  have hd := velMassDensity_bgkEigenfunctionLp hτ hk hkc
  rw [velMassDensity_eq_inner_maxwellianVelLp, h0, inner_zero_right] at hd
  exact zero_ne_one hd

/-- **Eigenvalue equation**: $\mathcal{L}_k \hat{e}(k, \cdot) = \lambda(\|k\|, \tau)
\hat{e}(k, \cdot)$ for $k \neq 0$, $\tau > 0$, $\|k\| < k_c(\tau)$. -/
theorem bgkOp_bgkEigenfunctionLp {d : ℕ} {τ : ℝ} (hτ : 0 < τ) {k : Fin d → ℤ} (hk : k ≠ 0)
    (hkc : ‖intModeToEuclid k‖ < criticalWaveNumber τ) :
    bgkOp d τ k ⟨bgkEigenfunctionLp hτ hk hkc, mem_domain_bgkEigenfunctionLp hτ hk hkc⟩ =
      (bgkEigenvalue ‖intModeToEuclid k‖ τ : ℂ) • bgkEigenfunctionLp hτ hk hkc := by
  apply Lp.ext
  have h1 := coeFn_bgkOp_apply d τ k
    ⟨bgkEigenfunctionLp hτ hk hkc, mem_domain_bgkEigenfunctionLp hτ hk hkc⟩
  have h2 := Lp.coeFn_smul (bgkEigenvalue ‖intModeToEuclid k‖ τ : ℂ) (bgkEigenfunctionLp hτ hk hkc)
  have h3 := coeFn_bgkEigenfunctionLp hτ hk hkc
  filter_upwards [h1, h2, h3] with v hv1 hv2 hv3
  rw [hv1, hv2, Pi.smul_apply, smul_eq_mul, hv3, velMassDensity_bgkEigenfunctionLp hτ hk hkc,
    one_mul, bgkEigenfunction_apply]
  set D : ℂ := 1 + (τ : ℂ) * (bgkEigenvalue ‖intModeToEuclid k‖ τ : ℂ) +
    Complex.I * (τ : ℂ) * (⟪intModeToEuclid k, v⟫_ℝ : ℂ)
  have hD : D ≠ 0 := bgkEigenfunction_denom_ne_zero hτ hk hkc v
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  field_simp [hD, hτc]
  dsimp only [D]
  ring

/-! ### 3. Absence of Embedded Eigenvalues on $\mathrm{Re}\,z = -\tau^{-1}$ -/

private lemma exists_rot_measurePreserving {m : ℕ} {ξ : VelSpace (m + 1)} (hξ : ξ ≠ 0) :
    ∃ Φ : (Fin (m + 1) → ℝ) ≃ᵐ VelSpace (m + 1),
      MeasurePreserving Φ volume volume ∧
        (∀ y : Fin (m + 1) → ℝ, ⟪ξ, Φ y⟫_ℝ = ‖ξ‖ * y 0) ∧
        (∀ y : Fin (m + 1) → ℝ, ‖Φ y‖ ^ 2 = ∑ j : Fin (m + 1), (y j) ^ 2) := by
  let u₀ : VelSpace (m + 1) := ‖ξ‖⁻¹ • ξ
  have hnorm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
  have horth : Orthonormal ℝ
      (({(0 : Fin (m + 1))} : Set (Fin (m + 1))).domRestrict (fun _ ↦ u₀)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_singleton_iff] at hi hj
    subst hi hj
    simp [hnorm]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (ι := Fin (m + 1)) (by simp) horth
  let Φ := (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).trans
    b.repr.symm.toHomeomorph.toMeasurableEquiv
  refine ⟨Φ, b.repr.symm.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin (m + 1))),
    fun y ↦ ?_, fun y ↦ ?_⟩
  · have hξb : ξ = ‖ξ‖ • b 0 := by
      rw [hb 0 (Set.mem_singleton 0), smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hξ),
        one_smul]
    have hb_y : ⟪b 0, Φ y⟫_ℝ = y 0 := by
      simpa [Φ] using (b.repr_apply_apply (b.repr.symm (WithLp.toLp 2 y)) 0).symm
    conv_lhs => rw [hξb]
    rw [real_inner_smul_left, hb_y]
  · change ‖b.repr.symm (WithLp.toLp 2 y)‖ ^ 2 = _
    rw [b.repr.symm.norm_map, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp only [Real.norm_eq_abs, sq_abs]

private lemma not_integrable_standardMaxwellian_div_sq {m : ℕ} {ξ : VelSpace (m + 1)} (hξ : ξ ≠ 0)
    (ω : ℝ) :
    ¬ Integrable (fun v : VelSpace (m + 1) ↦
      standardMaxwellian (m + 1) v / (ω + ⟪ξ, v⟫_ℝ) ^ 2) := by
  intro hInt
  obtain ⟨Φ, hmp, hinner, hnorm⟩ := exists_rot_measurePreserving hξ
  let F : (Fin (m + 1) → ℝ) → ℝ := fun y ↦ standardMaxwellian (m + 1) (Φ y) / (ω + ‖ξ‖ * y 0) ^ 2
  have hF_int : Integrable F volume := by
    have hcomp := hmp.integrable_comp_emb Φ.measurableEmbedding |>.mpr hInt
    refine hcomp.congr (Eventually.of_forall fun y ↦ ?_)
    change standardMaxwellian (m + 1) (Φ y) / (ω + ⟪ξ, Φ y⟫_ℝ) ^ 2 = F y
    rw [hinner y]
  have hF_nn : ∀ y, 0 ≤ F y := fun y ↦
    div_nonneg (globalMaxwellian_pos one_pos one_pos 0 _).le (sq_nonneg _)
  let M : ℝ := ∫ y : Fin (m + 1) → ℝ, F y
  have hM_nn : 0 ≤ M := integral_nonneg hF_nn
  let w₀ : ℝ := -ω / ‖ξ‖
  let R : ℝ := |w₀| + 2
  let c₀ : ℝ := (2 * Real.pi) ^ (-((m + 1 : ℕ) : ℝ) / 2) *
    Real.exp (-((m + 1 : ℝ) * R ^ 2) / 2)
  have hc₀ : 0 < c₀ := by positivity
  have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let K₀ : ℝ := c₀ * (2 : ℝ) ^ m / (4 * ‖ξ‖ ^ 2)
  have hK₀ : 0 < K₀ := by positivity
  have hbound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → K₀ * ε⁻¹ ≤ M := fun ε hε0 hε1 ↦ by
    let Q : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ fun j : Fin (m + 1) ↦
      if j = 0 then Set.Icc (w₀ + ε) (w₀ + 2 * ε) else Set.Icc (-1 : ℝ) 1
    have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun j ↦ by
      split_ifs <;> exact measurableSet_Icc
    have hQ_vol : volume Q = ENNReal.ofReal (ε * (2 : ℝ) ^ m) := by
      dsimp only [Q]
      rw [volume_pi_pi, Fin.prod_univ_succ]
      have h0 : volume (if (0 : Fin (m + 1)) = 0 then Set.Icc (w₀ + ε) (w₀ + 2 * ε)
          else Set.Icc (-1 : ℝ) 1) = ENNReal.ofReal ε := by
        simp only [↓reduceIte, Real.volume_Icc]
        congr 1; ring
      have htail : (∏ i : Fin m, volume (if i.succ = 0 then Set.Icc (w₀ + ε) (w₀ + 2 * ε)
          else Set.Icc (-1 : ℝ) 1)) = ENNReal.ofReal ((2 : ℝ) ^ m) := by
        have hfac : ∀ i : Fin m, volume (if i.succ = 0 then Set.Icc (w₀ + ε) (w₀ + 2 * ε)
            else Set.Icc (-1 : ℝ) 1) = ENNReal.ofReal 2 := fun i ↦ by
          simp only [Fin.succ_ne_zero, ↓reduceIte, Real.volume_Icc]
          congr 1; norm_num
        simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2)]
      rw [h0, htail, ENNReal.ofReal_mul hε0.le]
    have hQ_ne_top : volume Q ≠ ⊤ := hQ_vol ▸ ENNReal.ofReal_ne_top
    have hQ_real : (volume Q).toReal = ε * (2 : ℝ) ^ m := by
      rw [hQ_vol, ENNReal.toReal_ofReal (by positivity)]
    have hconst : ∀ y ∈ Q, c₀ / (4 * ‖ξ‖ ^ 2 * ε ^ 2) ≤ F y := fun y hy ↦ by
      have hy0 : y 0 ∈ Set.Icc (w₀ + ε) (w₀ + 2 * ε) := by
        simpa [Q] using hy 0 (Set.mem_univ 0)
      have hy_den_pos : 0 < 4 * ‖ξ‖ ^ 2 * ε ^ 2 := by positivity
      have hy_sq_le : (ω + ‖ξ‖ * y 0) ^ 2 ≤ 4 * ‖ξ‖ ^ 2 * ε ^ 2 := by
        have hdiff : ω + ‖ξ‖ * y 0 = ‖ξ‖ * (y 0 - w₀) := by
          dsimp only [w₀]; field_simp [hξpos.ne']; ring
        have h1 : ε ≤ y 0 - w₀ := by linarith [hy0.1]
        have h2 : y 0 - w₀ ≤ 2 * ε := by linarith [hy0.2]
        rw [hdiff, mul_pow]
        have hsq : (y 0 - w₀) ^ 2 ≤ 4 * ε ^ 2 := by nlinarith
        nlinarith [sq_nonneg ‖ξ‖]
      have hcoord : ∀ j : Fin (m + 1), (y j) ^ 2 ≤ R ^ 2 := fun j ↦ by
        have hj : |y j| ≤ R := by
          by_cases h0 : j = 0
          · subst h0
            rw [abs_le]
            constructor
            · linarith [hy0.1, neg_le_abs w₀]
            · linarith [hy0.2, le_abs_self w₀]
          · have hyj : y j ∈ Set.Icc (-1 : ℝ) 1 := by
              simpa [Q, h0] using hy j (Set.mem_univ j)
            rw [abs_le]
            constructor <;> linarith [hyj.1, hyj.2, abs_nonneg w₀]
        simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (y j)]) hj
      have hnorm_le : ‖Φ y‖ ^ 2 ≤ (m + 1 : ℝ) * R ^ 2 := by
        rw [hnorm y]
        calc ∑ j : Fin (m + 1), (y j) ^ 2
            ≤ ∑ _j : Fin (m + 1), R ^ 2 := Finset.sum_le_sum fun j _ ↦ hcoord j
          _ = (m + 1 : ℝ) * R ^ 2 := by simp
      have hmax_ge : c₀ ≤ standardMaxwellian (m + 1) (Φ y) := by
        simp only [standardMaxwellian_apply, globalMaxwellian_apply, one_mul, mul_one, sub_zero]
        dsimp only [c₀]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        linarith
      dsimp only [F]
      have hden_pos : 0 < (ω + ‖ξ‖ * y 0) ^ 2 := by
        have heq : ω + ‖ξ‖ * y 0 = ‖ξ‖ * (y 0 - w₀) := by
          dsimp only [w₀]; field_simp [hξpos.ne']; ring
        rw [heq]
        exact sq_pos_of_pos (mul_pos hξpos (by linarith [hy0.1]))
      calc c₀ / (4 * ‖ξ‖ ^ 2 * ε ^ 2)
          ≤ standardMaxwellian (m + 1) (Φ y) / (4 * ‖ξ‖ ^ 2 * ε ^ 2) :=
            div_le_div_of_nonneg_right hmax_ge hy_den_pos.le
        _ ≤ standardMaxwellian (m + 1) (Φ y) / (ω + ‖ξ‖ * y 0) ^ 2 :=
            div_le_div_of_nonneg_left (globalMaxwellian_pos one_pos one_pos 0 _).le
              hden_pos hy_sq_le
    have hset := setIntegral_ge_of_const_le_real hQ_meas hQ_ne_top hconst hF_int.integrableOn
    have hle := setIntegral_le_integral (s := Q) hF_int (Eventually.of_forall hF_nn)
    rw [measureReal_def, hQ_real] at hset
    have heq : (c₀ / (4 * ‖ξ‖ ^ 2 * ε ^ 2)) * (ε * (2 : ℝ) ^ m) = K₀ * ε⁻¹ := by
      dsimp only [K₀]; field_simp [hε0.ne', hξpos.ne']
    rw [heq] at hset
    exact hset.trans hle
  let ε : ℝ := min 1 (K₀ / (2 * (M + 1)))
  have hε_pos : 0 < ε := lt_min one_pos (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_le2 : ε ≤ K₀ / (2 * (M + 1)) := min_le_right _ _
  have hmul : 2 * (M + 1) ≤ K₀ * ε⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hε_pos, mul_comm]
    rw [le_div_iff₀ (by positivity : 0 < 2 * (M + 1))] at hε_le2
    exact hε_le2
  linarith [hbound ε hε_pos hε_le1]

/-- For $k \neq 0$ and $\tau > 0$, the essential spectral line $\{z \in \mathbb{C} :
\mathrm{Re}\,z = -\tau^{-1}\}$ contains no eigenvalues of $\mathcal{L}_k$. -/
theorem not_mem_pointSpectrum_bgkOp_of_re_eq {d : ℕ} {τ : ℝ} (hτ : 0 < τ) {k : Fin d → ℤ}
    (hk : k ≠ 0) {z : ℂ} (hz : z.re = -τ⁻¹) :
    z ∉ (bgkOp d τ k).pointSpectrum := by
  intro hmem
  rw [LinearPMap.mem_pointSpectrum_iff] at hmem
  obtain ⟨f, hf0, hLf⟩ := hmem
  let ξ : VelSpace d := intModeToEuclid k
  have hξ : ξ ≠ 0 := mt intModeToEuclid_eq_zero_iff.mp hk
  let c : ℂ := velMassDensity (f : VelSpace d → ℂ)
  have hz_eq : z = -((τ : ℂ)⁻¹) + Complex.I * (z.im : ℂ) := by
    apply Complex.ext <;> simp [hz]
  have hae_eq : ∀ᵐ v ∂volume,
      Complex.I * ((z.im + ⟪ξ, v⟫_ℝ : ℝ) : ℂ) * (f : VelSpace d → ℂ) v =
        (τ : ℂ)⁻¹ * c * (standardMaxwellian d v : ℂ) := by
    have h1 := (coeFn_bgkOp_apply d τ k f).filter_mono
      (volume_absolutelyContinuous_maxwellianWeightedVelMeasure d).ae_le
    have h2 := (Lp.coeFn_smul z (f : MaxwellianVelHilbert d)).filter_mono
      (volume_absolutelyContinuous_maxwellianWeightedVelMeasure d).ae_le
    filter_upwards [h1, h2] with v hv1 hv2
    have hv_eq : -Complex.I * (⟪ξ, v⟫_ℝ : ℂ) * (f : VelSpace d → ℂ) v -
        (τ : ℂ)⁻¹ * ((f : VelSpace d → ℂ) v - c * (standardMaxwellian d v : ℂ)) =
        z * (f : VelSpace d → ℂ) v := by
      have hvv : ⇑(bgkOp d τ k f) v = ⇑(z • (f : MaxwellianVelHilbert d)) v := by rw [hLf]
      rw [hv1, hv2, Pi.smul_apply, smul_eq_mul] at hvv
      exact hvv
    rw [hz_eq] at hv_eq
    push_cast
    linear_combination -hv_eq
  by_cases hc : c = 0
  · have hae_zero : (f : VelSpace d → ℂ) =ᵐ[maxwellianWeightedVelMeasure d] 0 := by
      have hae_v := hae_eq.filter_mono
        (maxwellianWeightedVelMeasure_absolutelyContinuous d).ae_le
      have hae_hyp : ∀ᵐ v ∂maxwellianWeightedVelMeasure d, ⟪ξ, v⟫_ℝ ≠ -z.im := by
        rw [ae_iff]; simp only [not_not]
        exact hyperplane_inner_intModeToEuclid_measure_zero hk (-z.im)
      filter_upwards [hae_v, hae_hyp] with v hv hne
      rw [hc, mul_zero, zero_mul] at hv
      have hne1 : Complex.I * ((z.im + ⟪ξ, v⟫_ℝ : ℝ) : ℂ) ≠ 0 := by
        refine mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ?_)
        intro h0; exact hne (eq_neg_of_add_eq_zero_right h0)
      exact (mul_eq_zero.mp hv).resolve_left hne1
    exact hf0 (Lp.ext (hae_zero.trans (Lp.coeFn_zero ℂ 2 _).symm))
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (by rintro rfl; exact hk (Subsingleton.elim _ _))
    let F_sq : VelSpace (m + 1) → ℝ := fun v ↦ ‖(f : VelSpace (m + 1) → ℂ) v‖ ^ 2
    have hsq_μ : Integrable F_sq (maxwellianWeightedVelMeasure (m + 1)) :=
      (Lp.memLp (f : MaxwellianVelHilbert (m + 1))).norm.integrable_sq
    have hw : Measurable
        (fun v : VelSpace (m + 1) ↦ ENNReal.ofReal (standardMaxwellian (m + 1) v)⁻¹) :=
      (((contDiff_standardMaxwellian (m + 1)).continuous.inv₀
        fun v ↦ (globalMaxwellian_pos one_pos one_pos 0 v).ne').measurable).ennreal_ofReal
    have hsq_vol : Integrable (fun v : VelSpace (m + 1) ↦
        (standardMaxwellian (m + 1) v)⁻¹ * F_sq v) volume := by
      rw [maxwellianWeightedVelMeasure_def,
        integrable_withDensity_iff hw
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hsq_μ
      refine hsq_μ.congr (Eventually.of_forall fun v ↦ ?_)
      have hpos : 0 ≤ standardMaxwellian (m + 1) v :=
        (globalMaxwellian_pos one_pos one_pos 0 v).le
      dsimp only; rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hpos), mul_comm]
    have hae_hyp : ∀ᵐ v ∂volume, ⟪ξ, v⟫_ℝ ≠ -z.im := by
      rw [ae_iff]; simp only [not_not]
      exact hyperplane_inner_intModeToEuclid_volume_zero hk (-z.im)
    let A : ℝ := (τ⁻¹ * ‖c‖) ^ 2
    have hA_pos : 0 < A := by
      have : 0 < ‖c‖ := norm_pos_iff.mpr hc
      positivity
    have hdiv_int : Integrable (fun v : VelSpace (m + 1) ↦
        standardMaxwellian (m + 1) v / (z.im + ⟪ξ, v⟫_ℝ) ^ 2) volume := by
      refine (hsq_vol.const_mul A⁻¹).congr ?_
      filter_upwards [hae_eq, hae_hyp] with v hv hne
      have hne_sum : z.im + ⟪ξ, v⟫_ℝ ≠ 0 := fun h0 ↦ hne (eq_neg_of_add_eq_zero_right h0)
      have hnorm_sq := congrArg (fun w : ℂ ↦ ‖w‖ ^ 2) hv
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_inv, Real.norm_of_nonneg hτ.le, mul_pow, sq_abs] at hnorm_sq
      have hmax_ne : standardMaxwellian (m + 1) v ≠ 0 :=
        (globalMaxwellian_pos one_pos one_pos 0 v).ne'
      have hnorm_f : F_sq v =
          A * (standardMaxwellian (m + 1) v) ^ 2 / (z.im + ⟪ξ, v⟫_ℝ) ^ 2 := by
        dsimp only [F_sq, A]
        rw [eq_div_iff (pow_ne_zero 2 hne_sum)]
        calc ‖(f : VelSpace (m + 1) → ℂ) v‖ ^ 2 * (z.im + ⟪ξ, v⟫_ℝ) ^ 2
            = (z.im + ⟪ξ, v⟫_ℝ) ^ 2 * ‖(f : VelSpace (m + 1) → ℂ) v‖ ^ 2 := by ring
          _ = τ⁻¹ ^ 2 * ‖c‖ ^ 2 * standardMaxwellian (m + 1) v ^ 2 := hnorm_sq
          _ = (τ⁻¹ * ‖c‖) ^ 2 * standardMaxwellian (m + 1) v ^ 2 := by ring
      change A⁻¹ * ((standardMaxwellian (m + 1) v)⁻¹ * F_sq v) = _
      rw [hnorm_f]
      field_simp [hA_pos.ne', hmax_ne, hne_sum]
    exact not_integrable_standardMaxwellian_div_sq hξ z.im hdiv_int

end Papers.arxiv_2601_15259
end
end
