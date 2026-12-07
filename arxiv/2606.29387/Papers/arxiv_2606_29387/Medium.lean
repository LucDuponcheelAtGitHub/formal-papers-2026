module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Baris Basaran, "Dipole
   Diffusion Error in Thin Geometry: Optical Thickness Laws for Grid-Free Subsurface
   Scattering", arXiv:2606.29387 (v1), https://arxiv.org/abs/2606.29387v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Homogeneous Subsurface Scattering Media, Dipole and Multipole Profiles

Formalizes Section 2 and Table 1 of
Alpay and Basaran (`arXiv:2606.29387v1`).

## Main declarations

- `ScatteringMedium`: optical coefficients $(\sigma_a, \sigma_s, g, F_{dr})$ of a homogeneous
  strongly scattering medium with extrapolated boundary condition.
- `ScatteringMedium.dipoleReflectance`: semi-infinite dipole radial diffuse-reflectance profile
  $R_d(r)$ (Eq. (3)).
- `ScatteringMedium.multipoleReflectance`: finite-slab multipole radial diffuse-reflectance
  profile $R_d(r; T)$ (Eq. (4)).
- `ScatteringMedium.summable_multipoleSummand` and
  `ScatteringMedium.tendsto_multipoleReflectance_atTop`: convergence of the infinite image train
  and recovery of the semi-infinite dipole profile in the thick-slab limit $T \to \infty$.
- `marbleMedium`, `skinMedium`, `jadeMedium`, `denseDyeMedium`: canonical benchmark media from
  Table 1.

## Source correspondence

- `main.tex`, Section 2 (lines 281–340),
  Equations (1), (2), (3), (4), and `table_media.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_29387

open Filter Topology

/-- Optical and boundary parameters of a homogeneous subsurface scattering medium:
absorption $\sigma_a > 0$, scattering $\sigma_s > 0$, Henyey--Greenstein anisotropy
$g \in (-1, 1)$, and diffuse Fresnel reflectance $F_{dr} \in [0, 1)$. -/
@[ext]
structure ScatteringMedium where
  /-- Absorption coefficient $\sigma_a > 0$. -/
  sigmaA : ℝ
  /-- Scattering coefficient $\sigma_s > 0$. -/
  sigmaS : ℝ
  /-- Henyey--Greenstein phase anisotropy $g \in (-1, 1)$. -/
  anisotropy : ℝ
  /-- Diffuse Fresnel boundary reflectance $F_{dr} \in [0, 1)$. -/
  fresnelReflectance : ℝ
  /-- Positivity of absorption $\sigma_a > 0$. -/
  sigmaA_pos : 0 < sigmaA
  /-- Positivity of scattering $\sigma_s > 0$. -/
  sigmaS_pos : 0 < sigmaS
  /-- Lower bound $g > -1$ on phase anisotropy. -/
  anisotropy_gt_neg_one : -1 < anisotropy
  /-- Upper bound $g < 1$ on phase anisotropy. -/
  anisotropy_lt_one : anisotropy < 1
  /-- Nonnegativity of diffuse Fresnel reflectance $F_{dr} \ge 0$. -/
  fresnelReflectance_nonneg : 0 ≤ fresnelReflectance
  /-- Sub-unit diffuse Fresnel reflectance $F_{dr} < 1$. -/
  fresnelReflectance_lt_one : fresnelReflectance < 1

namespace ScatteringMedium

variable (m : ScatteringMedium)

/-- Reduced scattering coefficient $\sigma_s' = \sigma_s (1 - g)$. -/
@[expose] def sigmaSPrime : ℝ := m.sigmaS * (1 - m.anisotropy)

theorem sigmaSPrime_def : m.sigmaSPrime = m.sigmaS * (1 - m.anisotropy) := rfl

@[simp]
theorem sigmaSPrime_pos : 0 < m.sigmaSPrime :=
  mul_pos m.sigmaS_pos (sub_pos.mpr m.anisotropy_lt_one)

/-- Total extinction coefficient $\sigma_t = \sigma_a + \sigma_s$. -/
@[expose] def sigmaT : ℝ := m.sigmaA + m.sigmaS

theorem sigmaT_def : m.sigmaT = m.sigmaA + m.sigmaS := rfl

@[simp]
theorem sigmaT_pos : 0 < m.sigmaT := add_pos m.sigmaA_pos m.sigmaS_pos

/-- Reduced extinction coefficient $\sigma_t' = \sigma_a + \sigma_s'$. -/
@[expose] def sigmaTPrime : ℝ := m.sigmaA + m.sigmaSPrime

theorem sigmaTPrime_def : m.sigmaTPrime = m.sigmaA + m.sigmaSPrime := rfl

@[simp]
theorem sigmaTPrime_pos : 0 < m.sigmaTPrime := add_pos m.sigmaA_pos m.sigmaSPrime_pos

/-- Reduced single-scattering albedo $\alpha' = \sigma_s' / \sigma_t'$. -/
@[expose] def alphaPrime : ℝ := m.sigmaSPrime / m.sigmaTPrime

theorem alphaPrime_def : m.alphaPrime = m.sigmaSPrime / m.sigmaTPrime := rfl

@[simp]
theorem alphaPrime_pos : 0 < m.alphaPrime :=
  div_pos m.sigmaSPrime_pos m.sigmaTPrime_pos

theorem alphaPrime_lt_one : m.alphaPrime < 1 := by
  rw [alphaPrime_def, div_lt_one m.sigmaTPrime_pos, sigmaTPrime_def]
  linarith [m.sigmaA_pos]

/-- Classical diffusion constant $D = \frac{1}{3\sigma_t'}$. -/
@[expose] def diffusionCoeff : ℝ := 1 / (3 * m.sigmaTPrime)

theorem diffusionCoeff_def : m.diffusionCoeff = 1 / (3 * m.sigmaTPrime) := rfl

@[simp]
theorem diffusionCoeff_pos : 0 < m.diffusionCoeff :=
  one_div_pos.mpr (mul_pos (by norm_num) m.sigmaTPrime_pos)

/-- Screening constant $c = \sigma_a / D = 3\sigma_a\sigma_t'$ of the modified Helmholtz
operator $\nabla^2 \phi - c \phi = -f$. -/
@[expose] def screeningConst : ℝ := 3 * m.sigmaA * m.sigmaTPrime

theorem screeningConst_def : m.screeningConst = 3 * m.sigmaA * m.sigmaTPrime := rfl

theorem screeningConst_eq_div : m.screeningConst = m.sigmaA / m.diffusionCoeff := by
  rw [screeningConst_def, diffusionCoeff_def]
  field_simp

@[simp]
theorem screeningConst_pos : 0 < m.screeningConst :=
  mul_pos (mul_pos (by norm_num) m.sigmaA_pos) m.sigmaTPrime_pos

/-- Effective transport coefficient $\kappa = \sqrt{c} = \sqrt{3\sigma_a\sigma_t'}$. -/
@[expose] def transportCoeff : ℝ := Real.sqrt m.screeningConst

theorem transportCoeff_def : m.transportCoeff = Real.sqrt m.screeningConst := rfl

@[simp]
theorem transportCoeff_pos : 0 < m.transportCoeff :=
  Real.sqrt_pos.mpr m.screeningConst_pos

@[simp]
theorem transportCoeff_sq : m.transportCoeff ^ 2 = m.screeningConst :=
  Real.sq_sqrt m.screeningConst_pos.le

/-- Diffusion length $\ell_d = 1 / \kappa = 1 / \sqrt{3\sigma_a\sigma_t'}$. -/
@[expose] def diffusionLength : ℝ := 1 / m.transportCoeff

theorem diffusionLength_def : m.diffusionLength = 1 / m.transportCoeff := rfl

@[simp]
theorem diffusionLength_pos : 0 < m.diffusionLength :=
  one_div_pos.mpr m.transportCoeff_pos

@[simp]
theorem transportCoeff_mul_diffusionLength : m.transportCoeff * m.diffusionLength = 1 :=
  mul_one_div_cancel m.transportCoeff_pos.ne'

@[simp]
theorem diffusionLength_mul_transportCoeff : m.diffusionLength * m.transportCoeff = 1 :=
  one_div_mul_cancel m.transportCoeff_pos.ne'

/-- Extrapolated-boundary factor $A = (1 + F_{dr}) / (1 - F_{dr})$. -/
@[expose] def boundaryFactor : ℝ := (1 + m.fresnelReflectance) / (1 - m.fresnelReflectance)

theorem boundaryFactor_def :
    m.boundaryFactor = (1 + m.fresnelReflectance) / (1 - m.fresnelReflectance) := rfl

theorem one_le_boundaryFactor : 1 ≤ m.boundaryFactor := by
  rw [boundaryFactor_def, one_le_div (sub_pos.mpr m.fresnelReflectance_lt_one)]
  linarith [m.fresnelReflectance_nonneg]

@[simp]
theorem boundaryFactor_pos : 0 < m.boundaryFactor :=
  lt_of_lt_of_le zero_lt_one m.one_le_boundaryFactor

/-- Extrapolated-boundary offset $z_b = 2 A D$. -/
@[expose] def extrapolationDist : ℝ := 2 * m.boundaryFactor * m.diffusionCoeff

theorem extrapolationDist_def :
    m.extrapolationDist = 2 * m.boundaryFactor * m.diffusionCoeff := rfl

@[simp]
theorem extrapolationDist_pos : 0 < m.extrapolationDist :=
  mul_pos (mul_pos (by norm_num) m.boundaryFactor_pos) m.diffusionCoeff_pos

/-- Depth $z_r = 1 / \sigma_t'$ of the primary point source below the surface. -/
@[expose] def realSourceDepth : ℝ := 1 / m.sigmaTPrime

theorem realSourceDepth_def : m.realSourceDepth = 1 / m.sigmaTPrime := rfl

@[simp]
theorem realSourceDepth_pos : 0 < m.realSourceDepth :=
  one_div_pos.mpr m.sigmaTPrime_pos

/-- Depth $z_v = z_r + 2 z_b$ of the mirror virtual source in the semi-infinite dipole. -/
@[expose] def virtualSourceDepth : ℝ := m.realSourceDepth + 2 * m.extrapolationDist

theorem virtualSourceDepth_def :
    m.virtualSourceDepth = m.realSourceDepth + 2 * m.extrapolationDist := rfl

@[simp]
theorem virtualSourceDepth_pos : 0 < m.virtualSourceDepth :=
  add_pos m.realSourceDepth_pos (mul_pos (by norm_num) m.extrapolationDist_pos)

/-- Dimensionless optical depth $\kappa z_r = \sqrt{3(1 - \alpha')}$ of the primary source. -/
theorem transportCoeff_mul_realSourceDepth :
    m.transportCoeff * m.realSourceDepth = Real.sqrt (3 * (1 - m.alphaPrime)) := by
  have h1 : 1 - m.alphaPrime = m.sigmaA / m.sigmaTPrime := by
    rw [alphaPrime_def, sigmaTPrime_def]
    have hst : m.sigmaA + m.sigmaSPrime ≠ 0 := m.sigmaTPrime_pos.ne'
    field_simp
    ring
  rw [h1]
  have hsq : (m.transportCoeff * m.realSourceDepth) ^ 2 = 3 * (m.sigmaA / m.sigmaTPrime) := by
    rw [mul_pow, m.transportCoeff_sq, screeningConst_def, realSourceDepth_def]
    have hst : m.sigmaTPrime ≠ 0 := m.sigmaTPrime_pos.ne'
    field_simp
  rw [← hsq, Real.sqrt_sq (mul_nonneg m.transportCoeff_pos.le m.realSourceDepth_pos.le)]

/-- Exitant radiant exitance $M = \phi / (2 A)$ from boundary fluence $\phi$. -/
@[expose] def radiantExitance (phi : ℝ) : ℝ := phi / (2 * m.boundaryFactor)

theorem radiantExitance_def (phi : ℝ) :
    m.radiantExitance phi = phi / (2 * m.boundaryFactor) := rfl

/-- Lambertian diffuse exitant radiance $L_o = (1 - F_{dr}) \phi / (2 \pi A)$. -/
@[expose] def diffuseRadiance (phi : ℝ) : ℝ :=
  (1 - m.fresnelReflectance) * phi / (2 * Real.pi * m.boundaryFactor)

theorem diffuseRadiance_def (phi : ℝ) :
    m.diffuseRadiance phi =
      (1 - m.fresnelReflectance) * phi / (2 * Real.pi * m.boundaryFactor) := rfl

/-- Single point-source radial kernel
$z (\kappa d + 1) \frac{e^{-\kappa d}}{d^3}$ with $d = \sqrt{r^2 + z^2}$. -/
@[expose] def dipoleTerm (κ z r : ℝ) : ℝ :=
  let d := Real.sqrt (r ^ 2 + z ^ 2)
  z * (κ * d + 1) * Real.exp (-κ * d) / d ^ 3

theorem dipoleTerm_def (κ z r : ℝ) :
    dipoleTerm κ z r =
      z * (κ * Real.sqrt (r ^ 2 + z ^ 2) + 1) *
        Real.exp (-κ * Real.sqrt (r ^ 2 + z ^ 2)) / Real.sqrt (r ^ 2 + z ^ 2) ^ 3 := rfl

theorem dipoleTerm_pos {κ z : ℝ} (hκ : 0 < κ) (hz : 0 < z) (r : ℝ) :
    0 < dipoleTerm κ z r := by
  have hd : 0 < Real.sqrt (r ^ 2 + z ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [dipoleTerm_def]
  positivity

/-- Semi-infinite dipole radial diffuse-reflectance profile $R_d(r)$ (Eq. (3)). -/
@[expose] def dipoleReflectance (r : ℝ) : ℝ :=
  (m.alphaPrime / (4 * Real.pi)) *
    (dipoleTerm m.transportCoeff m.realSourceDepth r +
      dipoleTerm m.transportCoeff m.virtualSourceDepth r)

theorem dipoleReflectance_def (r : ℝ) :
    m.dipoleReflectance r =
      (m.alphaPrime / (4 * Real.pi)) *
        (dipoleTerm m.transportCoeff m.realSourceDepth r +
          dipoleTerm m.transportCoeff m.virtualSourceDepth r) := rfl

theorem dipoleReflectance_pos (r : ℝ) : 0 < m.dipoleReflectance r := by
  rw [dipoleReflectance_def]
  have h1 : 0 < m.alphaPrime / (4 * Real.pi) :=
    div_pos m.alphaPrime_pos (mul_pos (by norm_num) Real.pi_pos)
  exact mul_pos h1
    (add_pos (dipoleTerm_pos m.transportCoeff_pos m.realSourceDepth_pos r)
      (dipoleTerm_pos m.transportCoeff_pos m.virtualSourceDepth_pos r))

/-- Real image source depth $z_{r,i} = 2i(T + 2z_b) + z_r$ in a slab of thickness $T$. -/
@[expose] def multipoleRealDepth (T : ℝ) (i : ℤ) : ℝ :=
  2 * (i : ℝ) * (T + 2 * m.extrapolationDist) + m.realSourceDepth

theorem multipoleRealDepth_def (T : ℝ) (i : ℤ) :
    m.multipoleRealDepth T i = 2 * (i : ℝ) * (T + 2 * m.extrapolationDist) + m.realSourceDepth :=
  rfl

/-- Virtual image source depth $z_{v,i} = 2i(T + 2z_b) - z_r - 2z_b$ in a slab of thickness $T$. -/
@[expose] def multipoleVirtualDepth (T : ℝ) (i : ℤ) : ℝ :=
  2 * (i : ℝ) * (T + 2 * m.extrapolationDist) - m.realSourceDepth - 2 * m.extrapolationDist

theorem multipoleVirtualDepth_def (T : ℝ) (i : ℤ) :
    m.multipoleVirtualDepth T i =
      2 * (i : ℝ) * (T + 2 * m.extrapolationDist) - m.realSourceDepth - 2 * m.extrapolationDist :=
  rfl

/-- Signed $i$-th image-dipole contribution to $R_d(r; T)$ before scaling by $\alpha'/(4\pi)$. -/
@[expose] def multipoleSummand (T r : ℝ) (i : ℤ) : ℝ :=
  dipoleTerm m.transportCoeff (m.multipoleRealDepth T i) r -
    dipoleTerm m.transportCoeff (m.multipoleVirtualDepth T i) r

theorem multipoleSummand_def (T r : ℝ) (i : ℤ) :
    m.multipoleSummand T r i =
      dipoleTerm m.transportCoeff (m.multipoleRealDepth T i) r -
        dipoleTerm m.transportCoeff (m.multipoleVirtualDepth T i) r := rfl

/-- The $i = 0$ term of the multipole series equals the semi-infinite dipole kernel. -/
theorem multipoleSummand_zero_eq (T r : ℝ) :
    m.multipoleSummand T r 0 =
      dipoleTerm m.transportCoeff m.realSourceDepth r +
        dipoleTerm m.transportCoeff m.virtualSourceDepth r := by
  rw [multipoleSummand_def, multipoleRealDepth_def, multipoleVirtualDepth_def,
    virtualSourceDepth_def]
  simp only [Int.cast_zero, mul_zero, zero_mul, zero_add, zero_sub, dipoleTerm_def]
  have hsq : r ^ 2 + (-m.realSourceDepth - 2 * m.extrapolationDist) ^ 2 =
      r ^ 2 + (m.realSourceDepth + 2 * m.extrapolationDist) ^ 2 := by ring
  rw [hsq]
  ring

/-- Finite-slab multipole radial diffuse-reflectance profile $R_d(r; T)$
(Eq. (4)). -/
@[expose] def multipoleReflectance (T r : ℝ) : ℝ :=
  (m.alphaPrime / (4 * Real.pi)) * ∑' i : ℤ, m.multipoleSummand T r i

theorem multipoleReflectance_def (T r : ℝ) :
    m.multipoleReflectance T r =
      (m.alphaPrime / (4 * Real.pi)) * ∑' i : ℤ, m.multipoleSummand T r i := rfl

private lemma abs_dipoleTerm_le {κ z r : ℝ} (hκ : 0 < κ) (hz : z ≠ 0) :
    |dipoleTerm κ z r| ≤ (κ * |z| + 1) / |z| ^ 2 * Real.exp (-κ * |z|) := by
  have hz_pos : 0 < |z| := abs_pos.mpr hz
  have hd_ge : |z| ≤ Real.sqrt (r ^ 2 + z ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hd_pos : 0 < Real.sqrt (r ^ 2 + z ^ 2) := lt_of_lt_of_le hz_pos hd_ge
  rw [dipoleTerm_def, abs_div, abs_mul, abs_mul, abs_pow, abs_of_pos hd_pos,
    abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : 0 < κ * Real.sqrt (r ^ 2 + z ^ 2) + 1)]
  have h1 : |z| * (κ * Real.sqrt (r ^ 2 + z ^ 2) + 1) / Real.sqrt (r ^ 2 + z ^ 2) ^ 3 ≤
      (κ * |z| + 1) / |z| ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hcube : |z| ^ 3 ≤ Real.sqrt (r ^ 2 + z ^ 2) ^ 3 :=
      pow_le_pow_left₀ hz_pos.le hd_ge 3
    have hmul : |z| ^ 3 * Real.sqrt (r ^ 2 + z ^ 2) ≤ |z| * Real.sqrt (r ^ 2 + z ^ 2) ^ 3 := by
      calc
        |z| ^ 3 * Real.sqrt (r ^ 2 + z ^ 2)
          = |z| * (|z| ^ 2 * Real.sqrt (r ^ 2 + z ^ 2)) := by ring
        _ ≤ |z| * (Real.sqrt (r ^ 2 + z ^ 2) ^ 2 * Real.sqrt (r ^ 2 + z ^ 2)) := by
            gcongr
        _ = |z| * Real.sqrt (r ^ 2 + z ^ 2) ^ 3 := by ring
    calc
      |z| * (κ * Real.sqrt (r ^ 2 + z ^ 2) + 1) * |z| ^ 2
        = κ * (|z| ^ 3 * Real.sqrt (r ^ 2 + z ^ 2)) + |z| ^ 3 := by ring
      _ ≤ κ * (|z| * Real.sqrt (r ^ 2 + z ^ 2) ^ 3) + Real.sqrt (r ^ 2 + z ^ 2) ^ 3 := by
          gcongr
      _ = (κ * |z| + 1) * Real.sqrt (r ^ 2 + z ^ 2) ^ 3 := by ring
  have h2 : Real.exp (-κ * Real.sqrt (r ^ 2 + z ^ 2)) ≤ Real.exp (-κ * |z|) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc
    |z| * (κ * Real.sqrt (r ^ 2 + z ^ 2) + 1) * Real.exp (-κ * Real.sqrt (r ^ 2 + z ^ 2)) /
        Real.sqrt (r ^ 2 + z ^ 2) ^ 3
      = (|z| * (κ * Real.sqrt (r ^ 2 + z ^ 2) + 1) / Real.sqrt (r ^ 2 + z ^ 2) ^ 3) *
          Real.exp (-κ * Real.sqrt (r ^ 2 + z ^ 2)) := by ring
    _ ≤ (κ * |z| + 1) / |z| ^ 2 * Real.exp (-κ * |z|) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)

private lemma nat_geom_summable_of_pos {α : ℝ} (hα : 0 < α) :
    Summable (fun n : ℕ ↦ Real.exp (-α * (n : ℝ))) := by
  have h : (fun n : ℕ ↦ Real.exp (-α * (n : ℝ))) = fun n : ℕ ↦ (Real.exp (-α)) ^ n := by
    ext n
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [h]
  exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))

private lemma nat_linear_exp_summable_of_pos {α : ℝ} (hα : 0 < α) :
    Summable (fun n : ℕ ↦ (n : ℝ) * Real.exp (-α * (n : ℝ))) := by
  have h : (fun n : ℕ ↦ (n : ℝ) * Real.exp (-α * (n : ℝ))) =
      fun n : ℕ ↦ (n : ℝ) * (Real.exp (-α)) ^ n := by
    ext n
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [h]
  have hr : ‖Real.exp (-α)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  simpa using summable_pow_mul_geometric_of_norm_lt_one (r := Real.exp (-α)) 1 hr

private lemma dipoleTerm_shift_bound {κ L z₀ r : ℝ} {n : ℕ} (hκ : 0 < κ) (hL : 0 < L) (hz0 : 0 < z₀)
    (hzn : 0 < 2 * (n : ℝ) * L + z₀) :
    dipoleTerm κ (2 * (n : ℝ) * L + z₀) r ≤
      ((κ * (2 * L) / z₀ ^ 2) * ((n : ℝ) * Real.exp (-(κ * (2 * L)) * (n : ℝ))) +
        ((κ * z₀ + 1) / z₀ ^ 2) * Real.exp (-(κ * (2 * L)) * (n : ℝ))) * Real.exp (-κ * z₀) := by
  have h_abs : |dipoleTerm κ (2 * (n : ℝ) * L + z₀) r| =
      dipoleTerm κ (2 * (n : ℝ) * L + z₀) r :=
    abs_of_pos (dipoleTerm_pos hκ hzn r)
  have hle := abs_dipoleTerm_le (r := r) hκ hzn.ne'
  rw [h_abs, abs_of_pos hzn] at hle
  have hnum : 0 ≤ κ * (2 * (n : ℝ) * L + z₀) + 1 := by positivity
  have hsq : z₀ ^ 2 ≤ (2 * (n : ℝ) * L + z₀) ^ 2 := by
    have : 0 ≤ 2 * (n : ℝ) * L := by positivity
    nlinarith
  have hfrac : (κ * (2 * (n : ℝ) * L + z₀) + 1) / (2 * (n : ℝ) * L + z₀) ^ 2 ≤
      (κ * (2 * (n : ℝ) * L + z₀) + 1) / z₀ ^ 2 :=
    div_le_div_of_nonneg_left hnum (sq_pos_of_pos hz0) hsq
  have hexp : Real.exp (-κ * (2 * (n : ℝ) * L + z₀)) =
      Real.exp (-(κ * (2 * L)) * (n : ℝ)) * Real.exp (-κ * z₀) := by
    rw [← Real.exp_add]
    ring_nf
  calc
    dipoleTerm κ (2 * (n : ℝ) * L + z₀) r
      ≤ (κ * (2 * (n : ℝ) * L + z₀) + 1) / (2 * (n : ℝ) * L + z₀) ^ 2 *
          Real.exp (-κ * (2 * (n : ℝ) * L + z₀)) := hle
    _ ≤ (κ * (2 * (n : ℝ) * L + z₀) + 1) / z₀ ^ 2 *
          Real.exp (-κ * (2 * (n : ℝ) * L + z₀)) :=
        mul_le_mul_of_nonneg_right hfrac (Real.exp_pos _).le
    _ = ((κ * (2 * L) / z₀ ^ 2) * ((n : ℝ) * Real.exp (-(κ * (2 * L)) * (n : ℝ))) +
          ((κ * z₀ + 1) / z₀ ^ 2) * Real.exp (-(κ * (2 * L)) * (n : ℝ))) * Real.exp (-κ * z₀) := by
        rw [hexp]
        ring

private lemma dipoleTerm_shift_summable {κ L z₀ : ℝ} (hκ : 0 < κ) (hL : 0 < L)
    (hz : ∀ n : ℕ, 0 < 2 * (n : ℝ) * L + z₀) (r : ℝ) :
    Summable (fun n : ℕ ↦ dipoleTerm κ (2 * (n : ℝ) * L + z₀) r) := by
  have hz0 : 0 < z₀ := by simpa using hz 0
  have h_lin : Summable (fun n : ℕ ↦ (n : ℝ) * Real.exp (-(κ * (2 * L)) * (n : ℝ))) :=
    nat_linear_exp_summable_of_pos (by positivity)
  have h_geo : Summable (fun n : ℕ ↦ Real.exp (-(κ * (2 * L)) * (n : ℝ))) :=
    nat_geom_summable_of_pos (by positivity)
  have hdom : Summable (fun n : ℕ ↦
      ((κ * (2 * L) / z₀ ^ 2) * ((n : ℝ) * Real.exp (-(κ * (2 * L)) * (n : ℝ))) +
        ((κ * z₀ + 1) / z₀ ^ 2) * Real.exp (-(κ * (2 * L)) * (n : ℝ))) * Real.exp (-κ * z₀)) :=
    ((h_lin.mul_left _).add (h_geo.mul_left _)).mul_right _
  exact Summable.of_nonneg_of_le
    (g := fun n : ℕ ↦ dipoleTerm κ (2 * (n : ℝ) * L + z₀) r)
    (f := fun n : ℕ ↦
      ((κ * (2 * L) / z₀ ^ 2) * ((n : ℝ) * Real.exp (-(κ * (2 * L)) * (n : ℝ))) +
        ((κ * z₀ + 1) / z₀ ^ 2) * Real.exp (-(κ * (2 * L)) * (n : ℝ))) * Real.exp (-κ * z₀))
    (fun n ↦ (dipoleTerm_pos hκ (hz n) r).le)
    (fun n ↦ dipoleTerm_shift_bound hκ hL hz0 (hz n))
    hdom

private lemma dipoleTerm_neg_eq (κ z r : ℝ) :
    dipoleTerm κ (-z) r = -dipoleTerm κ z r := by
  simp only [dipoleTerm_def, neg_sq]
  ring

private lemma realSourceDepth_lt_two_mul_slab {T : ℝ} (hT : 0 < T) :
    m.realSourceDepth < 2 * T + 2 * m.extrapolationDist := by
  rw [realSourceDepth_def, extrapolationDist_def, diffusionCoeff_def]
  have hst : 0 < m.sigmaTPrime := m.sigmaTPrime_pos
  have hA : 1 ≤ m.boundaryFactor := m.one_le_boundaryFactor
  have h3st : 0 < 3 * m.sigmaTPrime := by positivity
  have h1 : 1 / m.sigmaTPrime < 2 * (2 * m.boundaryFactor * (1 / (3 * m.sigmaTPrime))) := by
    have : 2 * (2 * m.boundaryFactor * (1 / (3 * m.sigmaTPrime))) =
        (4 * m.boundaryFactor) / (3 * m.sigmaTPrime) := by ring
    rw [this, div_lt_div_iff₀ hst h3st]
    nlinarith
  linarith

/-- The multipole image-dipole series converges absolutely for every slab thickness $T > 0$
and radius $r \in \mathbb{R}$. -/
theorem summable_multipoleSummand {T : ℝ} (hT : 0 < T) (r : ℝ) :
    Summable (m.multipoleSummand T r) := by
  have hL : 0 < T + 2 * m.extrapolationDist := by linarith [m.extrapolationDist_pos]
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · -- n ≥ 0
    have h1 : Summable (fun n : ℕ ↦ dipoleTerm m.transportCoeff (m.multipoleRealDepth T n) r) := by
      simpa only [multipoleRealDepth_def, Int.cast_natCast] using
        dipoleTerm_shift_summable m.transportCoeff_pos hL
          (fun n ↦ by
            have : 0 ≤ 2 * (n : ℝ) * (T + 2 * m.extrapolationDist) := by positivity
            linarith [m.realSourceDepth_pos]) r
    have h2 : Summable (fun n : ℕ ↦
        -dipoleTerm m.transportCoeff (m.multipoleVirtualDepth T n) r) := by
      rw [← summable_nat_add_iff 1]
      have h2' : (fun n : ℕ ↦ -dipoleTerm m.transportCoeff
            (m.multipoleVirtualDepth T ((n + 1 : ℕ) : ℤ)) r) =
          fun n : ℕ ↦ -dipoleTerm m.transportCoeff
            (2 * (n : ℝ) * (T + 2 * m.extrapolationDist) +
              (2 * T + 2 * m.extrapolationDist - m.realSourceDepth)) r := by
        ext n
        rw [multipoleVirtualDepth_def, Int.cast_natCast]
        push_cast
        congr 2
        ring
      rw [h2']
      refine Summable.neg (dipoleTerm_shift_summable m.transportCoeff_pos hL (fun n ↦ ?_) r)
      have hzr := m.realSourceDepth_lt_two_mul_slab hT
      have : 0 ≤ 2 * (n : ℝ) * (T + 2 * m.extrapolationDist) := by positivity
      linarith
    simpa only [multipoleSummand_def, sub_eq_add_neg] using h1.add h2
  · -- -(n : ℤ) for n ≥ 0
    have h1 : Summable (fun n : ℕ ↦
        dipoleTerm m.transportCoeff (m.multipoleRealDepth T (-(n : ℤ))) r) := by
      have h1' : (fun n : ℕ ↦
          dipoleTerm m.transportCoeff (m.multipoleRealDepth T (-(n : ℤ))) r) =
          fun n : ℕ ↦ -dipoleTerm m.transportCoeff
            (2 * (n : ℝ) * (T + 2 * m.extrapolationDist) - m.realSourceDepth) r := by
        ext n
        have harg : m.multipoleRealDepth T (-(n : ℤ)) =
            -(2 * (n : ℝ) * (T + 2 * m.extrapolationDist) - m.realSourceDepth) := by
          rw [multipoleRealDepth_def, Int.cast_neg, Int.cast_natCast]
          ring
        rw [harg, dipoleTerm_neg_eq]
      rw [h1', ← summable_nat_add_iff 1]
      have hshift : (fun n : ℕ ↦
          -dipoleTerm m.transportCoeff
            (2 * ((n + 1 : ℕ) : ℝ) * (T + 2 * m.extrapolationDist) - m.realSourceDepth) r) =
          fun n : ℕ ↦ -dipoleTerm m.transportCoeff
            (2 * (n : ℝ) * (T + 2 * m.extrapolationDist) +
              (2 * T + 4 * m.extrapolationDist - m.realSourceDepth)) r := by
        ext n
        push_cast
        congr 2
        ring
      rw [hshift]
      refine Summable.neg (dipoleTerm_shift_summable m.transportCoeff_pos hL (fun n ↦ ?_) r)
      have hzr := m.realSourceDepth_lt_two_mul_slab hT
      have : 0 ≤ 2 * (n : ℝ) * (T + 2 * m.extrapolationDist) := by positivity
      linarith [m.extrapolationDist_pos]
    have h2 : Summable (fun n : ℕ ↦
        -dipoleTerm m.transportCoeff (m.multipoleVirtualDepth T (-(n : ℤ))) r) := by
      have h2' : (fun n : ℕ ↦
          -dipoleTerm m.transportCoeff (m.multipoleVirtualDepth T (-(n : ℤ))) r) =
          fun n : ℕ ↦ dipoleTerm m.transportCoeff
            (2 * (n : ℝ) * (T + 2 * m.extrapolationDist) +
              (m.realSourceDepth + 2 * m.extrapolationDist)) r := by
        ext n
        have harg : -m.multipoleVirtualDepth T (-(n : ℤ)) =
            2 * (n : ℝ) * (T + 2 * m.extrapolationDist) +
              (m.realSourceDepth + 2 * m.extrapolationDist) := by
          rw [multipoleVirtualDepth_def, Int.cast_neg, Int.cast_natCast]
          ring
        rw [← dipoleTerm_neg_eq, harg]
      rw [h2']
      exact dipoleTerm_shift_summable m.transportCoeff_pos hL
        (fun n ↦ by
          have : 0 ≤ 2 * (n : ℝ) * (T + 2 * m.extrapolationDist) := by positivity
          linarith [m.realSourceDepth_pos, m.extrapolationDist_pos]) r
    simpa only [multipoleSummand_def, sub_eq_add_neg] using h1.add h2

private def intCasesEquiv : ℕ ⊕ ℕ ≃ ℤ where
  toFun
    | Sum.inl n => Int.ofNat n
    | Sum.inr n => Int.negSucc n
  invFun
    | Int.ofNat n => Sum.inl n
    | Int.negSucc n => Sum.inr n
  left_inv := by rintro (n | n) <;> rfl
  right_inv := by rintro (n | n) <;> rfl

private lemma tsum_int_split {f : ℤ → ℝ} (hf : Summable f) :
    ∑' i : ℤ, f i = f 0 + ∑' n : ℕ, (f ((n : ℤ) + 1) + f (-((n : ℤ) + 1))) := by
  have hf_sum : Summable (fun s : ℕ ⊕ ℕ ↦ f (intCasesEquiv s)) :=
    (Equiv.summable_iff intCasesEquiv).mpr hf
  have hf_inl : Summable (fun n : ℕ ↦ f (Int.ofNat n)) :=
    hf_sum.comp_injective Sum.inl_injective
  have hf_inr : Summable (fun n : ℕ ↦ f (Int.negSucc n)) :=
    hf_sum.comp_injective Sum.inr_injective
  have hf_pos : Summable (fun n : ℕ ↦ f ((n : ℤ) + 1)) := by
    have h1 : Summable (fun n : ℕ ↦ f (Int.ofNat (n + 1))) :=
      (summable_nat_add_iff 1).mpr hf_inl
    simpa only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one] using h1
  have hf_neg : Summable (fun n : ℕ ↦ f (-((n : ℤ) + 1))) := by
    simpa only [Int.negSucc_eq] using hf_inr
  rw [← Equiv.tsum_eq intCasesEquiv f, hf_inl.tsum_sum hf_inr]
  simp only [intCasesEquiv, Equiv.coe_fn_mk]
  rw [hf_inl.tsum_eq_zero_add]
  have h_pos_eq : ∑' n : ℕ, f (Int.ofNat (n + 1)) = ∑' n : ℕ, f ((n : ℤ) + 1) := by
    congr 1
  have h_neg_eq : ∑' n : ℕ, f (Int.negSucc n) = ∑' n : ℕ, f (-((n : ℤ) + 1)) := by
    congr 1
  rw [h_pos_eq, h_neg_eq, add_assoc, ← hf_pos.tsum_add hf_neg]
  rfl

private lemma abs_dipoleTerm_shift_tail_le {κ L z₀ r : ℝ} (hκ : 0 < κ) (hL : 0 < L)
    (hz₀ : L ≤ z₀) (n : ℕ) :
    |dipoleTerm κ (2 * (n : ℝ) * L + z₀) r| ≤
      ((κ * (2 * L) + 1) / L ^ 2) *
        (Real.exp (-κ * L) * (Real.exp (-(κ * (2 * L)))) ^ n) := by
  have hz_ge : L ≤ 2 * (n : ℝ) * L + z₀ := by
    have : 0 ≤ 2 * (n : ℝ) * L := by positivity
    linarith
  have hz_pos : 0 < 2 * (n : ℝ) * L + z₀ := lt_of_lt_of_le hL hz_ge
  have hle := abs_dipoleTerm_le (r := r) hκ hz_pos.ne'
  rw [abs_of_pos hz_pos] at hle
  have h1 : (κ * (2 * (n : ℝ) * L + z₀) + 1) / (2 * (n : ℝ) * L + z₀) ^ 2 ≤
      (κ * (2 * L) + 1) / L ^ 2 := by
    have hsplit : (κ * (2 * (n : ℝ) * L + z₀) + 1) / (2 * (n : ℝ) * L + z₀) ^ 2 =
        κ / (2 * (n : ℝ) * L + z₀) + 1 / (2 * (n : ℝ) * L + z₀) ^ 2 := by
      have hz_ne : 2 * (n : ℝ) * L + z₀ ≠ 0 := hz_pos.ne'
      field_simp
    rw [hsplit]
    have ha : κ / (2 * (n : ℝ) * L + z₀) ≤ κ / L :=
      div_le_div_of_nonneg_left hκ.le hL hz_ge
    have hb : 1 / (2 * (n : ℝ) * L + z₀) ^ 2 ≤ 1 / L ^ 2 :=
      div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hL) (sq_le_sq' (by linarith) hz_ge)
    calc
      κ / (2 * (n : ℝ) * L + z₀) + 1 / (2 * (n : ℝ) * L + z₀) ^ 2
        ≤ κ / L + 1 / L ^ 2 := add_le_add ha hb
      _ = (κ * L + 1) / L ^ 2 := by
          have hL0 : L ≠ 0 := hL.ne'
          field_simp
      _ ≤ (κ * (2 * L) + 1) / L ^ 2 :=
          div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg L)
  have h2 : Real.exp (-κ * (2 * (n : ℝ) * L + z₀)) ≤
      Real.exp (-κ * L) * (Real.exp (-(κ * (2 * L)))) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  have h_nn : 0 ≤ (κ * (2 * L) + 1) / L ^ 2 := by
    have : 0 ≤ κ * (2 * L) + 1 := by positivity
    exact div_nonneg this (sq_nonneg L)
  exact le_trans hle (mul_le_mul h1 h2 (Real.exp_pos _).le h_nn)

/-- As the slab thickness $T \to \infty$, the multipole reflectance profile $R_d(r; T)$
converges pointwise to the semi-infinite dipole profile $R_d(r)$ (Eq. (4)). -/
theorem tendsto_multipoleReflectance_atTop (r : ℝ) :
    Tendsto (fun T ↦ m.multipoleReflectance T r) atTop (𝓝 (m.dipoleReflectance r)) := by
  have h_coeff : m.dipoleReflectance r =
      (m.alphaPrime / (4 * Real.pi)) *
        (dipoleTerm m.transportCoeff m.realSourceDepth r +
          dipoleTerm m.transportCoeff m.virtualSourceDepth r) :=
    m.dipoleReflectance_def r
  rw [h_coeff]
  refine Tendsto.const_mul _ ?_
  have h_bound : ∀ᶠ T in atTop,
      ‖(∑' i : ℤ, m.multipoleSummand T r i) -
        (dipoleTerm m.transportCoeff m.realSourceDepth r +
          dipoleTerm m.transportCoeff m.virtualSourceDepth r)‖ ≤
        4 * ((m.transportCoeff * (2 * (T + 2 * m.extrapolationDist)) + 1) /
          (T + 2 * m.extrapolationDist) ^ 2) *
          (Real.exp (-m.transportCoeff * (T + 2 * m.extrapolationDist)) /
            (1 - Real.exp (-m.transportCoeff * (2 * (T + 2 * m.extrapolationDist))))) := by
    filter_upwards [eventually_gt_atTop (max 1 m.realSourceDepth)] with T hT_big
    have hT : 0 < T :=
      lt_of_lt_of_le zero_lt_one (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hT_big))
    have hT_zr : m.realSourceDepth < T := lt_of_le_of_lt (le_max_right _ _) hT_big
    have hsum := m.summable_multipoleSummand hT r
    rw [tsum_int_split hsum, m.multipoleSummand_zero_eq T r, add_sub_cancel_left]
    set L := T + 2 * m.extrapolationDist
    have hL : 0 < L := by dsimp only [L]; linarith [m.extrapolationDist_pos]
    let C0 := 4 * ((m.transportCoeff * (2 * L) + 1) / L ^ 2)
    let q0 := Real.exp (-(m.transportCoeff * (2 * L)))
    have hq0_nonneg : 0 ≤ q0 := (Real.exp_pos _).le
    have hq0_lt_one : q0 < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [m.transportCoeff_pos])
    have h_dom : HasSum (fun n : ℕ ↦ C0 * Real.exp (-m.transportCoeff * L) * q0 ^ n)
        (C0 * Real.exp (-m.transportCoeff * L) / (1 - q0)) := by
      simpa only [div_eq_mul_inv] using
        (hasSum_geometric_of_lt_one hq0_nonneg hq0_lt_one).mul_left
          (C0 * Real.exp (-m.transportCoeff * L))
    have h_each : ∀ n : ℕ,
        |m.multipoleSummand T r ((n : ℤ) + 1) + m.multipoleSummand T r (-((n : ℤ) + 1))| ≤
          C0 * Real.exp (-m.transportCoeff * L) * q0 ^ n := by
      intro n
      rw [multipoleSummand_def, multipoleSummand_def]
      have harg1 : m.multipoleRealDepth T ((n : ℤ) + 1) =
          2 * (n : ℝ) * L + (2 * L + m.realSourceDepth) := by
        rw [multipoleRealDepth_def]; push_cast; dsimp only [L]; ring
      have harg2 : m.multipoleVirtualDepth T ((n : ℤ) + 1) =
          2 * (n : ℝ) * L + (2 * L - m.realSourceDepth - 2 * m.extrapolationDist) := by
        rw [multipoleVirtualDepth_def]; push_cast; dsimp only [L]; ring
      have harg3 : m.multipoleRealDepth T (-((n : ℤ) + 1)) =
          -(2 * (n : ℝ) * L + (2 * L - m.realSourceDepth)) := by
        rw [multipoleRealDepth_def]; push_cast; dsimp only [L]; ring
      have harg4 : m.multipoleVirtualDepth T (-((n : ℤ) + 1)) =
          -(2 * (n : ℝ) * L + (2 * L + m.realSourceDepth + 2 * m.extrapolationDist)) := by
        rw [multipoleVirtualDepth_def]; push_cast; dsimp only [L]; ring
      rw [harg1, harg2, harg3, harg4, dipoleTerm_neg_eq, dipoleTerm_neg_eq]
      have hb1 := abs_dipoleTerm_shift_tail_le (z₀ := 2 * L + m.realSourceDepth) (r := r)
        m.transportCoeff_pos hL (by linarith [m.realSourceDepth_pos]) n
      have hb2 := abs_dipoleTerm_shift_tail_le
        (z₀ := 2 * L - m.realSourceDepth - 2 * m.extrapolationDist) (r := r)
        m.transportCoeff_pos hL (by dsimp only [L]; linarith [m.extrapolationDist_pos]) n
      have hb3 := abs_dipoleTerm_shift_tail_le (z₀ := 2 * L - m.realSourceDepth) (r := r)
        m.transportCoeff_pos hL (by dsimp only [L]; linarith [m.extrapolationDist_pos]) n
      have hb4 := abs_dipoleTerm_shift_tail_le
        (z₀ := 2 * L + m.realSourceDepth + 2 * m.extrapolationDist) (r := r)
        m.transportCoeff_pos hL (by linarith [m.realSourceDepth_pos, m.extrapolationDist_pos]) n
      have h_tri :
          |dipoleTerm m.transportCoeff (2 * (n : ℝ) * L + (2 * L + m.realSourceDepth)) r -
            dipoleTerm m.transportCoeff
              (2 * (n : ℝ) * L + (2 * L - m.realSourceDepth - 2 * m.extrapolationDist)) r +
            (-dipoleTerm m.transportCoeff (2 * (n : ℝ) * L + (2 * L - m.realSourceDepth)) r -
              -dipoleTerm m.transportCoeff
                (2 * (n : ℝ) * L + (2 * L + m.realSourceDepth + 2 * m.extrapolationDist)) r)| ≤
          |dipoleTerm m.transportCoeff (2 * (n : ℝ) * L + (2 * L + m.realSourceDepth)) r| +
            |dipoleTerm m.transportCoeff
              (2 * (n : ℝ) * L + (2 * L - m.realSourceDepth - 2 * m.extrapolationDist)) r| +
            |dipoleTerm m.transportCoeff (2 * (n : ℝ) * L + (2 * L - m.realSourceDepth)) r| +
            |dipoleTerm m.transportCoeff
              (2 * (n : ℝ) * L + (2 * L + m.realSourceDepth + 2 * m.extrapolationDist)) r| := by
        linarith [abs_add_le
          (dipoleTerm m.transportCoeff (2 * (n : ℝ) * L + (2 * L + m.realSourceDepth)) r -
            dipoleTerm m.transportCoeff
              (2 * (n : ℝ) * L + (2 * L - m.realSourceDepth - 2 * m.extrapolationDist)) r)
          (-dipoleTerm m.transportCoeff (2 * (n : ℝ) * L + (2 * L - m.realSourceDepth)) r -
            -dipoleTerm m.transportCoeff
              (2 * (n : ℝ) * L + (2 * L + m.realSourceDepth + 2 * m.extrapolationDist)) r),
          abs_sub
            (dipoleTerm m.transportCoeff (2 * (n : ℝ) * L + (2 * L + m.realSourceDepth)) r)
            (dipoleTerm m.transportCoeff
              (2 * (n : ℝ) * L + (2 * L - m.realSourceDepth - 2 * m.extrapolationDist)) r),
          abs_sub
            (-dipoleTerm m.transportCoeff (2 * (n : ℝ) * L + (2 * L - m.realSourceDepth)) r)
            (-dipoleTerm m.transportCoeff
              (2 * (n : ℝ) * L + (2 * L + m.realSourceDepth + 2 * m.extrapolationDist)) r),
          abs_neg (dipoleTerm m.transportCoeff (2 * (n : ℝ) * L + (2 * L - m.realSourceDepth)) r),
          abs_neg (dipoleTerm m.transportCoeff
            (2 * (n : ℝ) * L + (2 * L + m.realSourceDepth + 2 * m.extrapolationDist)) r)]
      calc
        |dipoleTerm m.transportCoeff (2 * (n : ℝ) * L + (2 * L + m.realSourceDepth)) r -
            dipoleTerm m.transportCoeff
              (2 * (n : ℝ) * L + (2 * L - m.realSourceDepth - 2 * m.extrapolationDist)) r +
            (-dipoleTerm m.transportCoeff (2 * (n : ℝ) * L + (2 * L - m.realSourceDepth)) r -
              -dipoleTerm m.transportCoeff
                (2 * (n : ℝ) * L + (2 * L + m.realSourceDepth + 2 * m.extrapolationDist)) r)|
          ≤ |dipoleTerm m.transportCoeff (2 * (n : ℝ) * L + (2 * L + m.realSourceDepth)) r| +
              |dipoleTerm m.transportCoeff
                (2 * (n : ℝ) * L + (2 * L - m.realSourceDepth - 2 * m.extrapolationDist)) r| +
              |dipoleTerm m.transportCoeff (2 * (n : ℝ) * L + (2 * L - m.realSourceDepth)) r| +
              |dipoleTerm m.transportCoeff
                (2 * (n : ℝ) * L + (2 * L + m.realSourceDepth + 2 * m.extrapolationDist)) r| :=
              h_tri
        _ ≤ C0 * Real.exp (-m.transportCoeff * L) * q0 ^ n := by
              dsimp only [C0, q0]
              linarith
    have h_abs_summable : Summable (fun n : ℕ ↦
        |m.multipoleSummand T r ((n : ℤ) + 1) + m.multipoleSummand T r (-((n : ℤ) + 1))|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) h_each h_dom.summable
    have h_norm_le :
        ‖∑' n : ℕ, (m.multipoleSummand T r ((n : ℤ) + 1) +
          m.multipoleSummand T r (-((n : ℤ) + 1)))‖ ≤
        ∑' n : ℕ, |m.multipoleSummand T r ((n : ℤ) + 1) +
          m.multipoleSummand T r (-((n : ℤ) + 1))| := by
      have h_nn_sum : Summable (fun n : ℕ ↦
          ‖m.multipoleSummand T r ((n : ℤ) + 1) +
            m.multipoleSummand T r (-((n : ℤ) + 1))‖) := by
        simpa only [Real.norm_eq_abs] using h_abs_summable
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm h_nn_sum
    calc
      ‖∑' n : ℕ, (m.multipoleSummand T r ((n : ℤ) + 1) +
          m.multipoleSummand T r (-((n : ℤ) + 1)))‖
        ≤ ∑' n : ℕ, |m.multipoleSummand T r ((n : ℤ) + 1) +
            m.multipoleSummand T r (-((n : ℤ) + 1))| := h_norm_le
      _ ≤ ∑' n : ℕ, C0 * Real.exp (-m.transportCoeff * L) * q0 ^ n :=
          Summable.tsum_le_tsum h_each h_abs_summable h_dom.summable
      _ = C0 * Real.exp (-m.transportCoeff * L) / (1 - q0) := h_dom.tsum_eq
      _ = 4 * ((m.transportCoeff * (2 * L) + 1) / L ^ 2) *
            (Real.exp (-m.transportCoeff * L) /
              (1 - Real.exp (-m.transportCoeff * (2 * L)))) := by
          dsimp only [C0, q0]
          ring
  refine tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) h_bound ?_))
  have hL_tendsto : Tendsto (fun T ↦ T + 2 * m.extrapolationDist) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_id
  have h_pref : Tendsto (fun T ↦
      4 * ((m.transportCoeff * (2 * (T + 2 * m.extrapolationDist)) + 1) /
        (T + 2 * m.extrapolationDist) ^ 2)) atTop (𝓝 0) := by
    have h1 : (fun T ↦
        4 * ((m.transportCoeff * (2 * (T + 2 * m.extrapolationDist)) + 1) /
          (T + 2 * m.extrapolationDist) ^ 2)) =
        fun T ↦ 8 * m.transportCoeff * (T + 2 * m.extrapolationDist)⁻¹ +
          4 * ((T + 2 * m.extrapolationDist) ^ 2)⁻¹ := by
      ext T
      field_simp
      ring
    rw [h1]
    have h_inv1 : Tendsto (fun T ↦ (T + 2 * m.extrapolationDist)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hL_tendsto
    have h_inv2 : Tendsto (fun T ↦ ((T + 2 * m.extrapolationDist) ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa only [inv_pow, zero_pow two_ne_zero] using h_inv1.pow 2
    simpa using (h_inv1.const_mul (8 * m.transportCoeff)).add (h_inv2.const_mul 4)
  have h_exp_num : Tendsto (fun T ↦ Real.exp (-m.transportCoeff * (T + 2 * m.extrapolationDist)))
      atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr m.transportCoeff_pos) hL_tendsto
  have h_exp_den : Tendsto (fun T ↦
      1 - Real.exp (-m.transportCoeff * (2 * (T + 2 * m.extrapolationDist)))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun T ↦
        Real.exp (-m.transportCoeff * (2 * (T + 2 * m.extrapolationDist)))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr m.transportCoeff_pos)
        (Tendsto.const_mul_atTop (by norm_num) hL_tendsto)
    simpa using tendsto_const_nhds.sub h0
  simpa using h_pref.mul (h_exp_num.div h_exp_den one_ne_zero)

end ScatteringMedium

/-- Benchmark marble medium from Table 1:
$\sigma_a = 0.0021\,\mathrm{mm}^{-1}$, $\sigma_s = 2.62\,\mathrm{mm}^{-1}$, $g = 0$,
$F_{dr} = 0.56$. -/
def marbleMedium : ScatteringMedium where
  sigmaA := 21 / 10000
  sigmaS := 262 / 100
  anisotropy := 0
  fresnelReflectance := 56 / 100
  sigmaA_pos := by norm_num
  sigmaS_pos := by norm_num
  anisotropy_gt_neg_one := by norm_num
  anisotropy_lt_one := by norm_num
  fresnelReflectance_nonneg := by norm_num
  fresnelReflectance_lt_one := by norm_num

/-- Benchmark skin medium from Table 1:
$\sigma_a = 0.013\,\mathrm{mm}^{-1}$, $\sigma_s = 1.09\,\mathrm{mm}^{-1}$, $g = 0$,
$F_{dr} = 0.49$. -/
def skinMedium : ScatteringMedium where
  sigmaA := 13 / 1000
  sigmaS := 109 / 100
  anisotropy := 0
  fresnelReflectance := 49 / 100
  sigmaA_pos := by norm_num
  sigmaS_pos := by norm_num
  anisotropy_gt_neg_one := by norm_num
  anisotropy_lt_one := by norm_num
  fresnelReflectance_nonneg := by norm_num
  fresnelReflectance_lt_one := by norm_num

/-- Benchmark jade medium from Table 1:
$\sigma_a = 0.005\,\mathrm{mm}^{-1}$, $\sigma_s = 1.20\,\mathrm{mm}^{-1}$, $g = 0$,
$F_{dr} = 0.56$. -/
def jadeMedium : ScatteringMedium where
  sigmaA := 5 / 1000
  sigmaS := 120 / 100
  anisotropy := 0
  fresnelReflectance := 56 / 100
  sigmaA_pos := by norm_num
  sigmaS_pos := by norm_num
  anisotropy_gt_neg_one := by norm_num
  anisotropy_lt_one := by norm_num
  fresnelReflectance_nonneg := by norm_num
  fresnelReflectance_lt_one := by norm_num

/-- Benchmark dense-dye medium from Table 1:
$\sigma_a = 0.30\,\mathrm{mm}^{-1}$, $\sigma_s = 7.00\,\mathrm{mm}^{-1}$, $g = 0$,
$F_{dr} = 0.42$. -/
def denseDyeMedium : ScatteringMedium where
  sigmaA := 30 / 100
  sigmaS := 7
  anisotropy := 0
  fresnelReflectance := 42 / 100
  sigmaA_pos := by norm_num
  sigmaS_pos := by norm_num
  anisotropy_gt_neg_one := by norm_num
  anisotropy_lt_one := by norm_num
  fresnelReflectance_nonneg := by norm_num
  fresnelReflectance_lt_one := by norm_num

end Papers.arxiv_2606_29387
