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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2606_29387.SlabLaws
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Slab Diffuse Transmittance, Thickness-Corrected Dipole, and Hybrid Routing

Formalizes Proposition 2 (Eq. (8)), the thickness-corrected
dipole scaling factor $\kappa(\tau) = R(\tau\ell_d)/R_\infty$ (Section 4),
and the illumination-angle hybrid estimator selector (Section 5.3)
of Alpay and Basaran (`arXiv:2606.29387v1`).

## Main declarations

- `ScatteringMedium.farFaceBoundaryFactor`: boundary attenuation factor $p = e^{-4\kappa z_b}$.
- `ScatteringMedium.slabTransmittance` and
  `ScatteringMedium.integral_multipoleTransmittance_eq_slabTransmittance`: closed-form finite-slab
  diffuse transmittance $\mathrm{Tr}(T)$ (Eq. (8)) and its derivation from the far-face
  multipole image series via Lemma 1 (`flux_identity`).
- `ScatteringMedium.slabTransmittance_isBigO` and
  `ScatteringMedium.slabAlbedoDeficit_isBigO_sq_slabTransmittance`: single-pass $e^{-\tau}$
  asymptotic law for transmittance contrasted with the round-trip $e^{-2\tau}$ reflectance-error
  rate.
- `ScatteringMedium.thicknessCorrectionRatio` and
  `ScatteringMedium.tendsto_thicknessCorrectionRatio_atTop`: per-pixel albedo correction
  $\kappa(\tau) = R(\tau\ell_d) / R_\infty \in (0, 1)$ approaching $1$ as $\tau \to \infty$.
- `SubsurfaceEstimatorBranch` and `selectHybridEstimator`: illumination-based per-pixel dispatch
  between grid-free Walk on Spheres ($\mathbf{n}\cdot\mathbf{l} < 0$) and the thickness-corrected
  dipole ($\mathbf{n}\cdot\mathbf{l} \ge 0$).

## Source correspondence

- `main.tex`, Proposition 2 (lines 521–555, Eq. (8)), Section 4 (lines 677–688), and
  Section 5.3 (lines 887–893).

## Formalization Notes

- In Proposition 2 (`integral_multipoleTransmittance_eq_slabTransmittance`),
  `main.tex` implicitly assumes the physical slab-thickness condition $T > z_r$ (the primary
  first-scattering source lies inside the slab $(0, T)$, giving $T - z_{r,0} = T - z_r > 0$).
  For $0 < T < z_r$ the $i = 0$ real-source depth flips sign ($T - z_r < 0$), and for $T = z_r$
  the source lies on the far face ($T - z_r = 0$); in both regimes the multipole far-face flux
  integral is strictly smaller than `slabTransmittance T`, as proved in
  `integral_multipoleTransmittance_eq_of_lt_realSourceDepth` and
  `integral_multipoleTransmittance_eq_of_eq_realSourceDepth`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_29387

open Asymptotics Filter MeasureTheory Set Topology

namespace ScatteringMedium

variable (m : ScatteringMedium)

/-- Far-face extrapolated boundary attenuation factor $p = e^{-4\kappa z_b}$
(Eq. (8)). -/
@[expose] def farFaceBoundaryFactor : ℝ :=
  Real.exp (-4 * m.transportCoeff * m.extrapolationDist)

theorem farFaceBoundaryFactor_def :
    m.farFaceBoundaryFactor = Real.exp (-4 * m.transportCoeff * m.extrapolationDist) := rfl

@[simp]
theorem farFaceBoundaryFactor_pos : 0 < m.farFaceBoundaryFactor := Real.exp_pos _

theorem farFaceBoundaryFactor_lt_one : m.farFaceBoundaryFactor < 1 :=
  Real.exp_lt_one_iff.mpr (by nlinarith [m.transportCoeff_pos, m.extrapolationDist_pos])

theorem slabImageRatio_eq_exp_mul_farFaceBoundaryFactor (T : ℝ) :
    m.slabImageRatio T =
      Real.exp (-2 * (m.transportCoeff * T)) * m.farFaceBoundaryFactor := by
  rw [slabImageRatio_def, farFaceBoundaryFactor_def, ← Real.exp_add]
  congr 1
  ring

/-- Closed-form diffuse transmittance
$$\mathrm{Tr}(T) = \frac{\alpha'}{2}\,e^{-\kappa T}\,
\frac{(1/a - b) + p(1/b - a)}{1 - q}$$
of a homogeneous slab of thickness $T$ (Eq. (8)). -/
@[expose] def slabTransmittance (T : ℝ) : ℝ :=
  let a := m.realImageFactor
  let b := m.virtualImageFactor
  let p := m.farFaceBoundaryFactor
  let q := m.slabImageRatio T
  (m.alphaPrime / 2) * Real.exp (-m.transportCoeff * T) *
    (((1 / a - b) + p * (1 / b - a)) / (1 - q))

theorem slabTransmittance_def (T : ℝ) :
    m.slabTransmittance T =
      (m.alphaPrime / 2) * Real.exp (-m.transportCoeff * T) *
        (((1 / m.realImageFactor - m.virtualImageFactor) +
            m.farFaceBoundaryFactor * (1 / m.virtualImageFactor - m.realImageFactor)) /
          (1 - m.slabImageRatio T)) := rfl

/-- Positivity of the slab diffuse transmittance $\mathrm{Tr}(T) > 0$ for every $T > 0$. -/
theorem slabTransmittance_pos {T : ℝ} (hT : 0 < T) : 0 < m.slabTransmittance T := by
  rw [slabTransmittance_def]
  have ha_pos : 0 < m.realImageFactor := m.realImageFactor_pos
  have ha_lt_one : m.realImageFactor < 1 := m.realImageFactor_lt_one
  have hb_pos : 0 < m.virtualImageFactor := m.virtualImageFactor_pos
  have hb_lt_one : m.virtualImageFactor < 1 := m.virtualImageFactor_lt_one
  have h1 : 0 < 1 / m.realImageFactor - m.virtualImageFactor := by
    have : 1 < 1 / m.realImageFactor := (one_lt_div ha_pos).mpr ha_lt_one
    linarith
  have h2 : 0 < 1 / m.virtualImageFactor - m.realImageFactor := by
    have : 1 < 1 / m.virtualImageFactor := (one_lt_div hb_pos).mpr hb_lt_one
    linarith
  have hq : 0 < 1 - m.slabImageRatio T := sub_pos.mpr (m.slabImageRatio_lt_one hT)
  exact mul_pos (mul_pos (div_pos m.alphaPrime_pos (by norm_num)) (Real.exp_pos _))
    (div_pos (add_pos h1 (mul_pos m.farFaceBoundaryFactor_pos h2)) hq)

/-- Signed depth $T - z_{r,i}$ of the $i$-th real image source measured from the far face
$z = T$. -/
@[expose] def multipoleFarRealDepth (T : ℝ) (i : ℤ) : ℝ := T - m.multipoleRealDepth T i

theorem multipoleFarRealDepth_def (T : ℝ) (i : ℤ) :
    m.multipoleFarRealDepth T i = T - m.multipoleRealDepth T i := rfl

/-- Signed depth $T - z_{v,i}$ of the $i$-th virtual image source measured from the far face
$z = T$. -/
@[expose] def multipoleFarVirtualDepth (T : ℝ) (i : ℤ) : ℝ := T - m.multipoleVirtualDepth T i

theorem multipoleFarVirtualDepth_def (T : ℝ) (i : ℤ) :
    m.multipoleFarVirtualDepth T i = T - m.multipoleVirtualDepth T i := rfl

/-- $i$-th image-dipole radial flux summand across the far face $z = T$. -/
@[expose] def multipoleTransmittanceSummand (T r : ℝ) (i : ℤ) : ℝ :=
  dipoleTerm m.transportCoeff (m.multipoleFarRealDepth T i) r -
    dipoleTerm m.transportCoeff (m.multipoleFarVirtualDepth T i) r

theorem multipoleTransmittanceSummand_def (T r : ℝ) (i : ℤ) :
    m.multipoleTransmittanceSummand T r i =
      dipoleTerm m.transportCoeff (m.multipoleFarRealDepth T i) r -
        dipoleTerm m.transportCoeff (m.multipoleFarVirtualDepth T i) r := rfl

/-- Finite-slab multipole radial diffuse-transmittance profile $T_d(r; T)$ across the far face
$z = T$ (proof of Proposition 2, Eq. (8)). -/
@[expose] def multipoleTransmittance (T r : ℝ) : ℝ :=
  (m.alphaPrime / (4 * Real.pi)) * ∑' i : ℤ, m.multipoleTransmittanceSummand T r i

theorem multipoleTransmittance_def (T r : ℝ) :
    m.multipoleTransmittance T r =
      (m.alphaPrime / (4 * Real.pi)) * ∑' i : ℤ, m.multipoleTransmittanceSummand T r i := rfl

private lemma realSourceDepth_lt_two_mul_extrapolationDist :
    m.realSourceDepth < 2 * m.extrapolationDist := by
  rw [realSourceDepth_def, extrapolationDist_def, diffusionCoeff_def]
  have hA : 1 ≤ m.boundaryFactor := m.one_le_boundaryFactor
  have hst : 0 < m.sigmaTPrime := m.sigmaTPrime_pos
  have h1 : 1 / m.sigmaTPrime < 4 * (1 / (3 * m.sigmaTPrime)) := by
    have : 1 / m.sigmaTPrime = 3 * (1 / (3 * m.sigmaTPrime)) := by field_simp
    linarith [show 0 < 1 / (3 * m.sigmaTPrime) by positivity]
  nlinarith [show 0 < 1 / (3 * m.sigmaTPrime) by positivity]

private lemma multipoleFarRealDepth_pos_of_neg_succ {T : ℝ} (hT : 0 < T) (n : ℕ) :
    0 < m.multipoleFarRealDepth T (-((n + 1 : ℕ) : ℤ)) := by
  rw [multipoleFarRealDepth_def, multipoleRealDepth_def, Int.cast_neg, Int.cast_natCast]
  have h_zr : m.realSourceDepth < 2 * m.extrapolationDist :=
    m.realSourceDepth_lt_two_mul_extrapolationDist
  have h_nonneg : 0 ≤ 2 * (n : ℝ) * (T + 2 * m.extrapolationDist) :=
    mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg n))
      (by linarith [m.extrapolationDist_pos])
  push_cast
  have h_lhs : T - (2 * -((n : ℝ) + 1) * (T + 2 * m.extrapolationDist) + m.realSourceDepth) =
      3 * T + (4 * m.extrapolationDist - m.realSourceDepth) +
        2 * (n : ℝ) * (T + 2 * m.extrapolationDist) := by ring
  linarith [m.extrapolationDist_pos, h_zr, h_nonneg, h_lhs]

private lemma multipoleFarRealDepth_neg_of_succ {T : ℝ} (hT : 0 < T) (n : ℕ) :
    m.multipoleFarRealDepth T ((n : ℤ) + 1) < 0 := by
  rw [multipoleFarRealDepth_def, multipoleRealDepth_def]
  push_cast
  have h_nonneg : 0 ≤ 2 * (n : ℝ) * (T + 2 * m.extrapolationDist) :=
    mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg n))
      (by linarith [m.realSourceDepth_pos, m.extrapolationDist_pos])
  have h_lhs : T - (2 * ((n : ℝ) + 1) * (T + 2 * m.extrapolationDist) + m.realSourceDepth) =
      -(2 * (n : ℝ) * (T + 2 * m.extrapolationDist) + T + 4 * m.extrapolationDist +
        m.realSourceDepth) := by ring
  linarith [m.realSourceDepth_pos, m.extrapolationDist_pos, h_nonneg, h_lhs]

private lemma multipoleFarVirtualDepth_pos_of_nonpos {T : ℝ} (hT : 0 < T) (n : ℕ) :
    0 < m.multipoleFarVirtualDepth T (-(n : ℤ)) := by
  rw [multipoleFarVirtualDepth_def, multipoleVirtualDepth_def, Int.cast_neg, Int.cast_natCast]
  have h_nonneg : 0 ≤ 2 * (n : ℝ) * (T + 2 * m.extrapolationDist) :=
    mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg n))
      (by linarith [m.realSourceDepth_pos, m.extrapolationDist_pos])
  linarith [m.realSourceDepth_pos, m.extrapolationDist_pos, h_nonneg]

private lemma multipoleFarVirtualDepth_neg_of_succ {T : ℝ} (hT : 0 < T) (n : ℕ) :
    m.multipoleFarVirtualDepth T ((n : ℤ) + 1) < 0 := by
  rw [multipoleFarVirtualDepth_def, multipoleVirtualDepth_def]
  push_cast
  have h_zr : m.realSourceDepth < 2 * m.extrapolationDist :=
    m.realSourceDepth_lt_two_mul_extrapolationDist
  have h_nonneg : 0 ≤ 2 * (n : ℝ) * (T + 2 * m.extrapolationDist) :=
    mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg n))
      (by linarith [m.realSourceDepth_pos, m.extrapolationDist_pos])
  have h_lhs : T - (2 * ((n : ℝ) + 1) * (T + 2 * m.extrapolationDist) -
      m.realSourceDepth - 2 * m.extrapolationDist) =
      -(2 * (n : ℝ) * (T + 2 * m.extrapolationDist) + T +
        (2 * m.extrapolationDist - m.realSourceDepth)) := by ring
  linarith [m.realSourceDepth_pos, m.extrapolationDist_pos, h_zr, h_nonneg, h_lhs]

private lemma lintegral_norm_dipoleTerm_mul_two_pi' {κ z : ℝ} (hκ : 0 < κ) (hz : z ≠ 0) :
    ∫⁻ r in Ioi (0 : ℝ), ‖dipoleTerm κ z r * (2 * Real.pi * r)‖ₑ =
      ENNReal.ofReal (2 * Real.pi * Real.exp (-κ * |z|)) := by
  have h_abs_eq : (fun r : ℝ ↦ ‖dipoleTerm κ z r * (2 * Real.pi * r)‖ₑ) =
      fun r : ℝ ↦ ENNReal.ofReal |dipoleTerm κ z r * (2 * Real.pi * r)| := by
    ext r; rw [Real.eNorm_eq_ofReal_abs]
  rw [h_abs_eq, ← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_dipoleTerm_mul_two_pi hκ hz).abs (Eventually.of_forall fun _ ↦ abs_nonneg _)]
  congr 1
  have habs_pos : 0 < |z| := abs_pos.mpr hz
  have h_ae : (fun r : ℝ ↦ |dipoleTerm κ z r * (2 * Real.pi * r)|) =ᶠ[ae (volume.restrict (Ioi 0))]
      fun r : ℝ ↦ dipoleTerm κ |z| r * (2 * Real.pi * r) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
    rw [mem_Ioi] at hr
    rw [dipoleTerm_def, dipoleTerm_def, sq_abs, abs_mul, abs_div, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < κ * Real.sqrt (r ^ 2 + z ^ 2) + 1),
      abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : 0 < Real.sqrt (r ^ 2 + z ^ 2) ^ 3),
      abs_of_pos (by positivity : 0 < 2 * Real.pi * r)]
  rw [integral_congr_ae h_ae, flux_identity hκ habs_pos.ne', Real.sign_of_pos habs_pos, abs_abs]
  ring

private def farIntNatEquiv : ℕ ⊕ ℕ ≃ ℤ where
  toFun
    | Sum.inl n => Int.ofNat n
    | Sum.inr n => Int.negSucc n
  invFun
    | Int.ofNat n => Sum.inl n
    | Int.negSucc n => Sum.inr n
  left_inv := by rintro (n | n) <;> rfl
  right_inv := by rintro (n | n) <;> rfl

private lemma summable_exp_neg_multipoleFarRealDepth {T : ℝ} (hT_pos : 0 < T) :
    Summable (fun i : ℤ ↦ Real.exp (-m.transportCoeff * |m.multipoleFarRealDepth T i|)) := by
  rw [← Equiv.summable_iff farIntNatEquiv]
  refine Summable.sum (f := fun s : ℕ ⊕ ℕ ↦
    Real.exp (-m.transportCoeff * |m.multipoleFarRealDepth T (farIntNatEquiv s)|)) ?_ ?_
  · rw [← summable_nat_add_iff 1]
    have h_eq : ∀ n : ℕ,
        Real.exp (-m.transportCoeff *
          |m.multipoleFarRealDepth T (farIntNatEquiv (Sum.inl (n + 1)))|) =
          (Real.exp (-m.transportCoeff * T) * m.farFaceBoundaryFactor * m.realImageFactor) *
            (m.slabImageRatio T) ^ n := by
      intro n
      have h_eval : farIntNatEquiv (Sum.inl (n + 1)) = (n : ℤ) + 1 := by simp [farIntNatEquiv]
      rw [h_eval, abs_of_neg (m.multipoleFarRealDepth_neg_of_succ hT_pos n),
        multipoleFarRealDepth_def, multipoleRealDepth_def]
      push_cast
      rw [farFaceBoundaryFactor_def, realImageFactor_def, slabImageRatio_def,
        ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    exact ((hasSum_geometric_of_lt_one (m.slabImageRatio_pos T).le
      (m.slabImageRatio_lt_one hT_pos)).summable.mul_left _).congr fun n ↦ (h_eq n).symm
  · have h_eq : ∀ n : ℕ,
        Real.exp (-m.transportCoeff * |m.multipoleFarRealDepth T (farIntNatEquiv (Sum.inr n))|) =
          (Real.exp (-m.transportCoeff * T) / m.realImageFactor * m.slabImageRatio T) *
            (m.slabImageRatio T) ^ n := by
      intro n
      have h_eval : farIntNatEquiv (Sum.inr n) = -((n + 1 : ℕ) : ℤ) := by
        simp [farIntNatEquiv, Int.negSucc_eq]
      rw [h_eval, abs_of_pos (m.multipoleFarRealDepth_pos_of_neg_succ hT_pos n),
        multipoleFarRealDepth_def, multipoleRealDepth_def]
      push_cast
      rw [realImageFactor_def, slabImageRatio_def, div_eq_mul_inv, ← Real.exp_neg,
        ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    exact ((hasSum_geometric_of_lt_one (m.slabImageRatio_pos T).le
      (m.slabImageRatio_lt_one hT_pos)).summable.mul_left _).congr fun n ↦ (h_eq n).symm

private lemma summable_exp_neg_multipoleFarVirtualDepth {T : ℝ} (hT_pos : 0 < T) :
    Summable (fun i : ℤ ↦ Real.exp (-m.transportCoeff * |m.multipoleFarVirtualDepth T i|)) := by
  rw [← Equiv.summable_iff farIntNatEquiv]
  refine Summable.sum (f := fun s : ℕ ⊕ ℕ ↦
    Real.exp (-m.transportCoeff * |m.multipoleFarVirtualDepth T (farIntNatEquiv s)|)) ?_ ?_
  · rw [← summable_nat_add_iff 1]
    have h_eq : ∀ n : ℕ,
        Real.exp (-m.transportCoeff *
          |m.multipoleFarVirtualDepth T (farIntNatEquiv (Sum.inl (n + 1)))|) =
          (Real.exp (-m.transportCoeff * T) * m.farFaceBoundaryFactor / m.virtualImageFactor) *
            (m.slabImageRatio T) ^ n := by
      intro n
      have h_eval : farIntNatEquiv (Sum.inl (n + 1)) = (n : ℤ) + 1 := by simp [farIntNatEquiv]
      rw [h_eval, abs_of_neg (m.multipoleFarVirtualDepth_neg_of_succ hT_pos n),
        multipoleFarVirtualDepth_def, multipoleVirtualDepth_def]
      push_cast
      rw [farFaceBoundaryFactor_def, virtualImageFactor_def, virtualSourceDepth_def,
        slabImageRatio_def, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_nat_mul,
        ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    exact ((hasSum_geometric_of_lt_one (m.slabImageRatio_pos T).le
      (m.slabImageRatio_lt_one hT_pos)).summable.mul_left _).congr fun n ↦ (h_eq n).symm
  · have h_eq : ∀ n : ℕ,
        Real.exp (-m.transportCoeff * |m.multipoleFarVirtualDepth T (farIntNatEquiv (Sum.inr n))|) =
          (Real.exp (-m.transportCoeff * T) * m.virtualImageFactor * m.slabImageRatio T) *
            (m.slabImageRatio T) ^ n := by
      intro n
      have h_eval : farIntNatEquiv (Sum.inr n) = -((n + 1 : ℕ) : ℤ) := by
        simp [farIntNatEquiv, Int.negSucc_eq]
      rw [h_eval, abs_of_pos (m.multipoleFarVirtualDepth_pos_of_nonpos hT_pos (n + 1)),
        multipoleFarVirtualDepth_def, multipoleVirtualDepth_def]
      push_cast
      rw [virtualImageFactor_def, virtualSourceDepth_def, slabImageRatio_def,
        ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    exact ((hasSum_geometric_of_lt_one (m.slabImageRatio_pos T).le
      (m.slabImageRatio_lt_one hT_pos)).summable.mul_left _).congr fun n ↦ (h_eq n).symm

private lemma integral_multipoleTransmittance_eq_general {T : ℝ} (hT_pos : 0 < T) :
    ∫ r in Ioi (0 : ℝ), m.multipoleTransmittance T r * (2 * Real.pi * r) =
      m.slabTransmittance T +
        (m.alphaPrime / 2) *
          ((if T = m.realSourceDepth then 0
            else Real.sign (T - m.realSourceDepth) *
              Real.exp (-m.transportCoeff * |T - m.realSourceDepth|)) -
            Real.exp (-m.transportCoeff * T) / m.realImageFactor) := by
  have h_rewr : (fun r : ℝ ↦ m.multipoleTransmittance T r * (2 * Real.pi * r)) =
      fun r : ℝ ↦ (m.alphaPrime / (4 * Real.pi)) *
        ∑' i : ℤ, (m.multipoleTransmittanceSummand T r i * (2 * Real.pi * r)) := by
    ext r
    rw [multipoleTransmittance_def, mul_assoc, ← tsum_mul_right]
  rw [h_rewr, integral_const_mul]
  have hz_r_ne : ∀ i : ℤ, i ≠ 0 → m.multipoleFarRealDepth T i ≠ 0 := by
    intro i hi
    rcases i with (_ | n) | n
    · exact absurd rfl hi
    · exact (m.multipoleFarRealDepth_neg_of_succ hT_pos n).ne
    · have : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by rw [Int.negSucc_eq]; push_cast; ring
      rw [this]
      exact (m.multipoleFarRealDepth_pos_of_neg_succ hT_pos n).ne'
  have hz_v_ne : ∀ i : ℤ, m.multipoleFarVirtualDepth T i ≠ 0 := by
    intro i
    rcases i with (_ | n) | n
    · exact (m.multipoleFarVirtualDepth_pos_of_nonpos hT_pos 0).ne'
    · exact (m.multipoleFarVirtualDepth_neg_of_succ hT_pos n).ne
    · have : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by rw [Int.negSucc_eq]; push_cast; ring
      rw [this]
      exact (m.multipoleFarVirtualDepth_pos_of_nonpos hT_pos (n + 1)).ne'
  have h_dipole_zero : ∀ r : ℝ,
      dipoleTerm m.transportCoeff (m.multipoleFarRealDepth T 0) r * (2 * Real.pi * r) =
        if T = m.realSourceDepth then 0
        else dipoleTerm m.transportCoeff (T - m.realSourceDepth) r * (2 * Real.pi * r) := by
    intro r
    by_cases hEq : T = m.realSourceDepth
    · simp [hEq, multipoleFarRealDepth_def, multipoleRealDepth_def, dipoleTerm_def]
    · simp [hEq, multipoleFarRealDepth_def, multipoleRealDepth_def]
  have h_int_real_term : ∀ i : ℤ,
      IntegrableOn (fun r : ℝ ↦
        dipoleTerm m.transportCoeff (m.multipoleFarRealDepth T i) r * (2 * Real.pi * r))
        (Ioi (0 : ℝ)) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      by_cases hEq : T = m.realSourceDepth
      · have hfn : (fun r : ℝ ↦
            dipoleTerm m.transportCoeff (m.multipoleFarRealDepth T 0) r * (2 * Real.pi * r)) =
            0 := by
          ext r
          simp [hEq, multipoleFarRealDepth_def, multipoleRealDepth_def, dipoleTerm_def]
        rw [hfn]
        exact integrableOn_zero
      · have hz0 : m.multipoleFarRealDepth T 0 ≠ 0 := by
          rw [multipoleFarRealDepth_def, multipoleRealDepth_def]
          simpa using sub_ne_zero.mpr hEq
        exact integrableOn_dipoleTerm_mul_two_pi m.transportCoeff_pos hz0
    · exact integrableOn_dipoleTerm_mul_two_pi m.transportCoeff_pos (hz_r_ne i hi)
  have h_meas : ∀ i : ℤ,
      AEStronglyMeasurable (fun r : ℝ ↦ m.multipoleTransmittanceSummand T r i * (2 * Real.pi * r))
        (volume.restrict (Ioi (0 : ℝ))) := by
    intro i
    have h_int := (h_int_real_term i).sub
      (integrableOn_dipoleTerm_mul_two_pi m.transportCoeff_pos (hz_v_ne i))
    have h_eq_fn : (fun r : ℝ ↦ m.multipoleTransmittanceSummand T r i * (2 * Real.pi * r)) =
        fun r : ℝ ↦
          dipoleTerm m.transportCoeff (m.multipoleFarRealDepth T i) r * (2 * Real.pi * r) -
            dipoleTerm m.transportCoeff (m.multipoleFarVirtualDepth T i) r * (2 * Real.pi * r) := by
      ext r; rw [multipoleTransmittanceSummand_def]; ring
    rw [h_eq_fn]
    exact h_int.aestronglyMeasurable
  have h_dom_real : Summable (fun i : ℤ ↦
      2 * Real.pi * Real.exp (-m.transportCoeff * |m.multipoleFarRealDepth T i|) +
        2 * Real.pi * Real.exp (-m.transportCoeff * |m.multipoleFarVirtualDepth T i|)) :=
    ((m.summable_exp_neg_multipoleFarRealDepth hT_pos).mul_left _).add
      ((m.summable_exp_neg_multipoleFarVirtualDepth hT_pos).mul_left _)
  have h_lint_real : ∀ i : ℤ,
      ∫⁻ r in Ioi (0 : ℝ),
        ‖dipoleTerm m.transportCoeff (m.multipoleFarRealDepth T i) r * (2 * Real.pi * r)‖ₑ ≤
          ENNReal.ofReal
            (2 * Real.pi * Real.exp (-m.transportCoeff * |m.multipoleFarRealDepth T i|)) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      by_cases hEq : T = m.realSourceDepth
      · have hfn : (fun r : ℝ ↦
            ‖dipoleTerm m.transportCoeff (m.multipoleFarRealDepth T 0) r * (2 * Real.pi * r)‖ₑ) =
            fun _ ↦ 0 := by
          ext r
          simp [hEq, multipoleFarRealDepth_def, multipoleRealDepth_def, dipoleTerm_def]
        rw [hfn, lintegral_zero]
        exact zero_le
      · have hz0 : m.multipoleFarRealDepth T 0 ≠ 0 := by
          rw [multipoleFarRealDepth_def, multipoleRealDepth_def]
          simpa using sub_ne_zero.mpr hEq
        exact (lintegral_norm_dipoleTerm_mul_two_pi' m.transportCoeff_pos hz0).le
    · exact (lintegral_norm_dipoleTerm_mul_two_pi' m.transportCoeff_pos (hz_r_ne i hi)).le
  have h_lint : ∑' i : ℤ,
      ∫⁻ r in Ioi (0 : ℝ), ‖m.multipoleTransmittanceSummand T r i * (2 * Real.pi * r)‖ₑ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' i : ℤ,
        (2 * Real.pi * Real.exp (-m.transportCoeff * |m.multipoleFarRealDepth T i|) +
          2 * Real.pi * Real.exp (-m.transportCoeff * |m.multipoleFarVirtualDepth T i|)))) ?_
    calc
      ∑' i : ℤ, ∫⁻ r in Ioi (0 : ℝ), ‖m.multipoleTransmittanceSummand T r i * (2 * Real.pi * r)‖ₑ
        ≤ ∑' i : ℤ,
            ((∫⁻ r in Ioi (0 : ℝ),
                ‖dipoleTerm m.transportCoeff (m.multipoleFarRealDepth T i) r *
                  (2 * Real.pi * r)‖ₑ) +
              ∫⁻ r in Ioi (0 : ℝ),
                ‖dipoleTerm m.transportCoeff (m.multipoleFarVirtualDepth T i) r *
                  (2 * Real.pi * r)‖ₑ) := by
          refine tsum_le_tsum fun i ↦ ?_
          have h_meas1 : AEMeasurable (fun r : ℝ ↦
              ‖dipoleTerm m.transportCoeff (m.multipoleFarRealDepth T i) r *
                (2 * Real.pi * r)‖ₑ) (volume.restrict (Ioi 0)) := by
            simp only [dipoleTerm_def]
            fun_prop
          refine le_trans (lintegral_mono fun r ↦ ?_) (lintegral_add_left' h_meas1 _).le
          rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
            ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [multipoleTransmittanceSummand_def, sub_mul]
          exact abs_sub _ _
      _ ≤ ∑' i : ℤ, ENNReal.ofReal
            (2 * Real.pi * Real.exp (-m.transportCoeff * |m.multipoleFarRealDepth T i|) +
              2 * Real.pi * Real.exp (-m.transportCoeff * |m.multipoleFarVirtualDepth T i|)) := by
          refine tsum_le_tsum fun i ↦ ?_
          have h2 := lintegral_norm_dipoleTerm_mul_two_pi' m.transportCoeff_pos (hz_v_ne i)
          have hp1 :
              0 ≤ 2 * Real.pi * Real.exp (-m.transportCoeff * |m.multipoleFarRealDepth T i|) :=
            mul_nonneg (by positivity) (Real.exp_pos _).le
          have hp2 :
              0 ≤ 2 * Real.pi * Real.exp (-m.transportCoeff * |m.multipoleFarVirtualDepth T i|) :=
            mul_nonneg (by positivity) (Real.exp_pos _).le
          have hsum := add_le_add (h_lint_real i) h2.le
          rwa [← ENNReal.ofReal_add hp1 hp2] at hsum
      _ = ENNReal.ofReal (∑' i : ℤ,
            (2 * Real.pi * Real.exp (-m.transportCoeff * |m.multipoleFarRealDepth T i|) +
              2 * Real.pi * Real.exp (-m.transportCoeff * |m.multipoleFarVirtualDepth T i|))) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) h_dom_real).symm
  rw [integral_tsum h_meas h_lint]
  let realZero : ℝ :=
    if T = m.realSourceDepth then 0
    else Real.sign (T - m.realSourceDepth) *
      Real.exp (-m.transportCoeff * |T - m.realSourceDepth|)
  let realTerm : ℤ → ℝ := fun i ↦
    if i = 0 then realZero
    else Real.sign (m.multipoleFarRealDepth T i) *
      Real.exp (-m.transportCoeff * |m.multipoleFarRealDepth T i|)
  have h_term_int : ∀ i : ℤ,
      (∫ r in Ioi (0 : ℝ), m.multipoleTransmittanceSummand T r i * (2 * Real.pi * r)) =
        (2 * Real.pi) *
          (realTerm i -
            Real.sign (m.multipoleFarVirtualDepth T i) *
              Real.exp (-m.transportCoeff * |m.multipoleFarVirtualDepth T i|)) := by
    intro i
    have hsub : (fun r : ℝ ↦ m.multipoleTransmittanceSummand T r i * (2 * Real.pi * r)) =
        fun r : ℝ ↦
          dipoleTerm m.transportCoeff (m.multipoleFarRealDepth T i) r * (2 * Real.pi * r) -
            dipoleTerm m.transportCoeff (m.multipoleFarVirtualDepth T i) r * (2 * Real.pi * r) := by
      ext r; rw [multipoleTransmittanceSummand_def]; ring
    rw [hsub, integral_sub (h_int_real_term i)
      (integrableOn_dipoleTerm_mul_two_pi m.transportCoeff_pos (hz_v_ne i)),
      flux_identity m.transportCoeff_pos (hz_v_ne i)]
    by_cases hi : i = 0
    · subst hi
      dsimp only [realTerm, realZero]
      rw [ite_eq_left rfl]
      by_cases hEq : T = m.realSourceDepth
      · rw [ite_eq_left hEq]
        have hfn : (fun r : ℝ ↦
            dipoleTerm m.transportCoeff (m.multipoleFarRealDepth T 0) r * (2 * Real.pi * r)) =
            fun _ ↦ 0 := by
          ext r; simp [hEq, multipoleFarRealDepth_def, multipoleRealDepth_def, dipoleTerm_def]
        rw [hfn, integral_zero]
        ring
      · rw [ite_eq_right hEq]
        have hz0 : m.multipoleFarRealDepth T 0 ≠ 0 := by
          rw [multipoleFarRealDepth_def, multipoleRealDepth_def]
          simpa using sub_ne_zero.mpr hEq
        rw [flux_identity m.transportCoeff_pos hz0]
        have hdep : m.multipoleFarRealDepth T 0 = T - m.realSourceDepth := by
          simp [multipoleFarRealDepth_def, multipoleRealDepth_def]
        rw [hdep]
        ring
    · dsimp only [realTerm]
      rw [ite_eq_right hi, flux_identity m.transportCoeff_pos (hz_r_ne i hi)]
      ring
  simp_rw [h_term_int]
  rw [tsum_mul_left]
  have h_sign_le : ∀ x : ℝ, |Real.sign x| ≤ 1 := by
    intro x
    rcases lt_trichotomy x 0 with h | rfl | h
    · simp [Real.sign_of_neg h]
    · simp
    · simp [Real.sign_of_pos h]
  have h_sum_real : Summable realTerm := by
    refine Summable.of_norm_bounded (m.summable_exp_neg_multipoleFarRealDepth hT_pos) fun i ↦ ?_
    rw [Real.norm_eq_abs]
    by_cases hi : i = 0
    · subst hi
      dsimp only [realTerm, realZero]
      rw [ite_eq_left rfl]
      by_cases hEq : T = m.realSourceDepth
      · simp [hEq, (Real.exp_pos _).le]
      · rw [ite_eq_right hEq, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hdep : m.multipoleFarRealDepth T 0 = T - m.realSourceDepth := by
          simp [multipoleFarRealDepth_def, multipoleRealDepth_def]
        rw [hdep]
        exact mul_le_of_le_one_left (Real.exp_pos _).le (h_sign_le _)
    · dsimp only [realTerm]
      rw [ite_eq_right hi, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (h_sign_le _)
  have h_sum_virt : Summable (fun i : ℤ ↦
      Real.sign (m.multipoleFarVirtualDepth T i) *
        Real.exp (-m.transportCoeff * |m.multipoleFarVirtualDepth T i|)) := by
    refine Summable.of_norm_bounded (m.summable_exp_neg_multipoleFarVirtualDepth hT_pos) fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (h_sign_le _)
  rw [Summable.tsum_sub h_sum_real h_sum_virt]
  have h_real_val : (∑' i : ℤ, realTerm i) =
      (realZero - Real.exp (-m.transportCoeff * T) / m.realImageFactor) +
        Real.exp (-m.transportCoeff * T) *
          (1 / m.realImageFactor - m.farFaceBoundaryFactor * m.realImageFactor) /
            (1 - m.slabImageRatio T) := by
    rw [← Equiv.tsum_eq farIntNatEquiv]
    have h_sum_pair : Summable (fun s : ℕ ⊕ ℕ ↦ realTerm (farIntNatEquiv s)) :=
      (Equiv.summable_iff farIntNatEquiv).mpr h_sum_real
    have h_inl_sum : Summable (fun n : ℕ ↦ realTerm (farIntNatEquiv (Sum.inl n))) :=
      h_sum_pair.comp_injective Sum.inl_injective
    rw [Summable.tsum_sum h_inl_sum (h_sum_pair.comp_injective Sum.inr_injective),
      h_inl_sum.tsum_eq_zero_add]
    have h_zero_term : realTerm (farIntNatEquiv (Sum.inl 0)) = realZero := rfl
    have h_pos_branch : (∑' n : ℕ, realTerm (farIntNatEquiv (Sum.inl (n + 1)))) =
        -(Real.exp (-m.transportCoeff * T) * m.farFaceBoundaryFactor * m.realImageFactor) /
          (1 - m.slabImageRatio T) := by
      have h_eq : (fun n : ℕ ↦ realTerm (farIntNatEquiv (Sum.inl (n + 1)))) =
          fun n : ℕ ↦
            -(Real.exp (-m.transportCoeff * T) * m.farFaceBoundaryFactor * m.realImageFactor) *
              (m.slabImageRatio T) ^ n := by
        ext n
        have h_eval : farIntNatEquiv (Sum.inl (n + 1)) = (n : ℤ) + 1 := by simp [farIntNatEquiv]
        have h_ne0 : (n : ℤ) + 1 ≠ 0 := by omega
        dsimp only [realTerm]
        rw [h_eval, ite_eq_right h_ne0,
          Real.sign_of_neg (m.multipoleFarRealDepth_neg_of_succ hT_pos n),
          abs_of_neg (m.multipoleFarRealDepth_neg_of_succ hT_pos n), multipoleFarRealDepth_def,
          multipoleRealDepth_def]
        push_cast
        rw [farFaceBoundaryFactor_def, realImageFactor_def, slabImageRatio_def,
          show (-(Real.exp (-m.transportCoeff * T) *
                Real.exp (-4 * m.transportCoeff * m.extrapolationDist) *
                Real.exp (-m.transportCoeff * m.realSourceDepth))) *
              Real.exp (-2 * m.transportCoeff * (T + 2 * m.extrapolationDist)) ^ n =
            -(Real.exp (-m.transportCoeff * T) *
              Real.exp (-4 * m.transportCoeff * m.extrapolationDist) *
              Real.exp (-m.transportCoeff * m.realSourceDepth) *
              Real.exp (-2 * m.transportCoeff * (T + 2 * m.extrapolationDist)) ^ n) by ring,
          neg_one_mul]
        congr 1
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [h_eq, div_eq_mul_inv]
      exact ((hasSum_geometric_of_lt_one (m.slabImageRatio_pos T).le
        (m.slabImageRatio_lt_one hT_pos)).mul_left _).tsum_eq
    have h_neg_branch : (∑' n : ℕ, realTerm (farIntNatEquiv (Sum.inr n))) =
        (Real.exp (-m.transportCoeff * T) / m.realImageFactor * m.slabImageRatio T) /
          (1 - m.slabImageRatio T) := by
      have h_eq : (fun n : ℕ ↦ realTerm (farIntNatEquiv (Sum.inr n))) =
          fun n : ℕ ↦
            (Real.exp (-m.transportCoeff * T) / m.realImageFactor * m.slabImageRatio T) *
              (m.slabImageRatio T) ^ n := by
        ext n
        have h_eval : farIntNatEquiv (Sum.inr n) = -((n + 1 : ℕ) : ℤ) := by
          simp [farIntNatEquiv, Int.negSucc_eq]
        have h_ne0 : -((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
        dsimp only [realTerm]
        rw [h_eval, ite_eq_right h_ne0,
          Real.sign_of_pos (m.multipoleFarRealDepth_pos_of_neg_succ hT_pos n), one_mul,
          abs_of_pos (m.multipoleFarRealDepth_pos_of_neg_succ hT_pos n),
          multipoleFarRealDepth_def, multipoleRealDepth_def]
        push_cast
        rw [realImageFactor_def, slabImageRatio_def, div_eq_mul_inv, ← Real.exp_neg,
          ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [h_eq, div_eq_mul_inv]
      exact ((hasSum_geometric_of_lt_one (m.slabImageRatio_pos T).le
        (m.slabImageRatio_lt_one hT_pos)).mul_left _).tsum_eq
    rw [h_zero_term, h_pos_branch, h_neg_branch]
    have hq_ne : 1 - m.slabImageRatio T ≠ 0 := sub_ne_zero.mpr (m.slabImageRatio_lt_one hT_pos).ne'
    have ha_ne : m.realImageFactor ≠ 0 := m.realImageFactor_pos.ne'
    field_simp
    ring
  have h_virt_val : (∑' i : ℤ,
      Real.sign (m.multipoleFarVirtualDepth T i) *
        Real.exp (-m.transportCoeff * |m.multipoleFarVirtualDepth T i|)) =
      Real.exp (-m.transportCoeff * T) *
        (m.virtualImageFactor - m.farFaceBoundaryFactor / m.virtualImageFactor) /
          (1 - m.slabImageRatio T) := by
    rw [← Equiv.tsum_eq farIntNatEquiv]
    have h_sum_pair : Summable (fun s : ℕ ⊕ ℕ ↦
        Real.sign (m.multipoleFarVirtualDepth T (farIntNatEquiv s)) *
          Real.exp (-m.transportCoeff * |m.multipoleFarVirtualDepth T (farIntNatEquiv s)|)) :=
      (Equiv.summable_iff farIntNatEquiv).mpr h_sum_virt
    have h_inl_sum : Summable (fun n : ℕ ↦
        Real.sign (m.multipoleFarVirtualDepth T (farIntNatEquiv (Sum.inl n))) *
          Real.exp (-m.transportCoeff *
            |m.multipoleFarVirtualDepth T (farIntNatEquiv (Sum.inl n))|)) :=
      h_sum_pair.comp_injective Sum.inl_injective
    rw [Summable.tsum_sum h_inl_sum (h_sum_pair.comp_injective Sum.inr_injective),
      h_inl_sum.tsum_eq_zero_add]
    have h_zero_term :
        Real.sign (m.multipoleFarVirtualDepth T (farIntNatEquiv (Sum.inl 0))) *
          Real.exp
            (-m.transportCoeff * |m.multipoleFarVirtualDepth T (farIntNatEquiv (Sum.inl 0))|) =
        Real.exp (-m.transportCoeff * T) * m.virtualImageFactor := by
      have h_eval0 : farIntNatEquiv (Sum.inl 0) = -(0 : ℕ) := rfl
      rw [h_eval0, Real.sign_of_pos (m.multipoleFarVirtualDepth_pos_of_nonpos hT_pos 0), one_mul,
        abs_of_pos (m.multipoleFarVirtualDepth_pos_of_nonpos hT_pos 0),
        multipoleFarVirtualDepth_def, multipoleVirtualDepth_def, virtualImageFactor_def,
        virtualSourceDepth_def, ← Real.exp_add]
      simp only [Nat.cast_zero, neg_zero, Int.cast_zero, mul_zero, zero_mul]
      congr 1; ring
    have h_pos_branch : (∑' n : ℕ,
        Real.sign (m.multipoleFarVirtualDepth T (farIntNatEquiv (Sum.inl (n + 1)))) *
          Real.exp (-m.transportCoeff *
            |m.multipoleFarVirtualDepth T (farIntNatEquiv (Sum.inl (n + 1)))|)) =
        -(Real.exp (-m.transportCoeff * T) * m.farFaceBoundaryFactor / m.virtualImageFactor) /
          (1 - m.slabImageRatio T) := by
      have h_eq : (fun n : ℕ ↦
          Real.sign (m.multipoleFarVirtualDepth T (farIntNatEquiv (Sum.inl (n + 1)))) *
            Real.exp (-m.transportCoeff *
              |m.multipoleFarVirtualDepth T (farIntNatEquiv (Sum.inl (n + 1)))|)) =
          fun n : ℕ ↦
            -(Real.exp (-m.transportCoeff * T) * m.farFaceBoundaryFactor / m.virtualImageFactor) *
              (m.slabImageRatio T) ^ n := by
        ext n
        have h_eval : farIntNatEquiv (Sum.inl (n + 1)) = (n : ℤ) + 1 := by simp [farIntNatEquiv]
        rw [h_eval, Real.sign_of_neg (m.multipoleFarVirtualDepth_neg_of_succ hT_pos n),
          abs_of_neg (m.multipoleFarVirtualDepth_neg_of_succ hT_pos n),
          multipoleFarVirtualDepth_def, multipoleVirtualDepth_def]
        push_cast
        rw [farFaceBoundaryFactor_def, virtualImageFactor_def, virtualSourceDepth_def,
          slabImageRatio_def, div_eq_mul_inv,
          show (-(Real.exp (-m.transportCoeff * T) *
                Real.exp (-4 * m.transportCoeff * m.extrapolationDist) *
                (Real.exp (-m.transportCoeff * (m.realSourceDepth + 2 * m.extrapolationDist)))⁻¹)) *
              Real.exp (-2 * m.transportCoeff * (T + 2 * m.extrapolationDist)) ^ n =
            -(Real.exp (-m.transportCoeff * T) *
              Real.exp (-4 * m.transportCoeff * m.extrapolationDist) *
              (Real.exp (-m.transportCoeff * (m.realSourceDepth + 2 * m.extrapolationDist)))⁻¹ *
              Real.exp (-2 * m.transportCoeff * (T + 2 * m.extrapolationDist)) ^ n) by ring,
          neg_one_mul]
        congr 1
        rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [h_eq, div_eq_mul_inv]
      exact ((hasSum_geometric_of_lt_one (m.slabImageRatio_pos T).le
        (m.slabImageRatio_lt_one hT_pos)).mul_left _).tsum_eq
    have h_neg_branch : (∑' n : ℕ,
        Real.sign (m.multipoleFarVirtualDepth T (farIntNatEquiv (Sum.inr n))) *
          Real.exp (-m.transportCoeff *
            |m.multipoleFarVirtualDepth T (farIntNatEquiv (Sum.inr n))|)) =
        (Real.exp (-m.transportCoeff * T) * m.virtualImageFactor * m.slabImageRatio T) /
          (1 - m.slabImageRatio T) := by
      have h_eq : (fun n : ℕ ↦
          Real.sign (m.multipoleFarVirtualDepth T (farIntNatEquiv (Sum.inr n))) *
            Real.exp (-m.transportCoeff *
              |m.multipoleFarVirtualDepth T (farIntNatEquiv (Sum.inr n))|)) =
          fun n : ℕ ↦
            (Real.exp (-m.transportCoeff * T) * m.virtualImageFactor * m.slabImageRatio T) *
              (m.slabImageRatio T) ^ n := by
        ext n
        have h_eval : farIntNatEquiv (Sum.inr n) = -((n + 1 : ℕ) : ℤ) := by
          simp [farIntNatEquiv, Int.negSucc_eq]
        rw [h_eval, Real.sign_of_pos (m.multipoleFarVirtualDepth_pos_of_nonpos hT_pos (n + 1)),
          one_mul, abs_of_pos (m.multipoleFarVirtualDepth_pos_of_nonpos hT_pos (n + 1)),
          multipoleFarVirtualDepth_def, multipoleVirtualDepth_def]
        push_cast
        rw [virtualImageFactor_def, virtualSourceDepth_def, slabImageRatio_def,
          ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [h_eq, div_eq_mul_inv]
      exact ((hasSum_geometric_of_lt_one (m.slabImageRatio_pos T).le
        (m.slabImageRatio_lt_one hT_pos)).mul_left _).tsum_eq
    rw [h_zero_term, h_pos_branch, h_neg_branch]
    have hq_ne : 1 - m.slabImageRatio T ≠ 0 := sub_ne_zero.mpr (m.slabImageRatio_lt_one hT_pos).ne'
    field_simp
    ring
  rw [h_real_val, h_virt_val, slabTransmittance_def]
  dsimp only [realZero]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hq_ne : 1 - m.slabImageRatio T ≠ 0 := sub_ne_zero.mpr (m.slabImageRatio_lt_one hT_pos).ne'
  have ha_ne : m.realImageFactor ≠ 0 := m.realImageFactor_pos.ne'
  have hb_ne : m.virtualImageFactor ≠ 0 := m.virtualImageFactor_pos.ne'
  field_simp
  ring

/-- **Proposition 2** (Eq. (8)): integrating the far-face
multipole radial flux profile $T_d(r; T)$ over the exit surface $z = T$ yields the closed-form
diffuse transmittance
$$\mathrm{Tr}(T) = \frac{\alpha'}{2}\,e^{-\kappa T}\,
\frac{(1/a - b) + p(1/b - a)}{1 - q}$$
for every slab thickness $T > z_r$. -/
theorem integral_multipoleTransmittance_eq_slabTransmittance {T : ℝ} (hT : m.realSourceDepth < T) :
    ∫ r in Ioi (0 : ℝ), m.multipoleTransmittance T r * (2 * Real.pi * r) =
      m.slabTransmittance T := by
  have hT_pos : 0 < T := lt_trans m.realSourceDepth_pos hT
  have hgen := m.integral_multipoleTransmittance_eq_general hT_pos
  have hne : T ≠ m.realSourceDepth := hT.ne'
  have hsub_pos : 0 < T - m.realSourceDepth := sub_pos.mpr hT
  have hexp_eq : Real.exp (-m.transportCoeff * |T - m.realSourceDepth|) =
      Real.exp (-m.transportCoeff * T) / m.realImageFactor := by
    rw [abs_of_pos hsub_pos, realImageFactor_def, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
    congr 1; ring
  rw [hgen, ite_eq_right hne, Real.sign_of_pos hsub_pos, one_mul, hexp_eq,
    sub_self, mul_zero, add_zero]

/-- Sharpness of the condition $T > z_r$ in Proposition 2: for $0 < T < z_r$, the $i = 0$ real
image depth $T - z_r$ is negative, so the far-face multipole flux integral differs from
`slabTransmittance T` by $-\alpha' \cosh(\kappa (z_r - T)) < 0$. -/
theorem integral_multipoleTransmittance_eq_of_lt_realSourceDepth {T : ℝ} (hT_pos : 0 < T)
    (hT_lt : T < m.realSourceDepth) :
    ∫ r in Ioi (0 : ℝ), m.multipoleTransmittance T r * (2 * Real.pi * r) =
      m.slabTransmittance T -
        (m.alphaPrime / 2) *
          (Real.exp (-m.transportCoeff * (m.realSourceDepth - T)) +
            Real.exp (-m.transportCoeff * (T - m.realSourceDepth))) := by
  have hgen := m.integral_multipoleTransmittance_eq_general hT_pos
  have hne : T ≠ m.realSourceDepth := hT_lt.ne
  have hsub_neg : T - m.realSourceDepth < 0 := sub_neg.mpr hT_lt
  have hexp1 : Real.exp (-m.transportCoeff * |T - m.realSourceDepth|) =
      Real.exp (-m.transportCoeff * (m.realSourceDepth - T)) := by
    rw [abs_of_neg hsub_neg, neg_sub]
  have hexp2 : Real.exp (-m.transportCoeff * T) / m.realImageFactor =
      Real.exp (-m.transportCoeff * (T - m.realSourceDepth)) := by
    rw [realImageFactor_def, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
    congr 1; ring
  rw [hgen, ite_eq_right hne, Real.sign_of_neg hsub_neg, neg_one_mul, hexp1, hexp2]
  ring

/-- Counterexample showing $T > z_r$ is necessary in Proposition 2: for $0 < T < z_r$,
the far-face multipole flux integral is strictly less than `m.slabTransmittance T`. -/
theorem integral_multipoleTransmittance_lt_slabTransmittance_of_lt {T : ℝ} (hT_pos : 0 < T)
    (hT_lt : T < m.realSourceDepth) :
    ∫ r in Ioi (0 : ℝ), m.multipoleTransmittance T r * (2 * Real.pi * r) <
      m.slabTransmittance T := by
  rw [m.integral_multipoleTransmittance_eq_of_lt_realSourceDepth hT_pos hT_lt]
  have hpos : 0 < (m.alphaPrime / 2) *
      (Real.exp (-m.transportCoeff * (m.realSourceDepth - T)) +
        Real.exp (-m.transportCoeff * (T - m.realSourceDepth))) :=
    mul_pos (div_pos m.alphaPrime_pos (by norm_num))
      (add_pos (Real.exp_pos _) (Real.exp_pos _))
  linarith

/-- At the threshold thickness $T = z_r$, the $i = 0$ real source lies on the far face $z = T$,
so its flux integral vanishes and the total far-face flux integral equals
`m.slabTransmittance z_r - m.alphaPrime / 2 < m.slabTransmittance z_r`. -/
theorem integral_multipoleTransmittance_eq_of_eq_realSourceDepth :
    ∫ r in Ioi (0 : ℝ), m.multipoleTransmittance m.realSourceDepth r * (2 * Real.pi * r) =
      m.slabTransmittance m.realSourceDepth - m.alphaPrime / 2 := by
  have hgen := m.integral_multipoleTransmittance_eq_general m.realSourceDepth_pos
  have hexp : Real.exp (-m.transportCoeff * m.realSourceDepth) / m.realImageFactor = 1 := by
    rw [realImageFactor_def, div_self (Real.exp_pos _).ne']
  rw [hgen, ite_eq_left rfl, hexp]
  ring

/-- Material-dependent leading prefactor
$$C_{\mathrm{tr}} = \frac{\alpha'}{2}\,\big((1/a - b) + p(1/b - a)\big)$$
of the single-pass diffuse transmittance $\mathrm{Tr}(T) = C_{\mathrm{tr}} e^{-\tau} +
\mathcal{O}(e^{-3\tau})$ (Eq. (8)). -/
@[expose] def slabTransmittancePrefactor : ℝ :=
  (m.alphaPrime / 2) *
    ((1 / m.realImageFactor - m.virtualImageFactor) +
      m.farFaceBoundaryFactor * (1 / m.virtualImageFactor - m.realImageFactor))

theorem slabTransmittancePrefactor_def :
    m.slabTransmittancePrefactor =
      (m.alphaPrime / 2) *
        ((1 / m.realImageFactor - m.virtualImageFactor) +
          m.farFaceBoundaryFactor * (1 / m.virtualImageFactor - m.realImageFactor)) := rfl

@[simp]
theorem slabTransmittancePrefactor_pos : 0 < m.slabTransmittancePrefactor := by
  rw [slabTransmittancePrefactor_def]
  have ha_pos : 0 < m.realImageFactor := m.realImageFactor_pos
  have ha_lt_one : m.realImageFactor < 1 := m.realImageFactor_lt_one
  have hb_pos : 0 < m.virtualImageFactor := m.virtualImageFactor_pos
  have hb_lt_one : m.virtualImageFactor < 1 := m.virtualImageFactor_lt_one
  have h1 : 0 < 1 / m.realImageFactor - m.virtualImageFactor := by
    have : 1 < 1 / m.realImageFactor := (one_lt_div ha_pos).mpr ha_lt_one
    linarith
  have h2 : 0 < 1 / m.virtualImageFactor - m.realImageFactor := by
    have : 1 < 1 / m.virtualImageFactor := (one_lt_div hb_pos).mpr hb_lt_one
    linarith
  exact mul_pos (div_pos m.alphaPrime_pos (by norm_num))
    (add_pos h1 (mul_pos m.farFaceBoundaryFactor_pos h2))

/-- **Proposition 2 asymptotic law** (Eq. (8)): the diffuse
transmittance decays at the single-pass rate $e^{-\tau}$ with $\tau = \kappa T$, satisfying
$$\mathrm{Tr}(T) = C_{\mathrm{tr}}\,e^{-\tau} + \mathcal{O}(e^{-3\tau}) \qquad (T \to \infty).$$ -/
theorem slabTransmittance_isBigO :
    (fun T : ℝ ↦ m.slabTransmittance T - m.slabTransmittancePrefactor *
      Real.exp (-(m.transportCoeff * T))) =O[atTop]
      (fun T : ℝ ↦ Real.exp (-3 * (m.transportCoeff * T))) := by
  let p := m.farFaceBoundaryFactor
  have hp_pos : 0 < p := m.farFaceBoundaryFactor_pos
  have hp_lt_one : p < 1 := m.farFaceBoundaryFactor_lt_one
  rw [isBigO_iff]
  refine ⟨m.slabTransmittancePrefactor * (p / (1 - p)), ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hq_pos : 0 < m.slabImageRatio T := m.slabImageRatio_pos T
  have hq_lt_one : m.slabImageRatio T < 1 := m.slabImageRatio_lt_one hT
  have hq_le_p : m.slabImageRatio T ≤ p := by
    dsimp only [p]
    rw [slabImageRatio_eq_exp_mul_farFaceBoundaryFactor]
    have hexp_le : Real.exp (-2 * (m.transportCoeff * T)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [m.transportCoeff_pos])
    nlinarith [m.farFaceBoundaryFactor_pos]
  have h_diff : m.slabTransmittance T - m.slabTransmittancePrefactor *
      Real.exp (-(m.transportCoeff * T)) =
      m.slabTransmittancePrefactor * (m.slabImageRatio T / (1 - m.slabImageRatio T)) *
        Real.exp (-(m.transportCoeff * T)) := by
    rw [slabTransmittance_def, slabTransmittancePrefactor_def]
    have hq_ne : 1 - m.slabImageRatio T ≠ 0 := sub_ne_zero.mpr hq_lt_one.ne'
    have h_neg : -m.transportCoeff * T = -(m.transportCoeff * T) := by ring
    rw [h_neg]
    field_simp
    ring
  rw [h_diff, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h_nonneg : 0 ≤ m.slabTransmittancePrefactor *
      (m.slabImageRatio T / (1 - m.slabImageRatio T)) * Real.exp (-(m.transportCoeff * T)) :=
    mul_nonneg (mul_nonneg m.slabTransmittancePrefactor_pos.le
      (div_nonneg hq_pos.le (sub_pos.mpr hq_lt_one).le)) (Real.exp_pos _).le
  rw [abs_of_nonneg h_nonneg]
  have h_quot_le : m.slabImageRatio T / (1 - m.slabImageRatio T) ≤
      (p / (1 - p)) * Real.exp (-2 * (m.transportCoeff * T)) := by
    have h1 : m.slabImageRatio T / (1 - m.slabImageRatio T) ≤ m.slabImageRatio T / (1 - p) :=
      div_le_div_of_nonneg_left hq_pos.le (sub_pos.mpr hp_lt_one) (sub_le_sub_left hq_le_p 1)
    have h2 : m.slabImageRatio T / (1 - p) =
        (p / (1 - p)) * Real.exp (-2 * (m.transportCoeff * T)) := by
      dsimp only [p]
      rw [slabImageRatio_eq_exp_mul_farFaceBoundaryFactor]
      ring
    exact h1.trans_eq h2
  have h_exp_prod : Real.exp (-2 * (m.transportCoeff * T)) * Real.exp (-(m.transportCoeff * T)) =
      Real.exp (-3 * (m.transportCoeff * T)) := by
    rw [← Real.exp_add]
    congr 1; ring
  calc
    m.slabTransmittancePrefactor * (m.slabImageRatio T / (1 - m.slabImageRatio T)) *
        Real.exp (-(m.transportCoeff * T))
      ≤ m.slabTransmittancePrefactor *
          ((p / (1 - p)) * Real.exp (-2 * (m.transportCoeff * T))) *
          Real.exp (-(m.transportCoeff * T)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h_quot_le m.slabTransmittancePrefactor_pos.le)
          (Real.exp_pos _).le
    _ = m.slabTransmittancePrefactor * (p / (1 - p)) *
          (Real.exp (-2 * (m.transportCoeff * T)) * Real.exp (-(m.transportCoeff * T))) := by ring
    _ = m.slabTransmittancePrefactor * (p / (1 - p)) *
          Real.exp (-3 * (m.transportCoeff * T)) := by rw [h_exp_prod]

/-- **Single-pass vs. round-trip scaling** (Section 3, lines 544–547): the finite-slab albedo
deficit $\Delta(T) = 1 - R(T)/R_\infty = \mathcal{O}(e^{-2\tau})$ decays at the square of the
single-pass transmittance rate $\mathrm{Tr}(T) \sim e^{-\tau}$, i.e.
$\Delta(T) = \mathcal{O}(\mathrm{Tr}(T)^2)$ as $T \to \infty$. -/
theorem slabAlbedoDeficit_isBigO_sq_slabTransmittance :
    m.slabAlbedoDeficit =O[atTop] (fun T : ℝ ↦ (m.slabTransmittance T) ^ 2) := by
  have h_def :
      m.slabAlbedoDeficit =O[atTop] (fun T : ℝ ↦ Real.exp (-2 * (m.transportCoeff * T))) := by
    have h1 := m.slabAlbedoDeficit_isBigO
    have h2 : (fun T : ℝ ↦ m.slabAlbedoPrefactor * Real.exp (-2 * (m.transportCoeff * T))) =O[atTop]
        (fun T : ℝ ↦ Real.exp (-2 * (m.transportCoeff * T))) :=
      (isBigO_refl _ atTop).const_mul_left m.slabAlbedoPrefactor
    have h3 : (fun T : ℝ ↦ Real.exp (-4 * (m.transportCoeff * T))) =O[atTop]
        (fun T : ℝ ↦ Real.exp (-2 * (m.transportCoeff * T))) := by
      rw [isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        abs_of_pos (Real.exp_pos _), one_mul]
      exact Real.exp_le_exp.mpr (by nlinarith [m.transportCoeff_pos])
    simpa using h1.trans h3 |>.add h2
  have h_exp_le_tr :
      (fun T : ℝ ↦ Real.exp (-2 * (m.transportCoeff * T))) =O[atTop]
        (fun T : ℝ ↦ (m.slabTransmittance T) ^ 2) := by
    rw [isBigO_iff]
    refine ⟨1 / m.slabTransmittancePrefactor ^ 2, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      abs_of_pos (sq_pos_of_pos (m.slabTransmittance_pos hT))]
    have hq_pos : 0 < m.slabImageRatio T := m.slabImageRatio_pos T
    have hq_lt_one : m.slabImageRatio T < 1 := m.slabImageRatio_lt_one hT
    have h_tr_ge : m.slabTransmittancePrefactor * Real.exp (-(m.transportCoeff * T)) ≤
        m.slabTransmittance T := by
      rw [slabTransmittance_def, slabTransmittancePrefactor_def]
      have h_neg : -m.transportCoeff * T = -(m.transportCoeff * T) := by ring
      rw [h_neg]
      have h_one_le : 1 ≤ 1 / (1 - m.slabImageRatio T) :=
        (one_le_div (sub_pos.mpr hq_lt_one)).mpr (by linarith)
      have h_pref_pos : 0 < (m.alphaPrime / 2) *
          ((1 / m.realImageFactor - m.virtualImageFactor) +
            m.farFaceBoundaryFactor * (1 / m.virtualImageFactor - m.realImageFactor)) :=
        m.slabTransmittancePrefactor_pos
      have h_base_nonneg : 0 ≤ (m.alphaPrime / 2) * Real.exp (-(m.transportCoeff * T)) *
          ((1 / m.realImageFactor - m.virtualImageFactor) +
            m.farFaceBoundaryFactor * (1 / m.virtualImageFactor - m.realImageFactor)) := by
        have h_sum_pos : 0 < (1 / m.realImageFactor - m.virtualImageFactor) +
            m.farFaceBoundaryFactor * (1 / m.virtualImageFactor - m.realImageFactor) := by
          have : 0 < m.alphaPrime / 2 := div_pos m.alphaPrime_pos (by norm_num)
          nlinarith
        exact mul_nonneg (mul_nonneg (div_pos m.alphaPrime_pos (by norm_num)).le
          (Real.exp_pos _).le) h_sum_pos.le
      calc
        (m.alphaPrime / 2) *
            ((1 / m.realImageFactor - m.virtualImageFactor) +
              m.farFaceBoundaryFactor * (1 / m.virtualImageFactor - m.realImageFactor)) *
            Real.exp (-(m.transportCoeff * T))
          = (m.alphaPrime / 2) * Real.exp (-(m.transportCoeff * T)) *
              ((1 / m.realImageFactor - m.virtualImageFactor) +
                m.farFaceBoundaryFactor * (1 / m.virtualImageFactor - m.realImageFactor)) * 1 := by
            ring
        _ ≤ (m.alphaPrime / 2) * Real.exp (-(m.transportCoeff * T)) *
              ((1 / m.realImageFactor - m.virtualImageFactor) +
                m.farFaceBoundaryFactor * (1 / m.virtualImageFactor - m.realImageFactor)) *
              (1 / (1 - m.slabImageRatio T)) :=
            mul_le_mul_of_nonneg_left h_one_le h_base_nonneg
        _ = (m.alphaPrime / 2) * Real.exp (-(m.transportCoeff * T)) *
              (((1 / m.realImageFactor - m.virtualImageFactor) +
                  m.farFaceBoundaryFactor * (1 / m.virtualImageFactor - m.realImageFactor)) /
                (1 - m.slabImageRatio T)) := by
            ring
    have h_sq : (m.slabTransmittancePrefactor * Real.exp (-(m.transportCoeff * T))) ^ 2 ≤
        (m.slabTransmittance T) ^ 2 :=
      pow_le_pow_left₀
        (mul_nonneg m.slabTransmittancePrefactor_pos.le (Real.exp_pos _).le) h_tr_ge 2
    have h_exp_sq : (m.slabTransmittancePrefactor * Real.exp (-(m.transportCoeff * T))) ^ 2 =
        m.slabTransmittancePrefactor ^ 2 * Real.exp (-2 * (m.transportCoeff * T)) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2; ring
    rw [h_exp_sq] at h_sq
    rw [one_div_mul_eq_div, le_div_iff₀' (sq_pos_of_pos m.slabTransmittancePrefactor_pos)]
    exact h_sq
  exact h_def.trans h_exp_le_tr

/-- Thickness-corrected dipole albedo multiplier $\kappa(\tau) = R(\tau \ell_d) / R_\infty$
(Section 3 line 480 and Section 4 line 679). -/
@[expose]
def thicknessCorrectionRatio (tau : ℝ) : ℝ :=
  m.slabAlbedo (tau * m.diffusionLength) / m.dipoleAlbedo

theorem thicknessCorrectionRatio_def (tau : ℝ) :
    m.thicknessCorrectionRatio tau =
      m.slabAlbedo (tau * m.diffusionLength) / m.dipoleAlbedo := rfl

/-- Scaling the semi-infinite dipole albedo $R_\infty$ by $\kappa(\tau)$ recovers the exact
finite-slab albedo $R(\tau \ell_d)$. -/
theorem dipoleAlbedo_mul_thicknessCorrectionRatio (tau : ℝ) :
    m.dipoleAlbedo * m.thicknessCorrectionRatio tau = m.slabAlbedo (tau * m.diffusionLength) := by
  rw [thicknessCorrectionRatio_def]
  exact mul_div_cancel₀ _ m.dipoleAlbedo_pos.ne'

/-- Positivity of $\kappa(\tau) > 0$ for every diffusive optical thickness
$\tau > \kappa z_r$. -/
theorem thicknessCorrectionRatio_pos {tau : ℝ} (htau : m.transportCoeff * m.realSourceDepth < tau) :
    0 < m.thicknessCorrectionRatio tau := by
  rw [thicknessCorrectionRatio_def]
  have htau_pos : 0 < tau :=
    lt_trans (mul_pos m.transportCoeff_pos m.realSourceDepth_pos) htau
  have hT_pos : 0 < tau * m.diffusionLength := mul_pos htau_pos m.diffusionLength_pos
  have h_thick : m.realSourceDepth < tau * m.diffusionLength + m.extrapolationDist := by
    have h1 : m.realSourceDepth < tau * m.diffusionLength := by
      rw [diffusionLength_def, mul_one_div, lt_div_iff₀ m.transportCoeff_pos]
      linarith
    linarith [m.extrapolationDist_pos]
  exact div_pos (m.slabAlbedo_pos hT_pos h_thick) m.dipoleAlbedo_pos

/-- Strict upper bound $\kappa(\tau) < 1$ for every positive optical thickness $\tau > 0$,
quantifying the thin-feature over-glow suppression (Section 4, lines 680–682). -/
theorem thicknessCorrectionRatio_lt_one {tau : ℝ} (htau : 0 < tau) :
    m.thicknessCorrectionRatio tau < 1 := by
  rw [thicknessCorrectionRatio_def, div_lt_one m.dipoleAlbedo_pos]
  exact m.slabAlbedo_lt_dipoleAlbedo (mul_pos htau m.diffusionLength_pos)

private lemma tendsto_exp_neg_mul_diffusionLength {c : ℝ} (hc : 0 < c) :
    Tendsto (fun tau : ℝ ↦ Real.exp (-c * (m.transportCoeff * (tau * m.diffusionLength))))
      atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  have h_simp : (fun tau : ℝ ↦ -c * (m.transportCoeff * (tau * m.diffusionLength))) =
      fun tau : ℝ ↦ (-c) * tau := by
    ext tau
    calc
      -c * (m.transportCoeff * (tau * m.diffusionLength))
        = (-c) * (m.transportCoeff * m.diffusionLength) * tau := by ring
      _ = (-c) * tau := by rw [m.transportCoeff_mul_diffusionLength, mul_one]
  rw [h_simp]
  exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id

/-- Thick-feature limit $\lim_{\tau \to \infty} \kappa(\tau) = 1$: the thickness correction
leaves optically thick regions unchanged (Section 4, line 680). -/
theorem tendsto_thicknessCorrectionRatio_atTop :
    Tendsto m.thicknessCorrectionRatio atTop (𝓝 1) := by
  have h_sub : Tendsto (fun tau : ℝ ↦ 1 - m.thicknessCorrectionRatio tau) atTop (𝓝 0) := by
    have h_eq : (fun tau : ℝ ↦ 1 - m.thicknessCorrectionRatio tau) =
        fun tau : ℝ ↦ m.slabAlbedoDeficit (tau * m.diffusionLength) := by
      ext tau
      rw [thicknessCorrectionRatio_def, slabAlbedoDeficit_def]
    rw [h_eq]
    have h_lin : Tendsto (fun tau : ℝ ↦ tau * m.diffusionLength) atTop atTop :=
      Tendsto.atTop_mul_const m.diffusionLength_pos tendsto_id
    have h_bigO := m.slabAlbedoDeficit_isBigO.comp_tendsto h_lin
    have h_diff_lim : Tendsto (fun tau : ℝ ↦
        m.slabAlbedoDeficit (tau * m.diffusionLength) -
          m.slabAlbedoPrefactor *
            Real.exp (-2 * (m.transportCoeff * (tau * m.diffusionLength)))) atTop (𝓝 0) :=
      h_bigO.trans_tendsto (m.tendsto_exp_neg_mul_diffusionLength (by norm_num : (0 : ℝ) < 4))
    have h_lead : Tendsto (fun tau : ℝ ↦
        m.slabAlbedoPrefactor *
          Real.exp (-2 * (m.transportCoeff * (tau * m.diffusionLength)))) atTop (𝓝 0) := by
      simpa using (m.tendsto_exp_neg_mul_diffusionLength (by norm_num : (0 : ℝ) < 2)).const_mul
        m.slabAlbedoPrefactor
    simpa using h_diff_lim.add h_lead
  have h_one_sub := h_sub.const_sub 1
  simpa using h_one_sub

end ScatteringMedium

/-- Estimator branch selected by the per-pixel regime-aware hybrid rule
(Section 5.3, lines 887–893). -/
inductive SubsurfaceEstimatorBranch where
  /-- Geometry-exact grid-free screened-Poisson Walk on Spheres solver. -/
  | gridFreeWalkOnSpheres
  /-- Closed-form thickness-corrected dipole profile $\kappa(\tau) R_d(r)$. -/
  | thicknessCorrectedDipole
  deriving DecidableEq, Repr

/-- **Per-pixel illumination regime selector** (Section 5.3,
lines 889–891): given the surface-normal to light cosine $\mathbf{n} \cdot \mathbf{l}$, routes
back-lit pixels ($\mathbf{n} \cdot \mathbf{l} < 0$, where transmission through local thickness
dominates) to the grid-free Walk-on-Spheres solver and front/side-lit pixels
($\mathbf{n} \cdot \mathbf{l} \ge 0$) to the thickness-corrected dipole. -/
@[expose]
def selectHybridEstimator (nDotL : ℝ) : SubsurfaceEstimatorBranch :=
  if nDotL < 0 then .gridFreeWalkOnSpheres else .thicknessCorrectedDipole

@[simp]
theorem selectHybridEstimator_eq_gridFree_iff (nDotL : ℝ) :
    selectHybridEstimator nDotL = .gridFreeWalkOnSpheres ↔ nDotL < 0 := by
  simp [selectHybridEstimator]

@[simp]
theorem selectHybridEstimator_eq_corrected_iff (nDotL : ℝ) :
    selectHybridEstimator nDotL = .thicknessCorrectedDipole ↔ 0 ≤ nDotL := by
  simp [selectHybridEstimator]

end Papers.arxiv_2606_29387
