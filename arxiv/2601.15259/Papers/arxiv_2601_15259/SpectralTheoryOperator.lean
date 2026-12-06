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

public import Papers.arxiv_2601_15259.PlasmaDispersionRoots
public import PaperLib.Analysis.UnboundedOperator.RealMultiplication
public import PaperLib.Analysis.SectorialCalculus.UnboundedFredholm
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Weighted Velocity Hilbert Space, Zero-Mode Operator, and BGK Operator Definition

Weighted velocity Hilbert space $H_d = L^2(\mathbb{R}^d, \phi^{-1}\,dv)$, the Maxwellian
projection $P_\phi$, infinite-dimensionality of $H_d$ for $d \ge 1$, the bounded zero-mode
operator $\mathcal{L}_0$ with $\sigma(\mathcal{L}_0) = \{0, -\tau^{-1}\}$ and
$\sigma_{\mathrm{ess}}(\mathcal{L}_0) = \{-\tau^{-1}\}$, and the unbounded linear BGK
operator $\mathcal{L}_k$ on $H_d$ with its $k = 0$ spectral corollaries for `arXiv:2601.15259v1`.

## Main declarations

* `Papers.arxiv_2601_15259.MaxwellianVelHilbert`,
  `Papers.arxiv_2601_15259.maxwellianVelLp`,
  `Papers.arxiv_2601_15259.maxwellianProj`,
  `Papers.arxiv_2601_15259.not_finiteDimensional_maxwellianVelHilbert`: weighted velocity $L^2$
  space, normalized global Maxwellian vector, rank-1 projection, and infinite-dimensionality.
* `Papers.arxiv_2601_15259.bgkZeroBoundedOp`,
  `Papers.arxiv_2601_15259.spectrum_bgkZeroBoundedOp`,
  `Papers.arxiv_2601_15259.essentialSpectrum_bgkZeroBoundedOp`: bounded zero-mode BGK
  operator $\mathcal{L}_0$ and its spectrum and essential spectrum.
* `Papers.arxiv_2601_15259.bgkMultVelOp`,
  `Papers.arxiv_2601_15259.bgkTransportOp`,
  `Papers.arxiv_2601_15259.bgkOp`, `Papers.arxiv_2601_15259.bgkOp_zero_eq`,
  `Papers.arxiv_2601_15259.spectrum_bgkOp_zero`,
  `Papers.arxiv_2601_15259.essentialSpectrum_bgkOp_zero`: unbounded BGK operator
  $\mathcal{L}_k$, dense domain, pointwise action, and $k = 0$ spectral theory.

## Source correspondence

* `main.tex` (`arXiv:2601.15259v1`): Section 4.1
  (lines 288--300).

## Formalization Notes

* The $L^2$ space uses the inverse-Maxwellian weighted measure $\phi(v)^{-1}\,dv$ (on which the
  rank-1 projection $P_\phi f = \rho[f]\phi$ is orthogonal and
  $-\mathrm{i}(k\cdot v) - \tau^{-1} + \tau^{-1}P_\phi$ is closed and densely defined), matching
  Section 4.1 (`arXiv:2601.15259v1`, lines 290--305).
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Real Set Topology
open scoped ENNReal InnerProductSpace LinearPMap NNReal

namespace Papers.arxiv_2601_15259

local notation:max "VelSpace " d:max => EuclideanSpace ℝ (Fin d)

/-! ### 1. Weighted Velocity Hilbert Space and Maxwellian Projection -/

/-- The weighted velocity Hilbert space $H_d = L^2(\mathbb{R}^d, \phi^{-1}\,dv)$. -/
abbrev MaxwellianVelHilbert (d : ℕ) : Type := Lp ℂ 2 (maxwellianWeightedVelMeasure d)

/-- Mutual absolute continuity: `maxwellianWeightedVelMeasure d ≪ volume`. -/
theorem maxwellianWeightedVelMeasure_absolutelyContinuous (d : ℕ) :
    maxwellianWeightedVelMeasure d ≪ volume := by
  rw [maxwellianWeightedVelMeasure_def]
  exact withDensity_absolutelyContinuous _ _

/-- Mutual absolute continuity: `volume ≪ maxwellianWeightedVelMeasure d`. -/
theorem volume_absolutelyContinuous_maxwellianWeightedVelMeasure (d : ℕ) :
    volume ≪ maxwellianWeightedVelMeasure d := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
  rw [maxwellianWeightedVelMeasure_def, withDensity_apply _ hs] at hs0
  have hw : Measurable (fun v : VelSpace d ↦ ENNReal.ofReal (standardMaxwellian d v)⁻¹) :=
    (((contDiff_standardMaxwellian d).continuous.inv₀
      fun v ↦ (globalMaxwellian_pos one_pos one_pos 0 v).ne').measurable).ennreal_ofReal
  have hae := (lintegral_eq_zero_iff hw).mp hs0
  have hae_s : ∀ᵐ v ∂volume.restrict s, False := by
    filter_upwards [hae] with v hv
    exact (ENNReal.ofReal_pos.mpr
      (inv_pos.mpr (globalMaxwellian_pos one_pos one_pos 0 v))).ne' hv
  simpa [ae_iff, Measure.restrict_apply_univ] using hae_s

/-- The global Maxwellian $\phi$ viewed as a unit vector in `MaxwellianVelHilbert d`. -/
def maxwellianVelLp (d : ℕ) : MaxwellianVelHilbert d :=
  (memLp_standardMaxwellian_two_weighted d).toLp (fun v : VelSpace d ↦ (standardMaxwellian d v : ℂ))

theorem maxwellianVelLp_def (d : ℕ) :
    maxwellianVelLp d =
      (memLp_standardMaxwellian_two_weighted d).toLp
        (fun v : VelSpace d ↦ (standardMaxwellian d v : ℂ)) :=
  (rfl)

/-- Almost-everywhere evaluation of `maxwellianVelLp d` under `maxwellianWeightedVelMeasure d`. -/
theorem coeFn_maxwellianVelLp (d : ℕ) :
    (maxwellianVelLp d : VelSpace d → ℂ) =ᵐ[maxwellianWeightedVelMeasure d]
      fun v ↦ (standardMaxwellian d v : ℂ) :=
  (memLp_standardMaxwellian_two_weighted d).coeFn_toLp

/-- Almost-everywhere evaluation of `maxwellianVelLp d` under Lebesgue measure `volume`. -/
theorem coeFn_maxwellianVelLp_volume (d : ℕ) :
    (maxwellianVelLp d : VelSpace d → ℂ) =ᵐ[volume] fun v ↦ (standardMaxwellian d v : ℂ) :=
  (coeFn_maxwellianVelLp d).filter_mono
    (volume_absolutelyContinuous_maxwellianWeightedVelMeasure d).ae_le

private lemma inner_maxwellianVelLp_ae_eq {d : ℕ} (f : MaxwellianVelHilbert d) :
    (fun v : VelSpace d ↦
        (ENNReal.ofReal (standardMaxwellian d v)⁻¹).toReal •
          ⟪(maxwellianVelLp d : VelSpace d → ℂ) v, (f : VelSpace d → ℂ) v⟫_ℂ)
      =ᵐ[volume] (f : VelSpace d → ℂ) := by
  filter_upwards [coeFn_maxwellianVelLp_volume d] with v hv
  have hpos : 0 < standardMaxwellian d v := globalMaxwellian_pos one_pos one_pos 0 v
  have hw : (ENNReal.ofReal (standardMaxwellian d v)⁻¹).toReal = (standardMaxwellian d v)⁻¹ :=
    ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le)
  rw [hw, hv, Complex.real_smul, RCLike.inner_apply, Complex.conj_ofReal,
    mul_comm ((f : VelSpace d → ℂ) v), ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hpos.ne', Complex.ofReal_one, one_mul]

/-- Every element of $H_d = L^2(\mathbb{R}^d, \phi^{-1}\,dv)$ is Lebesgue-integrable on
$\mathbb{R}^d$. -/
theorem integrable_of_mem_maxwellianLp {d : ℕ} (f : MaxwellianVelHilbert d) :
    MeasureTheory.Integrable (f : VelSpace d → ℂ) := by
  have hint : Integrable
      (fun v : VelSpace d ↦ ⟪(maxwellianVelLp d : VelSpace d → ℂ) v, (f : VelSpace d → ℂ) v⟫_ℂ)
      (maxwellianWeightedVelMeasure d) := L2.integrable_inner (maxwellianVelLp d) f
  have hw : Measurable (fun v : VelSpace d ↦ ENNReal.ofReal (standardMaxwellian d v)⁻¹) :=
    (((contDiff_standardMaxwellian d).continuous.inv₀
      fun v ↦ (globalMaxwellian_pos one_pos one_pos 0 v).ne').measurable).ennreal_ofReal
  have hwd (F : VelSpace d → ℂ) : Integrable F (maxwellianWeightedVelMeasure d) ↔
      Integrable (fun v ↦ (ENNReal.ofReal (standardMaxwellian d v)⁻¹).toReal • F v) := by
    rw [maxwellianWeightedVelMeasure_def,
      integrable_withDensity_iff_integrable_smul' hw
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact ((hwd _).mp hint).congr (inner_maxwellianVelLp_ae_eq f)

/-- Exact pairing identity $\rho[f] = \langle \phi, f \rangle_{H_d}$ for all $f \in H_d$. -/
theorem velMassDensity_eq_inner_maxwellianVelLp {d : ℕ} (f : MaxwellianVelHilbert d) :
    velMassDensity (f : VelSpace d → ℂ) = ⟪maxwellianVelLp d, f⟫_ℂ := by
  have hw : Measurable (fun v : VelSpace d ↦ ENNReal.ofReal (standardMaxwellian d v)⁻¹) :=
    (((contDiff_standardMaxwellian d).continuous.inv₀
      fun v ↦ (globalMaxwellian_pos one_pos one_pos 0 v).ne').measurable).ennreal_ofReal
  have hwd (F : VelSpace d → ℂ) :
      ∫ v, F v ∂(maxwellianWeightedVelMeasure d) =
        ∫ v, (ENNReal.ofReal (standardMaxwellian d v)⁻¹).toReal • F v := by
    rw [maxwellianWeightedVelMeasure_def,
      integral_withDensity_eq_integral_toReal_smul hw
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [L2.inner_def, hwd, integral_congr_ae (inner_maxwellianVelLp_ae_eq f), velMassDensity_def]

/-- The Maxwellian vector $\phi \in H_d$ has unit norm $\lVert \phi \rVert_{H_d} = 1$. -/
@[simp] theorem norm_maxwellianVelLp (d : ℕ) : ‖maxwellianVelLp d‖ = 1 := by
  have hsq : ‖maxwellianVelLp d‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    have hin :
        ((‖maxwellianVelLp d‖ ^ 2 : ℝ) : ℂ) = ⟪maxwellianVelLp d, maxwellianVelLp d⟫_ℂ := by
      simp [inner_self_eq_norm_sq_to_K]
    rw [hin, ← velMassDensity_eq_inner_maxwellianVelLp, velMassDensity_def,
      integral_congr_ae (coeFn_maxwellianVelLp_volume d), ← velMassDensity_def,
      velMassDensity_standardMaxwellian, Complex.ofReal_one]
  nlinarith [norm_nonneg (maxwellianVelLp d)]

/-- Nonzero witness `maxwellianVelLp d ≠ 0`. -/
theorem maxwellianVelLp_ne_zero (d : ℕ) : maxwellianVelLp d ≠ 0 := by
  intro h; have h1 := norm_maxwellianVelLp d; rw [h, norm_zero] at h1; norm_num at h1

/-- Orthogonal rank-1 Maxwellian projection $P_\phi f = \langle \phi, f \rangle_{H_d}\,\phi$ on
$H_d$. -/
def maxwellianProj (d : ℕ) : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d :=
  InnerProductSpace.rankOne ℂ (maxwellianVelLp d) (maxwellianVelLp d)

theorem maxwellianProj_def (d : ℕ) :
    maxwellianProj d = InnerProductSpace.rankOne ℂ (maxwellianVelLp d) (maxwellianVelLp d) :=
  (rfl)

@[simp] theorem maxwellianProj_apply (d : ℕ) (f : MaxwellianVelHilbert d) :
    maxwellianProj d f = ⟪maxwellianVelLp d, f⟫_ℂ • maxwellianVelLp d := (rfl)

/-- Action of `maxwellianProj d` expressed via `velMassDensity`. -/
theorem maxwellianProj_apply_eq_velMassDensity (d : ℕ) (f : MaxwellianVelHilbert d) :
    maxwellianProj d f = velMassDensity (f : VelSpace d → ℂ) • maxwellianVelLp d := by
  rw [maxwellianProj_apply, velMassDensity_eq_inner_maxwellianVelLp]

theorem maxwellianProj_maxwellianVelLp (d : ℕ) :
    maxwellianProj d (maxwellianVelLp d) = maxwellianVelLp d := by
  rw [maxwellianProj_apply, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_maxwellianVelLp]
  simp

/-- Idempotence `maxwellianProj d * maxwellianProj d = maxwellianProj d`. -/
theorem maxwellianProj_mul_self (d : ℕ) :
    maxwellianProj d * maxwellianProj d = maxwellianProj d :=
  InnerProductSpace.isIdempotentElem_rankOne_self (norm_maxwellianVelLp d)

theorem maxwellianProj_idem (d : ℕ) (f : MaxwellianVelHilbert d) :
    maxwellianProj d (maxwellianProj d f) = maxwellianProj d f :=
  DFunLike.congr_fun (maxwellianProj_mul_self d) f

/-- Operator norm `‖maxwellianProj d‖ = 1`. -/
@[simp] theorem norm_maxwellianProj (d : ℕ) : ‖maxwellianProj d‖ = 1 := by
  rw [maxwellianProj_def, InnerProductSpace.norm_rankOne, norm_maxwellianVelLp, mul_one]

/-- `maxwellianProj d` has finite-dimensional range (at most dimension 1). -/
theorem hasFiniteRange_maxwellianProj (d : ℕ) :
    LinearMap.HasFiniteRange
      (maxwellianProj d : MaxwellianVelHilbert d →ₗ[ℂ] MaxwellianVelHilbert d) := by
  have hle :
      LinearMap.range (maxwellianProj d : MaxwellianVelHilbert d →ₗ[ℂ] MaxwellianVelHilbert d) ≤
        Submodule.span ℂ {maxwellianVelLp d} := by
    rintro _ ⟨f, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have _ : FiniteDimensional ℂ (Submodule.span ℂ {maxwellianVelLp d}) := inferInstance
  have _ : FiniteDimensional ℂ
      (LinearMap.range
        (maxwellianProj d : MaxwellianVelHilbert d →ₗ[ℂ] MaxwellianVelHilbert d)) :=
    Submodule.finiteDimensional_of_le hle
  exact Module.Finite.iff_fg.mp inferInstance

/-- `maxwellianProj d` is a compact operator on `MaxwellianVelHilbert d`. -/
theorem isCompactOperator_maxwellianProj (d : ℕ) : IsCompactOperator (maxwellianProj d) :=
  (hasFiniteRange_maxwellianProj d).isCompactOperator

private lemma norm_euclideanSingle_one {d : ℕ} (j : Fin d) :
    ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [EuclideanSpace.single, PiLp.single_apply]
  nlinarith [norm_nonneg (EuclideanSpace.single j (1 : ℝ))]

/-- For every dimension $d \ge 1$, the weighted velocity Hilbert space $H_d$ is
infinite-dimensional. -/
theorem not_finiteDimensional_maxwellianVelHilbert {d : ℕ} (hd : 1 ≤ d) :
    ¬ FiniteDimensional ℂ (MaxwellianVelHilbert d) := by
  intro hfin_dim
  let j₀ : Fin d := ⟨0, hd⟩
  let e₀ : VelSpace d := EuclideanSpace.single j₀ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := norm_euclideanSingle_one j₀
  let B : ℕ → Set (VelSpace d) := fun n ↦ Metric.ball ((3 * (n : ℝ)) • e₀) 1
  have hB_meas : ∀ n, MeasurableSet (B n) := fun _ ↦ measurableSet_ball
  have hB_fin : ∀ n, maxwellianWeightedVelMeasure d (B n) ≠ ⊤ := fun n ↦ by
    let C : ℝ := (2 * Real.pi) ^ ((d : ℝ) / 2) * Real.exp ((3 * (n : ℝ) + 1) ^ 2 / 2)
    have hvol : volume (B n) ≠ ⊤ :=
      ((measure_mono Metric.ball_subset_closedBall).trans_lt
        (isCompact_closedBall _ 1).measure_lt_top).ne
    rw [maxwellianWeightedVelMeasure_def, withDensity_apply _ (hB_meas n)]
    refine ne_of_lt ?_
    calc ∫⁻ v in B n, ENNReal.ofReal (standardMaxwellian d v)⁻¹ ∂volume
        ≤ ∫⁻ _ in B n, ENNReal.ofReal C ∂volume := by
          refine setLIntegral_mono' (hB_meas n) fun v hv ↦ ?_
          have hv_norm : ‖v‖ ≤ 3 * (n : ℝ) + 1 := by
            have hdist : ‖v - (3 * (n : ℝ)) • e₀‖ < 1 := by
              simpa [B, Metric.mem_ball, dist_eq_norm] using hv
            calc ‖v‖ = ‖(v - (3 * (n : ℝ)) • e₀) + (3 * (n : ℝ)) • e₀‖ := by abel_nf
              _ ≤ ‖v - (3 * (n : ℝ)) • e₀‖ + ‖(3 * (n : ℝ)) • e₀‖ := norm_add_le _ _
              _ ≤ 1 + (3 * (n : ℝ)) * 1 := by
                  rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀]; linarith
              _ = 3 * (n : ℝ) + 1 := by ring
          have hmax : (standardMaxwellian d v)⁻¹ ≤ C := by
            simp only [standardMaxwellian_apply, globalMaxwellian_apply, one_mul, mul_one, sub_zero]
            rw [mul_inv, ← Real.rpow_neg Real.two_pi_pos.le, ← Real.exp_neg]
            have h1 : (-( (-(d : ℝ) / 2) )) = (d : ℝ) / 2 := by ring
            have h2 : -(-‖v‖ ^ 2 / 2) ≤ (3 * (n : ℝ) + 1) ^ 2 / 2 := by
              nlinarith [norm_nonneg v]
            rw [h1]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by positivity)
          exact ENNReal.ofReal_le_ofReal hmax
      _ < ⊤ := by
          rw [setLIntegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol.lt_top
  have hB_ne : ∀ n, maxwellianWeightedVelMeasure d (B n) ≠ 0 := fun n h0 ↦
    (Metric.isOpen_ball.measure_pos volume ⟨_, Metric.mem_ball_self zero_lt_one⟩).ne'
      (volume_absolutelyContinuous_maxwellianWeightedVelMeasure d h0)
  let g : ℕ → MaxwellianVelHilbert d :=
    fun n ↦ indicatorConstLp 2 (hB_meas n) (hB_fin n) (1 : ℂ)
  have hg_pos : ∀ n, 0 < ‖g n‖ := fun n ↦ by
    rw [norm_indicatorConstLp (by norm_num) (by simp), norm_one, one_mul]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos (hB_ne n) (hB_fin n)) _
  have hdisj : ∀ {m n : ℕ}, m ≠ n → Disjoint (B m) (B n) := fun {m n} hmn ↦ by
    rw [Set.disjoint_iff]; rintro v ⟨hm, hn⟩
    have hm' : dist v ((3 * (m : ℝ)) • e₀) < 1 := hm
    have hn' : dist v ((3 * (n : ℝ)) • e₀) < 1 := hn
    have hd1 : dist ((3 * (m : ℝ)) • e₀) ((3 * (n : ℝ)) • e₀) < 2 := by
      linarith [dist_triangle_left ((3 * (m : ℝ)) • e₀) ((3 * (n : ℝ)) • e₀) v]
    have hd2 : dist ((3 * (m : ℝ)) • e₀) ((3 * (n : ℝ)) • e₀) = 3 * |(m : ℝ) - n| := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, he₀, mul_one,
        show (3 * (m : ℝ) - 3 * (n : ℝ)) = 3 * ((m : ℝ) - n) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have habs : (1 : ℝ) ≤ |(m : ℝ) - n| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Nat.cast_injective.ne hmn))
    linarith
  have horth_g : ∀ {m n : ℕ}, m ≠ n → ⟪g m, g n⟫_ℂ = 0 := fun {m n} hmn ↦ by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards
      [indicatorConstLp_coeFn (p := 2) (hs := hB_meas m) (hμs := hB_fin m) (c := (1 : ℂ)),
       indicatorConstLp_coeFn (p := 2) (hs := hB_meas n) (hμs := hB_fin n) (c := (1 : ℂ))]
      with v hvm hvn
    rw [hvm, hvn]
    by_cases hv : v ∈ B m
    · have hnv : v ∉ B n := Set.disjoint_left.mp (hdisj hmn) hv
      simp [hnv]
    · simp [hv]
  let u : ℕ → MaxwellianVelHilbert d := fun n ↦ ((‖g n‖ : ℝ) : ℂ)⁻¹ • g n
  have hu_orth : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro m n
    by_cases hmn : m = n
    · subst hmn
      have hn0 : ‖g m‖ ≠ 0 := (hg_pos m).ne'
      have hn0c : (‖g m‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn0
      dsimp only [u]
      rw [inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      simp only [↓reduceIte]
      field_simp [hn0c]; rfl
    · dsimp only [u]
      rw [inner_smul_left, inner_smul_right, horth_g hmn, mul_zero, mul_zero]
      simp [hmn]
  let N : ℕ := Module.finrank ℂ (MaxwellianVelHilbert d) + 1
  have hli : LinearIndependent ℂ (fun i : Fin N ↦ u i.1) :=
    (hu_orth.comp _ Fin.val_injective).linearIndependent
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard; omega

/-! ### 2. Bounded Zero-Mode Operator $\mathcal{L}_0$ -/

/-- The bounded zero-mode BGK collision operator
$\mathcal{L}_0 f = -\tau^{-1}(f - \rho[f]\phi) = \tau^{-1}(P_\phi - I)f$ on $H_d$. -/
def bgkZeroBoundedOp (d : ℕ) (τ : ℝ) : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d :=
  (τ : ℂ)⁻¹ • (maxwellianProj d - ContinuousLinearMap.id ℂ (MaxwellianVelHilbert d))

theorem bgkZeroBoundedOp_def (d : ℕ) (τ : ℝ) :
    bgkZeroBoundedOp d τ =
      (τ : ℂ)⁻¹ • (maxwellianProj d - ContinuousLinearMap.id ℂ (MaxwellianVelHilbert d)) :=
  (rfl)

theorem bgkZeroBoundedOp_apply (d : ℕ) (τ : ℝ) (f : MaxwellianVelHilbert d) :
    bgkZeroBoundedOp d τ f = (τ : ℂ)⁻¹ • (maxwellianProj d f - f) := (rfl)

@[simp] theorem bgkZeroBoundedOp_maxwellianVelLp (d : ℕ) (τ : ℝ) :
    bgkZeroBoundedOp d τ (maxwellianVelLp d) = 0 := by
  rw [bgkZeroBoundedOp_apply, maxwellianProj_maxwellianVelLp, sub_self, smul_zero]

/-- On the orthogonal complement $\phi^\perp$, $\mathcal{L}_0$ acts as scalar multiplication by
$-\tau^{-1}$. -/
theorem bgkZeroBoundedOp_of_inner_eq_zero {d : ℕ} (τ : ℝ) {f : MaxwellianVelHilbert d}
    (hf : ⟪maxwellianVelLp d, f⟫_ℂ = 0) :
    bgkZeroBoundedOp d τ f = -(τ : ℂ)⁻¹ • f := by
  rw [bgkZeroBoundedOp_apply, maxwellianProj_apply, hf, zero_smul, zero_sub, smul_neg, neg_smul]

/-- Explicit Sherman--Morrison resolvent operator for $z I - \mathcal{L}_0$ when $z \neq 0$ and
$z \neq -\tau^{-1}$. -/
def bgkZeroBoundedResolvent (d : ℕ) (τ : ℝ) (z : ℂ) :
    MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d :=
  (z + (τ : ℂ)⁻¹)⁻¹ •
    (ContinuousLinearMap.id ℂ (MaxwellianVelHilbert d) + ((τ : ℂ)⁻¹ / z) • maxwellianProj d)

theorem bgkZeroBoundedResolvent_def (d : ℕ) (τ : ℝ) (z : ℂ) :
    bgkZeroBoundedResolvent d τ z =
      (z + (τ : ℂ)⁻¹)⁻¹ •
        (ContinuousLinearMap.id ℂ (MaxwellianVelHilbert d) +
          ((τ : ℂ)⁻¹ / z) • maxwellianProj d) :=
  (rfl)

/-- Right inverse `(z • 1 - bgkZeroBoundedOp d τ) * bgkZeroBoundedResolvent d τ z = 1`. -/
theorem bgkZeroBoundedOp_sub_mul_resolvent (d : ℕ) {τ : ℝ} (hτ : τ ≠ 0) {z : ℂ}
    (hz0 : z ≠ 0) (hzτ : z ≠ -(τ : ℂ)⁻¹) :
    (z • (1 : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d) - bgkZeroBoundedOp d τ) *
        bgkZeroBoundedResolvent d τ z = 1 := by
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  have hza : z + (τ : ℂ)⁻¹ ≠ 0 := fun h ↦ hzτ (eq_neg_of_add_eq_zero_left h)
  have h_op :
      z • (1 : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d) - bgkZeroBoundedOp d τ =
        (z + (τ : ℂ)⁻¹) • (1 : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d) -
          (τ : ℂ)⁻¹ • maxwellianProj d := by
    ext1 f
    simp only [sub_apply, smul_apply, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply, bgkZeroBoundedOp_apply]
    module
  rw [h_op, bgkZeroBoundedResolvent_def, ← ContinuousLinearMap.one_def]
  ext1 f
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, sub_apply, add_apply,
    smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, map_add, map_smul,
    maxwellianProj_idem]
  have hcoeff1 : (z + (τ : ℂ)⁻¹)⁻¹ * (z + (τ : ℂ)⁻¹) = 1 := inv_mul_cancel₀ hza
  have hcoeff2 :
      (z + (τ : ℂ)⁻¹)⁻¹ * ((τ : ℂ)⁻¹ / z) * (z + (τ : ℂ)⁻¹) -
        (z + (τ : ℂ)⁻¹)⁻¹ * (τ : ℂ)⁻¹ -
        (z + (τ : ℂ)⁻¹)⁻¹ * ((τ : ℂ)⁻¹ / z) * (τ : ℂ)⁻¹ = 0 := by
    field_simp [hza, hz0, hτc]; ring
  trans ((z + (τ : ℂ)⁻¹)⁻¹ * (z + (τ : ℂ)⁻¹)) • f +
    ((z + (τ : ℂ)⁻¹)⁻¹ * ((τ : ℂ)⁻¹ / z) * (z + (τ : ℂ)⁻¹) -
      (z + (τ : ℂ)⁻¹)⁻¹ * (τ : ℂ)⁻¹ -
      (z + (τ : ℂ)⁻¹)⁻¹ * ((τ : ℂ)⁻¹ / z) * (τ : ℂ)⁻¹) • maxwellianProj d f
  · simp only [smul_add, smul_sub, smul_smul]; module
  · rw [hcoeff1, hcoeff2, one_smul, zero_smul, add_zero]

/-- Left inverse `bgkZeroBoundedResolvent d τ z * (z • 1 - bgkZeroBoundedOp d τ) = 1`. -/
theorem bgkZeroBoundedResolvent_mul_sub (d : ℕ) {τ : ℝ} (hτ : τ ≠ 0) {z : ℂ}
    (hz0 : z ≠ 0) (hzτ : z ≠ -(τ : ℂ)⁻¹) :
    bgkZeroBoundedResolvent d τ z *
        (z • (1 : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d) -
          bgkZeroBoundedOp d τ) = 1 := by
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  have hza : z + (τ : ℂ)⁻¹ ≠ 0 := fun h ↦ hzτ (eq_neg_of_add_eq_zero_left h)
  have h_op :
      z • (1 : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d) - bgkZeroBoundedOp d τ =
        (z + (τ : ℂ)⁻¹) • (1 : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d) -
          (τ : ℂ)⁻¹ • maxwellianProj d := by
    ext1 f
    simp only [sub_apply, smul_apply, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply, bgkZeroBoundedOp_apply]
    module
  rw [h_op, bgkZeroBoundedResolvent_def, ← ContinuousLinearMap.one_def]
  ext1 f
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, sub_apply, add_apply,
    smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, map_sub, map_smul,
    maxwellianProj_idem]
  have hcoeff1 : (z + (τ : ℂ)⁻¹) * (z + (τ : ℂ)⁻¹)⁻¹ = 1 := mul_inv_cancel₀ hza
  have hcoeff2 :
      (z + (τ : ℂ)⁻¹) * ((z + (τ : ℂ)⁻¹)⁻¹ * ((τ : ℂ)⁻¹ / z)) -
        (τ : ℂ)⁻¹ * (z + (τ : ℂ)⁻¹)⁻¹ -
        (τ : ℂ)⁻¹ * ((z + (τ : ℂ)⁻¹)⁻¹ * ((τ : ℂ)⁻¹ / z)) = 0 := by
    field_simp [hza, hz0, hτc]; ring
  trans ((z + (τ : ℂ)⁻¹) * (z + (τ : ℂ)⁻¹)⁻¹) • f +
    ((z + (τ : ℂ)⁻¹) * ((z + (τ : ℂ)⁻¹)⁻¹ * ((τ : ℂ)⁻¹ / z)) -
      (τ : ℂ)⁻¹ * (z + (τ : ℂ)⁻¹)⁻¹ -
      (τ : ℂ)⁻¹ * ((z + (τ : ℂ)⁻¹)⁻¹ * ((τ : ℂ)⁻¹ / z))) • maxwellianProj d f
  · simp only [smul_add, smul_smul]; module
  · rw [hcoeff1, hcoeff2, one_smul, zero_smul, add_zero]

private lemma exists_nonzero_inner_maxwellianVelLp_eq_zero {d : ℕ} (hd : 1 ≤ d) :
    ∃ f : MaxwellianVelHilbert d, f ≠ 0 ∧ ⟪maxwellianVelLp d, f⟫_ℂ = 0 := by
  have hnot_top : Submodule.span ℂ {maxwellianVelLp d} ≠ ⊤ := fun htop ↦ by
    have hfin : FiniteDimensional ℂ (Submodule.span ℂ {maxwellianVelLp d}) := inferInstance
    rw [htop] at hfin
    exact not_finiteDimensional_maxwellianVelHilbert hd (Module.Finite.equiv (Submodule.topEquiv))
  obtain ⟨g, hg⟩ : ∃ g : MaxwellianVelHilbert d, g ∉ Submodule.span ℂ {maxwellianVelLp d} := by
    by_contra! hall
    exact hnot_top (Submodule.eq_top_iff'.mpr hall)
  refine ⟨g - maxwellianProj d g, ?_, ?_⟩
  · intro h0
    apply hg
    have heq : g = ⟪maxwellianVelLp d, g⟫_ℂ • maxwellianVelLp d := by
      simpa [maxwellianProj_apply] using sub_eq_zero.mp h0
    rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [inner_sub_right, maxwellianProj_apply, inner_smul_right,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_maxwellianVelLp]
    simp

/-- Spectrum of the bounded zero-mode BGK operator:
$\sigma(\mathcal{L}_0) = \{0, -\tau^{-1}\}$ for $d \ge 1$ and $\tau > 0$. -/
theorem spectrum_bgkZeroBoundedOp {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ) :
    _root_.spectrum ℂ (bgkZeroBoundedOp d τ) = {(0 : ℂ), -(τ : ℂ)⁻¹} := by
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, _root_.spectrum.mem_iff,
    Algebra.algebraMap_eq_smul_one]
  constructor
  · intro hnot
    by_contra! hne
    exact hnot ⟨⟨z • 1 - bgkZeroBoundedOp d τ, bgkZeroBoundedResolvent d τ z,
      bgkZeroBoundedOp_sub_mul_resolvent d hτ.ne' hne.1 hne.2,
      bgkZeroBoundedResolvent_mul_sub d hτ.ne' hne.1 hne.2⟩, rfl⟩
  · rintro (rfl | rfl) hu
    · have hmul : (↑hu.unit⁻¹ : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d) *
          ((0 : ℂ) • (1 : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d) -
            bgkZeroBoundedOp d τ) = 1 :=
        (congrArg ((↑hu.unit⁻¹ : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d) * ·)
          hu.unit_spec.symm).trans hu.unit.inv_mul
      have hker : (↑hu.unit⁻¹ : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d)
          (((0 : ℂ) • (1 : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d) -
            bgkZeroBoundedOp d τ) (maxwellianVelLp d)) = maxwellianVelLp d := by
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hmul,
          ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
      simp only [zero_smul, zero_sub, neg_apply, bgkZeroBoundedOp_maxwellianVelLp, neg_zero,
        map_zero] at hker
      exact maxwellianVelLp_ne_zero d hker.symm
    · obtain ⟨f, hf0, hf_inner⟩ := exists_nonzero_inner_maxwellianVelLp_eq_zero hd
      have hmul : (↑hu.unit⁻¹ : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d) *
          (-(τ : ℂ)⁻¹ • (1 : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d) -
            bgkZeroBoundedOp d τ) = 1 :=
        (congrArg ((↑hu.unit⁻¹ : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d) * ·)
          hu.unit_spec.symm).trans hu.unit.inv_mul
      have hker : (↑hu.unit⁻¹ : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d)
          ((-(τ : ℂ)⁻¹ • (1 : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d) -
            bgkZeroBoundedOp d τ) f) = f := by
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hmul,
          ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
      have h0 : (-(τ : ℂ)⁻¹ • (1 : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d) -
          bgkZeroBoundedOp d τ) f = 0 := by
        rw [sub_apply, smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
          bgkZeroBoundedOp_of_inner_eq_zero τ hf_inner, sub_self]
      rw [h0, map_zero] at hker
      exact hf0 hker.symm

/-- Essential spectrum of the bounded zero-mode BGK operator:
$\sigma_{\mathrm{ess}}(\mathcal{L}_0) = \{-\tau^{-1}\}$ for $d \ge 1$ and $\tau > 0$. -/
theorem essentialSpectrum_bgkZeroBoundedOp {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ) :
    ContinuousLinearMap.essentialSpectrum ℂ (bgkZeroBoundedOp d τ) = {-(τ : ℂ)⁻¹} := by
  let _ := hτ
  have hsplit : bgkZeroBoundedOp d τ =
      (-(τ : ℂ)⁻¹ • (1 : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d)) +
        (τ : ℂ)⁻¹ • maxwellianProj d := by
    rw [bgkZeroBoundedOp_def, ContinuousLinearMap.one_def, smul_sub, neg_smul]; abel
  have hK : IsCompactOperator ((τ : ℂ)⁻¹ • maxwellianProj d) := by
    simpa using (isCompactOperator_maxwellianProj d).smul ((τ : ℂ)⁻¹)
  rw [hsplit, ContinuousLinearMap.essentialSpectrum_add_of_isCompactOperator _ hK]
  ext z
  rw [ContinuousLinearMap.mem_essentialSpectrum_iff, Set.mem_singleton_iff]
  have hsub : -(τ : ℂ)⁻¹ • (1 : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d) -
      z • (1 : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d) =
      (-(τ : ℂ)⁻¹ - z) • (1 : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d) := by
    rw [sub_smul]
  rw [hsub]
  constructor
  · intro hnot
    by_contra hne
    have hnz : -(τ : ℂ)⁻¹ - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    exact hnot (ContinuousLinearMap.IsFredholm.id.smul hnz)
  · rintro rfl hfred
    rw [sub_self, zero_smul] at hfred
    have hker : LinearMap.ker ((0 : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d) :
        MaxwellianVelHilbert d →ₗ[ℂ] MaxwellianVelHilbert d) = ⊤ := LinearMap.ker_zero
    have hfin : FiniteDimensional ℂ
        (LinearMap.ker ((0 : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d) :
          MaxwellianVelHilbert d →ₗ[ℂ] MaxwellianVelHilbert d)) := hfred.finite_ker
    rw [hker] at hfin
    exact not_finiteDimensional_maxwellianVelHilbert hd (Module.Finite.equiv Submodule.topEquiv)

/-! ### 3. Unbounded Linear BGK Operator $\mathcal{L}_k$ and $k = 0$ Corollaries -/

/-- The unbounded velocity multiplication operator $g \mapsto (k \cdot v) g$ on $H_d$. -/
def bgkMultVelOp (d : ℕ) (k : Fin d → ℤ) :
    MaxwellianVelHilbert d →ₗ.[ℂ] MaxwellianVelHilbert d :=
  MeasureTheory.mulRealLp (maxwellianWeightedVelMeasure d) (fun v ↦ ⟪intModeToEuclid k, v⟫_ℝ)

theorem bgkMultVelOp_def (d : ℕ) (k : Fin d → ℤ) :
    bgkMultVelOp d k =
      MeasureTheory.mulRealLp (maxwellianWeightedVelMeasure d)
        (fun v ↦ ⟪intModeToEuclid k, v⟫_ℝ) :=
  (rfl)

/-- Self-adjointness of `bgkMultVelOp d k` on `MaxwellianVelHilbert d`. -/
theorem isSelfAdjoint_bgkMultVelOp (d : ℕ) (k : Fin d → ℤ) :
    IsSelfAdjoint (bgkMultVelOp d k) :=
  isSelfAdjoint_mulRealLp _ _ (continuous_const.inner continuous_id).aemeasurable

/-- The unbounded free-streaming + relaxation operator
$T_k g = -\mathrm{i}(k\cdot v) g - \tau^{-1} g$ on $H_d$. -/
def bgkTransportOp (d : ℕ) (τ : ℝ) (k : Fin d → ℤ) :
    MaxwellianVelHilbert d →ₗ.[ℂ] MaxwellianVelHilbert d :=
  LinearPMap.subScalar ((-Complex.I) • bgkMultVelOp d k) ((τ : ℂ)⁻¹)

theorem bgkTransportOp_def (d : ℕ) (τ : ℝ) (k : Fin d → ℤ) :
    bgkTransportOp d τ k = LinearPMap.subScalar ((-Complex.I) • bgkMultVelOp d k) ((τ : ℂ)⁻¹) :=
  (rfl)

/-- Domain equality `(bgkTransportOp d τ k).domain = (bgkMultVelOp d k).domain`. -/
theorem bgkTransportOp_domain_eq (d : ℕ) (τ : ℝ) (k : Fin d → ℤ) :
    (bgkTransportOp d τ k).domain = (bgkMultVelOp d k).domain := by
  rw [bgkTransportOp_def, LinearPMap.subScalar_domain, LinearPMap.smul_domain]

/-- Almost-everywhere evaluation of `bgkTransportOp d τ k`. -/
theorem coeFn_bgkTransportOp_apply (d : ℕ) (τ : ℝ) (k : Fin d → ℤ)
    (g : (bgkTransportOp d τ k).domain) :
    ⇑(bgkTransportOp d τ k g) =ᵐ[maxwellianWeightedVelMeasure d]
      fun v ↦ -Complex.I * (⟪intModeToEuclid k, v⟫_ℝ : ℂ) * (g : VelSpace d → ℂ) v -
        (τ : ℂ)⁻¹ * (g : VelSpace d → ℂ) v := by
  have heq : bgkTransportOp d τ k g =
      (-Complex.I) • bgkMultVelOp d k
        ⟨(g : MaxwellianVelHilbert d), (bgkTransportOp_domain_eq d τ k) ▸ g.2⟩ -
        (τ : ℂ)⁻¹ • (g : MaxwellianVelHilbert d) := by
    have h1 := LinearPMap.subScalar_apply ((-Complex.I) • bgkMultVelOp d k) ((τ : ℂ)⁻¹) g
    exact h1.trans (congrArg (· - _) (LinearPMap.smul_apply _ _ _))
  rw [heq]
  have hmul : ⇑(bgkMultVelOp d k ⟨(g : MaxwellianVelHilbert d),
      (bgkTransportOp_domain_eq d τ k) ▸ g.2⟩) =ᵐ[maxwellianWeightedVelMeasure d]
      fun v ↦ (⟪intModeToEuclid k, v⟫_ℝ : ℂ) * (g : VelSpace d → ℂ) v :=
    coeFn_mulRealLp_apply _ _ _
  filter_upwards [Lp.coeFn_sub
      ((-Complex.I) • bgkMultVelOp d k ⟨(g : MaxwellianVelHilbert d), _⟩)
      ((τ : ℂ)⁻¹ • (g : MaxwellianVelHilbert d)),
    Lp.coeFn_smul (-Complex.I) (bgkMultVelOp d k ⟨(g : MaxwellianVelHilbert d), _⟩),
    Lp.coeFn_smul ((τ : ℂ)⁻¹) (g : MaxwellianVelHilbert d), hmul]
    with v hsub hsm1 hsm2 hm
  rw [hsub, Pi.sub_apply, hsm1, Pi.smul_apply, smul_eq_mul, hsm2, Pi.smul_apply, smul_eq_mul, hm]
  ring

/-- The unbounded linear density-dependent BGK operator
$\mathcal{L}_k g = -\mathrm{i}(k\cdot v)g - \tau^{-1}(g - \rho[g]\phi)$ on $H_d$. -/
def bgkOp (d : ℕ) (τ : ℝ) (k : Fin d → ℤ) :
    MaxwellianVelHilbert d →ₗ.[ℂ] MaxwellianVelHilbert d :=
  (((τ : ℂ)⁻¹ • maxwellianProj d :
    MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d).toLinearMap) +ᵥ bgkTransportOp d τ k

theorem bgkOp_def (d : ℕ) (τ : ℝ) (k : Fin d → ℤ) :
    bgkOp d τ k =
      (((τ : ℂ)⁻¹ • maxwellianProj d :
        MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d).toLinearMap) +ᵥ
      bgkTransportOp d τ k := (rfl)

/-- Domain equality `(bgkOp d τ k).domain = (bgkMultVelOp d k).domain`. -/
theorem bgkOp_domain_eq (d : ℕ) (τ : ℝ) (k : Fin d → ℤ) :
    (bgkOp d τ k).domain = (bgkMultVelOp d k).domain := by
  rw [bgkOp_def, LinearPMap.vadd_domain, bgkTransportOp_domain_eq]

/-- Membership characterization for `(bgkOp d τ k).domain`. -/
@[simp] theorem mem_bgkOp_domain_iff (d : ℕ) (τ : ℝ) (k : Fin d → ℤ)
    (g : MaxwellianVelHilbert d) :
    g ∈ (bgkOp d τ k).domain ↔
      MeasureTheory.MemLp (fun v ↦ (⟪intModeToEuclid k, v⟫_ℝ : ℂ) * g v) 2
        (maxwellianWeightedVelMeasure d) := by
  rw [bgkOp_domain_eq, bgkMultVelOp_def, mem_mulRealLp_domain_iff]

/-- Density of `(bgkOp d τ k).domain` in `MaxwellianVelHilbert d`. -/
theorem dense_bgkOp_domain (d : ℕ) (τ : ℝ) (k : Fin d → ℤ) :
    Dense ((bgkOp d τ k).domain : Set (MaxwellianVelHilbert d)) := by
  rw [bgkOp_domain_eq, bgkMultVelOp_def]
  exact dense_mulRealLp_domain _ _ (continuous_const.inner continuous_id).aemeasurable

/-- Almost-everywhere evaluation formula for $\mathcal{L}_k g$. -/
theorem coeFn_bgkOp_apply (d : ℕ) (τ : ℝ) (k : Fin d → ℤ) (g : (bgkOp d τ k).domain) :
    ⇑(bgkOp d τ k g) =ᵐ[maxwellianWeightedVelMeasure d]
      fun v ↦ -Complex.I * (⟪intModeToEuclid k, v⟫_ℝ : ℂ) * (g : VelSpace d → ℂ) v -
        (τ : ℂ)⁻¹ * ((g : VelSpace d → ℂ) v -
          velMassDensity (g : VelSpace d → ℂ) * (standardMaxwellian d v : ℂ)) := by
  have heq : bgkOp d τ k g =
      ((τ : ℂ)⁻¹ • maxwellianProj d) (g : MaxwellianVelHilbert d) +
        bgkTransportOp d τ k ⟨(g : MaxwellianVelHilbert d), g.2⟩ :=
    LinearPMap.vadd_apply _ (bgkTransportOp d τ k) g
  rw [heq]
  have hT := coeFn_bgkTransportOp_apply d τ k ⟨(g : MaxwellianVelHilbert d), g.2⟩
  have hB : ⇑(((τ : ℂ)⁻¹ • maxwellianProj d) (g : MaxwellianVelHilbert d)) =ᵐ[
        maxwellianWeightedVelMeasure d]
      fun v ↦ (τ : ℂ)⁻¹ *
        (velMassDensity (g : VelSpace d → ℂ) * (standardMaxwellian d v : ℂ)) := by
    rw [smul_apply, maxwellianProj_apply_eq_velMassDensity, smul_smul]
    filter_upwards [Lp.coeFn_smul ((τ : ℂ)⁻¹ * velMassDensity (g : VelSpace d → ℂ))
        (maxwellianVelLp d), coeFn_maxwellianVelLp d] with v hsm hm
    rw [hsm, Pi.smul_apply, smul_eq_mul, hm, mul_assoc]
  filter_upwards
    [Lp.coeFn_add (((τ : ℂ)⁻¹ • maxwellianProj d) (g : MaxwellianVelHilbert d))
        (bgkTransportOp d τ k ⟨(g : MaxwellianVelHilbert d), g.2⟩), hB, hT]
    with v hadd hBv hTv
  rw [hadd, Pi.add_apply, hBv, hTv]; ring

/-- At spatial frequency $k = 0$, the unbounded operator `bgkOp d τ 0` agrees everywhere with the
bounded zero-mode operator `bgkZeroBoundedOp d τ`. -/
theorem bgkOp_zero_eq (d : ℕ) (τ : ℝ) :
    bgkOp d τ 0 = (bgkZeroBoundedOp d τ).toLinearMap.toPMap ⊤ := by
  have hdom : (bgkOp d τ 0).domain = ⊤ := by
    ext g
    simp only [mem_bgkOp_domain_iff, intModeToEuclid_zero, inner_zero_left, Complex.ofReal_zero,
      zero_mul, Submodule.mem_top, iff_true]
    exact MemLp.zero
  refine LinearPMap.ext hdom fun g hg _ ↦ ?_
  apply Lp.ext
  have h1 := coeFn_bgkOp_apply d τ 0 ⟨g, hg⟩
  have h2 :
      ⇑((bgkZeroBoundedOp d τ).toLinearMap.toPMap ⊤ ⟨g, Submodule.mem_top⟩) =ᵐ[
        maxwellianWeightedVelMeasure d]
      fun v ↦ -(τ : ℂ)⁻¹ * ((g : VelSpace d → ℂ) v -
        velMassDensity (g : VelSpace d → ℂ) * (standardMaxwellian d v : ℂ)) := by
    change ⇑(bgkZeroBoundedOp d τ g) =ᵐ[maxwellianWeightedVelMeasure d] _
    rw [bgkZeroBoundedOp_apply, maxwellianProj_apply_eq_velMassDensity]
    filter_upwards
      [Lp.coeFn_smul ((τ : ℂ)⁻¹)
          (velMassDensity (g : VelSpace d → ℂ) • maxwellianVelLp d - g),
        Lp.coeFn_sub (velMassDensity (g : VelSpace d → ℂ) • maxwellianVelLp d) g,
        Lp.coeFn_smul (velMassDensity (g : VelSpace d → ℂ)) (maxwellianVelLp d),
        coeFn_maxwellianVelLp d] with v hs1 hsub hs2 hm
    rw [hs1, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, hs2, Pi.smul_apply, smul_eq_mul, hm]
    ring
  filter_upwards [h1, h2] with v hv1 hv2
  rw [hv1, hv2, intModeToEuclid_zero, inner_zero_left, Complex.ofReal_zero, mul_zero, zero_mul,
    zero_sub, neg_mul]

private lemma bgkOp_zero_apply_eq (d : ℕ) (τ : ℝ) (f : (bgkOp d τ 0).domain) :
    bgkOp d τ 0 f = bgkZeroBoundedOp d τ (f : MaxwellianVelHilbert d) := by
  have hmem : ((f : MaxwellianVelHilbert d), bgkOp d τ 0 f) ∈
      ((bgkZeroBoundedOp d τ).toLinearMap.toPMap ⊤).graph :=
    (bgkOp_zero_eq d τ) ▸ (bgkOp d τ 0).mem_graph f
  obtain ⟨u, hu1, hu2⟩ := (LinearPMap.mem_graph_iff _).mp hmem
  change bgkZeroBoundedOp d τ (u : MaxwellianVelHilbert d) = bgkOp d τ 0 f at hu2
  exact hu2.symm.trans (congrArg (bgkZeroBoundedOp d τ) hu1)

/-- Spectrum of $\mathcal{L}_0$: $\sigma(\mathcal{L}_0) = \{0, -\tau^{-1}\}$
($d \ge 1$, $\tau > 0$). -/
theorem spectrum_bgkOp_zero {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ) :
    (bgkOp d τ 0).spectrum = {(0 : ℂ), -(τ : ℂ)⁻¹} := by
  rw [bgkOp_zero_eq, ContinuousLinearMap.spectrum_toPMap_top, spectrum_bgkZeroBoundedOp hd hτ]

/-- Essential spectrum of $\mathcal{L}_0$: $\sigma_{\mathrm{ess}}(\mathcal{L}_0) = \{-\tau^{-1}\}$
($d \ge 1$, $\tau > 0$). -/
theorem essentialSpectrum_bgkOp_zero {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ) :
    (bgkOp d τ 0).essentialSpectrum = {-(τ : ℂ)⁻¹} := by
  rw [bgkOp_zero_eq, LinearPMap.essentialSpectrum_toPMap_eq,
    essentialSpectrum_bgkZeroBoundedOp hd hτ]

/-- $0 \in \sigma_{\mathrm{p}}(\mathcal{L}_0)$ is an eigenvalue of $\mathcal{L}_0$. -/
theorem zero_mem_pointSpectrum_bgkOp_zero (d : ℕ) (τ : ℝ) :
    (0 : ℂ) ∈ (bgkOp d τ 0).pointSpectrum := by
  rw [bgkOp_zero_eq, LinearPMap.mem_pointSpectrum_iff]
  exact ⟨⟨maxwellianVelLp d, Submodule.mem_top⟩, maxwellianVelLp_ne_zero d, by simp⟩

/-- $-\tau^{-1} \in \sigma_{\mathrm{p}}(\mathcal{L}_0)$ is an eigenvalue of $\mathcal{L}_0$
($d \ge 1$). -/
theorem neg_inv_mem_pointSpectrum_bgkOp_zero {d : ℕ} (hd : 1 ≤ d) (τ : ℝ) :
    -(τ : ℂ)⁻¹ ∈ (bgkOp d τ 0).pointSpectrum := by
  obtain ⟨f, hf0, hf_inner⟩ := exists_nonzero_inner_maxwellianVelLp_eq_zero hd
  rw [bgkOp_zero_eq, LinearPMap.mem_pointSpectrum_iff]
  exact ⟨⟨f, Submodule.mem_top⟩, hf0, bgkZeroBoundedOp_of_inner_eq_zero τ hf_inner⟩

/-- Simplicity of the $0$-eigenspace of $\mathcal{L}_0$: $\mathcal{L}_0 f = 0 \iff f \in
\mathbb{C}\phi$ ($\tau > 0$). -/
theorem bgkOp_zero_apply_eq_zero_iff {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (f : (bgkOp d τ 0).domain) :
    bgkOp d τ 0 f = 0 ↔ ∃ c : ℂ, (f : MaxwellianVelHilbert d) = c • maxwellianVelLp d := by
  rw [bgkOp_zero_apply_eq d τ f, bgkZeroBoundedOp_apply, smul_eq_zero, inv_eq_zero,
    Complex.ofReal_eq_zero, or_iff_right hτ.ne', sub_eq_zero, maxwellianProj_apply]
  refine ⟨fun h ↦ ⟨⟪maxwellianVelLp d, (f : MaxwellianVelHilbert d)⟫_ℂ, h.symm⟩, ?_⟩
  rintro ⟨c, hc⟩
  rw [hc, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_maxwellianVelLp]
  simp

/-- Characterization of the $-\tau^{-1}$-eigenspace of $\mathcal{L}_0$: $\mathcal{L}_0 f =
-\tau^{-1} f \iff \langle \phi, f \rangle_{H_d} = 0$ ($\tau > 0$). -/
theorem bgkOp_zero_apply_eq_neg_inv_iff {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (f : (bgkOp d τ 0).domain) :
    bgkOp d τ 0 f = -(τ : ℂ)⁻¹ • (f : MaxwellianVelHilbert d) ↔
      ⟪maxwellianVelLp d, (f : MaxwellianVelHilbert d)⟫_ℂ = 0 := by
  rw [bgkOp_zero_apply_eq d τ f, bgkZeroBoundedOp_apply, smul_sub, neg_smul, sub_eq_neg_self,
    smul_eq_zero, inv_eq_zero, Complex.ofReal_eq_zero, or_iff_right hτ.ne', maxwellianProj_apply,
    smul_eq_zero, or_iff_left (maxwellianVelLp_ne_zero d)]

end Papers.arxiv_2601_15259
end
end
