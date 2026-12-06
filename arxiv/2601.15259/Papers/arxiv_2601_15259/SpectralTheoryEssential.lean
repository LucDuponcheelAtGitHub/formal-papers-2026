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

public import Papers.arxiv_2601_15259.SpectralTheoryOperator

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fredholm.FiniteRank
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded

/-!
# Essential Spectrum and Transport Resolvent of $\mathcal{L}_k$ ($k \neq 0$)

Characterization of the essential range of $v \mapsto \langle k, v\rangle$, resolvent set, norm
bound, and pointwise formula for the free-streaming operator $T_k = -\mathrm{i}(k\cdot v) -
\tau^{-1}$, dense range of shifted multiplication, closedness of $T_k$ and $\mathcal{L}_k$,
and invariance of the essential spectrum $\sigma_{\mathrm{ess}}(\mathcal{L}_k) = -\tau^{-1} +
\mathrm{i}\mathbb{R}$ under the rank-1 Maxwellian collision perturbation for `arXiv:2601.15259v1`.

## Main declarations

* `Papers.arxiv_2601_15259.essentialRange_inner_intModeToEuclid`:
  $\mathrm{ess\,ran}(\langle k, \cdot \rangle) = \mathbb{R}$ for $k \neq 0$.
* `Papers.arxiv_2601_15259.mem_resolventSet_bgkTransportOp_iff`,
  `Papers.arxiv_2601_15259.norm_resolvent_bgkTransportOp_le`,
  `Papers.arxiv_2601_15259.resolvent_bgkTransportOp_apply_ae`: resolvent set, norm estimate,
  and explicit almost-everywhere action of $R(z, T_k)$.
* `Papers.arxiv_2601_15259.isClosed_bgkTransportOp`,
  `Papers.arxiv_2601_15259.essentialSpectrum_bgkTransportOp`: closedness and essential spectrum
  $\sigma_{\mathrm{ess}}(T_k) = \{z \in \mathbb{C} : \mathrm{Re}\,z = -\tau^{-1}\}$.
* `Papers.arxiv_2601_15259.one_mem_resolventSet_bgkOp`,
  `Papers.arxiv_2601_15259.isClosed_bgkOp`,
  `Papers.arxiv_2601_15259.hasFiniteRange_resolvent_bgkOp_sub_bgkTransportOp`,
  `Papers.arxiv_2601_15259.essentialSpectrum_bgkOp_of_ne_zero`: closedness of $\mathcal{L}_k$,
  rank-$\le 1$ resolvent difference, and $\sigma_{\mathrm{ess}}(\mathcal{L}_k) =
  \{z \in \mathbb{C} : \mathrm{Re}\,z = -\tau^{-1}\}$ for $k \neq 0$ and $\tau > 0$.

## Source correspondence

* `main.tex` (`arXiv:2601.15259v1`): Section 4.1
  (lines 300--305).

## Formalization Notes

* None in this module.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Real Set Topology
open scoped ENNReal InnerProductSpace LinearPMap NNReal

namespace Papers.arxiv_2601_15259

local notation:max "VelSpace " d:max => EuclideanSpace ℝ (Fin d)

/-! ### 1. Hyperplane Nullity, Essential Range, and Transport Resolvent -/

theorem hyperplane_inner_intModeToEuclid_volume_zero {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0)
    (r : ℝ) :
    (volume : Measure (VelSpace d)) {v : VelSpace d | ⟪intModeToEuclid k, v⟫_ℝ = r} = 0 := by
  let ξ : VelSpace d := intModeToEuclid k
  have hξ : ξ ≠ 0 := mt intModeToEuclid_eq_zero_iff.mp hk
  have hξnorm : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  let L : VelSpace d →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ⟪ξ, v⟫_ℝ
      map_add' := fun u v ↦ inner_add_right ξ u v
      map_smul' := fun c v ↦ by simp [inner_smul_right] }
  let K : Submodule ℝ (VelSpace d) := LinearMap.ker L
  have hK_ne_top : K ≠ ⊤ := fun htop ↦ by
    have hmem : ξ ∈ K := htop ▸ Submodule.mem_top
    have h0 : ‖ξ‖ ^ 2 = 0 := by
      simpa [K, L, LinearMap.mem_ker, real_inner_self_eq_norm_sq] using hmem
    exact hξnorm (pow_eq_zero_iff two_ne_zero |>.mp h0)
  have hK0 : (volume : Measure (VelSpace d)) (K : Set (VelSpace d)) = 0 :=
    Measure.addHaar_submodule volume K hK_ne_top
  let v₀ : VelSpace d := (r / ‖ξ‖ ^ 2) • ξ
  have hv₀ : ⟪ξ, v₀⟫_ℝ = r := by
    dsimp only [v₀]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 hξnorm)]
  have hset : {v : VelSpace d | ⟪ξ, v⟫_ℝ = r} =
      (fun v ↦ v + (-v₀)) ⁻¹' (K : Set (VelSpace d)) := by
    ext v
    change ⟪ξ, v⟫_ℝ = r ↔ v + (-v₀) ∈ K
    rw [← sub_eq_add_neg, LinearMap.mem_ker]
    change ⟪ξ, v⟫_ℝ = r ↔ ⟪ξ, v - v₀⟫_ℝ = 0
    rw [inner_sub_right, hv₀, sub_eq_zero]
  change (volume : Measure (VelSpace d)) {v : VelSpace d | ⟪ξ, v⟫_ℝ = r} = 0
  rw [hset, measure_preimage_add_right, hK0]

theorem hyperplane_inner_intModeToEuclid_measure_zero {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0)
    (r : ℝ) :
    maxwellianWeightedVelMeasure d {v : VelSpace d | ⟪intModeToEuclid k, v⟫_ℝ = r} = 0 :=
  maxwellianWeightedVelMeasure_absolutelyContinuous d
    (hyperplane_inner_intModeToEuclid_volume_zero hk r)

/-- For $k \neq 0$, the essential range of $v \mapsto \langle k, v\rangle$ under
`maxwellianWeightedVelMeasure d` is all of $\mathbb{R}$. -/
theorem essentialRange_inner_intModeToEuclid {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) :
    essentialRange (maxwellianWeightedVelMeasure d) (fun v ↦ ⟪intModeToEuclid k, v⟫_ℝ) =
      Set.univ := by
  let ξ : VelSpace d := intModeToEuclid k
  have hξ : ξ ≠ 0 := mt intModeToEuclid_eq_zero_iff.mp hk
  have hξnorm : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  have hpos : ∀ U : Set (VelSpace d), IsOpen U → U ⊆ Set.univ → U.Nonempty →
      maxwellianWeightedVelMeasure d U ≠ 0 := fun U hU _ hUne h0 ↦
    (hU.measure_pos volume hUne).ne'
      (volume_absolutelyContinuous_maxwellianWeightedVelMeasure d h0)
  have hcont : ContinuousOn (fun v : VelSpace d ↦ ⟪intModeToEuclid k, v⟫_ℝ) Set.univ :=
    (continuous_const.inner continuous_id).continuousOn
  rw [essentialRange_eq_closure_image_of_continuousOn _ isOpen_univ (by simp) hpos hcont]
  have himg : (fun v : VelSpace d ↦ ⟪ξ, v⟫_ℝ) '' Set.univ = Set.univ := by
    ext r; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    refine ⟨(r / ‖ξ‖ ^ 2) • ξ, ?_⟩
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 hξnorm)]
  change closure ((fun v : VelSpace d ↦ ⟪ξ, v⟫_ℝ) '' Set.univ) = Set.univ
  rw [himg, closure_univ]

private lemma isResolventAt_neg_I_smul_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →ₗ.[ℂ] H) (w : ℂ) (R : H →L[ℂ] H) :
    LinearPMap.IsResolventAt ((-Complex.I) • A) w R ↔
      LinearPMap.IsResolventAt A (Complex.I * w) ((-Complex.I) • R) := by
  have hnegI_I : (-Complex.I) * Complex.I = 1 := by simp
  have hI_negI : Complex.I * (-Complex.I) = 1 := by simp
  constructor
  · intro h
    refine ⟨fun y ↦ Submodule.smul_mem _ _
        (by simpa [LinearPMap.smul_domain] using h.mem_domain y),
      fun y ↦ ?_, fun x ↦ ?_⟩
    · have hdom : R y ∈ A.domain := by simpa [LinearPMap.smul_domain] using h.mem_domain y
      have hsub : (⟨((-Complex.I) • R) y, Submodule.smul_mem _ _ hdom⟩ : A.domain) =
          (-Complex.I) • (⟨R y, hdom⟩ : A.domain) := rfl
      rw [hsub, A.map_smul, smul_apply, smul_smul, mul_right_comm Complex.I w (-Complex.I),
        hI_negI, one_mul]
      have hs := h.smul_sub_apply y
      change w • R y - (-Complex.I) • A ⟨R y, hdom⟩ = y at hs
      exact hs
    · have hx' : (x : H) ∈ ((-Complex.I) • A).domain := by simp [LinearPMap.smul_domain]
      rw [smul_apply, ← map_smul R (-Complex.I), smul_sub, smul_smul, ← mul_assoc, hnegI_I,
        one_mul]
      have ha := h.apply_smul_sub ⟨(x : H), hx'⟩
      change R (w • (x : H) - (-Complex.I) • A x) = (x : H) at ha
      exact ha
  · intro h
    have hdom_eq : ((-Complex.I) • A).domain = A.domain := LinearPMap.smul_domain _ _
    refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
    · rw [hdom_eq]
      have h1 := Submodule.smul_mem A.domain Complex.I (h.mem_domain y)
      rwa [smul_apply, smul_smul, hI_negI, one_smul] at h1
    · have hdomR : ((-Complex.I) • R) y ∈ A.domain := h.mem_domain y
      have hdom' : R y ∈ A.domain := by
        have h1 := Submodule.smul_mem A.domain Complex.I hdomR
        rwa [smul_apply, smul_smul, hI_negI, one_smul] at h1
      have hsub : (⟨((-Complex.I) • R) y, hdomR⟩ : A.domain) =
          (-Complex.I) • (⟨R y, hdom'⟩ : A.domain) := rfl
      have hs := h.smul_sub_apply y
      rw [hsub, A.map_smul, smul_apply, smul_smul, mul_right_comm Complex.I w (-Complex.I),
        hI_negI, one_mul] at hs
      change w • R y - (-Complex.I) • A ⟨R y, hdom'⟩ = y
      exact hs
    · have hxA : (x : H) ∈ A.domain := by rw [← hdom_eq]; exact x.2
      have ha := h.apply_smul_sub ⟨(x : H), hxA⟩
      rw [smul_apply, ← map_smul R (-Complex.I), smul_sub, smul_smul, ← mul_assoc, hnegI_I,
        one_mul] at ha
      change R (w • (x : H) - (-Complex.I) • A ⟨(x : H), hxA⟩) = (x : H) at ha
      exact ha

private lemma im_I_mul_add_inv (τ : ℝ) (z : ℂ) :
    (Complex.I * (z + (τ : ℂ)⁻¹)).im = z.re + τ⁻¹ := by
  simp [Complex.mul_im, Complex.add_re]

/-- Sufficient condition for `(bgkTransportOp d τ k).resolventSet`: `z.re ≠ -τ⁻¹`. -/
theorem mem_resolventSet_bgkTransportOp_of_re_ne {d : ℕ} (τ : ℝ) (k : Fin d → ℤ) {z : ℂ}
    (hz : z.re ≠ -τ⁻¹) : z ∈ (bgkTransportOp d τ k).resolventSet := by
  rw [bgkTransportOp_def, TauCeti.LinearPMap.mem_resolventSet_subScalar_iff,
    LinearPMap.mem_resolventSet_iff]
  have him : (Complex.I * (z + (τ : ℂ)⁻¹)).im ≠ 0 := by
    rw [im_I_mul_add_inv]; exact fun h ↦ hz (eq_neg_of_add_eq_zero_left h)
  have hres := (isSelfAdjoint_bgkMultVelOp d k).mem_resolventSet_of_im_ne_zero him
  refine ⟨Complex.I • (bgkMultVelOp d k).resolvent (Complex.I * (z + (τ : ℂ)⁻¹)), ?_⟩
  rw [isResolventAt_neg_I_smul_iff, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  exact LinearPMap.isResolventAt_resolvent hres

/-- Exact resolvent-set characterization for `bgkTransportOp d τ k` ($k \neq 0$):
$z \in \rho(T_k) \iff \mathrm{Re}\,z \neq -\tau^{-1}$. -/
theorem mem_resolventSet_bgkTransportOp_iff {d : ℕ} (τ : ℝ) {k : Fin d → ℤ} (hk : k ≠ 0)
    (z : ℂ) : z ∈ (bgkTransportOp d τ k).resolventSet ↔ z.re ≠ -τ⁻¹ := by
  refine ⟨fun hz hre ↦ ?_, mem_resolventSet_bgkTransportOp_of_re_ne τ k⟩
  rw [bgkTransportOp_def, TauCeti.LinearPMap.mem_resolventSet_subScalar_iff,
    LinearPMap.mem_resolventSet_iff] at hz
  obtain ⟨R, hR⟩ := hz
  have hR' := (isResolventAt_neg_I_smul_iff (bgkMultVelOp d k) (z + (τ : ℂ)⁻¹) R).mp hR
  have him0 : (Complex.I * (z + (τ : ℂ)⁻¹)).im = 0 := by
    rw [im_I_mul_add_inv, hre, neg_add_cancel]
  have hae : AEMeasurable (fun v : VelSpace d ↦ ⟪intModeToEuclid k, v⟫_ℝ)
      (maxwellianWeightedVelMeasure d) :=
    (continuous_const.inner continuous_id :
      Continuous (fun v : VelSpace d ↦ ⟪intModeToEuclid k, v⟫_ℝ)).aemeasurable
  have hmem_spec : Complex.I * (z + (τ : ℂ)⁻¹) ∈ (bgkMultVelOp d k).spectrum := by
    rw [bgkMultVelOp_def, spectrum_mulRealLp_eq_ofReal_essentialRange _ _ hae,
      essentialRange_inner_intModeToEuclid hk]
    refine ⟨(Complex.I * (z + (τ : ℂ)⁻¹)).re, Set.mem_univ _, ?_⟩
    exact Complex.ext rfl him0.symm
  exact (LinearPMap.mem_spectrum_iff _ _).mp hmem_spec hR'.mem_resolventSet

/-- Explicit formula relating `(bgkTransportOp d τ k).resolvent z` to
`(bgkMultVelOp d k).resolvent`. -/
theorem resolvent_bgkTransportOp_eq {d : ℕ} (τ : ℝ) (k : Fin d → ℤ) {z : ℂ} (hz : z.re ≠ -τ⁻¹) :
    (bgkTransportOp d τ k).resolvent z =
      Complex.I • (bgkMultVelOp d k).resolvent (Complex.I * (z + (τ : ℂ)⁻¹)) := by
  have him : (Complex.I * (z + (τ : ℂ)⁻¹)).im ≠ 0 := by
    rw [im_I_mul_add_inv]; exact fun h ↦ hz (eq_neg_of_add_eq_zero_left h)
  have hres := (isSelfAdjoint_bgkMultVelOp d k).mem_resolventSet_of_im_ne_zero him
  rw [bgkTransportOp_def, TauCeti.LinearPMap.resolvent_subScalar]
  · refine LinearPMap.resolvent_eq_of_isResolventAt ?_
    rw [isResolventAt_neg_I_smul_iff, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    exact LinearPMap.isResolventAt_resolvent hres
  · rw [LinearPMap.mem_resolventSet_iff]
    refine ⟨Complex.I • (bgkMultVelOp d k).resolvent (Complex.I * (z + (τ : ℂ)⁻¹)), ?_⟩
    rw [isResolventAt_neg_I_smul_iff, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    exact LinearPMap.isResolventAt_resolvent hres

/-- Sharp resolvent norm bound `‖R(z, T_k)‖ ≤ |z.re + τ⁻¹|⁻¹` for `z.re ≠ -τ⁻¹`. -/
theorem norm_resolvent_bgkTransportOp_le {d : ℕ} (τ : ℝ) (k : Fin d → ℤ) {z : ℂ}
    (hz : z.re ≠ -τ⁻¹) :
    ‖(bgkTransportOp d τ k).resolvent z‖ ≤ |z.re + τ⁻¹|⁻¹ := by
  have him : (Complex.I * (z + (τ : ℂ)⁻¹)).im ≠ 0 := by
    rw [im_I_mul_add_inv]; exact fun h ↦ hz (eq_neg_of_add_eq_zero_left h)
  rw [resolvent_bgkTransportOp_eq τ k hz, norm_smul, Complex.norm_I, one_mul]
  simpa [im_I_mul_add_inv] using (isSelfAdjoint_bgkMultVelOp d k).norm_resolvent_le him

/-- At `z = 1` with `0 < τ`, `‖R(1, T_k)‖ ≤ (1 + τ⁻¹)⁻¹`. -/
theorem norm_resolvent_bgkTransportOp_one_le {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (k : Fin d → ℤ) :
    ‖(bgkTransportOp d τ k).resolvent 1‖ ≤ (1 + τ⁻¹)⁻¹ := by
  have hz : (1 : ℂ).re ≠ -τ⁻¹ := by
    rw [Complex.one_re]; linarith [inv_pos.mpr hτ]
  have hle := norm_resolvent_bgkTransportOp_le τ k hz
  rwa [Complex.one_re, abs_of_pos (by positivity)] at hle

/-- Explicit almost-everywhere resolvent action of `bgkTransportOp d τ k` for `z.re ≠ -τ⁻¹`. -/
theorem resolvent_bgkTransportOp_apply_ae {d : ℕ} (τ : ℝ) (k : Fin d → ℤ) {z : ℂ}
    (hz : z.re ≠ -τ⁻¹) (g : MaxwellianVelHilbert d) :
    ⇑((bgkTransportOp d τ k).resolvent z g) =ᵐ[maxwellianWeightedVelMeasure d]
      fun v ↦ (z + (τ : ℂ)⁻¹ + Complex.I * (⟪intModeToEuclid k, v⟫_ℝ : ℂ))⁻¹ *
        (g : VelSpace d → ℂ) v := by
  have him : (Complex.I * (z + (τ : ℂ)⁻¹)).im ≠ 0 := by
    rw [im_I_mul_add_inv]; exact fun h ↦ hz (eq_neg_of_add_eq_zero_left h)
  rw [resolvent_bgkTransportOp_eq τ k hz, smul_apply]
  have hae : AEMeasurable (fun v : VelSpace d ↦ ⟪intModeToEuclid k, v⟫_ℝ)
      (maxwellianWeightedVelMeasure d) :=
    (continuous_const.inner continuous_id :
      Continuous (fun v : VelSpace d ↦ ⟪intModeToEuclid k, v⟫_ℝ)).aemeasurable
  have hmul : ⇑((bgkMultVelOp d k).resolvent (Complex.I * (z + (τ : ℂ)⁻¹)) g) =ᵐ[
      maxwellianWeightedVelMeasure d]
      fun v ↦ (Complex.I * (z + (τ : ℂ)⁻¹) - (⟪intModeToEuclid k, v⟫_ℝ : ℂ))⁻¹ *
        (g : VelSpace d → ℂ) v := by
    rw [bgkMultVelOp_def]
    exact resolvent_mulRealLp_apply_ae_of_im_ne_zero (maxwellianWeightedVelMeasure d)
      (fun v ↦ ⟪intModeToEuclid k, v⟫_ℝ) hae him g
  filter_upwards [Lp.coeFn_smul Complex.I
    ((bgkMultVelOp d k).resolvent (Complex.I * (z + (τ : ℂ)⁻¹)) g), hmul] with v hsm hr
  rw [hsm, Pi.smul_apply, smul_eq_mul, hr, ← mul_assoc]
  congr 1
  have heq : Complex.I * (z + (τ : ℂ)⁻¹) - (⟪intModeToEuclid k, v⟫_ℝ : ℂ) =
      Complex.I * (z + (τ : ℂ)⁻¹ + Complex.I * (⟪intModeToEuclid k, v⟫_ℝ : ℂ)) := by
    rw [mul_add, mul_add, ← mul_assoc, Complex.I_mul_I]; ring
  rw [heq, mul_inv, mul_inv_cancel_left₀ Complex.I_ne_zero]

/-! ### 2. Dense Range, Closedness, and Essential Spectrum of $T_k$ and $\mathcal{L}_k$ -/

private lemma norm_sq_eq_integral_norm_sq_weighted {d : ℕ} (u : MaxwellianVelHilbert d) :
    ‖u‖ ^ 2 = ∫ v, ‖(u : VelSpace d → ℂ) v‖ ^ 2 ∂(maxwellianWeightedVelMeasure d) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  calc ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ := by simp [inner_self_eq_norm_sq_to_K]
    _ = ∫ v, ⟪(u : VelSpace d → ℂ) v, (u : VelSpace d → ℂ) v⟫_ℂ
          ∂(maxwellianWeightedVelMeasure d) := L2.inner_def u u
    _ = ∫ v, ((‖(u : VelSpace d → ℂ) v‖ ^ 2 : ℝ) : ℂ) ∂(maxwellianWeightedVelMeasure d) := by
        congr 1; ext v; simp [inner_self_eq_norm_sq_to_K]

private lemma coeFn_bgkMultVelOp_apply (d : ℕ) (k : Fin d → ℤ) (g : (bgkMultVelOp d k).domain) :
    ⇑(bgkMultVelOp d k g) =ᵐ[maxwellianWeightedVelMeasure d]
      fun v ↦ (⟪intModeToEuclid k, v⟫_ℝ : ℂ) * (g : VelSpace d → ℂ) v := by
  have heq : ∀ {A B : MaxwellianVelHilbert d →ₗ.[ℂ] MaxwellianVelHilbert d} (hAB : A = B)
      (x : A.domain), A x = B ⟨x.1, hAB ▸ x.2⟩ := by
    rintro A _ rfl ⟨x, hx⟩; rfl
  rw [heq (bgkMultVelOp_def d k) g]
  exact coeFn_mulRealLp_apply (maxwellianWeightedVelMeasure d) (fun v ↦ ⟪intModeToEuclid k, v⟫_ℝ)
    ⟨(g : MaxwellianVelHilbert d), (bgkMultVelOp_def d k) ▸ g.2⟩

/-- For $k \neq 0$ and any real shift $r$, the shifted multiplication operator
$r I - M_{k\cdot v}$ has dense range in `MaxwellianVelHilbert d`. -/
theorem denseRange_shiftLinearMap_bgkMultVelOp {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) (r : ℝ) :
    DenseRange ((bgkMultVelOp d k).shiftLinearMap (r : ℂ)) := by
  rw [Metric.denseRange_iff]
  intro h ε hε
  let μ := maxwellianWeightedVelMeasure d
  let ξ : VelSpace d := intModeToEuclid k
  let f_vel : VelSpace d → ℝ := fun v ↦ ⟪ξ, v⟫_ℝ
  have hf_cont : Continuous f_vel := continuous_const.inner continuous_id
  let S : ℕ → Set (VelSpace d) :=
    fun N ↦ {v : VelSpace d | (N + 1 : ℝ)⁻¹ ≤ |f_vel v - r| ∧ |f_vel v| ≤ (N : ℝ)}
  have hS_meas : ∀ N, MeasurableSet (S N) := fun N ↦
    (measurableSet_le measurable_const ((hf_cont.sub continuous_const).abs.measurable)).inter
      (measurableSet_le hf_cont.abs.measurable measurable_const)
  let g_fun : ℕ → VelSpace d → ℂ := fun N ↦
    (S N).indicator (fun v ↦ ((r : ℂ) - (f_vel v : ℂ))⁻¹ * (h : VelSpace d → ℂ) v)
  have hg_mem : ∀ N, MemLp (g_fun N) 2 μ := fun N ↦ by
    have hmeas : AEStronglyMeasurable (g_fun N) μ := by
      refine AEStronglyMeasurable.indicator ?_ (hS_meas N)
      exact ((continuous_const.sub (Complex.continuous_ofReal.comp hf_cont)).measurable.inv
        |>.aestronglyMeasurable).mul (Lp.aestronglyMeasurable h)
    refine ((Lp.memLp h).norm.const_mul ((N : ℝ) + 1)).mono' hmeas
      (Eventually.of_forall fun v ↦ ?_)
    by_cases hv : v ∈ S N
    · simp only [g_fun, indicator_of_mem hv, norm_mul, norm_inv]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ (by positivity) hv.1) (norm_nonneg _)
    · simp only [g_fun, indicator_of_notMem hv, norm_zero]; positivity
  let g : ℕ → MaxwellianVelHilbert d := fun N ↦ (hg_mem N).toLp (g_fun N)
  have hg_dom : ∀ N, g N ∈ (bgkMultVelOp d k).domain := fun N ↦ by
    rw [bgkMultVelOp_def, mem_mulRealLp_domain_iff]
    have hmeas : AEStronglyMeasurable (fun v ↦ (f_vel v : ℂ) * (g N : VelSpace d → ℂ) v) μ :=
      (Complex.continuous_ofReal.comp hf_cont).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable (g N))
    refine ((Lp.memLp h).norm.const_mul ((N : ℝ) * ((N : ℝ) + 1))).mono' hmeas ?_
    filter_upwards [(hg_mem N).coeFn_toLp] with v hgv
    rw [hgv]
    by_cases hv : v ∈ S N
    · simp only [g_fun, indicator_of_mem hv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_inv]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hv.2 (inv_le_of_inv_le₀ (by positivity) hv.1) (by positivity) (by positivity))
        (norm_nonneg _)
    · simp only [g_fun, indicator_of_notMem hv, mul_zero, norm_zero]; positivity
  have hsq : Integrable (fun v ↦ ‖(h : VelSpace d → ℂ) v‖ ^ 2) μ :=
    (Lp.memLp h).norm.integrable_sq
  have hae_ne : ∀ᵐ v ∂μ, f_vel v ≠ r := by
    rw [ae_iff]; simp only [not_not]
    exact hyperplane_inner_intModeToEuclid_measure_zero hk r
  have htend_sq : Tendsto (fun N : ℕ ↦
      ‖(bgkMultVelOp d k).shiftLinearMap (r : ℂ) ⟨g N, hg_dom N⟩ - h‖ ^ 2) atTop (𝓝 0) := by
    have heq : (fun N : ℕ ↦
        ‖(bgkMultVelOp d k).shiftLinearMap (r : ℂ) ⟨g N, hg_dom N⟩ - h‖ ^ 2) =
        fun N : ℕ ↦ ∫ v, (S N)ᶜ.indicator (fun w ↦ ‖(h : VelSpace d → ℂ) w‖ ^ 2) v ∂μ := by
      ext N
      rw [norm_sq_eq_integral_norm_sq_weighted]
      refine integral_congr_ae ?_
      have hmul : ⇑(bgkMultVelOp d k ⟨g N, hg_dom N⟩) =ᵐ[μ]
          fun v ↦ (f_vel v : ℂ) * (g N : VelSpace d → ℂ) v :=
        coeFn_bgkMultVelOp_apply d k ⟨g N, hg_dom N⟩
      have hshift_eq :
          (bgkMultVelOp d k).shiftLinearMap (r : ℂ) ⟨g N, hg_dom N⟩ =
            (r : ℂ) • g N - bgkMultVelOp d k ⟨g N, hg_dom N⟩ :=
        LinearPMap.shiftLinearMap_apply _ _ _
      rw [hshift_eq]
      filter_upwards [Lp.coeFn_sub ((r : ℂ) • g N - bgkMultVelOp d k ⟨g N, hg_dom N⟩) h,
        Lp.coeFn_sub ((r : ℂ) • g N) (bgkMultVelOp d k ⟨g N, hg_dom N⟩),
        Lp.coeFn_smul (r : ℂ) (g N), hmul, (hg_mem N).coeFn_toLp]
        with v hs1 hs2 hsm hm hgv
      rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul]
      change ‖((r : ℂ) * (g N : VelSpace d → ℂ) v -
        (bgkMultVelOp d k ⟨g N, hg_dom N⟩ : VelSpace d → ℂ) v) - (h : VelSpace d → ℂ) v‖ ^ 2 = _
      have hm' : (bgkMultVelOp d k ⟨g N, hg_dom N⟩ : VelSpace d → ℂ) v =
          (f_vel v : ℂ) * (g N : VelSpace d → ℂ) v := hm
      rw [hm', hgv]
      by_cases hv : v ∈ S N
      · have hdiff : (r : ℂ) - (f_vel v : ℂ) ≠ 0 := by
          intro h0
          have h0r : f_vel v = r := (Complex.ofReal_injective (sub_eq_zero.mp h0)).symm
          have hpos' : (0 : ℝ) < (N + 1 : ℝ)⁻¹ := by positivity
          have habs : (N + 1 : ℝ)⁻¹ ≤ 0 := by simpa [h0r] using hv.1
          linarith
        have hid : (r : ℂ) * g_fun N v - (f_vel v : ℂ) * g_fun N v = (h : VelSpace d → ℂ) v := by
          dsimp only [g_fun]
          rw [indicator_of_mem hv, ← sub_mul, ← mul_assoc, mul_inv_cancel₀ hdiff, one_mul]
        rw [hid, sub_self, norm_zero, sq, mul_zero, indicator_of_notMem (by simp [hv])]
      · dsimp only [g_fun]
        rw [indicator_of_notMem hv, mul_zero, mul_zero, sub_self, zero_sub, norm_neg,
          indicator_of_mem (by simp [hv])]
    rw [heq]
    have h0 : (0 : ℝ) = ∫ _ : VelSpace d, (0 : ℝ) ∂μ := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun w ↦ ‖(h : VelSpace d → ℂ) w‖ ^ 2)
      (fun N ↦ hsq.aestronglyMeasurable.indicator (hS_meas N).compl)
      hsq (fun N ↦ Eventually.of_forall fun v ↦ ?_) ?_
    · by_cases hv : v ∈ S N <;> simp [hv]
    · filter_upwards [hae_ne] with v hvne
      have hpos_d : 0 < |f_vel v - r| := abs_pos.mpr (sub_ne_zero.mpr hvne)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (max ⌈|f_vel v - r|⁻¹⌉₊ ⌈|f_vel v|⌉₊)] with N hN
      have h1 : (N + 1 : ℝ)⁻¹ ≤ |f_vel v - r| := by
        have hceil : |f_vel v - r|⁻¹ ≤ (N : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (hN.trans' (le_max_left _ _)))
        have hlt : |f_vel v - r|⁻¹ < (N + 1 : ℝ) := hceil.trans_lt (by linarith)
        exact inv_le_of_inv_le₀ hpos_d hlt.le
      have h2 : |f_vel v| ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (hN.trans' (le_max_right _ _)))
      have hvSN : v ∈ S N := ⟨h1, h2⟩
      simp [hvSN]
  have htend : Tendsto (fun N : ℕ ↦
      ‖(bgkMultVelOp d k).shiftLinearMap (r : ℂ) ⟨g N, hg_dom N⟩ - h‖) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp htend_sq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨⟨g N, hg_dom N⟩, ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  simpa [Real.dist_eq] using hN N le_rfl

/-- `bgkTransportOp d τ k` is closed on `MaxwellianVelHilbert d`. -/
theorem isClosed_bgkTransportOp (d : ℕ) (τ : ℝ) (k : Fin d → ℤ) :
    (bgkTransportOp d τ k).IsClosed := by
  let w : ℂ := -(τ : ℂ)⁻¹ + (1 : ℂ)
  have hw : w.re ≠ -τ⁻¹ := by simp [w]
  exact LinearPMap.isClosed_of_mem_resolventSet (mem_resolventSet_bgkTransportOp_of_re_ne τ k hw)

/-- Essential spectrum of the free-streaming + relaxation operator $T_k$:
$\sigma_{\mathrm{ess}}(T_k) = \{z \in \mathbb{C} : \mathrm{Re}\,z = -\tau^{-1}\}$
for $k \neq 0$. -/
theorem essentialSpectrum_bgkTransportOp {d : ℕ} (τ : ℝ) {k : Fin d → ℤ} (hk : k ≠ 0) :
    (bgkTransportOp d τ k).essentialSpectrum = {z : ℂ | z.re = -τ⁻¹} := by
  ext z
  rw [LinearPMap.mem_essentialSpectrum_iff, Set.mem_ofPred_eq]
  constructor
  · intro hz
    have hz_spec : z ∈ (bgkTransportOp d τ k).spectrum :=
      LinearPMap.essentialSpectrum_subset_spectrum _
        ((LinearPMap.mem_essentialSpectrum_iff _).mpr hz)
    rw [LinearPMap.mem_spectrum_iff, mem_resolventSet_bgkTransportOp_iff τ hk] at hz_spec
    by_contra hne
    exact hz_spec hne
  · intro hz hfred
    let ζ : ℂ := -(τ : ℂ)⁻¹ + (1 : ℂ)
    have hζ : ζ ∈ (bgkTransportOp d τ k).resolventSet :=
      mem_resolventSet_bgkTransportOp_of_re_ne τ k (by simp [ζ])
    let M := (z - ζ) • (bgkTransportOp d τ k).resolvent ζ +
      ContinuousLinearMap.id ℂ (MaxwellianVelHilbert d)
    have hM_fred : M.IsFredholm :=
      (LinearPMap.isFredholmShift_iff_isFredholm_normalizedShift hζ z).mp hfred
    let ω : ℝ := -z.im
    have hT : ∀ {A B : MaxwellianVelHilbert d →ₗ.[ℂ] MaxwellianVelHilbert d} (hAB : A = B)
        (y : A.domain), A y = B ⟨y.1, hAB ▸ y.2⟩ := by
      rintro A _ rfl ⟨y, hy⟩; rfl
    let hx_dom (x : (bgkTransportOp d τ k).domain) :
        (x : MaxwellianVelHilbert d) ∈ (bgkMultVelOp d k).domain :=
      (bgkTransportOp_domain_eq d τ k) ▸ x.2
    have hshift_eq : ∀ x : (bgkTransportOp d τ k).domain,
        (bgkTransportOp d τ k).shiftLinearMap z x =
          (-Complex.I) • ((bgkMultVelOp d k).shiftLinearMap (ω : ℂ)
            ⟨(x : MaxwellianVelHilbert d), hx_dom x⟩) := fun x ↦ by
      rw [LinearPMap.shiftLinearMap_apply, LinearPMap.shiftLinearMap_apply,
        hT (bgkTransportOp_def d τ k) x, LinearPMap.subScalar_apply, LinearPMap.smul_apply]
      have hz_eq : z + (τ : ℂ)⁻¹ = (-Complex.I) * (ω : ℂ) := by
        apply Complex.ext <;> simp [hz, ω]
      let y : MaxwellianVelHilbert d := bgkMultVelOp d k ⟨(x : MaxwellianVelHilbert d), hx_dom x⟩
      change z • (x : MaxwellianVelHilbert d) -
          ((-Complex.I) • y - (τ : ℂ)⁻¹ • (x : MaxwellianVelHilbert d)) =
        (-Complex.I) • ((ω : ℂ) • (x : MaxwellianVelHilbert d) - y)
      rw [smul_sub, smul_smul, ← hz_eq]
      module
    have h_inj : Function.Injective ((bgkTransportOp d τ k).shiftLinearMap z) := by
      by_contra hnot
      rw [← LinearPMap.mem_pointSpectrum_iff_not_injective_shiftLinearMap,
        LinearPMap.mem_pointSpectrum_iff] at hnot
      obtain ⟨x, hx0, hAx⟩ := hnot
      have h0 : (bgkTransportOp d τ k).shiftLinearMap z x = 0 := by
        rw [LinearPMap.shiftLinearMap_apply, hAx, sub_self]
      rw [hshift_eq x, smul_eq_zero, neg_eq_zero, or_iff_right Complex.I_ne_zero,
        LinearPMap.shiftLinearMap_apply, sub_eq_zero] at h0
      have hx_mul : (x : MaxwellianVelHilbert d) ∈
          (MeasureTheory.mulRealLp (maxwellianWeightedVelMeasure d)
            (fun v ↦ ⟪intModeToEuclid k, v⟫_ℝ)).domain :=
        (bgkMultVelOp_def d k) ▸ hx_dom x
      have h0' : MeasureTheory.mulRealLp (maxwellianWeightedVelMeasure d)
            (fun v ↦ ⟪intModeToEuclid k, v⟫_ℝ) ⟨(x : MaxwellianVelHilbert d), hx_mul⟩ =
          (ω : ℂ) • (x : MaxwellianVelHilbert d) := by
        rw [← hT (bgkMultVelOp_def d k) ⟨(x : MaxwellianVelHilbert d), hx_dom x⟩]
        exact h0.symm
      have hg0 : (x : MaxwellianVelHilbert d) = 0 :=
        no_eigenvalue_of_measure_preimage_eq_zero (maxwellianWeightedVelMeasure d)
          (fun v ↦ ⟪intModeToEuclid k, v⟫_ℝ) (hyperplane_inner_intModeToEuclid_measure_zero hk ω)
          ⟨(x : MaxwellianVelHilbert d), hx_mul⟩ h0'
      exact hx0 hg0
    have hM_inj : Function.Injective M :=
      (LinearPMap.injective_shiftLinearMap_iff_normalizedShift hζ z).mp h_inj
    have h_dense : DenseRange ((bgkTransportOp d τ k).shiftLinearMap z) := by
      let e : MaxwellianVelHilbert d ≃ₜ MaxwellianVelHilbert d :=
        Homeomorph.smulOfNeZero (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)
      let g_dom : (bgkMultVelOp d k).domain → (bgkTransportOp d τ k).domain :=
        fun y ↦ ⟨(y : MaxwellianVelHilbert d), (bgkTransportOp_domain_eq d τ k).symm ▸ y.2⟩
      have hcomp : ((bgkTransportOp d τ k).shiftLinearMap z) ∘ g_dom =
          (e : MaxwellianVelHilbert d → MaxwellianVelHilbert d) ∘
            ((bgkMultVelOp d k).shiftLinearMap (ω : ℂ)) := by
        funext y; exact hshift_eq (g_dom y)
      have hcomp_dense : DenseRange (((bgkTransportOp d τ k).shiftLinearMap z) ∘ g_dom) := by
        rw [hcomp]
        exact e.surjective.denseRange.comp (denseRange_shiftLinearMap_bgkMultVelOp hk ω)
          e.continuous
      exact hcomp_dense.of_comp
    have hM_dense : DenseRange M := by
      change Dense (LinearMap.range M.toLinearMap : Set (MaxwellianVelHilbert d))
      rw [← LinearPMap.range_shiftLinearMap_eq_range_normalizedShift hζ z]
      exact h_dense
    have hM_surj : Function.Surjective M := by
      change Function.Surjective M.toLinearMap
      rw [← LinearMap.range_eq_top]
      apply SetLike.coe_injective
      rw [Submodule.top_coe, ← hM_fred.isClosed_range.closure_eq]
      exact hM_dense.closure_eq
    have hunit : IsUnit (1 - (ζ - z) • (bgkTransportOp d τ k).resolvent ζ) := by
      have heq : 1 - (ζ - z) • (bgkTransportOp d τ k).resolvent ζ = M := by
        dsimp only [M]
        rw [ContinuousLinearMap.one_def, ← neg_sub z ζ, neg_smul, sub_eq_add_neg, neg_neg,
          add_comm]
      rw [heq]
      exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hM_inj, hM_surj⟩
    have hz_res : z ∈ (bgkTransportOp d τ k).resolventSet :=
      (TauCeti.LinearPMap.mem_resolventSet_iff_isUnit_one_sub_smul_resolvent hζ).mpr hunit
    exact (mem_resolventSet_bgkTransportOp_iff τ hk z).mp hz_res hz

/-! ### 3. Perturbation of $T_k$ to $\mathcal{L}_k$ and Essential Spectrum of $\mathcal{L}_k$ -/

private lemma norm_proj_mul_resolvent_one_lt_one {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (k : Fin d → ℤ) :
    ‖((τ : ℂ)⁻¹ • maxwellianProj d) * (bgkTransportOp d τ k).resolvent 1‖ < 1 := by
  have h1 : ‖((τ : ℂ)⁻¹ • maxwellianProj d)‖ = τ⁻¹ := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hτ.le, norm_maxwellianProj,
      mul_one]
  have h2 := norm_resolvent_bgkTransportOp_one_le hτ k
  have hmul : τ⁻¹ * (1 + τ⁻¹)⁻¹ < 1 := by
    have hpos : 0 < 1 + τ⁻¹ := by positivity
    rw [← div_eq_mul_inv, div_lt_one hpos]
    linarith
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt (by
    calc ‖((τ : ℂ)⁻¹ • maxwellianProj d)‖ * ‖(bgkTransportOp d τ k).resolvent 1‖
        ≤ τ⁻¹ * (1 + τ⁻¹)⁻¹ := by
          rw [h1]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ < 1 := hmul)

/-- For $0 < \tau$, $1 \in \rho(\mathcal{L}_k)$. -/
theorem one_mem_resolventSet_bgkOp {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (k : Fin d → ℤ) :
    (1 : ℂ) ∈ (bgkOp d τ k).resolventSet := by
  have h1T : (1 : ℂ) ∈ (bgkTransportOp d τ k).resolventSet :=
    mem_resolventSet_bgkTransportOp_of_re_ne τ k
      (by rw [Complex.one_re]; linarith [inv_pos.mpr hτ])
  rw [bgkOp_def]
  exact (ContinuousLinearMap.isResolventAt_vadd_of_norm_mul_resolvent_lt_one
    ((τ : ℂ)⁻¹ • maxwellianProj d) h1T (norm_proj_mul_resolvent_one_lt_one hτ k)).mem_resolventSet

/-- For $0 < \tau$, the BGK operator $\mathcal{L}_k$ is closed on $H_d$. -/
theorem isClosed_bgkOp {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (k : Fin d → ℤ) : (bgkOp d τ k).IsClosed :=
  LinearPMap.isClosed_of_mem_resolventSet (one_mem_resolventSet_bgkOp hτ k)

/-- The resolvent difference $R(1, \mathcal{L}_k) - R(1, T_k)$ has rank at most $1$
(hence finite range and compact). -/
theorem hasFiniteRange_resolvent_bgkOp_sub_bgkTransportOp {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (k : Fin d → ℤ) :
    LinearMap.HasFiniteRange
      ((bgkOp d τ k).resolvent 1 - (bgkTransportOp d τ k).resolvent 1).toLinearMap := by
  let B : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d := (τ : ℂ)⁻¹ • maxwellianProj d
  let R_T : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d :=
    (bgkTransportOp d τ k).resolvent 1
  have h1T : (1 : ℂ) ∈ (bgkTransportOp d τ k).resolventSet :=
    mem_resolventSet_bgkTransportOp_of_re_ne τ k
      (by rw [Complex.one_re]; linarith [inv_pos.mpr hτ])
  have hresL : LinearPMap.IsResolventAt (bgkOp d τ k) 1 (R_T * Ring.inverse (1 - B * R_T)) := by
    rw [bgkOp_def]
    exact ContinuousLinearMap.isResolventAt_vadd_of_norm_mul_resolvent_lt_one B h1T
      (norm_proj_mul_resolvent_one_lt_one hτ k)
  have hR_L : (bgkOp d τ k).resolvent 1 = R_T * Ring.inverse (1 - B * R_T) :=
    LinearPMap.resolvent_eq_of_isResolventAt hresL
  have hunit : IsUnit (1 - B * R_T) :=
    isUnit_one_sub_of_norm_lt_one (norm_proj_mul_resolvent_one_lt_one hτ k)
  set U : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d := Ring.inverse (1 - B * R_T)
  have hU : (1 - B * R_T) * U = 1 := Ring.mul_inverse_cancel _ hunit
  have hsub : U - B * (R_T * U) = 1 := by
    rw [← hU, sub_mul, one_mul, mul_assoc]
  have hUsub : U - 1 = B * (R_T * U) := by
    rw [← hsub, sub_sub_cancel]
  have hdiff : (bgkOp d τ k).resolvent 1 - (bgkTransportOp d τ k).resolvent 1 =
      R_T * B * (bgkOp d τ k).resolvent 1 := by
    rw [hR_L]
    calc R_T * U - R_T
        = R_T * (U - 1) := by rw [mul_sub, mul_one]
      _ = R_T * (B * (R_T * U)) := by rw [hUsub]
      _ = R_T * B * (R_T * U) := by rw [mul_assoc]
  have hle : LinearMap.range
        ((bgkOp d τ k).resolvent 1 - (bgkTransportOp d τ k).resolvent 1).toLinearMap ≤
      Submodule.span ℂ {R_T (maxwellianVelLp d)} := by
    rintro y ⟨g, rfl⟩
    change ((bgkOp d τ k).resolvent 1 - (bgkTransportOp d τ k).resolvent 1) g ∈ _
    rw [hdiff, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have hBg : B ((bgkOp d τ k).resolvent 1 g) =
        ((τ : ℂ)⁻¹ * ⟪maxwellianVelLp d, (bgkOp d τ k).resolvent 1 g⟫_ℂ) • maxwellianVelLp d := by
      dsimp only [B]
      rw [smul_apply, maxwellianProj_apply, smul_smul]
    rw [hBg, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have _ : FiniteDimensional ℂ (Submodule.span ℂ {R_T (maxwellianVelLp d)}) := inferInstance
  have _ : FiniteDimensional ℂ (LinearMap.range
      ((bgkOp d τ k).resolvent 1 - (bgkTransportOp d τ k).resolvent 1).toLinearMap) :=
    Submodule.finiteDimensional_of_le hle
  exact Module.Finite.iff_fg.mp inferInstance

/-- **Essential spectrum of $\mathcal{L}_k$ ($k \neq 0$, $\tau > 0$)**:
$\sigma_{\mathrm{ess}}(\mathcal{L}_k) = \{z \in \mathbb{C} : \mathrm{Re}\,z = -\tau^{-1}\}$. -/
theorem essentialSpectrum_bgkOp_of_ne_zero {d : ℕ} {τ : ℝ} (hτ : 0 < τ) {k : Fin d → ℤ}
    (hk : k ≠ 0) :
    (bgkOp d τ k).essentialSpectrum = {z : ℂ | z.re = -τ⁻¹} := by
  have h1L : (1 : ℂ) ∈ (bgkOp d τ k).resolventSet := one_mem_resolventSet_bgkOp hτ k
  have h1T : (1 : ℂ) ∈ (bgkTransportOp d τ k).resolventSet :=
    mem_resolventSet_bgkTransportOp_of_re_ne τ k
      (by rw [Complex.one_re]; linarith [inv_pos.mpr hτ])
  have hK : IsCompactOperator ((bgkOp d τ k).resolvent 1 - (bgkTransportOp d τ k).resolvent 1) :=
    (hasFiniteRange_resolvent_bgkOp_sub_bgkTransportOp hτ k).isCompactOperator
  have hEss : ContinuousLinearMap.essentialSpectrum ℂ ((bgkOp d τ k).resolvent 1) =
      ContinuousLinearMap.essentialSpectrum ℂ ((bgkTransportOp d τ k).resolvent 1) := by
    have heq : (bgkOp d τ k).resolvent 1 = (bgkTransportOp d τ k).resolvent 1 +
        ((bgkOp d τ k).resolvent 1 - (bgkTransportOp d τ k).resolvent 1) := by abel
    rw [heq, ContinuousLinearMap.essentialSpectrum_add_of_isCompactOperator _ hK]
  ext z
  by_cases hz1 : z = 1
  · subst hz1
    have hnotL : (1 : ℂ) ∉ (bgkOp d τ k).essentialSpectrum := fun h ↦
      (LinearPMap.mem_spectrum_iff _ _).mp (LinearPMap.essentialSpectrum_subset_spectrum _ h) h1L
    have hne : (1 : ℝ) ≠ -τ⁻¹ := by linarith [inv_pos.mpr hτ]
    simp [hnotL, hne]
  · let μ : ℂ := (1 - z)⁻¹
    have hμ0 : μ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr (Ne.symm hz1))
    have h1sub : (1 : ℂ) - μ⁻¹ = z := by dsimp only [μ]; rw [inv_inv]; ring
    rw [← h1sub, ← LinearPMap.mem_essentialSpectrum_resolvent_iff h1L hμ0, hEss,
      LinearPMap.mem_essentialSpectrum_resolvent_iff h1T hμ0, h1sub,
      essentialSpectrum_bgkTransportOp τ hk]

end Papers.arxiv_2601_15259
end
end
